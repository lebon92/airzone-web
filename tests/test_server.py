"""Tests for server.py, with a simulated gateway. Standard library only:

    python -m unittest discover tests
"""
import importlib.util
import json
import os
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import unittest
import urllib.error
import urllib.request
from contextlib import closing
from datetime import datetime, timedelta
from http.server import ThreadingHTTPServer
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))
from mock_gateway import MockGateway  # noqa: E402

SERVER = Path(__file__).resolve().parent.parent / "server.py"
gateway = MockGateway()


class AppTest(unittest.TestCase):
    """Each test gets a fresh copy of the app with an empty data folder."""

    def setUp(self):
        gateway.reset()
        self.dir = tempfile.TemporaryDirectory()
        self.data = Path(self.dir.name)
        self.start()

    def tearDown(self):
        gateway.hang.set()
        self.http.shutdown()
        self.http.server_close()
        self.dir.cleanup()

    def start(self, **env):
        env = {"AIRZONE_IP": "127.0.0.1", "AIRZONE_PORT": str(gateway.port), "WRITE_GAP": "0.01", "CONFIRM_DELAY": "0.1",
               "CONFIRM_TIMEOUT": "0.5", "SCHEDULE_FILE": str(self.data / "schedules.json"), **env}
        patcher = mock.patch.dict(os.environ, env)
        patcher.start()
        self.addCleanup(patcher.stop)
        spec = importlib.util.spec_from_file_location("server", SERVER)
        self.app = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.app)
        self.app.print = lambda *a, **k: None
        self.app.Handler.log_message = lambda *a: None
        self.http = ThreadingHTTPServer(("127.0.0.1", 0), self.app.Handler)
        threading.Thread(target=self.http.serve_forever, daemon=True).start()

    def restart(self, **env):
        self.http.shutdown()
        self.http.server_close()
        self.start(**env)

    def call(self, path, body=None, **headers):
        req = urllib.request.Request(f"http://127.0.0.1:{self.http.server_port}{path}",
                                     None if body is None else json.dumps(body).encode(),
                                     {k.replace("_", "-"): v for k, v in headers.items()})
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                return r.status, json.loads(r.read())
        except urllib.error.HTTPError as e:
            return e.code, json.loads(e.read())

    def ok(self, path, body=None):
        code, answer = self.call(path, body)
        self.assertEqual(code, 200, answer)
        return answer

    def log(self):
        return [a["text"] for a in self.app._activity]

    def file(self, name):
        return json.loads((self.data / name).read_text(encoding="utf-8"))


class Commands(AppTest):
    def test_change_is_confirmed_despite_the_old_value_coming_back(self):
        self.ok("/api/zone", {"systemID": 1, "zoneID": 1, "setpoint": 21.5})
        self.assertEqual(gateway.zones[1]["setpoint"], 21.5)
        self.assertEqual(len(gateway.commands), 1)   # not sent again for nothing

    def test_page_never_shows_the_old_value(self):
        done = threading.Thread(target=self.ok, args=("/api/zone", {"systemID": 1, "zoneID": 1, "setpoint": 22}))
        self.ok("/api/zones")
        done.start()
        while not gateway.commands:
            time.sleep(0.005)
        time.sleep(0.02)
        seen = set()
        while done.is_alive():
            seen.add(self.app.list_zones()[0]["setpoint"])
        self.assertEqual(seen, {22})

    def test_ignored_command_is_sent_again(self):
        gateway.ignore = lambda b: len(gateway.commands) == 1
        self.ok("/api/zone", {"systemID": 1, "zoneID": 1, "on": 0})
        self.assertEqual(gateway.zones[1]["on"], 0)
        self.assertEqual(len(gateway.commands), 2)

    def test_command_ignored_every_time_is_an_error(self):
        gateway.ignore = lambda b: True
        code, answer = self.call("/api/zone", {"systemID": 1, "zoneID": 1, "on": 0})
        self.assertEqual((code, answer["error"]), (502, "the thermostat ignored the change"))
        self.assertEqual(len(gateway.commands), 3)
        self.assertEqual(self.ok("/api/zones")["zones"][0]["on"], 1)

    def test_newer_change_replaces_an_unconfirmed_one(self):
        first = threading.Thread(target=self.ok, args=("/api/zone", {"systemID": 1, "zoneID": 1, "setpoint": 21}))
        first.start()
        while not gateway.commands:
            time.sleep(0.005)
        self.ok("/api/zone", {"systemID": 1, "zoneID": 1, "setpoint": 23})
        first.join()
        self.assertEqual(gateway.zones[1]["setpoint"], 23)
        self.assertEqual(len(gateway.commands), 2)

    def test_temperature_limits(self):
        for value in (14.5, 30.5, 99, "nan"):
            self.assertEqual(self.call("/api/zone", {"systemID": 1, "zoneID": 1, "setpoint": value})[0], 400)
        self.assertEqual(gateway.commands, [])
        gateway.zones[1]["maxTemp"] = 25   # the zone's own limit is narrower
        self.ok("/api/zones")
        self.ok("/api/zone", {"systemID": 1, "zoneID": 1, "setpoint": 28})
        self.assertEqual(gateway.zones[1]["setpoint"], 25)

    def test_only_asks_for_all_systems_once_when_refused(self):
        for _ in range(3):
            self.app.fetch_zones()
        self.assertEqual([r["systemID"] for r in gateway.reads], [0, 1, 1, 1])

    def test_gateway_with_all_systems_never_falls_back(self):
        gateway.all_systems = True
        self.app.fetch_zones()
        gateway.all_systems = False
        with self.assertRaises(self.app.GatewayDown):
            self.app.fetch_zones()

    def test_pages_share_one_request_when_the_gateway_hangs(self):
        self.ok("/api/zones")
        reads = len(gateway.reads)
        self.app._page_zones = None
        gateway.hang.clear()
        real = urllib.request.urlopen
        with mock.patch.object(self.app.urllib.request, "urlopen", lambda req, timeout: real(req, timeout=1)):
            pages = [threading.Thread(target=self.app.list_zones, args=(False,)) for _ in range(10)]
            start = time.monotonic()
            for p in pages:
                p.start()
            for p in pages:
                p.join()
        self.assertLess(time.monotonic() - start, 3)
        self.assertEqual(len(gateway.reads), reads)


class Presets(AppTest):
    def test_default_away_follows_the_season(self):
        self.ok("/api/presets/apply", {"id": "away"})
        self.assertEqual({z["setpoint"] for z in gateway.zones.values()}, {16.0})
        gateway.set_mode(2)
        self.ok("/api/presets/apply", {"id": "away"})
        self.assertEqual({z["setpoint"] for z in gateway.zones.values()}, {28.0})

    def test_old_default_presets_get_a_cooling_temperature(self):
        def old(preset_id, action, setpoint):
            return {"id": preset_id, "name": preset_id, "rules": [
                {"zone": "all", "zoneName": "All zones", "action": action, "setpoint": setpoint}]}
        self.app.save_presets([old("away", "setpoint", 16.0), old("night", "setpoint", 17.5)])
        self.app.add_default_cooling()
        away, night = self.app.load_presets()
        self.assertEqual(away["rules"][0]["coolSetpoint"], 28.0)
        self.assertNotIn("coolSetpoint", night["rules"][0])   # changed by the user: left alone

    def test_single_zone_line_wins_and_sends_no_useless_command(self):
        p = self.ok("/api/presets", {"name": "x", "rules": [{"zone": "1-2", "action": "off"},
                                                            {"zone": "all", "action": "on", "setpoint": 21}]})
        self.ok("/api/presets/apply", {"id": p["preset"]["id"]})
        self.assertEqual([gateway.zones[i]["on"] for i in (1, 2, 3)], [1, 0, 1])
        self.assertNotIn({"systemID": 1, "zoneID": 2, "on": 1}, gateway.commands)

    def test_one_failing_zone_does_not_stop_the_others(self):
        gateway.refuse = lambda b: b["zoneID"] == 1
        code, answer = self.call("/api/presets/apply", {"id": "alloff"})
        self.assertEqual(code, 502)
        self.assertIn("Living room", answer["error"])
        self.assertEqual([gateway.zones[i]["on"] for i in (1, 2, 3)], [1, 0, 0])


class FollowingZone(AppTest):
    """Zone 3 is a second air outlet of zone 1: no sensor, and it copies zone 1."""

    def setUp(self):
        super().setUp()
        gateway.follow = {3: 1}

    def preset(self, *rules):
        p = self.ok("/api/presets", {"name": "x", "rules": list(rules)})["preset"]
        return self.call("/api/presets/apply", {"id": p["id"]})

    def test_all_zones_with_another_temperature_for_the_main_zone(self):
        code, answer = self.preset({"zone": "all", "action": "on", "setpoint": 21},
                                   {"zone": "1-1", "action": "on", "setpoint": 22})
        self.assertEqual(code, 200, answer)
        self.assertEqual([gateway.zones[i]["setpoint"] for i in (1, 2, 3)], [22, 21, 22])
        self.assertEqual(len(gateway.commands), 6)   # nothing sent twice

    def test_changing_it_directly_explains_why_not(self):
        for code, answer in (self.call("/api/zone", {"systemID": 1, "zoneID": 3, "setpoint": 22}),
                             self.preset({"zone": "1-3", "action": "setpoint", "setpoint": 22})):
            self.assertEqual(code, 502)
            self.assertIn("follows another", answer["error"])

    def test_boost_on_it_does_not_stay_forever(self):
        self.assertEqual(self.call("/api/boost", {"key": "1-3", "setpoint": 24, "minutes": 30})[0], 502)
        self.ok("/api/zone", {"systemID": 1, "zoneID": 1, "setpoint": 22})
        self.app.check_expired(self.app.BOOST_FILE, "Boost", "ended")
        self.assertEqual(self.app.load_state(self.app.BOOST_FILE), {})

    def test_zone_without_sensor_that_follows_nothing_is_a_real_failure(self):
        gateway.follow = {}
        gateway.ignore = lambda b: b["zoneID"] == 3
        code, answer = self.preset({"zone": "all", "action": "setpoint", "setpoint": 21})
        self.assertEqual(code, 502)
        self.assertIn("No sensor: the thermostat ignored", answer["error"])


class Status(AppTest):
    def demand(self, **fields):
        gateway.zones[1].update(fields)
        self.app._page_zones = None
        return self.ok("/api/zones")["zones"][0]["demand"]

    def test_what_the_zone_is_really_doing(self):
        self.assertEqual(self.demand(), "")
        self.assertEqual(self.demand(air_demand=1), "heat")
        self.assertEqual(self.demand(air_demand=0, floor_demand=1), "heat")
        self.assertEqual(self.demand(mode=2), "cool")
        self.assertEqual(self.demand(on=0), "")   # a real gateway reports a demand for some zones that are off
        del gateway.zones[1]["air_demand"], gateway.zones[1]["floor_demand"]
        self.assertIsNone(self.demand(on=1))


class Rooms(AppTest):
    """Zone 3 is an extra air outlet of zone 1."""

    def setUp(self):
        super().setUp()
        gateway.follow = {3: 1}
        self.ok("/api/zones")

    def tick(self, times=1):
        """The background check, long enough after the last command."""
        for _ in range(times):
            self.app._last_write = time.monotonic() - 60
            self.app.monitor_tick()

    def questions(self):
        self.app._page_zones = None
        return [(q["key"], q["main"], q["kind"]) for q in self.ok("/api/zones")["questions"]]

    def group(self):
        self.ok("/api/settings", {"zoneGroups": {"1-3": "1-1"}})

    def by_hand(self, zone, **values):
        """A change made on the wall thermostat."""
        gateway.zones[zone].update(values)
        for copy, main in gateway.follow.items():
            if main == zone:
                gateway.zones[copy].update(values)

    def test_suggested_once_only_one_room_is_possible(self):
        self.tick()
        self.assertEqual(self.questions(), [])      # same values as both rooms
        self.by_hand(1, setpoint=21.0)
        self.tick()
        self.assertEqual(self.questions(), [])      # zone 2 may only be late
        self.tick()
        self.assertEqual(self.questions(), [("1-3", "1-1", "suggest")])

    def test_changing_everything_at_once_proves_nothing(self):
        self.tick()
        self.ok("/api/presets/apply", {"id": "comfort"})
        self.tick(3)
        self.assertEqual(self.questions(), [])

    def test_answers(self):
        self.tick()
        self.by_hand(1, setpoint=21.0)
        self.tick(2)
        self.ok("/api/zones/group", {"key": "1-3", "main": "1-1", "group": False})
        self.tick(2)
        self.assertEqual(self.questions(), [])
        self.ok("/api/zones/group", {"key": "1-3", "main": "1-1", "group": True})
        zones = {z["zoneID"]: z for z in self.app.list_zones()}
        self.assertEqual((zones[3]["partOf"], zones[1]["outlets"], zones[2]["outlets"]), ("1-1", 2, 1))
        self.ok("/api/settings", {"zoneGroups": {}})   # separated again by hand: not suggested again
        self.by_hand(1, setpoint=22.0)
        self.tick(3)
        self.assertEqual(self.questions(), [])

    def test_only_the_main_zone_gets_commands(self):
        self.group()
        self.ok("/api/presets/apply", {"id": "alloff"})
        self.assertEqual({c["zoneID"] for c in gateway.commands}, {1, 2})
        self.assertEqual(gateway.zones[3]["on"], 0)

    def test_outlet_can_not_be_controlled_alone(self):
        self.group()
        for path, body in (("/api/zone", {"systemID": 1, "zoneID": 3, "on": 0}),
                           ("/api/boost", {"key": "1-3", "setpoint": 22, "minutes": 30})):
            code, answer = self.call(path, body)
            self.assertEqual((code, answer["error"]),
                             (400, "No sensor is an outlet of Living room: choose Living room instead"))
        p = self.ok("/api/presets", {"name": "x", "rules": [{"zone": "1-3", "action": "off"}, {"zone": "1-2", "action": "off"}]})
        code, answer = self.call("/api/presets/apply", {"id": p["preset"]["id"]})
        self.assertIn("choose Living room", answer["error"])
        self.assertEqual([gateway.zones[i]["on"] for i in (1, 2, 3)], [1, 0, 1])   # the room itself is not turned off

    def test_outlet_that_stops_following_is_shown_again(self):
        self.group()
        self.tick()
        gateway.follow = {}
        gateway.zones[3]["on"] = 0
        self.tick()
        self.assertEqual(self.app.load_settings()["zoneGroups"], {"1-3": "1-1"})
        self.app._apart["1-3"] -= self.app.APART_SECONDS
        self.tick()
        self.assertEqual(self.app.load_settings()["zoneGroups"], {})
        self.assertEqual(self.questions(), [("1-3", "1-1", "split")])
        self.ok("/api/presets/apply", {"id": "comfort"})
        self.assertEqual(gateway.zones[3]["on"], 1)   # controlled again
        self.ok("/api/zones/group", {"key": "1-3", "main": "1-1", "group": False})
        self.assertEqual(self.questions(), [])

    def test_several_rooms_and_no_chains(self):
        self.ok("/api/settings", {"zoneGroups": {"1-3": "1-1", "1-7": "1-2", "1-8": "1-2"}})
        self.assertEqual(self.call("/api/settings", {"zoneGroups": {"1-3": "1-1", "1-1": "1-2"}})[0], 400)
        self.assertEqual(self.call("/api/settings", {"zoneGroups": {"1-3": "1-3"}})[0], 400)
        self.assertEqual(len(self.app.load_settings()["zoneGroups"]), 3)

    def test_groups_are_in_the_backup(self):
        self.group()
        backup = self.ok("/api/backup")
        self.ok("/api/settings", {"zoneGroups": {}})
        self.ok("/api/backup/restore", backup)
        self.assertEqual(self.app.load_settings()["zoneGroups"], {"1-3": "1-1"})


class History(AppTest):
    def rows(self):
        with closing(self.app.history_db()) as db:
            return db.execute("SELECT zone, temp, setpoint, heat_s, watched_s FROM history ORDER BY t, zone").fetchall()

    def record(self, start, minutes):
        for i in range(minutes):
            self.app.record_history(self.app.list_zones(), start + i * 60)

    def test_five_minutes_become_one_line_per_room(self):
        self.ok("/api/settings", {"zoneGroups": {"1-3": "1-1"}})
        gateway.zones[1]["air_demand"] = 1
        gateway.zones[2]["on"] = 0
        start = int(time.time()) // 300 * 300 - 3600
        self.record(start - 60, 7)   # one minute before, then 5 full minutes, then the next line begins
        self.assertEqual(self.rows()[-2:], [("1-1", 20.0, 20.0, 300.0, 300.0), ("1-2", 19.0, None, 0.0, 300.0)])

    def test_an_outage_is_not_counted(self):
        gateway.zones[1]["air_demand"] = 1
        start = int(time.time()) // 300 * 300 - 7200
        for later in (0, 3600, 3900):
            self.record(start + later, 1)
        self.assertEqual([r[4] for r in self.rows() if r[0] == "1-1"], [0.0, 120.0])

    def test_restart_within_the_same_five_minutes_adds_up(self):
        bucket = {"start": 600, "zones": {"1-1": {"temps": [20.0], "setpoint": 20.0, "heat": 60.0, "cool": 0.0, "watched": 120.0}}}
        self.app._last_prune = time.time()
        self.app.save_history(bucket, time.time())
        self.app.save_history(bucket, time.time())
        self.assertEqual(self.rows(), [("1-1", 20.0, 20.0, 120.0, 240.0)])

    def test_page(self):
        now = int(time.time()) // 300 * 300
        with closing(self.app.history_db()) as db, db:
            db.executemany("INSERT INTO history VALUES ('1-1', ?, 20.5, 21, 150, 0, 300)",
                           [(t,) for t in range(now - 9 * 86400, now, 300)])
        for span, points in (("day", 288), ("week", 336), ("month", 108)):
            h = self.ok(f"/api/history?zone=1-1&range={span}")
            self.assertAlmostEqual(len(h["points"]), points, delta=2)
        h = self.ok("/api/history?zone=1-1&range=week")
        self.assertEqual((h["points"][5]["temp"], h["points"][5]["setpoint"], h["points"][5]["heat"]), (20.5, 21, 900))
        self.assertEqual(h["days"][-1]["date"], datetime.now().strftime("%Y-%m-%d"))
        self.assertAlmostEqual(h["rooms"]["1-1"]["avgHeat"], 12 * 3600, delta=3600)   # a day can last 23 or 25 h
        self.assertEqual(h["rooms"]["1-1"]["days"], 7)
        for bad in ("zone=1-1&range=year", "zone=x", ""):
            self.assertEqual(self.call("/api/history?" + bad)[0], 400)

    def test_old_lines_are_removed(self):
        with closing(self.app.history_db()) as db, db:
            db.execute("INSERT INTO history VALUES ('1-1', 1000, 20, 20, 0, 0, 300)")
        self.app.save_history({"start": int(time.time()), "zones": {}}, time.time())
        self.assertEqual(self.rows(), [])

    def test_damaged_history_starts_again(self):
        (self.data / "history.db").write_bytes(b"not a database, " * 500)
        self.app.monitor_tick()   # never stops the background checks
        self.app.save_history({"start": 600, "zones": {}}, time.time())
        self.assertEqual(self.rows(), [])
        self.assertTrue((self.data / "history.damaged").exists())


class Boost(AppTest):
    def test_boost_and_return(self):
        gateway.zones[1]["on"] = 0
        self.ok("/api/boost", {"key": "1-1", "setpoint": 24, "minutes": 30})
        self.assertEqual((gateway.zones[1]["on"], gateway.zones[1]["setpoint"]), (1, 24))
        self.ok("/api/boost/cancel", {"key": "1-1"})
        self.assertEqual((gateway.zones[1]["on"], gateway.zones[1]["setpoint"]), (0, 20.0))

    def test_failed_boost_puts_the_zone_back(self):
        gateway.zones[1]["on"] = 0
        gateway.refuse = lambda b: "setpoint" in b
        self.assertEqual(self.call("/api/boost", {"key": "1-1", "setpoint": 24, "minutes": 30})[0], 502)
        self.assertEqual(self.ok("/api/zones")["boosts"], {})
        gateway.refuse = lambda b: False
        self.app.check_expired(self.app.BOOST_FILE, "Boost", "ended")
        self.assertEqual((gateway.zones[1]["on"], gateway.zones[1]["setpoint"]), (0, 20.0))
        self.assertEqual(self.app.load_state(self.app.BOOST_FILE), {})

    def test_failed_extension_keeps_the_running_boost(self):
        self.ok("/api/boost", {"key": "1-1", "setpoint": 24, "minutes": 60})
        before = self.file("boosts.json")
        gateway.refuse = lambda b: "setpoint" in b
        self.assertEqual(self.call("/api/boost", {"key": "1-1", "setpoint": 25, "minutes": 120})[0], 502)
        self.assertEqual(self.file("boosts.json"), before)

    def test_outage_at_the_end_is_logged_once(self):
        self.ok("/api/boost", {"key": "1-1", "setpoint": 24, "minutes": 30})
        state = self.file("boosts.json")
        state["1-1"]["until"] = 1
        self.app.save_json(self.app.BOOST_FILE, state)
        gateway.down = True
        for _ in range(5):
            self.app._retry_at.update({k: 0 for k in self.app._retry_at})
            self.app.check_expired(self.app.BOOST_FILE, "Boost", "ended")
        self.assertEqual(len([t for t in self.log() if "failed" in t]), 1)
        gateway.down = False
        self.app._retry_at.update({"1-1": 0})
        self.app.check_expired(self.app.BOOST_FILE, "Boost", "ended")
        self.assertEqual(gateway.zones[1]["setpoint"], 20.0)


class OpenWindow(AppTest):
    def setUp(self):
        super().setUp()
        self.ok("/api/settings", {"window": {"enabled": True, "drop": 1.0}})

    def test_exact_threshold(self):
        gateway.zones[1]["roomTemp"] = 16.4
        self.app.monitor_tick()
        gateway.zones[1]["roomTemp"] = 15.4   # 16.4 - 15.4 < 1.0 in floating point
        self.app.monitor_tick()
        self.assertEqual(gateway.zones[1]["on"], 0)
        self.assertEqual(self.file("windows.json")["1-1"]["restore"], {"on": 1, "setpoint": 20.0})

    def test_lost_sensor_is_not_an_open_window(self):
        self.app.monitor_tick()
        gateway.zones[1]["roomTemp"] = 0
        self.app.monitor_tick()
        self.assertEqual(gateway.commands, [])

    def test_pause_keeps_the_state_from_before_a_boost(self):
        self.ok("/api/boost", {"key": "1-1", "setpoint": 25, "minutes": 60})
        self.app.monitor_tick()
        gateway.zones[1]["roomTemp"] = 18.0
        self.app.monitor_tick()
        self.assertEqual(self.file("windows.json")["1-1"]["restore"], {"on": 1, "setpoint": 20.0})
        self.assertEqual(self.file("boosts.json"), {})


class Schedules(AppTest):
    def add(self, minutes_ago=0, **fields):
        """A schedule planned some minutes ago, created before that."""
        at = datetime.now() - timedelta(minutes=minutes_ago)
        s = self.ok("/api/schedules", {"time": at.strftime("%H:%M"), "days": list(range(7)), "zone": "1-2",
                                       "action": "off", **fields})["schedule"]
        self.app.run_done(s["id"], (at - timedelta(days=1)).timestamp())
        return s

    def test_runs_once(self):
        self.add()
        self.app.run_due_schedules()
        self.app.run_due_schedules()
        self.assertEqual(gateway.commands, [{"systemID": 1, "zoneID": 2, "on": 0}])

    def test_runs_late_after_an_outage(self):
        self.add(minutes_ago=20)
        gateway.down = True
        for _ in range(5):
            self.app.run_due_schedules()
        self.assertEqual(len(self.log()), 1)
        gateway.down = False
        self.app.run_due_schedules()
        self.assertEqual(gateway.zones[2]["on"], 0)
        self.assertIn("20 min late", self.log()[-1])

    def test_runs_late_after_a_restart(self):
        self.add(minutes_ago=20)
        self.restart()
        self.app.run_due_schedules()
        self.assertEqual(gateway.zones[2]["on"], 0)

    def test_too_late_is_reported_not_run(self):
        self.add(minutes_ago=5)
        self.app.CATCH_UP_MINUTES = 2
        self.app.run_due_schedules()
        self.assertEqual(gateway.commands, [])
        self.assertIn("missed", self.log()[-1])

    def test_new_schedule_does_not_run_for_a_time_already_past(self):
        at = datetime.now() - timedelta(minutes=10)
        self.ok("/api/schedules", {"time": at.strftime("%H:%M"), "days": list(range(7)), "zone": "1-2", "action": "off"})
        self.app.run_due_schedules()
        self.assertEqual(gateway.commands, [])

    def test_first_start_after_an_update_does_not_run_old_schedules(self):
        self.add(minutes_ago=20)
        (self.data / "runs.json").unlink()
        self.restart()
        self.app.run_due_schedules()
        self.assertEqual(gateway.commands, [])

    def test_gives_up_when_a_zone_keeps_failing(self):
        self.add()
        gateway.refuse = lambda b: True
        for _ in range(6):
            self.app.run_due_schedules()
        self.assertEqual(len(gateway.commands), 3)
        self.assertIn("failed", self.log()[-1])

    def test_cooling_temperature(self):
        self.add(action="setpoint", setpoint=18, coolSetpoint=26)
        gateway.set_mode(2)
        self.app.run_due_schedules()
        self.assertEqual(gateway.zones[2]["setpoint"], 26)

    def test_bad_entry_does_not_stop_the_others(self):
        good = self.add()
        self.app.save_json(self.app.SCHEDULE_FILE, [{"id": "x", "enabled": True, "days": [0]}, good, "nonsense"])
        self.app.run_due_schedules()
        self.assertEqual(gateway.zones[2]["on"], 0)
        self.assertEqual(len(self.ok("/api/schedules")["schedules"]), 1)
        self.assertTrue((self.data / "schedules.damaged").exists())

    def test_background_loop_survives_errors(self):
        self.app.LOOP_SECONDS = 0.01
        self.app.check_expired = mock.Mock(side_effect=KeyError("boom"))
        self.app.run_due_schedules = mock.Mock(side_effect=[OSError("disk full")] + [None] * 100000)
        threading.Thread(target=self.app.scheduler_loop, daemon=True).start()
        time.sleep(0.5)
        self.assertGreater(self.app.run_due_schedules.call_count, 3)


class Files(AppTest):
    def test_damaged_file_goes_back_to_the_previous_version(self):
        for hour in range(5):
            self.ok("/api/schedules", {"time": f"0{hour}:00", "days": [0], "zone": "all", "action": "off"})
        path = self.data / "schedules.json"
        path.write_text(path.read_text()[:200])
        self.ok("/api/schedules", {"time": "08:00", "days": [1], "zone": "all", "action": "off"})
        self.assertEqual(len(self.app.load_schedules()), 5)   # 4 in the previous version + the new one
        self.assertTrue((self.data / "schedules.damaged").exists())

    def test_restore_without_address_keeps_the_current_one(self):
        self.restart(AIRZONE_IP="")
        self.ok("/api/settings", {"window": {"enabled": False}})
        backup = self.ok("/api/backup")
        self.ok("/api/backup/restore", backup)
        self.ok("/api/settings", {"airzoneIp": "127.0.0.1", "airzonePort": gateway.port})
        backup["settings"]["airzoneIp"] = ""   # as saved by the first version
        self.ok("/api/backup/restore", backup)
        self.assertEqual(self.app.load_settings()["airzoneIp"], "127.0.0.1")
        self.assertEqual(self.app.load_settings()["airzonePort"], gateway.port)

    def test_bad_backup_changes_nothing(self):
        self.ok("/api/presets")
        self.ok("/api/settings", {"zoneNames": {"1-1": "Lounge"}})
        backup = self.ok("/api/backup")
        backup["presets"], backup["settings"]["airzoneIp"] = [], "not an address!"
        self.assertEqual(self.call("/api/backup/restore", backup)[0], 400)
        self.assertEqual(len(self.app.load_presets()), 4)
        self.assertEqual(self.app.load_settings()["zoneNames"], {"1-1": "Lounge"})

    def test_environment_address_is_not_stored(self):
        self.ok("/api/settings", {"window": {"enabled": True}, "airzoneIp": "127.0.0.1", "airzonePort": gateway.port})
        self.assertNotIn("airzoneIp", self.file("settings.json"))
        with mock.patch.dict(os.environ, {"AIRZONE_IP": "192.0.2.9"}):
            self.assertIn("192.0.2.9", self.app.base_url())
            self.ok("/api/settings", {"airzoneIp": "192.0.2.7"})
            self.assertIn("192.0.2.7", self.app.base_url())
            self.ok("/api/settings", {"airzoneIp": ""})
            self.assertIn("192.0.2.9", self.app.base_url())


class Security(AppTest):
    def refused(self, **headers):
        return self.call("/api/zone", {"systemID": 1, "zoneID": 1, "on": 0}, **headers)[0] == 403

    def test_other_websites_are_refused(self):
        self.assertTrue(self.refused(Origin="https://evil.example"))
        self.assertTrue(self.refused(Origin="null"))
        self.assertTrue(self.refused(Origin="http://evil.example:8080", Host="evil.example:8080"))   # DNS rebinding
        self.assertEqual(gateway.commands, [])

    def test_own_page_and_scripts_are_accepted(self):
        self.assertFalse(self.refused())
        for host in ("192.0.2.1:8080", "nas:8080", "nas.local:8080", "nas.tail1234.ts.net:8080", "[::1]:8080"):
            self.assertIsNone(self.app.refuse_origin({"Origin": f"http://{host}", "Host": host}), host)
        proxy = {"Origin": "https://heating.example.com", "Host": "127.0.0.1:8080"}
        self.assertIsNone(self.app.refuse_origin({**proxy, "Sec-Fetch-Site": "same-origin"}))
        self.app.ALLOWED_HOSTS.add("heating.example.com")
        self.assertIsNone(self.app.refuse_origin(proxy))

    def test_large_request_is_refused(self):
        self.assertEqual(self.call("/api/zone", {"x": "a" * (self.app.MAX_BODY + 1)})[0], 413)


class Startup(unittest.TestCase):
    def test_starts_with_output_in_a_file_and_no_address(self):
        """On Windows, "→" used to stop the app when its output went to a file."""
        code = ("import importlib.util, os, sys, threading\n"
                "spec = importlib.util.spec_from_file_location('server', sys.argv[1])\n"
                "app = importlib.util.module_from_spec(spec); spec.loader.exec_module(app)\n"
                "real = app.ThreadingHTTPServer\n"
                "app.ThreadingHTTPServer = lambda a, h: real(('127.0.0.1', 0), h)\n"
                "threading.Timer(1, lambda: (sys.stdout.flush(), os._exit(7))).start()\n"
                "app.main()\n")
        with tempfile.TemporaryDirectory() as folder:
            env = {**os.environ, "AIRZONE_IP": "", "SCHEDULE_FILE": str(Path(folder) / "schedules.json"),
                   "PYTHONIOENCODING": "cp1252"}
            r = subprocess.run([sys.executable, "-c", code, str(SERVER)], capture_output=True, env=env, timeout=30)
        self.assertEqual(r.returncode, 7, r.stderr.decode(errors="replace"))
        self.assertIn("Settings → Thermostat", r.stdout.decode("utf-8"))


if __name__ == "__main__":
    unittest.main()
