# Airzone Web

A self-hosted web app to control an **Airzone** zoned HVAC system (heating and
cooling) from your phone or computer. It talks to the Airzone gateway on your
home network through its **Local API**, so it needs no cloud account and no
subscription. On top of basic control it adds presets, boost, schedules and
open-window detection.

> **Unofficial project.** Not affiliated with or endorsed by Airzone. Use at
> your own risk.

<p align="center">
  <img src="docs/zones-dark.png" width="200" alt="Zones screen, dark mode">
  <img src="docs/history-dark.png" width="200" alt="History screen: temperature, target and heating demand of a room">
  <img src="docs/schedule-dark.png" width="200" alt="Schedule screen">
  <img src="docs/zones-light.png" width="200" alt="Zones screen, light mode">
</p>
<p align="center"><sub>Screenshots made with a simulated home.</sub></p>

- One Python file, **standard library only**: nothing to install besides Python
  or Docker.
- Phone-friendly "liquid glass" interface, light and dark.
- Everything automatic (schedules, boost end, window pauses) runs on the
  server, so it works even when your phone is off.

---

## Features

| Screen | What you can do |
|---|---|
| **Zones** | See each zone's room temperature and humidity, and whether it is really heating or already at temperature; turn it on/off; set the target temperature; change the mode (on the main zone). One-tap preset buttons. **Boost** a zone for 30 min to 3 h, after which it goes back exactly as it was. |
| **History** | Temperature and target of each room over a day, a week or a month, and how long it asked for heating or cooling each day. |
| **Presets** | Named sets of actions, e.g. *Comfort* = all zones on at 21 °C. Comes with Comfort, Night, Away and All off; create your own. |
| **Schedule** | Run an action at a set time on chosen days: apply a preset, turn on (optionally at a temperature), turn off, or change the temperature. Activity log. |
| **Settings** | Light / dark / automatic appearance; open-window detection; zone order, names and hiding; gateway address; backup and restore. |

Also:
- **Open-window detection** for both seasons: pauses a zone whose temperature
  falls fast while heating, or rises fast while cooling, then puts it back.
- **Offline zones stay visible**, marked offline with their last reading (e.g.
  when a zone thermostat's batteries run out).
- **Commands are queued and spaced out** (1 s apart by default), because the
  gateway can ignore a command that arrives too soon after the previous one.
- **Every change is checked**: the app reads the zones back about 3 seconds
  later, sends an ignored change again, and tells you if it still didn't work.
- **Late rather than never**: a schedule missed because the gateway or the app
  was down runs when it is back, up to 2 hours late.

## Requirements

- An Airzone system with a gateway that exposes the **Local API** on your
  network (port 3000), e.g. an Airzone Webserver or Aidoo. Some gateways need
  a recent firmware for the Local API (3.1.6 or later has been reported).
- A computer that stays on, on the same network: a Raspberry Pi, a NAS, an old
  PC, a virtual machine…
- **Docker** (recommended) or **Python 3.9+**.

Check that your gateway answers before going further (replace the IP with
your gateway's address, which you can find in your router's device list):

```bash
curl -X POST http://192.168.1.50:3000/api/v1/hvac -d '{"systemID":1,"zoneID":0}'
```

You should get JSON listing your zones (`"name"`, `"roomTemp"`, `"setpoint"`…).

## Quick start with Docker

1. Download this repository (green **Code** button → **Download ZIP**, or
   `git clone`) onto the machine that will run the app.
2. Open `compose.yaml` and set:
   - `TZ` to your time zone (e.g. `Europe/Paris`, `America/New_York`).
     Schedules use it.
   - `AIRZONE_IP` to your gateway's IP address. Optional: you can also enter
     it later in the app under **Settings → Thermostat connection**.
3. In that folder, run:

   ```bash
   docker compose up -d --build
   ```

4. Open `http://<machine-ip>:8080` in a browser.

Your data (schedules, presets, settings) is kept in the `data/` folder next to
`compose.yaml`.

**Update** to a newer version: replace `server.py` (or download the new
release), then run `docker compose up -d --build` again. Your data is kept.

## Running without Docker

```bash
AIRZONE_IP=192.168.1.50 python3 server.py
```

Then open `http://localhost:8080`. Data is saved next to `server.py`. On
Windows (PowerShell): `$env:AIRZONE_IP="192.168.1.50"; python server.py`.

## Access from outside your home

**Do not expose this app or the Airzone gateway to the internet** (no port
forwarding). Neither has a login, and the gateway's Local API has no
authentication or encryption at all.

Use a private VPN instead. [Tailscale](https://tailscale.com) is the easiest:
install it on the machine running the app and on your phone, sign in to the
same account, and open `http://<machine-name>:8080` from anywhere. WireGuard
or your router's built-in VPN work too.

---

## Using the app

### Presets
Tap a preset at the top of **Zones**, or **Apply** in **Presets**. Each preset
line is a zone (or *All zones*), an action (Turn on, Turn off, Set
temperature) and a temperature, with an optional second one used while the
system is **cooling** (e.g. *Away* = 16° when heating, 28° when cooling; leave it
empty to use the same one). *All zones* lines run first, so a line for a
single zone can override them.

### Boost
On a zone, tap **Boost**, pick a temperature and a duration (30 min, 1 h, 2 h
or 3 h). When it ends, or when you tap **Stop**, the zone returns to exactly
how it was.

### Schedules
Each schedule has a time, days (shortcuts: Weekdays, Weekend, Every day) and an
action. They follow the server's clock, so set `TZ` correctly. If the gateway
or the app is down at that moment, the schedule runs as soon as possible, up to
2 hours late (`CATCH_UP_MINUTES`); after that it is logged as missed.

### Temperatures
In °C, from 15 to 30°. A zone's own limits, set in the Airzone app, can be
narrower; the app then uses the nearest temperature the zone accepts.

### Rooms with several air outlets
Airzone can list each outlet as a zone. The extra ones have no sensor, ignore
commands and copy the main zone. The app can show them as one room, which then
gets a single card and a single command:
- **Suggested:** after you change a room's temperature on its own, the app
  notices which zones follow it and asks whether they are one room. Nothing
  changes until you say yes.
- **By hand:** in **Settings → Zones**, choose the main zone under **Part of**.

A preset or schedule made for an extra outlet shows a warning until you edit it.
If an outlet stops doing the same as its room for 5 minutes, it is shown and
controlled separately again, and the app tells you.

### History
Tap **History** on a zone. The app records every room from the moment this
version starts, one line every 5 minutes, and keeps 400 days (`HISTORY_DAYS`),
about 25 MB a year for 6 rooms. "Asking for heat" is what the thermostat
reports; it isn't a measure of the energy used. The history is not part of the
backup file: copy `history.db` to keep it.

### Open-window detection
Off by default; turn it on in **Settings**.

| Setting | Default | Meaning |
|---|---|---|
| Change of | 1.0° | How much the temperature must fall (heating) or rise (cooling)… |
| Within | 10 min | …in how long, to count as an open window |
| Pause | 20 min | How long the zone stays off |

Only zones that are on and in **Heating** or **Cooling** mode are watched.
Each zone shows a live reading (e.g. *Heating. Live: −0.4°*). To tune the
threshold, open a window with detection off, watch the reading, and set the
threshold a little below what you saw. After a pause, a zone is ignored for 15
minutes while it recovers.

### What happens when actions overlap
- A schedule or preset that changes a zone ends its boost or window pause; the
  new setting stays.
- A manual on/off or temperature change ends a window pause; a boost keeps
  running and still restores at the end.
- While a zone is **offline**, presets and *All zones* schedules skip it (and
  say so), a schedule for that zone alone is logged as failed, and Boost is
  refused. A boost or pause that ends while it's offline waits until it
  reconnects.

### Settings
- **Appearance:** Automatic (follows your device), Light or Dark. Saved per
  device.
- **Zones:** reorder with ↑ / ↓, hide zones from the Zones screen (display only:
  *All zones* actions still include them), rename them for this app, and
  forget a zone that is permanently gone.
- **Thermostat connection:** gateway IP and port, with a **Test** button. Once
  saved here, it takes priority over `AIRZONE_IP`. Empty the field and save to
  go back to `AIRZONE_IP`.
- **Backup:** download settings, presets and schedules as one JSON file, and
  restore it later (also on a new install).

---

## Configuration

Environment variables (set them in `compose.yaml` under `environment`):

| Variable | Default | Notes |
|---|---|---|
| `AIRZONE_IP` | *(none)* | Gateway IP. Can also be set in Settings, which then takes priority. |
| `AIRZONE_PORT` | `3000` | Local API port |
| `PORT` | `8080` | Port the app listens on |
| `TZ` | system | Time zone used by schedules |
| `SCHEDULE_FILE` | `schedules.json` next to `server.py` (`/data/schedules.json` in Docker) | |
| `DATA_DIR` | folder of `SCHEDULE_FILE` | Where the other data files go |
| `SAMPLE_SECONDS` | `60` | How often temperatures are read for window detection |
| `LOOP_SECONDS` | `20` | How often schedules, boosts and pauses are checked |
| `WRITE_GAP` | `1.0` | Seconds to wait after each command sent to the gateway. Raise it if some changes are ignored. |
| `CONFIRM_DELAY` | `3` | Seconds to wait before reading a change back |
| `CONFIRM_TIMEOUT` | `8` | Seconds after which a change counts as ignored |
| `COMMAND_RETRIES` | `2` | How many times an ignored change is sent again |
| `CATCH_UP_MINUTES` | `120` | How late a missed schedule may still run |
| `HISTORY_DAYS` | `400` | How many days of history are kept |
| `ALLOWED_HOSTS` | *(none)* | Only needed behind a reverse proxy: the name(s) you open the app with, separated by commas, e.g. `heating.example.com` |

### Data files

| File | Contents |
|---|---|
| `schedules.json` | Schedules |
| `presets.json` | Presets (four defaults created on first start) |
| `settings.json` | Gateway address, zone names / order / hidden, window detection settings |
| `boosts.json`, `windows.json` | Boosts and window pauses currently running |
| `zones.json` | Every zone seen, with its last readings (keeps offline zones visible) |
| `runs.json` | When each schedule last ran, to notice missed ones |
| `history.db` | Temperatures and heating demand (SQLite) |
| `*.bak`, `*.damaged` | Previous version of a file, used if it gets damaged; copy of a damaged file |

## Troubleshooting

| Problem | What to check |
|---|---|
| "No thermostat address set yet" | Enter the gateway IP in **Settings → Thermostat connection**, or set `AIRZONE_IP`. |
| "Thermostat unreachable" | Is the gateway's IP still the same? (Give it a fixed IP / DHCP reservation in your router.) Run the `curl` test above from the machine running the app. `docker compose logs` shows errors. |
| The `curl` test fails | The Local API may need a firmware update of the gateway. Some users report the gateway stops answering locally when it loses internet access. |
| One zone shows "Offline" | That zone's thermostat isn't answering the gateway: check its batteries and radio range. |
| "The thermostat ignored the change" | Increase `WRITE_GAP` (e.g. `"2"`), then `docker compose up -d`. |
| "Add that name to the ALLOWED_HOSTS setting" | The app only accepts changes from its own page. If you open it through a domain name, set `ALLOWED_HOSTS` to that name. |
| Schedules run at the wrong hour | Set `TZ` in `compose.yaml`, then `docker compose up -d`. |

## How it works

`server.py` is a small HTTP server (Python standard library) that:
- reads zones with `POST /api/v1/hvac {"systemID":0,"zoneID":0}` (falling back
  to `systemID 1`) and changes them with `PUT /api/v1/hvac`, one parameter per
  request (`on`, `mode`, `setpoint`);
- runs a background loop for schedules, boost and pause expiry, and
  temperature sampling;
- serves the whole web page (HTML, CSS, JS and the two fonts) from the same
  file, so it works without internet access.

It has been tested against a simulated gateway and used on one real Airzone
installation. Airzone systems vary, so reports of what works (or doesn't) on
yours are very welcome: please open an issue.

## Contributing

Issues and pull requests are welcome. Please keep it a single file with no
dependencies. `CLAUDE.md` contains technical notes on the design. Run the tests
(they use a simulated gateway) with `python -m unittest discover tests`.

## License and credits

- Code: [MIT License](LICENSE).
- Fonts embedded in `server.py`: **Big Shoulders Display** and **Onest**, both
  under the SIL Open Font License 1.1 (via the @fontsource packages).
- Airzone is a trademark of its owner. This project is independent and not
  affiliated with Airzone.
