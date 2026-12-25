# CLAUDE.md: technical notes

Notes for contributors and AI coding assistants (Claude Code reads this file
automatically). Read it before changing `server.py`. User documentation is in
`README.md`.

## Design principles

- **Local API only.** The app talks to the Airzone gateway on the local
  network; no Airzone Cloud account. The Local API has no authentication or
  TLS, so the app must never encourage exposing it or the app to the
  internet: remote access is via a VPN (Tailscale, WireGuard…).
- **One file, Python standard library only** (`http.server`, `urllib`,
  `threading`, `json`, `sqlite3`). No dependencies, no build step. Keep it that way.
- Everything that must happen without a browser open (schedules, boost end,
  window pauses) runs in a **background thread on the server**.
- Fonts (Big Shoulders Display for numerals, Onest for UI, both OFL 1.1, from
  @fontsource) are **embedded as base64** in `FONTS` and served at
  `/fonts/<name>.woff2`, so the page works without internet access.
- The HVAC can be **reversible** (heating in winter, cooling in summer); any
  temperature logic must handle both directions.
- UI text is English, sentence case, plain words.

## Layout of `server.py`

config/constants → file helpers → Airzone client → commands (send, confirm)
→ zones and rules → temporary states (boost/window) → boost → open-window detection → presets → schedules →
settings/backup → background loop → HTTP handler → `PAGE` (HTML/CSS/JS as one
raw string) → `FONTS` → `main()`.

## Airzone Local API (as used)

- Read: `POST {base}/hvac` with `{"systemID":0,"zoneID":0}` (all systems,
  response `{"systems":[{"data":[zones]}]}`); falls back to
  `{"systemID":1,"zoneID":0}` (response `{"data":[zones]}`). Some gateways
  refuse system 0 with a 500: only system 1 is then asked for an hour. A gateway
  that has answered system 0 never falls back.
- Write: `PUT {base}/hvac` with `{"systemID":s,"zoneID":z, <param>: value}`.
  Params used: `on` (0/1), `setpoint` (float), `mode` (int).
- Zone fields used: `systemID, zoneID, name, on, roomTemp, setpoint, minTemp,
  maxTemp, mode, modes, humidity, air_demand, floor_demand`. A demand can be
  reported for a zone that is off: use `zone_demand()`. Celsius only, `MIN_TEMP`–`MAX_TEMP`
  (15–30); `minTemp`/`maxTemp` can be narrower and depend on the mode.
  `roomTemp` 0 means no sensor, never a real temperature.
- Modes: 1 Stop, 2 Cooling, 3 Heating, 4 Fan, 5 Dry, 7 Auto. The mode is
  system-wide and set on the main zone; only zones with a `modes` list get a
  mode selector.
- Zone key everywhere: `"systemID-zoneID"`, e.g. `"1-2"`.
- `base_url()` comes from settings (IP/port), falling back to the
  `AIRZONE_IP` / `AIRZONE_PORT` env vars. There is **no default IP**: with none
  set it raises `NO_ADDRESS`, which the page shows as a setup message.

### Request queue and spacing
- Gateways can drop a command that arrives while the previous one is still
  being applied. **All** requests go through `airzone_request()`, which holds
  `_api_lock` (one request at a time); after any PUT, the next request waits
  `WRITE_GAP` seconds (default 1.0, env var).
- All writes go through **`send_commands([(key, {on, mode, setpoint})])` then
  `confirm()`** (`change_zone()` does both for one zone), with **one parameter
  per PUT**: turning on → on, mode, setpoint; turning off (`on=0`) → mode,
  setpoint, then on. Never PUT several parameters in one body, and never call
  `airzone_request("PUT", …)` directly.
- **Reading back** (measured on a real gateway): the new value shows at once,
  the OLD one from about 0.7 to 3 s, then the new one for good. So `confirm()`
  first reads after `CONFIRM_DELAY`, gives up on an attempt after
  `CONFIRM_TIMEOUT`, and resends only what is missing. Until then `_expected`
  makes `list_zones()` return what was sent.
- **Extra outlets** (several air outlets in one room): no sensor, commands
  ignored, main zone copied (on, setpoint and mode) within about 3 s. The gateway
  doesn't say which zone they belong to, and equal values prove nothing (two
  rooms are often at the same temperature), so **the user confirms**:
  - `zoneGroups` {outlet: main}, no chains. `list_zones()` adds `partOf`,
    `partOfName` and, on the main zone, `outlets`. Outlets get no command, no
    boost, no window detection and no history.
  - `learn_groups()` (each sample): a suggestion needs exactly one room that
    never differed twice in a row, and that changed together with the outlet
    while the outlet got no command. An outlet that differs from its room for
    `APART_SECONDS` is separated (`splitZones`). `notGrouped` = refused.
  - Not grouped yet: `follows_another()` avoids a false "ignored" error.
- A preset over N zones takes about N seconds per parameter + 3 s; the HTTP
  request waits for it.
- `GatewayDown` = unreachable, try later. `CommandError` = refused or ignored.
- **Locks**: `_op_lock` for a whole action (read, send, confirm, save state),
  taken before `_lock`, never after. Manual changes confirm outside it.
- `fetch_for_page()`: pages asking at the same time share one answer.

### Remembered and offline zones
- `merge_known()` keeps every zone ever seen in `_known`, persisted to
  `zones.json` as `[{key, data, lastSeen}]` in first-seen order. Saved at once
  when a zone appears or drops out, otherwise every 5 minutes.
- A known zone missing from the gateway's answer is returned with its last
  data plus `offline: true` and `lastSeen` ("HH:MM", or "6 Nov HH:MM");
  `_offline` holds the offline keys.
- `list_zones(strict=True)` (used before acting) raises if the gateway is
  unreachable. `list_zones(strict=False)` (used by `/api/zones` and
  `/api/settings`) returns `(zones, error)`, with every remembered zone offline
  when the gateway is down; it raises only if nothing is remembered.
- `list_zones()` also applies display names (`zoneNames`), order
  (`zoneOrder`; unknown zones last) and `hidden` flags. Use it everywhere
  except the connection test.
- Offline handling: `apply_rules()` skips offline zones and returns their names
  (reported as "skipped, offline: …"); a single-zone schedule on an offline
  zone raises (logged as failed); `start_boost` refuses; `monitor_tick`
  ignores them; `check_expired` leaves a boost/pause on an offline zone until
  it reconnects, then restores it. `/api/zones/forget` only accepts offline
  zones.

## Data files (in `DATA_DIR`, `/data` in Docker)

- `schedules.json`: `[{id, enabled, time "HH:MM", days [0=Mon..6], zone
  ("all"|key), zoneName, action ("on"|"off"|"setpoint"|"preset"),
  setpoint|null, coolSetpoint|null, presetId?}]`
- `presets.json`: `[{id, name, rules:[{zone, zoneName, action, setpoint,
  coolSetpoint}]}]`; defaults comfort/night/away/alloff are created if the file is
  missing. `coolSetpoint` replaces `setpoint` when the zone's mode is Cooling.
- `settings.json`: `{airzoneIp, airzonePort, zoneNames{key:alias},
  zoneOrder[keys], hiddenZones[keys], window{enabled, drop, minutes, pause,
  zones{key:bool}}}`, merged over `default_settings()`. An address equal to
  `AIRZONE_IP`/`AIRZONE_PORT` is not stored.
- `boosts.json` / `windows.json`: `{key: {name, until (epoch), restore{on,
  setpoint}, setpoint? (boost), drop? + direction? (window)}}`.
- `zones.json`: remembered zones (above).
- `history.db`: SQLite, one line per room every `HISTORY_STEP` (5 min): average
  temperature, target (NULL when off), seconds asking for heat / cooling, seconds
  recorded. Written by `record_history()`, read by `history_for_page()`. Always
  close connections (`closing`), or Windows keeps the file locked.
- `runs.json`: `{schedule id: planned time (epoch) of the last run dealt with}`.
- Writes are atomic (tmp + fsync + replace). Schedules, presets and settings
  keep a `.bak`, used when the file is damaged. `keep_valid()` leaves out entries
  the app can't use. Shared lock: `_lock` (RLock).
- Backup/restore (`/api/backup`) covers settings, presets and schedules only.

## Behaviour rules (keep consistent)

- `apply_rules()` (schedules and presets) ends any boost or window pause on the
  zones it touches, **without restoring**.
- A manual change (`update_zone`) of `on`/`setpoint` ends a window pause only;
  a boost continues and restores at its end.
- `begin_state()` saves a boost or pause **before** its commands are sent, and
  keeps the **original** restore state if one is already running. If the
  commands fail, `fail_state()` brings back the previous one or lets the
  background loop put the zone back.
- Presets apply "all" rules first, then single-zone rules.
- **Hidden zones are display-only**: the page removes them from the Zones
  screen and from zone pickers (except where a rule already uses them); server
  logic and "All zones" actions still include them.
- Window detection (`monitor_tick`, every `SAMPLE_SECONDS`=60):
  `zone_direction()` returns "heat" (on + mode 3) or "cool" (on + mode 2);
  Auto, Fan, Dry, Stop and offline zones are not watched. History is in
  memory (`_history`, `_directions`), window = setting `minutes`. Change the
  wrong way: heat → max(history) − latest; cool → latest − min(history).
  History resets when the direction changes and on restart. Triggers when
  enabled, zone watched (default true), change ≥ threshold (setting key is
  named `drop` for compatibility) and not in `_cooldown` (15 min after a pause
  ends or is resumed).
- Background loop every `LOOP_SECONDS`=20: expire boosts and pauses, sample
  temperatures when due, run due schedules. Each step is protected: an error
  never stops the loop.
- `run_due_schedules()`: a run waits up to `CATCH_UP_MINUTES` while the gateway
  is down; other failures are tried 3 times. New or edited schedules only count
  from the current minute on.
- Activity log (`_activity`, last 30 entries, in memory) is shown in the
  Schedule tab.

## HTTP API

GET: `/api/history?zone=1-3&range=day|week|month`, `/` page, `/fonts/<name>.woff2`, `/api/zones` (zones, gatewayError,
boosts, windows), `/api/presets`, `/api/schedules` (+ activity, server time),
`/api/settings` (settings, zones, monitor readings, windows), `/api/backup`
(attachment).

POST: `/api/zone` (manual change), `/api/zones/forget`, `/api/zones/group {key, main, group}`, `/api/presets`,
`/api/presets/delete`, `/api/presets/apply` (returns `skipped`),
`/api/boost {key, setpoint, minutes ∈ 30/60/120/180}`, `/api/boost/cancel`,
`/api/window/resume`, `/api/schedules`, `/api/schedules/delete`,
`/api/schedules/run`, `/api/settings` (partial update, validated by
`clean_settings`), `/api/settings/test`, `/api/backup/restore`.
A POST whose `Origin` is not the app's own page is refused with 403
(`refuse_origin`). Errors: 400 for validation, 502 for gateway problems, JSON `{"error": "..."}`.

## Front end (inside `PAGE`)

- Vanilla JS, four tabs (`zonesTab`, `presetsTab`, `schedTab`, `settingsTab`).
  Polls every 15 s for the visible tab; skips the Zones refresh while the user
  is adjusting a setpoint, a change is being sent, or the boost panel or mode
  menu is open. Every change goes through `change()`; `load()` drops an answer
  that is older than the last change.
- Always escape server data with `esc()` when building HTML.
- Theme: an inline head script sets `html[data-mode]` (auto/light/dark, from
  `localStorage.mode`) and `html[data-scheme]` (light/dark, resolved with
  `prefers-color-scheme` when auto). CSS variables live on `:root` (dark) and
  `:root[data-scheme="light"]`. Wrap localStorage access in try/catch.
- `activity(z)` gives the state text and card class from the demand.
- History screen (`historyTab`, no tab of its own): charts are plain SVG, room
  line in text colour, `--heat-fill`/`--cool-fill` for demand. Always keep the
  legend, tooltip (pointer and arrow keys) and table.
- Card state classes `idle`, `heat`, `cool`, `off`, `boosted`, `paused`, `offline`
  drive the glow (`--glow`) and the state label colour.
- The glass look relies on `backdrop-filter`, with an `@supports not` fallback.
  Preset chips deliberately have no backdrop-filter (it draws a dark box inside
  the scrolling row).

## Tests

- `python -m unittest discover tests` (standard library only, about 30 s; one
  class: `cd tests && python -m unittest test_server.Boost`). Add a test for
  every bug fixed.
- `tests/mock_gateway.py` behaves like a real gateway (delayed values, refused
  "all systems", zones that copy another). Run it alone to try the page:
  `python tests/mock_gateway.py 3000`, then start the app with
  `AIRZONE_IP=127.0.0.1`.
- Check the page at 390×844 in light and dark.
- Never put a real gateway address, zone names or data files in the repository.

## Ideas not built yet

Smart start (learn from the history how fast each room
warms up, and start early enough); showing the zones' `errors`; installable PWA with
home-screen shortcuts; notifications (e.g. ntfy) for gateway offline, frost
risk, open window, failed schedule; holiday mode; per-zone temperature limits;
option to exclude hidden zones from "All zones"; undo after a preset; weekly
schedule grid; a seasonal heat/cool autopilot; using Fan mode to even out temperatures between rooms; Dry instead
of Cool on humid days (needs thermostats that measure humidity); per-room insulation report from overnight temperature
changes; electricity-tariff-aware pre-heating/pre-cooling; translations.
