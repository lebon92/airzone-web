"""A simulated Airzone gateway for tests (never contacts a real one).

It copies what a real gateway was seen doing:
- "all systems" (systemID 0) can be refused with an error 500;
- after a command it shows the new value at once, then the OLD value, and only
  later the new one for good;
- one room can have several zones: the extra ones ignore commands and copy the
  main one (see follow);
- zones without a sensor report a room temperature of 0.

Run it alone to try the page:  python tests/mock_gateway.py [port]
"""
import json
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer


class MockGateway:
    def __init__(self, port=0, echo=0.05, settle=0.2):
        self.echo, self.settle = echo, settle   # seconds: new value shown until, then old value until
        self.lock = threading.Lock()
        self.reset()
        gateway = self

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def answer(self, code, obj):
                data = json.dumps(obj).encode()
                self.send_response(code)
                self.send_header("Content-Length", str(len(data)))
                try:
                    self.end_headers()
                    self.wfile.write(data)
                except ConnectionError:
                    pass   # the app gave up waiting

            def do_POST(self):
                self.answer(*gateway.read(self.body()))

            def do_PUT(self):
                self.answer(*gateway.write(self.body()))

            def body(self):
                body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
                gateway.hang.wait()
                return body

        self.server = ThreadingHTTPServer(("127.0.0.1", port), Handler)
        self.port = self.server.server_port
        threading.Thread(target=self.server.serve_forever, daemon=True).start()

    def reset(self):
        self.down = False              # answer everything with an error
        self.hang = threading.Event()  # clear() it to stop answering at all
        self.hang.set()
        self.all_systems = False
        self.ignore = lambda body: False   # commands accepted but not applied
        self.refuse = lambda body: False   # commands answered with an error
        self.follow = {}               # zone -> the zone it copies
        self.commands, self.reads = [], []
        self.changing = {}             # (zone, param) -> (old value, time of the command)
        self.zones = {i: {"systemID": 1, "zoneID": i, "name": name, "on": 1, "minTemp": 15, "maxTemp": 30,
                          "setpoint": 20.0, "roomTemp": room, "mode": 3, "humidity": 0, "units": 0, "air_demand": 0, "floor_demand": 0}
                      for i, name, room in ((1, "Living room", 20.0), (2, "Bedroom", 19.0), (3, "No sensor", 0))}
        self.zones[1]["modes"] = [1, 4, 2, 3, 5]

    def set_mode(self, mode):
        for z in self.zones.values():
            z["mode"] = mode

    def read(self, body):
        with self.lock:
            self.reads.append(body)
            if self.down:
                return 500, {"errors": [{"error": "down"}]}
            if body["systemID"] == 0 and not self.all_systems:
                return 500, {"errors": [{"error": "systemid out of range"}]}
            zones = [dict(z) for z in self.zones.values()]
            for z in zones:
                for name in ("on", "setpoint", "mode"):
                    old, at = self.changing.get((z["zoneID"], name), (None, 0))
                    if self.echo <= time.monotonic() - at < self.settle:
                        z[name] = old
            return 200, {"systems": [{"data": zones}]} if body["systemID"] == 0 else {"data": zones}

    def write(self, body):
        with self.lock:
            self.commands.append(body)
            if self.down or self.refuse(body):
                return 500, {"errors": [{"error": "refused"}]}
            if body["zoneID"] not in self.follow and not self.ignore(body):
                zone = self.zones[body["zoneID"]]
                name = next(k for k in body if k not in ("systemID", "zoneID"))
                self.changing[body["zoneID"], name] = (zone[name], time.monotonic())
                zone[name] = body[name]
                for copy, main in self.follow.items():
                    if main == body["zoneID"]:
                        self.changing[copy, name] = (self.zones[copy][name], time.monotonic() - self.echo)
                        self.zones[copy][name] = body[name]
            return 200, {"data": [body]}


if __name__ == "__main__":
    gw = MockGateway(int(sys.argv[1]) if len(sys.argv) > 1 else 3000, echo=0.7, settle=3.0)
    print(f"Simulated gateway: http://127.0.0.1:{gw.port}  (Ctrl+C to stop)")
    threading.Event().wait()
