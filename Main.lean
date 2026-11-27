import OeisA288668Lean

def main : IO Unit := do
  for n in [0, 1, 2, 3, 4, 5, 6] do
    IO.println s!"a({n}) = {(iterateStep n).length}"
