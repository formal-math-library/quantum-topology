/-
Data of the scan of the diagram with 38 crossings, part 21.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data20

/-!
# Data of the scan of the counterexample, part 21

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 33 to 34 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 33. -/
noncomputable def step33 : Step where
  points := [62, 64, 67]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10a1c38109f06]))
    (.tip ([0xea1c38109f06])))) (.fork (.fork (.tip ([0xea1c38109f06])) (.tip ([0xea1c38109f06])))
    (.fork (.tip ([0x761c38109f06])) (.tip ([0x10a1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0xea1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x761c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x761c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x761c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06]))))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0xea1c38109f06]))
    (.tip ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip ([0xea1c38109f06]))))) (.fork
    (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip
    ([0xea1c38109f06])) (.tip ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10a1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x761c38109f06])))) (.fork (.fork (.tip ([0xea1c38109f06])) (.tip
    ([0x10a1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06]))))) (.fork
    (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06]))) (.tip ([0x10a1c38109f06]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x761c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0xea1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10e1c38109f06])) (.tip ([0x761c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x761c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0xea1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x761c38109f06])))) (.fork (.fork (.tip ([0xea1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork
    (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0xea1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0xea1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x761c38109f06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0xea1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x761c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0xea1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.tip ([0x10e1c38109f06])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0xea1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x761c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0x761c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0xea1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x761c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0xea1c38109f06]))
    (.tip ([0xea1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x761c38109f06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0xea1c38109f06])) (.tip ([0x10e1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0xea1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0xea1c38109f06]))) (.tip
    ([0x10e1c38109f06]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x10e1c38109f06]))
    (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))))
    (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip
    ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0xea1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x761c38109f06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0xea1c38109f06])) (.tip ([0x761c38109f06]))) (.fork
    (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.tip ([0x10a1c38109f06])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x761c38109f06]))
    (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))))
    (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip
    ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x761c38109f06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x761c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0xea1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.tip
    ([0x10e1c38109f06]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0xea1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x761c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0xea1c38109f06])))) (.fork (.fork (.tip ([0xea1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork
    (.tip ([0x10e1c38109f06])) (.tip ([0xea1c38109f06])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x761c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x761c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0xea1c38109f06])) (.tip ([0x761c38109f06]))) (.fork (.tip ([0xea1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0xea1c38109f06]))))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06]))
    (.tip ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10a1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))))) (.fork
    (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x761c38109f06]))) (.fork (.tip
    ([0x10a1c38109f06])) (.tip ([0xea1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0x10e1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip ([0xea1c38109f06])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip
    ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x761c38109f06]))))) (.fork
    (.fork (.fork (.tip ([0xea1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0xea1c38109f06])) (.tip
    ([0x10a1c38109f06]))) (.tip ([0xea1c38109f06]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0xea1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x761c38109f06])) (.tip ([0x10e1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0xea1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0xea1c38109f06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0xea1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x761c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0xea1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10a1c38109f06]))
    (.tip ([0x761c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0xea1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0xea1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0xea1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x761c38109f06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x761c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0xea1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x761c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0xea1c38109f06])) (.tip ([0xea1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.tip ([0x10e1c38109f06])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0xea1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x761c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0x761c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0xea1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0xea1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06]))))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10e1c38109f06]))
    (.tip ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0xea1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0xea1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x761c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x761c38109f06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10e1c38109f06])) (.tip ([0xea1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0x761c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x761c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.tip ([0xea1c38109f06]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0xea1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0x10a1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0xea1c38109f06])))) (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06])))
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x761c38109f06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0xea1c38109f06])))) (.fork (.fork (.tip ([0xea1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork
    (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0x10e1c38109f06])))) (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10a1c38109f06])))
    (.tip ([0x10e1c38109f06])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x10e1c38109f06]))
    (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0xea1c38109f06])) (.tip ([0x761c38109f06])))) (.fork
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10a1c38109f06]))) (.fork (.tip ([0x10e1c38109f06]))
    (.tip ([0xea1c38109f06]))))) (.fork (.fork (.fork (.tip ([0xea1c38109f06])) (.tip
    ([0x10e1c38109f06]))) (.fork (.tip ([0xea1c38109f06])) (.tip ([0x10e1c38109f06])))) (.fork
    (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x761c38109f06]))) (.fork (.tip ([0x10e1c38109f06]))
    (.tip ([0x761c38109f06])))))) (.fork (.fork (.fork (.fork (.tip ([0x10e1c38109f06])) (.tip
    ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x761c38109f06])))) (.fork
    (.fork (.tip ([0x10e1c38109f06])) (.tip ([0x10e1c38109f06]))) (.fork (.tip ([0x10e1c38109f06]))
    (.tip ([0x10a1c38109f06]))))) (.fork (.fork (.fork (.tip ([0x10a1c38109f06])) (.tip
    ([0xea1c38109f06]))) (.fork (.tip ([0x10a1c38109f06])) (.tip ([0x10e1c38109f06])))) (.fork
    (.fork (.tip ([0x761c38109f06])) (.tip ([0x10e1c38109f06]))) (.tip ([0x10e1c38109f06]))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10e1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip ([0xea1c2810df06])))) (.fork
    (.fork (.tip ([0xea1c2810df06])) (.tip ([0xea1c2810df06]))) (.fork (.tip ([0x761c2810df06]))
    (.tip ([0x10e1c2810df06]))))) (.fork (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06])))) (.fork
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0xea1c2810df06]))) (.fork (.tip ([0x10e1c2810df06]))
    (.tip ([0x10a1c2810df06])))))) (.fork (.fork (.fork (.fork (.tip ([0x761c2810df06])) (.tip
    ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x761c2810df06])))) (.fork
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06]))
    (.tip ([0x761c2810df06]))))) (.fork (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06])))) (.fork
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10e1c2810df06]))
    (.tip ([0x10e1c2810df06]))))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x10a1c2810df06]))
    (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0xea1c2810df06])) (.tip ([0x10a1c2810df06])))) (.fork
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10e1c2810df06]))
    (.tip ([0xea1c2810df06]))))) (.fork (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x10e1c2810df06]))) (.fork (.tip ([0xea1c2810df06])) (.tip ([0x10a1c2810df06])))) (.fork
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06]))
    (.tip ([0x10e1c2810df06])))))) (.fork (.fork (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x761c2810df06])))) (.fork
    (.fork (.tip ([0xea1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10e1c2810df06]))
    (.tip ([0x10a1c2810df06]))))) (.fork (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06])))) (.fork
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.tip ([0x10e1c2810df06])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06])))) (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10e1c2810df06]))))) (.fork (.fork (.fork (.tip ([0x761c2810df06])) (.tip
    ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06])))) (.fork
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0xea1c2810df06]))) (.fork (.tip ([0x10a1c2810df06]))
    (.tip ([0x10a1c2810df06])))))) (.fork (.fork (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x761c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x761c2810df06])))) (.fork (.fork
    (.tip ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0xea1c2810df06]))))) (.fork (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x761c2810df06])))) (.fork
    (.fork (.tip ([0xea1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06]))
    (.tip ([0x10a1c2810df06]))))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x10e1c2810df06]))
    (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))))
    (.fork (.fork (.tip ([0xea1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0xea1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x761c2810df06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0xea1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x761c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0xea1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10e1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.tip ([0x10a1c2810df06])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0xea1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x761c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x761c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0xea1c2810df06])) (.tip
    ([0x10e1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x761c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0xea1c2810df06]))
    (.tip ([0xea1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x761c2810df06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10e1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.fork (.tip ([0xea1c2810df06])) (.tip ([0x10a1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0xea1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0xea1c2810df06]))) (.tip
    ([0x10a1c2810df06]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x10a1c2810df06]))
    (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))))
    (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip
    ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0xea1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x761c2810df06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0xea1c2810df06])) (.tip ([0x761c2810df06]))) (.fork
    (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x10e1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.tip ([0x10e1c2810df06])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x761c2810df06]))
    (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))))
    (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip
    ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10e1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x761c2810df06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x761c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0xea1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.tip
    ([0x10a1c2810df06]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0xea1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x761c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0xea1c2810df06])))) (.fork (.fork (.tip ([0xea1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork
    (.tip ([0x10a1c2810df06])) (.tip ([0xea1c2810df06])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x761c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x761c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0xea1c2810df06])) (.tip ([0x761c2810df06]))) (.fork (.tip ([0xea1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0xea1c2810df06]))))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06]))
    (.tip ([0x10e1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))))) (.fork
    (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x761c2810df06]))) (.fork (.tip
    ([0x10e1c2810df06])) (.tip ([0xea1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x10a1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip ([0xea1c2810df06])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip
    ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x761c2810df06]))))) (.fork
    (.fork (.fork (.tip ([0xea1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06])))) (.fork (.fork (.tip ([0xea1c2810df06])) (.tip
    ([0x10e1c2810df06]))) (.tip ([0xea1c2810df06]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0xea1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x761c2810df06])) (.tip ([0x10a1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0xea1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0xea1c2810df06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x10e1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0xea1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x761c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0xea1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10e1c2810df06]))
    (.tip ([0x761c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0xea1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0xea1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0xea1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x761c2810df06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x761c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0xea1c2810df06])) (.tip
    ([0x10e1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x761c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0xea1c2810df06])) (.tip ([0xea1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10e1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.tip ([0x10a1c2810df06])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0xea1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x761c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x10e1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x761c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0xea1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0xea1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06]))))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06]))
    (.tip ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0xea1c2810df06])))
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0xea1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x761c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x10e1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x761c2810df06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a1c2810df06])) (.tip ([0xea1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x761c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x761c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.tip ([0xea1c2810df06]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0xea1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x10e1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0xea1c2810df06])))) (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06])))
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x761c2810df06])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0xea1c2810df06])))) (.fork (.fork (.tip ([0xea1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork
    (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))))) (.fork (.fork (.fork (.tip
    ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0x10a1c2810df06])))) (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10e1c2810df06])))
    (.tip ([0x10a1c2810df06])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x10a1c2810df06]))
    (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0xea1c2810df06])) (.tip ([0x761c2810df06])))) (.fork
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10e1c2810df06]))) (.fork (.tip ([0x10a1c2810df06]))
    (.tip ([0xea1c2810df06]))))) (.fork (.fork (.fork (.tip ([0xea1c2810df06])) (.tip
    ([0x10a1c2810df06]))) (.fork (.tip ([0xea1c2810df06])) (.tip ([0x10a1c2810df06])))) (.fork
    (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x761c2810df06]))) (.fork (.tip ([0x10a1c2810df06]))
    (.tip ([0x761c2810df06])))))) (.fork (.fork (.fork (.fork (.tip ([0x10a1c2810df06])) (.tip
    ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x761c2810df06])))) (.fork
    (.fork (.tip ([0x10a1c2810df06])) (.tip ([0x10a1c2810df06]))) (.fork (.tip ([0x10a1c2810df06]))
    (.tip ([0x10e1c2810df06]))))) (.fork (.fork (.fork (.tip ([0x10e1c2810df06])) (.tip
    ([0xea1c2810df06]))) (.fork (.tip ([0x10e1c2810df06])) (.tip ([0x10a1c2810df06])))) (.fork
    (.fork (.tip ([0x761c2810df06])) (.tip ([0x10a1c2810df06]))) (.tip ([0x10a1c2810df06])))))))))))
    r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 728)) (.fork (.tip 358) (.tip 1091))) (.fork (.fork (.tip 177) (.tip 911)) (.fork (.tip
    541) (.tip 1260)))) (.fork (.fork (.fork (.tip 90) (.tip 821)) (.fork (.tip 450) (.tip 1172)))
    (.fork (.fork (.tip 268) (.tip 1001)) (.fork (.tip 634) (.tip 1344))))) (.fork (.fork (.fork
    (.fork (.tip 47) (.tip 775)) (.fork (.tip 403) (.tip 1132))) (.fork (.fork (.tip 223) (.tip
    956)) (.fork (.tip 587) (.tip 1304)))) (.fork (.fork (.fork (.tip 134) (.tip 867)) (.fork (.tip
    495) (.tip 1215))) (.fork (.fork (.tip 314) (.tip 1045)) (.fork (.tip 682) (.tip 1381))))))
    (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 751)) (.fork (.tip 382) (.tip 1111))) (.fork
    (.fork (.tip 200) (.tip 934)) (.fork (.tip 563) (.tip 1283)))) (.fork (.fork (.fork (.tip 111)
    (.tip 845)) (.fork (.tip 474) (.tip 1193))) (.fork (.fork (.tip 291) (.tip 1022)) (.fork (.tip
    658) (.tip 1364))))) (.fork (.fork (.fork (.fork (.tip 68) (.tip 798)) (.fork (.tip 427) (.tip
    1151))) (.fork (.fork (.tip 245) (.tip 978)) (.fork (.tip 611) (.tip 1324)))) (.fork (.fork
    (.fork (.tip 155) (.tip 890)) (.fork (.tip 517) (.tip 1238))) (.fork (.fork (.tip 336) (.tip
    1068)) (.tip 706)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 740)) (.fork
    (.tip 370) (.tip 1100))) (.fork (.fork (.tip 188) (.tip 922)) (.fork (.tip 552) (.tip 1271))))
    (.fork (.fork (.fork (.tip 100) (.tip 833)) (.fork (.tip 462) (.tip 1183))) (.fork (.fork (.tip
    279) (.tip 1012)) (.fork (.tip 646) (.tip 1355))))) (.fork (.fork (.fork (.fork (.tip 56) (.tip
    787)) (.fork (.tip 415) (.tip 1141))) (.fork (.fork (.tip 235) (.tip 968)) (.fork (.tip 599)
    (.tip 1314)))) (.fork (.fork (.fork (.tip 144) (.tip 878)) (.fork (.tip 505) (.tip 1227)))
    (.fork (.fork (.tip 325) (.tip 1056)) (.fork (.tip 694) (.tip 1392)))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 36) (.tip 763)) (.fork (.tip 392) (.tip 1122))) (.fork (.fork (.tip 212)
    (.tip 945)) (.fork (.tip 575) (.tip 1293)))) (.fork (.fork (.fork (.tip 123) (.tip 855)) (.fork
    (.tip 485) (.tip 1204))) (.fork (.fork (.tip 303) (.tip 1034)) (.fork (.tip 670) (.tip 1373)))))
    (.fork (.fork (.fork (.fork (.tip 80) (.tip 809)) (.fork (.tip 439) (.tip 1161))) (.fork (.fork
    (.tip 256) (.tip 990)) (.fork (.tip 622) (.tip 1334)))) (.fork (.fork (.fork (.tip 166) (.tip
    902)) (.fork (.tip 529) (.tip 1249))) (.fork (.fork (.tip 347) (.tip 1079)) (.tip 716)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 734)) (.fork (.tip 364) (.tip
    1095))) (.fork (.fork (.tip 182) (.tip 916)) (.fork (.tip 546) (.tip 1266)))) (.fork (.fork
    (.fork (.tip 95) (.tip 827)) (.fork (.tip 456) (.tip 1177))) (.fork (.fork (.tip 273) (.tip
    1006)) (.fork (.tip 640) (.tip 1349))))) (.fork (.fork (.fork (.fork (.tip 51) (.tip 781))
    (.fork (.tip 409) (.tip 1137))) (.fork (.fork (.tip 229) (.tip 962)) (.fork (.tip 593) (.tip
    1308)))) (.fork (.fork (.fork (.tip 139) (.tip 872)) (.fork (.tip 500) (.tip 1221))) (.fork
    (.fork (.tip 320) (.tip 1051)) (.fork (.tip 688) (.tip 1386)))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 30) (.tip 757)) (.fork (.tip 387) (.tip 1117))) (.fork (.fork (.tip 206) (.tip
    940)) (.fork (.tip 569) (.tip 1288)))) (.fork (.fork (.fork (.tip 117) (.tip 850)) (.fork (.tip
    479) (.tip 1198))) (.fork (.fork (.tip 297) (.tip 1028)) (.fork (.tip 664) (.tip 1369)))))
    (.fork (.fork (.fork (.fork (.tip 74) (.tip 804)) (.fork (.tip 433) (.tip 1156))) (.fork (.fork
    (.tip 250) (.tip 984)) (.fork (.tip 617) (.tip 1329)))) (.fork (.fork (.fork (.tip 160) (.tip
    896)) (.fork (.tip 523) (.tip 1244))) (.fork (.fork (.tip 341) (.tip 1074)) (.tip 711))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 746)) (.fork (.tip 376) (.tip 1105)))
    (.fork (.fork (.tip 194) (.tip 928)) (.fork (.tip 557) (.tip 1277)))) (.fork (.fork (.fork (.tip
    105) (.tip 839)) (.fork (.tip 468) (.tip 1188))) (.fork (.fork (.tip 285) (.tip 1017)) (.fork
    (.tip 652) (.tip 1360))))) (.fork (.fork (.fork (.fork (.tip 62) (.tip 792)) (.fork (.tip 421)
    (.tip 1146))) (.fork (.fork (.tip 241) (.tip 973)) (.fork (.tip 605) (.tip 1318)))) (.fork
    (.fork (.fork (.tip 149) (.tip 884)) (.fork (.tip 511) (.tip 1232))) (.fork (.fork (.tip 330)
    (.tip 1062)) (.tip 700))))) (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip 769)) (.fork
    (.tip 398) (.tip 1127))) (.fork (.fork (.tip 217) (.tip 950)) (.fork (.tip 581) (.tip 1299))))
    (.fork (.fork (.fork (.tip 129) (.tip 861)) (.fork (.tip 490) (.tip 1209))) (.fork (.fork (.tip
    308) (.tip 1040)) (.fork (.tip 676) (.tip 1377))))) (.fork (.fork (.fork (.fork (.tip 85) (.tip
    815)) (.fork (.tip 444) (.tip 1167))) (.fork (.fork (.tip 262) (.tip 995)) (.fork (.tip 628)
    (.tip 1338)))) (.fork (.fork (.fork (.tip 171) (.tip 906)) (.fork (.tip 535) (.tip 1255)))
    (.fork (.fork (.tip 353) (.tip 1085)) (.tip 722)))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 3) (.tip 731)) (.fork (.tip 361) (.tip 1093))) (.fork (.fork (.tip
    179) (.tip 913)) (.fork (.tip 543) (.tip 1263)))) (.fork (.fork (.fork (.tip 93) (.tip 824))
    (.fork (.tip 453) (.tip 1175))) (.fork (.fork (.tip 271) (.tip 1003)) (.fork (.tip 637) (.tip
    1347))))) (.fork (.fork (.fork (.fork (.tip 49) (.tip 778)) (.fork (.tip 406) (.tip 1134)))
    (.fork (.fork (.tip 226) (.tip 959)) (.fork (.tip 590) (.tip 1306)))) (.fork (.fork (.fork (.tip
    137) (.tip 870)) (.fork (.tip 498) (.tip 1218))) (.fork (.fork (.tip 317) (.tip 1048)) (.fork
    (.tip 685) (.tip 1384)))))) (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 754)) (.fork
    (.tip 384) (.tip 1114))) (.fork (.fork (.tip 203) (.tip 937)) (.fork (.tip 566) (.tip 1285))))
    (.fork (.fork (.fork (.tip 114) (.tip 848)) (.fork (.tip 476) (.tip 1196))) (.fork (.fork (.tip
    294) (.tip 1025)) (.fork (.tip 661) (.tip 1367))))) (.fork (.fork (.fork (.fork (.tip 71) (.tip
    801)) (.fork (.tip 430) (.tip 1153))) (.fork (.fork (.tip 247) (.tip 981)) (.fork (.tip 614)
    (.tip 1327)))) (.fork (.fork (.fork (.tip 158) (.tip 893)) (.fork (.tip 520) (.tip 1241)))
    (.fork (.fork (.tip 339) (.tip 1071)) (.tip 709)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 15) (.tip 743)) (.fork (.tip 373) (.tip 1103))) (.fork (.fork (.tip 191) (.tip 925))
    (.fork (.tip 555) (.tip 1274)))) (.fork (.fork (.fork (.tip 102) (.tip 836)) (.fork (.tip 465)
    (.tip 1186))) (.fork (.fork (.tip 282) (.tip 1014)) (.fork (.tip 649) (.tip 1358))))) (.fork
    (.fork (.fork (.fork (.tip 59) (.tip 789)) (.fork (.tip 418) (.tip 1143))) (.fork (.fork (.tip
    238) (.tip 971)) (.fork (.tip 602) (.tip 1316)))) (.fork (.fork (.fork (.tip 147) (.tip 881))
    (.fork (.tip 508) (.tip 1229))) (.fork (.fork (.tip 327) (.tip 1059)) (.fork (.tip 697) (.tip
    1395)))))) (.fork (.fork (.fork (.fork (.fork (.tip 39) (.tip 766)) (.fork (.tip 395) (.tip
    1125))) (.fork (.fork (.tip 214) (.tip 948)) (.fork (.tip 578) (.tip 1296)))) (.fork (.fork
    (.fork (.tip 126) (.tip 858)) (.fork (.tip 488) (.tip 1206))) (.fork (.fork (.tip 306) (.tip
    1037)) (.fork (.tip 673) (.tip 1375))))) (.fork (.fork (.fork (.fork (.tip 83) (.tip 812))
    (.fork (.tip 442) (.tip 1164))) (.fork (.fork (.tip 259) (.tip 992)) (.fork (.tip 625) (.tip
    1336)))) (.fork (.fork (.fork (.tip 169) (.tip 904)) (.fork (.tip 532) (.tip 1252))) (.fork
    (.fork (.tip 350) (.tip 1082)) (.tip 719))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 9) (.tip 737)) (.fork (.tip 367) (.tip 1098))) (.fork (.fork (.tip 185) (.tip 919)) (.fork
    (.tip 549) (.tip 1268)))) (.fork (.fork (.fork (.tip 98) (.tip 830)) (.fork (.tip 459) (.tip
    1180))) (.fork (.fork (.tip 276) (.tip 1009)) (.fork (.tip 643) (.tip 1352))))) (.fork (.fork
    (.fork (.fork (.tip 53) (.tip 784)) (.fork (.tip 412) (.tip 1139))) (.fork (.fork (.tip 232)
    (.tip 965)) (.fork (.tip 596) (.tip 1311)))) (.fork (.fork (.fork (.tip 142) (.tip 875)) (.fork
    (.tip 502) (.tip 1224))) (.fork (.fork (.tip 323) (.tip 1053)) (.fork (.tip 691) (.tip
    1389)))))) (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 760)) (.fork (.tip 389) (.tip
    1119))) (.fork (.fork (.tip 209) (.tip 943)) (.fork (.tip 572) (.tip 1291)))) (.fork (.fork
    (.fork (.tip 120) (.tip 853)) (.fork (.tip 482) (.tip 1201))) (.fork (.fork (.tip 300) (.tip
    1031)) (.fork (.tip 667) (.tip 1371))))) (.fork (.fork (.fork (.fork (.tip 77) (.tip 807))
    (.fork (.tip 436) (.tip 1159))) (.fork (.fork (.tip 253) (.tip 987)) (.fork (.tip 619) (.tip
    1332)))) (.fork (.fork (.fork (.tip 163) (.tip 899)) (.fork (.tip 526) (.tip 1246))) (.fork
    (.fork (.tip 344) (.tip 1076)) (.tip 714)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    21) (.tip 749)) (.fork (.tip 379) (.tip 1108))) (.fork (.fork (.tip 197) (.tip 931)) (.fork
    (.tip 560) (.tip 1280)))) (.fork (.fork (.fork (.tip 108) (.tip 842)) (.fork (.tip 471) (.tip
    1191))) (.fork (.fork (.tip 288) (.tip 1019)) (.fork (.tip 655) (.tip 1362))))) (.fork (.fork
    (.fork (.fork (.tip 65) (.tip 795)) (.fork (.tip 424) (.tip 1149))) (.fork (.fork (.tip 243)
    (.tip 975)) (.fork (.tip 608) (.tip 1321)))) (.fork (.fork (.fork (.tip 152) (.tip 887)) (.fork
    (.tip 514) (.tip 1235))) (.fork (.fork (.tip 333) (.tip 1065)) (.tip 703))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 44) (.tip 772)) (.fork (.tip 401) (.tip 1130))) (.fork (.fork (.tip
    220) (.tip 953)) (.fork (.tip 584) (.tip 1302)))) (.fork (.fork (.fork (.tip 132) (.tip 864))
    (.fork (.tip 493) (.tip 1212))) (.fork (.fork (.tip 311) (.tip 1043)) (.fork (.tip 679) (.tip
    1379))))) (.fork (.fork (.fork (.fork (.tip 87) (.tip 818)) (.fork (.tip 447) (.tip 1170)))
    (.fork (.fork (.tip 265) (.tip 998)) (.fork (.tip 631) (.tip 1341)))) (.fork (.fork (.fork (.tip
    174) (.tip 909)) (.fork (.tip 538) (.tip 1257))) (.fork (.fork (.tip 356) (.tip 1088)) (.tip
    725))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip 729))
    (.fork (.tip 359) (.tip 1092))) (.fork (.fork (.tip 178) (.tip 912)) (.fork (.tip 542) (.tip
    1261)))) (.fork (.fork (.fork (.tip 92) (.tip 823)) (.fork (.tip 452) (.tip 1174))) (.fork
    (.fork (.tip 269) (.tip 1002)) (.fork (.tip 635) (.tip 1346))))) (.fork (.fork (.fork (.fork
    (.tip 48) (.tip 777)) (.fork (.tip 405) (.tip 1133))) (.fork (.fork (.tip 225) (.tip 957))
    (.fork (.tip 589) (.tip 1305)))) (.fork (.fork (.fork (.tip 136) (.tip 868)) (.fork (.tip 497)
    (.tip 1216))) (.fork (.fork (.tip 316) (.tip 1047)) (.fork (.tip 683) (.tip 1382)))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 26) (.tip 752)) (.fork (.tip 383) (.tip 1113))) (.fork (.fork
    (.tip 202) (.tip 936)) (.fork (.tip 564) (.tip 1284)))) (.fork (.fork (.fork (.tip 112) (.tip
    846)) (.fork (.tip 475) (.tip 1195))) (.fork (.fork (.tip 293) (.tip 1023)) (.fork (.tip 660)
    (.tip 1365))))) (.fork (.fork (.fork (.fork (.tip 69) (.tip 800)) (.fork (.tip 429) (.tip
    1152))) (.fork (.fork (.tip 246) (.tip 979)) (.fork (.tip 612) (.tip 1326)))) (.fork (.fork
    (.fork (.tip 157) (.tip 892)) (.fork (.tip 519) (.tip 1239))) (.fork (.fork (.tip 338) (.tip
    1070)) (.tip 707)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip 742)) (.fork
    (.tip 372) (.tip 1101))) (.fork (.fork (.tip 190) (.tip 923)) (.fork (.tip 554) (.tip 1272))))
    (.fork (.fork (.fork (.tip 101) (.tip 834)) (.fork (.tip 464) (.tip 1184))) (.fork (.fork (.tip
    281) (.tip 1013)) (.fork (.tip 648) (.tip 1357))))) (.fork (.fork (.fork (.fork (.tip 58) (.tip
    788)) (.fork (.tip 417) (.tip 1142))) (.fork (.fork (.tip 236) (.tip 969)) (.fork (.tip 600)
    (.tip 1315)))) (.fork (.fork (.fork (.tip 146) (.tip 879)) (.fork (.tip 507) (.tip 1228)))
    (.fork (.fork (.tip 326) (.tip 1057)) (.fork (.tip 696) (.tip 1394)))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 37) (.tip 765)) (.fork (.tip 394) (.tip 1123))) (.fork (.fork (.tip 213)
    (.tip 947)) (.fork (.tip 577) (.tip 1295)))) (.fork (.fork (.fork (.tip 125) (.tip 857)) (.fork
    (.tip 487) (.tip 1205))) (.fork (.fork (.tip 305) (.tip 1035)) (.fork (.tip 671) (.tip 1374)))))
    (.fork (.fork (.fork (.fork (.tip 82) (.tip 811)) (.fork (.tip 441) (.tip 1163))) (.fork (.fork
    (.tip 258) (.tip 991)) (.fork (.tip 624) (.tip 1335)))) (.fork (.fork (.fork (.tip 168) (.tip
    903)) (.fork (.tip 531) (.tip 1250))) (.fork (.fork (.tip 348) (.tip 1080)) (.tip 718)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 8) (.tip 736)) (.fork (.tip 365) (.tip
    1097))) (.fork (.fork (.tip 184) (.tip 917)) (.fork (.tip 547) (.tip 1267)))) (.fork (.fork
    (.fork (.tip 97) (.tip 828)) (.fork (.tip 458) (.tip 1179))) (.fork (.fork (.tip 275) (.tip
    1007)) (.fork (.tip 642) (.tip 1351))))) (.fork (.fork (.fork (.fork (.tip 52) (.tip 782))
    (.fork (.tip 410) (.tip 1138))) (.fork (.fork (.tip 230) (.tip 963)) (.fork (.tip 594) (.tip
    1310)))) (.fork (.fork (.fork (.tip 141) (.tip 873)) (.fork (.tip 501) (.tip 1222))) (.fork
    (.fork (.tip 321) (.tip 1052)) (.fork (.tip 690) (.tip 1388)))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 32) (.tip 759)) (.fork (.tip 388) (.tip 1118))) (.fork (.fork (.tip 207) (.tip
    941)) (.fork (.tip 571) (.tip 1289)))) (.fork (.fork (.fork (.tip 118) (.tip 852)) (.fork (.tip
    481) (.tip 1200))) (.fork (.fork (.tip 299) (.tip 1030)) (.fork (.tip 665) (.tip 1370)))))
    (.fork (.fork (.fork (.fork (.tip 76) (.tip 806)) (.fork (.tip 435) (.tip 1157))) (.fork (.fork
    (.tip 251) (.tip 985)) (.fork (.tip 618) (.tip 1331)))) (.fork (.fork (.fork (.tip 162) (.tip
    897)) (.fork (.tip 524) (.tip 1245))) (.fork (.fork (.tip 343) (.tip 1075)) (.tip 713))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 20) (.tip 748)) (.fork (.tip 378) (.tip 1107)))
    (.fork (.fork (.tip 195) (.tip 930)) (.fork (.tip 558) (.tip 1278)))) (.fork (.fork (.fork (.tip
    106) (.tip 840)) (.fork (.tip 470) (.tip 1190))) (.fork (.fork (.tip 287) (.tip 1018)) (.fork
    (.tip 654) (.tip 1361))))) (.fork (.fork (.fork (.fork (.tip 64) (.tip 793)) (.fork (.tip 423)
    (.tip 1148))) (.fork (.fork (.tip 242) (.tip 974)) (.fork (.tip 607) (.tip 1320)))) (.fork
    (.fork (.fork (.tip 151) (.tip 886)) (.fork (.tip 512) (.tip 1233))) (.fork (.fork (.tip 331)
    (.tip 1064)) (.tip 701))))) (.fork (.fork (.fork (.fork (.fork (.tip 43) (.tip 771)) (.fork
    (.tip 400) (.tip 1129))) (.fork (.fork (.tip 219) (.tip 951)) (.fork (.tip 582) (.tip 1300))))
    (.fork (.fork (.fork (.tip 130) (.tip 862)) (.fork (.tip 492) (.tip 1210))) (.fork (.fork (.tip
    310) (.tip 1041)) (.fork (.tip 678) (.tip 1378))))) (.fork (.fork (.fork (.fork (.tip 86) (.tip
    817)) (.fork (.tip 446) (.tip 1169))) (.fork (.fork (.tip 263) (.tip 996)) (.fork (.tip 630)
    (.tip 1340)))) (.fork (.fork (.fork (.tip 173) (.tip 908)) (.fork (.tip 536) (.tip 1256)))
    (.fork (.fork (.tip 355) (.tip 1086)) (.tip 724)))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 5) (.tip 733)) (.fork (.tip 363) (.tip 1094))) (.fork (.fork (.tip
    180) (.tip 915)) (.fork (.tip 545) (.tip 1265)))) (.fork (.fork (.fork (.tip 94) (.tip 826))
    (.fork (.tip 455) (.tip 1176))) (.fork (.fork (.tip 272) (.tip 1005)) (.fork (.tip 639) (.tip
    1348))))) (.fork (.fork (.fork (.fork (.tip 50) (.tip 780)) (.fork (.tip 408) (.tip 1136)))
    (.fork (.fork (.tip 228) (.tip 961)) (.fork (.tip 591) (.tip 1307)))) (.fork (.fork (.fork (.tip
    138) (.tip 871)) (.fork (.tip 499) (.tip 1220))) (.fork (.fork (.tip 319) (.tip 1049)) (.fork
    (.tip 687) (.tip 1385)))))) (.fork (.fork (.fork (.fork (.fork (.tip 29) (.tip 756)) (.fork
    (.tip 386) (.tip 1115))) (.fork (.fork (.tip 205) (.tip 938)) (.fork (.tip 568) (.tip 1287))))
    (.fork (.fork (.fork (.tip 116) (.tip 849)) (.fork (.tip 477) (.tip 1197))) (.fork (.fork (.tip
    295) (.tip 1027)) (.fork (.tip 662) (.tip 1368))))) (.fork (.fork (.fork (.fork (.tip 73) (.tip
    802)) (.fork (.tip 431) (.tip 1155))) (.fork (.fork (.tip 249) (.tip 983)) (.fork (.tip 616)
    (.tip 1328)))) (.fork (.fork (.fork (.tip 159) (.tip 895)) (.fork (.tip 522) (.tip 1242)))
    (.fork (.fork (.tip 340) (.tip 1072)) (.tip 710)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 17) (.tip 744)) (.fork (.tip 374) (.tip 1104))) (.fork (.fork (.tip 193) (.tip 927))
    (.fork (.tip 556) (.tip 1276)))) (.fork (.fork (.fork (.tip 104) (.tip 837)) (.fork (.tip 466)
    (.tip 1187))) (.fork (.fork (.tip 284) (.tip 1016)) (.fork (.tip 651) (.tip 1359))))) (.fork
    (.fork (.fork (.fork (.tip 60) (.tip 791)) (.fork (.tip 419) (.tip 1144))) (.fork (.fork (.tip
    239) (.tip 972)) (.fork (.tip 604) (.tip 1317)))) (.fork (.fork (.fork (.tip 148) (.tip 883))
    (.fork (.tip 510) (.tip 1231))) (.fork (.fork (.tip 329) (.tip 1060)) (.fork (.tip 699) (.tip
    1396)))))) (.fork (.fork (.fork (.fork (.fork (.tip 40) (.tip 768)) (.fork (.tip 396) (.tip
    1126))) (.fork (.fork (.tip 216) (.tip 949)) (.fork (.tip 580) (.tip 1297)))) (.fork (.fork
    (.fork (.tip 128) (.tip 860)) (.fork (.tip 489) (.tip 1208))) (.fork (.fork (.tip 307) (.tip
    1039)) (.fork (.tip 675) (.tip 1376))))) (.fork (.fork (.fork (.fork (.tip 84) (.tip 813))
    (.fork (.tip 443) (.tip 1165))) (.fork (.fork (.tip 260) (.tip 994)) (.fork (.tip 627) (.tip
    1337)))) (.fork (.fork (.fork (.tip 170) (.tip 905)) (.fork (.tip 534) (.tip 1253))) (.fork
    (.fork (.tip 351) (.tip 1084)) (.tip 721))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 11) (.tip 739)) (.fork (.tip 368) (.tip 1099))) (.fork (.fork (.tip 187) (.tip 921))
    (.fork (.tip 550) (.tip 1270)))) (.fork (.fork (.fork (.tip 99) (.tip 832)) (.fork (.tip 460)
    (.tip 1181))) (.fork (.fork (.tip 277) (.tip 1010)) (.fork (.tip 645) (.tip 1353))))) (.fork
    (.fork (.fork (.fork (.tip 55) (.tip 786)) (.fork (.tip 413) (.tip 1140))) (.fork (.fork (.tip
    234) (.tip 967)) (.fork (.tip 598) (.tip 1312)))) (.fork (.fork (.fork (.tip 143) (.tip 876))
    (.fork (.tip 504) (.tip 1226))) (.fork (.fork (.tip 324) (.tip 1055)) (.fork (.tip 692) (.tip
    1390)))))) (.fork (.fork (.fork (.fork (.fork (.tip 35) (.tip 761)) (.fork (.tip 391) (.tip
    1121))) (.fork (.fork (.tip 210) (.tip 944)) (.fork (.tip 573) (.tip 1292)))) (.fork (.fork
    (.fork (.tip 122) (.tip 854)) (.fork (.tip 483) (.tip 1202))) (.fork (.fork (.tip 301) (.tip
    1033)) (.fork (.tip 668) (.tip 1372))))) (.fork (.fork (.fork (.fork (.tip 79) (.tip 808))
    (.fork (.tip 437) (.tip 1160))) (.fork (.fork (.tip 255) (.tip 989)) (.fork (.tip 620) (.tip
    1333)))) (.fork (.fork (.fork (.tip 164) (.tip 901)) (.fork (.tip 527) (.tip 1248))) (.fork
    (.fork (.tip 346) (.tip 1078)) (.tip 715)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    23) (.tip 750)) (.fork (.tip 380) (.tip 1109))) (.fork (.fork (.tip 199) (.tip 932)) (.fork
    (.tip 562) (.tip 1281)))) (.fork (.fork (.fork (.tip 110) (.tip 844)) (.fork (.tip 472) (.tip
    1192))) (.fork (.fork (.tip 290) (.tip 1021)) (.fork (.tip 656) (.tip 1363))))) (.fork (.fork
    (.fork (.fork (.tip 67) (.tip 796)) (.fork (.tip 426) (.tip 1150))) (.fork (.fork (.tip 244)
    (.tip 977)) (.fork (.tip 610) (.tip 1322)))) (.fork (.fork (.fork (.tip 153) (.tip 888)) (.fork
    (.tip 515) (.tip 1237))) (.fork (.fork (.tip 334) (.tip 1066)) (.tip 705))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 46) (.tip 773)) (.fork (.tip 402) (.tip 1131))) (.fork (.fork (.tip
    222) (.tip 954)) (.fork (.tip 586) (.tip 1303)))) (.fork (.fork (.fork (.tip 133) (.tip 866))
    (.fork (.tip 494) (.tip 1214))) (.fork (.fork (.tip 312) (.tip 1044)) (.fork (.tip 681) (.tip
    1380))))) (.fork (.fork (.fork (.fork (.tip 89) (.tip 820)) (.fork (.tip 449) (.tip 1171)))
    (.fork (.fork (.tip 267) (.tip 1000)) (.fork (.tip 633) (.tip 1342)))) (.fork (.fork (.fork
    (.tip 175) (.tip 910)) (.fork (.tip 539) (.tip 1259))) (.fork (.fork (.tip 357) (.tip 1090))
    (.tip 727)))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 0) (.tip 11537)) (.tip 5840)) (.fork (.fork (.tip 2944) (.tip 14560)) (.tip
    8624))) (.fork (.fork (.fork (.tip 1456) (.tip 13072)) (.tip 7232)) (.fork (.tip 4384) (.tip
    10048)))) (.fork (.fork (.fork (.fork (.tip 720) (.tip 12256)) (.tip 6529)) (.fork (.fork (.tip
    3648) (.tip 15360)) (.tip 9328))) (.fork (.fork (.fork (.tip 2209) (.tip 13840)) (.tip 7905))
    (.fork (.tip 5089) (.tip 10785))))) (.fork (.fork (.fork (.fork (.fork (.tip 336) (.tip 11904))
    (.tip 6177)) (.fork (.fork (.tip 3296) (.tip 14960)) (.tip 8976))) (.fork (.fork (.fork (.tip
    1856) (.tip 13456)) (.tip 7569)) (.fork (.tip 4737) (.tip 10432)))) (.fork (.fork (.fork (.fork
    (.tip 1089) (.tip 12641)) (.tip 6880)) (.fork (.fork (.tip 4017) (.tip 15792)) (.tip 9696)))
    (.fork (.fork (.fork (.tip 2561) (.tip 14192)) (.tip 8272)) (.fork (.tip 5441) (.tip 11168))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 161) (.tip 11712)) (.tip 6001)) (.fork (.fork
    (.tip 3120) (.tip 14752)) (.tip 8800))) (.fork (.fork (.fork (.tip 1664) (.tip 13249)) (.tip
    7408)) (.fork (.tip 4560) (.tip 10256)))) (.fork (.fork (.fork (.fork (.tip 896) (.tip 12464))
    (.tip 6705)) (.fork (.fork (.tip 3840) (.tip 15552)) (.tip 9504))) (.fork (.fork (.fork (.tip
    2385) (.tip 14016)) (.tip 8097)) (.fork (.tip 5264) (.tip 10977))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 528) (.tip 12080)) (.tip 6368)) (.fork (.fork (.tip 3457) (.tip 15152)) (.tip
    9153))) (.fork (.fork (.fork (.tip 2033) (.tip 13648)) (.tip 7744)) (.fork (.tip 4913) (.tip
    10608)))) (.fork (.fork (.fork (.fork (.tip 1296) (.tip 12848)) (.tip 7056)) (.fork (.fork (.tip
    4208) (.tip 16000)) (.tip 9873))) (.fork (.fork (.fork (.tip 2737) (.tip 14369)) (.tip 8464))
    (.fork (.tip 5633) (.tip 11345))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80)
    (.tip 11617)) (.tip 5920)) (.fork (.fork (.tip 3025) (.tip 14656)) (.tip 8705))) (.fork (.fork
    (.fork (.tip 1552) (.tip 13168)) (.tip 7312)) (.fork (.tip 4480) (.tip 10144)))) (.fork (.fork
    (.fork (.fork (.tip 801) (.tip 12353)) (.tip 6624)) (.fork (.fork (.tip 3745) (.tip 15456))
    (.tip 9424))) (.fork (.fork (.fork (.tip 2304) (.tip 13920)) (.tip 8001)) (.fork (.tip 5184)
    (.tip 10880))))) (.fork (.fork (.fork (.fork (.fork (.tip 432) (.tip 11984)) (.tip 6272)) (.fork
    (.fork (.tip 3377) (.tip 15056)) (.tip 9072))) (.fork (.fork (.fork (.tip 1936) (.tip 13552))
    (.tip 7649)) (.fork (.tip 4832) (.tip 10512)))) (.fork (.fork (.fork (.fork (.tip 1200) (.tip
    12737)) (.tip 6960)) (.fork (.fork (.tip 4113) (.tip 15904)) (.tip 9792))) (.fork (.fork (.fork
    (.tip 2656) (.tip 14288)) (.tip 8368)) (.fork (.tip 5536) (.tip 11248)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 256) (.tip 11808)) (.tip 6096)) (.fork (.fork (.tip 3201) (.tip
    14848)) (.tip 8896))) (.fork (.fork (.fork (.tip 1760) (.tip 13360)) (.tip 7488)) (.fork (.tip
    4656) (.tip 10337)))) (.fork (.fork (.fork (.fork (.tip 993) (.tip 12545)) (.tip 6800)) (.fork
    (.fork (.tip 3936) (.tip 15664)) (.tip 9601))) (.fork (.fork (.fork (.tip 2480) (.tip 14097))
    (.tip 8192)) (.fork (.tip 5360) (.tip 11072))))) (.fork (.fork (.fork (.fork (.fork (.tip 640)
    (.tip 12176)) (.tip 6448)) (.fork (.fork (.tip 3568) (.tip 15264)) (.tip 9248))) (.fork (.fork
    (.fork (.tip 2128) (.tip 13744)) (.tip 7824)) (.fork (.tip 4993) (.tip 10705)))) (.fork (.fork
    (.fork (.fork (.tip 1376) (.tip 12976)) (.tip 7137)) (.fork (.tip 4288) (.tip 9968))) (.fork
    (.fork (.fork (.tip 2849) (.tip 14480)) (.tip 8544)) (.fork (.tip 5744) (.tip 11440))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 11584)) (.tip 5873))
    (.fork (.fork (.tip 2992) (.tip 14608)) (.tip 8672))) (.fork (.fork (.fork (.tip 1504) (.tip
    13120)) (.tip 7265)) (.fork (.tip 4432) (.tip 10081)))) (.fork (.fork (.fork (.fork (.tip 768)
    (.tip 12304)) (.tip 6576)) (.fork (.fork (.tip 3696) (.tip 15408)) (.tip 9376))) (.fork (.fork
    (.fork (.tip 2257) (.tip 13872)) (.tip 7953)) (.fork (.tip 5136) (.tip 10833))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 384) (.tip 11952)) (.tip 6225)) (.fork (.fork (.tip 3329) (.tip
    15008)) (.tip 9024))) (.fork (.fork (.fork (.tip 1904) (.tip 13504)) (.tip 7616)) (.fork (.tip
    4785) (.tip 10480)))) (.fork (.fork (.fork (.fork (.tip 1152) (.tip 12689)) (.tip 6928)) (.fork
    (.fork (.tip 4064) (.tip 15856)) (.tip 9744))) (.fork (.fork (.fork (.tip 2608) (.tip 14240))
    (.tip 8320)) (.fork (.tip 5489) (.tip 11216)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 208) (.tip 11760)) (.tip 6048)) (.fork (.fork (.tip 3168) (.tip 14800)) (.tip 8848)))
    (.fork (.fork (.fork (.tip 1712) (.tip 13312)) (.tip 7440)) (.fork (.tip 4609) (.tip 10304))))
    (.fork (.fork (.fork (.fork (.tip 944) (.tip 12512)) (.tip 6752)) (.fork (.fork (.tip 3888)
    (.tip 15616)) (.tip 9552))) (.fork (.fork (.fork (.tip 2432) (.tip 14049)) (.tip 8144)) (.fork
    (.tip 5312) (.tip 11025))))) (.fork (.fork (.fork (.fork (.fork (.tip 592) (.tip 12128)) (.tip
    6416)) (.fork (.fork (.tip 3520) (.tip 15200)) (.tip 9200))) (.fork (.fork (.fork (.tip 2096)
    (.tip 13696)) (.tip 7792)) (.fork (.tip 4960) (.tip 10656)))) (.fork (.fork (.fork (.fork (.tip
    1328) (.tip 12912)) (.tip 7104)) (.fork (.fork (.tip 4240) (.tip 16048)) (.tip 9920))) (.fork
    (.fork (.fork (.tip 2800) (.tip 14432)) (.tip 8496)) (.fork (.tip 5696) (.tip 11392)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 128) (.tip 11665)) (.tip 5968)) (.fork
    (.fork (.tip 3072) (.tip 14704)) (.tip 8752))) (.fork (.fork (.fork (.tip 1601) (.tip 13216))
    (.tip 7360)) (.fork (.tip 4528) (.tip 10192)))) (.fork (.fork (.fork (.fork (.tip 848) (.tip
    12416)) (.tip 6657)) (.fork (.fork (.tip 3793) (.tip 15489)) (.tip 9456))) (.fork (.fork (.fork
    (.tip 2337) (.tip 13968)) (.tip 8064)) (.fork (.tip 5232) (.tip 10928))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 480) (.tip 12032)) (.tip 6320)) (.fork (.fork (.tip 3424) (.tip 15104))
    (.tip 9120))) (.fork (.fork (.fork (.tip 1985) (.tip 13600)) (.tip 7697)) (.fork (.tip 4865)
    (.tip 10560)))) (.fork (.fork (.fork (.fork (.tip 1248) (.tip 12800)) (.tip 7024)) (.fork (.fork
    (.tip 4160) (.tip 15952)) (.tip 9840))) (.fork (.fork (.fork (.tip 2704) (.tip 14336)) (.tip
    8400)) (.fork (.tip 5584) (.tip 11297)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 289)
    (.tip 11856)) (.tip 6129)) (.fork (.fork (.tip 3248) (.tip 14912)) (.tip 8944))) (.fork (.fork
    (.fork (.tip 1793) (.tip 13408)) (.tip 7536)) (.fork (.tip 4704) (.tip 10385)))) (.fork (.fork
    (.fork (.fork (.tip 1040) (.tip 12593)) (.tip 6832)) (.fork (.fork (.tip 3984) (.tip 15728))
    (.tip 9648))) (.fork (.fork (.fork (.tip 2528) (.tip 14144)) (.tip 8225)) (.fork (.tip 5408)
    (.tip 11105))))) (.fork (.fork (.fork (.fork (.fork (.tip 688) (.tip 12208)) (.tip 6496)) (.fork
    (.fork (.tip 3600) (.tip 15312)) (.tip 9296))) (.fork (.fork (.fork (.tip 2176) (.tip 13792))
    (.tip 7872)) (.fork (.tip 5056) (.tip 10752)))) (.fork (.fork (.fork (.fork (.tip 1409) (.tip
    13008)) (.tip 7185)) (.fork (.tip 4336) (.tip 10000))) (.fork (.fork (.fork (.tip 2897) (.tip
    14512)) (.tip 8577)) (.fork (.tip 5792) (.tip 11489))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 16) (.tip 11553)) (.tip 5856)) (.fork (.fork (.tip 2960) (.tip
    14577)) (.tip 8641))) (.fork (.fork (.fork (.tip 1488) (.tip 13089)) (.tip 7248)) (.fork (.tip
    4400) (.tip 10065)))) (.fork (.fork (.fork (.fork (.tip 737) (.tip 12272)) (.tip 6560)) (.fork
    (.fork (.tip 3665) (.tip 15376)) (.tip 9360))) (.fork (.fork (.fork (.tip 2240) (.tip 13856))
    (.tip 7936)) (.fork (.tip 5120) (.tip 10816))))) (.fork (.fork (.fork (.fork (.fork (.tip 353)
    (.tip 11921)) (.tip 6208)) (.fork (.fork (.tip 3312) (.tip 14976)) (.tip 9008))) (.fork (.fork
    (.fork (.tip 1872) (.tip 13472)) (.tip 7585)) (.fork (.tip 4768) (.tip 10448)))) (.fork (.fork
    (.fork (.fork (.tip 1120) (.tip 12672)) (.tip 6896)) (.fork (.fork (.tip 4033) (.tip 15824))
    (.tip 9712))) (.fork (.fork (.fork (.tip 2592) (.tip 14224)) (.tip 8289)) (.fork (.tip 5472)
    (.tip 11184)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 192) (.tip 11729)) (.tip
    6017)) (.fork (.fork (.tip 3137) (.tip 14769)) (.tip 8816))) (.fork (.fork (.fork (.tip 1680)
    (.tip 13280)) (.tip 7424)) (.fork (.tip 4592) (.tip 10273)))) (.fork (.fork (.fork (.fork (.tip
    912) (.tip 12481)) (.tip 6736)) (.fork (.fork (.tip 3856) (.tip 15584)) (.tip 9536))) (.fork
    (.fork (.fork (.tip 2416) (.tip 14033)) (.tip 8128)) (.fork (.tip 5296) (.tip 11008))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 560) (.tip 12096)) (.tip 6384)) (.fork (.fork (.tip 3488)
    (.tip 15169)) (.tip 9184))) (.fork (.fork (.fork (.tip 2064) (.tip 13680)) (.tip 7760)) (.fork
    (.tip 4929) (.tip 10625)))) (.fork (.fork (.fork (.fork (.tip 1312) (.tip 12880)) (.tip 7073))
    (.fork (.fork (.tip 4224) (.tip 16016)) (.tip 9889))) (.fork (.fork (.fork (.tip 2768) (.tip
    14400)) (.tip 8480)) (.fork (.tip 5664) (.tip 11376))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 97) (.tip 11648)) (.tip 5936)) (.fork (.fork (.tip 3041) (.tip 14673)) (.tip
    8736))) (.fork (.fork (.fork (.tip 1584) (.tip 13185)) (.tip 7329)) (.fork (.tip 4496) (.tip
    10176)))) (.fork (.fork (.fork (.fork (.tip 832) (.tip 12384)) (.tip 6640)) (.fork (.fork (.tip
    3776) (.tip 15473)) (.tip 9440))) (.fork (.fork (.fork (.tip 2320) (.tip 13936)) (.tip 8032))
    (.fork (.tip 5200) (.tip 10897))))) (.fork (.fork (.fork (.fork (.fork (.tip 448) (.tip 12016))
    (.tip 6288)) (.fork (.fork (.tip 3393) (.tip 15088)) (.tip 9089))) (.fork (.fork (.fork (.tip
    1968) (.tip 13569)) (.tip 7680)) (.fork (.tip 4848) (.tip 10544)))) (.fork (.fork (.fork (.fork
    (.tip 1232) (.tip 12768)) (.tip 6992)) (.fork (.fork (.tip 4129) (.tip 15936)) (.tip 9809)))
    (.fork (.fork (.fork (.tip 2672) (.tip 14305)) (.tip 8384)) (.fork (.tip 5568) (.tip 11280))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 272) (.tip 11825)) (.tip 6112)) (.fork (.fork
    (.tip 3232) (.tip 14880)) (.tip 8913))) (.fork (.fork (.fork (.tip 1777) (.tip 13377)) (.tip
    7505)) (.fork (.tip 4688) (.tip 10368)))) (.fork (.fork (.fork (.fork (.tip 1024) (.tip 12576))
    (.tip 6816)) (.fork (.fork (.tip 3952) (.tip 15696)) (.tip 9632))) (.fork (.fork (.fork (.tip
    2497) (.tip 14128)) (.tip 8209)) (.fork (.tip 5376) (.tip 11089))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 656) (.tip 12192)) (.tip 6465)) (.fork (.fork (.tip 3584) (.tip 15296)) (.tip
    9264))) (.fork (.fork (.fork (.tip 2145) (.tip 13776)) (.tip 7841)) (.fork (.tip 5024) (.tip
    10736)))) (.fork (.fork (.fork (.fork (.tip 1392) (.tip 12992)) (.tip 7168)) (.fork (.tip 4304)
    (.tip 9984))) (.fork (.fork (.fork (.tip 2880) (.tip 14496)) (.tip 8561)) (.fork (.tip 5761)
    (.tip 11472)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip
    11600)) (.tip 5889)) (.fork (.fork (.tip 3008) (.tip 14625)) (.tip 8689))) (.fork (.fork (.fork
    (.tip 1536) (.tip 13137)) (.tip 7296)) (.fork (.tip 4449) (.tip 10112)))) (.fork (.fork (.fork
    (.fork (.tip 785) (.tip 12336)) (.tip 6608)) (.fork (.fork (.tip 3728) (.tip 15425)) (.tip
    9393))) (.fork (.fork (.fork (.tip 2273) (.tip 13904)) (.tip 7984)) (.fork (.tip 5153) (.tip
    10849))))) (.fork (.fork (.fork (.fork (.fork (.tip 401) (.tip 11968)) (.tip 6256)) (.fork
    (.fork (.tip 3360) (.tip 15040)) (.tip 9040))) (.fork (.fork (.fork (.tip 1920) (.tip 13520))
    (.tip 7632)) (.fork (.tip 4801) (.tip 10496)))) (.fork (.fork (.fork (.fork (.tip 1184) (.tip
    12720)) (.tip 6944)) (.fork (.fork (.tip 4096) (.tip 15888)) (.tip 9760))) (.fork (.fork (.fork
    (.tip 2640) (.tip 14257)) (.tip 8336)) (.fork (.tip 5505) (.tip 11232)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 225) (.tip 11777)) (.tip 6064)) (.fork (.fork (.tip 3185) (.tip
    14816)) (.tip 8865))) (.fork (.fork (.fork (.tip 1729) (.tip 13328)) (.tip 7472)) (.fork (.tip
    4640) (.tip 10321)))) (.fork (.fork (.fork (.fork (.tip 976) (.tip 12529)) (.tip 6768)) (.fork
    (.fork (.tip 3905) (.tip 15633)) (.tip 9584))) (.fork (.fork (.fork (.tip 2464) (.tip 14080))
    (.tip 8161)) (.fork (.tip 5328) (.tip 11041))))) (.fork (.fork (.fork (.fork (.fork (.tip 609)
    (.tip 12144)) (.tip 6432)) (.fork (.fork (.tip 3536) (.tip 15232)) (.tip 9217))) (.fork (.fork
    (.fork (.tip 2112) (.tip 13728)) (.tip 7808)) (.fork (.tip 4977) (.tip 10688)))) (.fork (.fork
    (.fork (.fork (.tip 1360) (.tip 12944)) (.tip 7120)) (.fork (.tip 4272) (.tip 9936))) (.fork
    (.fork (.fork (.tip 2832) (.tip 14448)) (.tip 8513)) (.fork (.tip 5728) (.tip 11424)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 144) (.tip 11681)) (.tip 5984)) (.fork
    (.fork (.tip 3089) (.tip 14721)) (.tip 8784))) (.fork (.fork (.fork (.tip 1632) (.tip 13233))
    (.tip 7376)) (.fork (.tip 4544) (.tip 10224)))) (.fork (.fork (.fork (.fork (.tip 865) (.tip
    12433)) (.tip 6688)) (.fork (.fork (.tip 3824) (.tip 15520)) (.tip 9488))) (.fork (.fork (.fork
    (.tip 2368) (.tip 13985)) (.tip 8080)) (.fork (.tip 5248) (.tip 10960))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 496) (.tip 12048)) (.tip 6352)) (.fork (.fork (.tip 3441) (.tip 15120))
    (.tip 9137))) (.fork (.fork (.fork (.tip 2016) (.tip 13632)) (.tip 7713)) (.fork (.tip 4896)
    (.tip 10577)))) (.fork (.fork (.fork (.fork (.tip 1264) (.tip 12832)) (.tip 7040)) (.fork (.fork
    (.tip 4177) (.tip 15984)) (.tip 9856))) (.fork (.fork (.fork (.tip 2720) (.tip 14353)) (.tip
    8432)) (.fork (.tip 5616) (.tip 11328)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 320)
    (.tip 11873)) (.tip 6160)) (.fork (.fork (.tip 3265) (.tip 14928)) (.tip 8960))) (.fork (.fork
    (.fork (.tip 1824) (.tip 13425)) (.tip 7552)) (.fork (.tip 4721) (.tip 10401)))) (.fork (.fork
    (.fork (.fork (.tip 1072) (.tip 12624)) (.tip 6849)) (.fork (.fork (.tip 4000) (.tip 15760))
    (.tip 9680))) (.fork (.fork (.fork (.tip 2544) (.tip 14176)) (.tip 8256)) (.fork (.tip 5425)
    (.tip 11136))))) (.fork (.fork (.fork (.fork (.fork (.tip 704) (.tip 12240)) (.tip 6513)) (.fork
    (.fork (.tip 3617) (.tip 15344)) (.tip 9312))) (.fork (.fork (.fork (.tip 2192) (.tip 13808))
    (.tip 7889)) (.fork (.tip 5072) (.tip 10769)))) (.fork (.fork (.fork (.fork (.tip 1440) (.tip
    13040)) (.tip 7201)) (.fork (.tip 4352) (.tip 10017))) (.fork (.fork (.fork (.tip 2913) (.tip
    14544)) (.tip 8608)) (.fork (.tip 5808) (.tip 11520)))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip 11552)) (.tip 5841)) (.fork (.fork (.tip 2945)
    (.tip 14576)) (.tip 8640))) (.fork (.fork (.fork (.tip 1472) (.tip 13088)) (.tip 7233)) (.fork
    (.tip 4385) (.tip 10064)))) (.fork (.fork (.fork (.fork (.tip 736) (.tip 12257)) (.tip 6544))
    (.fork (.fork (.tip 3664) (.tip 15361)) (.tip 9344))) (.fork (.fork (.fork (.tip 2224) (.tip
    13841)) (.tip 7920)) (.fork (.tip 5104) (.tip 10800))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 352) (.tip 11920)) (.tip 6192)) (.fork (.fork (.tip 3297) (.tip 14961)) (.tip 8992)))
    (.fork (.fork (.fork (.tip 1857) (.tip 13457)) (.tip 7584)) (.fork (.tip 4752) (.tip 10433))))
    (.fork (.fork (.fork (.fork (.tip 1104) (.tip 12656)) (.tip 6881)) (.fork (.fork (.tip 4032)
    (.tip 15808)) (.tip 9697))) (.fork (.fork (.fork (.tip 2576) (.tip 14208)) (.tip 8288)) (.fork
    (.tip 5456) (.tip 11169)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 176) (.tip 11728))
    (.tip 6016)) (.fork (.fork (.tip 3136) (.tip 14768)) (.tip 8801))) (.fork (.fork (.fork (.tip
    1665) (.tip 13264)) (.tip 7409)) (.fork (.tip 4576) (.tip 10272)))) (.fork (.fork (.fork (.fork
    (.tip 897) (.tip 12480)) (.tip 6720)) (.fork (.fork (.tip 3841) (.tip 15568)) (.tip 9520)))
    (.fork (.fork (.fork (.tip 2400) (.tip 14032)) (.tip 8112)) (.fork (.tip 5280) (.tip 10992)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 544) (.tip 12081)) (.tip 6369)) (.fork (.fork (.tip
    3472) (.tip 15168)) (.tip 9168))) (.fork (.fork (.fork (.tip 2048) (.tip 13664)) (.tip 7745))
    (.fork (.tip 4928) (.tip 10624)))) (.fork (.fork (.fork (.fork (.tip 1297) (.tip 12864)) (.tip
    7072)) (.fork (.fork (.tip 4209) (.tip 16001)) (.tip 9888))) (.fork (.fork (.fork (.tip 2752)
    (.tip 14384)) (.tip 8465)) (.fork (.tip 5648) (.tip 11360))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 96) (.tip 11632)) (.tip 5921)) (.fork (.fork (.tip 3040) (.tip
    14672)) (.tip 8720))) (.fork (.fork (.fork (.tip 1568) (.tip 13184)) (.tip 7328)) (.fork (.tip
    4481) (.tip 10160)))) (.fork (.fork (.fork (.fork (.tip 816) (.tip 12368)) (.tip 6625)) (.fork
    (.fork (.tip 3760) (.tip 15472)) (.tip 9425))) (.fork (.fork (.fork (.tip 2305) (.tip 13921))
    (.tip 8016)) (.fork (.tip 5185) (.tip 10896))))) (.fork (.fork (.fork (.fork (.fork (.tip 433)
    (.tip 12000)) (.tip 6273)) (.fork (.fork (.tip 3392) (.tip 15072)) (.tip 9088))) (.fork (.fork
    (.fork (.tip 1952) (.tip 13568)) (.tip 7664)) (.fork (.tip 4833) (.tip 10528)))) (.fork (.fork
    (.fork (.fork (.tip 1216) (.tip 12752)) (.tip 6976)) (.fork (.fork (.tip 4128) (.tip 15920))
    (.tip 9808))) (.fork (.fork (.fork (.tip 2657) (.tip 14304)) (.tip 8369)) (.fork (.tip 5552)
    (.tip 11264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 257) (.tip 11824)) (.tip
    6097)) (.fork (.fork (.tip 3216) (.tip 14864)) (.tip 8912))) (.fork (.fork (.fork (.tip 1776)
    (.tip 13376)) (.tip 7504)) (.fork (.tip 4672) (.tip 10352)))) (.fork (.fork (.fork (.fork (.tip
    1008) (.tip 12560)) (.tip 6801)) (.fork (.fork (.tip 3937) (.tip 15680)) (.tip 9616))) (.fork
    (.fork (.fork (.tip 2496) (.tip 14112)) (.tip 8208)) (.fork (.tip 5361) (.tip 11088))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 641) (.tip 12177)) (.tip 6464)) (.fork (.fork (.tip 3569)
    (.tip 15280)) (.tip 9249))) (.fork (.fork (.fork (.tip 2144) (.tip 13760)) (.tip 7840)) (.fork
    (.tip 5008) (.tip 10720)))) (.fork (.fork (.fork (.fork (.tip 1377) (.tip 12977)) (.tip 7152))
    (.fork (.tip 4289) (.tip 9969))) (.fork (.fork (.fork (.tip 2864) (.tip 14481)) (.tip 8560))
    (.fork (.tip 5760) (.tip 11456)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 48) (.tip 11585)) (.tip 5888)) (.fork (.fork (.tip 2993) (.tip 14624)) (.tip 8688)))
    (.fork (.fork (.fork (.tip 1520) (.tip 13136)) (.tip 7280)) (.fork (.tip 4448) (.tip 10096))))
    (.fork (.fork (.fork (.fork (.tip 784) (.tip 12320)) (.tip 6592)) (.fork (.fork (.tip 3712)
    (.tip 15424)) (.tip 9392))) (.fork (.fork (.fork (.tip 2272) (.tip 13888)) (.tip 7968)) (.fork
    (.tip 5152) (.tip 10848))))) (.fork (.fork (.fork (.fork (.fork (.tip 400) (.tip 11953)) (.tip
    6240)) (.fork (.fork (.tip 3344) (.tip 15024)) (.tip 9025))) (.fork (.fork (.fork (.tip 1905)
    (.tip 13505)) (.tip 7617)) (.fork (.tip 4800) (.tip 10481)))) (.fork (.fork (.fork (.fork (.tip
    1168) (.tip 12704)) (.tip 6929)) (.fork (.fork (.tip 4080) (.tip 15872)) (.tip 9745))) (.fork
    (.fork (.fork (.tip 2624) (.tip 14256)) (.tip 8321)) (.fork (.tip 5504) (.tip 11217)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip 11776)) (.tip 6049)) (.fork (.fork (.tip
    3184) (.tip 14801)) (.tip 8864))) (.fork (.fork (.fork (.tip 1728) (.tip 13313)) (.tip 7456))
    (.fork (.tip 4624) (.tip 10320)))) (.fork (.fork (.fork (.fork (.tip 960) (.tip 12528)) (.tip
    6753)) (.fork (.fork (.tip 3904) (.tip 15632)) (.tip 9568))) (.fork (.fork (.fork (.tip 2448)
    (.tip 14064)) (.tip 8160)) (.fork (.tip 5313) (.tip 11040))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 608) (.tip 12129)) (.tip 6417)) (.fork (.fork (.tip 3521) (.tip 15216)) (.tip
    9216))) (.fork (.fork (.fork (.tip 2097) (.tip 13712)) (.tip 7793)) (.fork (.tip 4976) (.tip
    10672)))) (.fork (.fork (.fork (.fork (.tip 1344) (.tip 12928)) (.tip 7105)) (.fork (.fork (.tip
    4256) (.tip 16049)) (.tip 9921))) (.fork (.fork (.fork (.tip 2816) (.tip 14433)) (.tip 8512))
    (.fork (.tip 5712) (.tip 11408))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    129) (.tip 11680)) (.tip 5969)) (.fork (.fork (.tip 3088) (.tip 14720)) (.tip 8768))) (.fork
    (.fork (.fork (.tip 1616) (.tip 13232)) (.tip 7361)) (.fork (.tip 4529) (.tip 10208)))) (.fork
    (.fork (.fork (.fork (.tip 864) (.tip 12432)) (.tip 6672)) (.fork (.fork (.tip 3808) (.tip
    15504)) (.tip 9472))) (.fork (.fork (.fork (.tip 2352) (.tip 13984)) (.tip 8065)) (.fork (.tip
    5233) (.tip 10944))))) (.fork (.fork (.fork (.fork (.fork (.tip 481) (.tip 12033)) (.tip 6336))
    (.fork (.fork (.tip 3440) (.tip 15105)) (.tip 9136))) (.fork (.fork (.fork (.tip 2000) (.tip
    13616)) (.tip 7712)) (.fork (.tip 4880) (.tip 10576)))) (.fork (.fork (.fork (.fork (.tip 1249)
    (.tip 12816)) (.tip 7025)) (.fork (.fork (.tip 4176) (.tip 15968)) (.tip 9841))) (.fork (.fork
    (.fork (.tip 2705) (.tip 14352)) (.tip 8416)) (.fork (.tip 5600) (.tip 11312)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 304) (.tip 11872)) (.tip 6144)) (.fork (.fork (.tip 3264)
    (.tip 14913)) (.tip 8945))) (.fork (.fork (.fork (.tip 1808) (.tip 13424)) (.tip 7537)) (.fork
    (.tip 4720) (.tip 10400)))) (.fork (.fork (.fork (.fork (.tip 1056) (.tip 12608)) (.tip 6848))
    (.fork (.fork (.tip 3985) (.tip 15744)) (.tip 9664))) (.fork (.fork (.fork (.tip 2529) (.tip
    14160)) (.tip 8240)) (.fork (.tip 5424) (.tip 11120))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 689) (.tip 12224)) (.tip 6512)) (.fork (.fork (.tip 3616) (.tip 15328)) (.tip 9297)))
    (.fork (.fork (.fork (.tip 2177) (.tip 13793)) (.tip 7888)) (.fork (.tip 5057) (.tip 10768))))
    (.fork (.fork (.fork (.fork (.tip 1424) (.tip 13024)) (.tip 7200)) (.fork (.tip 4337) (.tip
    10016))) (.fork (.fork (.fork (.tip 2912) (.tip 14528)) (.tip 8592)) (.fork (.tip 5793) (.tip
    11504))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip
    11568)) (.tip 5872)) (.fork (.fork (.tip 2976) (.tip 14592)) (.tip 8656))) (.fork (.fork (.fork
    (.tip 1489) (.tip 13104)) (.tip 7264)) (.fork (.tip 4416) (.tip 10080)))) (.fork (.fork (.fork
    (.fork (.tip 752) (.tip 12288)) (.tip 6561)) (.fork (.fork (.tip 3680) (.tip 15392)) (.tip
    9361))) (.fork (.fork (.fork (.tip 2256) (.tip 13857)) (.tip 7952)) (.fork (.tip 5121) (.tip
    10832))))) (.fork (.fork (.fork (.fork (.fork (.tip 368) (.tip 11936)) (.tip 6224)) (.fork
    (.fork (.tip 3328) (.tip 14992)) (.tip 9009))) (.fork (.fork (.fork (.tip 1888) (.tip 13488))
    (.tip 7600)) (.fork (.tip 4784) (.tip 10464)))) (.fork (.fork (.fork (.fork (.tip 1136) (.tip
    12688)) (.tip 6912)) (.fork (.fork (.tip 4048) (.tip 15840)) (.tip 9728))) (.fork (.fork (.fork
    (.tip 2593) (.tip 14225)) (.tip 8304)) (.fork (.tip 5488) (.tip 11200)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 193) (.tip 11744)) (.tip 6032)) (.fork (.fork (.tip 3152) (.tip
    14784)) (.tip 8832))) (.fork (.fork (.fork (.tip 1696) (.tip 13296)) (.tip 7425)) (.fork (.tip
    4608) (.tip 10288)))) (.fork (.fork (.fork (.fork (.tip 928) (.tip 12496)) (.tip 6737)) (.fork
    (.fork (.tip 3872) (.tip 15600)) (.tip 9537))) (.fork (.fork (.fork (.tip 2417) (.tip 14048))
    (.tip 8129)) (.fork (.tip 5297) (.tip 11024))))) (.fork (.fork (.fork (.fork (.fork (.tip 576)
    (.tip 12112)) (.tip 6400)) (.fork (.fork (.tip 3504) (.tip 15184)) (.tip 9185))) (.fork (.fork
    (.fork (.tip 2080) (.tip 13681)) (.tip 7776)) (.fork (.tip 4944) (.tip 10640)))) (.fork (.fork
    (.fork (.fork (.tip 1313) (.tip 12896)) (.tip 7088)) (.fork (.fork (.tip 4225) (.tip 16032))
    (.tip 9904))) (.fork (.fork (.fork (.tip 2784) (.tip 14416)) (.tip 8481)) (.fork (.tip 5680)
    (.tip 11377))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112) (.tip 11664))
    (.tip 5952)) (.fork (.fork (.tip 3056) (.tip 14688)) (.tip 8737))) (.fork (.fork (.fork (.tip
    1600) (.tip 13200)) (.tip 7344)) (.fork (.tip 4512) (.tip 10177)))) (.fork (.fork (.fork (.fork
    (.tip 833) (.tip 12400)) (.tip 6656)) (.fork (.fork (.tip 3792) (.tip 15488)) (.tip 9441)))
    (.fork (.fork (.fork (.tip 2336) (.tip 13952)) (.tip 8048)) (.fork (.tip 5216) (.tip 10912)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 464) (.tip 12017)) (.tip 6304)) (.fork (.fork (.tip
    3408) (.tip 15089)) (.tip 9104))) (.fork (.fork (.fork (.tip 1984) (.tip 13584)) (.tip 7696))
    (.fork (.tip 4864) (.tip 10545)))) (.fork (.fork (.fork (.fork (.tip 1233) (.tip 12784)) (.tip
    7008)) (.fork (.fork (.tip 4144) (.tip 15937)) (.tip 9824))) (.fork (.fork (.fork (.tip 2688)
    (.tip 14320)) (.tip 8385)) (.fork (.tip 5569) (.tip 11296)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 288) (.tip 11840)) (.tip 6128)) (.fork (.fork (.tip 3233) (.tip 14896))
    (.tip 8928))) (.fork (.fork (.fork (.tip 1792) (.tip 13392)) (.tip 7520)) (.fork (.tip 4689)
    (.tip 10384)))) (.fork (.fork (.fork (.fork (.tip 1025) (.tip 12592)) (.tip 6817)) (.fork (.fork
    (.tip 3968) (.tip 15712)) (.tip 9633))) (.fork (.fork (.fork (.tip 2512) (.tip 14129)) (.tip
    8224)) (.fork (.tip 5392) (.tip 11104))))) (.fork (.fork (.fork (.fork (.fork (.tip 672) (.tip
    12193)) (.tip 6480)) (.fork (.fork (.tip 3585) (.tip 15297)) (.tip 9280))) (.fork (.fork (.fork
    (.tip 2160) (.tip 13777)) (.tip 7856)) (.fork (.tip 5040) (.tip 10737)))) (.fork (.fork (.fork
    (.fork (.tip 1408) (.tip 12993)) (.tip 7184)) (.fork (.tip 4320) (.tip 9985))) (.fork (.fork
    (.fork (.tip 2896) (.tip 14497)) (.tip 8576)) (.fork (.tip 5776) (.tip 11488)))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 65) (.tip 11616)) (.tip 5904)) (.fork
    (.fork (.tip 3024) (.tip 14640)) (.tip 8704))) (.fork (.fork (.fork (.tip 1537) (.tip 13152))
    (.tip 7297)) (.fork (.tip 4464) (.tip 10128)))) (.fork (.fork (.fork (.fork (.tip 800) (.tip
    12352)) (.tip 6609)) (.fork (.fork (.tip 3744) (.tip 15440)) (.tip 9408))) (.fork (.fork (.fork
    (.tip 2288) (.tip 13905)) (.tip 8000)) (.fork (.tip 5168) (.tip 10864))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 416) (.tip 11969)) (.tip 6257)) (.fork (.fork (.tip 3376) (.tip 15041))
    (.tip 9056))) (.fork (.fork (.fork (.tip 1921) (.tip 13536)) (.tip 7648)) (.fork (.tip 4816)
    (.tip 10497)))) (.fork (.fork (.fork (.fork (.tip 1185) (.tip 12736)) (.tip 6945)) (.fork (.fork
    (.tip 4112) (.tip 15889)) (.tip 9776))) (.fork (.fork (.fork (.tip 2641) (.tip 14272)) (.tip
    8352)) (.fork (.tip 5520) (.tip 11233)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 240)
    (.tip 11792)) (.tip 6080)) (.fork (.fork (.tip 3200) (.tip 14832)) (.tip 8880))) (.fork (.fork
    (.fork (.tip 1744) (.tip 13344)) (.tip 7473)) (.fork (.tip 4641) (.tip 10336)))) (.fork (.fork
    (.fork (.fork (.tip 992) (.tip 12544)) (.tip 6784)) (.fork (.fork (.tip 3920) (.tip 15648))
    (.tip 9600))) (.fork (.fork (.fork (.tip 2465) (.tip 14096)) (.tip 8176)) (.fork (.tip 5344)
    (.tip 11056))))) (.fork (.fork (.fork (.fork (.fork (.tip 624) (.tip 12160)) (.tip 6433)) (.fork
    (.fork (.tip 3552) (.tip 15248)) (.tip 9232))) (.fork (.fork (.fork (.tip 2113) (.tip 13729))
    (.tip 7809)) (.fork (.tip 4992) (.tip 10704)))) (.fork (.fork (.fork (.fork (.tip 1361) (.tip
    12960)) (.tip 7136)) (.fork (.tip 4273) (.tip 9952))) (.fork (.fork (.fork (.tip 2848) (.tip
    14464)) (.tip 8528)) (.fork (.tip 5729) (.tip 11425))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 160) (.tip 11696)) (.tip 6000)) (.fork (.fork (.tip 3104) (.tip 14736))
    (.tip 8785))) (.fork (.fork (.fork (.tip 1648) (.tip 13248)) (.tip 7392)) (.fork (.tip 4545)
    (.tip 10240)))) (.fork (.fork (.fork (.fork (.tip 880) (.tip 12448)) (.tip 6704)) (.fork (.fork
    (.tip 3825) (.tip 15536)) (.tip 9489))) (.fork (.fork (.fork (.tip 2384) (.tip 14000)) (.tip
    8096)) (.fork (.tip 5249) (.tip 10976))))) (.fork (.fork (.fork (.fork (.fork (.tip 512) (.tip
    12064)) (.tip 6353)) (.fork (.fork (.tip 3456) (.tip 15136)) (.tip 9152))) (.fork (.fork (.fork
    (.tip 2032) (.tip 13633)) (.tip 7728)) (.fork (.tip 4912) (.tip 10592)))) (.fork (.fork (.fork
    (.fork (.tip 1280) (.tip 12833)) (.tip 7041)) (.fork (.fork (.tip 4192) (.tip 15985)) (.tip
    9872))) (.fork (.fork (.fork (.tip 2736) (.tip 14368)) (.tip 8448)) (.fork (.tip 5632) (.tip
    11344)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 321) (.tip 11888)) (.tip 6176))
    (.fork (.fork (.tip 3280) (.tip 14944)) (.tip 8961))) (.fork (.fork (.fork (.tip 1840) (.tip
    13440)) (.tip 7568)) (.fork (.tip 4736) (.tip 10416)))) (.fork (.fork (.fork (.fork (.tip 1088)
    (.tip 12640)) (.tip 6864)) (.fork (.fork (.tip 4016) (.tip 15776)) (.tip 9681))) (.fork (.fork
    (.fork (.tip 2560) (.tip 14177)) (.tip 8257)) (.fork (.tip 5440) (.tip 11152))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 705) (.tip 12241)) (.tip 6528)) (.fork (.fork (.tip 3632) (.tip
    15345)) (.tip 9313))) (.fork (.fork (.fork (.tip 2208) (.tip 13824)) (.tip 7904)) (.fork (.tip
    5088) (.tip 10784)))) (.fork (.fork (.fork (.fork (.tip 1441) (.tip 13056)) (.tip 7216)) (.fork
    (.tip 4368) (.tip 10032))) (.fork (.fork (.fork (.tip 2928) (.tip 14545)) (.tip 8609)) (.fork
    (.tip 5824) (.tip 11536))))))))))) σ)
  numSlots := 1398
  kept := Store.get step33Kept
  numPivots := 512
  pivot := Store.get step33Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 4) (.tip 719)) (.tip 1459)) (.fork (.fork (.tip 445) (.tip 1027)) (.tip
    856))) (.fork (.fork (.fork (.tip 766) (.tip 1165)) (.tip 1036)) (.fork (.tip 805) (.tip 991))))
    (.fork (.fork (.fork (.fork (.tip 68) (.tip 808)) (.tip 411)) (.fork (.fork (.tip 451) (.tip
    649)) (.tip 571))) (.fork (.fork (.fork (.tip 144) (.tip 954)) (.tip 522)) (.fork (.tip 336)
    (.tip 735))))) (.fork (.fork (.fork (.fork (.fork (.tip 1522) (.tip 813)) (.tip 1535)) (.fork
    (.fork (.tip 52) (.tip 1050)) (.tip 353))) (.fork (.fork (.fork (.tip 790) (.tip 1309)) (.tip
    659)) (.fork (.tip 321) (.tip 1120)))) (.fork (.fork (.fork (.fork (.tip 72) (.tip 858)) (.tip
    703)) (.fork (.fork (.tip 1475) (.tip 1092)) (.tip 577))) (.fork (.fork (.fork (.tip 168) (.tip
    993)) (.tip 1219)) (.fork (.tip 360) (.tip 868)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 20) (.tip 398)) (.tip 1466)) (.fork (.fork (.tip 731) (.tip 1032)) (.tip 1153))) (.fork
    (.fork (.fork (.tip 709) (.tip 906)) (.tip 658)) (.fork (.tip 303) (.tip 1210)))) (.fork (.fork
    (.fork (.fork (.tip 724) (.tip 152)) (.tip 251)) (.fork (.fork (.tip 214) (.tip 527)) (.tip
    836))) (.fork (.fork (.fork (.tip 734) (.tip 773)) (.tip 534)) (.fork (.tip 1342) (.tip 747)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 1523) (.tip 1201)) (.tip 802)) (.fork (.fork (.tip 237)
    (.tip 1472)) (.tip 950))) (.fork (.fork (.fork (.tip 1406) (.tip 499)) (.tip 196)) (.fork (.tip
    1205) (.tip 368)))) (.fork (.fork (.fork (.fork (.tip 84) (.tip 873)) (.tip 329)) (.fork (.fork
    (.tip 271) (.tip 55)) (.tip 1421))) (.fork (.fork (.fork (.tip 812) (.tip 1005)) (.tip 561))
    (.fork (.tip 369) (.tip 1385))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12)
    (.tip 792)) (.tip 955)) (.fork (.fork (.tip 1412) (.tip 656)) (.tip 1403))) (.fork (.fork (.fork
    (.tip 698) (.tip 897)) (.tip 920)) (.fork (.tip 652) (.tip 1468)))) (.fork (.fork (.fork (.fork
    (.tip 51) (.tip 843)) (.tip 457)) (.fork (.fork (.tip 17) (.tip 644)) (.tip 640))) (.fork (.fork
    (.fork (.tip 433) (.tip 1261)) (.tip 525)) (.fork (.tip 1450) (.tip 776))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 364) (.tip 356)) (.tip 1354)) (.fork (.fork (.tip 41) (.tip 257))
    (.tip 884))) (.fork (.fork (.fork (.tip 1417) (.tip 1045)) (.tip 507)) (.fork (.tip 1492) (.tip
    1390)))) (.fork (.fork (.fork (.fork (.tip 29) (.tip 864)) (.tip 444)) (.fork (.fork (.tip 1331)
    (.tip 199)) (.tip 379))) (.fork (.fork (.fork (.tip 1315) (.tip 464)) (.tip 1156)) (.fork (.tip
    1307) (.tip 765)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 73) (.tip 512)) (.tip
    1264)) (.fork (.fork (.tip 1049) (.tip 1041)) (.tip 597))) (.fork (.fork (.fork (.tip 111) (.tip
    326)) (.tip 492)) (.fork (.tip 952) (.tip 702)))) (.fork (.fork (.fork (.fork (.tip 380) (.tip
    849)) (.tip 429)) (.fork (.fork (.tip 1336) (.tip 206)) (.tip 642))) (.fork (.fork (.fork (.tip
    80) (.tip 50)) (.tip 964)) (.fork (.tip 130) (.tip 469))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 661) (.tip 646)) (.tip 995)) (.fork (.fork (.tip 400) (.tip 1068)) (.tip 193))) (.fork
    (.fork (.fork (.tip 923) (.tip 421)) (.tip 516)) (.fork (.tip 1505) (.tip 395)))) (.fork (.fork
    (.fork (.fork (.tip 739) (.tip 1078)) (.tip 462)) (.fork (.tip 1009) (.tip 672))) (.fork (.fork
    (.fork (.tip 1301) (.tip 1014)) (.tip 332)) (.fork (.tip 911) (.tip 780)))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip 526)) (.tip 1460)) (.fork (.fork (.tip
    207) (.tip 284)) (.tip 579))) (.fork (.fork (.fork (.tip 740) (.tip 891)) (.tip 471)) (.fork
    (.tip 382) (.tip 681)))) (.fork (.fork (.fork (.fork (.tip 85) (.tip 840)) (.tip 926)) (.fork
    (.fork (.tip 236) (.tip 1115)) (.tip 1225))) (.fork (.fork (.fork (.tip 371) (.tip 562)) (.tip
    167)) (.fork (.tip 1463) (.tip 1211))))) (.fork (.fork (.fork (.fork (.fork (.tip 239) (.tip
    229)) (.tip 1349)) (.fork (.fork (.tip 228) (.tip 1052)) (.tip 508))) (.fork (.fork (.fork (.tip
    1111) (.tip 967)) (.tip 475)) (.fork (.tip 716) (.tip 714)))) (.fork (.fork (.fork (.fork (.tip
    586) (.tip 1181)) (.tip 1534)) (.fork (.fork (.tip 779) (.tip 1101)) (.tip 654))) (.fork (.fork
    (.fork (.tip 1082) (.tip 946)) (.tip 940)) (.fork (.tip 935) (.tip 565)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 24) (.tip 146)) (.tip 1207)) (.fork (.fork (.tip 845) (.tip
    1312)) (.tip 853))) (.fork (.fork (.fork (.tip 310) (.tip 796)) (.tip 547)) (.fork (.tip 306)
    (.tip 696)))) (.fork (.fork (.fork (.fork (.tip 736) (.tip 1085)) (.tip 493)) (.fork (.fork
    (.tip 142) (.tip 482)) (.tip 824))) (.fork (.fork (.fork (.tip 91) (.tip 978)) (.tip 537))
    (.fork (.tip 1429) (.tip 530))))) (.fork (.fork (.fork (.fork (.fork (.tip 289) (.tip 874))
    (.tip 399)) (.fork (.fork (.tip 181) (.tip 665)) (.tip 621))) (.fork (.fork (.fork (.tip 129)
    (.tip 1456)) (.tip 274)) (.fork (.tip 932) (.tip 524)))) (.fork (.fork (.fork (.fork (.tip 542)
    (.tip 1333)) (.tip 850)) (.fork (.fork (.tip 1517) (.tip 1119)) (.tip 1258))) (.fork (.fork
    (.fork (.tip 1361) (.tip 1150)) (.tip 974)) (.fork (.tip 1513) (.tip 1373))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 19) (.tip 878)) (.tip 1465)) (.fork (.fork (.tip 216)
    (.tip 917)) (.tip 585))) (.fork (.fork (.fork (.tip 1061) (.tip 1063)) (.tip 220)) (.fork (.tip
    1273) (.tip 425)))) (.fork (.fork (.fork (.fork (.tip 1175) (.tip 338)) (.tip 420)) (.fork
    (.fork (.tip 32) (.tip 1086)) (.tip 633))) (.fork (.fork (.fork (.tip 156) (.tip 969)) (.tip
    601)) (.fork (.tip 348) (.tip 761))))) (.fork (.fork (.fork (.fork (.fork (.tip 409) (.tip
    1006)) (.tip 1265)) (.fork (.fork (.tip 234) (.tip 1186)) (.tip 860))) (.fork (.fork (.fork
    (.tip 126) (.tip 638)) (.tip 218)) (.fork (.tip 330) (.tip 1282)))) (.fork (.fork (.fork (.fork
    (.tip 415) (.tip 1435)) (.tip 450)) (.fork (.fork (.tip 170) (.tip 26)) (.tip 660))) (.fork
    (.fork (.fork (.tip 186) (.tip 295)) (.tip 558)) (.fork (.tip 1289) (.tip 771)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 74) (.tip 581)) (.tip 1199)) (.fork (.fork (.tip 575)
    (.tip 622)) (.tip 538))) (.fork (.fork (.fork (.tip 114) (.tip 921)) (.tip 498)) (.fork (.tip
    1352) (.tip 1427)))) (.fork (.fork (.fork (.fork (.tip 209) (.tip 1019)) (.tip 266)) (.fork
    (.fork (.tip 264) (.tip 683)) (.tip 648))) (.fork (.fork (.fork (.tip 190) (.tip 987)) (.tip
    546)) (.fork (.tip 354) (.tip 753))))) (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip 1387))
    (.tip 1048)) (.fork (.fork (.tip 401) (.tip 688)) (.tip 1441))) (.fork (.fork (.fork (.tip 478)
    (.tip 1132)) (.tip 634)) (.fork (.tip 1237) (.tip 680)))) (.fork (.fork (.fork (.fork (.tip 90)
    (.tip 882)) (.tip 695)) (.fork (.tip 288) (.tip 1096))) (.fork (.fork (.fork (.tip 815) (.tip
    460)) (.tip 570)) (.fork (.tip 889) (.tip 783))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 3) (.tip 786)) (.tip 1324)) (.fork (.fork (.tip 446) (.tip 1028))
    (.tip 576))) (.fork (.fork (.fork (.tip 1213) (.tip 888)) (.tip 1037)) (.fork (.tip 294) (.tip
    992)))) (.fork (.fork (.fork (.fork (.tip 48) (.tip 809)) (.tip 301)) (.fork (.fork (.tip 452)
    (.tip 1080)) (.tip 1003))) (.fork (.fork (.fork (.tip 347) (.tip 553)) (.tip 158)) (.fork (.tip
    1462) (.tip 1040))))) (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 143)) (.tip 1268))
    (.fork (.fork (.tip 53) (.tip 1480)) (.tip 883))) (.fork (.fork (.fork (.tip 997) (.tip 1139))
    (.tip 269)) (.fork (.tip 671) (.tip 1057)))) (.fork (.fork (.fork (.fork (.tip 75) (.tip 1180))
    (.tip 704)) (.fork (.fork (.tip 1496) (.tip 1095)) (.tip 578))) (.fork (.fork (.fork (.tip 1081)
    (.tip 996)) (.tip 552)) (.fork (.tip 893) (.tip 869)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 76) (.tip 245)) (.tip 1376)) (.fork (.fork (.tip 219) (.tip 605)) (.tip 591)))
    (.fork (.fork (.fork (.tip 105) (.tip 1217)) (.tip 412)) (.fork (.tip 1274) (.tip 693)))) (.fork
    (.fork (.fork (.fork (.tip 725) (.tip 1529)) (.tip 721)) (.fork (.fork (.tip 215) (.tip 788))
    (.tip 823))) (.fork (.fork (.fork (.tip 37) (.tip 866)) (.tip 913)) (.fork (.tip 1507) (.tip
    515))))) (.fork (.fork (.fork (.fork (.fork (.tip 122) (.tip 825)) (.tip 829)) (.fork (.fork
    (.tip 240) (.tip 1478)) (.tip 595))) (.fork (.fork (.fork (.tip 1124) (.tip 1018)) (.tip 454))
    (.fork (.tip 1436) (.tip 723)))) (.fork (.fork (.fork (.fork (.tip 541) (.tip 566)) (.tip 456))
    (.fork (.fork (.tip 1516) (.tip 56)) (.tip 663))) (.fork (.fork (.fork (.tip 2) (.tip 1163))
    (.tip 973)) (.fork (.tip 372) (.tip 1360))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 14) (.tip 795)) (.tip 387)) (.fork (.fork (.tip 749) (.tip 848)) (.tip 1189))) (.fork
    (.fork (.fork (.tip 727) (.tip 900)) (.tip 477)) (.fork (.tip 653) (.tip 424)))) (.fork (.fork
    (.fork (.fork (.tip 1174) (.tip 846)) (.tip 458)) (.fork (.fork (.tip 35) (.tip 938)) (.tip
    691))) (.fork (.fork (.fork (.tip 153) (.tip 963)) (.tip 528)) (.fork (.tip 1486) (.tip
    1178))))) (.fork (.fork (.fork (.fork (.fork (.tip 340) (.tip 241)) (.tip 1483)) (.fork (.fork
    (.tip 231) (.tip 1059)) (.tip 612))) (.fork (.fork (.fork (.tip 1112) (.tip 933)) (.tip 217))
    (.fork (.tip 1493) (.tip 720)))) (.fork (.fork (.fork (.fork (.tip 244) (.tip 867)) (.tip 1004))
    (.fork (.fork (.tip 276) (.tip 25)) (.tip 293))) (.fork (.fork (.fork (.tip 183) (.tip 999))
    (.tip 1408)) (.fork (.tip 1288) (.tip 768)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    30) (.tip 305)) (.tip 1198)) (.fork (.fork (.tip 127) (.tip 1259)) (.tip 260))) (.fork (.fork
    (.fork (.tip 1256) (.tip 918)) (.tip 737)) (.fork (.tip 315) (.tip 1397)))) (.fork (.fork (.fork
    (.fork (.tip 208) (.tip 755)) (.tip 265)) (.fork (.fork (.tip 261) (.tip 437)) (.tip 793)))
    (.fork (.fork (.fork (.tip 92) (.tip 676)) (.tip 965)) (.fork (.tip 902) (.tip 470))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 667) (.tip 1222)) (.tip 405)) (.fork (.fork (.tip 133) (.tip
    685)) (.tip 194))) (.fork (.fork (.fork (.tip 135) (.tip 277)) (.tip 519)) (.fork (.tip 821)
    (.tip 732)))) (.fork (.fork (.fork (.fork (.tip 275) (.tip 904)) (.tip 694)) (.fork (.tip 1141)
    (.tip 1099))) (.fork (.fork (.fork (.tip 608) (.tip 286)) (.tip 374)) (.fork (.tip 378) (.tip
    1183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 13) (.tip 1285))
    (.tip 1325)) (.fork (.fork (.tip 210) (.tip 1023)) (.tip 857))) (.fork (.fork (.fork (.tip 697)
    (.tip 1166)) (.tip 919)) (.fork (.tip 297) (.tip 684)))) (.fork (.fork (.fork (.fork (.tip 86)
    (.tip 230)) (.tip 414)) (.fork (.fork (.tip 97) (.tip 1083)) (.tip 1226))) (.fork (.fork (.fork
    (.tip 147) (.tip 436)) (.tip 176)) (.fork (.tip 342) (.tip 741))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 344) (.tip 355)) (.tip 916)) (.fork (.fork (.tip 65) (.tip 256)) (.tip 509)))
    (.fork (.fork (.fork (.tip 1030) (.tip 930)) (.tip 365)) (.fork (.tip 1295) (.tip 1327))))
    (.fork (.fork (.fork (.fork (.tip 28) (.tip 1346)) (.tip 982)) (.fork (.fork (.tip 270) (.tip
    1104)) (.tip 886))) (.fork (.fork (.fork (.tip 177) (.tip 1235)) (.tip 880)) (.fork (.tip 1319)
    (.tip 1168)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 77) (.tip 804)) (.tip 1208))
    (.fork (.fork (.tip 842) (.tip 1035)) (.tip 594))) (.fork (.fork (.fork (.tip 108) (.tip 797))
    (.tip 489)) (.fork (.tip 838) (.tip 1322)))) (.fork (.fork (.fork (.fork (.tip 385) (.tip 1196))
    (.tip 722)) (.fork (.fork (.tip 255) (.tip 569)) (.tip 1442))) (.fork (.fork (.fork (.tip 79)
    (.tip 49)) (.tip 540)) (.fork (.tip 1430) (.tip 750))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 173) (.tip 826)) (.tip 994)) (.fork (.fork (.tip 182) (.tip 1062)) (.tip 624))) (.fork
    (.fork (.fork (.tip 922) (.tip 247)) (.tip 559)) (.fork (.tip 1034) (.tip 335)))) (.fork (.fork
    (.fork (.fork (.tip 700) (.tip 745)) (.tip 851)) (.fork (.tip 282) (.tip 1378))) (.fork (.fork
    (.fork (.tip 195) (.tip 1151)) (.tip 567)) (.fork (.tip 910) (.tip 943))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 798)) (.tip 1375)) (.fork (.fork (.tip 962)
    (.tip 1029)) (.tip 1471))) (.fork (.fork (.fork (.tip 752) (.tip 1064)) (.tip 221)) (.fork (.tip
    817) (.tip 407)))) (.fork (.fork (.fork (.fork (.tip 57) (.tip 572)) (.tip 113)) (.fork (.fork
    (.tip 448) (.tip 263)) (.tip 406))) (.fork (.fork (.fork (.tip 159) (.tip 972)) (.tip 602))
    (.fork (.tip 1291) (.tip 744))))) (.fork (.fork (.fork (.fork (.fork (.tip 410) (.tip 1249))
    (.tip 1531)) (.fork (.fork (.tip 62) (.tip 1520)) (.tip 863))) (.fork (.fork (.fork (.tip 1193)
    (.tip 502)) (.tip 510)) (.fork (.tip 1504) (.tip 1283)))) (.fork (.fork (.fork (.fork (.tip 877)
    (.tip 1087)) (.tip 328)) (.fork (.fork (.tip 107) (.tip 1113)) (.tip 1510))) (.fork (.fork
    (.fork (.tip 811) (.tip 296)) (.tip 1157)) (.fork (.tip 1321) (.tip 1304)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 100) (.tip 810)) (.tip 785)) (.fork (.fork (.tip 947) (.tip
    623)) (.tip 352))) (.fork (.fork (.fork (.tip 117) (.tip 1400)) (.tip 501)) (.fork (.tip 1271)
    (.tip 708)))) (.fork (.fork (.fork (.fork (.tip 449) (.tip 1022)) (.tip 435)) (.fork (.fork
    (.tip 1474) (.tip 1089)) (.tip 1228))) (.fork (.fork (.fork (.tip 191) (.tip 1042)) (.tip 1117))
    (.fork (.tip 1379) (.tip 756))))) (.fork (.fork (.fork (.fork (.fork (.tip 67) (.tip 1366))
    (.tip 1109)) (.fork (.fork (.tip 246) (.tip 1114)) (.tip 337))) (.fork (.fork (.fork (.tip 479)
    (.tip 951)) (.tip 635)) (.fork (.tip 1238) (.tip 311)))) (.fork (.fork (.fork (.fork (.tip 211)
    (.tip 1079)) (.tip 465)) (.fork (.tip 362) (.tip 675))) (.fork (.fork (.fork (.tip 198) (.tip
    682)) (.tip 679)) (.fork (.tip 871) (.tip 1055)))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 598)) (.tip 872)) (.fork (.fork (.tip 201)
    (.tip 283)) (.tip 1066))) (.fork (.fork (.fork (.tip 1318) (.tip 139)) (.tip 468)) (.fork (.tip
    291) (.tip 678)))) (.fork (.fork (.fork (.fork (.tip 202) (.tip 834)) (.tip 505)) (.fork (.fork
    (.tip 235) (.tip 1077)) (.tip 596))) (.fork (.fork (.fork (.tip 370) (.tip 746)) (.tip 166))
    (.fork (.tip 1094) (.tip 738))))) (.fork (.fork (.fork (.fork (.fork (.tip 238) (.tip 832))
    (.tip 1348)) (.fork (.fork (.tip 200) (.tip 533)) (.tip 603))) (.fork (.fork (.fork (.tip 120)
    (.tip 1490)) (.tip 361)) (.fork (.tip 715) (.tip 711)))) (.fork (.fork (.fork (.fork (.tip 224)
    (.tip 713)) (.tip 438)) (.fork (.fork (.tip 778) (.tip 322)) (.tip 651))) (.fork (.fork (.fork
    (.tip 1330) (.tip 1043)) (.tip 1129)) (.fork (.tip 934) (.tip 759)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 95) (.tip 145)) (.tip 673)) (.fork (.fork (.tip 844) (.tip 1528))
    (.tip 588))) (.fork (.fork (.fork (.tip 102) (.tip 909)) (.tip 308)) (.fork (.tip 818) (.tip
    1105)))) (.fork (.fork (.fork (.fork (.tip 60) (.tip 1084)) (.tip 1135)) (.fork (.fork (.tip
    249) (.tip 278)) (.tip 317))) (.fork (.fork (.fork (.tip 589) (.tip 975)) (.tip 896)) (.fork
    (.tip 1292) (.tip 529))))) (.fork (.fork (.fork (.fork (.fork (.tip 172) (.tip 1250)) (.tip
    396)) (.fork (.fork (.tip 431) (.tip 664)) (.tip 977))) (.fork (.fork (.fork (.tip 674) (.tip
    503)) (.tip 513)) (.fork (.tip 931) (.tip 523)))) (.fork (.fork (.fork (.fork (.tip 98) (.tip
    1088)) (.tip 757)) (.fork (.fork (.tip 392) (.tip 1116)) (.tip 1444))) (.fork (.fork (.fork
    (.tip 189) (.tip 1453)) (.tip 881)) (.fork (.tip 1424) (.tip 1477))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 43) (.tip 440)) (.tip 384)) (.fork (.fork (.tip 334) (.tip
    1144)) (.tip 1270))) (.fork (.fork (.fork (.tip 99) (.tip 544)) (.tip 103)) (.fork (.tip 300)
    (.tip 718)))) (.fork (.fork (.fork (.fork (.tip 557) (.tip 428)) (.tip 417)) (.fork (.fork (.tip
    31) (.tip 517)) (.tip 155))) (.fork (.fork (.fork (.tip 150) (.tip 960)) (.tip 254)) (.fork
    (.tip 345) (.tip 760))))) (.fork (.fork (.fork (.fork (.fork (.tip 521) (.tip 819)) (.tip 1469))
    (.fork (.fork (.tip 148) (.tip 1056)) (.tip 859))) (.fork (.fork (.fork (.tip 1031) (.tip 637))
    (.tip 473)) (.fork (.tip 327) (.tip 1328)))) (.fork (.fork (.fork (.fork (.tip 81) (.tip 989))
    (.tip 983)) (.fork (.fork (.tip 169) (.tip 1107)) (.tip 657))) (.fork (.fork (.fork (.tip 180)
    (.tip 10)) (.tip 1220)) (.fork (.tip 1280) (.tip 1169)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 27) (.tip 580)) (.tip 1160)) (.fork (.fork (.tip 770) (.tip 1367)) (.tip 628)))
    (.fork (.fork (.fork (.tip 1339) (.tip 1276)) (.tip 1234)) (.fork (.tip 839) (.tip 1426))))
    (.fork (.fork (.fork (.fork (.tip 110) (.tip 852)) (.tip 1286)) (.fork (.fork (.tip 258) (.tip
    593)) (.tip 617))) (.fork (.fork (.fork (.tip 7) (.tip 984)) (.tip 543)) (.fork (.tip 137) (.tip
    325))))) (.fork (.fork (.fork (.fork (.fork (.tip 1457) (.tip 827)) (.tip 592)) (.fork (.fork
    (.tip 188) (.tip 1071)) (.tip 47))) (.fork (.fork (.fork (.tip 787) (.tip 248)) (.tip 484))
    (.fork (.tip 1499) (.tip 1024)))) (.fork (.fork (.fork (.fork (.tip 389) (.tip 1334)) (.tip
    1231)) (.fork (.tip 285) (.tip 1484))) (.fork (.fork (.fork (.tip 814) (.tip 908)) (.tip 1093))
    (.fork (.tip 442) (.tip 944)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 6) (.tip 789)) (.tip 1138)) (.fork (.fork (.tip 506) (.tip 655)) (.tip 1297))) (.fork
    (.fork (.fork (.tip 320) (.tip 894)) (.tip 568)) (.fork (.tip 613) (.tip 584)))) (.fork (.fork
    (.fork (.fork (.tip 316) (.tip 476)) (.tip 535)) (.fork (.fork (.tip 197) (.tip 643)) (.tip
    958))) (.fork (.fork (.fork (.tip 487) (.tip 554)) (.tip 119)) (.fork (.tip 1246) (.tip 775)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 1525) (.tip 833)) (.tip 1432)) (.fork (.fork (.tip 40)
    (.tip 1414)) (.tip 606))) (.fork (.fork (.fork (.tip 998) (.tip 927)) (.tip 1526)) (.fork (.tip
    901) (.tip 1058)))) (.fork (.fork (.fork (.fork (.tip 184) (.tip 861)) (.tip 1073)) (.fork
    (.fork (.tip 647) (.tip 610)) (.tip 71))) (.fork (.fork (.fork (.tip 174) (.tip 463)) (.tip
    1481)) (.fork (.tip 1306) (.tip 980)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 160)
    (.tip 511)) (.tip 390)) (.fork (.fork (.tip 222) (.tip 1439)) (.tip 358))) (.fork (.fork (.fork
    (.tip 1069) (.tip 912)) (.tip 413)) (.fork (.tip 309) (.tip 699)))) (.fork (.fork (.fork (.fork
    (.tip 748) (.tip 1126)) (.tip 887)) (.fork (.fork (.tip 1075) (.tip 205)) (.tip 639))) (.fork
    (.fork (.fork (.tip 38) (.tip 899)) (.tip 625)) (.fork (.tip 1448) (.tip 232))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 118) (.tip 828)) (.tip 830)) (.fork (.fork (.tip 243) (.tip 1127))
    (.tip 46))) (.fork (.fork (.fork (.tip 1097) (.tip 1313)) (.tip 455)) (.fork (.tip 1240) (.tip
    394)))) (.fork (.fork (.fork (.fork (.tip 742) (.tip 1294)) (.tip 459)) (.fork (.fork (.tip
    1357) (.tip 23)) (.tip 666))) (.fork (.fork (.fork (.tip 1300) (.tip 1008)) (.tip 331)) (.fork
    (.tip 1411) (.tip 1298))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip
    397)) (.tip 929)) (.fork (.fork (.tip 730) (.tip 706)) (.tip 1190))) (.fork (.fork (.fork (.tip
    782) (.tip 903)) (.tip 480)) (.fork (.tip 1013) (.tip 690)))) (.fork (.fork (.fork (.fork (.tip
    1393) (.tip 151)) (.tip 250)) (.fork (.fork (.tip 101) (.tip 496)) (.tip 692))) (.fork (.fork
    (.fork (.tip 733) (.tip 772)) (.tip 531)) (.fork (.tip 1487) (.tip 1060))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 36) (.tip 822)) (.tip 1000)) (.fork (.fork (.tip 58) (.tip 1511))
    (.tip 615))) (.fork (.fork (.fork (.tip 1405) (.tip 939)) (.tip 418)) (.fork (.tip 1204) (.tip
    367)))) (.fork (.fork (.fork (.fork (.tip 587) (.tip 1255)) (.tip 1454)) (.fork (.fork (.tip
    391) (.tip 115)) (.tip 728))) (.fork (.fork (.fork (.tip 1184) (.tip 1002)) (.tip 1409)) (.fork
    (.tip 366) (.tip 1384)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 164) (.tip 313))
    (.tip 985)) (.fork (.fork (.tip 763) (.tip 1047)) (.tip 629))) (.fork (.fork (.fork (.tip 1016)
    (.tip 924)) (.tip 497)) (.fork (.tip 318) (.tip 1102)))) (.fork (.fork (.fork (.fork (.tip 69)
    (.tip 855)) (.tip 226)) (.fork (.fork (.tip 1172) (.tip 404)) (.tip 1148))) (.fork (.fork (.fork
    (.tip 165) (.tip 677)) (.tip 971)) (.fork (.tip 357) (.tip 350))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 668) (.tip 1223)) (.tip 408)) (.fork (.fork (.tip 298) (.tip 686)) (.tip 551)))
    (.fork (.fork (.fork (.tip 141) (.tip 948)) (.tip 319)) (.fork (.tip 333) (.tip 1381)))) (.fork
    (.fork (.fork (.fork (.tip 83) (.tip 905)) (.tip 88)) (.fork (.tip 1142) (.tip 466))) (.fork
    (.fork (.fork (.tip 1090) (.tip 287)) (.tip 620)) (.fork (.tip 381) (.tip 1420))))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 599)) (.tip 1363))
    (.fork (.fork (.tip 204) (.tip 1020)) (.tip 1067))) (.fork (.fork (.fork (.tip 767) (.tip 140))
    (.tip 481)) (.fork (.tip 806) (.tip 583)))) (.fork (.fork (.fork (.fork (.tip 203) (.tip 837))
    (.tip 986)) (.fork (.fork (.tip 134) (.tip 650)) (.tip 383))) (.fork (.fork (.fork (.tip 781)
    (.tip 957)) (.tip 175)) (.fork (.tip 339) (.tip 1369))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 343) (.tip 799)) (.tip 393)) (.fork (.fork (.tip 64) (.tip 959)) (.tip 290))) (.fork
    (.fork (.fork (.tip 791) (.tip 1310)) (.tip 272)) (.fork (.tip 324) (.tip 1121)))) (.fork (.fork
    (.fork (.fork (.tip 376) (.tip 1345)) (.tip 1072)) (.fork (.fork (.tip 267) (.tip 1098)) (.tip
    70))) (.fork (.fork (.fork (.tip 171) (.tip 854)) (.tip 1130)) (.fork (.tip 1279) (.tip
    979)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 212)) (.tip 1244)) (.fork
    (.fork (.tip 841) (.tip 1438)) (.tip 1154))) (.fork (.fork (.fork (.tip 710) (.tip 1229)) (.tip
    486)) (.fork (.tip 1252) (.tip 1106)))) (.fork (.fork (.fork (.fork (.tip 63) (.tip 1195)) (.tip
    1136)) (.fork (.fork (.tip 252) (.tip 1145)) (.tip 636))) (.fork (.fork (.fork (.tip 590) (.tip
    898)) (.tip 800)) (.fork (.tip 1343) (.tip 304))))) (.fork (.fork (.fork (.fork (.fork (.tip
    490) (.tip 1202)) (.tip 803)) (.fork (.fork (.tip 259) (.tip 1370)) (.tip 618))) (.fork (.fork
    (.fork (.tip 1100) (.tip 500)) (.tip 388)) (.fork (.tip 1033) (.tip 726)))) (.fork (.fork (.fork
    (.fork (.tip 87) (.tip 1447)) (.tip 758)) (.fork (.fork (.tip 279) (.tip 22)) (.tip 1445)))
    (.fork (.fork (.fork (.tip 192) (.tip 907)) (.tip 564)) (.fork (.tip 1502) (.tip 1382)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 61) (.tip 631)) (.tip 956)) (.fork (.fork
    (.tip 961) (.tip 1026)) (.tip 582))) (.fork (.fork (.fork (.tip 751) (.tip 545)) (.tip 307))
    (.fork (.tip 1012) (.tip 687)))) (.fork (.fork (.fork (.fork (.tip 54) (.tip 604)) (.tip 112))
    (.fork (.fork (.tip 121) (.tip 262)) (.tip 630))) (.fork (.fork (.fork (.tip 403) (.tip 966))
    (.tip 154)) (.fork (.tip 1451) (.tip 1262))))) (.fork (.fork (.fork (.fork (.fork (.tip 125)
    (.tip 185)) (.tip 1355)) (.fork (.fork (.tip 149) (.tip 1415)) (.tip 862))) (.fork (.fork (.fork
    (.tip 1192) (.tip 936)) (.tip 178)) (.fork (.tip 1051) (.tip 1391)))) (.fork (.fork (.fork
    (.fork (.tip 377) (.tip 1399)) (.tip 447)) (.fork (.fork (.tip 106) (.tip 1110)) (.tip 794)))
    (.fork (.fork (.fork (.tip 1316) (.tip 11)) (.tip 555)) (.fork (.tip 363) (.tip 1303))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 163) (.tip 1402)) (.tip 784)) (.fork (.fork
    (.tip 1532) (.tip 1044)) (.tip 949))) (.fork (.fork (.fork (.tip 1015) (.tip 1277)) (.tip 495))
    (.fork (.tip 953) (.tip 705)))) (.fork (.fork (.fork (.fork (.tip 66) (.tip 1021)) (.tip 432))
    (.fork (.fork (.tip 1171) (.tip 281)) (.tip 645))) (.fork (.fork (.fork (.tip 8) (.tip 386))
    (.tip 970)) (.fork (.tip 131) (.tip 349))))) (.fork (.fork (.fork (.fork (.fork (.tip 662) (.tip
    831)) (.tip 1108)) (.fork (.fork (.tip 341) (.tip 1074)) (.tip 550))) (.fork (.fork (.fork (.tip
    138) (.tip 422)) (.tip 485)) (.fork (.tip 1241) (.tip 1025)))) (.fork (.fork (.fork (.fork (.tip
    82) (.tip 879)) (.tip 574)) (.fork (.tip 1010) (.tip 1514))) (.fork (.fork (.fork (.tip 769)
    (.tip 1017)) (.tip 619)) (.fork (.tip 928) (.tip 1054)))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 9) (.tip 439)) (.tip 1364)) (.fork (.fork (.tip 213) (.tip 847))
    (.tip 1372))) (.fork (.fork (.fork (.tip 96) (.tip 1337)) (.tip 474)) (.fork (.tip 614) (.tip
    701)))) (.fork (.fork (.fork (.fork (.tip 556) (.tip 427)) (.tip 536)) (.fork (.fork (.tip 34)
    (.tip 937)) (.tip 416))) (.fork (.fork (.fork (.tip 488) (.tip 563)) (.tip 253)) (.fork (.tip
    1247) (.tip 1177))))) (.fork (.fork (.fork (.fork (.fork (.tip 520) (.tip 816)) (.tip 1433))
    (.fork (.fork (.tip 124) (.tip 1053)) (.tip 609))) (.fork (.fork (.fork (.tip 123) (.tip 968))
    (.tip 472)) (.fork (.tip 1508) (.tip 717)))) (.fork (.fork (.fork (.fork (.tip 78) (.tip 988))
    (.tip 441)) (.fork (.fork (.tip 273) (.tip 611)) (.tip 292))) (.fork (.fork (.fork (.tip 1418)
    (.tip 128)) (.tip 1118)) (.fork (.tip 1214) (.tip 762)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 161) (.tip 807)) (.tip 1159)) (.fork (.fork (.tip 225) (.tip 1038)) (.tip 359)))
    (.fork (.fork (.fork (.tip 1070) (.tip 915)) (.tip 548)) (.fork (.tip 312) (.tip 1396)))) (.fork
    (.fork (.fork (.fork (.tip 109) (.tip 754)) (.tip 426)) (.fork (.fork (.tip 1076) (.tip 104))
    (.tip 616))) (.fork (.fork (.fork (.tip 323) (.tip 981)) (.tip 626)) (.fork (.tip 136) (.tip
    233))))) (.fork (.fork (.fork (.fork (.fork (.tip 179) (.tip 875)) (.tip 402)) (.fork (.fork
    (.tip 187) (.tip 1065)) (.tip 627))) (.fork (.fork (.fork (.tip 132) (.tip 945)) (.tip 491))
    (.fork (.tip 820) (.tip 729)))) (.fork (.fork (.fork (.fork (.tip 743) (.tip 876)) (.tip 1147))
    (.fork (.tip 1358) (.tip 669))) (.fork (.fork (.fork (.tip 607) (.tip 1011)) (.tip 373)) (.fork
    (.tip 375) (.tip 777))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 94) (.tip
    801)) (.tip 1243)) (.fork (.fork (.tip 494) (.tip 707)) (.tip 1046))) (.fork (.fork (.fork (.tip
    632) (.tip 1216)) (.tip 483)) (.fork (.tip 1253) (.tip 1495)))) (.fork (.fork (.fork (.fork
    (.tip 1394) (.tip 443)) (.tip 423)) (.fork (.fork (.tip 59) (.tip 518)) (.tip 641))) (.fork
    (.fork (.fork (.tip 162) (.tip 865)) (.tip 895)) (.fork (.tip 351) (.tip 514))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 39) (.tip 1007)) (.tip 1001)) (.fork (.fork (.tip 430) (.tip 1187))
    (.tip 976))) (.fork (.fork (.fork (.tip 1123) (.tip 942)) (.tip 419)) (.fork (.tip 1498) (.tip
    302)))) (.fork (.fork (.fork (.fork (.tip 560) (.tip 870)) (.tip 453)) (.fork (.fork (.tip 268)
    (.tip 116)) (.tip 1501))) (.fork (.fork (.fork (.tip 1) (.tip 1162)) (.tip 941)) (.fork (.tip
    1423) (.tip 774)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 44) (.tip 314)) (.tip
    1267)) (.fork (.fork (.tip 764) (.tip 532)) (.tip 600))) (.fork (.fork (.fork (.tip 1340) (.tip
    1489)) (.tip 504)) (.fork (.tip 670) (.tip 1103)))) (.fork (.fork (.fork (.fork (.tip 223) (.tip
    712)) (.tip 227)) (.fork (.fork (.tip 925) (.tip 434)) (.tip 1232))) (.fork (.fork (.fork (.tip
    835) (.tip 990)) (.tip 549)) (.fork (.tip 892) (.tip 242))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 45) (.tip 1388)) (.tip 280)) (.fork (.fork (.tip 299) (.tip 689)) (.tip 914))) (.fork
    (.fork (.fork (.tip 346) (.tip 1133)) (.tip 157)) (.fork (.tip 1351) (.tip 1039)))) (.fork
    (.fork (.fork (.fork (.tip 93) (.tip 885)) (.tip 89)) (.fork (.tip 539) (.tip 467))) (.fork
    (.fork (.fork (.tip 1091) (.tip 461)) (.tip 573)) (.fork (.tip 890) (.tip 1519))))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa1468115f437520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1468115f437520e8c])) (.tip ([0x4086fa1488115f437518e8c]))) (.fork (.tip
    ([0x4086fa1468115f48750ce8c])) (.tip ([0x4086fa146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438115f467520e8c])))) (.fork (.fork (.tip
    ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa1468115f437520e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1438115f467520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1468121f45750ce8c])) (.tip ([0x4086fa1438115f487518e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1468121f45750ce8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1468121f45750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa146810df487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438119f487514e8c]))) (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa146810df457520e8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa145810df467520e8c]))) (.fork
    (.tip ([0x4086fa1468115f437520e8c])) (.tip ([0x4086fa1438119f457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1468115f437520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa1438115f467520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa146810df457520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa146810df487514e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1468121f45750ce8c])))) (.fork (.fork (.tip
    ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa146810df487514e8c]))) (.fork (.tip
    ([0x4086fa146810df457520e8c])) (.tip ([0x4086fa1438121f457518e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1438115f487518e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa146810df487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.tip
    ([0x4086fa148810df457518e8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438115f467520e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa146810df457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1468121f45750ce8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa146810df457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1488115f437518e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1438115f467520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1468121f45750ce8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1468115f48750ce8c])))) (.fork (.fork (.tip
    ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa1468115f437520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1468115f48750ce8c])))) (.fork (.fork (.tip
    ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1438119f487514e8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork
    (.tip ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa146810df487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa1438115f487518e8c]))) (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1438119f457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1468115f437520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1468121f45750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438119f487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1468115f437520e8c]))) (.fork (.tip
    ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa1468121f45750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1488115f437518e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa146810df457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa146810df487514e8c]))) (.tip
    ([0x4086fa1438119f457520e8c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1438115f467520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa146810df457520e8c])) (.tip ([0x4086fa1468115f437520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1438119f457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa1438119f457520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1468121f45750ce8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1468121f45750ce8c])))) (.fork (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa1438119f487514e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa146810df487514e8c]))) (.fork (.tip
    ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa146810df487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa1468115f48750ce8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438119f487514e8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa1438115f487518e8c]))) (.fork
    (.tip ([0x4086fa1468115f437520e8c])) (.tip ([0x4086fa1468115f437520e8c])))) (.fork (.fork (.tip
    ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1438119f457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa1438115f487518e8c]))) (.fork (.tip
    ([0x4086fa146810df457520e8c])) (.tip ([0x4086fa1468115f48750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa1438115f467520e8c]))) (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa146810df457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa1468115f437520e8c])) (.tip ([0x4086fa1438121f457518e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1468115f437520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1468115f437520e8c]))) (.tip
    ([0x4086fa1438115f487518e8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1438115f467520e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1438119f457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa146810df487514e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1438115f467520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa1488115f437518e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1468115f48750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438115f467520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa1468115f48750ce8c]))) (.fork (.tip
    ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa1438119f487514e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa1438115f487518e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa146810df487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa146810df487514e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.tip
    ([0x4086fa148810df457518e8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4086fa1468115f48750ce8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1438121f457518e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa146810df487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa146810df487514e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1468121f45750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1468121f45750ce8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438121f457518e8c])))) (.fork (.fork (.tip
    ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa1438119f457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa1438115f487518e8c]))) (.fork (.tip
    ([0x4086fa146810df487514e8c])) (.tip ([0x4086fa1468115f437520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.tip
    ([0x4086fa1438119f457520e8c]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1468115f437520e8c])))) (.fork (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa1438115f467520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1468121f45750ce8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1468115f437520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa1468115f437520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1468115f48750ce8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1438121f457518e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa1468115f48750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa1468115f48750ce8c]))) (.fork (.tip
    ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa1438119f487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa146810df487514e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1468115f437520e8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1438115f487518e8c]))) (.fork
    (.tip ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa146810df457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438119f457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1468115f48750ce8c]))) (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa1468115f437520e8c])))) (.fork (.fork (.tip
    ([0x4086fa146810df487514e8c])) (.tip ([0x4086fa1438115f487518e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1468115f437520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa1438119f457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1468121f45750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1468115f437520e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa146810df457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1468115f437520e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.tip
    ([0x4086fa1488115f437518e8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1468115f437520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa1468115f48750ce8c])) (.tip ([0x4086fa1438119f457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa1468115f437520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1438115f487518e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1468115f437520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa146810df457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa1488115f437518e8c]))) (.fork (.tip
    ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa1468115f48750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa1438115f487518e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1438119f487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa146810df487514e8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork
    (.tip ([0x4086fa146810df457520e8c])) (.tip ([0x4086fa1468115f48750ce8c])))) (.fork (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1488115f437518e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa1438119f487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa1468115f437520e8c])) (.tip ([0x4086fa1438119f487514e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1468115f48750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1468121f45750ce8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa146810df487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1468115f48750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1468115f437520e8c])) (.tip ([0x4086fa1488115f437518e8c]))) (.fork (.tip
    ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa146810df457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.tip
    ([0x4086fa1438115f467520e8c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa1438115f467520e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1468115f437520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa146810df457520e8c])) (.tip ([0x4086fa1438119f457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1468115f48750ce8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa146810df457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa146810df457520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa1468121f45750ce8c])))) (.fork (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa146810df487514e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1438115f487518e8c])))) (.fork (.fork (.tip
    ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa146810df487514e8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa145810df487518e8c]))) (.fork
    (.tip ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa1438119f487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa1488115f437518e8c]))) (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa1468115f437520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1468121f45750ce8c]))) (.fork (.tip
    ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa146810df457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa146810df457520e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1468121f45750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa1468115f437520e8c]))) (.fork (.tip
    ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa1468115f48750ce8c])))) (.fork (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1438115f467520e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1468121f45750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa146810df457520e8c])) (.tip ([0x4086fa1438115f487518e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1438119f457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1438119f487514e8c]))) (.tip
    ([0x4086fa1488115f437518e8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1468115f437520e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa146810df457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa148810df457518e8c])) (.tip ([0x4086fa1468115f437520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f467520e8c])) (.tip ([0x4086fa1438121f457518e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1468121f45750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1468115f437520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa1438119f487514e8c]))) (.fork (.tip
    ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa146810df487514e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa146810df457520e8c])) (.tip ([0x4086fa145810df487518e8c]))) (.fork (.tip
    ([0x4086fa145810df467520e8c])) (.tip ([0x4086fa1438119f487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa146810df457520e8c])) (.tip ([0x4086fa146810df457520e8c]))) (.tip
    ([0x4086fa1438121f457518e8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa1468115f437520e8c])) (.tip ([0x4086fa1468121f45750ce8c])))) (.fork (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa148810df457518e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1468115f437520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa1488115f437518e8c])) (.tip ([0x4086fa1438119f487514e8c])))) (.fork (.fork (.tip
    ([0x4086fa145810df487518e8c])) (.tip ([0x4086fa1468115f48750ce8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1468115f48750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4086fa1438119f487514e8c])) (.tip ([0x4086fa1438119f457520e8c]))) (.fork (.tip
    ([0x4086fa1438115f487518e8c])) (.tip ([0x4086fa1468121f45750ce8c])))) (.fork (.fork (.tip
    ([0x4086fa1438121f457518e8c])) (.tip ([0x4086fa1438115f467520e8c]))) (.fork (.tip
    ([0x4086fa1438119f457520e8c])) (.tip ([0x4086fa146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x4086fa146810df457520e8c])) (.tip ([0x4086fa1488115f437518e8c]))) (.fork (.tip
    ([0x4086fa146810df487514e8c])) (.tip ([0x4086fa1438119f457520e8c])))) (.fork (.fork (.tip
    ([0x4086fa1468115f48750ce8c])) (.tip ([0x4086fa1438115f467520e8c]))) (.tip
    ([0x4086fa1438119f457520e8c])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021438119f487514e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e87021468115f437520e8c])))) (.fork (.fork (.tip
    ([0x3e87021468115f437520e8c])) (.tip ([0x3e87021488115f437518e8c]))) (.fork (.tip
    ([0x3e87021468115f48750ce8c])) (.tip ([0x3e8702146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438115f467520e8c])))) (.fork (.fork (.tip
    ([0x3e8702148810df457518e8c])) (.tip ([0x3e87021468115f437520e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021438115f467520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021468121f45750ce8c])) (.tip ([0x3e87021438115f487518e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021468121f45750ce8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021468121f45750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702146810df487514e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438119f487514e8c]))) (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e8702146810df457520e8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3e87021438115f467520e8c])) (.tip ([0x3e8702145810df467520e8c]))) (.fork
    (.tip ([0x3e87021468115f437520e8c])) (.tip ([0x3e87021438119f457520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021468115f437520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e8702148810df457518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e87021488115f437518e8c])) (.tip ([0x3e87021438115f467520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438119f487514e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e8702146810df457520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e8702146810df487514e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021468121f45750ce8c])))) (.fork (.fork (.tip
    ([0x3e87021488115f437518e8c])) (.tip ([0x3e8702146810df487514e8c]))) (.fork (.tip
    ([0x3e8702146810df457520e8c])) (.tip ([0x3e87021438121f457518e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021438115f487518e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e8702146810df487514e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.tip
    ([0x3e8702148810df457518e8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438115f467520e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e8702146810df457520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021468121f45750ce8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702146810df457520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021488115f437518e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021438115f467520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021468121f45750ce8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021468115f48750ce8c])))) (.fork (.fork (.tip
    ([0x3e8702148810df457518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e87021468115f437520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021468115f48750ce8c])))) (.fork (.fork (.tip
    ([0x3e87021488115f437518e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021438119f487514e8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork
    (.tip ([0x3e87021438119f457520e8c])) (.tip ([0x3e8702146810df487514e8c])))) (.fork (.fork (.tip
    ([0x3e87021488115f437518e8c])) (.tip ([0x3e87021438115f487518e8c]))) (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021438119f457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021468115f437520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021468121f45750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021438119f487514e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438119f487514e8c])))) (.fork (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021468115f437520e8c]))) (.fork (.tip
    ([0x3e87021438119f457520e8c])) (.tip ([0x3e87021468121f45750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021488115f437518e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e8702146810df457520e8c])))) (.fork (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e8702146810df487514e8c]))) (.tip
    ([0x3e87021438119f457520e8c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3e87021438119f457520e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021438115f467520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e8702146810df457520e8c])) (.tip ([0x3e87021468115f437520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021438119f457520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e87021438119f457520e8c])) (.tip ([0x3e87021438119f457520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021468121f45750ce8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021468121f45750ce8c])))) (.fork (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e87021438119f487514e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702146810df487514e8c]))) (.fork (.tip
    ([0x3e87021488115f437518e8c])) (.tip ([0x3e8702146810df487514e8c])))) (.fork (.fork (.tip
    ([0x3e8702148810df457518e8c])) (.tip ([0x3e87021468115f48750ce8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438119f487514e8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3e87021438119f457520e8c])) (.tip ([0x3e87021438115f487518e8c]))) (.fork
    (.tip ([0x3e87021468115f437520e8c])) (.tip ([0x3e87021468115f437520e8c])))) (.fork (.fork (.tip
    ([0x3e8702148810df457518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e8702148810df457518e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021438119f457520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438119f457520e8c])) (.tip ([0x3e87021438115f487518e8c]))) (.fork (.tip
    ([0x3e8702146810df457520e8c])) (.tip ([0x3e87021468115f48750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021438119f487514e8c])) (.tip ([0x3e87021438115f467520e8c]))) (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e8702146810df457520e8c])))) (.fork (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e87021468115f437520e8c])) (.tip ([0x3e87021438121f457518e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438119f457520e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021468115f437520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021468115f437520e8c]))) (.tip
    ([0x3e87021438115f487518e8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021438115f467520e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021438119f457520e8c])))) (.fork (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e8702146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e8702146810df487514e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021438115f467520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438119f457520e8c])) (.tip ([0x3e87021488115f437518e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021468115f48750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021438119f487514e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438115f467520e8c])))) (.fork (.fork (.tip
    ([0x3e87021488115f437518e8c])) (.tip ([0x3e87021468115f48750ce8c]))) (.fork (.tip
    ([0x3e87021438119f487514e8c])) (.tip ([0x3e87021438119f487514e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438119f457520e8c])) (.tip ([0x3e87021438115f487518e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e8702146810df487514e8c])))) (.fork (.fork (.tip
    ([0x3e8702146810df487514e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.tip
    ([0x3e8702148810df457518e8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3e87021468115f48750ce8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021438121f457518e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e8702146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e8702145810df487518e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702146810df487514e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702146810df487514e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021468121f45750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021468121f45750ce8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438121f457518e8c])))) (.fork (.fork (.tip
    ([0x3e8702148810df457518e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e87021438119f457520e8c])) (.tip ([0x3e87021438119f457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438119f457520e8c])) (.tip ([0x3e87021438115f487518e8c]))) (.fork (.tip
    ([0x3e8702146810df487514e8c])) (.tip ([0x3e87021468115f437520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.tip
    ([0x3e87021438119f457520e8c]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3e87021438119f487514e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021468115f437520e8c])))) (.fork (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e87021438119f457520e8c])) (.tip ([0x3e87021438115f467520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021468121f45750ce8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021468115f437520e8c])))) (.fork (.fork (.tip
    ([0x3e87021488115f437518e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e87021438119f457520e8c])) (.tip ([0x3e87021468115f437520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021468115f48750ce8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021438121f457518e8c])))) (.fork (.fork (.tip
    ([0x3e87021438119f487514e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e87021468115f48750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021488115f437518e8c])) (.tip ([0x3e87021468115f48750ce8c]))) (.fork (.tip
    ([0x3e87021488115f437518e8c])) (.tip ([0x3e87021438119f487514e8c])))) (.fork (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e8702146810df487514e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021468115f437520e8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021438115f487518e8c]))) (.fork
    (.tip ([0x3e87021438115f467520e8c])) (.tip ([0x3e8702146810df457520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438119f457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021468115f48750ce8c]))) (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e87021468115f437520e8c])))) (.fork (.fork (.tip
    ([0x3e8702146810df487514e8c])) (.tip ([0x3e87021438115f487518e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021468115f437520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021438119f487514e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e87021438119f457520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021468121f45750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021468115f437520e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e8702146810df457520e8c])))) (.fork (.fork (.tip
    ([0x3e87021468115f437520e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.tip
    ([0x3e87021488115f437518e8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021468115f437520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e87021468115f48750ce8c])) (.tip ([0x3e87021438119f457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438119f487514e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e87021468115f437520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021438115f487518e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021468115f437520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e8702146810df457520e8c])))) (.fork (.fork (.tip
    ([0x3e8702148810df457518e8c])) (.tip ([0x3e87021488115f437518e8c]))) (.fork (.tip
    ([0x3e87021438119f487514e8c])) (.tip ([0x3e87021468115f48750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021488115f437518e8c])) (.tip ([0x3e87021438115f487518e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021438119f487514e8c])))) (.fork (.fork (.tip
    ([0x3e87021438119f487514e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e8702146810df487514e8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork
    (.tip ([0x3e8702146810df457520e8c])) (.tip ([0x3e87021468115f48750ce8c])))) (.fork (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021488115f437518e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e87021488115f437518e8c])) (.tip ([0x3e87021438119f487514e8c])))) (.fork (.fork (.tip
    ([0x3e87021468115f437520e8c])) (.tip ([0x3e87021438119f487514e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021468115f48750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021468121f45750ce8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e87021488115f437518e8c])) (.tip ([0x3e8702146810df487514e8c])))) (.fork (.fork (.tip
    ([0x3e8702148810df457518e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021468115f48750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021468115f437520e8c])) (.tip ([0x3e87021488115f437518e8c]))) (.fork (.tip
    ([0x3e87021438119f487514e8c])) (.tip ([0x3e8702146810df457520e8c])))) (.fork (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.tip
    ([0x3e87021438115f467520e8c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3e87021438119f457520e8c])) (.tip ([0x3e87021438115f467520e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021468115f437520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e8702146810df457520e8c])) (.tip ([0x3e87021438119f457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021468115f48750ce8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e8702148810df457518e8c])) (.tip ([0x3e8702146810df457520e8c])))) (.fork (.fork (.tip
    ([0x3e8702148810df457518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e87021438119f457520e8c])) (.tip ([0x3e8702146810df457520e8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e87021468121f45750ce8c])))) (.fork (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702146810df487514e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021488115f437518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021438115f487518e8c])))) (.fork (.fork (.tip
    ([0x3e87021488115f437518e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e8702146810df487514e8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3e87021438115f467520e8c])) (.tip ([0x3e8702145810df487518e8c]))) (.fork
    (.tip ([0x3e87021438119f457520e8c])) (.tip ([0x3e87021438119f487514e8c])))) (.fork (.fork (.tip
    ([0x3e8702148810df457518e8c])) (.tip ([0x3e87021488115f437518e8c]))) (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e87021468115f437520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021468121f45750ce8c]))) (.fork (.tip
    ([0x3e8702148810df457518e8c])) (.tip ([0x3e8702146810df457520e8c])))) (.fork (.fork (.tip
    ([0x3e8702146810df457520e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021468121f45750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021438119f487514e8c])) (.tip ([0x3e87021468115f437520e8c]))) (.fork (.tip
    ([0x3e8702148810df457518e8c])) (.tip ([0x3e87021468115f48750ce8c])))) (.fork (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021438115f467520e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021468121f45750ce8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e8702146810df457520e8c])) (.tip ([0x3e87021438115f487518e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021438119f457520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021438119f487514e8c]))) (.tip
    ([0x3e87021488115f437518e8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021468115f437520e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e8702146810df457520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e8702146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e8702148810df457518e8c])) (.tip ([0x3e87021468115f437520e8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f467520e8c])) (.tip ([0x3e87021438121f457518e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021468121f45750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021438119f487514e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021468115f437520e8c])))) (.fork (.fork (.tip
    ([0x3e87021488115f437518e8c])) (.tip ([0x3e87021438119f487514e8c]))) (.fork (.tip
    ([0x3e87021438119f457520e8c])) (.tip ([0x3e8702146810df487514e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e8702146810df457520e8c])) (.tip ([0x3e8702145810df487518e8c]))) (.fork (.tip
    ([0x3e8702145810df467520e8c])) (.tip ([0x3e87021438119f487514e8c])))) (.fork (.fork (.tip
    ([0x3e8702146810df457520e8c])) (.tip ([0x3e8702146810df457520e8c]))) (.tip
    ([0x3e87021438121f457518e8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e87021468115f437520e8c])) (.tip ([0x3e87021468121f45750ce8c])))) (.fork (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e8702148810df457518e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021468115f437520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e87021488115f437518e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e87021488115f437518e8c])) (.tip ([0x3e87021438119f487514e8c])))) (.fork (.fork (.tip
    ([0x3e8702145810df487518e8c])) (.tip ([0x3e87021468115f48750ce8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021468115f48750ce8c])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3e87021438119f487514e8c])) (.tip ([0x3e87021438119f457520e8c]))) (.fork (.tip
    ([0x3e87021438115f487518e8c])) (.tip ([0x3e87021468121f45750ce8c])))) (.fork (.fork (.tip
    ([0x3e87021438121f457518e8c])) (.tip ([0x3e87021438115f467520e8c]))) (.fork (.tip
    ([0x3e87021438119f457520e8c])) (.tip ([0x3e8702146810df457520e8c]))))) (.fork (.fork (.fork
    (.tip ([0x3e8702146810df457520e8c])) (.tip ([0x3e87021488115f437518e8c]))) (.fork (.tip
    ([0x3e8702146810df487514e8c])) (.tip ([0x3e87021438119f457520e8c])))) (.fork (.fork (.tip
    ([0x3e87021468115f48750ce8c])) (.tip ([0x3e87021438115f467520e8c]))) (.tip
    ([0x3e87021438119f457520e8c]))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1161467520e86]))) (.fork (.fork
    (.tip ([0x1161487518e86])) (.tip ([0x1161487518e86]))) (.tip ([0x1221457518e86])))) (.fork
    (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x1221457518e86]))) (.tip ([0x1161467520e86])))
    (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1487514e86]))) (.tip
    ([0x1161487518e86]))))) (.fork (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x11a1457520e86]))) (.tip ([0x11a1487514e86]))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x11a1457520e86]))) (.tip ([0x11a1457520e86])))) (.fork (.fork (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x1161467520e86]))) (.tip ([0x1161487518e86]))) (.fork (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1221457518e86])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x1221457518e86]))) (.tip
    ([0x1161487518e86]))) (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1457520e86]))) (.tip
    ([0x11a1457520e86])))) (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1457520e86]))) (.tip ([0x1161467520e86]))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x1161467520e86]))) (.tip ([0x1221457518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1161467520e86]))) (.fork (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1221457518e86])))) (.fork (.fork
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161467520e86]))) (.tip ([0x1161467520e86]))) (.fork
    (.tip ([0x1221457518e86])) (.tip ([0x11a1487514e86]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161487518e86]))) (.tip ([0x1161467520e86]))) (.fork
    (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x1221457518e86]))))
    (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x11a1457520e86]))) (.tip
    ([0x11a1457520e86]))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161487518e86]))) (.tip
    ([0x1161487518e86]))))) (.fork (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x11a1487514e86]))) (.tip ([0x1161467520e86]))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x1161467520e86]))) (.tip ([0x1221457518e86])))) (.fork (.fork (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x11a1457520e86]))) (.fork (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x1221457518e86])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1487514e86]))) (.tip
    ([0x1161487518e86]))) (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.tip
    ([0x11a1457520e86])))) (.fork (.fork (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x11a1487514e86]))) (.tip ([0x1221457518e86]))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x11a1487514e86]))) (.tip ([0x1221457518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x11a1457520e86]))) (.fork (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x1221457518e86])))) (.fork (.fork
    (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x1161487518e86]))) (.fork
    (.tip ([0x1161487518e86])) (.tip ([0x1161467520e86])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x11a1487514e86])))
    (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161487518e86]))) (.tip
    ([0x11a1457520e86])))) (.fork (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x1221457518e86]))) (.tip ([0x1161467520e86]))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x1221457518e86]))) (.tip ([0x1221457518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x11a1457520e86]))) (.fork (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1221457518e86])))) (.fork (.fork
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1161467520e86]))) (.fork
    (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x1161487518e86]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1487514e86]))) (.tip
    ([0x1161487518e86]))) (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1457520e86]))) (.tip
    ([0x1161467520e86])))) (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1457520e86]))) (.tip ([0x1161487518e86]))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x1161467520e86]))) (.tip ([0x1221457518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x11a1487514e86])) (.tip ([0x1161467520e86]))) (.tip ([0x11a1457520e86]))) (.fork (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x11a1457520e86])))) (.fork (.fork
    (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1161467520e86]))) (.fork
    (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161487518e86]))) (.tip ([0x1161487518e86]))) (.fork
    (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x11a1457520e86]))))
    (.fork (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x1161467520e86]))) (.tip
    ([0x1161467520e86]))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1457520e86]))) (.tip
    ([0x1161487518e86]))))) (.fork (.fork (.fork (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x1161467520e86]))) (.tip ([0x1161467520e86]))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x1161467520e86]))) (.tip ([0x1221457518e86])))) (.fork (.fork (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x1161467520e86]))) (.tip ([0x11a1457520e86]))) (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x1221457518e86])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1161487518e86]))) (.fork (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x11a1457520e86])))) (.fork (.fork
    (.fork (.tip ([0x1221457518e86])) (.tip ([0x1221457518e86]))) (.tip ([0x1221457518e86]))) (.fork
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161487518e86]))) (.tip ([0x1221457518e86])))))
    (.fork (.fork (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1487514e86]))) (.tip
    ([0x1161467520e86]))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1487514e86]))) (.tip
    ([0x1161487518e86])))) (.fork (.fork (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x11a1487514e86]))) (.tip ([0x1221457518e86]))) (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x1161467520e86]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1161467520e86]))) (.fork (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x1161487518e86]))) (.tip ([0x1221457518e86])))) (.fork (.fork
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x1221457518e86]))) (.tip ([0x1161467520e86]))) (.fork
    (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x1221457518e86])))))
    (.fork (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.tip
    ([0x11a1487514e86]))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.tip
    ([0x11a1457520e86])))) (.fork (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x1161467520e86]))) (.tip ([0x11a1457520e86]))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x11a1457520e86]))) (.tip ([0x1161487518e86])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x1221457518e86]))) (.tip ([0x1221457518e86]))) (.fork (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x1161467520e86]))) (.tip ([0x11a1457520e86])))) (.fork (.fork
    (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1161487518e86]))) (.fork
    (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1221457518e86])))))
    (.fork (.fork (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161467520e86]))) (.tip
    ([0x11a1457520e86]))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161467520e86]))) (.tip
    ([0x11a1457520e86])))) (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x11a1457520e86]))) (.tip ([0x1161467520e86]))) (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x11a1487514e86]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1161487518e86]))
    (.tip ([0x1221457518e86]))) (.tip ([0x1161467520e86]))) (.fork (.fork (.tip ([0x1221457518e86]))
    (.tip ([0x11a1487514e86]))) (.tip ([0x1221457518e86])))) (.fork (.fork (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x1161467520e86]))) (.tip ([0x1161467520e86]))) (.fork (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x1161487518e86]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1161467520e86])))
    (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.tip
    ([0x1221457518e86])))) (.fork (.fork (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x1161467520e86]))) (.tip ([0x11a1457520e86]))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x11a1487514e86]))) (.tip ([0x1221457518e86])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x1161487518e86]))) (.fork (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x11a1457520e86])))) (.fork (.fork
    (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x1221457518e86]))) (.fork
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1221457518e86])))))
    (.fork (.fork (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161467520e86]))) (.tip
    ([0x11a1457520e86]))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1487514e86]))) (.tip
    ([0x1161487518e86])))) (.fork (.fork (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x11a1487514e86]))) (.tip ([0x1161487518e86]))) (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x11a1457520e86])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x1161487518e86]))) (.tip ([0x11a1457520e86]))) (.fork (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x11a1457520e86])))) (.fork (.fork
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x1221457518e86]))) (.tip ([0x1161467520e86]))) (.fork
    (.fork (.tip ([0x11a1457520e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1161487518e86])))))
    (.fork (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1161467520e86]))) (.tip
    ([0x1161467520e86]))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1457520e86]))) (.tip
    ([0x1221457518e86])))) (.fork (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x11a1457520e86]))) (.tip ([0x11a1457520e86]))) (.fork (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x11a1487514e86]))) (.tip ([0x1221457518e86])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x1161487518e86]))) (.fork (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1161467520e86])))) (.fork (.fork
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x1161487518e86]))) (.fork
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.tip ([0x1221457518e86])))))
    (.fork (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.tip
    ([0x11a1457520e86]))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x1221457518e86]))) (.tip
    ([0x11a1487514e86])))) (.fork (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x11a1487514e86]))) (.tip ([0x1161467520e86]))) (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x1161467520e86]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1221457518e86]))
    (.tip ([0x1161487518e86]))) (.tip ([0x1161487518e86]))) (.fork (.fork (.tip ([0x1221457518e86]))
    (.tip ([0x11a1487514e86]))) (.tip ([0x11a1457520e86])))) (.fork (.fork (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x1221457518e86]))) (.tip ([0x1161467520e86]))) (.fork (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x1161467520e86]))) (.tip ([0x1221457518e86]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161467520e86]))) (.tip ([0x11a1457520e86])))
    (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.tip
    ([0x1221457518e86])))) (.fork (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x1161467520e86]))) (.tip ([0x11a1457520e86]))) (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x1221457518e86])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x11a1457520e86]))) (.tip ([0x1161487518e86]))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x1161467520e86]))) (.tip ([0x11a1457520e86])))) (.fork (.fork (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x1221457518e86]))) (.tip ([0x1161487518e86]))) (.fork (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x11a1487514e86]))) (.tip ([0x1221457518e86]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161487518e86]))) (.tip ([0x1161467520e86])))
    (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1487514e86]))) (.tip
    ([0x1161487518e86])))) (.fork (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x11a1487514e86]))) (.tip ([0x1221457518e86]))) (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x1161467520e86])))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x1221457518e86])) (.tip ([0x1161487518e86]))) (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x1221457518e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1221457518e86])))
    (.fork (.tip ([0x11a1457520e86])) (.tip ([0x11a1487514e86]))))) (.fork (.fork (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x11a1487514e86]))) (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1221457518e86])))
    (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1457520e86])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11a1487514e86])) (.tip ([0x1161467520e86]))) (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161467520e86])))
    (.fork (.tip ([0x11a1457520e86])) (.tip ([0x11a1487514e86]))))) (.fork (.fork (.fork (.tip
    ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x1221457518e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1221457518e86])))
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1221457518e86]))) (.fork (.tip ([0x1221457518e86]))
    (.tip ([0x1221457518e86])))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x1161487518e86]))) (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1221457518e86]))))) (.fork
    (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1161467520e86]))) (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1487514e86]))) (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161467520e86])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x1221457518e86]))) (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x1221457518e86]))) (.fork (.tip ([0x1161467520e86])) (.tip ([0x1161467520e86]))))) (.fork
    (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip
    ([0x11a1487514e86])) (.tip ([0x1221457518e86])))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x1161467520e86]))) (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1161487518e86])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161487518e86]))) (.fork
    (.tip ([0x11a1487514e86])) (.tip ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x11a1457520e86]))
    (.tip ([0x1161487518e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161467520e86])))))
    (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1221457518e86]))) (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x1161487518e86])))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161467520e86])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161467520e86]))) (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x1161487518e86])))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1457520e86]))))) (.fork
    (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161487518e86]))) (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x1221457518e86]))))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161467520e86]))) (.fork (.tip
    ([0x11a1487514e86])) (.tip ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1221457518e86]))))) (.fork
    (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161487518e86]))) (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x1161487518e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x1161487518e86]))) (.fork (.tip ([0x1161487518e86])) (.tip ([0x1221457518e86])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x1161487518e86])))) (.fork (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x1161467520e86])) (.tip ([0x1221457518e86]))))) (.fork
    (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x1161467520e86]))) (.fork (.tip ([0x1161467520e86])) (.tip ([0x1161467520e86]))))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x1221457518e86])))
    (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1487514e86])))) (.fork (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x1161467520e86]))) (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x1161487518e86]))))) (.fork (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x1161467520e86]))) (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86])))) (.fork
    (.fork (.tip ([0x11a1457520e86])) (.tip ([0x11a1487514e86]))) (.fork (.tip ([0x1221457518e86]))
    (.tip ([0x1221457518e86])))))) (.fork (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x1221457518e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1487514e86])))) (.fork
    (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1161467520e86]))) (.fork (.tip ([0x1221457518e86]))
    (.tip ([0x11a1457520e86]))))) (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x1161467520e86]))) (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86])))) (.fork
    (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip ([0x1221457518e86]))
    (.tip ([0x1161487518e86]))))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x11a1487514e86]))
    (.tip ([0x11a1457520e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x1221457518e86]))))
    (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x1221457518e86]))) (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x1161467520e86]))))) (.fork (.fork (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x1161467520e86]))) (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x1221457518e86])))) (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x1221457518e86])))
    (.fork (.tip ([0x11a1457520e86])) (.tip ([0x11a1457520e86])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1221457518e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x1221457518e86])))
    (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161487518e86]))))) (.fork (.fork (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x1161487518e86]))) (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x1221457518e86])))) (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161487518e86])))
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x1221457518e86])))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x1221457518e86]))) (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x1161487518e86])))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161467520e86]))))) (.fork
    (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x1161487518e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161467520e86])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1161487518e86]))) (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1221457518e86]))))) (.fork
    (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x1221457518e86]))) (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x1221457518e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161487518e86]))))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1221457518e86]))) (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1457520e86]))))) (.fork
    (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x1161487518e86])))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip
    ([0x1161487518e86]))) (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161487518e86])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x1161467520e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x1161487518e86]))) (.fork (.tip ([0x1161467520e86])) (.tip ([0x1221457518e86]))))) (.fork
    (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161467520e86]))) (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161467520e86]))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x11a1487514e86]))) (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86])))) (.fork
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip ([0x11a1487514e86]))
    (.tip ([0x11a1457520e86]))))) (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161467520e86])))) (.fork
    (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1161487518e86]))) (.fork (.tip ([0x11a1457520e86]))
    (.tip ([0x1161487518e86])))))) (.fork (.fork (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x1161487518e86]))) (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1161487518e86])))) (.fork
    (.fork (.tip ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip ([0x11a1457520e86]))
    (.tip ([0x1221457518e86]))))) (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1161487518e86])))) (.fork
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161487518e86]))) (.fork (.tip ([0x11a1487514e86]))
    (.tip ([0x1161487518e86]))))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x11a1487514e86]))
    (.tip ([0x1161467520e86]))) (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1487514e86]))))
    (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x1221457518e86]))) (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x1161487518e86]))))) (.fork (.fork (.fork (.tip
    ([0x11a1487514e86])) (.tip ([0x1221457518e86]))) (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x11a1457520e86])))
    (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161487518e86])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1221457518e86])) (.tip ([0x1221457518e86]))) (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1457520e86])))
    (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1221457518e86]))))) (.fork (.fork (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x1161467520e86]))) (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x1161467520e86])))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip ([0x11a1487514e86])))
    (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161467520e86])))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x11a1487514e86]))) (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x1161467520e86])))) (.fork (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x1161487518e86])) (.tip ([0x1221457518e86]))))) (.fork
    (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161467520e86]))) (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x11a1487514e86])))) (.fork (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161467520e86])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x1221457518e86])))) (.fork (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x1221457518e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161467520e86]))))) (.fork
    (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161467520e86]))) (.fork (.tip
    ([0x11a1487514e86])) (.tip ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x1221457518e86]))) (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161487518e86]))))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1161467520e86]))) (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x1161467520e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1457520e86]))))) (.fork
    (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161467520e86]))) (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x1161487518e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x1161487518e86]))) (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1161467520e86])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1221457518e86]))) (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x1221457518e86])))) (.fork (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x1161487518e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1457520e86]))))) (.fork
    (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161467520e86]))) (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x1161487518e86])))) (.fork (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x11a1457520e86]))))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161487518e86])))
    (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161467520e86])))) (.fork (.fork (.tip
    ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x1161487518e86]))))) (.fork (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x11a1487514e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x1161487518e86])))) (.fork
    (.fork (.tip ([0x1221457518e86])) (.tip ([0x1221457518e86]))) (.fork (.tip ([0x11a1457520e86]))
    (.tip ([0x1221457518e86])))))) (.fork (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1487514e86]))) (.fork (.tip ([0x1161467520e86])) (.tip ([0x1221457518e86])))) (.fork
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip ([0x1221457518e86]))
    (.tip ([0x1161487518e86]))))) (.fork (.fork (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x1221457518e86]))) (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161487518e86])))) (.fork
    (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip ([0x1221457518e86]))
    (.tip ([0x1161487518e86]))))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x11a1487514e86]))
    (.tip ([0x1161467520e86]))) (.fork (.tip ([0x1161487518e86])) (.tip ([0x1221457518e86]))))
    (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1161487518e86]))) (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x1161487518e86]))))) (.fork (.fork (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x11a1487514e86]))) (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x1221457518e86])))) (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x1221457518e86])))
    (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161487518e86])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86])))
    (.fork (.tip ([0x1161467520e86])) (.tip ([0x1221457518e86]))))) (.fork (.fork (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip ([0x11a1487514e86])) (.tip
    ([0x1161487518e86])))) (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161467520e86])))
    (.fork (.tip ([0x11a1457520e86])) (.tip ([0x11a1457520e86])))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x11a1487514e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip
    ([0x1221457518e86])) (.tip ([0x11a1487514e86])))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x1161467520e86]))) (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))))) (.fork
    (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x1161487518e86]))) (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x1161487518e86])))) (.fork (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x1161467520e86])) (.tip ([0x1161487518e86])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161467520e86]))) (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x11a1457520e86])))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x1161467520e86]))) (.fork (.tip ([0x11a1487514e86])) (.tip ([0x11a1487514e86]))))) (.fork
    (.fork (.fork (.tip ([0x1221457518e86])) (.tip ([0x1221457518e86]))) (.fork (.tip
    ([0x11a1457520e86])) (.tip ([0x1161487518e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x1221457518e86]))))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161487518e86]))) (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x11a1487514e86])))) (.fork (.fork (.tip ([0x1161467520e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x11a1487514e86])) (.tip ([0x1221457518e86]))))) (.fork
    (.fork (.fork (.tip ([0x11a1457520e86])) (.tip ([0x1161467520e86]))) (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x1161487518e86])))) (.fork (.fork (.tip ([0x1221457518e86])) (.tip
    ([0x1221457518e86]))) (.fork (.tip ([0x1221457518e86])) (.tip ([0x1221457518e86])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip
    ([0x1161487518e86])) (.tip ([0x1221457518e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x1221457518e86]))) (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))))) (.fork
    (.fork (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))) (.fork (.tip
    ([0x1161467520e86])) (.tip ([0x1161487518e86])))) (.fork (.fork (.tip ([0x11a1457520e86])) (.tip
    ([0x11a1457520e86]))) (.fork (.tip ([0x1161487518e86])) (.tip ([0x11a1457520e86]))))))))))) i)

/-- The stage with 34 crossings scanned. -/
noncomputable def stage34 : Stage :=
  readStage 34 374 12 [62, 64, 67, 27, 65, 60, 63, 56, 61, 42, 59, 52, 57, 46,
  54, 55, 40, 53, 49, 50, 51, 21, 48, 44, 47, 14, 45, 36, 43, 38, 41, 34, 39, 32, 37, 0, 35, 30, 33,
  9, 31, 24, 28, 23, 26, 17, 25, 20, 22, 19, 3, 18, 5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1, 2, 7]
  [(1, 7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15, 3),
  (5, 17), (16, 14), (3, 19), (18, 14), (19, 21), (20, 22), (22, 14), (17, 25), (25, 23), (23, 27),
  (26, 14), (24, 28), (28, 0), (9, 31), (31, 29), (30, 32), (33, 29), (0, 34), (35, 29), (32, 36),
  (37, 29), (34, 38), (39, 27), (38, 40), (41, 29), (36, 42), (43, 29), (14, 44), (45, 27), (44,
  46), (47, 21), (21, 48), (49, 50), (51, 46), (40, 52), (53, 27), (46, 54), (55, 27), (52, 56),
  (57, 29), (42, 58), (59, 29), (56, 60), (61, 27), (60, 62), (63, 29), (27, 65), (62, 66), (64,
  67)] (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 0 123
  [0x2101980400098026018474101001404c02e8e8202001c203300800004004])) (.tip (readGen
  [0xe8e82] 12 140
  [0x1d018c740ba040013900e80ba84741810411d018c740c6040010200880ba84741810164004]))) (.tip
  (readGen [0x4274e8e84] 10 137
  [0x98740d8060013701600ba847418104500340309d020208080b00613a3a0c081ea02601747410101c4005,
  0x4202d1d01]))) (.fork (.fork (.tip (readGen [0x108e82] 13 142
  [0xa00c27474181047004c02e8e82020424202d1d016808000d801a0184e81010124004])) (.tip (readGen
  [0x108e82] 14 142
  [0x40409e740661d02d0100021e10198e80b4040007600a00c2740808084e80e43a0660284e8101010400c,
  0x20a23a02d0e81980800285080cc7405a02000a0c203c0e81e009d1d040411d7406c010007880b005d1d,
  0x740421d02701427408082c401401847410105740580308e82]))) (.tip (readGen [0x3a8508e84] 10 137
  [0x3a0c0822801a018474101040404c02ea11d06040ff8404e3a0270e81500c001ea0260184e810101c4007,
  0x805d423a0c0826f080b47405a020009180680613a])))) (.fork (.fork (.fork (.tip (readGen
  [0x108e82] 8 134
  [0x35c03402e8e8202049805005d1d040407d01300c27408080f0740a802000228405a3a0330100008400b,
  0x20ab809805d1d040413001300c27408082400140184e8e830207eba0330e819808001ca01a0184e8101,
  0x140184e8e83])) (.tip (readGen [0x3a8508e84] 9 135
  [0x309d1d060408200a00ba847418102000580309d020203780980613a040406d01600c274741810048011,
  0x86740c304010c0840611d030810042fe101a0740d004000bf00a00c23a080816c0380184741010264070,
  0x840743a03c0e81900c00245080cc3a05a020009080500613a3a0c0823d080907405a1d02701800416101,
  0x5005d423a0c0826a02601847410104ca10184740c10401122]))) (.tip (readGen [0x4274e8e84] 16 145
  [0x1300ba3a0808117080b43a05a027474101012c03a0309d1d060404800e80c2747418100d4004]))) (.fork
  (.fork (.tip (readGen [0x4274e8e84] 14 143
  [0x747410101600340309d1d060404700a00c2747418100fa10198e80cc040003b740661d0330100003800c,
  0x2e8e82020a0809805d423a0c0827c01a0184e810104a80580309d020204ec202d1d0168080012c01a01,
  0x500613a3a0c082c401a0184e8101052c034])) (.tip (readGen [] 13 141
  [0x8474181011804c02ea11d060403d01300c2747418100e803f02ea11d060501500800ba8474181005401d,
  0x2a0110184e8e83020423a0270e81680a11d040406c00a00c27474181017805802ea11d060404900d00ba,
  0xd201a018474101037801c02ea11d06040c501600c2747418102ec05802e8e820204e00500613a3a0c081,
  0x3a05402747410104700340309d1d060411700e80c23a080820e026017508e8302078006805d423a0c081,
  0x44f6101f8e80e43a064030009e80820613a3a0c0a24c0240184e8e83020931d02f40ba3a080a239080a8,
  0x840543a02d0e81680c002c20208184e8e83028ab00f00613a3a0c082ace80a83a054020009f9d0304080,
  0x9805d1d0404166]))) (.tip (readGen [0x108e82] 13 142
  [0x1480ba3a08081080260184e810101d1d0168740b4040006c00d00ba3a08080bc0320184e81010054009,
  0x5c05d1d040415600d00ba3a080824c0140184e8e830208e00980613a04040c5]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [] 9 135
  [0x1f803402e8e820203200680611d0404038740541d02401423a0808047080907406c1d02a01800048013,
  0x4e8e820205a80980613a3a0c08129080e47406c1d039018002080100309d1d060408000a00c27474181,
  0x286000c005d423a0c08180020817508e830285f80c005d423a0c0817e01401747410102da101b0740d8,
  0x44024017508e8302091420360e8150080023c014017508e8302082809805d423a0c081b0020817508e83,
  0x8205d423a0c0a2])) (.tip (readGen [0xe8e82] 6 132
  [0x8405a1d02d010004440340308e820208400680613a04040fb00d00ba847418102c0004]))) (.tip (readGen
  [] 16 143
  [0x20259d02a00ba84741810120e815005d423a0c08088740a802ea11d06040353a05401847410100c800c,
  0x2401000244e81e00611d040408b00fc0c23a080a110e8e82b001c0284741010221d1d04a00280508e82,
  0x108e828402102008b2c274088423a0a83a3a08800a010002ca740d80309d1d06040a1840481d]))) (.fork (.fork
  (.tip (readGen [0x4274e8e84] 4 129
  [0x980613a04040c700d00ba3a0808156740cc020005400d00c27474181005c004])) (.tip (readGen
  [0xe8e82] 14 142
  [0xa6e80a83a0540284e81010475d012074090040009d01c00c23a0808084e80b43a05a0284741010104007,
  0x1d01b0740d80508e82020b100e005d1d040415d840783a0360e81b00c002]))) (.tip (readGen [0xe8e82]
  9 134 [0x308e82020764202d00800345d0168740cc040009900e80ba3a08080290809c3a04e0274741010048007,
  0x740661d03301423a0808244e80b43a05a0284e810103f803a])))) (.fork (.fork (.fork (.tip (readGen
  [0x108e82] 6 132 [0x340309d1d06041118405a1d02d010002c0002])) (.tip (readGen [0x4274e8e84]
  9 135 [0xb008000fc01401747410101bc03402e8e8202036c20360e81e009d1d040402300a00ba84741810048014,
  0x6a0080184e81010265d0168740b4040009400d00ba8474181020a10120e80a83a06c03000403a0360e81,
  0x3a060820087f3a0320e81f008001fc01a0184e8e830206c00b00613a04040b6740541d02a01427408081,
  0x740808265080cc7405a020009880e00613a3a0c0824402c017508e830208f00500613a3a0c0820ae80c1,
  0x1d013874084040013500d00c2]))) (.tip (readGen [0x108e82] 7 134
  [0x1300c274080821202601747410103f0002]))) (.fork (.fork (.tip (readGen [0x108e82] 11 138
  [0xb0740d8040007c8405a3a02d010001d40340309d0202039c202d0e819808000d6026017474101017400e,
  0x6e80c13a0608284e810143d9d01f0740c80509d020207b3a0330e819808001be01a01747410102e5d01,
  0x75080f03a04802747410104e00340309d02020974202d1d0198740d8060011f840663a02d0e81500c002,
  0x980613a3a0c082])) (.tip (readGen [0xe8e82] 17 148 [0x26017474101051c001]))) (.tip
  (readGen [0x3a8508e84] 14 143
  [0x8405a1d02d0100011e10138e80b43a0540300020c202a1d0168740b4060003e01300ba847418100ec00d,
  0x680611d040412a00d00c23a0808231080b4740661d02a018003ac0580308e820204e80680613a0404058,
  0x1080a83a05402000b100680611d040414b00d00c274080828201a0184e8e830209f00])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readGen [0x3a8508e84] 3 127
  [0x840660100057009805d423a0c080a1080cc02000167405a1d02d01000034004])) (.tip (readGen
  [0x3a8508e84] 7 133
  [0x7474181043210198740cc040010900d00ba847418103f00580309d1d06040f8740661d03301000348006,
  0x4c02ea11d060411901c00c2]))) (.tip (readGen [0x108e82] 17 148 [0x8018474101051c001])))
  (.fork (.fork (.tip (readGen [0x3a8508e84] 17 147
  [0x680611d04040d901300c27408081190809c7404e0200022c20360e8150080006c0260184e810100cc00b,
  0x84e8e83028a380600613a3a0c0828ee80a83a0540200079807e0613a3a0c0a1b601c0184e8e830206d80,
  0x1600c23a08082d601f01])) (.tip (readGen [0xe8e82] 16 146
  [0x680613a040414901180c23a080809002301847410100d4003]))) (.tip (readGen [0xe8e82] 5 130
  [0x309d0202065420330e8198080019202c017508e830205780680611d04040ad01300ba84741810064006,
  0x8405a1d03301000440034])))) (.fork (.fork (.fork (.tip (readGen [0xe8e82] 12 140
  [0x98740cc04001398404e1d0330100046c0460308e8202062007405d423a0c080800230184e810100a4005, 0x2101]))
  (.tip (readGen [0xe8e82] 13 140
  [0x98740cc0508e82020233a02d0e81680a13a040403a01180c23a0808058e80e43a0720284741010054017,
  0xec740f60509d02020421d03080ba847418141b0e81a005d423a0c080d8e80e43a0720284741010125d01,
  0x58211d0581d1d0580060080011c00a00ba84741810379d017e740bf040109c7405c1d02e01000271d01,
  0x747410104f404c02e8e82020963a03c0e81e00a13a040412684e8141847414174741410104200447213a,
  0x680c002ab080cc740571d02e8180054005802ea11d0604140840541d02a013a3a080827f080f03a07802,
  0x7405a1d02d01000599d0150740a80508e82020adba03d8e81ec0a13a0404156840543a02d0e81]))) (.tip
  (readGen [0x4274e8e84] 19 151 [0xd00c27408081b40260174741010234002]))) (.fork (.fork
  (.tip (readGen [0x4274e8e84] 11 137
  [0x2e8e820202aba03f0e81c80a13a040402a740661d0330142740808050e80b43a05a0284e8101009401c,
  0x4e8e8202835c202b0e812809d1d040406b8405a3a02a0e81680c000bf080b4740541d02d0180017404c,
  0x747410101f210198740cc04e8e820203d420390e81c809d1d040407501600c2747418101ce1017e740bf,
  0x309d1d06040ef01300c27474181039e10198740cc04e8e820206fba02400c2740808187080cc3a06602,
  0x4041037405f8184e81014401d01400613a04041003a05f8184e8e830287b1d02800c2747418103d8058,
  0x209a00c80613a3a0c0825d080cc3a066027474101047dd01e0740d80509d020208ac202d0e816809d1d,
  0x74080827509d027b08e827ae8e827a01e840089c4274088423a0883a3a08800201000270e80d80309d02,
  0x3a02a00c2])) (.tip (readGen [0x4274e8e84] 16 145
  [0x4e8e820202580b00613a3a0c080900320184e8e830202200c80613a3a0c0806a01a01747410100c8010,
  0x2fc080428610138e809404000a18405f9d02fc13a3a080a111080b83a05c027474101022210198740cc,
  0x7508e83020b280c805d423a0c082bc026017508e83020a2ba02d0e8168080014b080b47405a0200051ba,
  0x1d016e740b70509d02028b8007805d423a0c0a2ca01001]))) (.tip (readGen [0x3a8508e84] 13 141
  [0x330100011a10198e80cc040003d00d00ba847418100ea10182740c10401015840641d0320100005401a,
  0x212101b0e80d80400074740619d030814274080a0d8740d00309d020203600980613a0404057840663a,
  0x68740cc04000e98406c3a02d0e81c80c0018a026017508e830204a80680613a040408601480ba8474181,
  0x2094805005d423a0c0824c740ca0308e820288e3a02a0e81900a11d040411c840661d02d010003c2101,
  0x60415600d00c23a08082aa023018474101054004c0309d1d060413f00d00c2747418104f40340308e82,
  0x980613a3a0c082c3080b4740541d0330180056c01c02ea11d]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x108e82] 5 130
  [0x2e8e8202065420361d0150740a806000af01300c274080815b080a80200030840661d02d01000064006,
  0x1300c27474181044004c])) (.tip (readGen [0xe8e82] 15 144
  [0xad3a0310e81780800298740a80309d0202042ba02d0e81c80a11d040404a00d00ba847418100fc006,
  0x740661d02d0100058e10198e80b43a06c03]))) (.tip (readGen [0x4274e8e84] 8 133
  [0x747418101e005202ea11d06040393a066017474101008803f02ea11d060501100e00ba8474181004400b,
  0x7d080b402e8e820205ec202e9d01740800127080d8740661d033018001fe10168740cc040007d00e80c2,
  0x1d0198740b40509d020207e80980613a3a0c081]))) (.fork (.fork (.tip (readGen [0x108e82] 15 144
  [0x28253a0280e81400a13a040404a8405f810081fc202e1d0120740d8060003f8405e1d02f010000ac011,
  0x310100023c04c0309d0202044c20330e819809d1d0404085840661d033010001ddd017e740bf0509d02,
  0x84e8e83020ad00b00613a3a0c082a401e018474101050c03c0308e8202096809805d1d040409f840621d,
  0x4202a1d015008002c80380184e8e83020b180820613a3a0c0a2b402401])) (.tip (readGen [0xe8e82] 10
  138 [0x200611d040412300a00ba3a080822802c0184741010304003]))) (.tip (readGen [0x3a8508e84]
  10 137 [0x500611d040409a00f40ba8474181420402802ea11d060408100d00c27408080e001a0184e810101b8013,
  0x8208021b9080c8740661d035018003721017c740bd04010c1840461d02d0100030404c0308e820205b80,
  0x9180820613a3a0c0a2280300184e8e830208a007c05d423a0c0a1fe00c017508e830207fc20304e81,
  0x7e05d423a0c0a26c01c017508e830209b00680611d0404133840629d0310100448e101a0e80f03a07003, 0x0]))))
  (.fork (.fork (.fork (.tip (readGen [0x108e82] 10 136
  [0xe00a11d040411400a00c27408081da02c0184e8e830204d00b005d1d0404067840663a03301000168007,
  0xe80c13a05f8284e8101448dd0190740b80509d0202091ba0240e81])) (.tip (readGen [0x4274e8e84] 12
  141 [0xe80c27408082720230174741010164002]))) (.tip (readGen [0x4274e8e84] 11 137
  [0x840661d033013a3a08080eb080cc3a05402747410101ae1016804000bae80c63a0630284e810100a800f,
  0x84e8e830287b1d03200c2747418103da1016805d1d04040df840631d02e810002e61015005d1d040407c,
  0x3a0c0825d080ae3a063027474101047dd0168740b40509d020208ac20330e816809d1d04041033a06081,
  0x42740a0c23a0a1020089c42740b0423a0a83a3a088030009c00740613a]))) (.fork (.tip (readGen
  [0x3a8508e84] 9 135
  [0x40406f00d00c27408080dae80903a0540284e8101008c03f0309d1d060501200e00c274741810048017,
  0x4040b500400c23a0808132026017508e830204a00500613a3a0c08104014017508e830203f00500613a,
  0x8604202c008003021017c740be04010bf840581d02c010002fc0580308e820205b3a0360e81b00a11d,
  0x309d1d060411e840783a0360e81e00c0020a008017508e830207f420331d019808001b1080be3a05e82,
  0x1900ba847418104d40340308e82020994202fce817e080224508088740481d02e01800488058])) (.tip
  (readGen [] 8 135 [0x1080d8020010d01300c23a080817a01a01747410102cc003]))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xe8e82] 2 126
  [0x1080b4020004e01300c27408080140260184741010020003])) (.tip (readGen [0x108e82] 13 142
  [0x1180ba3a080824c01d0174741010211d018c740c6040006c01180c274080807a01a0184e81010054006,
  0x8c05d1d0404156]))) (.tip (readGen [0x4274e8e84] 14 143
  [0x1600c27474181058a10150740a8040011d00d00c274741810104003]))) (.fork (.fork (.tip (readGen
  [0x3a8508e84] 17 147
  [0x1600c27474181051c03402ea11d06040a701300c2740808119080a87405a1d02d01800114004])) (.tip
  (readGen [] 15 143
  [0x6040a000e80ba84741810224e81b00613a3a0c0810a740a802ea11d060404a00f80ba8474181010c009,
  0x20b1c20330e819809d1d040415a8405e1d02f013a3a0808290e80c23a06102847410103c80440309d1d,
  0x210168740b404e8e82]))) (.tip (readGen [0x3a8508e84] 13 141
  [0x20364202d1d0150740cc0600049740661d0330100011803402ea11d060403a840543a02a01000054011,
  0x500613a04040de8405a1d0330100031405802ea11d0604084740608184e810141b1d01f0740d80509d02,
  0x7e0380184e8e830209e80e005d423a0c0824ce80c13a0608284741014471d01c0740e00508e820208e00,
  0x1080a87405402000ad808205d423a0c0a2ac02a017508e83020ab00500613a3a0c082])))) (.fork (.fork (.fork
  (.tip (readGen [0xe8e82] 11 138
  [0x40405d8407e3a0390e81b00c00055080e43a072020001400680613a0404026840661d0330100009401c,
  0x3a0c0a0ea030017508e830203a80b00611d040407300700ba847418101ac0340309d020202f80500613a,
  0xbf080d8740541d03c0180030c04c0309d020205c803805d423a0c080f801a017508e830203d008205d42,
  0x600100740611d02fc1423a080a1ece80e83a05c02847410103d804c0308e8202073803805d423a0c081,
  0x4b801c02ea11d060411f7405a1d0330100045402802ea11d06041038405f8100880420281d012074090,
  0x380800274e80c23a0610284e810144e1d01a0740d00509d020209c420331d01980800268032018474101,
  0x420271d01])) (.tip (readGen [0xe8e82] 13 142
  [0x74080824d080b4740661d036018004700460309d0202042008c05d423a0c080d80170184741010124008,
  0x1d0184e8101055804602e8e820209f807405d1d040413d00e80c2]))) (.tip (readGen [0xe8e82] 15 144
  [0x40014800e00ba3a080828c022017508e83020793a03c00c274080810ae80a83a0540284741010128008,
  0x2c017508e83020b2420241d0150740a806001638406c3a03601000569d0170740b8]))) (.fork (.fork (.tip
  (readGen [0xe8e82] 10 136
  [0x2ea11d060407100a00ba847418101c00280309d0202033806805d423a0c080b4026017474101004c01e,
  0x5b9d02fc080426a10108e80b43a05c030004d3a0240e81200a13a040408100400ba847418101ec028,
  0x360e81b00800184740be0308e8202860ba03c0e81600a11d04040c100a00c2740808171080cc7406602,
  0x3a080a1ea740900308e820207a80b00611d04040ed3a0608184741014371d0150740c80508e820206e42,
  0x3080a8740781d02e01800405d017c740be0509d020287fba02c0e81600a13a04040ff7405e9d02f4142,
  0x8474101448dd0120740d00508e82020919d02fc0ba3a080a229080a83a0440274741010450e817e04022,
  0xe80bd3a05d8284e810144ddd0120740b00509d020209bba03c0e81e00a13a04041363a06281])) (.tip
  (readGen [0x108e82] 16 146 [0x260184741010594001]))) (.tip (readGen [0x108e82] 9
  136 [0x7474101025004c0308e820204100b005d1d040407e8405a3a0270e81200c00046014018474101004800a,
  0x84e8e83020ac005005d1d0404131740481d02a010003980280309d020205f80b00613a3a0c0816a01401,
  0x2c01]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 10 135
  [0x2038ba02d0e81680a11d0404070740661d03301423a08080dc0260184e8e83020341d02a0080004c01f,
  0x4205d0120740900508e820203d802005d423a0c080e4e80bf3a05f82847410141c5d0170740b80508e82,
  0x8405a1d02d013a3a080816f080c13a060827474101426a101c0740e004e8e820204d1d030c0c27474181,
  0x286e1d02800ba8474181037002802ea11d06040d48405a1d02d013a3a0808184740c302ea11d06050c1,
  0xc009d1d04041013a063017508e830287a9d03c00ba847418103d402802ea11d06040ed3a05f817508e83,
  0x445213a054211d0541d1d054005008001143a054017474101044a10182740c104e8e8202880c20380e81,
  0x3800c2747418104d8e817805d423a0c0a246740a002ea11d060412384e8142847414274741420108200,
  0xe81880613a3a0c0a26e740e00309d1d06041373a0608184e8e830289b1d])) (.tip (readGen [] 11 139
  [0x580309d1d060413801600ba847418103d8002]))) (.tip (readGen [0x4274e8e84] 10 137
  [0xb00613a040409a740608100840c20361d01f0740f0060008101300ba3a08080e002601747410101b8010,
  0x840c021ff080c87406c1d034018003fc0340309d1d06040dc01f00c2747418103040340309d020205b80,
  0x6c0260184e810104cc03f0309d1d060512300800c27474181048c07002ea11d060411484060ba030ce81,
  0x1d017e740bf04011368406c3a02e0e81400c002]))) (.fork (.fork (.tip (readGen [0x4274e8e84] 5
  131 [0x1300c274080821e01a01747410100c0002])) (.tip (readGen [0x4274e8e84] 18 149
  [0xc80613a040417100d00ba3a08082dc02c0184e810105b40280309d1d06040f4840543a02a010002a0005, 0x0])))
  (.tip (readGen [0x3a8508e84] 11 137
  [0xeb080ba3a05d0200039ba0330e81b00a13a040406b01180c27408080aae80ae3a05702847410100a800f,
  0x7020003da1018c740c604000e7840631d02e8100035404c02ea11d06040b9740571d02b81427408080,
  0x3a05d0284e8101047dd01a4740d20508e820208aba0318e818c0a13a040410384e811c84741347474134,
  0x740691d03181423a0808274740f002ea11d0604138840633a0318e81980c0025ce80c6])))) (.fork (.fork (.fork
  (.tip (readGen [0x3a8508e84] 16 145
  [0x509d0202025c20360e8150080009108084740420200022420330e8168080006a0260184e810100c800a,
  0xe00613a3a0c082ca014017508e83020a480f805d423a0c08142e80843a0420284e81010221d01f8740cc,
  0x218184e8e83028b280])) (.tip (readGen [0xe8e82] 12 140
  [0x7508e8302035007c05d423a0c0a0b2006017508e830202c805c05d423a0c0808002301847410100f0015,
  0x308e8202075008c0611d04040e801300ba847418103800520308e8202062420390e81c8080010601a01,
  0x840543a0360e81e00c00236008017508e8302082420304e81820802205080d4740661d03201800408046,
  0x40413c01180ba3a0808277080cc740721d02a018004e40460308e8202093c20361d01c8740e40600124,
  0x2301747410105800340309d02020a7805005d1d]))) (.tip (readGen [0xe8e82] 8 134
  [0x680a11d04040d300a00c23a080817ce80cc3a05a020005980500613a040407d00d00ba84741810088008,
  0x3a02a0e81b008002aee80b43a0660284e8101046a10120e80f03a048030007eba0330e81]))) (.fork (.fork (.tip
  (readGen [0x3a8508e84] 14 143
  [0x309d0202078ba02d0e816808001d601d018474101029004c02ea11d0604096840543a02a01000104009,
  0x1d0168740cc040016200d00ba847418105640340309d1d060413e01300ba8474181047403a])) (.tip
  (readGen [] 19 149 []))) (.tip (readGen [0x3a8508e84] 19 151
  [0x1300c23a08081b401a0184e81010234002])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x3a8508e84] 3 127
  [0x2055009805d423a0c080a7080b47405a1d02d0180005a10198740b4040000d01300ba8474181002c007,
  0x980611d04040c68405a1d02d010002b80340309d02])) (.tip (readGen [] 8 135
  [0x6805d1d04040fd00e80c23a080817a01d0184741010088003]))) (.tip (readGen [0x108e82] 18 148
  [0x700c2747418105c5d0198740cc040016e00a00c2747418105b4003]))) (.fork (.fork (.tip (readGen
  [] 1 125 [0x1a018474101014403402e8e8202026c202d00800008003])) (.tip (readGen [0xe8e82] 16
  146 [0x3a05d82008b83a02e0e813008002e001a017474101051401c02ea11d060408801300ba8474181012c005,
  0xe80bf]))) (.tip (readGen [0xe8e82] 7 132
  [0x6040bc8406c3a0330e81680c001680140184e8101026210168e80b4040009201300ba8474181008000f,
  0x1300ba8474181038c0280308e820206b3a0360e81b00a11d04040d28405a1d02d0100033805802ea11d,
  0x380e81c009d1d040410c740541d02a01427408081f8e80d83a06c020007d420360e81b009d1d04040f8,
  0x7406c0184e8101046610182740c104e8e820288642])))) (.fork (.fork (.fork (.tip (readGen
  [0x3a8508e84] 14 141
  [0x84e813f847413f747413f00fc200410613a04b211d04b1d1d04b002c0800041840541d02a010000b4011,
  0x28807002ea11d060409e740481d02401423a080813ae80a83a0540284e8101021e10120740900400042,
  0x7605d423a0c0a23a740b002ea11d060411d740480184e810103c5d01b0740d804000e100400ba8474181,
  0x50dd1d050c042080116284e81607474170014018005880700309d1d060415d01c00c274741810510e81,
  0xe80903a04802847410105a613a050611d])) (.tip (readGen [] 14 141
  [0x40407601040ba8474181410806002ea11d06040423a05f817508e83028209d02800ba84741810104015,
  0x204f1d02fc0ba3a080a13b080a83a05c0274741010275d0168740cc0508e8202043ba0330e81680a11d,
  0x3a05a0284741010504e817a0613a3a0c0a23ae80a80308e8202078806805d423a0c081c20140184e8e83,
  0x3801800576101e0740f004e8e82020a9c202a1d01b0740900600144740661d02d01423a0808284e80cc,
  0x3a05402747410105a404c0309d1d06041673a061817508e83028b13a0304e818208022bb080d8740641d,
  0x1080a8]))) (.tip (readGen [0x3a8508e84] 7 133
  [0x7474181042e10198740b4040010901300ba847418103f003402ea11d0604062740661d03301000070005,
  0x1600c2]))) (.fork (.fork (.tip (readGen [0x108e82] 14 144
  [0x1300c274080808201a0174741010038002])) (.tip (readGen [] 19 149
  [0x2101b0740a804001738405a3a02d010005bc002]))) (.tip (readGen [0x3a8508e84] 10 135
  [0x2038ba0330e81680a13a0404070740540184e810101b803402ea11d060406801600c27474181004c01e,
  0x820613a040507b740700184e810101ee101b0e80d83a07803000393a03080c274080a0e2e80d00309d02,
  0x3301423a080816ee80bf3a05f8284741014269d0140740a00508e820204d1d02f40ba84741814205d01,
  0x980a11d04040c284e813f847413f747413f00fc200430613a048211d0481d1d048002008000c1740661d,
  0x1010001eb080a87406c0200076c2740b8423a0b83a3a0b800e010001b8e80d83a06c020006a3a0330e81,
  0x847418143fce814005d423a0c081ff09d027908e827ae8e827c01e040087ac27409c423a0943a3a08c00,
  0x6051147406c1d03601423a0808224e80bf3a05f8284741014405d0140740a00508e82020809d02fc0ba,
  0xe817405d423a0c0a26f09d028308e8286e8e82860208400891c2740b000c00800246740bd0309d1d]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x3a8508e84] 8 135
  [0x740541d02d0180034c0340308e820206780500611d04040cd01300c274080817a01401847410102cc007,
  0x100309d1d060410d01300c27408081c9080b4])) (.tip (readGen [0xe8e82] 14 144
  [0xe80c23a08080820230184e81010038002]))) (.tip (readGen [0xe8e82] 14 142
  [0x260184e8101027a10150040013a01a0184741010108003]))) (.fork (.fork (.tip (readGen
  [0x4274e8e84] 3 127 [0x260184e8101031803402e8e8202055420330080002c003])) (.tip (readGen
  [] 16 145
  [0x33010005780340309d1d06040a13a06c0184741010220e81500611d040404b01300ba84741810110007,
  0x1080a83a06c02747410105c2101087408404001658405a1d]))) (.tip (readGen [0x3a8508e84] 11 139
  [0xa00c23a0808201080a83a06c020007b00980613a04040df01600c23a08081860260184e810101f0007,
  0x14017508e830209c00980613a040411f])))) (.fork (.fork (.fork (.tip (readGen [0x3a8508e84] 13
  141 [0x508e820208e00980613a04040de00b80ba84741810211d01200613a040406c740721d0390100005400a,
  0x56c01602ea11d060415601300c2747418104fc0280309d1d060413d00a00ba84741810499d012074090,
  0x840661d02d0100])) (.tip (readGen [] 13 141
  [0x1080b4020013f00d00ba3a080813802301847410102180460309d1d060408401180ba84741810124005]))) (.tip
  (readGen [0x108e82] 8 134
  [0x980613a04040be8405a010005e809805d1d040407d8405d3a03181000088004]))) (.fork (.tip (readGen
  [0x108e82] 12 140
  [0x1aa10198e80d83a066030002cc20331d018c740ba060004000e80c274080807801d01747410100a400f,
  0x41003a0309d02020754202e9d017408001c001d0184e810103100340309d1d0604083840633a0318100,
  0x309d1d060413901300ba3a080824a0260184e8e830209200c80613a3a0c08237080cc7405a1d02a0180,
  0x1a017474101053c028])) (.tip (readGen [0x4274e8e84] 8 135
  [0x8405a1d02d0100046805802ea11d060410d01300c27474181034c003])))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readGen [] 2 127 [0x1300c23a08081520260174741010138002]))
  (.tip (readGen [0xe8e82] 13 142
  [0x330e81700c0023801d0184e8101021002802ea11d060406c01180c23a080807a01a0184741010054008,
  0x8c0613a040415601180c274080824c740bf020111c840423a]))) (.tip (readGen [] 10 137
  [0x360180045007002ea11d06040f500a00ba8474181037007002ea11d06040c101c00c274741810204009,
  0x380184e8e830209b80e00613a3a0c0826c01f817508e8302891804005d423a0c08247080f0740541d]))) (.fork
  (.fork (.tip (readGen [0x3a8508e84] 15 143
  [0x84e810105900480309d1d060414600f00ba8474181028210174740ba0400089740611d0308100010c005,
  0xe80cc3a05a02])) (.tip (readGen [0x108e82] 15 144
  [0xf00c23a080828c01e018474101050c04c02e8e820204f80980613a0404089740721d039010000fc008,
  0xe818204022c9080a8740541d032018005900480309d1d0604148]))) (.tip (readGen [0xe8e82] 11 138
  [0x3a0480200061805005d423a0c080ea01401847410101cc04c02ea11d060406b740661d033010000a000d,
  0x3a0c08207080f03a07802000801d03040c23a080a1ec740e00308e820207b006805d423a0c081bf08090,
  0x420331d01b0740e4060013a00a00c23a080825c01a017508e830208f809805d42])))) (.fork (.fork (.fork
  (.tip (readGen [0x108e82] 9 136
  [0xa00c27408081800140184e810102fc05802e8e8202040005005d1d040407e8405a3a0330100008c007,
  0x280309d020209100b005d1d04040fe])) (.tip (readGen [0x3a8508e84] 10 137
  [0x6808002460320184e8e830208a00980611d0404101840723a0360e81980c001ea01a0184e810101c4006,
  0x38017508e830209bc20330e81]))) (.tip (readGen [0x4274e8e84] 15 143
  [0x7474181022613a04a002804000853a06c0184e8e830202500840613a3a0c0806802101747410100c400c,
  0x74080829001c017508e83020a34202f8e817c09d1d04040f274064010005000780613a040409700e80c2,
  0x7406c0184e8101058dd01500613a040415a7405e1d02f0142]))) (.fork (.fork (.tip (readGen
  [0x4274e8e84] 8 135
  [0xd00c27474181034c0340309d0202067809805d1d04040bd00a00c274080816602c0174741010084007,
  0x8406c010008d009805d1d04040e4])) (.tip (readGen [0x3a8508e84] 15 145
  [0x1300c27408082c801a018474101058c002]))) (.tip (readGen [0x3a8508e84] 17 147
  [0x8474181429804802ea11d06040a6840609d0304100411610190740c804000457406c1d036010000d800a,
  0x60514700c00c27474181051dd01e0740f004000f3010c0c27474181436c0580309d1d06040db01040ba,
  0x3e0309d1d]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 10 137
  [0x2c0184e8e830209bc20361d0198740cc060011401600ba847418103d4003])) (.tip (readGen [0xe8e82]
  11 138 [0x308e8202039805005d423a0c080d601a0184e8101017e10168740b404000288405a1d02d01000094013,
  0x8474181037e101207409004000c301300ba847418101f004c02ea11d060407a00a00ba847418101d4034,
  0x40e101e0740f004001003a06081847410143d9d0150740f80508e820207b00980611d04040ef01300ba,
  0x509d020289c3a0280e81400a13a040413801300ba8474181047e10168e80cc040011501600ba8474181,
  0x1d017e740bf]))) (.tip (readGen [0xe8e82] 8 134
  [0x260140184e810101fc0280309d020203e80b00611d040407800d00ba3a08080720380174741010044011,
  0x680611d04040d7740721d02d01423a08081a600801847410102f9d01c8740b404000b301300c27408081,
  0x40411a3a06c01747410104361017ae80c13a05f830087eba03e0e817008001fa01a017508e830207280,
  0x1080d8740481d0360180055c0580308e82020903a0270e81980a13a]))) (.fork (.fork (.tip (readGen
  [0x3a8508e84] 3 127
  [0x3a066010005700980613a04040aa01300ba8474181014210168e80b4040000d00d00ba8474181002c006,
  0x680611d04040c6])) (.tip (readGen [0xe8e82] 16 146
  [0x4202a0e81b008002e0026017474101057802e02ea11d060408800d00ba8474181012c004]))) (.tip
  (readGen [0x3a8508e84] 8 135
  [0x1040c23a080a1fa02401847410103f404c0309d0202072c20360e81b008001a602c01847410102cc008,
  0x500611d040415700a00ba847418104680580309d1d060410d])))) (.fork (.fork (.fork (.tip (readGen
  [0x108e82] 17 146
  [0x2053c203f1d01680800118e80a83a0540284e81010114e81e00613a04040368405a1d033010000cc00a,
  0x3a080a28ee80d83a06c0284e810103cce81880611d04050db3a070018474101036e10108740cc04e8e82,
  0x210150740a804e8e82020aa1d02f40c2])) (.tip (readGen [0xe8e82] 10 136
  [0x7508e8302038805005d423a0c080e002c017508e83020373a0330e8198080004801a017474101004c022,
  0x847418141ec02002ea11d060407b00d00ba847418101e40100308e8202039007c05d423a0c0a0e200c01,
  0x820802135080e07406c1d03e01800269d0184740c20509d0202840ba0340e81a00a13a040408100fc0ba,
  0x84740c40308e82028609d03800c23a080818202c0184e810102e210150e809c3a04e030005bc20304e81,
  0x287aba0320e81d00a11d04040f53a05f0184741014370e81600611d04040dc840543a0330e81380c001,
  0x680800225080c33a0610200880ba0360e81d00800202e80d83a06c0284e810103fdd0182740c50508e82,
  0x405123740641d02201423a0808247080c33a0608274741014452101b0740f804e8e820208a3a02d0e81,
  0x740609d030414274080a26ee80f83a0640284e810104ddd01e0740f00509d020209b3a0304e81720a11d]))) (.tip
  (readGen [0x4274e8e84] 14 141
  [0x40407600fc0c2747418141080380309d1d06040423a0610184e8e83028209d03d00c274741810104019,
  0x3601800289d01e0040013ce80d83a06c0284e8101027610150740d804e8e8202043c20360e815009d1d,
  0x84e816c847416c747417c01f0200047610168740e404e8e820207880680613a3a0c081c3080f07406c1d,
  0x6041448406c1d02a013a3a0808285080d83a054027474101050613a050611d0505d1d050c043080111d,
  0xbb09d028201f82008acc2740a4423a0ac3a3a094007010002b2e80a83a0540284e8101054c02802ea11d,
  0x7405a02000b39d02ec0c274741814588e81300613a3a0c082c401f817508e83028ae807005d423a0c082,
  0x7406c1d03601427408082d3080b4]))) (.fork (.fork (.tip (readGen [0x3a8508e84] 11 137
  [0x205cba0318e818c0a13a04040758405a01000399d02d00c27408080d6e80c63a06302847410100a800c,
  0x74080823ee80b43a05a0284741010455d0174740ba0509d0202081c23a0ac00b008001ec01d017508e83,
  0x3a02e8e81a40a11d040413a3a048017508e830209c4202d1d0174740ba060012e7405d1d0318142])) (.tip
  (readGen [] 18 147 [0x740661d02d010005d0001]))) (.tip (readGen [0x108e82] 16 146
  [0x28610150740a8040008884078010002580980613a040404800a00c27408080880260184e810100d4009,
  0x420308e82028b280d00611d040416500a00ba3a080829202c017474101])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0x4274e8e84] 3 127
  [0x8405a0100029c202d0e816808000a00260184e8e8302006c202d0080002c004])) (.tip (readGen [] 7
  133 [0x1802c01747410103e80280308e820205e006805d1d04040b400d00c23a080804001a018474101007c007,
  0x1a0184e8e830208cc203c0e81e008002]))) (.tip (readGen [0x108e82] 19 150
  [0xb00611d040417301300c23a08082de0260184e8e830206d4202a00800234004]))) (.fork (.fork (.tip
  (readGen [0x3a8508e84] 16 147 [0xa00c23a08082e001d0184e81010220002])) (.tip
  (readGen [0xe8e82] 14 142
  [0x509d020208e806805d423a0c081e20140184e8101027a101e0040013ae80a83a0540284741010104008,
  0x3a03c0e81e00a11d0404162840543a02d0e81680c002a60140174741010511d012074090]))) (.tip
  (readGen [0x4274e8e84] 6 131
  [0x747410102c00280309d1d06040ac840661d033010001840340309d1d060401d01600ba8474181006c00b,
  0x1402c0184e8e83020843a03c0e81b008001f602c017508e830207cc202d1d01980800197080fc3a05a02,
  0x1d0168740b40509d0202088805005d423a0c082])))) (.fork (.fork (.fork (.tip (readGen [0xe8e82]
  12 140 [0x7508e83020824202d1d0168080020402301847410103a806402ea11d060405901480ba8474181010000a,
  0x84e8101053e10168e80b4040013900d00c274080824ae80b43a0660200092420390e81c8080023602601, 0x2301]))
  (.tip (readGen [0xe8e82] 15 144
  [0x1e0260184741010225d01e0740f00509d0202042ba0360e81b00a11d040404a01100ba847418100ac00b,
  0x50740a8040015a8406c3a0270e81680c002a4022017474101050c04402e8e8202096807805d423a0c081,
  0x3a02a0e815008002c60260174741010571d01]))) (.tip (readGen [0x108e82] 4 128
  [0x230184e8e83020644202d1d01680800157080cc020002f840631d03181000060004]))) (.fork (.fork (.tip
  (readGen [0x108e82] 13 142
  [0x1480ba3a08081080260184e810101d2101c8e80cc040006c00d00c274080807a0320184e81010054009,
  0x2e02e8e82020ab00820613a3a0c0a2380240184e8e830208e006805d1d04040bb])) (.tip (readGen
  [0x4274e8e84] 16 145
  [0x43080fc3a07e027474101022210108740b404e8e820202580f80613a3a0c0808801a01747410100c8009,
  0x7a05d423a0c0a2ca008017508e83020b2ba0360e81b00800293080cc7405a0200052ba0210e810808001, 0x0])))
  (.tip (readGen [0x3a8508e84] 13 141
  [0x84e8101037802e02ea11d0604084740480184e810101b1d0168740b40400049740661d0330100005400b,
  0x55804c0309d1d060413f00a00c2747418104f402802ea11d0604126740481d02401423a080823802601,
  0x210198740b4040015b00880ba8474181]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 6 131
  [0x1080a8020010a8406c1d036010003e403402e8e820206600680611d040401e00d00ba84741810074005])) (.tip
  (readGen [0x4274e8e84] 9 137 [0x980613a040415800d00ba3a08081cc014017474101008c003])))
  (.tip (readGen [0xe8e82] 11 138
  [0x98740cc040013a00d00c23a080825ce80b43a05a020008a9d03c00c23a08081ec01a01847410101cc005,
  0x2101]))) (.fork (.fork (.tip (readGen [0x108e82] 11 138
  [0x7474101017610150740a8040005b01300c2747418100a80340309d1d060402800d00c27474181009401d,
  0x680c000ea02c0184e810101ce101c8e80a83a0420300035806805d1d040406500d00ba3a08080be01401,
  0x3a0c0818602601747410102e610198e80e43a06c030003e420331d01b0740cc060007a8406c3a0330e81,
  0x3d804c0309d0202077c20361d01e0740d806000df00d00c27408081aa0208184e8e830286180c00613a,
  0x84e8e830208ac202a1d01c8740fc060010300fc0c2747418144000200309d1d0604100740480184e8101,
  0x289c4202a0e815009d1d040413801600c274080825ce80c1020111f8407e3a0320e81f80c0023e00e01,
  0x500613a3a0c08274740bd02e8e82])) (.tip (readGen [0xe8e82] 16 146 []))) (.tip
  (readGen [0xe8e82] 20 152 [0x1401747410105d4001])))) (.fork (.fork (.fork (.tip
  (readGen [0x4274e8e84] 14 143
  [0x7474181011c0100309d1d060404100d00c2747418100fa10198e80cc040003b8405a3a02d01000038012,
  0x2e8e820207880b00613a04040a401600c274080813b080b47405a020004b006805d1d040407600d00c2,
  0x680613a040415100d00c27408082960260174741010509d017e040223b08090740561d0270180047404c,
  0xb00613a3a0c082c5080cc740781d039018005640280309d02020a980])) (.tip (readGen [0xe8e82] 12
  140 [0x7405a1d02d0100046c04c02ea11d060405900e80ba84741810100003]))) (.tip (readGen
  [0x4274e8e84] 13 141
  [0x840663a033010002edd0168740b404000958405d3a02d0e81740c00109080f03a07802747410101b000b,
  0x209ec202d0e8198080024ce80c13a0608284e81014471d01c0740e00509d020208e006805d1d04040de,
  0x340309d1d060415b840633a0390e81bc0c002ac026017508e83]))) (.fork (.tip (readGen [0x108e82]
  12 140 [0x320e81f80c000b3080ba7405d020002000740613a040403c01180ba3a080805201d017474101009c013,
  0x2e8e817408001c00230184e8101031004602e8e820205d3a0318e818c08000d4e80c10201059840663a,
  0x980613a3a0c08236e80a83a054020008200c80613a3a0c082040230184e810103a80460309d02020743a,
  0x260184e8e830209c808c0613a040412700d00ba3a080824a0320184e8e830209200])) (.tip (readGen
  [0xe8e82] 8 134
  [0x1180c2740808260023018474101048210138e80b404000fd00d00c27408080fe02301847410101e0005])))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x108e82] 2 126
  [0x1080b402000a900d00ba3a080801401a0184e81010020003])) (.tip (readGen [0x108e82] 13 140
  [0x92740a80309d02020234202d0e81c809d1d040403a01180c2740808058e80fc3a0660284e81010054018,
  0x38740a804e8e82020423a3a09f007e08020d909d026908e8238e8e827800a04000361d03c00c27408080,
  0x840631d0318100041dd01b0740d804000de01300ba3a08081640140184e8e830204e4202a0080021a101,
  0x40413f7404e1d02101423a080827a740bf02e8e82028931d02800ba3a080824c740bd0309d1d060511c,
  0x747410105580460309d1d060415000d00c27474181052a10198e80b43a05403000a03a0360e81e00a11d,
  0x1d0198740e40509d02020ad9d02f80ba3a080a2ad080ae3a04f02]))) (.tip (readGen [0x108e82] 14 142
  [0x7408082c5080d83a054027474101056405802e8e820204f4202d0e8168080010e0140184e81010108005,
  0x7406c1d02a0142]))) (.fork (.fork (.tip (readGen [0x3a8508e84] 14 143
  [0x840443a0210e81080c00083080cc7406c1d02d018000f804c02ea11d060403b00d00ba84741810038013,
  0x204e809805d423a0c0812c0140184e8101021c04c0309d020203b3a02d0e8168080008f080bf0201041,
  0x400c2747418104f801c02ea11d060411d00d00c27408081e3080a8740481d02a018003ac0580308e82,
  0xb0e80e43a05a03000b100b005d423a0c082b202601847410105440340308e82020a580980613a0404142, 0x2101]))
  (.tip (readGen [] 16 145
  [0x3c0100059404c0309d1d06040a13a0540184741010220e81b00611d040404b00d00ba84741810110005,
  0x840781d]))) (.tip (readGen [0xe8e82] 4 128
  [0xe80cc020010e740631d0318100032003402ea11d06040ab01180ba84741810060004])))) (.fork (.fork (.fork
  (.tip (readGen [0x4274e8e84] 12 139
  [0x202c9d03080ba3a080a081080f63a0770274741010101d018c740c604000298405d3a0318100009c01f,
  0x3a0c08188e80a83a0540284e8101020e1019805d1d040406a3a061017474101416610168740f404e8e82,
  0x6040f700b80c2747418103a803a0309d1d06040e88405a017474101038004c02e8e820206e80740613a,
  0x74741014410e81a005d1d04041047405f9d02fc14274080a204e80883a05c0284e8101040803a0309d1d,
  0x587409c0509d02020923a0308e81860a13a040511b740680184e8101046e10198740cc04001163a06101,
  0x740561d027014274080827201d0184e8e8302093c202a1d01b0740f006001257405f8184e81014491d01,
  0x2ea11d0604160740691d0348100053c06402ea11d060413c00e80ba847418104edd017e0613a0405139, 0x3a]))
  (.tip (readGen [0x4274e8e84] 14 143
  [0x84e810102900410309d1d060504101200c2747418101040340309d1d060403e8405a1d0330100003800a,
  0x2a0100056405802ea11d060413e8406c3a0360100047403402e8e820207880980613a3a0c081d601a01,
  0x840543a]))) (.tip (readGen [0x4274e8e84] 18 149
  [0x7408082da0140184e810105380640309d1d06040f4840663a0360e81980c0015001a0174741010228006,
  0x500613a040417100d00c2]))) (.fork (.fork (.tip (readGen [0x4274e8e84] 10 135
  [0x2037420318e818c08000d1080cc740660200033c20318e818c09d1d040405a00a00ba8474181004c01b,
  0x5c1d1d05c00700800081840541d02a013a3a08080f70809c3a04e02747410101c61018c740c604e8e82,
  0x3a0c0a182740e00309d1d06040c17405d1d02e814274080816ee80f03a0780284e8101026a13a05c211d,
  0x309d1d06040ed3a0480184e8e830206e00680613a3a0c081a8e80ba3a05d0284e81010308e81820613a,
  0x84e8101040613a056211d0561d1d056005808000ff3a0618184e8e830287a9d03c00c2747418103d4034,
  0x7474181048ce818205d423a0c0a228740e002ea11d06041147405a1d02d0142740808224e80f03a07802,
  0x84741417474141010420044de13a058211d0581d1d058006008001373a05f0184e8e83028919d02c00c2,
  0x84e8141])) (.tip (readGen [0xe8e82] 14 142
  [0xb00c0013a026017508e830204380b00611d04040427404e1d02701423a080808202601847410100b400d,
  0x2fc14274080a23ae80b83a05c0284e810104740280309d020205100500613a040409e840783a02a0e81,
  0x980613a0404167740609d03041423a080a2c4e80c83a064028474101058a10150740a804001537405f9d, 0x0])))
  (.tip (readGen [0x108e82] 10 138
  [0x500611d040411400400ba3a08081fe0080174741010204003]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x3a8508e84] 4 129 [0x4c0308e820208700680613a040402f8405a1d0330100005c003]))
  (.tip (readGen [0x4274e8e84] 13 141
  [0x8405eba02dce81740c00109080b43a05a02747410101b002e0309d1d060404901300c274741810054010,
  0x50740a80509d020208e420319d0174080022e023017474101037804c0309d020204e007405d1d0404086,
  0x309d02020a5008c05d1d040414001300ba847418104fc03402ea11d060413d7405a1d02d01000499d01,
  0x8405d3a02d0e815c0c002ac0218184e81010540046]))) (.tip (readGen [0x4274e8e84] 15 145
  [0x1300c27408082c600e0184e810105680340309d02020a9006805d1d040407701300c274741810128005]))) (.fork
  (.fork (.tip (readGen [0x108e82] 13 140
  [0x2024ba02a00c274080808ce80b43a0660284e810100f6101b005d1d040403a3a0480184e8101005401e,
  0x84e813e00f810041b213a04c211d0561d1d0560030080006c8405a1d0330100015dd01c8740cc0509d02,
  0x2d0e819809d1d0404095840663a0330100021a10174740a204e8e82020423a02a0e81b00a13a0404074,
  0x98740b40509d0202074c20331d01b0740b406000de7406c1d02a014274080818a0140184e8e830204e42,
  0x507409004e8e82020931d02f80c274741814470e81600613a3a0c08238e80b43a0660284e810103c1d01,
  0x20a53a02d0e81680800280e80cc3a06602847410104fdd017e0611d040513d7405c01847410104f6101,
  0x74080a2b6e80c83a0540284e8101056e101387408404e8e82020ab00740613a3a0c082a001a0184e8e83,
  0x1d0198740b40508e82020b0ba03040c2])) (.tip (readGen [0x4274e8e84] 14 143
  [0xb0740a80400159840543a02a0100047404c02e8e820207880980613a04040a400d00c274741810104005,
  0x1d01]))) (.tip (readGen [0x3a8508e84] 8 133
  [0x31810001e002e0309d1d0604039740660184e810100880410309d1d060501101200c27474181004400b,
  0x508e820207ec202d0080035e10168740cc04000be740660184e810102f403402ea11d060407f840633a,
  0x840631d02e81000481d0198740cc])))) (.fork (.fork (.fork (.tip (readGen [0x3a8508e84] 18 149
  [0x1300c23a08082da01f81847410145380380308e82020a7420391d01c808001e800e0184e81010228007,
  0x1c0308e82020b880500613a040416e])) (.tip (readGen [0x4274e8e84] 11 139
  [0xec023017474101037c04c0309d0202061808c05d1d040407c00e80ba3a08080ea01d01747410101ac009,
  0x8405a3a0240e81080c00270023017474101047c04602e8e820208180200613a3a0c081]))) (.tip (readGen
  [0xe8e82] 10 136
  [0xb005d1d04041147406c1d03601423a08081ea0260184e810102e210168040016e01d017474101004c006,
  0xe80d83a06c0284e810104dce81]))) (.fork (.tip (readGen [0x108e82] 15 144
  [0x3e0260184e81010226101c8740e404e8e8202042ba0270e81380a13a040404a840483a024010000fc009,
  0x210198740cc040016401300c23a08082b801a0184e8e83020ad00980611d040414601300ba3a08081])) (.tip
  (readGen [0x3a8508e84] 12 141 [0x1180c23a080827201d0184e81010164002])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readGen [0x4274e8e84] 15 145
  [0x210150740a8040008501600c274741810128002])) (.tip (readGen [0xe8e82] 5 130
  [0x7405a1d02d0100044003402ea11d06040af01600ba847418100c0003]))) (.tip (readGen [0x108e82] 15
  144 [0x380a13a040404a840543a02a010000fc0440309d020201a00780613a040402e8405e1d02f010000ac014,
  0x3a05e0200047c20304e818209d1d0405085840641d032013a3a080810b080d83a06c020003bba0270e81,
  0x308e82020ae00900613a3a0c0829002401847410105180440308e82020a1ba0310e818808001e5080bc,
  0x747410105a0e818204022c9080d8740661d0350180059003f0309d1d060516300b00c27474181058c04c,
  0x1100ba3a08082d401e01]))) (.fork (.fork (.tip (readGen [0xe8e82] 3 128
  [0x4c0308e820205700680613a040405301300c23a080802c01a0184e8101002c004])) (.tip (readGen
  [0xe8e82] 19 150 [0x1a01747410105cc001]))) (.tip (readGen [0xe8e82] 8 134
  [0x330e819808001660260184e8101024c0280309d020203f80b00613a040407d00a00ba8474181008800b,
  0x3a080821b080a874054020007e80980611d04040d7740661d03301423a08081a6014017508e830205eba,
  0x1d0168740b40509d020208d1d03600ba])))) (.fork (.fork (.fork (.tip (readGen [0x3a8508e84] 16
  145 [0x6000483a0608100822420331d0108740c80600044840543a0330e81380c0006a0260184e810100c800f,
  0x205280b005d423a0c08142e80cc3a0660284e81010221d01c8740b40509d0202025c202d1d01b07409c,
  0xca00e0184e8e83020af005005d423a0c0829201a0184e8e83020a2c20330e819808001c4026017508e83,
  0x210184e8e83028b280d00613a3a0c082])) (.tip (readGen [0x3a8508e84] 12 139
  [0x6041257404e1d02701423a0808237080c63a063020007500680613a04040dd740540184e81010100009,
  0x7405d423a0c0829e01a0184e8e830209e3a0330e81c80a11d0404139840631d02e810004bc03402ea11d, 0x0])))
  (.tip (readGen [0x3a8508e84] 4 129
  [0xd00c23a080821c01a017508e830202a00980613a040402f840663a0330100005c004]))) (.fork (.fork (.tip
  (readGen [0x108e82] 11 138
  [0x680c000ea0260184e810101ce10150e80903a0540300035806805d1d040405d00d00c274741810094016,
  0x309d1d06040c301300ba3a0808173080cc7406c1d039018001f210198740cc040007a840543a0270e81,
  0x288000c00613a3a0c08200e80c10309d020287b3a0320e81500a13a04040f6740721d0390100037c028,
  0x74080825d080cc740721d0360180047c0580309d1d06041158406c3a03f0e81c80c002060208184e8e83,
  0x1a0184e8e830209d4202fce817a09d1d04051388405001747410104e00340309d1d060413401300c2])) (.tip
  (readGen [0x108e82] 19 150 [0x1401847410105bc001]))) (.tip (readGen [0x3a8508e84]
  13 141 [0x84e810101b004c02ea11d060406001300ba84741810178e8182040202b080fc7404e1d03801800054010,
  0xc80c0018a02f017508e8302042420331d0168740d80600074740611d030814274080a0d8e80d03a06802,
  0x7508e83020931d03280c23a080a238e80903a0700284741010471d0168740b404000f08406c3a02d0e81,
  0x980613a3a0c082c2011017508e83020ab00500613a3a0c0827a00e01]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x108e82] 7 132
  [0x2c0184e81010358e8120040017802c0174741010261d0168740cc0400020840661d0330100007c005])) (.tip
  (readGen [] 10 137
  [0x500613a3a0c0826e014017508e830207a807405d1d04040b701180ba3a080813401d01847410101c0005, 0x0])))
  (.tip (readGen [0x4274e8e84] 15 143
  [0x20a34202f0e81780800141080c674063020004f80840613a3a0c08087080cc3a05a02747410100fc005,
  0x24017508e83]))) (.fork (.fork (.tip (readGen [0x4274e8e84] 14 143
  [0x7474181011c0340309d1d060404101300c2747418100fa10168740b4040003b7405a1d0330100003800b,
  0x847418104fa10198e80cc040011d00e80ba3a08081e201d0184e8101029210198740cc040009601300c2,
  0x210168e80b4040015900d00ba])) (.tip (readGen [] 17 147
  [0x20aa4202fce817e080228f080a0740541d0220180051c0340309d1d06040a700d00ba84741810114005,
  0x1a0184e8e83]))) (.tip (readGen [0x108e82] 14 142
  [0x204e9d02a0080021e10168740cc04000767406c1d0240142740808082e80a83a06c0284e810100f8009,
  0x589d01b0740a80508e820209f4202a0e815009d1d040411d7406c1d02a01427408081d602c0184e8e83,
  0xe80d83a06c0284e8101])))) (.fork (.fork (.fork (.tip (readGen [0x3a8508e84] 15 145
  [0x680611d040415200d00ba847418102140340309d020203bba0360e81b008000940320184e810100fc007,
  0x26018474101058c0280308e82020ad00])) (.tip (readGen [] 15 145
  [0x1401747410105680700309d1d060408500400ba84741810128003]))) (.tip (readGen [0x3a8508e84] 9
  135 [0xe80b43a05a0200091009805d423a0c081fd080d802000bf01900c274741810048004]))) (.fork (.tip
  (readGen [0x4274e8e84] 10 137
  [0x340309d1d060412301900ba84741810451d0198740cc04000ff8405a3a03301000204004])) (.tip
  (readGen [0x4274e8e84] 10 137
  [0x309d1d060412301300c2740808203080cc3a066020007f80380613a3a0c081ea01a01747410101c4006,
  0x7405a1d027010004dc034]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [] 1 125 [0x26018474101001804c02e8e82020024203300800008003])) (.tip
  (readGen [0xe8e82] 11 138
  [0x2081ba0360e81b00a11d04040f600d00ba847418101d405202ea11d060406b7405d1d02e810000a8008,
  0x740631d02e810004e9d01e0740f00509d020209c3a0318e818c080022a023017508e83]))) (.tip (readGen
  [0x4274e8e84] 11 139
  [0xe80ba3a080820601a0184e810104000640309d1d06040f601180ba3a08080ea02301747410101ac006,
  0x4202d1d01c8740f00600138]))) (.fork (.fork (.tip (readGen [0x3a8508e84] 15 145
  [0x2802ea11d06040857406c1d03601000128002])) (.tip (readGen [0x108e82] 15 144
  [0x309d0202044c20240e812009d1d0404085740781d03c0142740808095080d87406c1d024018000fc00a,
  0x680611d040415c00a00c2747418105680440308e82020a1c202f0e817808001e401a017474101027c034,
  0xe80d83a05402000b200]))) (.tip (readGen [0x3a8508e84] 11 139
  [0x84e8101040c0580308e82020804203c1d01e0740f006000f600d00c27408080ea01a0184e810101ac007,
  0x20817508e830289c009005d423a0c0827002601])))) (.fork (.fork (.fork (.tip (readGen
  [0x108e82] 9 136
  [0x485d0198740cc04000e601300c27408081b0026017474101025002802e8e820203f1d0360080008c008,
  0x340309d1d060415801300ba3a08082620260184e8101])) (.tip (readGen [0x3a8508e84] 10 137
  [0xb00611d040409a01080ba8474181420406802ea11d060408101300c27408080e00260184e810101b8012,
  0x7e740bf04010dc8405c1d02e0100037210184740c204010c1840741d03a010003040340308e820205b80,
  0x2a0180048c03f0309d1d060511400800c27474181045004202ea11d06050ff01400ba847418103fe101,
  0x1c00ba847418104d804c0308e8202099c202f0e817a080224708088740481d]))) (.tip (readGen
  [0x4274e8e84] 17 147
  [0x7406602000aa00b005d423a0c0828f080cc3a05a0200053809805d1d040408c00d00c274741810114005,
  0x1080cc]))) (.fork (.fork (.tip (readGen [0x4274e8e84] 7 133
  [0xa00ba3a08081780140184e810102d004c0309d02020494202d1d019808000c4014017474101008000b,
  0xa00c27474181042402802ea11d06040f800d00ba3a08081c601a0184e8e830206900680613a04040ce,
  0x1080a80200119])) (.tip (readGen [] 14 143
  [0x8474181011c00402ea11d060404100a00ba847418100f80640309d1d060403b00a00c27474181003800c,
  0x7474101046001c02ea11d06040eb01c00ba3a080813a01a0184e8e830204b00500611d040408700700ba,
  0x700309d1d0604159840543a02d0e81680c0027c01a01]))) (.tip (readGen [0x3a8508e84] 15 143
  [0x8474170747417001c0200012a10188e80bc3a0640300021c20310e818808000680220184e810100c400b,
  0x7405c1d02e01427408081e401c018474101025ce817e05d423a0c0a10a740a002ea11d060408584e8170,
  0x740781d03c01423a08082c6e80903a04802847410105680300309d1d0604146]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [] 9 135
  [0x210150040023c02601747410102d803402e8e820204c80980611d040406f740661d03301000048005])) (.tip
  (readGen [0xe8e82] 7 134 [0xd00c23a080821201a0184e810103f0002]))) (.tip (readGen []
  17 145 [0x3a0660184e8e8302053ba02e8e81740a11d040408c3a066017508e83020229d02d00ba847418100d8009,
  0x84e8e83020aa423a0b800e0080028e740b402ea11d06040f300fc080436e13a047211d047003806000db,
  0x3a06601]))) (.fork (.fork (.tip (readGen [0x108e82] 2 126
  [0x4202d008002a404c02e8e820202e00980613a040405200d00ba3a080809e0260184e81010030005])) (.tip
  (readGen [0xe8e82] 15 144
  [0x40415c840663a0390e81500c002b5080b47406602000a900680611d040408901600ba847418100fc006,
  0x1a017508e83020b2006805d1d]))) (.tip (readGen [0xe8e82] 10 136
  [0xb00a11d04040f501600c23a08081dae80cc3a05a020004d009805d423a0c080e001a017474101004c00c,
  0x4e8e820288a420220e811009d1d04041147405a1d02d01000449d01b0740d80509d020207fba0360e81,
  0x3a03c0e81e00a13a0404137740481d024014274080826ce80d83a06c028474101048e1017e740bf])))) (.fork
  (.fork (.fork (.tip (readGen [0x108e82] 16 144
  [0x8e8e829800204000444274094423a0ac0200025ba02d0e81380a13a04040448405a1d02d010000c800a,
  0x2a0e815009d1d04041498406c1d036013a3a08081420080184741010246101e0040011709d029908e82,
  0x3a0618184741014595d0120740f00508e82020b2c2])) (.tip (readGen [0x4274e8e84] 10 137
  [0x1300c274080816e0140184e81010269d0150740a8040008100d00ba3a08080e001a01747410101b800c,
  0x74080826602c017508e830208a3a02fce817e08021ff08090740441d022018003fc0280309d1d06040c1,
  0x740609d030410044d9d0190740f8040013600d00c2]))) (.tip (readGen [0xe8e82] 13 140
  [0x98740cc0508e82020233a02d0e81680a13a040403a00e80c23a0808058e80843a0420284741010054019,
  0x9805d423a0c0810ce80e43a0720284e81010210e818605d423a0c0a0d8e80b43a0720284741010125d01,
  0x84e8150847415074741500140200047001c02ea11d06040de00d00c2740808165080a87406c020004e00,
  0x40413d740609d030414274080a24ce80c83a0640284e8101049a13a050a11d0509d1d0508042080111c,
  0xa5009805d423a0c08281080903a04802747410104fe10182740c104e8e820289ec20320e819009d1d,
  0x3a08082b6e80c13a0608284e81014559d01fc740fe0509d02020ab4202e8e817408002a1080cc3a06602,
  0x1080a80200166740541d02a0142]))) (.fork (.fork (.tip (readGen [0x108e82] 11 138
  [0x740661d02d01427408081ed080b47405d1d02e818001d5d01a4740c6040006b00e80c2747418100a8008,
  0xe80c2747418104e8e81e005d1d040413801180c2747418104561018ce80c60400103])) (.tip (readGen
  [0xe8e82] 19 150 []))) (.tip (readGen [0x108e82] 15 144
  [0x90024018474101051a10178740bc04000f2840541d02a013a3a080810ae80d83a06c0284e81010128008,
  0xe80a83a06c02000b200b00613a3a0c082c60140184e8e83020ad00900613a3a0c082])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x4274e8e84] 2 125
  [0x210198740cc04e8e8202054c203300800170e8198040009e01a0184e8e83020064203300800028005])) (.tip
  (readGen [0x3a8508e84] 8 135
  [0x1300ba847418104680280309d1d060410d7405a1d02d0100034c003]))) (.tip (readGen [0x3a8508e84]
  16 145 [0x1300ba84741810285d0168740b40509d02020443a0330e81980a13a040404b7405a1d02d01000110005,
  0x700309d1d0604165]))) (.fork (.fork (.tip (readGen [0x3a8508e84] 14 143
  [0x7406c1d0360100058802802ea11d060411d8405a3a02d01000104003])) (.tip (readGen [0x4274e8e84]
  17 147 [0x84e8e8302079808205d423a0c0a1b6024017508e830206d809805d1d040408c01300c2747418100d8006,
  0x4202d1d019808002a802601]))) (.tip (readGen [0xe8e82] 6 132
  [0x8405a1d033010004440340309d020206580b005d423a0c0816002601847410102b0004])))) (.fork (.fork
  (.fork (.tip (readGen [0x4274e8e84] 13 141
  [0x747410101b004c0309d1d060404900d00c27474181011a10198740cc040003a01600c274741810054011,
  0x47005802e8e820206f4202a1d01b0080012b080a87405402000421d02fc0ba3a080a0d9080903a05002,
  0x60413f00400ba847418104f5d01207409004001267405f9d02fc14274080a238e80a03a0500284e8101,
  0x1600c27474181056dd017e740bf0401156740561d02b0100055805802ea11d])) (.tip (readGen [0xe8e82]
  14 142 [0xa8740ec0508e8202020ba02a0e81200a11d040403e01300c23a080805ae80d83a06c0284e81010038012,
  0x84eba02e0e8170080013a01a017508e8302047009805d423a0c0810ee80c13a0608284741014105d01,
  0x3a0808257080cc3a05a02000953a02a0e81500a13a040411d740721d03901423a08081d6e80bf3a05f82,
  0x680a13a0404159840663a0270e81500c002a202c017508e83020a1420390e81f809d1d040413e00d00ba,
  0x1d01e0740d80508e82020b13a02d0e81]))) (.tip (readGen [0x108e82] 3 128
  [0x340309d0202057009805d1d040405300d00c274080802c026017474101002c004]))) (.fork (.fork (.tip
  (readGen [0x4274e8e84] 13 141
  [0x20364202d0e816808000c1080b4740541d02d018001780340309d1d060403d01300c274741810054012,
  0x3a0c0818ae80b43a05a020004ac202b9d0174740cc060008401300c2747418101d2101387408404e8e82,
  0x7e740bf0509d020288e3a02e0e81100a13a040411c01300c2747418103c003402e8e820206f00680613a,
  0x20b080680613a3a0c082b7080d27406f1d0330180055806402ea11d060413d8406c3a03601000499d01,
  0x1a017508e83])) (.tip (readGen [0xe8e82] 15 144
  [0x3a0808112e80d80309d0202042ba02d0e81680a11d040404a00f80c23a080808601f01847410100d000b,
  0x6808002c7080cc7406602000ad4202f0e81780800290021017508e830207900880613a04040a000e80c2,
  0x3e0309d02020b54202d1d01]))) (.tip (readGen [0x3a8508e84] 14 143
  [0xe01a0184e8101016210168e80a83a0660300020c202a1d0138740cc060003e01600ba8474181003800b,
  0x680611d040415101300c2747418104f80340308e8202095420331d01c8740a806000eb01300c27408081,
  0x8404e3a02a0e81680c002c400e017508e83020ac80]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x108e82] 6 132
  [0x260184e8e8302088809805d1d04040cb8406c3a02a0e81500c0016001a0184e810102b0004])) (.tip
  (readGen [0x4274e8e84] 8 135
  [0x1600c27408082af080b474066020008d00500613a04040fd00d00ba3a08081ca02c0174741010088005]))) (.tip
  (readGen [0xe8e82] 10 136
  [0x9809d1d0404114740661d02d01423a08081eb080b4020009a01300c23a08080e401d017474101004c005,
  0x4202d0e81]))) (.fork (.fork (.tip (readGen [0x108e82] 13 142
  [0x340309d1d060411c8405d1d02e810001b0002])) (.tip (readGen [0x4274e8e84] 15 145
  [0xd00c27408082b401a01747410100fc002]))) (.tip (readGen [0xe8e82] 18 148
  [0x2e8e82028ba007005d1d0404174840723a039010005c404c02ea11d060416e840541d02a010005b4005, 0x3f]))))
  (.fork (.fork (.fork (.tip (readGen [] 9 135
  [0x404099840543a02d0e81680c0010403801847410101bce81820402025080f07406c1d0320180004800e,
  0x60410500400c2747418103f801002ea11d06040c000400ba847418102fc07002e8e820205b002005d1d,
  0x1600c2747418104d401002ea11d06041228405f810088f420280080047805802ea11d])) (.tip (readGen
  [0xe8e82] 13 142 [0x1d0168740b4040011c00e80ba847418101b0002]))) (.tip (readGen
  [0x4274e8e84] 12 139
  [0x40411b01300ba3a08081bb080c67405d020005d420348e81a409d1d040404000e80c2747418100f000b,
  0x84e810104e610168740cc0400125740661d0330142740808248740c10309d020288dba03f0e81a80a13a,
  0xe80c63a06302000a7809805d423a0c08278e80b43a05a02]))) (.fork (.tip (readGen [0x108e82] 11
  138 [0x90740c8040006b01300ba3a08080ba0140184e8e830201500500613a3a0c0805001a0174741010098017,
  0x84e8e8302061c20331d016808000f5080b47405a020003a80680613a0404073740609d030410041add01,
  0x4050f6740641d03201427408081ec01a0184e810103bc04c0309d0202073ba0330e819808001be02c01,
  0x331d0198080023e0140184e8e830208aba0360e81b008002060380184e8e83020803a0310e81880a13a,
  0xd00c2747418104e8e819205d1d040513800d00c2747418104d004c0309d020209742])) (.tip (readGen []
  7 133 [0x1080f0020010c00a00c23a080817801a01747410102d0003]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x108e82] 1 124
  [0x21019804000a201a01747410100240340309d0202003c202d00800018004])) (.tip (readGen
  [0x3a8508e84] 10 137
  [0x3c0e81e0080018202c018474101026807002ea11d060408101600c27408080f60260184e810101c0010,
  0x3a0c0a1fe024017508e830207fc203c1d01b0740a806000f5840541d02a010003700340308e820206142,
  0x6f080bf3a05f8200891c20221d0150740a0060012300400c2747418104500580308e8202080808205d42,
  0x20817508e830289b809005d423a0c082]))) (.tip (readGen [0x4274e8e84] 16 147
  [0xa00c27408082e001d0174741010220002]))) (.fork (.fork (.tip (readGen [0x3a8508e84] 18 149
  [0x1d0150740a804000f400a00ba847418102a0002])) (.tip (readGen [] 17 147
  [0x84060ba02f4e817e0c0228f080e0740541d0220180051c0340309d1d06040a700d00ba84741810114005,
  0x340309d1d0604154]))) (.tip (readGen [0x3a8508e84] 14 143
  [0x84741010291d0198740cc0400047840608100820c20351d01b0740fc060004100d00ba847418100ec00b,
  0x847418105640580309d1d060413e01600ba847418104740340309d0202078ba0360e81b008001d601a01,
  0x1d0150740d8040016200a00ba])))) (.fork (.fork (.fork (.tip (readGen [0xe8e82] 12 140
  [0x2ea11d060406a01600ba8474181016405202ea11d060404000e80c23a080807801d0184e8101009c011,
  0x740611d04040ea01180ba8474181038002e0308e8202062008c0613a04040ba840663a0330100020c03a,
  0x3a080827801d01747410104edd01687409c04001248406c3a02a0e81200c0023602c017508e830208200,
  0x3a02e8e82020b000980613a040414f01600ba])) (.tip (readGen [0x4274e8e84] 13 141
  [0x840633a02e8e81680c00109080ba3a05d02747410101b00340309d1d060404900d00c274741810054008,
  0x23017508e830209f807405d423a0c0827b080ba3a05d02000933a02d0e81680a13a040411c]))) (.tip
  (readGen [0x4274e8e84] 17 147
  [0x309d020206cc202fdd017e080214d080b87405c020005300b00613a3a0c0806c01a01747410100cc00c,
  0x8474181451c03802ea11d060414701600c2747418103cc04202ea11d06050db01400ba8474181036c04c,
  0x140184e810105ae10138e809c040015400fc0ba]))) (.fork (.fork (.tip (readGen [0x4274e8e84] 12
  139 [0xb3080cc3a066027474101016403a02e8e820202b4202e8e812c09d1d04040407405d1d02e8100009c012,
  0x5d3a0210e81380a13a0404083840661d036013a3a08080d5080ba7405d02000349d030c0ba3a080a0,
  0x7c05d1d0405104840661d02f013a3a0808208740a80309d02020814202d0e815009d1d04040e07405a01,
  0x209c80680613a3a0c0825e0230184e8e8302093ba0390e81c80a13a04041247405d1d02e8100044ce81,
  0x1d0198740e40509d02])) (.tip (readGen [] 17 147 [0x8406c1d02a0100051c001]))) (.tip
  (readGen [0x108e82] 9 136
  [0x1c00ba3a08081fd080cc7405a020007300e005d1d040408000400ba3a08080fc02c0184741010048005])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [0x3a8508e84] 14 143
  [0x740a8020016201180c27408081e20230184741010290003])) (.tip (readGen [0xe8e82] 12 140
  [0x40414f8405a1d02d0100049210150e80cc3a04e030008d805005d423a0c080b202301847410100f0005,
  0x8c0613a]))) (.tip (readGen [0x4274e8e84] 14 143
  [0x2e8e8202043806805d1d040407600d00c2747418101040340309d1d060403e740661d0330100003800c,
  0x2ea11d060413e8404e3a0270100047405202e8e820207880980613a3a0c081d60290184e8101029004c,
  0xd00c27408082a601a0184e8101054404c]))) (.fork (.fork (.tip (readGen [0x108e82] 12 138
  [0x56005808000598405a010002b4274088423a0883a3a0ac00b01000080e80c63a0630284e810100f001c,
  0x740808188740f00309d1d0604083847413400d010001aa13a04fe11d04fc100416613a04e211d04e1d1d,
  0x509d02020753a0318e818c0a13a04040e8847414c0130100038210168740b404000dd740661d0330142,
  0x44e13a041211d0471d1d04d004c08001043a0608184e8e83028811d03800c274741810409d01a4740d2,
  0x4490e81c00613a3a0c08248740f00309d1d060411b8405a1d02d013a3a080822d080ba3a063027474101,
  0x3a0808276740d80309d1d0604139740660184e8101049e10138740cc04e8e82020929d03040c27474181,
  0x3a066018474101058210168740b404e8e82020a79d02fc0c23a080a278740b80308e820209e1d03300c2])) (.tip
  (readGen [0xe8e82] 14 142
  [0x74080823a01a017508e830204380b00611d0404042740541d02a01423a080808201a01847410100b400a,
  0x3c0e81e00a11d040416201600ba3a08082bb080d83a06c02000a980b005d1d0404144740481d0240142,
  0xe80a83a05402000b4ba]))) (.tip (readGen [0x3a8508e84] 12 139
  [0xd4e80f03a0780284e810101640460309d020202b3a0360e81b00a13a04040408405d3a02e810000f0011,
  0x77420318e818c08001d001d017508e830205d3a0330e81980a11d04040837405a1d02d01427408080,
  0x3a0808236023017508e8302089ba0360e81b00a13a0404104740541d02a01423a0808205080ba3a05d02,
  0x7508e83020a7ba0270e81980a11d04041398405d1d02b810004bdd0174740c604001277406c1d0360142,
  0x1d01])))) (.fork (.fork (.fork (.tip (readGen [0x3a8508e84] 17 147
  [0x3a08081b20260184e81010232101c8e80e40400045840543a0360e81e00c0006c01a0184e810100cc00b,
  0x60514701400c27474181051dd01e0740f004000f3010c0c27474181436c0580309d1d06040db01300c2,
  0x1401847410105ac0420309d1d])) (.tip (readGen [0x4274e8e84] 10 137
  [0xea0260184e810103080280309d020204d005005d1d040407b00a00ba3a08080e201a01747410101c000c,
  0x360e81e00c0026c02c017508e830208a3a0240e812008001fe01f8184e8e830287a80400613a3a0c081,
  0xe80bf3a05f820089bc202a1d01407408806001378406c3a]))) (.tip (readGen [0xe8e82] 10 138
  [0x280308e820209180b00613a04040ff01300c23a080818202c0184e81010204004]))) (.fork (.fork (.tip
  (readGen [0x108e82] 12 140
  [0x46c03a0309d02020754202d1d0150740b406000598405d3a0330e818c0c000800230184e810100f0008,
  0x680613a3a0c0827202601747410104940340309d1d060412400d00c27474181])) (.tip (readGen [] 21
  153 []))) (.tip (readGen [0x3a8508e84] 11 139
  [0x1180c23a08082740230184e810101ac002])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x3a8508e84] 4 129 [0x26018474101031c0340309d0202055ba02d0080005c003])) (.tip
  (readGen [] 9 137 [0x1300ba3a080816a01a018474101008c002]))) (.tip (readGen
  [0x108e82] 20 152 [0x1401847410105d4001]))) (.fork (.fork (.tip (readGen [0xe8e82] 2 126
  [0x680613a040405c00d00c23a08080a40260184e8101013e10168040009c01a0184741010030005])) (.tip
  (readGen [0xe8e82] 17 146 [0x1a01747410105c8001]))) (.tip (readGen [0xe8e82] 9 136
  [0x680611d04040d8740661d027010002d40340309d020204a00b00613a040407e01600ba8474181008c007,
  0x1a0184e810104c40340308e820209080])))) (.fork (.fork (.fork (.tip (readGen [0x3a8508e84] 15
  143 [0x4402ea11d060416a7405a1d0330100022610188e80c404000348405e1d031010000b8004])) (.tip
  (readGen [] 16 145
  [0x2825ba02e0e81b00a11d040404b01300ba8474181012000402ea11d060404401300ba847418100d4012,
  0x309d1d06040a301f00c274741810285d01820611d0405088740641d03601423a0808110e80bf0308e82,
  0x8af420271d0190740e4060015e00a00c274741810526101687409c040014500d00ba8474181038804c,
  0x3a080a2e1080f03a07002747410105c210184e80c23a06203008b2c203a1d01a0740f806001657406081,
  0x840631d033413a]))) (.tip (readGen [0x3a8508e84] 6 131
  [0x2058420361d0198740cc06000ac00d00ba84741810185d0198740cc040001d00a00c27474181006c009,
  0x309d1d060410a8405a1d0330100042003402ea11d06040fb00a00c2747418103e5d0120740a80509d02, 0x58])))
  (.fork (.fork (.tip (readGen [0x108e82] 10 136
  [0xe3080cc740781d039018001c210150e80b43a05a030003700680613a3a0c0804802c018474101004c021,
  0x7407c1d03e018001ee10198740cc040007900a00c27408080e4e80c10201071840783a0380e81e00c000,
  0x380613a3a0c08135080be3a05f027474101420610160740b004e8e8202040ba0304e818208020f7080f0,
  0x371d017c740be0509d0202860ba02c0e81600a13a04040c101600ba3a080817002c0184e8e830205b80,
  0xff080b83a07c02747410103fdd01200613a04040f5740609d030414274080a1b8e80c83a0640284e8101,
  0x8474101045004c0309d1d060411200fc0c2747418144040380309d1d06041018405f9d031013a3a080a1,
  0x3a080826ce80c23a0618284e8101448dd01a00613a04041237405f9d02fc1423a080a228e80883a04402,
  0x840609d031c13a3a080a26f080c83a06402747410104dce817a05d1d0405136840481d024013a])) (.tip
  (readGen [0xe8e82] 19 150 [0x6805d1d040416f8405a1d03301000368002]))) (.tip (readGen
  [0x3a8508e84] 11 137
  [0x7508e830202eba0318e818c0a11d040402a7405d1d02e81423a0808050e80ba3a05d0284741010094014,
  0x3181427408080eb080c6740631d02d018001cdd0168740b40509d0202035807405d423a0c080be01d01,
  0x4000ef7406c0184e8101037e10174740c604000d5740660184e810101f1d01980613a040407a7405d1d,
  0x2ae80d23a0630284e8101040e13a050404104010f684e8154847417c747416401b020003da1018ce80c6,
  0x3a06302847410104ea1018ce80c63a05a03000973a0378e81740a13a040411f7405d1d02e81423a08082,
  0xe80ba]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x3a8508e84] 7 133
  [0x740541d02d0180034804c0308e820206700500613a04040bc00a00c23a0808168026018474101024800b,
  0x84e8e830208600b005d423a0c081f800801847410103e80280309d1d06040f800d00c27408081c7080b4,
  0x7e0613a3a0c0a21801001])) (.tip (readGen [0x4274e8e84] 15 145
  [0x1300ba3a08082c801a0184e8101058e10198e80cc040008500d00c274741810128004]))) (.tip (readGen
  [0xe8e82] 15 144 [0x1180c274080813e0230184741010224002]))) (.fork (.fork (.tip (readGen
  [0x4274e8e84] 12 139
  [0x74741014164e81f005d1d04040593a07e01747410101000460309d1d060403c740631d031810000a4010,
  0x411d0150740a80509d020208100740613a3a0c081d402601747410103740460309d1d06040c43a06081,
  0x73080b4740661d03601800495d0168740b40509d02020923a0390e81f80a13a040411b3a078017474101,
  0x740661d0330100053c04c02ea11d060413c740541d02a01427408082])) (.tip (readGen [] 15 143
  [0xa300880613a3a0c081400230184e8e830204f807c05d423a0c08086e80cc3a05a02847410100fc005,
  0x1080c47406202]))) (.tip (readGen [0x108e82] 13 140
  [0x21213a04d211d04d1d1d04d0034080006c740661d02d0142740808092e80e43a0720284e8101005400d,
  0x60411c840663a0318e818c0c001bc0260184e8e830204e4202e8e8174080010d080ae3a063027474101,
  0x3a08082ace80ba3a06902847410104fce81500611d040413d8405a1d02d013a3a080824c740900309d1d,
  0x3a0318e81740a13a040415b840511d028813a])))) (.fork (.fork (.fork (.tip (readGen
  [0x3a8508e84] 14 143
  [0x20524202fce817e0802083080b87405a1d02b01800105d0198740cc040003e01300ba8474181003800b,
  0x20ac80500613a3a0c0827c014017508e830208e80980613a04040f17405a1d02d010003ac04c0308e82,
  0x3a0360e815008002c402c017508e83])) (.tip (readGen [] 14 143
  [0x2ea11d06040eb01600ba3a080813a01a018474101021c00402ea11d060404101300ba847418100f8007,
  0xb00613a3a0c082b3080a87405a1d02d018004f8034]))) (.tip (readGen [0x108e82] 9 136
  [0x580309d020205f80b005d1d040407e840663a02d0100008c003]))) (.fork (.tip (readGen
  [0x4274e8e84] 9 135
  [0x74741810489d0168740b404000fe840663a02d0100020210198e80cc040007e00700ba84741810048005,
  0x1300c2])) (.tip (readGen [0xe8e82] 9 136
  [0x4c0308e820209100680613a04040fe01300c23a080818001a0184e81010200004])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0xe8e82] 1 124
  [0x210198040009a0260184e8101002404c0308e8202003c202d00800010004])) (.tip (readGen [0x108e82]
  12 140 [0x309d1d060410200e80c27408081d4e80d83a06c020002cba0330e819808000800230184e810100f0009,
  0x680613a3a0c0827202601747410104940340309d1d0604124840661d03301000410034]))) (.tip (readGen
  [0xe8e82] 13 142
  [0x1180c2740808108029017508e8302036008c0613a040405e00d00c23a080807a026018474101005400a,
  0x1d0184e8101055a101820402239080d4740541d03f0180047003a0308e820206280740613a04040bb]))) (.fork
  (.fork (.tip (readGen [0x3a8508e84] 16 145
  [0x20443a0240e81500a13a040404b8405a1d02d0100012210198e80cc04000448405a1d02d010000d4008,
  0x80184e8e83020b2806805d423a0c0814202c0184e8101022dd0198740cc0509d02])) (.tip (readGen [] 16
  145 [0x84741010220e81500611d040404b01300ba8474181012004c02ea11d060404401300ba847418100d400c,
  0xcb080fc7405c1d02d018005940280309d1d06041498405a1d033010005140340309d1d06040a13a06c01,
  0x8405f9d030413a3a080a2e1080b83a06402747410105c1d017e04022]))) (.tip (readGen [0xe8e82] 12
  140 [0x8474181041003d02ea11d06040e07405d1d02e8100020c04302ea11d060406a00d00ba84741810164006,
  0x4202e9d0198740c6060013900e80ba])))) (.fork (.fork (.fork (.tip (readGen [0x108e82] 10 138
  [0x280309d020209180b005d1d04040ff01300c274080818202c0174741010204004])) (.tip (readGen
  [0x3a8508e84] 11 139
  [0x84e8101040c04c0308e8202080420361d0198740cc06000f600e80c27408080ea01d0184e810101ac006,
  0xb005d423a0c0827002301]))) (.tip (readGen [0x4274e8e84] 17 147
  [0x2fc100429e10170e80b804000a7840609d0304100429a10190740c804000a601600c2747418100d800b,
  0x40015400dc0ba8474181451c0700309d1d06040f3010c0ba8474181436c05802ea11d06040db8405fba,
  0x8405fba02fc100455210170e80b8]))) (.fork (.fork (.tip (readGen [0xe8e82] 9 134
  [0x309d0202040009805d423a0c080de01a0184e8101019a1016804000c9080f03a06c0274741010048011,
  0x3a080a17e740e00308e820205fc202d0e8198080016d080cc3a066020004cc203300ba3a0808104e8090,
  0x40411e3a054018474101041403a0308e82020761d03040c23a080a180740e00308e82020601d03040c2,
  0xe81820611d04051223a064018474101048a1015005d1d])) (.tip (readGen [0xe8e82] 16 146
  [0x4202a0e81b008002e00260174741010594002]))) (.tip (readGen [0x108e82] 8 134
  [0x7474101024c05802e8e820203e80680611d0404039840663a0390e81e00c00044038018474101004400b,
  0x747410104c1d0120740a804000e58405a3a033010003900280309d020205f420331d0198080017a02c01,
  0xe00613a3a0c082ae01401]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 11 137
  [0x84e8e830205cba0330e81980a11d04040757405a1d02d01423a08080d7080cc3a06602747410100a8009,
  0x70740a00309d1d060413800d00ba847418104b8e815005d1d04041157405a1d02d01423a080820601a01,
  0xe817e0613a3a0c0a2])) (.tip (readGen [0x4274e8e84] 13 141
  [0x7474101015c0340309d1d060404900d00c2747418100f610168740cc040003a01900c274741810054016,
  0x2561018ce80d23a066030004200680613a3a0c080e87409002e8e8202036420331d019808000c001a01,
  0x70740a80509d020208e00680613a3a0c081e00260184e8e830206280b00613a040409c840661d02d0100,
  0x2e8e82020a0006805d423a0c0827e0260184e810104a5d0168740b404001267405f8184e81014471d01,
  0x420319d0174740b4060015601300c27408082aa0260184e8101052804c]))) (.tip (readGen
  [0x4274e8e84] 9 135
  [0x40406f00d00ba3a08080db080d83a078027474101008c04102ea11d060501201200ba84741810048016,
  0x204cc202d0e81680800128014017508e8302041420241d01e0740f0060008074048010003f005005d1d,
  0x400c2747418103000280309d1d06040bf01600c274080816ce80a83a0540284e810102d40100309d02,
  0x2ea11d060411e00d00c274741810415d0184740c204010fe740681d034010003f80340309d1d06040d8,
  0x210198e809c3a048030009a80680613a040413200a00c274741810488058]))) (.fork (.fork (.tip
  (readGen [0x4274e8e84] 4 129
  [0x1300c274080821d080b43a05a020002a006805d1d040402f01300c27474181005c004])) (.tip (readGen
  [0xe8e82] 15 144 [0xd00ba3a080828c0260184741010224002]))) (.tip (readGen [0x3a8508e84] 9
  137 [0x980611d040415800d00c27408081cc01401847410102d4003])))) (.fork (.fork (.fork (.tip
  (readGen [0x108e82] 18 148
  [0x8405f9d02fc13a3a080a151080b83a05c02747410102a210182e80c1040108a840643a03201000228010,
  0x5b00420309d1d060514e01400c274741810539d017a740bf0509d020287a3a02a0e81700a13a04040f4,
  0x45c40480309d1d0604171840783a03c010005b80700309d1d060416d00fc0c23a080a2d801c018474101,
  0x3f0308e82028ba00700611d040417401040c27474181])) (.tip (readGen [0xe8e82] 11 138
  [0x308e8202039808205d423a0c0a0d602a017508e830203580680613a040405d740661d0330100009401a,
  0x84e810102e401c02ea11d060407c00d00ba847418101e804102ea11d060507501800ba847418101d4058,
  0x360e81700a11d04040f600d00ba8474181037e10182740c204010c38407c3a02a0e81a00c0018602601,
  0x60510300e00ba8474181040e10178740bd04011008405c3a02a0e81200c00200740bc0308e820287b3a,
  0x209c3a0330e8198080026802c01847410104b803402ea11d060411f7405a1d02d0100045403f02ea11d,
  0x210150740a8040013a740611d030c14274080a270e80d00309d02]))) (.tip (readGen [0xe8e82] 9 136
  [0x6808002b002c01847410102fe101b0e80b43a066030005a80b00613a040407e00d00ba8474181008c005,
  0x3a0330e81]))) (.fork (.fork (.tip (readGen [0x3a8508e84] 12 139
  [0xd40260184e81010375d01c8740cc0509d020202cba0348e81740a13a04040408405d3a02e810000f000a,
  0x209c809805d423a0c0824ae80cc3a0660284741010491d01e0740f00508e820208dc202e8e817408001,
  0x1300c2747418104f1d0168740b40508e82])) (.tip (readGen [] 20 151
  [0x740661d02d010005d4001]))) (.tip (readGen [0x3a8508e84] 18 149
  [0x1300c23a08082da02081847410145380480308e82020a7420271d013808001e80320184e81010228006,
  0x980613a040416e])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x4274e8e84] 4
  129 [0xd00c274080821c02601747410100bc002])) (.tip (readGen [] 8 135
  [0x980613a3a0c08234740d8020010d01300ba3a080819a0260184741010084004]))) (.tip (readGen
  [0x108e82] 17 146
  [0x4e8e8202053c20331d0174740d2060008c7405a1d02d014274080808ae80cc3a0660284e810100d800a,
  0x8474101051dd0198740cc0509d02020799d03040c23a080a1b6e80e43a076028474101036e10168740b4,
  0x1080b43a05a0274741010550e817e0611d04051473a05001]))) (.fork (.fork (.tip (readGen
  [0x108e82] 17 148 [0x3402e8e82020aa00200611d040414700d00ba3a080814e01a0184e81010114004])) (.tip
  (readGen [0xe8e82] 15 144
  [0x6040f201300c274080813ee80d80309d0202042ba02d0e81680a11d040404a01600ba847418100fc009,
  0x840663a02d0e81500c002c7080cc7406602000ad420310e8178080029801e017474101050c04402ea11d]))) (.tip
  (readGen [0x4274e8e84] 7 133
  [0x8474181042c0580309d1d0604109740781d036010003f210168740b4040006201300c274741810070005,
  0x1600ba])))) (.fork (.fork (.fork (.tip (readGen [0x108e82] 16 146
  [0x308e82020af00980611d04041453a0608100844420391d0138740c806000888406c1d0360100012c005, 0x1c]))
  (.tip (readGen [] 15 143
  [0x4128e819005d423a0c08094e80b43a05a02847410100fc04402ea11d060402e3a06401847410100ac015,
  0x7508e83020449d02f80c274741814214e81600613a3a0c0810a740900308e820203b9d03040ba8474181,
  0x51a10170740b00400143840621d02f010004b5d0178740bc0508e82020791d03200c23a080811e02c01,
  0xc7080b47406c1d03301800572101387409c04e8e82020ad420320e819009d1d0404148840581d02c0100,
  0x880613a3a0c082d0e80a83a06c0284741010590e818205d1d0405163840781d038013a3a08082]))) (.tip
  (readGen [0x108e82] 5 130 [0x8c0613a3a0c08193080cc0200030840631d03181000064003]))) (.fork
  (.fork (.tip (readGen [0x108e82] 12 140
  [0x1300c27474181046dd0168740b40400059840631d03181000100003])) (.tip (readGen [0xe8e82] 18
  148 [0x7508e83020b74202d0e816808002da03201747410105b210182740bf040114e840641d02e01000538006,
  0x420391d01c808002e201a01]))) (.tip (readGen [0x3a8508e84] 15 145
  [0x1300c23a08082c601a018474101054804c02ea11d060408500d00c27408080ee0260184e810100fc005])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [] 7 133
  [0x16e80d802000f801300ba3a080819c01a0184e8e830203100680611d040401f01300ba84741810070006,
  0x8406c3a0330e81980c002])) (.tip (readGen [0xe8e82] 13 142
  [0xe80c27408081080230184741010124002]))) (.tip (readGen [0xe8e82] 15 142
  [0x7474158012014274080810ae8e82200080284741010128e81780611d04040433a05e01847410100d000c,
  0x7508e8302079420311d0184740c2060009700f80ba3a0808120740cc0308e820204480820613a0405085,
  0x4d001c080016384e8164847414c747414c0190200056a13a04f211d04f1d1d04f003c08001483a06401,
  0x213a047211d04d1d1d]))) (.fork (.fork (.tip (readGen [0x108e82] 12 140
  [0x4040ba01180c27474181020e10174740ba040006a010c0ba3a08080d3080a8740661d03301800164009,
  0xe80c2747418104e40460309d1d0604102010c0c27408081dd080c33a05e8200070007a05d1d])) (.tip
  (readGen [0x3a8508e84] 14 143
  [0x40408701300c27408080ed080b47405a0200020c20331d01b0740b4060003e00d00ba8474181003800d,
  0x20a880500613a3a0c0827c038017508e830208ec202a1d015008001d6026017508e830204b00680613a,
  0x210168e809c3a04803000b1006805d423a0c082b2026018474101054c04c0308e82]))) (.tip (readGen []
  18 149 [0x2601747410105c4001])))) (.fork (.fork (.fork (.tip (readGen [0x4274e8e84] 15
  145 [0x84e810105480440309d02020a64202d1d0198740a8060008500a00ba3a08080ee02201747410100ac007,
  0xb00613a040416300a00c27408082b401a01])) (.tip (readGen [] 13 141
  [0x8474181412406002ea11d060404900a00ba847418101180580309d1d060403a00400ba84741810054015,
  0xb00611d040408600b80c274741810211d017e740bf0508e82028363a02b0e81580a11d040406c01040ba,
  0x70740b804e8e820208e008c0611d040410701300c23a08081bc01f817474101427003802e8e820204e00,
  0x840543a0330e81980c0027f0809c3a04e020009e80380613a3a0c0824d080bf3a05f8274741014472101,
  0x6805d1d040416601c00ba8474181056c0040309d1d0604156]))) (.tip (readGen [0x4274e8e84] 14 143
  [0x84e8101029210198740cc040009601c00c2747418101040340309d1d060403e8405a1d03301000038009,
  0x210138e809c040015901300ba847418104fa101c8e80e4040011d00b80ba3a08081e201701]))) (.fork (.tip
  (readGen [0x108e82] 11 138
  [0x309d0202039c202d0e819808000d601d01747410101740460309d1d060402a01180c2747418100a0010,
  0x4050f6740701d03801427408081ec02301747410102e61018ce80ba040007c740631d031810001d4046,
  0x1180c274080825d080c63a05d020008f808c0613a3a0c0822ae80c63a0630200081ba0304e81820a13a,
  0x1300c2747418104e8e818605d1d0405138])) (.tip (readGen [0x4274e8e84] 7 133
  [0x847418104300340309d1d0604109840661d033010003f002802ea11d06040f800d00c274741810348006,
  0x210168740b4040011900400ba]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x3a8508e84] 2 125
  [0x2d0142740808153080cc020005200d00ba8474181013e10198e80cc3a06603000064203300800020005,
  0x7405a1d])) (.tip (readGen [0x108e82] 14 142
  [0x50e80f03a06c0300043ba02d0e81080a13a0404041740541d036014274080807c02c0184e810100b4011,
  0x3b080b83a05c0274741010475d01b0740a80509d0202075802005d1d04040a2840541d0360100023a101,
  0x20ac80200613a3a0c082a7080d83a05402000a13a0360e81500a11d040413e8405f9d02fc13a3a080a2,
  0x3a08082cee80c20309d02028b13a03400c27408082c5080c13a05f827474101456610190740b804e8e82,
  0x1600ba]))) (.tip (readGen [0x108e82] 15 144 [0x1300ba3a080813e0260184e81010224002])))
  (.fork (.fork (.tip (readGen [0x3a8508e84] 15 145
  [0x3a0808298026017508e8302042c20241d0150740a8060004a00400c274080807e0220184e810100ac006,
  0x980611d040415201100c2])) (.tip (readGen [] 18 149 []))) (.tip (readGen [0xe8e82]
  5 130 [0x3a0330080043dd018c740c604000c901180ba84741810064003])))) (.fork (.fork (.fork (.tip
  (readGen [0x4274e8e84] 13 141
  [0x2036420331d01b0740cc060005e00100c2747418101240410309d1d060501501200c274741810054018,
  0x68740b404000bb740661d03301000256101a4e80fc3a07503000421d02fc0ba3a080a0d8740a002e8e82,
  0x3a066020008b80680613a3a0c081e00260184e8e8302074809805d1d04040de01900c274741810315d01,
  0x44f402c02ea11d060413d7405f81008934202a1d0170740900600126740541d0360142740808239080cc,
  0x84e8e83020adba02fce817e08022ad080a2740501d0298180055805802ea11d060413f00fc0ba8474181,
  0xb005d423a0c082c202601])) (.tip (readGen [0x3a8508e84] 13 141
  [0x330100012610168e80b404000468405a3a02d010000f404c02ea11d060403a8406c3a0360100005401f,
  0x5008000e8e80bd0309d02028361d02a00c27408080d8026017508e830202f00680613a0404057840663a,
  0x4000c500d00ba847418102ec04c02ea11d060409501300c274080810c035017508e83020424202a1d01,
  0x208e009805d423a0c0822f080b47405a0200078420331d019808001d202c0184e8101037a101b0e80d8,
  0x747418104f404c0308e8202094802005d423a0c0824ce80bf3a05f8284741014471d0110740b80508e82,
  0x8474181455802002ea11d060415601300c23a08082aa01d01847410105400340309d1d060413f00100c2,
  0x260184e8e83020b0c20391d01e0740b4060015b00fc0ba]))) (.tip (readGen [0x4274e8e84] 18 149
  [0x7408082e202601747410105b80280309d02020b680e00613a3a0c081e9080f07406c1d036018002a0005,
  0x700c2]))) (.fork (.fork (.tip (readGen [0x4274e8e84] 11 137
  [0x8405d1d02e813a3a08080eb080c63a0630200032c20318e818c08000bb080cc3a066027474101016c012,
  0x240e81200a13a04040c38405d1d02e810002e610168740b404e8e820203e4202e8e817409d1d040407a,
  0x400e81820613a3a0c0a1ec740f80309d1d06040f68405a1d02d013a3a08081be0230184e8e830206aba,
  0x387409c04e8e820208fba0360e81b00a13a04041158405d1d02e813a3a0808206e80f03a0780284e8101,
  0x211d0504041040113884e815884741607474158018020004e2101])) (.tip (readGen [0x4274e8e84] 15
  143 [0x3a054010004f80700613a040409784e811000401000214e81e00613a3a0c0809402201747410100c400d,
  0x200613a040415a7405c1d02e014274080829000c017508e83020a31d02e00ba3a08081e4e80d002000a0,
  0x7405e1d02f010005aa10178e80c40400168740780184e8101058dd01]))) (.tip (readGen [0x3a8508e84]
  12 139 [0x40405901180c27408080ace80c10309d02028203a0398e81a40a13a04040408405d3a02e810000f001c,
  0x2d01000311d0150740a80508e8202041ba03300c27408080d4e80c20309d020282cba0310e81f80a13a,
  0x40a10144e80ae3a05a03000754202e9d017408001d0e80b40309d020207000b00613a04040dd8405a3a,
  0x36026017508e830208b3a03f0e81c80a13a04041047405f9d02fc1423a080a204e80b83a05c028474101,
  0x1900ba84741810495d0120740900508e82020923a0304e81820a11d040511b7406a1d03501423a08082,
  0x4f003a0309d1d060413b3a05f81847410144e5d0120740b80508e820209cc202d1d0174740c60600127,
  0xe80c27474181058004c02ea11d060414f01c00c27474181]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x3a8508e84] 5 131 [0x1300c23a080821e01a0184e810100c0002])) (.tip
  (readGen [0x4274e8e84] 14 143
  [0x309d020204e806805d1d040408700400c2747418101040580309d1d060403e740541d02a01000038010,
  0x2a1d0150080023a0260184e8101046004c02e8e820207880500613a3a0c081d60260184e81010290058,
  0x840663a03f0100056404c0309d02020a880680613a040414b00d00ba3a0808282014017508e830209f42,
  0x4c0309d1d0604162]))) (.tip (readGen [0xe8e82] 16 144
  [0x7508e8302025ba02e8e81440a11d0404048740661d03301423a0808088e80ba3a05102847410100d400a,
  0x2050805005d1d040409101600ba8474181022ce81b005d423a0c08110740bf02ea11d060504b3a05001,
  0x1080903a0480274741010595d0168740b40509d02]))) (.fork (.fork (.tip (readGen [0x108e82] 14
  142 [0x509d0202020ba0270e81380a13a040403e8405a1d02d013a3a0808077080d83a06c027474101003801f,
  0x3a05a020003b3a0330e81980a13a040404700a00c2740808084e80c53a0610284e81014105d0188740f4,
  0x3a0c0a13a0100184e8e830204ec202a0e815009d1d04040968405a1d02d0100023a101b0040010f080cc,
  0x82740c10509d0202875ba0350e81a80a13a04040eb01180c27474181029005802e8e820204f007e0613a,
  0x40413e00d00c23a0808257080d83a048027474101047404c0309d1d0604118740631d031810003c5d01,
  0x8474101051210198740e40400142840661d02d01000505d0182740c20508e820289f3a0320e81a00a11d,
  0x3040c274080a2c4e80903a0640284e8101058a10108740cc04e8e82020ac80500613a3a0c082a202c01,
  0x140184e8e83020b49d])) (.tip (readGen [0xe8e82] 9 136
  [0x4401a0184e810103f80640308e820206000b00611d04040bf00d00c27408081000260174741010048006,
  0x1900c23a08082]))) (.tip (readGen [0x3a8508e84] 9 135
  [0x2041005005d423a0c080fce80903a0540284e8101008c03f0309d1d060501200e00c27474181004800a,
  0x98e80cc04000d8840541d036010002fdd01b0740d80508e820205a809805d423a0c081280320184e8e83,
  0x840661d02d01000486101])))) (.fork (.fork (.fork (.tip (readGen [0x108e82] 9 134
  [0x26402802e8e8202033420330e8198080007109d025108e82b00800046e80f03a048028474101004800a,
  0x740808244e80d83a0540284e810104140340309d02020763a0330e81680a13a04040d801c00c27474181,
  0x3a02fce81820a13a04051227405c1d0320142])) (.tip (readGen [0x4274e8e84] 11 139
  [0x1d0184e810104ea10168e80b43a054030009c00500613a3a0c081ec01d01747410101ac004]))) (.tip
  (readGen [0xe8e82] 11 138
  [0x2ea11d06040df01300c2740808172014017508e830203e009805d423a0c080ea01a0184e8101017400b,
  0x209c006805d423a0c0823ee80b43a05a020008a809805d423a0c08206e80d83a06c02847410103d8034,
  0xe80c13a0608284e810144e1d01c0740e00509d02]))) (.fork (.tip (readGen [0x108e82] 16 146
  [0x309d1d060417001300c23a08082ca01a018474101057a10198740cc0400088840661d0330100012c005, 0x28]))
  (.tip (readGen [0x3a8508e84] 13 141
  [0x28363a0320e81b00a13a040406c8404e3a0270100012610198e80cc040004600d00ba847418100e8011,
  0x40411c00d00c27408081bc02c01847410102700340309d0202043007405d423a0c08108e80c10309d02,
  0xa0026018474101052804c0309d02020a000b00613a3a0c0827a02c017508e83020933a03c0e81e00a11d,
  0x840543a02a0100056c07002ea11d060415601180c23a08082])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [] 8 133
  [0x3a05a030001c80740611d04040373a066018474101008a101f8e80cc3a0780300008c202d0080004000a,
  0x207e9d03300c23a080817a01a0184e8e830203f808c05d423a0c080f0026017474101018e1015ce80ba,
  0x210198740cc04e8e82])) (.tip (readGen [0xe8e82] 6 132
  [0x1d0168740b4040011100d00ba847418102c0002]))) (.tip (readGen [0x108e82] 16 146
  [0x222101820402097080c83a054020002580b00613a040404800400c274080808802c0184e810100d400f,
  0x9201a01847410105140340309d0202071009805d1d04040a301c00ba3a0808143080d8740691d03a8180,
  0x430309d1d060517001600c2747418105c00430308e82028b280380611d040415e00400ba3a08082]))) (.fork
  (.fork (.tip (readGen [0x4274e8e84] 3 127
  [0xd00ba3a0808154740cc0200053840661d033010001400340309d1d060401600d00c274741810034006,
  0x980613a04040c6])) (.tip (readGen [0x4274e8e84] 13 141
  [0x840663a0318e81740c00109080cc3a06602747410101b00340309d1d060404900700c27474181005400a,
  0x847418104f5d0198740cc04001267406c1d036014274080823801a017474101037a10198e80b40400095,
  0x1d01bc740de040015601300ba]))) (.tip (readGen [0xe8e82] 9 136
  [0x360e81b0080016a02601747410102080100309d020203f005005d423a0c08046014017474101004800a,
  0x740541d033018005600580308e8202090806805d423a0c081cc02c01847410103600100308e820205fba,
  0x1080cc])))) (.fork (.fork (.fork (.tip (readGen [0x108e82] 5 130
  [0x1a0184e8e83020884202d0e8168080015f080d8740661d033018000c0003])) (.tip (readGen
  [0x3a8508e84] 13 141
  [0x204a808c05d423a0c08109080b43a05a020003a3a0210e81680a13a040406c8405a1d02d0100005400c,
  0x84741810499d017e740bf0508e820288e3a02e0e81700a11d040411c01300c27408081bc026017508e83,
  0x210198e80cc040015b00880ba847418105580340309d1d060413d00d00ba]))) (.tip (readGen [0x108e82]
  6 132 [0xd00c27474181044404c0309d0202084009805d1d04040fb8405a1d02d010002c0004]))) (.fork (.fork
  (.tip (readGen [0x108e82] 10 136
  [0x287409c0509d020207a806805d1d04040b801300c27408080e5080cc3a05a0200038c202d008001c0009,
  0x8405f81747410144de101407409004e8e820209bba0270e81380a11d04041147405f8184e810143d5d01])) (.tip
  (readGen [] 20 151 [0x8406c1d02a010005d4001]))) (.tip (readGen [0x3a8508e84] 12 139
  [0xd4e80e43a05a0284e810101640460309d020202b3a0360e81680a13a040404000e80ba847418100a4017,
  0x743a02d00c27408081c1080a87405a1d02d01800311d0150740a80508e8202041ba03300c27408080,
  0x740808208e80903a0480284741010409d018c740c604000f7840543a02d0e81680c001d5080ba7405d02,
  0x4051247404e1d02b01423a0808248740be0308e820288dba0270e81780a11d040411b740721d0330142,
  0x747418104edd01987409c0508e820209cc202d1d0174740c6060012701600ba84741810494e817e0611d,
  0xe80c2747418105800580309d1d060413c00e80c2]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x108e82] 8 134
  [0x9805d1d040409300a00ba3a08080fe02c01747410101f5d0150740a804000227405a1d03301000084008,
  0x140184e8e830207e80980613a04040d73a054010005e80])) (.tip (readGen [0x108e82] 12 140
  [0x3601a0184e8e8302081007405d1d04040ba8405d1d02e810001aa1015004000b20230184e810100f0009,
  0x8c05d1d040414f00e80c274080825e01a0184e8e830209200500613a3a0c082]))) (.tip (readGen
  [0x4274e8e84] 16 145
  [0x8405a1d02d0100028610198740cc04e8e82020444202d0e816809d1d040404b01300c274741810110005,
  0x1002ea11d0604165]))) (.fork (.fork (.tip (readGen [0x4274e8e84] 12 139
  [0x40405901180ba3a08080ad080a83a05a02747410101000460309d1d060403c7405d1d02e810000a4010,
  0x1180c2747418103dc03a0309d1d06040ea00d00ba3a08081ba01d0184e8e83020624202d0e816809d1d,
  0x2d0e81680a13a04041247405f9d02fc14274080a236e80ac3a0560284e8101046e10174e80c60400113,
  0x1d0168740b4040014f00d00ba847418104f1d01b0740d80509d020209cba])) (.tip (readGen [] 12 139
  [0x202cba02fc0c23a080a080e80b83a04e028474101010003a02ea11d060403c00d00c2747418100a4017,
  0x8474101037403a02ea11d06040c400e80ba3a0808162e80be3a05f0284741014165d0178740bc0508e82,
  0x240e81200a11d0404104840781d03c013a3a0808204023017508e830207b808c05d423a0c081d401a01,
  0x3a0808248740be02e8e820288dc20210e814809d1d040411b00d00c27474181045803a0308e82020833a,
  0x740661d02a018004f2101980400277080f03a07802747410104e40340309d1d06041258406c1d036013a,
  0x500613a3a0c0829f08084]))) (.tip (readGen [0x108e82] 12 140
  [0x7080ba7405d02000354202d1d0138740a806000598405a3a02e8e818c0c0008002301747410100a400f,
  0x8c0613a04040ea840663a0318e818c0c001c00230184e8101031004602e8e820205d00b00613a3a0c081,
  0x74080825e01a01747410104940340309d1d060411b8405a3a0330e81b00c0020802c0184e8e830208100,
  0x8c05d1d040414f01180c2])))) (.fork (.fork (.fork (.tip (readGen [0x108e82] 16 146 []))
  (.tip (readGen [] 14 143
  [0x2ea11d060416200400c27474181047405802e8e820204e80680611d040408700a00ba84741810104005, 0x70])))
  (.tip (readGen [0x3a8508e84] 10 137
  [0x740661d0330100048c01c0309d1d060411400d00ba847418103fc003]))) (.fork (.tip (readGen
  [0x4274e8e84] 9 135
  [0x500613a040409901180ba8474181020803402e8e8202037807405d1d040406d00700ba8474181004800d,
  0x3a0c0823c01d0184e8e8302082c20331d01e0740e406000fe00d00c27474181030004c0309d020205b00,
  0x420319d015c740a8060013500e80c27408082640260184e8e8302091009805d42])) (.tip (readGen
  [0x4274e8e84] 11 139
  [0x1180ba3a08082060260184e810104000100309d1d06040f600e80ba3a08080ea01d01747410101ac006,
  0x1d0138740840400138]))))))))))

/-- The kept slots of step 34. -/
noncomputable def step34Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 0 1 [])) (.tip (readKept 612 1 [0x208189081010084001]))) (.tip (readKept 286 1
  [0xf00c23a080818201f81847410102fc0380308e820205b00840611d0404094840501d0280100018c012,
  0x308e8202073808204001c7080c23a061020006bc20360e81b0080019e01f8100063807c0611d04040c2,
  0x308e820207c807e04001f002181847410103d804102000f201040c23a08081d802101847410103a803d,
  0x8405b9d02dc10003f4045]))) (.fork (.fork (.tip (readKept 160 1
  [0x1d010003a80780611d0404030840631d02e810000b0003])) (.tip (readKept 760 1 []))) (.tip (readKept
  413 1 [0x34210190740c805121020206000820624204040b100f80c4840808109080c13a06082890810101e400a,
  0x51210202083420310e81880a242040410000fc0c2887418103e803f030a21d06040e400f80c28874181,
  0x1080c28874181042610188740c4])))) (.fork (.fork (.fork (.tip (readKept 77 1 [])) (.tip (readKept
  679 1 []))) (.tip (readKept 345 2
  [0xe80c23a08081ba020818474101031403d02000a700f8080026003e020005f840611d0308100010c009,
  0x2101847410103ec03e0308e820207680840611d04040e2]))) (.fork (.fork (.tip (readKept 231 1 []))
  (.tip (readKept 846 1 []))) (.tip (readKept 512 2
  [0x1440420308e8202022c20304e8182080007202081847410100ce1017c740be040002400fc0800080009,
  0x1f818474101023803f0308e8202043c20304e818208000ec01f818474101]))))) (.fork (.fork (.fork (.fork
  (.tip (readKept 36 1 [])) (.tip (readKept 647 1 []))) (.tip (readKept 316 1
  [0x1f0189081010164001]))) (.fork (.fork (.tip (readKept 205 1 [])) (.tip (readKept 784 1
  [0x1180c48408081ba022018908101031403f031210202051808406242040408501200c28874181010c008,
  0x2081890810103dc03e031210202076807e0624204040e2]))) (.tip (readKept 449 2
  [0x840400192021010005f007c040017401f81847410102c8004])))) (.fork (.fork (.fork (.tip (readKept 125
  1 [0x4102000eb010408003a003e02000cc00e80c23a080809801f0184741010110005])) (.tip (readKept 715 1
  [0x1f818908101041404103121020208100820624204040d900f80c48408081ac0208189081010318005]))) (.tip
  (readKept 383 1 []))) (.fork (.fork (.tip (readKept 259 1
  [0x1040c48408081e002201890810102f8036030a21d06040b200e40c28874181027c004])) (.tip (readKept 888 3
  [0xfc0c4847418102ac03f031211d060405b01040c43a080805e01e818874101006c004]))) (.tip (readKept 552 1
  [0x20818908101009c001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 19 1
  [0x7e040003001f818474101004c002])) (.tip (readKept 630 1
  [0x7e0624204040fd01100c484080819e01f018908101018c003]))) (.tip (readKept 301 2
  [0x20818908101027c001]))) (.fork (.fork (.tip (readKept 188 1 [0x1040800030001])) (.tip (readKept
  773 2 [0x840620100083420310080040003f0308e820206842032008003000420200084840611d030810001e4006])))
  (.tip (readKept 433 2
  [0x40010200fc0c23a08081fc021018474101036a1018804001b3080b802000d6840641d03201000318007,
  0x4202f008004161018c740c2])))) (.fork (.fork (.fork (.tip (readKept 104 1
  [0x30c03c0308e820205cc20330e8188080010a021010003800780611d040405f3a074018474101010c009,
  0x840671d036810003740420308e8202065420328e8194080018a01f818474101])) (.tip (readKept 696 1 [])))
  (.tip (readKept 374 1 []))) (.fork (.fork (.tip (readKept 248 1
  [0x61420310080030610190040016d080bf3a05f820004a007c0611d04040933a07e018474101018c013,
  0x73807c0611d04040e33a05d018474101035ce817e0611d04050cf00fc0c23a080818f080c53a06182,
  0x7e08001ec01f01847410103ca10182740c104000f18405e9d02fc10003b21017c04001d5080c13a05f82,
  0xe81a00611d04040fd8405c1d02e810003e403e0308e820207c4202f4e81])) (.tip (readKept 861 1 []))) (.tip
  (readKept 536 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 59 1 [])) (.tip (readKept 664
  1 [0xfc08000b8001]))) (.tip (readKept 331 1 []))) (.fork (.fork (.tip (readKept 219 1 [])) (.tip
  (readKept 830 1 []))) (.tip (readKept 478 1 [0x2081890810100ac001])))) (.fork (.fork (.fork (.tip
  (readKept 140 3
  [0x4040e600e808002e0043020007f00f40c23a08080f801e8184741010178046020005500fc0800128007,
  0x7a0611d])) (.tip (readKept 745 1
  [0xfc0c48408081b001f018908101017004103121020202a008206242040404100fc0c28874181009c005]))) (.tip
  (readKept 393 1 [0xfc0c48408080c201f818908101014c002]))) (.fork (.fork (.tip (readKept 274 1
  [0x1f8100076807e04001ba02101000628082040010a022018474101010c005])) (.tip (readKept 909 2
  [0x1f818874101001c001]))) (.tip (readKept 576 1
  [0x404106010408003b804102000e9010c080039004102000dc01080c23a080818001f81847410101e4007,
  0x8c0611d]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 9 1 [0xfc0800038001]))
  (.tip (readKept 620 2 [0x3f0308e820207e80980611d04040cf00f808002d8003]))) (.tip (readKept 293 2
  [0x7c06242040408300fc0c2887418101b403f031210202036007e061443a0c080ce01f8189081010158006,
  0x3f03121020206f80]))) (.fork (.fork (.tip (readKept 181 2 [0xfc0800284001])) (.tip (readKept 768
  1 [0x7e040018c02101847410101a4002]))) (.tip (readKept 424 1
  [0x3a0610100070007e040013801f81000451d02f80800198004])))) (.fork (.fork (.fork (.tip (readKept 89
  1 [0x10c0c4840808184021018908101030404103121020205f80880624204040b601380c28874181018c00b,
  0x3f403d03121020207c807c0624204040f600fc0c48408081d801f81890810103a801c030a21d06040cf,
  0x1180c28874181])) (.tip (readKept 686 1 []))) (.tip (readKept 368 1 [0x208189081010138001])))
  (.fork (.fork (.tip (readKept 242 2
  [0x3a06302000634202f8e817c0800167080903a058020004f007c0611d04040953a07001847410101a400c,
  0x847410103f80420308e820207e4202b0e816808001bd080c23a061020006cc20330e81a808001ad080c6,
  0x1080c23a06102000814202f8e817c080020201f81])) (.tip (readKept 855 1
  [0x7a062423a0c080b2020818874101015c002]))) (.tip (readKept 524 1
  [0x8204000220208184741010024002]))))) (.fork (.fork (.fork (.fork (.tip (readKept 42 1
  [0xfc0c43a08081c00208188741010198002])) (.tip (readKept 653 1 []))) (.tip (readKept 325 1
  [0x3f031210202037007e06242040406a01080c288741810014003]))) (.fork (.fork (.tip (readKept 213 1
  [0x2181890810103ec03d03121020207680840624204040dd00f80c484080818a01f8189081010288005])) (.tip
  (readKept 792 1 [0x2081887410100c0001]))) (.tip (readKept 464 1
  [0x8404001da01f010006e807c040018a02081000518084040010a01e018474101010c006])))) (.fork (.fork
  (.fork (.tip (readKept 135 1
  [0xfc0c43a08081ca021018874101037c0410310e820206580780621d040408300fc0c4847418101b4005])) (.tip
  (readKept 731 1
  [0x3a080813a01f81887410102640430310e820204c0088062423a0c0810b080e23a071028874101010c00c,
  0x6040ed00f80c484741810388048031211d06040dd013c0c48474181031403e031211d06040a301180c4,
  0x42031211d06040fb01080c4847418103dc039031211d]))) (.tip (readKept 387 1 []))) (.fork (.fork (.tip
  (readKept 265 2 [0x3e03121020206480780624204040ba00f40c2887418102c8003])) (.tip (readKept 901 1
  []))) (.tip (readKept 570 1
  [0x2780c23a080816402101847410102bce81740611d040409f0108080026803e020008d01040800208013,
  0x9c02201847410103361018c740be04000c93a062010005f420310e81880800177080ac3a050020005d1d,
  0x2070807e0611d04040db01100c23a08081ab080c23a061020006a00820611d04040d100fc0c23a08081,
  0x1080bd3a060820007a42030808003c00420308e82])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 26 1 [])) (.tip (readKept 639 1 []))) (.tip (readKept 310 1 []))) (.fork (.fork (.tip
  (readKept 197 1 [0x7e0611d040401e01040800054002])) (.tip (readKept 777 1
  [0x840611d04040a101080800154002]))) (.tip (readKept 438 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 116 1
  [0x84080814201e818908101022403a03121020203a8068061443a0c080ab080c63a05d02890810100b0006,
  0x4c030a21d06040b8840631d0318144])) (.tip (readKept 703 1
  [0x8474101036004102000d200fc080020003f0308e820202a007c0611d0404041840621d0310100009c007,
  0xf40c23a08081ea01d81]))) (.tip (readKept 378 1 []))) (.fork (.fork (.tip (readKept 252 1
  [0xc01f8100072007e04001b8024018474101030004202000bd00f80c23a080815402081847410101e4007,
  0xf80c23a08082])) (.tip (readKept 876 1
  [0x8874181031403e03121020204e808206242040409b01080c484080809d080c63a063028908101010c006,
  0x46030a21d06040dd010c0c2]))) (.tip (readKept 544 1
  [0x1f0100058007804001520260184741010014003]))))) (.fork (.fork (.fork (.fork (.tip (readKept 68 1
  [0x8204000d00208100024007e0611d040403101040c23a080805c020818474101005c005])) (.tip (readKept 672 2
  [0x1f81887410102c8001]))) (.tip (readKept 337 1
  [0x308e820203e80820611d040407600fc08001440410308e820201c8084040006601f0184741010090007,
  0xfc0800238041]))) (.fork (.fork (.tip (readKept 226 2
  [0x840611d04040fb010c0c23a080818a020810005380840611d04040a3840651d0308100010c005])) (.tip
  (readKept 837 2 [0x1f010004180820611d040406d010408001b0003]))) (.tip (readKept 488 1
  [0x1f810002880820611d0404039840609d03041000084003])))) (.fork (.fork (.fork (.tip (readKept 152 1
  [])) (.tip (readKept 751 1
  [0x2000f600fc08003c403f02000ea01040c23a08081ae012018474101033c04202000c1010808002d8008,
  0x2381847410103f403f]))) (.tip (readKept 403 1 [0x2081000248082040008e02081847410100f0003])))
  (.fork (.tip (readKept 280 2 [0x7e0624204040e601040c48408081420218189081010178003])) (.tip
  (readKept 591 2 [0xfc0800100001])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 4 1 [])) (.tip (readKept 617 1 []))) (.tip (readKept 289 2
  [0x820624204040f401080c484080817c02101890810102e803b030a21d06040b200f80c28874181027c005, 0x0])))
  (.fork (.fork (.tip (readKept 169 1
  [0xfc080042803e020010700f00c23a080820001f0100072007c04001a001b01847410101e4006])) (.tip (readKept
  762 1 []))) (.tip (readKept 418 1 [0x10408000cc001])))) (.fork (.fork (.fork (.tip (readKept 80 1
  [0x460308e82020700084040016a01f010005700780611d040406601040800160005])) (.tip (readKept 682 6
  [0x430308e82020730074040017001e8184741010178046020005500f80800128005]))) (.tip (readKept 347 2
  [0x20818474101039803e02000b800f80c23a0808142021010003f807a0611d040405e01180800154006]))) (.fork
  (.fork (.tip (readKept 235 1 [0x7e0611d04040b401040800074002])) (.tip (readKept 851 1
  [0x820621d040409000fc0c43a08080fe020818908e830202f007a0621d040405501040c4847418100b0007,
  0x7e062423a0c081cc020818908e830205080]))) (.tip (readKept 518 1
  [0x207a808a0611d04040d800fc08003480410308e820202e00820611d04040418405e1d02f0100009c006,
  0x430308e82]))))) (.fork (.fork (.fork (.fork (.tip (readKept 39 1
  [0x3a06e0200033420310e818808000b801e018474101016210178740bc04000413a065018474101009c00f,
  0xfc0c23a08081a401c01847410102d40460308e8202057008404001380210100045008204000df080d0,
  0x1d02f808003d40420308e8202077c202b0e814008001c1080c402000d8])) (.tip (readKept 649 1 []))) (.tip
  (readKept 321 6 [0x840624204040ab01100c48408080b601e8189081010100003]))) (.fork (.fork (.tip
  (readKept 209 1
  [0x20598058061443a0c0813c01f018510e830203a4203040c484080a0d3080c43a07e02890810101a4011,
  0x3f804203121020207e0088061443a0c081b201e018510e830206b0094061443a0c0818c01f018510e83,
  0x2082008206242040410301100c28874181040803e030a21d060410101040c48408081fe01f018908101,
  0x8406242040410800f80c2887418104140410312102])) (.tip (readKept 788 2
  [0x3a0c0818a01f018908e830204280820621d040405f00f80c43a080809d080bc3a05e028874101010c007,
  0xf00c48474181037403f0310e8202065007c06242]))) (.tip (readKept 454 1
  [0x7c0611d04040c901080c23a080817c01b01847410102ea10172740b904000b28405f1d02f8100027c008,
  0x410308e820207a007c04001b6020810006700])))) (.fork (.fork (.fork (.tip (readKept 131 1 [])) (.tip
  (readKept 719 1
  [0x7c0611d04040b300a00c23a080813c01f01847410101d210182740c10401069840741d038010001a4011,
  0x8204001fe01f810007f00780611d04040de01080c23a08081b201a01847410103580440308e820206300,
  0x42020010800f80c23a080820a020810008200820400206022018474101040803e0308e820208080]))) (.tip
  (readKept 385 1 []))) (.fork (.fork (.tip (readKept 263 1 [])) (.tip (readKept 895 1
  [0x208188741010028001]))) (.tip (readKept 564 1 [0xfc080042404202000e401040800340003])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 22 1 [0x1f8189081010058001])) (.tip (readKept 637 1
  []))) (.tip (readKept 305 1 [0x3e02000de00f00800278002]))) (.fork (.fork (.tip (readKept 194 1
  [0x208189081010108001])) (.tip (readKept 775 1
  [0x820611d04040fb00fc0c23a08081da0228184741010314042020009d840651d0328100010c005]))) (.tip
  (readKept 435 1 [0x410308e8202083c20310080041a1017c740c204000c08406201000554202f808001e4005]))))
  (.fork (.fork (.fork (.tip (readKept 112 1 [0x1f8189081010088001])) (.tip (readKept 699 2
  [0x206c80880611d04040d600e80c23a080818c022018474101027803f0200095840581d02e010001a4008,
  0x7c0611d0404102010408003f803e0308e82]))) (.tip (readKept 376 1 []))) (.fork (.fork (.tip
  (readKept 250 1
  [0x820611d04040e400fc0c23a08081b9080ac3a058020006000840611d04040bd840619d030410001e4009,
  0x20818474101041e10170040020c02081847410103b803f0308e820207480])) (.tip (readKept 869 1
  [0x1f81890810100b0001]))) (.tip (readKept 538 1 []))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 63 1 [])) (.tip (readKept 670 1 []))) (.tip (readKept 333 1
  [0x28403f0310e820203f420308e81840a21d040407701180c43a08080b5080ae3a05d0288741010154006,
  0x2101a4740c60510e820205c1d03300c48474181]))) (.fork (.fork (.tip (readKept 223 1
  [0x3121020207b007e0624204040e701080c28874181035c042030a21d06040cf00f80c28874181018c006,
  0xfc0c2887418103f4041])) (.tip (readKept 833 2
  [0x6180780400172022010004e80880611d040408500f0080017c044020004e840671d0338100010c00a,
  0x27018474101037404202000ca011c0c23a080818a01f81]))) (.tip (readKept 482 1
  [0xd001f818474101012210182740c104000318405f9d02fc10000ba1017e740bf040001700fc080002c006,
  0xfc0c23a08080])))) (.fork (.fork (.fork (.tip (readKept 145 1
  [0x10408003ec03f02000ed0108080037404102000c500f80800214005])) (.tip (readKept 748 1
  [0x9c0611d04040ba840659d031c10002c804202000af010408002b210184740c2040009f00f808001e800e,
  0x3a08081e001f8100070807c04001aa01f81000670074040019a01b01847410103240380308e820205f00,
  0x860611d04040f400f80c2]))) (.tip (readKept 397 1
  [0x3f020004800fc0c23a080805c01f818474101005c003]))) (.fork (.tip (readKept 277 2
  [0xf80c23a08081b2022018474101035803c0308e820206300780611d040409e840581d02e010001a4009,
  0x420308e8202082807e040020801e018474101040804102000fe])) (.tip (readKept 584 1
  [0x210189081010214001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 14 1 []))
  (.tip (readKept 625 2 [0x3f0308e820207e808204001f20208100073807e040018401c018474101018c005])))
  (.tip (readKept 297 1 []))) (.fork (.fork (.tip (readKept 185 1 [0x8204000d40220184741010014002]))
  (.tip (readKept 771 1
  [0x3a08081c801e018474101034210198740bc04000c00104080025804602000848405d1d02e810001e400a,
  0x2101847410104280430308e8202084c20320080041a1018c740be040010000fc0c2]))) (.tip (readKept 430 2
  [0x21018510e830205d420304e81820a24204040b200f80c484080815e02101890810101e8004])))) (.fork (.fork
  (.fork (.tip (readKept 96 1 [0x2101890810101d0001])) (.tip (readKept 694 1 []))) (.tip (readKept
  372 1 []))) (.fork (.fork (.tip (readKept 245 2
  [0x7601e018510e830205d4202f0e817c0a24204040b28405f1d02f814484080813e01f01890810101e800c,
  0xa801f818908101034403e031210202066807c061443a0c08192022018510e830205f0088061443a0c081,
  0xf80c2887418103d004403121020206a8084061443a0c081])) (.tip (readKept 858 2
  [0x8c02081847410102f210178740bc040009e840621d031010001d0e81a00611d040406900fc08000fc00d,
  0x401f81847410103f803e0308e820206d420318e818c08001b3080b03a058020006b420308e816408001,
  0x20818474101041003f0308e8202081c20310e818808002]))) (.tip (readKept 532 1
  [0x206c8084061443a0c081ac020818510e8302063007c061443a0c0813d080c23a06102890810101a4008,
  0x1040c28874181041403f030a21d060410200fc0c48408081b401f018510e83]))))) (.fork (.fork (.fork (.fork
  (.tip (readKept 46 1 [0x42031211d06040ae01080c43a080813802101887410100e0003])) (.tip (readKept 658
  1 [0x820611d040401000fc080003c002]))) (.tip (readKept 329 1 []))) (.fork (.fork (.tip (readKept
  217 1 [])) (.tip (readKept 799 1 [0x1f8189081010110001]))) (.tip (readKept 472 1
  [0x840611d0404032010808000a40420308e8202011007c0611d040401e01080800064005])))) (.fork (.fork
  (.fork (.tip (readKept 138 1
  [0xfc0c23a080818a01f01000538084040013a01f810004c007e04000f601f010002fc20310080010c00b,
  0x1040c23a08081f601f81847410103dc0420308e820207100720611d04040dd])) (.tip (readKept 735 2
  [0x31211d060407c00a00c48474181017804c0310e820202a8074062423a0c08058026018874101008c00c,
  0xb80c43a0808170018818908e830205080740621d040409100e80c43a080812001a01887410101fc046,
  0x2c018908e830207300740621d04040c8]))) (.tip (readKept 389 1 []))) (.fork (.fork (.tip (readKept
  268 2 [0x3e404102000f800f80c23a08081cf080bc3a05e020006780820611d04040c2840611d0318100018c007,
  0x420304e818208001fa01f818474101])) (.tip (readKept 905 1 [0x208188741010004001]))) (.tip
  (readKept 573 2
  [0xc7080bd3a05f820006bc202c8e8164080019e02081847410103080410308e820204a1d0310080018c00e,
  0xf001f81847410103d803f02000f201040c23a08081e201f81847410103b003f0308e8202073807e04001,
  0x1d030808003f403f0308e820207c807e04001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept
  29 1 [0x8204000c202081000298082040008e02081847410100f0004])) (.tip (readKept 641 1
  [0x41020003a01040c23a080806201f81847410100b8003]))) (.tip (readKept 312 1 []))) (.fork (.fork
  (.tip (readKept 200 1 [0x3f020004d010408000d8002])) (.tip (readKept 780 1
  [0x7e0624204040fa00fc0c48408081c801f8189081010340044030a21d06040c001080c2887418101e4009,
  0x2081890810104280410312102020848084061443a0c0820c021018510e830208000]))) (.tip (readKept 442 2
  [0x20e10182740c1040006d01040c23a08080d9080c13a060820003380820611d0404056010808000d0007,
  0x1040c23a08081be021018474101])))) (.fork (.fork (.fork (.tip (readKept 120 1
  [0xf80c484080815201f818908101025c041031210202037007c06242040406a00c80c288741810014005])) (.tip
  (readKept 709 2 [0x84040017c01e81847410102c8002]))) (.tip (readKept 380 1
  [0x1040c23a080818a0208100053807c0611d0404085840611d0308100010c004]))) (.fork (.fork (.tip
  (readKept 255 1 [])) (.tip (readKept 879 1
  [0x847410101661017a740bd04000578406f1d03781000132101147408a0400046840621d0310100011000a,
  0x308e8202075807e0611d04040e801100c23a0808198020818474101029210182740c104000623a05101, 0x3d])))
  (.tip (readKept 548 1 [0xf80c48408080ce02081890810100f4002]))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 73 1 [])) (.tip (readKept 677 1 []))) (.tip (readKept 342 1 []))) (.fork (.fork (.tip
  (readKept 229 1 [])) (.tip (readKept 843 1 []))) (.tip (readKept 500 1
  [0x7e04000ec0208184741010084002])))) (.fork (.fork (.fork (.tip (readKept 154 1
  [0x82040018a021018474101010c002])) (.tip (readKept 758 1 []))) (.tip (readKept 406 1 []))) (.fork
  (.tip (readKept 283 1
  [0xfc08003bc0420308e820206c008204001a601f8100069007c0611d04040668405f9d02fc100009c007,
  0x820611d04040f5])) (.tip (readKept 605 1 []))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 2 1 [])) (.tip (readKept 614 1 [0xfc080020c001]))) (.tip (readKept
  287 1 []))) (.fork (.fork (.tip (readKept 163 1
  [0x1f8100066420308e818408000b20220184741010130003])) (.tip (readKept 761 2
  [0x440308e820206780820400184021018474101018c003]))) (.tip (readKept 415 1 [0xfc0800158001]))))
  (.fork (.fork (.fork (.tip (readKept 79 1 [])) (.tip (readKept 680 1
  [0x5380820611d04040a201080800274041020009800fc08001ec0410200052840641d0320100010c00a,
  0x3f0308e820206e80880611d04040c500fc0c23a080815a01f81]))) (.tip (readKept 346 1 []))) (.fork
  (.fork (.tip (readKept 233 1 [])) (.tip (readKept 848 1
  [0x41020010900fc080041c03e0308e8202080007a04001c801d01847410101e4005]))) (.tip (readKept 515 1
  [0xfc0c23a080819602081000394202fce817e08000ce01f8184741010158004]))))) (.fork (.fork (.fork (.fork
  (.tip (readKept 38 1 [])) (.tip (readKept 648 1 [0x3e020004500fc08000cc002]))) (.tip (readKept 318
  1 [0x7e04000ba021018474101008c002]))) (.fork (.fork (.tip (readKept 207 1
  [0xcf080b63a05d028908101033c043030a21d06040c200f80c4840808127080c63a065028908101018c008,
  0x420304e81820a24204040fd00f40c2887418103e404103121020207c007a061443a0c081])) (.tip (readKept 786
  2 [0x8c0621d04040b801240c484741810284046031211d060405e00e80c43a08080aa01a018874101008c007,
  0xe80c4847418103980460310e820206400]))) (.tip (readKept 451 1
  [0x10808002f804102000bb00f40c23a080816401f818474101027c004])))) (.fork (.fork (.fork (.tip
  (readKept 126 1 [0x7c040016001f01000548082040012e01f0100037007c04000d40220184741010014006])) (.tip
  (readKept 717 1 [0x7c06242040410600f80c484080818002101890810101e4003]))) (.tip (readKept 384 1
  [0x8474101025c03f0308e820203700840611d040406a010808000d403f020002d8406a1d03501000014007,
  0xf80c23a080816002081]))) (.fork (.fork (.tip (readKept 261 1 [])) (.tip (readKept 893 1
  [0xfc0c484080815601f818908101016c002]))) (.tip (readKept 555 2
  [0xa00611d04040d601080c23a080818c022018474101027a1017e740bf04010698405c1d028010001a400e,
  0x40c03c0308e820208100840611d040410100fc08003fc03e02000fc00d00c23a08081bc022010006d00,
  0x21018474101041403d020010400f8080])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 20 1
  [0x104080014c001])) (.tip (readKept 632 1 []))) (.tip (readKept 303 1
  [0xfc0c43a08081ea01f018874101038003e0310e820206c00840621d040406601040c48474181009c005]))) (.fork
  (.fork (.tip (readKept 191 1 [0x1040800034001])) (.tip (readKept 774 1 []))) (.tip (readKept 434 1
  [])))) (.fork (.fork (.fork (.tip (readKept 110 1
  [0x840649d032410001640430308e820202b80980611d040404c01180c23a080808c021018474101011000a,
  0x7e04001d602081000740084040019801f8100052007e0611d0404062])) (.tip (readKept 698 1 []))) (.tip
  (readKept 375 1 [0x1f81847410101b8001]))) (.fork (.fork (.tip (readKept 249 1 [])) (.tip (readKept
  862 1 [0x847410103b40450308e8202062807a0611d04040a30110080027403f0200052840671d0338100010c007,
  0xf80c23a08081f601e81]))) (.tip (readKept 537 2
  [0x206b007c0611d04040c601200c23a080813c020810004a807c0611d04040748406c1d038010001a400b,
  0x7c0611d040410501040800410041020010301080c23a080820402401847410103780340308e82]))))) (.fork
  (.fork (.fork (.fork (.tip (readKept 61 1 [])) (.tip (readKept 667 1
  [0x1f8100070807e04001b602101847410102fa10182740c304000b2010808002bc005]))) (.tip (readKept 332 1
  [0x2031420330e819808000b2021818474101015c04c0308e820202600b00611d040404600fc08000ec007,
  0xf808003ac03f0308e82]))) (.fork (.fork (.tip (readKept 221 1 [])) (.tip (readKept 831 1
  [0x7e0611d04040ab00fc0c23a08080b60210100028007e0611d040404000f4080006c005]))) (.tip (readKept 480
  1 [0x1f818908101005c001])))) (.fork (.fork (.fork (.tip (readKept 144 1
  [0x1080c23a080820c01f010007200840611d04040c000f808002f4004])) (.tip (readKept 747 1
  [0x3a080816a02301847410102b8042020009c00f8080022a101ac740d204000663a065018474101009c00c,
  0x1080c23a08081df080a83a05602000704202d8e816c08001b0020818474101034c04202000c401080c2,
  0x210176740bb04000f5]))) (.tip (readKept 395 1 [0x1040c484080806401f8189081010078002]))) (.fork
  (.tip (readKept 276 1 [])) (.tip (readKept 579 2
  [0x3a080818c020810005e00900611d040409e01080c23a08080e8740bf0201069840421d02d010001a4011,
  0x7e04001fe020810007f007c04001f801a018474101037803e0308e820206c80980611d04040d600e00c2,
  0x1100c23a080820a01f0100082007c040020601e01847410104080420308e820208080]))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 12 1 [])) (.tip (readKept 624 1
  [0x8204001aa01f81847410103240410308e820205f00760611d04040ba8405e9d02f410002c8005]))) (.tip
  (readKept 295 2 [0x1f818908101036003f03121020202e008206242040404100fc0c28874181009c004]))) (.fork
  (.fork (.tip (readKept 184 1 [])) (.tip (readKept 770 1 []))) (.tip (readKept 427 1
  [0x1f810006d807c040019a02201847410102e8003])))) (.fork (.fork (.fork (.tip (readKept 91 1
  [0xf00c48408081bc022018908101035803e031210202059806006242040409e01600c2887418101a4007,
  0x3c031210202081007c062420404101])) (.tip (readKept 691 1 [0x1040800300001]))) (.tip (readKept 370
  1 [0x1f018908101008c001]))) (.fork (.fork (.tip (readKept 243 1
  [0x20704202f80c48408081b1080c23a06102890810101980410312102020329d03040c28874181009c006,
  0x8405f81890810103d610174740be0512102])) (.tip (readKept 857 1 []))) (.tip (readKept 527 1 [])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 44 1
  [0x3e031211d06040ba840609d02fc1443a080816401f01887410102bc003])) (.tip (readKept 655 1
  [0x7e0611d040402200fc0800064002]))) (.tip (readKept 327 1 [0x208189081010024001]))) (.fork (.fork
  (.tip (readKept 215 1 [0x1f01890810101a4001])) (.tip (readKept 794 1 [0x1f8188741010014001])))
  (.tip (readKept 466 1 [0x3f0308e8202030807e0611d040405300fc0800070003])))) (.fork (.fork (.fork
  (.tip (readKept 137 1 [])) (.tip (readKept 733 2
  [0x8874101025803e0310e8202046007c0621d040408b00d00c43a0808109080ae3a05702887410101e400e,
  0x207d009c062423a0c081c8027018908e83020684202c0e81600a21d04040c000f40c43a080815001f01,
  0x3a0c0821401e018908e8302084c202e0e81700a21d04041068405c1d02e01443a0808200022018908e83,
  0x7c06242]))) (.tip (readKept 388 1
  [0x820611d04040ab01040c23a08080b601f010002800840611d0404040010c080006c005]))) (.fork (.fork (.tip
  (readKept 267 1
  [0x32610174740bc04000ba3a05f01847410102c803f0308e82020578082040011a02081847410101e8006,
  0x840609d02fc100])) (.tip (readKept 903 1 [0x208188741010000001]))) (.tip (readKept 572 2
  [0x77080bc3a05e020005d1d02e80c23a0808164740bc0308e820204f807e040010401f01847410101e800e,
  0xa801f818474101034403e0308e8202066c202f8e817c0800193080ca3a05f020005f420310e818808001,
  0x4202f8e817c08001e801f018474101036c0440308e820206ac20308e818408001])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 28 1 [0x82040009a0208184741010108002])) (.tip (readKept 640 1
  [0x26e10178740c4040008500f00c23a08080be01e0184741010138042020004b3a05a018474101010c00e,
  0x7c08001c5080b402000dd840599d031c100031610184740be04000a301100c23a080813a01f018474101,
  0x1080be3a061020007dc202f8e818408001ef080c63a05d0200076c20308e81]))) (.tip (readKept 311 1
  [0x7e0611d040405900f80800118002]))) (.fork (.fork (.tip (readKept 198 1 [])) (.tip (readKept 778 1
  [0x7c0621d040410600f80c43a080820001e0188741010300003]))) (.tip (readKept 440 1 [])))) (.fork
  (.fork (.fork (.tip (readKept 118 1 [0x3b03121020206600820624204040a400f80c288741810110003]))
  (.tip (readKept 706 1 [0x3d0308e82020700082040015c0218184741010198003]))) (.tip (readKept 379 1
  [0x3e0308e820205800780611d04040a9840781d03c01000014003]))) (.fork (.fork (.tip (readKept 253 1
  [0x1f018908101018c001])) (.tip (readKept 878 1 []))) (.tip (readKept 546 1
  [0x1040c48408080fa02101890810101d8002]))))) (.fork (.fork (.fork (.fork (.tip (readKept 71 1 []))
  (.tip (readKept 674 1 [0x104080039c001]))) (.tip (readKept 340 1
  [0x820624204040cb01040c2887418101b40410312102020360084061443a0c080ce0210189081010158006,
  0x4103121020206f80]))) (.fork (.fork (.tip (readKept 227 1
  [0x30a21d06040fd01040c48408081d8020818908101039c03f030a21d06040d701280c28874181033c005, 0x3e]))
  (.tip (readKept 840 1 [0x7e0400082020818474101009c002]))) (.tip (readKept 491 1
  [0xfc0c23a08080ce021010002b00820611d040403d00fc08000dc004])))) (.fork (.fork (.fork (.tip
  (readKept 153 1 [0x4102000d000f80c23a080818002101847410101e4003])) (.tip (readKept 756 1 [])))
  (.tip (readKept 404 1 [0x41020003201040800088002]))) (.fork (.tip (readKept 282 1
  [0x2072808c0611d04040df010c0c23a0808196021010005a006c0611d04040838405e9d02f410001b4006,
  0x3d0308e82])) (.tip (readKept 603 1 [])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 6 1 [0x1040800020001])) (.tip (readKept 619 1 []))) (.tip (readKept 291 1
  [0x1f818908101035c001]))) (.fork (.fork (.tip (readKept 179 1
  [0x21010006e8082040018a021018474101010c003])) (.tip (readKept 764 1
  [0x7c040013c01f01847410101a4002]))) (.tip (readKept 421 1 [0xfc0800170001])))) (.fork (.fork
  (.fork (.tip (readKept 81 1 [])) (.tip (readKept 684 1 []))) (.tip (readKept 351 2
  [0x8206242040405100f80c484080808a01f818510e830201c807e06242040403301080c288741810090008,
  0x8206242040408e01040c484080810e01f818510e830203b00]))) (.fork (.fork (.tip (readKept 241 1 []))
  (.tip (readKept 853 4
  [0x847418103140410310e820206180780621d040409d01080c43a08080bf080c23a061028874101010c006,
  0x42031211d06040dd01040c4]))) (.tip (readKept 519 1
  [0x208100078008204001a8021018474101027c003]))))) (.fork (.fork (.fork (.fork (.tip (readKept 40 1
  [])) (.tip (readKept 651 1 []))) (.tip (readKept 323 2 [0x1040c48408081980208189081010248002])))
  (.fork (.fork (.tip (readKept 211 1
  [0xf80c48408081c8021018908101037004203121020206800840624204040bd00fc0c2887418101e400b,
  0x14021018908101042403c030a21d060410601080c28874181040003f031210202079807e0624204040ee,
  0x1040c48408082])) (.tip (readKept 790 1
  [0x3f0310e8202031008c062423a0c080b20230188741010118003]))) (.tip (readKept 455 1
  [0x7e0611d04040fd01100c23a080819e01f0100061007e040012801e018474101018c005])))) (.fork (.fork
  (.fork (.tip (readKept 133 1 [])) (.tip (readKept 720 1
  [0xd201f0100072007e04001a0026018474101030003e0308e8202055007e040014c01f01847410101e400b,
  0xf8080041c0480308e8202083008204001e601f8100077008204001]))) (.tip (readKept 386 3
  [0x2081847410102ac0420308e820202d807a04000a00218184741010100046020001b00e80800068006]))) (.fork
  (.fork (.tip (readKept 264 1
  [0x7c00820611d04040f6010408003c803f0308e8202073c202e0e8168080019e01f8184741010308007,
  0x4202fce818208001fa02081])) (.tip (readKept 900 1 [0x104080006c001]))) (.tip (readKept 569 1
  [0x2b803c0308e820204e1d02e00c23a08080cc01f01847410101940410200060847413e00f8100009c00b,
  0x8405f1d030810003bce81a00611d04040e03a06201847410103621017e740c104000d28405d1d0318100,
  0xe81840611d04040f5])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 24 1
  [0x20818908101004c001])) (.tip (readKept 638 2
  [0x6800840611d04040b100fc0c23a08081500210184741010220e81700611d040407900fc08001c400a,
  0x840611d030810004261017c740c204001078405f1d030810003ea10174740c204000e48405e01]))) (.tip
  (readKept 308 1 [0x2101890810101e4001]))) (.fork (.fork (.tip (readKept 196 1 [])) (.tip (readKept
  776 1 []))) (.tip (readKept 436 1 [0x780624204040c001080c484080815402101890810101e4003])))) (.fork
  (.fork (.fork (.tip (readKept 114 1 [0x208189081010040001])) (.tip (readKept 700 1
  [0x47808c0611d0404083010408001ca10186740c3040006d01040c23a08080d801f01847410100f800a,
  0x10c0c23a08081ca01d018474101037c03d0308e8202065807c040016802081]))) (.tip (readKept 377 6
  [0x84740c2040007700e80c23a08080ea01e81847410101921018c740ba04000558405e1d02f010000c0009,
  0x4202e8e818c0800171080ba3a05d020005b807a0611d0404089010808001fa101]))) (.fork (.fork (.tip
  (readKept 251 1 [])) (.tip (readKept 871 1 [0x208188741010130001]))) (.tip (readKept 539 1
  [0x420308e8202083007e04001dc01e8100072007e04001b802081847410101e4005]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 65 1 [0x7e040007201f8184741010084002])) (.tip (readKept 671 1
  [0x34210184740c604000c000fc080022c03f020008800f8080021003f0200081840629d030c10001e400e,
  0x84080020001f81847410103e80410308e820207980820611d04040e900fc0c23a08081b801f018474101,
  0xfc0c23a0808213080c83a0640200083420308e81]))) (.tip (readKept 335 4
  [0x98021018908e8302049007c0621d0404073840631d03181443a0808099080c23a0610288741010110006,
  0x1f818908e83020758084062423a0c081]))) (.fork (.fork (.tip (readKept 225 1 [])) (.tip (readKept
  835 1 []))) (.tip (readKept 485 1 [0x1040800048001])))) (.fork (.fork (.fork (.tip (readKept 150 2
  [0x7e0624204040e601040c48408081420208189081010178003])) (.tip (readKept 750 1
  [0x2f803b0308e820205d80880611d04040ba840679d033c10002c804102000a0840631d0328100027c00a,
  0x7e0611d04040f00104080036c03f0308e820206a007c040019a01d018474101]))) (.tip (readKept 400 1
  [0x7e0611d040402b00fc0c23a080805401f81000131d02f80800040004]))) (.fork (.tip (readKept 278 1
  [0xf80c48408081da020818908101038803d03121020206e80820624204040c501100c28874181010c006,
  0x840624204040fb])) (.tip (readKept 586 1 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 16 1 [0x820611d040401601040800050002])) (.tip (readKept 627 1
  [0x21010006b0084040013c01c01847410101a4003]))) (.tip (readKept 299 1 [0x208189081010198001])))
  (.fork (.fork (.tip (readKept 186 1 [])) (.tip (readKept 772 1 []))) (.tip (readKept 432 1 []))))
  (.fork (.fork (.fork (.tip (readKept 101 1
  [0x3a03121020207300860624204040a100f40c48408080f80230189081010178004])) (.tip (readKept 695 2
  [0x4202000b801040c23a080814201f01847410100b0003]))) (.tip (readKept 373 2
  [0x820611d04040eb00f40c23a080819801f818474101024a10174740ba040004c8405f1d02f81000110005, 0x0])))
  (.fork (.fork (.tip (readKept 247 1 [])) (.tip (readKept 859 1
  [0x1100c43a08081b201e01887410103580480310e820206300900621d040409e00400c4847418101a4007,
  0x460310e820208100840621d0404101]))) (.tip (readKept 534 1
  [0x8510e83020830084061443a0c082000218189081010390044030a21d06040c0011c0c2887418101e4006,
  0xfc0c484080821201f01]))))) (.fork (.fork (.fork (.fork (.tip (readKept 57 1 [])) (.tip (readKept
  661 1 [0x8204000540210184741010040002]))) (.tip (readKept 330 3
  [0x19210186740c9040005e00f408001740340308e820202a80840611d04040308405d1d02b810000b000f,
  0x42021818474101024003d0308e820203fc2030ce818608000f801f01847410101dc041020006b00f4080,
  0x42030ce817a08001cc02181847410103200580308e820205c420318e819808001]))) (.fork (.fork (.tip
  (readKept 218 1
  [0x847410103080380308e820206080900611d04040b6010408002940410308e820204a1d0310080018c011,
  0xe201f81847410103b003e0308e8202073807e04001c7080b93a05d820006bc202e8e818c080019e02101,
  0x840619d02fc10003f403f0308e820207c807c04001f001f01847410103d803e02000f201040c23a08081])) (.tip
  (readKept 816 1 [0x4203121020206c80840624204040c600e00c2887418101a4003]))) (.tip (readKept 475 1
  [0x1f0100012807c0611d04040100108080003c003])))) (.fork (.fork (.fork (.tip (readKept 139 1 []))
  (.tip (readKept 743 1 [0xf80c484080810602101890810100f8002]))) (.tip (readKept 391 1 []))) (.fork
  (.fork (.tip (readKept 271 2
  [0x8474101040803f02000fe010808003680420308e820206c80880611d04040c6840621d02f010001a4006, 0x2101]))
  (.tip (readKept 907 6 [0xfc0c4847418102ac03f031211d060405b00fc0c43a0808050021818874101006c004])))
  (.tip (readKept 575 1 [0x1100c23a08081bc01e018474101035a10188740d404000690110080013c004]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 34 1 [0x21018908101010c001])) (.tip (readKept
  644 1 [0x7e040004801f8184741010084002]))) (.tip (readKept 314 1 []))) (.fork (.fork (.tip
  (readKept 203 1 [0x2081890810100f0001])) (.tip (readKept 782 1
  [0xf80c48408081ba020818908101031403f03121020205680820624204040a200f80c28874181010c007,
  0x3e03121020207d80840624204040ed]))) (.tip (readKept 445 2
  [0x820611d04040d801040c23a08080b801f810002c007e0611d0404041840609d0304100009c005])))) (.fork
  (.fork (.fork (.tip (readKept 122 1
  [0x847410102de1017a740bd04000a100f4080019003d020005d01180c23a08080aa023018474101008c007,
  0xe80c23a080817001d01])) (.tip (readKept 710 2 [0x3f02000fd0108080033c002]))) (.tip (readKept 381
  3 [0x11808002e00430308e8202050808404000ee01d010002a807c040006001d01847410100b0006]))) (.fork
  (.fork (.tip (readKept 257 1
  [0x3a0c081b001f818908101034c03c0312102020570058061443a0c080cd080bc3a05e028908101009c008,
  0x44030a21d06040f500fc0c48408081de02b018510e8302070009006144])) (.tip (readKept 883 1
  [0x2301890810102e004603121020205b8086061443a0c0814201d0189081010154004]))) (.tip (readKept 550 1
  [0x2081890810101b4001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 75 1 [])) (.tip (readKept
  678 4 [0xf80c23a08081f4022018474101034003f02000a800f8080022003c0200084840611d031810001e4007,
  0x840611d040410a]))) (.tip (readKept 344 1 []))) (.fork (.fork (.tip (readKept 230 1
  [0xfc0c23a080815a01f818474101028c042020009d00fc08001ec03f02000788405e1d02f0100010c00a,
  0xfc0c23a08081f601f81847410103b403e0308e820206e807e0611d04040c5])) (.tip (readKept 844 2
  [0x20818474101039803f0308e8202050807e0611d040405e01080800154004]))) (.tip (readKept 503 1
  [0xfc080019c001])))) (.fork (.fork (.fork (.tip (readKept 157 2
  [0x1080be3a061020006e807e040010c0210184741010138003])) (.tip (readKept 759 2
  [0x1f81847410103f403f0308e820206b80980611d04040cf00f80800304004]))) (.tip (readKept 408 1 [])))
  (.fork (.tip (readKept 285 1 [])) (.tip (readKept 610 1 [0x1f81890810100c4001]))))))))))

/-- The pivots of step 34. -/
noncomputable def step34Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 811 904 1 (-12) [] [])) (.tip (readPivot 713 779 1 6 [0x4102000c0010408001e4002]
  [0x4202d0e8198080056801a01847410102cc002]))) (.tip (readPivot 78 705 1 12
  [0x7e0611d040405c01040c23a08080a80208184741010104003] [0x740b402002c03a0480184741010698002])))
  (.fork (.tip (readPivot 167 593 1 (-24) [] [0x1d02a00800940001])) (.tip (readPivot 765 693 1 (-12)
  [] [0x1d02d00800ad0001])))) (.fork (.fork (.tip (readPivot 72 514 1 24 [] [0x4203600800804001]))
  (.tip (readPivot 343 752 1 12 [0x8405d1d02f8100027c001] [0x4203300800bbc001]))) (.fork (.tip
  (readPivot 132 571 1 (-12) [] [0x4202d008008e8001])) (.tip (readPivot 838 43 1 12 [0xfc0800198001]
  [0xb00611d04042c301600c23a080838202c01847410106f8003]))))) (.fork (.fork (.fork (.tip (readPivot
  55 115 1 (-12) [] [0x260184741010a4c001])) (.tip (readPivot 822 852 1 (-12)
  [0x1f810003f807a04000aa02081847410100b0003]
  [0x220139080cc3a05403001a74402d210168080067201a01847410104fc003]))) (.fork (.tip (readPivot 890
  892 1 (-12) [] [0x4402d00800dec001])) (.tip (readPivot 178 180 1 12 [] [0x44033008002cc001]))))
  (.fork (.fork (.tip (readPivot 828 793 1 (-12) [] [])) (.tip (readPivot 128 130 1 12 []
  [0x4403300800204001]))) (.fork (.tip (readPivot 540 542 1 (-12) [] [0x4402d00800874001])) (.tip
  (readPivot 704 260 1 12 [0x4402000be00d80c23a080816401c818474101027c003]
  [0x70740b804002128405f1d02f8100471210148740a404001c400d00c23a080835802c0184741010594009,
  0x980611d04042ef840629d031c1004b1a101a0740e004002c68405f9d02fc100484a101])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readPivot 1 8 1 12 [] [0x1d0330080001c001])) (.tip (readPivot 288 721
  2 12 [0x7c0611d04040b300a00c23a080813c01f01847410101d210182740c10401069840741d038010001a4010,
  0x8204001fe01f810007f00780611d04040de01080c23a08081b201a01847410103580440308e820206300,
  0xf80c23a080820a020810008200820400206022018474101040803e0308e820208080]
  [0x2d010008ba20168740b404001cd3a05f01847410144c8e81600611d0404132880661d0330100023800e,
  0x4052b1880480184741010ac4e81780611d04052743a05001847410109d220168740b404002348805a1d,
  0xe81ac0611d04052fd3a0700184741010bf4e816804005a1100903a0480284741010b24e817a0611d]))) (.tip
  (readPivot 801 803 1 12 [] [0x4403300800c88001]))) (.fork (.tip (readPivot 60 399 1 (-12)
  [0x1040c23a080805c020818474101005c002] [0x1d03300800638001])) (.tip (readPivot 805 787 2 (-8)
  [0x840400170020818474101028403e020005500f0080008c004]
  [0x8806c420360e81200c006c7100a88406c02001a7420320e8170080065001401847410104fc004])))) (.fork
  (.fork (.tip (readPivot 522 908 1 (-72) [0xf4080006c001] [0x840721d02701000e14001])) (.tip
  (readPivot 818 820 1 12 [] [0x4403300800ccc001]))) (.fork (.tip (readPivot 401 70 1 12
  [0x208100024007e0611d040403101040c23a080805c020818474101005c004]
  [0x3a06c0184741010a64e81b00400505080d83a06c02000c71d03300800114004])) (.tip (readPivot 175 177 1
  (-12) [] [0x4402d008002c0001]))))) (.fork (.fork (.fork (.tip (readPivot 15 21 1 (-12)
  [0x20818474101004c001] [0x740b40308e82020601d03300800050002])) (.tip (readPivot 821 823 1 (-12) []
  [0x4402d00800cd8001]))) (.fork (.tip (readPivot 441 447 1 24 [] [0x42036008006f8001])) (.tip
  (readPivot 416 296 1 24 [0x20810002e007e0400082020818474101009c003] [0x2c01847410106f8001]))))
  (.fork (.fork (.tip (readPivot 495 47 1 (-6) [] [0x4202d008007c8001])) (.tip (readPivot 866 868 1
  12 [] [0x4403300800d8c001]))) (.fork (.tip (readPivot 728 730 1 (-12) [] [0x4402d00800b64001]))
  (.tip (readPivot 737 739 1 12 [] [0x4403300800b88001]))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 359 361 1 (-12) [] [0x4402d008005a0001])) (.tip (readPivot 563 565 1 (-12)
  [] [0x4402d008008d0001]))) (.tip (readPivot 362 364 1 12 [] [0x44033008005ac001]))) (.fork (.tip
  (readPivot 797 800 1 (-12) [] [])) (.tip (readPivot 298 749 1 (-6)
  [0x1040c23a080816a02081847410102b8041020009c00fc0800228004]
  [0x880661d02d01423a0808382740d80308e82020df420330e81680800353100cc840541d03301800588005,
  0x1080ba02002ec])))) (.fork (.fork (.tip (readPivot 409 646 1 12 [0x208184741010084001]
  [0x1d02d00800a14001])) (.tip (readPivot 123 119 1 12
  [0x21016c740b6040005900b00c23a080809801f0184741010110003]
  [0xe818e0611d04053823a0700184741010e08002]))) (.fork (.tip (readPivot 107 124 1 4
  [0x8204000ba01f018474101008c002] [0x42031008001ec001])) (.tip (readPivot 48 50 1 12 []
  [0x44033008000c4001]))))) (.fork (.fork (.fork (.tip (readPivot 13 18 1 (-12) []
  [0x4202d00800044001])) (.tip (readPivot 93 95 1 12 [] [0x4403300800178001]))) (.fork (.tip
  (readPivot 486 746 1 (-12) [] [])) (.tip (readPivot 529 531 1 (-12) [] [0x4402d00800848001]))))
  (.fork (.fork (.tip (readPivot 439 444 1 12 [] [0x42033008006ec001])) (.tip (readPivot 513 284 1 6
  [0x20818474101020c001] [0x840631d02e81000af6101680400409080b43a06602000ddc20318080046c004])))
  (.fork (.tip (readPivot 94 97 1 6 [] [])) (.tip (readPivot 635 290 1 24
  [0x10808002f804202000ba00ec0c23a080816401f018474101027c004]
  [0x50740a8040021200d00c23a080838f080bf3a05f82008e2420280e8140080038802c0184741010594009,
  0x840611d030c1004b1a101d0740d804002c601600c23a08084e3100a8840781d02a0180094e101])))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 187 190 1 (-12) [] [0x1d02d008002f4001])) (.tip (readPivot
  723 734 1 12 [0x104080022c0460200084840649d032410001e4003]
  [0x880664202a0e81680c00683100c13a05f82008b5c40320e817008002d602301847410101a0004]))) (.fork (.tip
  (readPivot 867 872 1 12 [] [0x840541d03601000e08001])) (.tip (readPivot 319 165 1 (-12)
  [0x4202f8e817c08000b201e0184741010130002]
  [0x1d03040c23a080a704740e00308e82021c11d02d00800290003])))) (.fork (.fork (.tip (readPivot 864 870
  1 12 [] [])) (.tip (readPivot 83 85 1 (-12) [] [0x4402d00800150001]))) (.fork (.tip (readPivot 685
  839 1 24 [] [0x4203600800d18001])) (.tip (readPivot 668 228 1 (-12)
  [0x208100073807e0611d04040d701080c23a080819e022018474101018c004]
  [0x508e820212b00980611d04042438405f9d02fc100472a10170740b804001ca8405a1d02d0100017800a,
  0xc0210168740b404002a3840609d030410049ba10190740c8040026e3a061018474101495a201b0740e8,
  0x840721d0390100]))))) (.fork (.fork (.fork (.tip (readPivot 222 468 1 12 []
  [0x420330080074c001])) (.tip (readPivot 353 355 1 12 [] [0x4403300800588001]))) (.fork (.tip
  (readPivot 654 423 1 12 [] [0x1d03300800698001])) (.tip (readPivot 273 275 1 12 []
  [0x4403300800448001])))) (.fork (.fork (.tip (readPivot 192 204 1 (-12) [] [])) (.tip (readPivot
  600 602 1 (-12) [] [0x4402d00800964001]))) (.fork (.tip (readPivot 173 102 1 4 []
  [0x220184741010ca0001])) (.tip (readPivot 510 210 1 6
  [0x1040c23a08081b202201847410103580430308e820206300840611d040409e840571d02b810001a4006,
  0x840611d04040de]
  [0x297e9d02400c23a08085fb080ba3a0570200172c40270e81380a11d04042b18405d1d02e81000900005,
  0x740bd0308e82])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 722 724
  1 (-12) [] [0x4402d00800b4c001])) (.tip (readPivot 712 714 1 (-12) [] [0x4402d00800b24001])))
  (.tip (readPivot 134 574 1 (-24) [] [0x4202a008008f4001]))) (.fork (.tip (readPivot 189 195 1 12
  [] [0x340308e8202064c202d00800300002])) (.tip (readPivot 767 769 1 12 [] [0x4403300800c00001]))))
  (.fork (.fork (.tip (readPivot 52 113 1 (-12) [] [0x260184741010a40001])) (.tip (readPivot 561 214
  1 (-12) [0x1e018474101010c001] [0xd00c23a080866c01a0184741010b64002]))) (.fork (.tip (readPivot
  808 791 1 (-12) [0x740611d040405900e80800118002]
  [0x88060c20308e817a0c02705100c8840681d02a01800e08002])) (.tip (readPivot 849 279 1 12
  [0x1e810006e8082040018a022018474101010c003]
  [0x1100e48405a1d02401800d8004c0308e820219e00980611d0404336840541d02a0100026c004]))))) (.fork
  (.fork (.fork (.tip (readPivot 650 487 1 12 [] [0x1d03300800798001])) (.tip (readPivot 161 324 1
  24 [0x420308e818408000b20220184741010130002] [0xe817e0611d04053823a0500184741010e08002]))) (.fork
  (.tip (readPivot 681 683 1 (-12) [] [0x4402d00800aa8001])) (.tip (readPivot 516 520 1 12
  [0x1f0184741010170001] [0x420330e81680800581080cc0200207840541d036010006f8003])))) (.fork (.fork
  (.tip (readPivot 54 56 1 (-12) [] [0x4402d008000dc001])) (.tip (readPivot 841 673 1 (-24) [] [])))
  (.fork (.tip (readPivot 74 517 1 12 [] [0x4203300800810001])) (.tip (readPivot 270 272 1 12 []
  [0x440330080043c001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 891 896 1 (-12) []
  [])) (.tip (readPivot 461 171 1 12
  [0x42020010701100c23a08082000210100072008404001a002501847410101e4005]
  [0x330100074210150740a804001128806c4202a010002cce81980400155100d8840481d02a018000c4005,
  0x8405a1d]))) (.tip (readPivot 41 426 1 12 [] [0x1d033008006a4001]))) (.fork (.tip (readPivot 807
  809 1 12 [] [0x4403300800ca0001])) (.tip (readPivot 802 789 1 (-24)
  [0x420308e820206280840611d040408500fc080017c042020004e840621d0310100010c005]
  [0x880664202a0e81680c00679080cc3a06602000be80500611d040409e3a048018474101026c004])))) (.fork
  (.fork (.tip (readPivot 656 663 1 (-12) [0x210184741010040001]
  [0x740b402002968406c1d03601000a4c002])) (.tip (readPivot 306 437 1 (-6) [0x10408001e4001] [])))
  (.fork (.tip (readPivot 166 168 1 12 [] [0x440330080029c001])) (.tip (readPivot 753 755 1 12 []
  [0x4403300800bc8001]))))) (.fork (.fork (.fork (.tip (readPivot 813 815 1 (-12) []
  [0x4402d00800cb8001])) (.tip (readPivot 506 508 1 (-12) [] [0x4402d008007ec001]))) (.fork (.tip
  (readPivot 360 334 1 (-2) [0x8405e9d02fc1000154001] [0x890811c8874134847414c01902000d38001]))
  (.tip (readPivot 738 533 1 (-12)
  [0x20818474101036403e0308e820206300840611d040409e8405f1d02f810001a4004]
  [0x1080c63a05d02001729d02fc0c23a080a563100d83a0500284741010ac4003])))) (.fork (.fork (.tip
  (readPivot 407 643 1 12 [0x1040c23a080806201f81847410100b8002]
  [0x740a80308e820214c9d02d00800a08002])) (.tip (readPivot 594 596 1 (-12) []
  [0x4402d0080094c001]))) (.fork (.tip (readPivot 425 431 1 12 [] [])) (.tip (readPivot 601 781 1 12
  [0x4302000d001100c23a080818001f81847410101e4003]
  [0x460308e820219980980611d040432201600c23a08082d7100e48404b1d02e818002cc004]))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 494 496 1 (-12) [] [0x4402d008007bc001])) (.tip
  (readPivot 628 718 1 6 [0x4102000c000fc08001e4002]
  [0xe817e0402569080843a056020015a00740611d04040b301180c23a080812201a01847410100c4005]))) (.tip
  (readPivot 313 159 1 (-24) [0x1f0184741010138001] [0x1d03600800278001]))) (.fork (.tip (readPivot
  897 899 1 (-12) [] [0x4402d00800e08001])) (.tip (readPivot 688 690 1 (-12) []
  [0x4402d00800ac4001])))) (.fork (.fork (.tip (readPivot 58 402 1 12 [0x4202f80800040001]
  [0x740a80308e8202149c203300800644002])) (.tip (readPivot 560 562 1 12 [] [0x44033008008c4001])))
  (.fork (.tip (readPivot 615 300 1 (-12) [] [])) (.tip (readPivot 148 151 1 24
  [0x3f02000a100fc0800178002] [0x140184741010d38001]))))) (.fork (.fork (.fork (.tip (readPivot 7 23
  1 12 [] [0x42033008002f404c0308e8202008c202d00800028003])) (.tip (readPivot 873 875 1 12 []
  [0x4403300800da8001]))) (.fork (.tip (readPivot 604 417 1 (-12) [] [0x1d02d00800680001])) (.tip
  (readPivot 622 629 1 6 [0x82040013c01e01847410101a4002] [0x1080a23a051020017e9d031808009d0002]))))
  (.fork (.fork (.tip (readPivot 199 202 1 12 [] [0x4203300800324001])) (.tip (readPivot 621 623 1
  12 [] [0x44033008009b8001]))) (.fork (.tip (readPivot 642 502 1 12 [0x1f8184741010084001]
  [0x1080d83a06c02001429d033008007d4002])) (.tip (readPivot 428 224 1 (-12)
  [0x3f02000e701080c23a08081ae01f018474101033c003]
  [0x400300840481d024010009ba20150740a80508e820212b4203c0e81e00800394026018474101043c005,
  0x210168740b4])))))) (.fork (.fork (.fork (.fork (.tip (readPivot 3 11 1 12 []
  [0x1d03300800028001])) (.tip (readPivot 232 339 1 12
  [0x308e820203e807e0611d04040760104080014403f0308e820201c807c04000660210184741010090006, 0x3f]
  [0x740a80308e8202142c203c0e81e008004c1080a802001e93a07801000d19d02d00800548005]))) (.fork (.tip
  (readPivot 363 369 1 12 [] [])) (.tip (readPivot 757 456 1 12
  [0x3e0308e820206480680611d04040ba8405f1d02f810002c8003]
  [0x2f41423a080a4a7100d00308e8202129c20330080071ce817e0611d04051c43a0500184741010710006,
  0xe81860611d04052c6880611d])))) (.fork (.fork (.tip (readPivot 659 666 1 (-12) []
  [0x1d02d00800a64001])) (.tip (readPivot 443 708 1 (-12) [] [0x3a05a0100161c2036008006f8002])))
  (.fork (.tip (readPivot 164 326 1 12 [0x8204000d401f0184741010014002]
  [0x1100cc840541d02d0180029c001])) (.tip (readPivot 463 465 1 12 [] [0x4403300800740001])))))
  (.fork (.fork (.fork (.tip (readPivot 32 396 1 (-12) [] [0x260184741010758001])) (.tip (readPivot
  763 766 1 (-6) [0x2081847410101a4001] [0x1d03180800bf4001]))) (.fork (.tip (readPivot 567 281 1
  (-12) [] [])) (.tip (readPivot 458 307 1 (-6) [0x1080800278001]
  [0x1080ae3a063020017e9d02e808004c8002])))) (.fork (.fork (.tip (readPivot 608 744 1 6 [] []))
  (.tip (readPivot 446 711 2 24 [0x1e81847410102c8001]
  [0x210184740c204012c6840681d03a01000b1a1017e740bf04011c48405c1d02e01000710004]))) (.fork (.tip
  (readPivot 348 350 1 12 [] [0x4403300800574001])) (.tip (readPivot 141 143 1 (-12) []
  [0x4402d00800238001]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 814 906 1 (-12) [] [])) (.tip (readPivot 754 860 1 6
  [0x21010006c807c04001ac02201000630088040013c01401847410101a4005]
  [0x63080c102012748406a1d03f010009d00460308e8202117420390e81c808002640290184741010238009,
  0x1080be3a05f020097ec20290e814808005fb080bf02012b1880484202e0e81500c005]))) (.tip (readPivot 725
  727 1 12 [] [0x4403300800b58001]))) (.fork (.tip (readPivot 687 842 1 12 [0x1f818474101009c001]
  [0x1d02d00800d24001])) (.tip (readPivot 457 459 1 12 [] [0x4403300800728001])))) (.fork (.fork
  (.tip (readPivot 665 613 1 (-12) [] [])) (.tip (readPivot 155 183 1 24 [] [0x1d036008002d8001])))
  (.fork (.tip (readPivot 201 394 1 12 [0x104080014c001]
  [0xd00c23a08083a6740cc0200194880664202d01000080003])) (.tip (readPivot 498 669 1 (-12)
  [0x8204001b601f01847410102fa1017e740bd04000b200f808002bc004]
  [0x40423d3a05f8184741014710e81400611d04041c48805a420360e81680c002ca0140184741010430008,
  0x3a0618184741014b18e81680400538740f00308e820212980b00611d]))))) (.fork (.fork (.fork (.tip
  (readPivot 390 526 1 (-12) [0x208184741010024001] [0x1d03300800834001])) (.tip (readPivot 729 736
  1 4 [0x410200090010808001fc03f0308e820203e007e04000aa02081847410100b0005]
  [0x1100b4840661d02401800d3a201b0740a804003398405e1d02f01000ca0003]))) (.fork (.tip (readPivot 64
  490 1 12 [0x7e0611d04040398405f9d02fc1000084002] [0x740d80308e82021429d033008007a4002])) (.tip
  (readPivot 239 246 1 (-24)
  [0x3a080817c01e01847410102ec02c0308e820205d42030808002ca1018c740c6040009f010808001e8008,
  0x210100066807c0611d04040c900f00c2]
  [0x405253880781d02c01423a08084a602c01847410108f6101b0740d804001c78405a1d02d010006b0005,
  0x44030ce81760a11d])))) (.fork (.fork (.tip (readPivot 662 611 1 (-12) []
  [0x8405a1d02d01000a64001])) (.tip (readPivot 411 414 1 (-12) [0x3e0200084840631d031810001e4002]
  [0x8405401001b54202e8e81740800667080cc3a06602001914402a21015008002d601d01847410101a0005]))) (.fork
  (.tip (readPivot 103 105 1 12 [] [0x44033008001a0001])) (.tip (readPivot 86 88 1 12 []
  [0x440330080015c001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 592 328 1 (-12) []
  [])) (.tip (readPivot 142 535 1 12
  [0x1080c23a080820c01f018474101040003d02000e400f00c23a080818001c81847410101e4005]
  [0x295a1d02800c23a0808569080ba3a05d0200059c20330e819808001231009c840541d033018000c4006,
  0x420330e816808006a2740bc0308e82]))) (.tip (readPivot 541 117 1 4
  [0x21010003a80880611d04040558405f1d030810000b0003]
  [0x508e82021a700700611d040415d8405a1d02d010004fe10188740cc04000a1840621d031010001ec005,
  0x2201e074090]))) (.fork (.tip (readPivot 392 405 1 (-12) [0x82040008e02081847410100f0002]
  [0x740cc0200194880661d033010000d0002])) (.tip (readPivot 707 266 2 (-24)
  [0x88040017402181847410102c8002]
  [0x2601000b1a1018204024a710090840641d0360180094e10182740c104011c4840641d03201000710006,
  0x21017e740be04012c6840441d])))) (.fork (.fork (.tip (readPivot 467 474 1 6
  [0x410308e8202011007e0611d040401e01040800064003]
  [0xe81980400520740c602001d98405a1d02d01000758003])) (.tip (readPivot 588 590 1 12 []
  [0x4403300800934001]))) (.fork (.tip (readPivot 598 216 1 (-6) [] [])) (.tip (readPivot 581 583 1
  12 [] [0x4403300800918001]))))) (.fork (.fork (.fork (.tip (readPivot 27 657 1 (-12) []
  [0x4202d00800a40001])) (.tip (readPivot 726 732 1 (-12) [0x3d02000988405e1d02f0100010c002]
  [0x2201c9080cc3a054030019b420330e816808005b202601847410101ac003]))) (.fork (.tip (readPivot 182
  317 1 (-6) [] [0x140184741010e08001])) (.tip (readPivot 675 817 1 6
  [0x82040018c01e01847410101a4002] [0x4202a0e815008005fb100b4840541d02701800ac4002])))) (.fork
  (.fork (.tip (readPivot 398 67 1 12 [0x208184741010084001] [0x3a05401001429d03300800108002]))
  (.tip (readPivot 880 882 1 (-12) [] [0x4402d00800dc4001]))) (.fork (.tip (readPivot 689 309 1 (-6)
  [] [])) (.tip (readPivot 98 100 1 12 [] [0x440330080018c001]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 898 795 1 12 [] [])) (.tip (readPivot 99 716 1 (-12)
  [0x3f020010200fc080036404202000d600fc0800318004]
  [0x820402563100cc8407e1d03201800ac610168740cc040027401180c23a080846801d0184741010238007,
  0x4202d0e816808005fb100cc840661d03601800b24e81]))) (.tip (readPivot 49 585 1 6 [] []))) (.fork
  (.tip (readPivot 607 609 1 12 [] [0x4403300800980001])) (.tip (readPivot 256 156 1 12
  [0x21018474101010c001] [0x1d02d0080026c001])))) (.fork (.fork (.tip (readPivot 470 477 1 6
  [0x820611d040401000fc080003c002] [0x3a06601001499d03180800770002])) (.tip (readPivot 509 511 1 12
  [] [0x44033008007f8001]))) (.fork (.tip (readPivot 236 244 1 (-12) []
  [0x1d01847410108e8e81820611d04051be3a07001847410106f8003])) (.tip (readPivot 338 136 1 (-12)
  [0x7c04001be01f81000658088040010602081847410101b4004]
  [0x7a740f0020026700a00c23a0808408740f00308e82020fc420360e81b0080034002c018474101046c007,
  0x74090020034601600c23a08085]))))) (.fork (.fork (.fork (.tip (readPivot 469 471 1 (-12) []
  [0x4402d00800758001])) (.tip (readPivot 740 742 1 (-12) [] [0x4402d00800b94001]))) (.fork (.tip
  (readPivot 845 847 1 12 [] [0x4403300800d38001])) (.tip (readPivot 618 626 1 12
  [0x1f81847410103240410308e820205f00760611d04040ba8405e9d02f410002c8004]
  [0x1389d02fc0c23a080a4a7100fc3a056028474101094ce817c0611d04051c43a0580184741010710007,
  0x3a0620184741014b18e81c00611d04042c63a05a01])))) (.fork (.fork (.tip (readPivot 885 887 1 12 []
  [0x4403300800dd8001])) (.tip (readPivot 448 450 1 12 [] [0x4403300800704001]))) (.fork (.tip
  (readPivot 158 162 3 6 [0x840611d04040308405e9d030c10000b0002]
  [0x1080c63a063020009f9d03180800284002])) (.tip (readPivot 492 304 1 12
  [0x8404001c0021010006c007c04000cc01f818474101009c004]
  [0xb00611d040420701c00c23a080838203801847410106fa10182740c104011a6840641d03201000698008,
  0xe815004006920380184741010b0c0580308e820216000])))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 5 193 1 12 [] [0x1d03300800300001])) (.tip (readPivot 262 269 1 12
  [0x2081847410101e8001] [0x4203300800430001]))) (.fork (.tip (readPivot 17 30 1 12
  [0x208184741010108001] [0xe81680400192740b40308e82020604203300800050003])) (.tip (readPivot 697
  429 1 (-6) [0x1f01847410102e8001] [0x2201b0740a80508e82021299d02e808006b0002])))) (.fork (.fork
  (.tip (readPivot 521 523 1 12 [] [0x4403300800828001])) (.tip (readPivot 582 783 1 (-12)
  [0x7e0400144022018474101010c002]
  [0x1300c23a080866c01a0184741010c940340308e820215500b00611d040416e8405a1d02d010002b4005]))) (.fork
  (.tip (readPivot 501 551 1 12 [] [0x280308e82021a3420360e81b008003f002c0184741010680003])) (.tip
  (readPivot 566 568 1 (-12) [] [0x4402d008008dc001]))))) (.fork (.fork (.fork (.tip (readPivot 37
  237 1 12 [] [0x1d033008003b0001])) (.tip (readPivot 365 367 1 (-12) [] [0x4402d008005b8001])))
  (.fork (.tip (readPivot 315 320 1 12 [0x1f018474101008c001] [0x1d02d008004fc001])) (.tip
  (readPivot 863 865 1 (-12) [] [0x4402d00800d80001])))) (.fork (.fork (.tip (readPivot 66 549 1 12
  [] [0xd00c23a08083d80140184741010798002])) (.tip (readPivot 633 146 1 6 [0x1f81847410101e4001]
  [0x4203180800244001]))) (.fork (.tip (readPivot 69 547 1 (-12) [0x10808001d8001]
  [0x360e81b0080050a008018474101098210168740cc04001f501300c23a08083d2014018474101068c005, 0x42]))
  (.tip (readPivot 452 631 1 12 [0x3c02000cf0108080018c002]
  [0x980611d040430001600c23a08084dd10090840781d03c01800958003])))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readPivot 810 812 1 (-12) [] [0x4402d00800cac001])) (.tip (readPivot
  460 462 1 (-12) [] [0x4402d00800734001]))) (.tip (readPivot 652 616 1 (-12) []
  [0x1d02d0080099c001]))) (.fork (.tip (readPivot 692 35 1 6 [] [])) (.tip (readPivot 819 854 1 48
  [0x3c020009d0108080017c002] [0x220151080f03a06c030019e4403c0e812008002dc0380184741010278003]))))
  (.fork (.fork (.tip (readPivot 366 371 1 6 [] [])) (.tip (readPivot 172 174 1 (-12) []
  [0x4402d008002b4001]))) (.fork (.tip (readPivot 595 254 1 6 [] [])) (.tip (readPivot 578 580 1 12
  [] [0x440330080090c001]))))) (.fork (.fork (.fork (.tip (readPivot 10 25 1 12 []
  [0x4202d00800300001])) (.tip (readPivot 507 208 1 6 [0x8405f1d02f0100018c001] []))) (.fork (.tip
  (readPivot 31 33 1 12 [] [0x4403300800080001])) (.tip (readPivot 701 258 1 12
  [0x88040015c01f0184741010198002]
  [0xd0740e804001c1840619d030810046fa101e0740d004001be00a00c23a0808352038018474101058800a,
  0x980611d04042ec840610100961c203400800b0e10198740b404002c0840611d03081004706101])))) (.fork (.fork
  (.tip (readPivot 606 420 1 (-12) [] [0x1d02d0080068c001])) (.tip (readPivot 87 92 1 (-6)
  [0x2201847410101a4001] [0x8406c1d03601000bf4001]))) (.fork (.tip (readPivot 349 336 1 (-24)
  [0xe81880611d0404059840621d03101000130002] [0x211d04fc03f0401382847412000801000e08002])) (.tip
  (readPivot 558 212 1 12
  [0x10408003b803e02000e400f8080037003e0308e8202060007c040017a02281847410101e4006]
  [0xe84402a2101b00800225080de3a06f0200059c20304e81820802063100a8840701d032018000c400c,
  0x940611d04052b43a0700184741010ad210198740b404002468405a1d033010008c620199080d83a07203,
  0x680611d040434101180c23a080866601a0184741010b58e81])))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 62 484 1 (-12) [] [0x1d02d0080078c001])) (.tip (readPivot 832 834 1 12 []
  [0x4403300800d04001]))) (.fork (.tip (readPivot 106 108 1 (-12) [] [0x4402d008001ac001])) (.tip
  (readPivot 489 341 1 12 [0x1f010004180820611d040406701040800158003]
  [0x4202a0e81b008004ce0260184741010810002])))) (.fork (.fork (.tip (readPivot 473 479 1 (-12) []
  [0x1080b43a066020014b420330e819808003b801a0184741010644003])) (.tip (readPivot 129 894 1 (-12)
  [0x104080016c001] [0x700c23a080870a02c0184741010dec002]))) (.fork (.tip (readPivot 109 111 1 12 []
  [0x44033008001b8001])) (.tip (readPivot 587 127 1 12
  [0x10408003a003e02000cc00e80c23a080809801f0184741010110004]
  [0x4402d0e81680800161080a83a06c02000521d02d008001f8003]))))) (.fork (.fork (.fork (.tip (readPivot
  528 902 1 12 [] [0x1d03300800e14001])) (.tip (readPivot 874 877 1 12 [0x1080800138001]
  [0x4202a0e8150080067802601847410101ac002]))) (.fork (.tip (readPivot 589 322 2 72 [0xf40800100001]
  [0xb00611d040437b01080c23a080a65c0280184741010cba1017e740c104012508405c1d03201000940005, 0x0]))
  (.tip (readPivot 356 358 1 (-12) [] [0x4402d00800594001])))) (.fork (.fork (.tip (readPivot 543
  545 1 (-12) [] [0x4402d00800880001])) (.tip (readPivot 82 453 1 12 [0x1f818474101027c001]
  [0x1d02d00800710001]))) (.fork (.tip (readPivot 804 806 1 (-12) [] [0x4402d00800c94001])) (.tip
  (readPivot 147 149 1 (-12) [] [0x4402d00800250001]))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 525 910 1 (-24) [] [])) (.tip (readPivot 741 850 1 12
  [0x840611d040410600f00c23a080818001f81847410101e4003]
  [0x84741010ad210168740b404001128405d1d02e810002ce10198740cc04000918404e1d027010000c4007,
  0x4203300800d44e81780611d04052b43a05001]))) (.tip (readPivot 483 352 1 (-24)
  [0x2081847410101f403e0200045010408000cc003]
  [0x1100a8840481d02a018009800280308e82021009d0240080068c003]))) (.fork (.tip (readPivot 51 53 1 12
  [] [0x44033008000d0001])) (.tip (readPivot 554 556 1 12 [] [0x44033008008ac001])))) (.fork (.fork
  (.tip (readPivot 504 553 1 (-12) [] [])) (.tip (readPivot 836 382 1 12 [0x1f0184741010214001]
  [0x1d02d008005f4001]))) (.fork (.tip (readPivot 645 505 1 (-12) [] [0x1d02d008007e0001])) (.tip
  (readPivot 357 676 1 (-12) [] [0x420330e81980800600740b402002a33a0780184741010958003]))))) (.fork
  (.fork (.fork (.tip (readPivot 476 481 1 (-12) [] [])) (.tip (readPivot 176 121 1 12
  [0x1f8100037008404000d40270184741010014003]
  [0xb00611d040437600d00c23a0808415100d88405a1d0330180029c003]))) (.fork (.tip (readPivot 825 856 1
  12 [] [0x840541d03601000e08001])) (.tip (readPivot 530 292 1 12 []
  [0x280308e82021374202a0e81b008004ac02c0184741010728003])))) (.fork (.fork (.tip (readPivot 234 493
  1 (-12) [] [0x4202d008007b0001])) (.tip (readPivot 881 884 2 (-4) [0x820611d04040a100f80800154002]
  [0x2a2101b0080069d080b83a05c020018e80680611d040413f00f00c23a080814201e01847410101ec005, 0x44])))
  (.fork (.tip (readPivot 796 798 1 12 [] [0x4403300800c74001])) (.tip (readPivot 170 785 1 12
  [0x1f0100076807e04001c4023010006e8088040018a01f81000518084040010a024018474101010c007]
  [0x308e82020be80b00611d040416e880661d02d010002b61017e740bf040109b8404a1d0250100026c00a,
  0x7e04026c1100b8840721d02d01800d800340308e820219e00680611d04043258806c1d02a010008dc04c,
  0x2201])))))) (.fork (.fork (.fork (.fork (.tip (readPivot 206 660 1 12 [] [0x4203300800a4c001]))
  (.tip (readPivot 76 702 1 12 [0x1e018474101020c041020007201040c23a08080d801f01847410100f8004]
  [0x740b402002bd3a078018474101099c002]))) (.fork (.tip (readPivot 220 577 1 3 []
  [0x42030c0800900001])) (.tip (readPivot 597 599 1 12 [] [0x4403300800958001])))) (.fork (.fork
  (.tip (readPivot 886 889 1 36 [0xf4080006c001]
  [0x840721d02701000e1610182740bf040132e840641d02e01000cb8003])) (.tip (readPivot 354 45 1 (-6) []
  [0x260184741010430001]))) (.fork (.tip (readPivot 238 240 1 12 [] [0x44033008003bc001])) (.tip
  (readPivot 634 636 1 12 [] [0x44033008009ec001]))))) (.fork (.fork (.fork (.tip (readPivot 497 499
  1 12 [] [0x44033008007c8001])) (.tip (readPivot 422 302 1 24 [] []))) (.fork (.tip (readPivot 827
  829 1 (-12) [] [0x4402d00800cf0001])) (.tip (readPivot 419 294 1 (-24)
  [0x42020008301040c23a08080da020810003600820611d040406701040800158005]
  [0x3a06c01847410107e00280308e82020ddc203600800680003])))) (.fork (.fork (.tip (readPivot 410 412 1
  (-12) [] [0x4402d0080066c001])) (.tip (readPivot 84 90 1 (-12) [0x88040016c023018474101018c002]
  [0x8405f81009374403c21014074090060026e840721d03901000178003]))) (.fork (.tip (readPivot 824 826 1
  12 [] [0x4403300800ce4001])) (.tip (readPivot 557 559 1 (-12) [] [0x4402d008008b8001]))))))))))

end KnightMoveScan

end Knot
