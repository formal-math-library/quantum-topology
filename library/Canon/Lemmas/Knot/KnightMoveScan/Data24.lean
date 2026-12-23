/-
Data of the scan of the diagram with 38 crossings, part 24.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data23

/-!
# Data of the scan of the counterexample, part 24

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 37 to 37 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 37. -/
noncomputable def step37 : Step where
  points := [29, 73, 74, 75]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.tip
    ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88]))))
    (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))))) (.fork (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88]))
    (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip
    ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88]))))))
    (.fork (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork
    (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88]))
    (.tip ([0x4b972e54b9328e88]))))) (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip
    ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88]))))
    (.fork (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88]))
    (.tip ([0x4b972e54b9328e88]))))) (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip
    ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88]))))
    (.fork (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip
    ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972a54b9328e88])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972a54b9328e88])))) (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip
    ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88]))
    (.tip ([0x4b972e54b9328e88])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88]))
    (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88])) (.tip
    ([0x4b972e54b9328e88])))) (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip
    ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972e54b9328e88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip
    ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972a54b9328e88])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88]))
    (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip
    ([0x4b972e54b9328e88])))) (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip
    ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88]))
    (.tip ([0x4b972e54b9328e88]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88]))
    (.tip ([0x4b972a54b9328e88])))) (.fork (.fork (.tip ([0x4b972e54b9328e88])) (.tip
    ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972a54b9328e88])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip
    ([0x4b972e54b9328e88])))) (.fork (.fork (.tip ([0x4b972e54b9328e88])) (.tip
    ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972e54b9328e88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88]))
    (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip ([0x4b972e54b9328e88])) (.tip
    ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88]))
    (.tip ([0x4b972e54b9328e88])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88])) (.tip
    ([0x4b972a54b9328e88])))) (.fork (.fork (.tip ([0x4b972e54b9328e88])) (.tip
    ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88]))
    (.tip ([0x4b972e54b9328e88])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88]))
    (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip ([0x4b972e54b9328e88])) (.tip
    ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972a54b9328e88])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip
    ([0x4b972a54b9328e88])))) (.fork (.fork (.tip ([0x4b972e54b9328e88])) (.tip
    ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972a54b9328e88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972a54b9328e88])))) (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip
    ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip
    ([0x4b972e54b9328e88])) (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972e54b9328e88])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972a54b9328e88])) (.tip
    ([0x4b972a54b9328e88])))) (.fork (.fork (.tip ([0x4b972e54b9328e88])) (.tip
    ([0x4b972e54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88])) (.tip ([0x4b972a54b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88]))) (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972e54b9328e88])))) (.fork (.fork (.tip
    ([0x4b972a54b9328e88])) (.tip ([0x4b972a54b9328e88]))) (.fork (.tip ([0x4b972e54b9328e88]))
    (.tip ([0x4b972a54b9328e88])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.tip
    ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88]))))
    (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))))) (.fork (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88]))
    (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip
    ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88]))))))
    (.fork (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork
    (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88]))
    (.tip ([0x4b972a54a932ce88]))))) (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip
    ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88]))))
    (.fork (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88]))
    (.tip ([0x4b972a54a932ce88]))))) (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip
    ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88]))))
    (.fork (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip
    ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972e54a932ce88])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972e54a932ce88])))) (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip
    ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88]))
    (.tip ([0x4b972a54a932ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88]))
    (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88])) (.tip
    ([0x4b972a54a932ce88])))) (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip
    ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972a54a932ce88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip
    ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972e54a932ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88]))
    (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip
    ([0x4b972a54a932ce88])))) (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip
    ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88]))
    (.tip ([0x4b972a54a932ce88]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88]))
    (.tip ([0x4b972e54a932ce88])))) (.fork (.fork (.tip ([0x4b972a54a932ce88])) (.tip
    ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972e54a932ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip
    ([0x4b972a54a932ce88])))) (.fork (.fork (.tip ([0x4b972a54a932ce88])) (.tip
    ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972a54a932ce88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88]))
    (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip ([0x4b972a54a932ce88])) (.tip
    ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88]))
    (.tip ([0x4b972a54a932ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88])) (.tip
    ([0x4b972e54a932ce88])))) (.fork (.fork (.tip ([0x4b972a54a932ce88])) (.tip
    ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88]))
    (.tip ([0x4b972a54a932ce88])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88]))
    (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip ([0x4b972a54a932ce88])) (.tip
    ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972e54a932ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip
    ([0x4b972e54a932ce88])))) (.fork (.fork (.tip ([0x4b972a54a932ce88])) (.tip
    ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972e54a932ce88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972e54a932ce88])))) (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip
    ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip
    ([0x4b972a54a932ce88])) (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972a54a932ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972e54a932ce88])) (.tip
    ([0x4b972e54a932ce88])))) (.fork (.fork (.tip ([0x4b972a54a932ce88])) (.tip
    ([0x4b972a54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88])) (.tip ([0x4b972e54a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88]))) (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972a54a932ce88])))) (.fork (.fork (.tip
    ([0x4b972e54a932ce88])) (.tip ([0x4b972e54a932ce88]))) (.fork (.tip ([0x4b972a54a932ce88]))
    (.tip ([0x4b972e54a932ce88]))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 1536)) (.tip 768)) (.fork (.tip 384) (.tip 1152))) (.fork (.fork (.tip 192) (.tip 960))
    (.fork (.tip 576) (.tip 1344)))) (.fork (.fork (.fork (.tip 96) (.tip 864)) (.fork (.tip 480)
    (.tip 1248))) (.fork (.fork (.tip 288) (.tip 1056)) (.fork (.tip 672) (.tip 1440))))) (.fork
    (.fork (.fork (.fork (.tip 48) (.tip 816)) (.fork (.tip 432) (.tip 1200))) (.fork (.fork (.tip
    240) (.tip 1008)) (.fork (.tip 624) (.tip 1392)))) (.fork (.fork (.fork (.tip 144) (.tip 912))
    (.fork (.tip 528) (.tip 1296))) (.fork (.fork (.tip 336) (.tip 1104)) (.fork (.tip 720) (.tip
    1488)))))) (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 792)) (.fork (.tip 408) (.tip
    1176))) (.fork (.fork (.tip 216) (.tip 984)) (.fork (.tip 600) (.tip 1368)))) (.fork (.fork
    (.fork (.tip 120) (.tip 888)) (.fork (.tip 504) (.tip 1272))) (.fork (.fork (.tip 312) (.tip
    1080)) (.fork (.tip 696) (.tip 1464))))) (.fork (.fork (.fork (.fork (.tip 72) (.tip 840))
    (.fork (.tip 456) (.tip 1224))) (.fork (.fork (.tip 264) (.tip 1032)) (.fork (.tip 648) (.tip
    1416)))) (.fork (.fork (.fork (.tip 168) (.tip 936)) (.fork (.tip 552) (.tip 1320))) (.fork
    (.fork (.tip 360) (.tip 1128)) (.fork (.tip 744) (.tip 1512))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 12) (.tip 780)) (.fork (.tip 396) (.tip 1164))) (.fork (.fork (.tip 204)
    (.tip 972)) (.fork (.tip 588) (.tip 1356)))) (.fork (.fork (.fork (.tip 108) (.tip 876)) (.fork
    (.tip 492) (.tip 1260))) (.fork (.fork (.tip 300) (.tip 1068)) (.fork (.tip 684) (.tip 1452)))))
    (.fork (.fork (.fork (.fork (.tip 60) (.tip 828)) (.fork (.tip 444) (.tip 1212))) (.fork (.fork
    (.tip 252) (.tip 1020)) (.fork (.tip 636) (.tip 1404)))) (.fork (.fork (.fork (.tip 156) (.tip
    924)) (.fork (.tip 540) (.tip 1308))) (.fork (.fork (.tip 348) (.tip 1116)) (.fork (.tip 732)
    (.tip 1500)))))) (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip 804)) (.fork (.tip 420)
    (.tip 1188))) (.fork (.fork (.tip 228) (.tip 996)) (.fork (.tip 612) (.tip 1380)))) (.fork
    (.fork (.fork (.tip 132) (.tip 900)) (.fork (.tip 516) (.tip 1284))) (.fork (.fork (.tip 324)
    (.tip 1092)) (.fork (.tip 708) (.tip 1476))))) (.fork (.fork (.fork (.fork (.tip 84) (.tip 852))
    (.fork (.tip 468) (.tip 1236))) (.fork (.fork (.tip 276) (.tip 1044)) (.fork (.tip 660) (.tip
    1428)))) (.fork (.fork (.fork (.tip 180) (.tip 948)) (.fork (.tip 564) (.tip 1332))) (.fork
    (.fork (.tip 372) (.tip 1140)) (.fork (.tip 756) (.tip 1524)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 6) (.tip 774)) (.fork (.tip 390) (.tip 1158))) (.fork (.fork (.tip
    198) (.tip 966)) (.fork (.tip 582) (.tip 1350)))) (.fork (.fork (.fork (.tip 102) (.tip 870))
    (.fork (.tip 486) (.tip 1254))) (.fork (.fork (.tip 294) (.tip 1062)) (.fork (.tip 678) (.tip
    1446))))) (.fork (.fork (.fork (.fork (.tip 54) (.tip 822)) (.fork (.tip 438) (.tip 1206)))
    (.fork (.fork (.tip 246) (.tip 1014)) (.fork (.tip 630) (.tip 1398)))) (.fork (.fork (.fork
    (.tip 150) (.tip 918)) (.fork (.tip 534) (.tip 1302))) (.fork (.fork (.tip 342) (.tip 1110))
    (.fork (.tip 726) (.tip 1494)))))) (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip 798))
    (.fork (.tip 414) (.tip 1182))) (.fork (.fork (.tip 222) (.tip 990)) (.fork (.tip 606) (.tip
    1374)))) (.fork (.fork (.fork (.tip 126) (.tip 894)) (.fork (.tip 510) (.tip 1278))) (.fork
    (.fork (.tip 318) (.tip 1086)) (.fork (.tip 702) (.tip 1470))))) (.fork (.fork (.fork (.fork
    (.tip 78) (.tip 846)) (.fork (.tip 462) (.tip 1230))) (.fork (.fork (.tip 270) (.tip 1038))
    (.fork (.tip 654) (.tip 1422)))) (.fork (.fork (.fork (.tip 174) (.tip 942)) (.fork (.tip 558)
    (.tip 1326))) (.fork (.fork (.tip 366) (.tip 1134)) (.fork (.tip 750) (.tip 1518))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 786)) (.fork (.tip 402) (.tip 1170))) (.fork
    (.fork (.tip 210) (.tip 978)) (.fork (.tip 594) (.tip 1362)))) (.fork (.fork (.fork (.tip 114)
    (.tip 882)) (.fork (.tip 498) (.tip 1266))) (.fork (.fork (.tip 306) (.tip 1074)) (.fork (.tip
    690) (.tip 1458))))) (.fork (.fork (.fork (.fork (.tip 66) (.tip 834)) (.fork (.tip 450) (.tip
    1218))) (.fork (.fork (.tip 258) (.tip 1026)) (.fork (.tip 642) (.tip 1410)))) (.fork (.fork
    (.fork (.tip 162) (.tip 930)) (.fork (.tip 546) (.tip 1314))) (.fork (.fork (.tip 354) (.tip
    1122)) (.fork (.tip 738) (.tip 1506)))))) (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip
    810)) (.fork (.tip 426) (.tip 1194))) (.fork (.fork (.tip 234) (.tip 1002)) (.fork (.tip 618)
    (.tip 1386)))) (.fork (.fork (.fork (.tip 138) (.tip 906)) (.fork (.tip 522) (.tip 1290)))
    (.fork (.fork (.tip 330) (.tip 1098)) (.fork (.tip 714) (.tip 1482))))) (.fork (.fork (.fork
    (.fork (.tip 90) (.tip 858)) (.fork (.tip 474) (.tip 1242))) (.fork (.fork (.tip 282) (.tip
    1050)) (.fork (.tip 666) (.tip 1434)))) (.fork (.fork (.fork (.tip 186) (.tip 954)) (.fork (.tip
    570) (.tip 1338))) (.fork (.fork (.tip 378) (.tip 1146)) (.fork (.tip 762) (.tip 1530)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip 1540)) (.tip 770))
    (.fork (.tip 386) (.tip 1154))) (.fork (.fork (.tip 196) (.tip 964)) (.fork (.tip 580) (.tip
    1346)))) (.fork (.fork (.fork (.tip 100) (.tip 866)) (.fork (.tip 484) (.tip 1250))) (.fork
    (.fork (.tip 292) (.tip 1060)) (.fork (.tip 674) (.tip 1442))))) (.fork (.fork (.fork (.fork
    (.tip 52) (.tip 818)) (.fork (.tip 436) (.tip 1202))) (.fork (.fork (.tip 244) (.tip 1010))
    (.fork (.tip 628) (.tip 1394)))) (.fork (.fork (.fork (.tip 148) (.tip 916)) (.fork (.tip 530)
    (.tip 1298))) (.fork (.fork (.tip 338) (.tip 1106)) (.fork (.tip 724) (.tip 1492)))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 26) (.tip 794)) (.fork (.tip 410) (.tip 1178))) (.fork (.fork
    (.tip 218) (.tip 988)) (.fork (.tip 604) (.tip 1370)))) (.fork (.fork (.fork (.tip 124) (.tip
    890)) (.fork (.tip 506) (.tip 1276))) (.fork (.fork (.tip 314) (.tip 1082)) (.fork (.tip 698)
    (.tip 1468))))) (.fork (.fork (.fork (.fork (.tip 76) (.tip 844)) (.fork (.tip 458) (.tip
    1226))) (.fork (.fork (.tip 268) (.tip 1034)) (.fork (.tip 652) (.tip 1420)))) (.fork (.fork
    (.fork (.tip 172) (.tip 940)) (.fork (.tip 554) (.tip 1324))) (.fork (.fork (.tip 362) (.tip
    1130)) (.fork (.tip 746) (.tip 1516))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16)
    (.tip 782)) (.fork (.tip 398) (.tip 1168))) (.fork (.fork (.tip 208) (.tip 976)) (.fork (.tip
    592) (.tip 1358)))) (.fork (.fork (.fork (.tip 112) (.tip 880)) (.fork (.tip 496) (.tip 1264)))
    (.fork (.fork (.tip 302) (.tip 1072)) (.fork (.tip 688) (.tip 1454))))) (.fork (.fork (.fork
    (.fork (.tip 64) (.tip 830)) (.fork (.tip 448) (.tip 1214))) (.fork (.fork (.tip 256) (.tip
    1022)) (.fork (.tip 638) (.tip 1408)))) (.fork (.fork (.fork (.tip 160) (.tip 928)) (.fork (.tip
    542) (.tip 1312))) (.fork (.fork (.tip 350) (.tip 1118)) (.fork (.tip 734) (.tip 1502))))))
    (.fork (.fork (.fork (.fork (.fork (.tip 40) (.tip 806)) (.fork (.tip 422) (.tip 1190))) (.fork
    (.fork (.tip 232) (.tip 1000)) (.fork (.tip 616) (.tip 1382)))) (.fork (.fork (.fork (.tip 136)
    (.tip 904)) (.fork (.tip 518) (.tip 1288))) (.fork (.fork (.tip 328) (.tip 1094)) (.fork (.tip
    710) (.tip 1480))))) (.fork (.fork (.fork (.fork (.tip 88) (.tip 856)) (.fork (.tip 470) (.tip
    1238))) (.fork (.fork (.tip 280) (.tip 1046)) (.fork (.tip 664) (.tip 1430)))) (.fork (.fork
    (.fork (.tip 182) (.tip 952)) (.fork (.tip 568) (.tip 1336))) (.fork (.fork (.tip 376) (.tip
    1142)) (.fork (.tip 760) (.tip 1526)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 10) (.tip 778)) (.fork (.tip 394) (.tip 1162))) (.fork (.fork (.tip 200) (.tip 968))
    (.fork (.tip 584) (.tip 1352)))) (.fork (.fork (.fork (.tip 104) (.tip 872)) (.fork (.tip 490)
    (.tip 1256))) (.fork (.fork (.tip 296) (.tip 1064)) (.fork (.tip 680) (.tip 1450))))) (.fork
    (.fork (.fork (.fork (.tip 56) (.tip 826)) (.fork (.tip 440) (.tip 1208))) (.fork (.fork (.tip
    248) (.tip 1018)) (.fork (.tip 632) (.tip 1402)))) (.fork (.fork (.fork (.tip 154) (.tip 920))
    (.fork (.tip 538) (.tip 1304))) (.fork (.fork (.tip 346) (.tip 1114)) (.fork (.tip 728) (.tip
    1496)))))) (.fork (.fork (.fork (.fork (.fork (.tip 34) (.tip 802)) (.fork (.tip 418) (.tip
    1184))) (.fork (.fork (.tip 224) (.tip 994)) (.fork (.tip 608) (.tip 1376)))) (.fork (.fork
    (.fork (.tip 130) (.tip 896)) (.fork (.tip 514) (.tip 1280))) (.fork (.fork (.tip 320) (.tip
    1090)) (.fork (.tip 706) (.tip 1472))))) (.fork (.fork (.fork (.fork (.tip 80) (.tip 848))
    (.fork (.tip 466) (.tip 1234))) (.fork (.fork (.tip 272) (.tip 1042)) (.fork (.tip 656) (.tip
    1426)))) (.fork (.fork (.fork (.tip 176) (.tip 946)) (.fork (.tip 560) (.tip 1328))) (.fork
    (.fork (.tip 370) (.tip 1138)) (.fork (.tip 754) (.tip 1520))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 22) (.tip 790)) (.fork (.tip 406) (.tip 1172))) (.fork (.fork (.tip 212)
    (.tip 982)) (.fork (.tip 596) (.tip 1366)))) (.fork (.fork (.fork (.tip 118) (.tip 884)) (.fork
    (.tip 502) (.tip 1268))) (.fork (.fork (.tip 310) (.tip 1076)) (.fork (.tip 692) (.tip 1462)))))
    (.fork (.fork (.fork (.fork (.tip 68) (.tip 836)) (.fork (.tip 452) (.tip 1222))) (.fork (.fork
    (.tip 260) (.tip 1030)) (.fork (.tip 646) (.tip 1412)))) (.fork (.fork (.fork (.tip 164) (.tip
    932)) (.fork (.tip 550) (.tip 1316))) (.fork (.fork (.tip 358) (.tip 1126)) (.fork (.tip 740)
    (.tip 1510)))))) (.fork (.fork (.fork (.fork (.fork (.tip 44) (.tip 814)) (.fork (.tip 428)
    (.tip 1198))) (.fork (.fork (.tip 238) (.tip 1006)) (.fork (.tip 620) (.tip 1390)))) (.fork
    (.fork (.fork (.tip 142) (.tip 908)) (.fork (.tip 524) (.tip 1292))) (.fork (.fork (.tip 334)
    (.tip 1100)) (.fork (.tip 716) (.tip 1484))))) (.fork (.fork (.fork (.fork (.tip 92) (.tip 860))
    (.fork (.tip 478) (.tip 1246))) (.fork (.fork (.tip 284) (.tip 1052)) (.fork (.tip 668) (.tip
    1438)))) (.fork (.fork (.fork (.tip 190) (.tip 956)) (.fork (.tip 574) (.tip 1340))) (.fork
    (.fork (.tip 382) (.tip 1150)) (.fork (.tip 764) (.tip 1534)))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 0) (.tip 5458)) (.fork (.tip 2722) (.tip 8192))) (.fork (.fork (.tip 1360)
    (.tip 6832)) (.tip 4096))) (.fork (.fork (.fork (.tip 674) (.tip 6144)) (.tip 3410)) (.fork
    (.fork (.tip 2048) (.tip 7504)) (.tip 4784)))) (.fork (.fork (.fork (.fork (.tip 336) (.tip
    5794)) (.tip 3072)) (.fork (.fork (.tip 1712) (.tip 7168)) (.tip 4434))) (.fork (.fork (.fork
    (.tip 1024) (.tip 6482)) (.tip 3746)) (.fork (.fork (.tip 2384) (.tip 7856)) (.tip 5120)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 162) (.tip 5632)) (.tip 2898)) (.fork (.fork (.tip
    1536) (.tip 6992)) (.tip 4258))) (.fork (.fork (.fork (.tip 848) (.tip 6320)) (.tip 3584))
    (.fork (.fork (.tip 2210) (.tip 7680)) (.tip 4944)))) (.fork (.fork (.fork (.fork (.tip 512)
    (.tip 5970)) (.tip 3248)) (.fork (.fork (.tip 1874) (.tip 7344)) (.tip 4608))) (.fork (.fork
    (.fork (.tip 1200) (.tip 6656)) (.tip 3922)) (.fork (.fork (.tip 2560) (.tip 8018)) (.tip
    5282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 5538)) (.tip 2816)) (.fork
    (.fork (.tip 1456) (.tip 6912)) (.tip 4178))) (.fork (.fork (.fork (.tip 768) (.tip 6224)) (.tip
    3504)) (.fork (.fork (.tip 2130) (.tip 7586)) (.tip 4864)))) (.fork (.fork (.fork (.fork (.tip
    432) (.tip 5888)) (.tip 3152)) (.fork (.fork (.tip 1792) (.tip 7250)) (.tip 4528))) (.fork
    (.fork (.fork (.tip 1104) (.tip 6562)) (.tip 3840)) (.fork (.fork (.tip 2466) (.tip 7936)) (.tip
    5200))))) (.fork (.fork (.fork (.fork (.fork (.tip 256) (.tip 5712)) (.tip 2992)) (.fork (.fork
    (.tip 1618) (.tip 7088)) (.tip 4352))) (.fork (.fork (.fork (.tip 944) (.tip 6400)) (.tip 3664))
    (.fork (.fork (.tip 2304) (.tip 7762)) (.tip 5026)))) (.fork (.fork (.fork (.fork (.tip 592)
    (.tip 6050)) (.tip 3328)) (.fork (.fork (.tip 1954) (.tip 7424)) (.tip 4688))) (.fork (.fork
    (.fork (.tip 1280) (.tip 6736)) (.tip 4002)) (.fork (.fork (.tip 2640) (.tip 8112)) (.tip
    5376))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 34) (.tip 5504)) (.tip 2770))
    (.fork (.fork (.tip 1408) (.tip 6864)) (.tip 4130))) (.fork (.fork (.fork (.tip 720) (.tip
    6178)) (.tip 3456)) (.fork (.fork (.tip 2082) (.tip 7552)) (.tip 4816)))) (.fork (.fork (.fork
    (.fork (.tip 384) (.tip 5842)) (.tip 3120)) (.fork (.fork (.tip 1744) (.tip 7216)) (.tip 4480)))
    (.fork (.fork (.fork (.tip 1072) (.tip 6528)) (.tip 3794)) (.fork (.fork (.tip 2432) (.tip
    7888)) (.tip 5168))))) (.fork (.fork (.fork (.fork (.fork (.tip 208) (.tip 5680)) (.tip 2944))
    (.fork (.fork (.tip 1584) (.tip 7040)) (.tip 4306))) (.fork (.fork (.fork (.tip 896) (.tip
    6354)) (.tip 3632)) (.fork (.fork (.tip 2258) (.tip 7714)) (.tip 4992)))) (.fork (.fork (.fork
    (.fork (.tip 560) (.tip 6016)) (.tip 3280)) (.fork (.fork (.tip 1920) (.tip 7378)) (.tip 4656)))
    (.fork (.fork (.fork (.tip 1232) (.tip 6704)) (.tip 3968)) (.fork (.fork (.tip 2594) (.tip
    8064)) (.tip 5328)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 128) (.tip 5586)) (.tip
    2850)) (.fork (.fork (.tip 1488) (.tip 6960)) (.tip 4224))) (.fork (.fork (.fork (.tip 802)
    (.tip 6272)) (.tip 3536)) (.fork (.fork (.tip 2176) (.tip 7634)) (.tip 4912)))) (.fork (.fork
    (.fork (.fork (.tip 464) (.tip 5922)) (.tip 3200)) (.fork (.fork (.tip 1826) (.tip 7296)) (.tip
    4560))) (.fork (.fork (.fork (.tip 1152) (.tip 6610)) (.tip 3888)) (.fork (.fork (.tip 2514)
    (.tip 7984)) (.tip 5248))))) (.fork (.fork (.fork (.fork (.fork (.tip 304) (.tip 5760)) (.tip
    3024)) (.fork (.fork (.tip 1664) (.tip 7120)) (.tip 4386))) (.fork (.fork (.fork (.tip 978)
    (.tip 6448)) (.tip 3712)) (.fork (.fork (.tip 2352) (.tip 7808)) (.tip 5072)))) (.fork (.fork
    (.fork (.fork (.tip 640) (.tip 6098)) (.tip 3376)) (.fork (.fork (.tip 2000) (.tip 7458)) (.tip
    4736))) (.fork (.fork (.fork (.tip 1328) (.tip 6784)) (.tip 4048)) (.fork (.fork (.tip 2688)
    (.tip 8146)) (.tip 5410)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    16) (.tip 5474)) (.fork (.tip 2752) (.tip 8208))) (.fork (.fork (.tip 1392) (.tip 6848)) (.tip
    4114))) (.fork (.fork (.fork (.tip 704) (.tip 6162)) (.tip 3426)) (.fork (.fork (.tip 2066)
    (.tip 7536)) (.tip 4800)))) (.fork (.fork (.fork (.fork (.tip 368) (.tip 5824)) (.tip 3088))
    (.fork (.fork (.tip 1728) (.tip 7186)) (.tip 4464))) (.fork (.fork (.fork (.tip 1040) (.tip
    6498)) (.tip 3776)) (.fork (.fork (.tip 2416) (.tip 7872)) (.tip 5136))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 192) (.tip 5648)) (.tip 2914)) (.fork (.fork (.tip 1552) (.tip 7024)) (.tip
    4288))) (.fork (.fork (.fork (.tip 880) (.tip 6336)) (.tip 3602)) (.fork (.fork (.tip 2240)
    (.tip 7698)) (.tip 4976)))) (.fork (.fork (.fork (.fork (.tip 528) (.tip 5986)) (.tip 3264))
    (.fork (.fork (.tip 1890) (.tip 7360)) (.tip 4626))) (.fork (.fork (.fork (.tip 1216) (.tip
    6674)) (.tip 3952)) (.fork (.fork (.tip 2576) (.tip 8034)) (.tip 5312)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 98) (.tip 5568)) (.tip 2834)) (.fork (.fork (.tip 1472) (.tip 6930))
    (.tip 4194))) (.fork (.fork (.fork (.tip 784) (.tip 6256)) (.tip 3520)) (.fork (.fork (.tip
    2146) (.tip 7616)) (.tip 4880)))) (.fork (.fork (.fork (.fork (.tip 448) (.tip 5906)) (.tip
    3184)) (.fork (.fork (.tip 1810) (.tip 7266)) (.tip 4544))) (.fork (.fork (.fork (.tip 1136)
    (.tip 6592)) (.tip 3856)) (.fork (.fork (.tip 2496) (.tip 7952)) (.tip 5218))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 272) (.tip 5744)) (.tip 3008)) (.fork (.fork (.tip 1634) (.tip 7104))
    (.tip 4370))) (.fork (.fork (.fork (.tip 960) (.tip 6418)) (.tip 3696)) (.fork (.fork (.tip
    2320) (.tip 7778)) (.tip 5056)))) (.fork (.fork (.fork (.fork (.tip 610) (.tip 6080)) (.tip
    3344)) (.fork (.fork (.tip 1984) (.tip 7442)) (.tip 4720))) (.fork (.fork (.fork (.tip 1296)
    (.tip 6768)) (.tip 4032)) (.fork (.fork (.tip 2658) (.tip 8128)) (.tip 5394))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip 5522)) (.tip 2800)) (.fork (.fork (.tip 1424)
    (.tip 6896)) (.tip 4160))) (.fork (.fork (.fork (.tip 738) (.tip 6208)) (.tip 3472)) (.fork
    (.fork (.tip 2112) (.tip 7568)) (.tip 4848)))) (.fork (.fork (.fork (.fork (.tip 400) (.tip
    5872)) (.tip 3136)) (.fork (.fork (.tip 1762) (.tip 7232)) (.tip 4496))) (.fork (.fork (.fork
    (.tip 1088) (.tip 6546)) (.tip 3824)) (.fork (.fork (.tip 2450) (.tip 7920)) (.tip 5184)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 240) (.tip 5696)) (.tip 2962)) (.fork (.fork (.tip
    1600) (.tip 7056)) (.tip 4322))) (.fork (.fork (.fork (.tip 912) (.tip 6370)) (.tip 3648))
    (.fork (.fork (.tip 2288) (.tip 7744)) (.tip 5008)))) (.fork (.fork (.fork (.fork (.tip 576)
    (.tip 6034)) (.tip 3312)) (.fork (.fork (.tip 1938) (.tip 7394)) (.tip 4672))) (.fork (.fork
    (.fork (.tip 1250) (.tip 6720)) (.tip 3986)) (.fork (.fork (.tip 2624) (.tip 8080)) (.tip
    5346)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 146) (.tip 5616)) (.tip 2880)) (.fork
    (.fork (.tip 1520) (.tip 6976)) (.tip 4242))) (.fork (.fork (.fork (.tip 832) (.tip 6290)) (.tip
    3568)) (.fork (.fork (.tip 2194) (.tip 7650)) (.tip 4928)))) (.fork (.fork (.fork (.fork (.tip
    496) (.tip 5952)) (.tip 3216)) (.fork (.fork (.tip 1856) (.tip 7314)) (.tip 4592))) (.fork
    (.fork (.fork (.tip 1170) (.tip 6626)) (.tip 3904)) (.fork (.fork (.tip 2530) (.tip 8000)) (.tip
    5264))))) (.fork (.fork (.fork (.fork (.fork (.tip 320) (.tip 5778)) (.tip 3042)) (.fork (.fork
    (.tip 1682) (.tip 7152)) (.tip 4416))) (.fork (.fork (.fork (.tip 994) (.tip 6464)) (.tip 3730))
    (.fork (.fork (.tip 2368) (.tip 7824)) (.tip 5104)))) (.fork (.fork (.fork (.fork (.tip 656)
    (.tip 6114)) (.tip 3392)) (.fork (.fork (.tip 2018) (.tip 7488)) (.tip 4754))) (.fork (.fork
    (.fork (.tip 1344) (.tip 6800)) (.tip 4080)) (.fork (.fork (.tip 2706) (.tip 8162)) (.tip
    5440))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip
    5472)) (.fork (.tip 2736) (.tip 8194))) (.fork (.fork (.tip 1376) (.tip 6834)) (.tip 4112)))
    (.fork (.fork (.fork (.tip 688) (.tip 6160)) (.tip 3424)) (.fork (.fork (.tip 2064) (.tip 7520))
    (.tip 4786)))) (.fork (.fork (.fork (.fork (.tip 352) (.tip 5808)) (.tip 3074)) (.fork (.fork
    (.tip 1714) (.tip 7184)) (.tip 4448))) (.fork (.fork (.fork (.tip 1026) (.tip 6496)) (.tip
    3760)) (.fork (.fork (.tip 2400) (.tip 7858)) (.tip 5122))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 176) (.tip 5634)) (.tip 2912)) (.fork (.fork (.tip 1538) (.tip 7008)) (.tip 4272))) (.fork
    (.fork (.fork (.tip 864) (.tip 6322)) (.tip 3600)) (.fork (.fork (.tip 2224) (.tip 7696)) (.tip
    4960)))) (.fork (.fork (.fork (.fork (.tip 514) (.tip 5984)) (.tip 3250)) (.fork (.fork (.tip
    1888) (.tip 7346)) (.tip 4624))) (.fork (.fork (.fork (.tip 1202) (.tip 6672)) (.tip 3936))
    (.fork (.fork (.tip 2562) (.tip 8032)) (.tip 5296)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 96) (.tip 5552)) (.tip 2832)) (.fork (.fork (.tip 1458) (.tip 6928)) (.tip 4192)))
    (.fork (.fork (.fork (.tip 770) (.tip 6240)) (.tip 3506)) (.fork (.fork (.tip 2144) (.tip 7600))
    (.tip 4866)))) (.fork (.fork (.fork (.fork (.tip 434) (.tip 5904)) (.tip 3168)) (.fork (.fork
    (.tip 1808) (.tip 7264)) (.tip 4530))) (.fork (.fork (.fork (.tip 1120) (.tip 6576)) (.tip
    3842)) (.fork (.fork (.tip 2480) (.tip 7938)) (.tip 5216))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 258) (.tip 5728)) (.tip 2994)) (.fork (.fork (.tip 1632) (.tip 7090)) (.tip 4368))) (.fork
    (.fork (.fork (.tip 946) (.tip 6416)) (.tip 3680)) (.fork (.fork (.tip 2306) (.tip 7776)) (.tip
    5040)))) (.fork (.fork (.fork (.fork (.tip 608) (.tip 6064)) (.tip 3330)) (.fork (.fork (.tip
    1968) (.tip 7440)) (.tip 4704))) (.fork (.fork (.fork (.tip 1282) (.tip 6752)) (.tip 4016))
    (.fork (.fork (.tip 2656) (.tip 8114)) (.tip 5392))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 48) (.tip 5520)) (.tip 2784)) (.fork (.fork (.tip 1410) (.tip 6880)) (.tip
    4144))) (.fork (.fork (.fork (.tip 736) (.tip 6192)) (.tip 3458)) (.fork (.fork (.tip 2096)
    (.tip 7554)) (.tip 4832)))) (.fork (.fork (.fork (.fork (.tip 386) (.tip 5856)) (.tip 3122))
    (.fork (.fork (.tip 1760) (.tip 7218)) (.tip 4482))) (.fork (.fork (.fork (.tip 1074) (.tip
    6544)) (.tip 3808)) (.fork (.fork (.tip 2448) (.tip 7904)) (.tip 5170))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 224) (.tip 5682)) (.tip 2960)) (.fork (.fork (.tip 1586) (.tip 7042)) (.tip
    4320))) (.fork (.fork (.fork (.tip 898) (.tip 6368)) (.tip 3634)) (.fork (.fork (.tip 2272)
    (.tip 7728)) (.tip 4994)))) (.fork (.fork (.fork (.fork (.tip 562) (.tip 6032)) (.tip 3296))
    (.fork (.fork (.tip 1936) (.tip 7392)) (.tip 4658))) (.fork (.fork (.fork (.tip 1248) (.tip
    6706)) (.tip 3984)) (.fork (.fork (.tip 2608) (.tip 8066)) (.tip 5344)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 144) (.tip 5600)) (.tip 2864)) (.fork (.fork (.tip 1504) (.tip 6962))
    (.tip 4240))) (.fork (.fork (.fork (.tip 816) (.tip 6288)) (.tip 3552)) (.fork (.fork (.tip
    2192) (.tip 7648)) (.tip 4914)))) (.fork (.fork (.fork (.fork (.tip 480) (.tip 5936)) (.tip
    3202)) (.fork (.fork (.tip 1840) (.tip 7312)) (.tip 4576))) (.fork (.fork (.fork (.tip 1168)
    (.tip 6624)) (.tip 3890)) (.fork (.fork (.tip 2528) (.tip 7986)) (.tip 5250))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 306) (.tip 5776)) (.tip 3040)) (.fork (.fork (.tip 1680) (.tip 7136))
    (.tip 4400))) (.fork (.fork (.fork (.tip 992) (.tip 6450)) (.tip 3728)) (.fork (.fork (.tip
    2354) (.tip 7810)) (.tip 5088)))) (.fork (.fork (.fork (.fork (.tip 642) (.tip 6112)) (.tip
    3378)) (.fork (.fork (.tip 2016) (.tip 7472)) (.tip 4752))) (.fork (.fork (.fork (.tip 1330)
    (.tip 6786)) (.tip 4064)) (.fork (.fork (.tip 2704) (.tip 8160)) (.tip 5424)))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip 5488)) (.tip 2768)) (.fork
    (.fork (.tip 1394) (.tip 6850)) (.tip 4128))) (.fork (.fork (.fork (.tip 706) (.tip 6176)) (.tip
    3440)) (.fork (.fork (.tip 2080) (.tip 7538)) (.tip 4802)))) (.fork (.fork (.fork (.fork (.tip
    370) (.tip 5840)) (.tip 3104)) (.fork (.fork (.tip 1730) (.tip 7200)) (.tip 4466))) (.fork
    (.fork (.fork (.tip 1056) (.tip 6512)) (.tip 3792)) (.fork (.fork (.tip 2418) (.tip 7874)) (.tip
    5152))))) (.fork (.fork (.fork (.fork (.fork (.tip 194) (.tip 5664)) (.tip 2928)) (.fork (.fork
    (.tip 1568) (.tip 7026)) (.tip 4304))) (.fork (.fork (.fork (.tip 882) (.tip 6352)) (.tip 3616))
    (.fork (.fork (.tip 2256) (.tip 7712)) (.tip 4978)))) (.fork (.fork (.fork (.fork (.tip 544)
    (.tip 6000)) (.tip 3266)) (.fork (.fork (.tip 1904) (.tip 7376)) (.tip 4640))) (.fork (.fork
    (.fork (.tip 1218) (.tip 6688)) (.tip 3954)) (.fork (.fork (.tip 2592) (.tip 8048)) (.tip
    5314)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112) (.tip 5584)) (.tip 2848)) (.fork
    (.fork (.tip 1474) (.tip 6944)) (.tip 4208))) (.fork (.fork (.fork (.tip 800) (.tip 6258)) (.tip
    3522)) (.fork (.fork (.tip 2160) (.tip 7632)) (.tip 4896)))) (.fork (.fork (.fork (.fork (.tip
    450) (.tip 5920)) (.tip 3186)) (.fork (.fork (.tip 1824) (.tip 7280)) (.tip 4546))) (.fork
    (.fork (.fork (.tip 1138) (.tip 6608)) (.tip 3872)) (.fork (.fork (.tip 2512) (.tip 7968)) (.tip
    5232))))) (.fork (.fork (.fork (.fork (.fork (.tip 288) (.tip 5746)) (.tip 3010)) (.fork (.fork
    (.tip 1648) (.tip 7106)) (.tip 4384))) (.fork (.fork (.fork (.tip 976) (.tip 6432)) (.tip 3698))
    (.fork (.fork (.tip 2336) (.tip 7792)) (.tip 5058)))) (.fork (.fork (.fork (.fork (.tip 624)
    (.tip 6096)) (.tip 3360)) (.fork (.fork (.tip 1986) (.tip 7456)) (.tip 4722))) (.fork (.fork
    (.fork (.tip 1312) (.tip 6770)) (.tip 4034)) (.fork (.fork (.tip 2672) (.tip 8144)) (.tip
    5408))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 66) (.tip 5536)) (.tip 2802))
    (.fork (.fork (.tip 1440) (.tip 6898)) (.tip 4176))) (.fork (.fork (.fork (.tip 752) (.tip
    6210)) (.tip 3488)) (.fork (.fork (.tip 2128) (.tip 7584)) (.tip 4850)))) (.fork (.fork (.fork
    (.fork (.tip 416) (.tip 5874)) (.tip 3138)) (.fork (.fork (.tip 1776) (.tip 7248)) (.tip 4512)))
    (.fork (.fork (.fork (.tip 1090) (.tip 6560)) (.tip 3826)) (.fork (.fork (.tip 2464) (.tip
    7922)) (.tip 5186))))) (.fork (.fork (.fork (.fork (.fork (.tip 242) (.tip 5698)) (.tip 2976))
    (.fork (.fork (.tip 1616) (.tip 7072)) (.tip 4336))) (.fork (.fork (.fork (.tip 928) (.tip
    6384)) (.tip 3650)) (.fork (.fork (.tip 2290) (.tip 7760)) (.tip 5024)))) (.fork (.fork (.fork
    (.fork (.tip 578) (.tip 6048)) (.tip 3314)) (.fork (.fork (.tip 1952) (.tip 7408)) (.tip 4674)))
    (.fork (.fork (.fork (.tip 1264) (.tip 6722)) (.tip 4000)) (.fork (.fork (.tip 2626) (.tip
    8096)) (.tip 5360)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip 5618)) (.tip
    2896)) (.fork (.fork (.tip 1522) (.tip 6978)) (.tip 4256))) (.fork (.fork (.fork (.tip 834)
    (.tip 6304)) (.tip 3570)) (.fork (.fork (.tip 2208) (.tip 7664)) (.tip 4930)))) (.fork (.fork
    (.fork (.fork (.tip 498) (.tip 5968)) (.tip 3232)) (.fork (.fork (.tip 1872) (.tip 7328)) (.tip
    4594))) (.fork (.fork (.fork (.tip 1184) (.tip 6640)) (.tip 3920)) (.fork (.fork (.tip 2544)
    (.tip 8016)) (.tip 5280))))) (.fork (.fork (.fork (.fork (.fork (.tip 322) (.tip 5792)) (.tip
    3056)) (.fork (.fork (.tip 1696) (.tip 7154)) (.tip 4432))) (.fork (.fork (.fork (.tip 1008)
    (.tip 6480)) (.tip 3744)) (.fork (.fork (.tip 2370) (.tip 7840)) (.tip 5106)))) (.fork (.fork
    (.fork (.fork (.tip 672) (.tip 6128)) (.tip 3408)) (.fork (.fork (.tip 2032) (.tip 7490)) (.tip
    4768))) (.fork (.fork (.fork (.tip 1346) (.tip 6816)) (.tip 4082)) (.fork (.fork (.tip 2720)
    (.tip 8176)) (.tip 5456)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 1) (.tip 5459)) (.fork (.tip 2723) (.tip 8193))) (.fork (.fork (.tip 1361) (.tip
    6833)) (.tip 4097))) (.fork (.fork (.fork (.tip 675) (.tip 6145)) (.tip 3411)) (.fork (.fork
    (.tip 2049) (.tip 7505)) (.tip 4785)))) (.fork (.fork (.fork (.fork (.tip 337) (.tip 5795))
    (.tip 3073)) (.fork (.fork (.tip 1713) (.tip 7169)) (.tip 4435))) (.fork (.fork (.fork (.tip
    1025) (.tip 6483)) (.tip 3747)) (.fork (.fork (.tip 2385) (.tip 7857)) (.tip 5121))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 163) (.tip 5633)) (.tip 2899)) (.fork (.fork (.tip 1537) (.tip
    6993)) (.tip 4259))) (.fork (.fork (.fork (.tip 849) (.tip 6321)) (.tip 3585)) (.fork (.fork
    (.tip 2211) (.tip 7681)) (.tip 4945)))) (.fork (.fork (.fork (.fork (.tip 513) (.tip 5971))
    (.tip 3249)) (.fork (.fork (.tip 1875) (.tip 7345)) (.tip 4609))) (.fork (.fork (.fork (.tip
    1201) (.tip 6657)) (.tip 3923)) (.fork (.fork (.tip 2561) (.tip 8019)) (.tip 5283)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 81) (.tip 5539)) (.tip 2817)) (.fork (.fork (.tip 1457)
    (.tip 6913)) (.tip 4179))) (.fork (.fork (.fork (.tip 769) (.tip 6225)) (.tip 3505)) (.fork
    (.fork (.tip 2131) (.tip 7587)) (.tip 4865)))) (.fork (.fork (.fork (.fork (.tip 433) (.tip
    5889)) (.tip 3153)) (.fork (.fork (.tip 1793) (.tip 7251)) (.tip 4529))) (.fork (.fork (.fork
    (.tip 1105) (.tip 6563)) (.tip 3841)) (.fork (.fork (.tip 2467) (.tip 7937)) (.tip 5201)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 257) (.tip 5713)) (.tip 2993)) (.fork (.fork (.tip
    1619) (.tip 7089)) (.tip 4353))) (.fork (.fork (.fork (.tip 945) (.tip 6401)) (.tip 3665))
    (.fork (.fork (.tip 2305) (.tip 7763)) (.tip 5027)))) (.fork (.fork (.fork (.fork (.tip 593)
    (.tip 6051)) (.tip 3329)) (.fork (.fork (.tip 1955) (.tip 7425)) (.tip 4689))) (.fork (.fork
    (.fork (.tip 1281) (.tip 6737)) (.tip 4003)) (.fork (.fork (.tip 2641) (.tip 8113)) (.tip
    5377))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 35) (.tip 5505)) (.tip 2771))
    (.fork (.fork (.tip 1409) (.tip 6865)) (.tip 4131))) (.fork (.fork (.fork (.tip 721) (.tip
    6179)) (.tip 3457)) (.fork (.fork (.tip 2083) (.tip 7553)) (.tip 4817)))) (.fork (.fork (.fork
    (.fork (.tip 385) (.tip 5843)) (.tip 3121)) (.fork (.fork (.tip 1745) (.tip 7217)) (.tip 4481)))
    (.fork (.fork (.fork (.tip 1073) (.tip 6529)) (.tip 3795)) (.fork (.fork (.tip 2433) (.tip
    7889)) (.tip 5169))))) (.fork (.fork (.fork (.fork (.fork (.tip 209) (.tip 5681)) (.tip 2945))
    (.fork (.fork (.tip 1585) (.tip 7041)) (.tip 4307))) (.fork (.fork (.fork (.tip 897) (.tip
    6355)) (.tip 3633)) (.fork (.fork (.tip 2259) (.tip 7715)) (.tip 4993)))) (.fork (.fork (.fork
    (.fork (.tip 561) (.tip 6017)) (.tip 3281)) (.fork (.fork (.tip 1921) (.tip 7379)) (.tip 4657)))
    (.fork (.fork (.fork (.tip 1233) (.tip 6705)) (.tip 3969)) (.fork (.fork (.tip 2595) (.tip
    8065)) (.tip 5329)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 129) (.tip 5587)) (.tip
    2851)) (.fork (.fork (.tip 1489) (.tip 6961)) (.tip 4225))) (.fork (.fork (.fork (.tip 803)
    (.tip 6273)) (.tip 3537)) (.fork (.fork (.tip 2177) (.tip 7635)) (.tip 4913)))) (.fork (.fork
    (.fork (.fork (.tip 465) (.tip 5923)) (.tip 3201)) (.fork (.fork (.tip 1827) (.tip 7297)) (.tip
    4561))) (.fork (.fork (.fork (.tip 1153) (.tip 6611)) (.tip 3889)) (.fork (.fork (.tip 2515)
    (.tip 7985)) (.tip 5249))))) (.fork (.fork (.fork (.fork (.fork (.tip 305) (.tip 5761)) (.tip
    3025)) (.fork (.fork (.tip 1665) (.tip 7121)) (.tip 4387))) (.fork (.fork (.fork (.tip 979)
    (.tip 6449)) (.tip 3713)) (.fork (.fork (.tip 2353) (.tip 7809)) (.tip 5073)))) (.fork (.fork
    (.fork (.fork (.tip 641) (.tip 6099)) (.tip 3377)) (.fork (.fork (.tip 2001) (.tip 7459)) (.tip
    4737))) (.fork (.fork (.fork (.tip 1329) (.tip 6785)) (.tip 4049)) (.fork (.fork (.tip 2689)
    (.tip 8147)) (.tip 5411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    17) (.tip 5475)) (.fork (.tip 2753) (.tip 8209))) (.fork (.fork (.tip 1393) (.tip 6849)) (.tip
    4115))) (.fork (.fork (.fork (.tip 705) (.tip 6163)) (.tip 3427)) (.fork (.fork (.tip 2067)
    (.tip 7537)) (.tip 4801)))) (.fork (.fork (.fork (.fork (.tip 369) (.tip 5825)) (.tip 3089))
    (.fork (.fork (.tip 1729) (.tip 7187)) (.tip 4465))) (.fork (.fork (.fork (.tip 1041) (.tip
    6499)) (.tip 3777)) (.fork (.fork (.tip 2417) (.tip 7873)) (.tip 5137))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 193) (.tip 5649)) (.tip 2915)) (.fork (.fork (.tip 1553) (.tip 7025)) (.tip
    4289))) (.fork (.fork (.fork (.tip 881) (.tip 6337)) (.tip 3603)) (.fork (.fork (.tip 2241)
    (.tip 7699)) (.tip 4977)))) (.fork (.fork (.fork (.fork (.tip 529) (.tip 5987)) (.tip 3265))
    (.fork (.fork (.tip 1891) (.tip 7361)) (.tip 4627))) (.fork (.fork (.fork (.tip 1217) (.tip
    6675)) (.tip 3953)) (.fork (.fork (.tip 2577) (.tip 8035)) (.tip 5313)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 99) (.tip 5569)) (.tip 2835)) (.fork (.fork (.tip 1473) (.tip 6931))
    (.tip 4195))) (.fork (.fork (.fork (.tip 785) (.tip 6257)) (.tip 3521)) (.fork (.fork (.tip
    2147) (.tip 7617)) (.tip 4881)))) (.fork (.fork (.fork (.fork (.tip 449) (.tip 5907)) (.tip
    3185)) (.fork (.fork (.tip 1811) (.tip 7267)) (.tip 4545))) (.fork (.fork (.fork (.tip 1137)
    (.tip 6593)) (.tip 3857)) (.fork (.fork (.tip 2497) (.tip 7953)) (.tip 5219))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 273) (.tip 5745)) (.tip 3009)) (.fork (.fork (.tip 1635) (.tip 7105))
    (.tip 4371))) (.fork (.fork (.fork (.tip 961) (.tip 6419)) (.tip 3697)) (.fork (.fork (.tip
    2321) (.tip 7779)) (.tip 5057)))) (.fork (.fork (.fork (.fork (.tip 611) (.tip 6081)) (.tip
    3345)) (.fork (.fork (.tip 1985) (.tip 7443)) (.tip 4721))) (.fork (.fork (.fork (.tip 1297)
    (.tip 6769)) (.tip 4033)) (.fork (.fork (.tip 2659) (.tip 8129)) (.tip 5395))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 65) (.tip 5523)) (.tip 2801)) (.fork (.fork (.tip 1425)
    (.tip 6897)) (.tip 4161))) (.fork (.fork (.fork (.tip 739) (.tip 6209)) (.tip 3473)) (.fork
    (.fork (.tip 2113) (.tip 7569)) (.tip 4849)))) (.fork (.fork (.fork (.fork (.tip 401) (.tip
    5873)) (.tip 3137)) (.fork (.fork (.tip 1763) (.tip 7233)) (.tip 4497))) (.fork (.fork (.fork
    (.tip 1089) (.tip 6547)) (.tip 3825)) (.fork (.fork (.tip 2451) (.tip 7921)) (.tip 5185)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 241) (.tip 5697)) (.tip 2963)) (.fork (.fork (.tip
    1601) (.tip 7057)) (.tip 4323))) (.fork (.fork (.fork (.tip 913) (.tip 6371)) (.tip 3649))
    (.fork (.fork (.tip 2289) (.tip 7745)) (.tip 5009)))) (.fork (.fork (.fork (.fork (.tip 577)
    (.tip 6035)) (.tip 3313)) (.fork (.fork (.tip 1939) (.tip 7395)) (.tip 4673))) (.fork (.fork
    (.fork (.tip 1251) (.tip 6721)) (.tip 3987)) (.fork (.fork (.tip 2625) (.tip 8081)) (.tip
    5347)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 147) (.tip 5617)) (.tip 2881)) (.fork
    (.fork (.tip 1521) (.tip 6977)) (.tip 4243))) (.fork (.fork (.fork (.tip 833) (.tip 6291)) (.tip
    3569)) (.fork (.fork (.tip 2195) (.tip 7651)) (.tip 4929)))) (.fork (.fork (.fork (.fork (.tip
    497) (.tip 5953)) (.tip 3217)) (.fork (.fork (.tip 1857) (.tip 7315)) (.tip 4593))) (.fork
    (.fork (.fork (.tip 1171) (.tip 6627)) (.tip 3905)) (.fork (.fork (.tip 2531) (.tip 8001)) (.tip
    5265))))) (.fork (.fork (.fork (.fork (.fork (.tip 321) (.tip 5779)) (.tip 3043)) (.fork (.fork
    (.tip 1683) (.tip 7153)) (.tip 4417))) (.fork (.fork (.fork (.tip 995) (.tip 6465)) (.tip 3731))
    (.fork (.fork (.tip 2369) (.tip 7825)) (.tip 5105)))) (.fork (.fork (.fork (.fork (.tip 657)
    (.tip 6115)) (.tip 3393)) (.fork (.fork (.tip 2019) (.tip 7489)) (.tip 4755))) (.fork (.fork
    (.fork (.tip 1345) (.tip 6801)) (.tip 4081)) (.fork (.fork (.tip 2707) (.tip 8163)) (.tip
    5441))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip
    5473)) (.fork (.tip 2737) (.tip 8195))) (.fork (.fork (.tip 1377) (.tip 6835)) (.tip 4113)))
    (.fork (.fork (.fork (.tip 689) (.tip 6161)) (.tip 3425)) (.fork (.fork (.tip 2065) (.tip 7521))
    (.tip 4787)))) (.fork (.fork (.fork (.fork (.tip 353) (.tip 5809)) (.tip 3075)) (.fork (.fork
    (.tip 1715) (.tip 7185)) (.tip 4449))) (.fork (.fork (.fork (.tip 1027) (.tip 6497)) (.tip
    3761)) (.fork (.fork (.tip 2401) (.tip 7859)) (.tip 5123))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 177) (.tip 5635)) (.tip 2913)) (.fork (.fork (.tip 1539) (.tip 7009)) (.tip 4273))) (.fork
    (.fork (.fork (.tip 865) (.tip 6323)) (.tip 3601)) (.fork (.fork (.tip 2225) (.tip 7697)) (.tip
    4961)))) (.fork (.fork (.fork (.fork (.tip 515) (.tip 5985)) (.tip 3251)) (.fork (.fork (.tip
    1889) (.tip 7347)) (.tip 4625))) (.fork (.fork (.fork (.tip 1203) (.tip 6673)) (.tip 3937))
    (.fork (.fork (.tip 2563) (.tip 8033)) (.tip 5297)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 97) (.tip 5553)) (.tip 2833)) (.fork (.fork (.tip 1459) (.tip 6929)) (.tip 4193)))
    (.fork (.fork (.fork (.tip 771) (.tip 6241)) (.tip 3507)) (.fork (.fork (.tip 2145) (.tip 7601))
    (.tip 4867)))) (.fork (.fork (.fork (.fork (.tip 435) (.tip 5905)) (.tip 3169)) (.fork (.fork
    (.tip 1809) (.tip 7265)) (.tip 4531))) (.fork (.fork (.fork (.tip 1121) (.tip 6577)) (.tip
    3843)) (.fork (.fork (.tip 2481) (.tip 7939)) (.tip 5217))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 259) (.tip 5729)) (.tip 2995)) (.fork (.fork (.tip 1633) (.tip 7091)) (.tip 4369))) (.fork
    (.fork (.fork (.tip 947) (.tip 6417)) (.tip 3681)) (.fork (.fork (.tip 2307) (.tip 7777)) (.tip
    5041)))) (.fork (.fork (.fork (.fork (.tip 609) (.tip 6065)) (.tip 3331)) (.fork (.fork (.tip
    1969) (.tip 7441)) (.tip 4705))) (.fork (.fork (.fork (.tip 1283) (.tip 6753)) (.tip 4017))
    (.fork (.fork (.tip 2657) (.tip 8115)) (.tip 5393))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 49) (.tip 5521)) (.tip 2785)) (.fork (.fork (.tip 1411) (.tip 6881)) (.tip
    4145))) (.fork (.fork (.fork (.tip 737) (.tip 6193)) (.tip 3459)) (.fork (.fork (.tip 2097)
    (.tip 7555)) (.tip 4833)))) (.fork (.fork (.fork (.fork (.tip 387) (.tip 5857)) (.tip 3123))
    (.fork (.fork (.tip 1761) (.tip 7219)) (.tip 4483))) (.fork (.fork (.fork (.tip 1075) (.tip
    6545)) (.tip 3809)) (.fork (.fork (.tip 2449) (.tip 7905)) (.tip 5171))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 225) (.tip 5683)) (.tip 2961)) (.fork (.fork (.tip 1587) (.tip 7043)) (.tip
    4321))) (.fork (.fork (.fork (.tip 899) (.tip 6369)) (.tip 3635)) (.fork (.fork (.tip 2273)
    (.tip 7729)) (.tip 4995)))) (.fork (.fork (.fork (.fork (.tip 563) (.tip 6033)) (.tip 3297))
    (.fork (.fork (.tip 1937) (.tip 7393)) (.tip 4659))) (.fork (.fork (.fork (.tip 1249) (.tip
    6707)) (.tip 3985)) (.fork (.fork (.tip 2609) (.tip 8067)) (.tip 5345)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 145) (.tip 5601)) (.tip 2865)) (.fork (.fork (.tip 1505) (.tip 6963))
    (.tip 4241))) (.fork (.fork (.fork (.tip 817) (.tip 6289)) (.tip 3553)) (.fork (.fork (.tip
    2193) (.tip 7649)) (.tip 4915)))) (.fork (.fork (.fork (.fork (.tip 481) (.tip 5937)) (.tip
    3203)) (.fork (.fork (.tip 1841) (.tip 7313)) (.tip 4577))) (.fork (.fork (.fork (.tip 1169)
    (.tip 6625)) (.tip 3891)) (.fork (.fork (.tip 2529) (.tip 7987)) (.tip 5251))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 307) (.tip 5777)) (.tip 3041)) (.fork (.fork (.tip 1681) (.tip 7137))
    (.tip 4401))) (.fork (.fork (.fork (.tip 993) (.tip 6451)) (.tip 3729)) (.fork (.fork (.tip
    2355) (.tip 7811)) (.tip 5089)))) (.fork (.fork (.fork (.fork (.tip 643) (.tip 6113)) (.tip
    3379)) (.fork (.fork (.tip 2017) (.tip 7473)) (.tip 4753))) (.fork (.fork (.fork (.tip 1331)
    (.tip 6787)) (.tip 4065)) (.fork (.fork (.tip 2705) (.tip 8161)) (.tip 5425)))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 5489)) (.tip 2769)) (.fork
    (.fork (.tip 1395) (.tip 6851)) (.tip 4129))) (.fork (.fork (.fork (.tip 707) (.tip 6177)) (.tip
    3441)) (.fork (.fork (.tip 2081) (.tip 7539)) (.tip 4803)))) (.fork (.fork (.fork (.fork (.tip
    371) (.tip 5841)) (.tip 3105)) (.fork (.fork (.tip 1731) (.tip 7201)) (.tip 4467))) (.fork
    (.fork (.fork (.tip 1057) (.tip 6513)) (.tip 3793)) (.fork (.fork (.tip 2419) (.tip 7875)) (.tip
    5153))))) (.fork (.fork (.fork (.fork (.fork (.tip 195) (.tip 5665)) (.tip 2929)) (.fork (.fork
    (.tip 1569) (.tip 7027)) (.tip 4305))) (.fork (.fork (.fork (.tip 883) (.tip 6353)) (.tip 3617))
    (.fork (.fork (.tip 2257) (.tip 7713)) (.tip 4979)))) (.fork (.fork (.fork (.fork (.tip 545)
    (.tip 6001)) (.tip 3267)) (.fork (.fork (.tip 1905) (.tip 7377)) (.tip 4641))) (.fork (.fork
    (.fork (.tip 1219) (.tip 6689)) (.tip 3955)) (.fork (.fork (.tip 2593) (.tip 8049)) (.tip
    5315)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 113) (.tip 5585)) (.tip 2849)) (.fork
    (.fork (.tip 1475) (.tip 6945)) (.tip 4209))) (.fork (.fork (.fork (.tip 801) (.tip 6259)) (.tip
    3523)) (.fork (.fork (.tip 2161) (.tip 7633)) (.tip 4897)))) (.fork (.fork (.fork (.fork (.tip
    451) (.tip 5921)) (.tip 3187)) (.fork (.fork (.tip 1825) (.tip 7281)) (.tip 4547))) (.fork
    (.fork (.fork (.tip 1139) (.tip 6609)) (.tip 3873)) (.fork (.fork (.tip 2513) (.tip 7969)) (.tip
    5233))))) (.fork (.fork (.fork (.fork (.fork (.tip 289) (.tip 5747)) (.tip 3011)) (.fork (.fork
    (.tip 1649) (.tip 7107)) (.tip 4385))) (.fork (.fork (.fork (.tip 977) (.tip 6433)) (.tip 3699))
    (.fork (.fork (.tip 2337) (.tip 7793)) (.tip 5059)))) (.fork (.fork (.fork (.fork (.tip 625)
    (.tip 6097)) (.tip 3361)) (.fork (.fork (.tip 1987) (.tip 7457)) (.tip 4723))) (.fork (.fork
    (.fork (.tip 1313) (.tip 6771)) (.tip 4035)) (.fork (.fork (.tip 2673) (.tip 8145)) (.tip
    5409))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 67) (.tip 5537)) (.tip 2803))
    (.fork (.fork (.tip 1441) (.tip 6899)) (.tip 4177))) (.fork (.fork (.fork (.tip 753) (.tip
    6211)) (.tip 3489)) (.fork (.fork (.tip 2129) (.tip 7585)) (.tip 4851)))) (.fork (.fork (.fork
    (.fork (.tip 417) (.tip 5875)) (.tip 3139)) (.fork (.fork (.tip 1777) (.tip 7249)) (.tip 4513)))
    (.fork (.fork (.fork (.tip 1091) (.tip 6561)) (.tip 3827)) (.fork (.fork (.tip 2465) (.tip
    7923)) (.tip 5187))))) (.fork (.fork (.fork (.fork (.fork (.tip 243) (.tip 5699)) (.tip 2977))
    (.fork (.fork (.tip 1617) (.tip 7073)) (.tip 4337))) (.fork (.fork (.fork (.tip 929) (.tip
    6385)) (.tip 3651)) (.fork (.fork (.tip 2291) (.tip 7761)) (.tip 5025)))) (.fork (.fork (.fork
    (.fork (.tip 579) (.tip 6049)) (.tip 3315)) (.fork (.fork (.tip 1953) (.tip 7409)) (.tip 4675)))
    (.fork (.fork (.fork (.tip 1265) (.tip 6723)) (.tip 4001)) (.fork (.fork (.tip 2627) (.tip
    8097)) (.tip 5361)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 161) (.tip 5619)) (.tip
    2897)) (.fork (.fork (.tip 1523) (.tip 6979)) (.tip 4257))) (.fork (.fork (.fork (.tip 835)
    (.tip 6305)) (.tip 3571)) (.fork (.fork (.tip 2209) (.tip 7665)) (.tip 4931)))) (.fork (.fork
    (.fork (.fork (.tip 499) (.tip 5969)) (.tip 3233)) (.fork (.fork (.tip 1873) (.tip 7329)) (.tip
    4595))) (.fork (.fork (.fork (.tip 1185) (.tip 6641)) (.tip 3921)) (.fork (.fork (.tip 2545)
    (.tip 8017)) (.tip 5281))))) (.fork (.fork (.fork (.fork (.fork (.tip 323) (.tip 5793)) (.tip
    3057)) (.fork (.fork (.tip 1697) (.tip 7155)) (.tip 4433))) (.fork (.fork (.fork (.tip 1009)
    (.tip 6481)) (.tip 3745)) (.fork (.fork (.tip 2371) (.tip 7841)) (.tip 5107)))) (.fork (.fork
    (.fork (.fork (.tip 673) (.tip 6129)) (.tip 3409)) (.fork (.fork (.tip 2033) (.tip 7491)) (.tip
    4769))) (.fork (.fork (.fork (.tip 1347) (.tip 6817)) (.tip 4083)) (.fork (.fork (.tip 2721)
    (.tip 8177)) (.tip 5457))))))))))) σ)
  numSlots := 1542
  kept := Store.get step37Kept
  numPivots := 639
  pivot := Store.get step37Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 37) (.tip 1613)) (.fork (.tip 294) (.tip 259))) (.fork (.fork (.tip 144)
    (.tip 1501)) (.tip 136))) (.fork (.fork (.fork (.tip 63) (.tip 1549)) (.tip 1115)) (.fork (.fork
    (.tip 219) (.tip 575)) (.tip 1390)))) (.fork (.fork (.fork (.fork (.tip 39) (.tip 582)) (.tip
    943)) (.fork (.fork (.tip 52) (.tip 1603)) (.tip 754))) (.fork (.fork (.fork (.tip 88) (.tip
    1763)) (.tip 415)) (.fork (.fork (.tip 1438) (.tip 753)) (.tip 1522))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 38) (.tip 1372)) (.tip 1148)) (.fork (.fork (.tip 967) (.tip 1651)) (.tip
    67))) (.fork (.fork (.fork (.tip 386) (.tip 274)) (.tip 1243)) (.fork (.fork (.tip 883) (.tip
    373)) (.tip 293)))) (.fork (.fork (.fork (.fork (.tip 43) (.tip 597)) (.tip 1843)) (.fork (.fork
    (.tip 195) (.tip 127)) (.tip 1444))) (.fork (.fork (.fork (.tip 132) (.tip 1262)) (.tip 1139))
    (.fork (.fork (.tip 1132) (.tip 1691)) (.tip 1585)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 389) (.tip 595)) (.tip 1678)) (.fork (.fork (.tip 964) (.tip 1279)) (.tip 653)))
    (.fork (.fork (.fork (.tip 1051) (.tip 542)) (.tip 1720)) (.fork (.fork (.tip 770) (.tip 729))
    (.tip 157)))) (.fork (.fork (.fork (.fork (.tip 1099) (.tip 1570)) (.tip 766)) (.fork (.fork
    (.tip 1063) (.tip 1766)) (.tip 856))) (.fork (.fork (.fork (.tip 413) (.tip 1616)) (.tip 1009))
    (.fork (.fork (.tip 264) (.tip 376)) (.tip 391))))) (.fork (.fork (.fork (.fork (.fork (.tip
    1054) (.tip 154)) (.tip 330)) (.fork (.fork (.tip 168) (.tip 693)) (.tip 247))) (.fork (.fork
    (.fork (.tip 1561) (.tip 86)) (.tip 563)) (.fork (.fork (.tip 598) (.tip 812)) (.tip 1828))))
    (.fork (.fork (.fork (.fork (.tip 623) (.tip 1463)) (.tip 910)) (.fork (.fork (.tip 204) (.tip
    683)) (.tip 167))) (.fork (.fork (.fork (.tip 1222) (.tip 446)) (.tip 310)) (.fork (.fork (.tip
    1639) (.tip 1525)) (.tip 1819))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 190)
    (.tip 1451)) (.tip 1799)) (.fork (.fork (.tip 430) (.tip 1774)) (.tip 485))) (.fork (.fork
    (.fork (.tip 69) (.tip 11)) (.tip 1159)) (.fork (.fork (.tip 1903) (.tip 706)) (.tip 491))))
    (.fork (.fork (.fork (.fork (.tip 1069) (.tip 841)) (.tip 1258)) (.fork (.fork (.tip 668) (.tip
    1849)) (.tip 406))) (.fork (.fork (.fork (.tip 114) (.tip 886)) (.tip 497)) (.fork (.fork (.tip
    1786) (.tip 250)) (.tip 528))))) (.fork (.fork (.fork (.fork (.fork (.tip 794) (.tip 1762))
    (.tip 466)) (.fork (.fork (.tip 165) (.tip 1306)) (.tip 527))) (.fork (.fork (.fork (.tip 1213)
    (.tip 639)) (.tip 405)) (.fork (.fork (.tip 243) (.tip 818)) (.tip 1384)))) (.fork (.fork (.fork
    (.fork (.tip 751) (.tip 692)) (.tip 1750)) (.fork (.fork (.tip 198) (.tip 128)) (.tip 1753)))
    (.fork (.fork (.fork (.tip 1424) (.tip 100)) (.tip 331)) (.fork (.fork (.tip 1417) (.tip 232))
    (.tip 764)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 916) (.tip 1624)) (.tip 694))
    (.fork (.fork (.tip 1708) (.tip 678)) (.tip 409))) (.fork (.fork (.fork (.tip 214) (.tip 586))
    (.tip 512)) (.fork (.fork (.tip 1834) (.tip 344)) (.tip 504)))) (.fork (.fork (.fork (.fork
    (.tip 1042) (.tip 1133)) (.tip 958)) (.fork (.fork (.tip 1048) (.tip 350)) (.tip 749))) (.fork
    (.fork (.fork (.tip 1744) (.tip 1859)) (.tip 820)) (.fork (.fork (.tip 1814) (.tip 1510)) (.tip
    277))))) (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 808)) (.tip 1292)) (.fork (.fork
    (.tip 1426) (.tip 394)) (.tip 456))) (.fork (.fork (.fork (.tip 102) (.tip 1891)) (.tip 1126))
    (.fork (.fork (.tip 1195) (.tip 1480)) (.tip 800)))) (.fork (.fork (.fork (.fork (.tip 73) (.tip
    1526)) (.tip 1114)) (.fork (.fork (.tip 216) (.tip 8)) (.tip 478))) (.fork (.fork (.fork (.tip
    1234) (.tip 325)) (.tip 50)) (.fork (.fork (.tip 422) (.tip 1517)) (.tip 1453)))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 839)) (.fork (.tip 1301) (.tip
    260))) (.fork (.fork (.tip 150) (.tip 1489)) (.tip 441))) (.fork (.fork (.fork (.tip 739) (.tip
    1550)) (.tip 381)) (.fork (.fork (.tip 1622) (.tip 1129)) (.tip 490)))) (.fork (.fork (.fork
    (.fork (.tip 1060) (.tip 551)) (.tip 1312)) (.fork (.fork (.tip 667) (.tip 705)) (.tip 1894)))
    (.fork (.fork (.fork (.tip 89) (.tip 651)) (.tip 496)) (.fork (.fork (.tip 1810) (.tip 241))
    (.tip 1840))))) (.fork (.fork (.fork (.fork (.fork (.tip 793) (.tip 1373)) (.tip 301)) (.fork
    (.fork (.tip 968) (.tip 1747)) (.tip 526))) (.fork (.fork (.fork (.tip 90) (.tip 211)) (.tip
    857)) (.fork (.fork (.tip 914) (.tip 844)) (.tip 1519)))) (.fork (.fork (.fork (.fork (.tip 520)
    (.tip 600)) (.tip 1399)) (.fork (.fork (.tip 488) (.tip 1342)) (.tip 1445))) (.fork (.fork
    (.fork (.tip 1423) (.tip 1715)) (.tip 121)) (.fork (.fork (.tip 276) (.tip 370)) (.tip 763))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip 564)) (.tip 1697)) (.fork (.fork
    (.tip 1357) (.tip 1280)) (.tip 444))) (.fork (.fork (.fork (.tip 1052) (.tip 630)) (.tip 511))
    (.fork (.fork (.tip 234) (.tip 343)) (.tip 501)))) (.fork (.fork (.fork (.fork (.tip 484) (.tip
    594)) (.tip 354)) (.fork (.fork (.tip 1276) (.tip 711)) (.tip 748))) (.fork (.fork (.fork (.tip
    1228) (.tip 878)) (.tip 1010)) (.fork (.fork (.tip 1367) (.tip 505)) (.tip 1286))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 1087) (.tip 576)) (.tip 1291)) (.fork (.fork (.tip 686) (.tip
    220)) (.tip 248))) (.fork (.fork (.fork (.tip 1252) (.tip 1486)) (.tip 868)) (.fork (.fork (.tip
    988) (.tip 744)) (.tip 799)))) (.fork (.fork (.fork (.fork (.tip 54) (.tip 1546)) (.tip 372))
    (.fork (.fork (.tip 1615) (.tip 1082)) (.tip 775))) (.fork (.fork (.fork (.tip 138) (.tip 1672))
    (.tip 49)) (.fork (.fork (.tip 1900) (.tip 1516)) (.tip 549))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 388) (.tip 558)) (.tip 303)) (.fork (.fork (.tip 431) (.tip 1783))
    (.tip 652))) (.fork (.fork (.fork (.tip 881) (.tip 541)) (.tip 1160)) (.fork (.fork (.tip 1759)
    (.tip 707)) (.tip 1246)))) (.fork (.fork (.fork (.fork (.tip 1070) (.tip 585)) (.tip 637))
    (.fork (.fork (.tip 362) (.tip 1558)) (.tip 703))) (.fork (.fork (.fork (.tip 412) (.tip 887))
    (.tip 1801)) (.fork (.fork (.tip 1724) (.tip 756)) (.tip 1285))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 24) (.tip 862)) (.tip 467)) (.fork (.fork (.tip 175) (.tip 1307)) (.tip 599)))
    (.fork (.fork (.fork (.tip 1214) (.tip 112)) (.tip 562)) (.fork (.fork (.tip 246) (.tip 1408))
    (.tip 1385)))) (.fork (.fork (.fork (.fork (.tip 622) (.tip 1040)) (.tip 1714)) (.fork (.fork
    (.tip 440) (.tip 673)) (.tip 166))) (.fork (.fork (.fork (.tip 1907) (.tip 445)) (.tip 332))
    (.fork (.fork (.tip 1264) (.tip 184)) (.tip 543)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 178) (.tip 567)) (.tip 1147)) (.fork (.fork (.tip 1831) (.tip 1207)) (.tip 447))) (.fork
    (.fork (.fork (.tip 385) (.tip 53)) (.tip 396)) (.fork (.fork (.tip 1835) (.tip 735)) (.tip
    292)))) (.fork (.fork (.fork (.fork (.tip 1084) (.tip 757)) (.tip 1168)) (.fork (.fork (.tip
    186) (.tip 854)) (.tip 471))) (.fork (.fork (.fork (.tip 1832) (.tip 657)) (.tip 145)) (.fork
    (.fork (.tip 1726) (.tip 1690)) (.tip 278))))) (.fork (.fork (.fork (.fork (.fork (.tip 361)
    (.tip 809)) (.tip 1792)) (.fork (.fork (.tip 1427) (.tip 1627)) (.tip 320))) (.fork (.fork
    (.fork (.tip 105) (.tip 139)) (.tip 1127)) (.fork (.fork (.tip 838) (.tip 747)) (.tip 525))))
    (.fork (.fork (.fork (.fork (.tip 1090) (.tip 1123)) (.tip 375)) (.fork (.fork (.tip 149) (.tip
    574)) (.tip 489))) (.fork (.fork (.fork (.tip 625) (.tip 326)) (.tip 438)) (.fork (.fork (.tip
    935) (.tip 97)) (.tip 1612))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 172) (.tip 1450)) (.fork (.tip 297) (.tip 786))) (.fork (.fork (.tip 1591) (.tip
    1567)) (.tip 640))) (.fork (.fork (.fork (.tip 1201) (.tip 621)) (.tip 238)) (.fork (.fork (.tip
    1876) (.tip 289)) (.tip 492)))) (.fork (.fork (.fork (.fork (.tip 1030) (.tip 469)) (.tip 342))
    (.fork (.fork (.tip 929) (.tip 702)) (.tip 1873))) (.fork (.fork (.fork (.tip 55) (.tip 346))
    (.tip 417)) (.fork (.fork (.tip 255) (.tip 1319)) (.tip 1534))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 18) (.tip 1393)) (.tip 355)) (.fork (.fork (.tip 982) (.tip 1208)) (.tip 95)))
    (.fork (.fork (.fork (.tip 1768) (.tip 218)) (.tip 399)) (.fork (.fork (.tip 1237) (.tip 811))
    (.tip 565)))) (.fork (.fork (.fork (.fork (.tip 508) (.tip 691)) (.tip 1169)) (.fork (.fork
    (.tip 286) (.tip 1436)) (.tip 1765))) (.fork (.fork (.fork (.tip 1661) (.tip 660)) (.tip 514))
    (.fork (.fork (.tip 1540) (.tip 7)) (.tip 1190)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 181) (.tip 1102)) (.tip 309)) (.fork (.fork (.tip 973) (.tip 1360)) (.tip 334))) (.fork
    (.fork (.fork (.tip 1078) (.tip 634)) (.tip 1019)) (.fork (.fork (.tip 1345) (.tip 569)) (.tip
    367)))) (.fork (.fork (.fork (.fork (.tip 1442) (.tip 591)) (.tip 638)) (.fork (.fork (.tip
    1117) (.tip 349)) (.tip 832))) (.fork (.fork (.fork (.tip 1594) (.tip 1354)) (.tip 423)) (.fork
    (.fork (.tip 1813) (.tip 762)) (.tip 718))))) (.fork (.fork (.fork (.fork (.fork (.tip 1897)
    (.tip 1156)) (.tip 1867)) (.fork (.fork (.tip 487) (.tip 1673)) (.tip 934))) (.fork (.fork
    (.fork (.tip 99) (.tip 1483)) (.tip 730)) (.fork (.fork (.tip 994) (.tip 607)) (.tip 1688))))
    (.fork (.fork (.fork (.fork (.tip 676) (.tip 1577)) (.tip 369)) (.fork (.fork (.tip 1717) (.tip
    1429)) (.tip 76))) (.fork (.fork (.fork (.tip 1249) (.tip 1033)) (.tip 628)) (.fork (.fork (.tip
    421) (.tip 1528)) (.tip 1879))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 13)
    (.tip 1723)) (.tip 1387)) (.fork (.fork (.tip 626) (.tip 1490)) (.tip 647))) (.fork (.fork
    (.fork (.tip 1573) (.tip 624)) (.tip 1909)) (.fork (.fork (.tip 1298) (.tip 723)) (.tip 448))))
    (.fork (.fork (.fork (.fork (.tip 42) (.tip 1543)) (.tip 1313)) (.fork (.fork (.tip 685) (.tip
    1640)) (.tip 400))) (.fork (.fork (.fork (.tip 1511) (.tip 1318)) (.tip 1699)) (.fork (.fork
    (.tip 261) (.tip 242)) (.tip 1844))))) (.fork (.fork (.fork (.fork (.fork (.tip 1015) (.tip
    1892)) (.tip 1804)) (.fork (.fork (.tip 295) (.tip 687)) (.tip 529))) (.fork (.fork (.fork (.tip
    1255) (.tip 85)) (.tip 1106)) (.fork (.fork (.tip 1321) (.tip 947)) (.tip 1381)))) (.fork (.fork
    (.fork (.fork (.tip 898) (.tip 1858)) (.tip 1400)) (.fork (.fork (.tip 201) (.tip 682)) (.tip
    329))) (.fork (.fork (.fork (.tip 40) (.tip 79)) (.tip 429)) (.fork (.fork (.tip 1405) (.tip
    163)) (.tip 1210)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 226) (.tip 1822)) (.tip
    722)) (.fork (.fork (.tip 1358) (.tip 1850)) (.tip 679))) (.fork (.fork (.fork (.tip 28) (.tip
    636)) (.tip 589)) (.fork (.fork (.tip 237) (.tip 337)) (.tip 896)))) (.fork (.fork (.fork (.fork
    (.tip 48) (.tip 143)) (.tip 901)) (.fork (.fork (.tip 1022) (.tip 1675)) (.tip 1597))) (.fork
    (.fork (.fork (.tip 129) (.tip 1261)) (.tip 865)) (.fork (.fork (.tip 1369) (.tip 506)) (.tip
    719))))) (.fork (.fork (.fork (.fork (.fork (.tip 1088) (.tip 579)) (.tip 1789)) (.fork (.fork
    (.tip 1006) (.tip 221)) (.tip 442))) (.fork (.fork (.fork (.tip 892) (.tip 648)) (.tip 411))
    (.fork (.fork (.tip 1186) (.tip 1492)) (.tip 1654)))) (.fork (.fork (.fork (.fork (.tip 130)
    (.tip 817)) (.tip 1235)) (.fork (.fork (.tip 1165) (.tip 31)) (.tip 486))) (.fork (.fork (.fork
    (.tip 1216) (.tip 340)) (.tip 643)) (.fork (.fork (.tip 1798) (.tip 115)) (.tip 1457))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 19) (.tip 1729)) (.tip 1855))
    (.fork (.fork (.tip 1067) (.tip 666)) (.tip 646))) (.fork (.fork (.fork (.tip 742) (.tip 919))
    (.tip 239)) (.fork (.fork (.tip 1297) (.tip 1162)) (.tip 920)))) (.fork (.fork (.fork (.fork
    (.tip 227) (.tip 874)) (.tip 944)) (.fork (.fork (.tip 20) (.tip 1265)) (.tip 1874))) (.fork
    (.fork (.fork (.tip 859) (.tip 347)) (.tip 790)) (.fork (.fork (.tip 258) (.tip 977)) (.tip
    1523))))) (.fork (.fork (.fork (.fork (.fork (.tip 787) (.tip 1861)) (.tip 356)) (.fork (.fork
    (.tip 162) (.tip 684)) (.tip 453))) (.fork (.fork (.fork (.tip 93) (.tip 823)) (.tip 1105))
    (.fork (.fork (.tip 1660) (.tip 946)) (.tip 566)))) (.fork (.fork (.fork (.fork (.tip 1000)
    (.tip 1039)) (.tip 1402)) (.fork (.fork (.tip 287) (.tip 717)) (.tip 328))) (.fork (.fork (.fork
    (.tip 1468) (.tip 1507)) (.tip 109)) (.fork (.fork (.tip 1462) (.tip 70)) (.tip 540)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 182) (.tip 1621)) (.tip 721)) (.fork (.fork (.tip 153)
    (.tip 1888)) (.tip 335))) (.fork (.fork (.fork (.tip 10) (.tip 635)) (.tip 390)) (.fork (.fork
    (.tip 1346) (.tip 1066)) (.tip 895)))) (.fork (.fork (.fork (.fork (.tip 727) (.tip 142)) (.tip
    1259)) (.fork (.fork (.tip 1021) (.tip 853)) (.tip 697))) (.fork (.fork (.fork (.tip 821) (.tip
    654)) (.tip 709)) (.fork (.fork (.tip 270) (.tip 377)) (.tip 151))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 1055) (.tip 641)) (.tip 1327)) (.fork (.fork (.tip 171) (.tip 169)) (.tip
    319))) (.fork (.fork (.fork (.tip 1138) (.tip 1735)) (.tip 871)) (.fork (.fork (.tip 249) (.tip
    608)) (.tip 1912)))) (.fork (.fork (.fork (.fork (.tip 677) (.tip 609)) (.tip 911)) (.fork
    (.fork (.tip 210) (.tip 760)) (.tip 77))) (.fork (.fork (.fork (.tip 1223) (.tip 1247)) (.tip
    124)) (.fork (.fork (.tip 1183) (.tip 777)) (.tip 1456))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 9) (.tip 148)) (.tip 1757)) (.fork (.fork (.tip 556) (.tip 672)) (.tip
    439))) (.fork (.fork (.fork (.tip 1574) (.tip 863)) (.tip 1018)) (.fork (.fork (.tip 231) (.tip
    568)) (.tip 449)))) (.fork (.fork (.fork (.fork (.tip 1111) (.tip 1544)) (.tip 351)) (.fork
    (.fork (.tip 979) (.tip 708)) (.tip 407))) (.fork (.fork (.fork (.tip 580) (.tip 877)) (.tip
    1700)) (.fork (.fork (.tip 1366) (.tip 759)) (.tip 1564))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1016) (.tip 1003)) (.tip 1771)) (.fork (.fork (.tip 1441) (.tip 1633)) (.tip 530))) (.fork
    (.fork (.fork (.tip 1495) (.tip 64)) (.tip 460)) (.fork (.fork (.tip 1322) (.tip 741)) (.tip
    1687)))) (.fork (.fork (.fork (.fork (.tip 44) (.tip 1576)) (.tip 366)) (.fork (.fork (.tip
    1288) (.tip 1081)) (.tip 477))) (.fork (.fork (.fork (.tip 41) (.tip 158)) (.tip 352)) (.fork
    (.fork (.tip 282) (.tip 233)) (.tip 1211)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    601) (.tip 1877)) (.tip 315)) (.fork (.fork (.tip 156) (.tip 681)) (.tip 94))) (.fork (.fork
    (.fork (.tip 87) (.tip 217)) (.tip 1520)) (.fork (.fork (.tip 913) (.tip 338)) (.tip 280))))
    (.fork (.fork (.fork (.fork (.tip 1043) (.tip 1696)) (.tip 959)) (.fork (.fork (.tip 192) (.tip
    1435)) (.tip 1598))) (.fork (.fork (.fork (.tip 1171) (.tip 1555)) (.tip 426)) (.fork (.fork
    (.tip 1370) (.tip 1756)) (.tip 1189))))) (.fork (.fork (.fork (.fork (.fork (.tip 805) (.tip
    550)) (.tip 1790)) (.fork (.fork (.tip 928) (.tip 1630)) (.tip 769))) (.fork (.fork (.fork (.tip
    108) (.tip 1906)) (.tip 976)) (.fork (.fork (.tip 1396) (.tip 1885)) (.tip 1655)))) (.fork
    (.fork (.fork (.fork (.tip 880) (.tip 618)) (.tip 378)) (.fork (.fork (.tip 1166) (.tip 532))
    (.tip 481))) (.fork (.fork (.fork (.tip 961) (.tip 715)) (.tip 826)) (.fork (.fork (.tip 1300)
    (.tip 116)) (.tip 555)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 25) (.tip 1187)) (.fork (.tip 1901) (.tip 298))) (.fork (.fork (.tip 962) (.tip
    716)) (.tip 493))) (.fork (.fork (.fork (.tip 131) (.tip 1547)) (.tip 80)) (.fork (.fork (.tip
    1268) (.tip 533)) (.tip 482)))) (.fork (.fork (.fork (.fork (.tip 806) (.tip 986)) (.tip 937))
    (.fork (.fork (.tip 91) (.tip 1600)) (.tip 464))) (.fork (.fork (.fork (.tip 893) (.tip 1664))
    (.tip 414)) (.fork (.fork (.tip 1397) (.tip 1886)) (.tip 1609))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 26) (.tip 1669)) (.tip 1151)) (.fork (.fork (.tip 1606) (.tip 1657)) (.tip 450)))
    (.fork (.fork (.fork (.tip 380) (.tip 307)) (.tip 1388)) (.fork (.fork (.tip 1862) (.tip 403))
    (.tip 281)))) (.fork (.fork (.fork (.fork (.tip 22) (.tip 803)) (.tip 357)) (.fork (.fork (.tip
    1277) (.tip 106)) (.tip 1447))) (.fork (.fork (.fork (.tip 1172) (.tip 1226)) (.tip 1145))
    (.fork (.fork (.tip 1135) (.tip 1694)) (.tip 537)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 383) (.tip 561)) (.tip 1681)) (.fork (.fork (.tip 557) (.tip 1273)) (.tip 656))) (.fork
    (.fork (.fork (.tip 75) (.tip 155)) (.tip 387)) (.fork (.fork (.tip 755) (.tip 732)) (.tip
    103)))) (.fork (.fork (.fork (.fork (.tip 45) (.tip 588)) (.tip 781)) (.fork (.fork (.tip 1898)
    (.tip 1538)) (.tip 704))) (.fork (.fork (.fork (.tip 581) (.tip 1472)) (.tip 991)) (.fork (.fork
    (.tip 267) (.tip 358)) (.tip 926))))) (.fork (.fork (.fork (.fork (.fork (.tip 1093) (.tip 200))
    (.tip 1628)) (.fork (.fork (.tip 230) (.tip 1634)) (.tip 257))) (.fork (.fork (.fork (.tip 1496)
    (.tip 58)) (.tip 461)) (.fork (.fork (.tip 583) (.tip 845)) (.tip 519)))) (.fork (.fork (.fork
    (.fork (.tip 521) (.tip 1466)) (.tip 889)) (.fork (.fork (.tip 207) (.tip 674)) (.tip 209)))
    (.fork (.fork (.fork (.tip 1375) (.tip 1045)) (.tip 432)) (.fork (.fork (.tip 1642) (.tip 185))
    (.tip 1772))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 1433)) (.tip
    1808)) (.fork (.fork (.tip 499) (.tip 1777)) (.tip 539))) (.fork (.fork (.fork (.tip 72) (.tip
    47)) (.tip 1153)) (.fork (.fork (.tip 225) (.tip 733)) (.tip 428)))) (.fork (.fork (.fork (.fork
    (.tip 1072) (.tip 572)) (.tip 348)) (.fork (.fork (.tip 14) (.tip 1852)) (.tip 462))) (.fork
    (.fork (.fork (.tip 117) (.tip 955)) (.tip 953)) (.fork (.fork (.tip 1289) (.tip 1229)) (.tip
    1841))))) (.fork (.fork (.fork (.fork (.fork (.tip 788) (.tip 1915)) (.tip 577)) (.fork (.fork
    (.tip 869) (.tip 1315)) (.tip 518))) (.fork (.fork (.fork (.tip 1618) (.tip 197)) (.tip 965))
    (.fork (.fork (.tip 1232) (.tip 830)) (.tip 513)))) (.fork (.fork (.fork (.fork (.tip 1118)
    (.tip 620)) (.tip 363)) (.fork (.fork (.tip 269) (.tip 107)) (.tip 474))) (.fork (.fork (.fork
    (.tip 1421) (.tip 1508)) (.tip 515)) (.fork (.fork (.tip 279) (.tip 559)) (.tip 152)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 161) (.tip 1781)) (.tip 312)) (.fork (.fork (.tip 1711)
    (.tip 1889)) (.tip 523))) (.fork (.fork (.fork (.tip 81) (.tip 633)) (.tip 455)) (.fork (.fork
    (.tip 1760) (.tip 317)) (.tip 1391)))) (.fork (.fork (.fork (.fork (.tip 728) (.tip 1136)) (.tip
    1471)) (.fork (.fork (.tip 183) (.tip 254)) (.tip 698))) (.fork (.fork (.fork (.tip 1741) (.tip
    1364)) (.tip 710)) (.fork (.fork (.tip 1817) (.tip 1513)) (.tip 313))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 1061) (.tip 1157)) (.tip 1328)) (.fork (.fork (.tip 1064) (.tip 170)) (.tip
    1667))) (.fork (.fork (.fork (.tip 1415) (.tip 1484)) (.tip 1141)) (.fork (.fork (.tip 989)
    (.tip 1769)) (.tip 779)))) (.fork (.fork (.fork (.fork (.tip 61) (.tip 1529)) (.tip 1802))
    (.fork (.fork (.tip 1637) (.tip 5)) (.tip 535))) (.fork (.fork (.fork (.tip 1361) (.tip 663))
    (.tip 125)) (.fork (.fork (.tip 291) (.tip 1532)) (.tip 848)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 173) (.tip 836)) (.fork (.tip 1295) (.tip 299))) (.fork (.fork
    (.tip 1592) (.tip 1474)) (.tip 494))) (.fork (.fork (.fork (.tip 847) (.tip 1163)) (.tip 797))
    (.fork (.fork (.tip 1625) (.tip 290)) (.tip 427)))) (.fork (.fork (.fork (.fork (.tip 1031)
    (.tip 476)) (.tip 1330)) (.fork (.fork (.tip 1075) (.tip 1601)) (.tip 459))) (.fork (.fork
    (.fork (.tip 196) (.tip 785)) (.tip 416)) (.fork (.fork (.tip 1439) (.tip 193)) (.tip 1837)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 602) (.tip 1394)) (.tip 1565)) (.fork (.fork (.tip 983)
    (.tip 1652)) (.tip 517))) (.fork (.fork (.fork (.tip 1880) (.tip 56)) (.tip 833)) (.fork (.fork
    (.tip 884) (.tip 404)) (.tip 510)))) (.fork (.fork (.fork (.fork (.tip 509) (.tip 1847)) (.tip
    1579)) (.fork (.fork (.tip 419) (.tip 714)) (.tip 1448))) (.fork (.fork (.fork (.tip 1420) (.tip
    1589)) (.tip 791)) (.fork (.fork (.tip 1541) (.tip 771)) (.tip 1378)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 12) (.tip 1780)) (.tip 1682)) (.fork (.fork (.tip 1339) (.tip 1274))
    (.tip 1004))) (.fork (.fork (.fork (.tip 1079) (.tip 752)) (.tip 454)) (.fork (.fork (.tip 1904)
    (.tip 316)) (.tip 368)))) (.fork (.fork (.fork (.fork (.tip 538) (.tip 1568)) (.tip 767)) (.fork
    (.fork (.tip 1013) (.tip 1586)) (.tip 1120))) (.fork (.fork (.fork (.tip 1595) (.tip 815)) (.tip
    992)) (.fork (.fork (.tip 1334) (.tip 433)) (.tip 534))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1057) (.tip 275)) (.tip 1477)) (.fork (.fork (.tip 650) (.tip 696)) (.tip 323))) (.fork
    (.fork (.fork (.tip 1414) (.tip 59)) (.tip 731)) (.fork (.fork (.tip 995) (.tip 971)) (.tip
    778)))) (.fork (.fork (.fork (.fork (.tip 617) (.tip 606)) (.tip 1556)) (.fork (.fork (.tip
    1636) (.tip 1097)) (.tip 483))) (.fork (.fork (.fork (.tip 1751) (.tip 1034)) (.tip 353)) (.fork
    (.fork (.tip 288) (.tip 1531)) (.tip 1868))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 382) (.tip 1733)) (.tip 306)) (.fork (.fork (.tip 940) (.tip 1775)) (.tip 1112)))
    (.fork (.fork (.fork (.tip 743) (.tip 985)) (.tip 1154)) (.fork (.fork (.tip 228) (.tip 734))
    (.tip 495)))) (.fork (.fork (.fork (.fork (.tip 1073) (.tip 1676)) (.tip 661)) (.fork (.fork
    (.tip 177) (.tip 1537)) (.tip 724))) (.fork (.fork (.fork (.tip 120) (.tip 956)) (.tip 1784))
    (.fork (.fork (.tip 1718) (.tip 251)) (.tip 925))))) (.fork (.fork (.fork (.fork (.fork (.tip
    27) (.tip 199)) (.tip 578)) (.fork (.fork (.tip 229) (.tip 1316)) (.tip 584))) (.fork (.fork
    (.fork (.tip 1256) (.tip 642)) (.tip 408)) (.fork (.fork (.tip 1748) (.tip 908)) (.tip 1382))))
    (.fork (.fork (.fork (.fork (.tip 616) (.tip 1037)) (.tip 1430)) (.fork (.fork (.tip 503) (.tip
    1727)) (.tip 208))) (.fork (.fork (.fork (.tip 1469) (.tip 424)) (.tip 110)) (.fork (.fork (.tip
    1219) (.tip 164)) (.tip 546)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 203) (.tip
    1823)) (.tip 1150)) (.fork (.fork (.tip 1709) (.tip 1204)) (.tip 524))) (.fork (.fork (.fork
    (.tip 379) (.tip 92)) (.tip 590)) (.fork (.fork (.tip 1883) (.tip 773)) (.tip 507)))) (.fork
    (.fork (.fork (.fork (.tip 655) (.tip 802)) (.tip 1180)) (.fork (.fork (.tip 189) (.tip 851))
    (.tip 875))) (.fork (.fork (.fork (.tip 1742) (.tip 1580)) (.tip 796)) (.fork (.fork (.tip 1478)
    (.tip 1693)) (.tip 314))))) (.fork (.fork (.fork (.fork (.fork (.tip 397) (.tip 827)) (.tip
    339)) (.fork (.fork (.tip 1271) (.tip 395)) (.tip 272))) (.fork (.fork (.fork (.tip 659) (.tip
    1663)) (.tip 1142)) (.fork (.fork (.tip 835) (.tip 1493)) (.tip 1754)))) (.fork (.fork (.fork
    (.fork (.tip 60) (.tip 615)) (.tip 1244)) (.fork (.fork (.tip 83) (.tip 761)) (.tip 536)))
    (.fork (.fork (.fork (.tip 688) (.tip 341)) (.tip 644)) (.fork (.fork (.tip 923) (.tip 783))
    (.tip 552))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip
    1432)) (.fork (.tip 1184) (.tip 789))) (.fork (.fork (.tip 147) (.tip 746)) (.tip 776))) (.fork
    (.fork (.fork (.tip 1091) (.tip 1130)) (.tip 187)) (.fork (.fork (.tip 222) (.tip 304)) (.tip
    458)))) (.fork (.fork (.fork (.fork (.tip 917) (.tip 571)) (.tip 345)) (.fork (.fork (.tip 899)
    (.tip 1604)) (.tip 1870))) (.fork (.fork (.fork (.tip 905) (.tip 244)) (.tip 952)) (.fork (.fork
    (.tip 1582) (.tip 1310)) (.tip 1736))))) (.fork (.fork (.fork (.fork (.fork (.tip 17) (.tip
    570)) (.tip 321)) (.fork (.fork (.tip 159) (.tip 1205)) (.tip 68))) (.fork (.fork (.fork (.tip
    1795) (.tip 224)) (.tip 402)) (.fork (.fork (.tip 1231) (.tip 374)) (.tip 547)))) (.fork (.fork
    (.fork (.fork (.tip 51) (.tip 619)) (.tip 1181)) (.fork (.fork (.tip 268) (.tip 1460)) (.tip
    1805))) (.fork (.fork (.fork (.tip 1178) (.tip 1504)) (.tip 146)) (.fork (.fork (.tip 273) (.tip
    4)) (.tip 1193)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 472) (.tip 596)) (.tip
    1679)) (.fork (.fork (.tip 941) (.tip 1348)) (.tip 283))) (.fork (.fork (.fork (.tip 78) (.tip
    604)) (.tip 1028)) (.fork (.fork (.tip 1351) (.tip 545)) (.tip 498)))) (.fork (.fork (.fork
    (.fork (.tip 1325) (.tip 1571)) (.tip 662)) (.fork (.fork (.tip 1270) (.tip 253)) (.tip 725)))
    (.fork (.fork (.fork (.tip 126) (.tip 1363)) (.tip 1619)) (.fork (.fork (.tip 1816) (.tip 765))
    (.tip 736))))) (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip 137)) (.tip 1631)) (.fork
    (.fork (.tip 418) (.tip 1646)) (.tip 922))) (.fork (.fork (.fork (.tip 1499) (.tip 65)) (.tip
    700)) (.fork (.fork (.tip 62) (.tip 772)) (.tip 1685)))) (.fork (.fork (.fork (.fork (.tip 610)
    (.tip 1406)) (.tip 1376)) (.fork (.fork (.tip 1304) (.tip 1411)) (.tip 133))) (.fork (.fork
    (.fork (.tip 135) (.tip 425)) (.tip 435)) (.fork (.fork (.tip 436) (.tip 236)) (.tip 1820)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 1730)) (.tip 1702)) (.fork
    (.fork (.tip 689) (.tip 1475)) (.tip 632))) (.fork (.fork (.fork (.tip 740) (.tip 29)) (.tip
    384)) (.fork (.fork (.tip 1283) (.tip 726)) (.tip 553)))) (.fork (.fork (.fork (.fork (.tip
    1076) (.tip 1552)) (.tip 1331)) (.fork (.fork (.tip 649) (.tip 1643)) (.tip 1610))) (.fork
    (.fork (.fork (.tip 1514) (.tip 1309)) (.tip 1705)) (.fork (.fork (.tip 1787) (.tip 194)) (.tip
    1838))))) (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 1865)) (.tip 324)) (.fork (.fork
    (.tip 872) (.tip 690)) (.tip 256))) (.fork (.fork (.fork (.tip 96) (.tip 784)) (.tip 974))
    (.fork (.fork (.tip 140) (.tip 738)) (.tip 516)))) (.fork (.fork (.fork (.fork (.tip 1025) (.tip
    603)) (.tip 1403)) (.fork (.fork (.tip 1007) (.tip 720)) (.tip 263))) (.fork (.fork (.fork (.tip
    1) (.tip 1505)) (.tip 122)) (.fork (.fork (.tip 1418) (.tip 774)) (.tip 1240)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 205) (.tip 1825)) (.tip 695)) (.fork (.fork (.tip 1340) (.tip
    1853)) (.tip 410))) (.fork (.fork (.fork (.tip 84) (.tip 587)) (.tip 592)) (.fork (.fork (.tip
    1856) (.tip 265)) (.tip 950)))) (.fork (.fork (.fork (.fork (.tip 1198) (.tip 119)) (.tip 1829))
    (.fork (.fork (.tip 1049) (.tip 1502)) (.tip 468))) (.fork (.fork (.fork (.tip 1745) (.tip
    1225)) (.tip 713)) (.fork (.fork (.tip 1336) (.tip 434)) (.tip 737))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 1058) (.tip 824)) (.tip 336)) (.fork (.fork (.tip 174) (.tip 364)) (.tip
    463))) (.fork (.fork (.fork (.tip 904) (.tip 1487)) (.tip 1562)) (.fork (.fork (.tip 1175) (.tip
    1607)) (.tip 1648)))) (.fork (.fork (.fork (.fork (.tip 57) (.tip 829)) (.tip 1217)) (.fork
    (.fork (.tip 1267) (.tip 71)) (.tip 479))) (.fork (.fork (.fork (.tip 1349) (.tip 452)) (.tip
    613)) (.fork (.fork (.tip 1807) (.tip 780)) (.tip 1454)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 34) (.tip 1732)) (.tip 300)) (.fork (.fork (.tip 1109) (.tip
    669)) (.tip 631))) (.fork (.fork (.fork (.tip 66) (.tip 931)) (.tip 188)) (.fork (.fork (.tip
    1282) (.tip 305)) (.tip 932)))) (.fork (.fork (.fork (.fork (.tip 206) (.tip 470)) (.tip 938))
    (.fork (.fork (.tip 35) (.tip 1220)) (.tip 1871))) (.fork (.fork (.fork (.tip 111) (.tip 245))
    (.tip 420)) (.fork (.fork (.tip 1583) (.tip 998)) (.tip 1535))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 473) (.tip 1864)) (.tip 302)) (.fork (.fork (.tip 1253) (.tip 1658)) (.tip 680)))
    (.fork (.fork (.fork (.tip 1796) (.tip 212)) (.tip 860)) (.fork (.fork (.tip 1238) (.tip 907))
    (.tip 548)))) (.fork (.fork (.fork (.fork (.tip 1024) (.tip 1036)) (.tip 360)) (.fork (.fork
    (.tip 502) (.tip 1343)) (.tip 262))) (.fork (.fork (.fork (.tip 1916) (.tip 1481)) (.tip 671))
    (.fork (.fork (.tip 1465) (.tip 371)) (.tip 1121)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 202) (.tip 1811)) (.tip 664)) (.fork (.fork (.tip 1913) (.tip 675)) (.tip 284))) (.fork
    (.fork (.fork (.tip 46) (.tip 605)) (.tip 393)) (.fork (.fork (.tip 1352) (.tip 1108)) (.tip
    949)))) (.fork (.fork (.fork (.fork (.tip 398) (.tip 118)) (.tip 782)) (.fork (.fork (.tip 180)
    (.tip 850)) (.tip 465))) (.fork (.fork (.fork (.tip 866) (.tip 1355)) (.tip 712)) (.fork (.fork
    (.tip 1895) (.tip 359)) (.tip 392))))) (.fork (.fork (.fork (.fork (.fork (.tip 1094) (.tip
    308)) (.tip 333)) (.fork (.fork (.tip 980) (.tip 699)) (.tip 271))) (.fork (.fork (.fork (.tip
    1144) (.tip 645)) (.tip 701)) (.fork (.fork (.tip 1174) (.tip 32)) (.tip 522)))) (.fork (.fork
    (.fork (.fork (.tip 611) (.tip 612)) (.tip 890)) (.fork (.fork (.tip 213) (.tip 970)) (.tip
    134))) (.fork (.fork (.fork (.tip 1250) (.tip 1046)) (.tip 311)) (.fork (.fork (.tip 437) (.tip
    1721)) (.tip 1666))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 191) (.tip 82))
    (.tip 1703)) (.fork (.fork (.tip 500) (.tip 1778)) (.tip 1100))) (.fork (.fork (.fork (.tip
    1202) (.tip 627)) (.tip 1027)) (.fork (.fork (.tip 1882) (.tip 544)) (.tip 554)))) (.fork (.fork
    (.fork (.fork (.tip 1324) (.tip 1553)) (.tip 1379)) (.fork (.fork (.tip 1012) (.tip 1559)) (.tip
    401))) (.fork (.fork (.fork (.tip 123) (.tip 814)) (.tip 1706)) (.fork (.fork (.tip 1333) (.tip
    296)) (.tip 531))))) (.fork (.fork (.fork (.fork (.fork (.tip 179) (.tip 573)) (.tip 327))
    (.fork (.fork (.tip 176) (.tip 1645)) (.tip 322))) (.fork (.fork (.fork (.tip 1498) (.tip 113))
    (.tip 1910)) (.fork (.fork (.tip 1739) (.tip 1409)) (.tip 1684)))) (.fork (.fork (.fork (.fork
    (.tip 23) (.tip 1846)) (.tip 1412)) (.fork (.fork (.tip 1303) (.tip 1096)) (.tip 480))) (.fork
    (.fork (.fork (.tip 2) (.tip 104)) (.tip 658)) (.fork (.fork (.tip 285) (.tip 235)) (.tip
    1241)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 1826)) (.tip 318)) (.fork
    (.fork (.tip 1712) (.tip 1670)) (.tip 451))) (.fork (.fork (.fork (.tip 215) (.tip 223)) (.tip
    593)) (.fork (.fork (.tip 240) (.tip 266)) (.tip 665)))) (.fork (.fork (.fork (.fork (.tip 1199)
    (.tip 758)) (.tip 902)) (.fork (.fork (.tip 1085) (.tip 1459)) (.tip 842))) (.fork (.fork (.fork
    (.tip 1177) (.tip 1588)) (.tip 670)) (.fork (.fork (.tip 1337) (.tip 768)) (.tip 1192)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip 475)) (.tip 1793)) (.fork (.fork (.tip 1001)
    (.tip 365)) (.tip 443))) (.fork (.fork (.fork (.tip 629) (.tip 1738)) (.tip 997)) (.fork (.fork
    (.tip 252) (.tip 750)) (.tip 1649)))) (.fork (.fork (.fork (.fork (.tip 74) (.tip 1124)) (.tip
    101)) (.fork (.fork (.tip 1103) (.tip 560)) (.tip 457))) (.fork (.fork (.fork (.tip 141) (.tip
    745)) (.tip 614)) (.fork (.fork (.tip 1294) (.tip 98)) (.tip 1196))))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.tip
    ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88]))))
    (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))))) (.fork (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654b9328e88]))
    (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip
    ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88]))))))
    (.fork (.fork (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork
    (.tip ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654b9328e88]))
    (.tip ([0x49967654a932ce88]))))) (.fork (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip
    ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88]))))
    (.fork (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654b9328e88]))
    (.tip ([0x49967654a932ce88]))))) (.fork (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip
    ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88]))))
    (.fork (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip
    ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88])))) (.fork (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654b9328e88])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654b9328e88])))) (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip
    ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88])))) (.fork (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654b9328e88]))
    (.tip ([0x49967654a932ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x49967654b9328e88]))
    (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654b9328e88])) (.tip
    ([0x49967654a932ce88])))) (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip
    ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88])))) (.fork (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654a932ce88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip
    ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88])))) (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654b9328e88])))))) (.fork (.fork (.fork (.fork (.tip ([0x49967654b9328e88]))
    (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip
    ([0x49967654a932ce88])))) (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip
    ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88])))) (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654b9328e88]))
    (.tip ([0x49967654a932ce88]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654b9328e88]))
    (.tip ([0x49967654b9328e88])))) (.fork (.fork (.tip ([0x49967654a932ce88])) (.tip
    ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654b9328e88])))))) (.fork (.fork (.fork (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip
    ([0x49967654a932ce88])))) (.fork (.fork (.tip ([0x49967654a932ce88])) (.tip
    ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654a932ce88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654b9328e88]))
    (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip ([0x49967654a932ce88])) (.tip
    ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654b9328e88]))
    (.tip ([0x49967654a932ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654b9328e88])) (.tip
    ([0x49967654b9328e88])))) (.fork (.fork (.tip ([0x49967654a932ce88])) (.tip
    ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654b9328e88]))
    (.tip ([0x49967654a932ce88])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654b9328e88]))
    (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip ([0x49967654a932ce88])) (.tip
    ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654b9328e88])))))) (.fork (.fork (.fork (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip
    ([0x49967654b9328e88])))) (.fork (.fork (.tip ([0x49967654a932ce88])) (.tip
    ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654b9328e88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654b9328e88])))) (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip
    ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip
    ([0x49967654a932ce88])) (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654a932ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654b9328e88])) (.tip
    ([0x49967654b9328e88])))) (.fork (.fork (.tip ([0x49967654a932ce88])) (.tip
    ([0x49967654a932ce88]))) (.fork (.tip ([0x49967654a932ce88])) (.tip ([0x49967654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88]))) (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654a932ce88])))) (.fork (.fork (.tip
    ([0x49967654b9328e88])) (.tip ([0x49967654b9328e88]))) (.fork (.tip ([0x49967654a932ce88]))
    (.tip ([0x49967654b9328e88])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.tip
    ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88]))))
    (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))))) (.fork (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654b9328e88]))
    (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip
    ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88]))))))
    (.fork (.fork (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork
    (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654b9328e88]))
    (.tip ([0x1d972654a932ce88]))))) (.fork (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip
    ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88]))))
    (.fork (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654b9328e88]))
    (.tip ([0x1d972654a932ce88]))))) (.fork (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip
    ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88]))))
    (.fork (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip
    ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88])))) (.fork (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654b9328e88])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654b9328e88])))) (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip
    ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88])))) (.fork (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654b9328e88]))
    (.tip ([0x1d972654a932ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x1d972654b9328e88]))
    (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654b9328e88])) (.tip
    ([0x1d972654a932ce88])))) (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip
    ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88])))) (.fork (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654a932ce88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip
    ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88])))) (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654b9328e88])))))) (.fork (.fork (.fork (.fork (.tip ([0x1d972654b9328e88]))
    (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip
    ([0x1d972654a932ce88])))) (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip
    ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88])))) (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654b9328e88]))
    (.tip ([0x1d972654a932ce88]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654b9328e88]))
    (.tip ([0x1d972654b9328e88])))) (.fork (.fork (.tip ([0x1d972654a932ce88])) (.tip
    ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654b9328e88])))))) (.fork (.fork (.fork (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip
    ([0x1d972654a932ce88])))) (.fork (.fork (.tip ([0x1d972654a932ce88])) (.tip
    ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654a932ce88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654b9328e88]))
    (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip ([0x1d972654a932ce88])) (.tip
    ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654b9328e88]))
    (.tip ([0x1d972654a932ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654b9328e88])) (.tip
    ([0x1d972654b9328e88])))) (.fork (.fork (.tip ([0x1d972654a932ce88])) (.tip
    ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654b9328e88]))
    (.tip ([0x1d972654a932ce88])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654b9328e88]))
    (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip ([0x1d972654a932ce88])) (.tip
    ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654b9328e88])))))) (.fork (.fork (.fork (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip
    ([0x1d972654b9328e88])))) (.fork (.fork (.tip ([0x1d972654a932ce88])) (.tip
    ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88])))))
    (.fork (.fork (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654b9328e88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654b9328e88])))) (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip
    ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip
    ([0x1d972654a932ce88])) (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654a932ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654b9328e88])) (.tip
    ([0x1d972654b9328e88])))) (.fork (.fork (.tip ([0x1d972654a932ce88])) (.tip
    ([0x1d972654a932ce88]))) (.fork (.tip ([0x1d972654a932ce88])) (.tip ([0x1d972654b9328e88])))))
    (.fork (.fork (.fork (.tip ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88]))) (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654a932ce88])))) (.fork (.fork (.tip
    ([0x1d972654b9328e88])) (.tip ([0x1d972654b9328e88]))) (.fork (.tip ([0x1d972654a932ce88]))
    (.tip ([0x1d972654b9328e88]))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([]))
    (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([])))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))
    (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip
    ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))))
    (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork
    (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip
    ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork
    (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([])))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))
    (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip
    ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))))
    (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork
    (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([]))
    (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([])))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))
    (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip
    ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))))
    (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork
    (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip
    ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork
    (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([])))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))
    (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip
    ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))))
    (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork
    (.fork (.tip ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([])) (.tip ([])))
    (.fork (.tip ([])) (.tip ([])))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork
    (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork
    (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork
    (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([]))
    (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([]))
    (.tip ([]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([])))
    (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([])))
    (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip
    ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip
    ([]))) (.fork (.tip ([])) (.tip ([])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip
    ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip
    ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([]))
    (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([]))
    (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))
    (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))
    (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork
    (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork
    (.tip ([])) (.tip ([]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([])))
    (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([])))
    (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip
    ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip
    ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([]))
    (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([]))
    (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([])))
    (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([])))
    (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip
    ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip
    ([]))) (.fork (.tip ([])) (.tip ([]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([]))
    (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([]))
    (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork
    (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork
    (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork
    (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork
    (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork
    (.tip ([])) (.tip ([])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip
    ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip
    ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([])))
    (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([])))
    (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork
    (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork
    (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))
    (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip
    ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip
    ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([]))
    (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([]))
    (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork
    (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork
    (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([]))
    (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([]))
    (.tip ([])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork
    (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork
    (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([])))
    (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([])))
    (.fork (.tip ([])) (.tip ([])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork
    (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork
    (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))
    (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork
    (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork
    (.tip ([])) (.tip ([])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip
    ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip
    ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([])))
    (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([])))
    (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork
    (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork
    (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))
    (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([]))
    (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([]))
    (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip
    ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip
    ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([])))
    (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([])))
    (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([]))
    (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([]))
    (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))
    (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))
    (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip
    ([])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip
    ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork
    (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork
    (.tip ([])) (.tip ([]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([])) (.tip ([])))
    (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip ([])))
    (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork (.tip ([])) (.tip
    ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip ([])) (.tip
    ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.fork (.tip
    ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))) (.fork (.fork (.fork (.fork
    (.tip ([])) (.tip ([]))) (.tip ([]))) (.fork (.tip ([])) (.tip ([])))) (.fork (.fork (.tip ([]))
    (.tip ([]))) (.fork (.tip ([])) (.tip ([]))))))))))) i)

/-- The stage with 38 crossings scanned. -/
noncomputable def stage38 : Stage :=
  readStage 38 264 6 [29, 73, 74, 75, 68, 72, 66, 70, 71, 58, 69, 62, 64, 67,
  27, 65, 60, 63, 56, 61, 42, 59, 52, 57, 46, 54, 55, 40, 53, 49, 50, 51, 21, 48, 44, 47, 14, 45,
  36, 43, 38, 41, 34, 39, 32, 37, 0, 35, 30, 33, 9, 31, 24, 28, 23, 26, 17, 25, 20, 22, 19, 3, 18,
  5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1, 2, 7] [(1, 7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10),
  (11, 3), (10, 12), (13, 5), (12, 14), (15, 3), (5, 17), (16, 14), (3, 19), (18, 14), (19, 21),
  (20, 22), (22, 14), (17, 25), (25, 23), (23, 27), (26, 14), (24, 28), (28, 0), (9, 31), (31, 29),
  (30, 32), (33, 29), (0, 34), (35, 29), (32, 36), (37, 29), (34, 38), (39, 27), (38, 40), (41, 29),
  (36, 42), (43, 29), (14, 44), (45, 27), (44, 46), (47, 21), (21, 48), (49, 50), (51, 46), (40,
  52), (53, 27), (46, 54), (55, 27), (52, 56), (57, 29), (42, 58), (59, 29), (56, 60), (61, 27),
  (60, 62), (63, 29), (27, 65), (62, 66), (64, 67), (58, 68), (69, 29), (66, 70), (71, 29), (68,
  72), (29, 74), (73, 75)] (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [] 0 119 [0x1180800014001])) (.tip (readGen [] 16 145
  [0x4c02000dc010408041f0060020007c01300800194004]))) (.tip (readGen [] 16 143
  [0x44020108801800800220002]))) (.fork (.tip (readGen [] 6 133 [])) (.tip (readGen
  [] 9 137 [])))) (.fork (.fork (.tip (readGen [] 15 141
  [0xf80800338058020008d00a008001e804c02000300120080007c005])) (.tip (readGen [] 5 127
  [0x34020002300d00800048002]))) (.fork (.tip (readGen [] 11 135
  [0x5802000d901300800188002])) (.tip (readGen [] 16 145 [0x1300800370001]))))) (.fork
  (.fork (.fork (.tip (readGen [] 4 129 [])) (.tip (readGen [] 5 127
  [0x3a02000410118080008c002]))) (.fork (.tip (readGen [] 15 145 [])) (.tip (readGen
  [] 8 133 [])))) (.fork (.fork (.tip (readGen [] 16 145 [])) (.tip (readGen [] 16
  147 []))) (.fork (.tip (readGen [] 12 139 [])) (.tip (readGen [] 13 141
  [])))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 4 129 [])) (.tip (readGen []
  17 147 []))) (.fork (.tip (readGen [] 14 143 [0x13008003bc001])) (.tip (readGen
  [] 13 141 [])))) (.fork (.fork (.tip (readGen [] 17 145 [])) (.tip (readGen []
  10 137 []))) (.fork (.tip (readGen [] 9 133 [0xa008002a4041020106b012008001ac003]))
  (.tip (readGen [] 11 137 []))))) (.fork (.fork (.fork (.tip (readGen [] 10 133
  [0xa00800260001])) (.tip (readGen [] 11 137 []))) (.fork (.tip (readGen [] 14 143
  [])) (.tip (readGen [] 14 141
  [0x130080038803e02010db00f0080036c02802000af00100800268041020105001500800140007])))) (.fork (.fork
  (.tip (readGen [] 4 127 [0x118080002c001])) (.tip (readGen [] 11 135
  [0x3f02010c40020080031003a02000b9019008001c0004]))) (.fork (.tip (readGen [] 14 141
  [0x130080036c001])) (.tip (readGen [] 14 141 []))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [] 1 121 [0x1180800018001])) (.tip (readGen [] 18 145
  []))) (.tip (readGen [] 13 143 []))) (.fork (.tip (readGen [] 12 137
  [0x2000f000e8080432001c02000c8010c08002d4041020104e01080800138049020104601600800118008, 0x34]))
  (.tip (readGen [] 12 139 [0x1180800314001])))) (.fork (.fork (.tip (readGen [] 7
  133 [0xd00800350001])) (.tip (readGen [] 9 133 [0x13008002a0001]))) (.fork (.tip
  (readGen [] 14 141 [0xd008003ec06402000db00d0080013c003])) (.tip (readGen [] 16 145
  [0x6402000dc011408041f0068020007c01040804194048020006501300800148006]))))) (.fork (.fork (.fork
  (.tip (readGen [] 9 131 [0xd008002cc03402000b20130080005c003])) (.tip (readGen [] 8
  133 []))) (.fork (.tip (readGen [] 10 133
  [0x2802000e800fc08041cc020020007301180800154004])) (.tip (readGen [] 8 137 [])))) (.fork
  (.fork (.tip (readGen [] 16 145 [0x3402000dc019008001f001c020006500d008000ac004])) (.tip
  (readGen [] 11 139 []))) (.fork (.tip (readGen [] 13 141
  [0x3a02000c3011808001d8002])) (.tip (readGen [] 14 139 [0x11808003d4001])))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [] 2 123 [0x1180800034001])) (.tip (readGen []
  20 151 [0x16008003f0001]))) (.fork (.tip (readGen [] 13 139
  [0x5808003b803d020004d01600800120003])) (.tip (readGen [] 16 143
  [0x1002000f90160080033c035020106600c0080019803e020103200c008000c8006])))) (.fork (.fork (.tip
  (readGen [] 18 151 [])) (.tip (readGen [] 13 137
  [0x4602000f800d008003cc04c02000df01c008001e0004]))) (.fork (.tip (readGen [] 12 139
  [0xe80800210001])) (.tip (readGen [] 14 145 []))))) (.fork (.fork (.fork (.tip
  (readGen [] 7 129 [0x1180800340001])) (.tip (readGen [] 11 137
  [0x34020009d00a008001d4002]))) (.fork (.tip (readGen [] 12 139 [0x1300800314001])) (.tip
  (readGen [] 17 149 [])))) (.fork (.fork (.tip (readGen [] 4 129 [])) (.tip
  (readGen [] 12 139 []))) (.fork (.tip (readGen [] 17 149 [])) (.tip
  (readGen [] 21 155 [])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [] 2 123 [0x1180800038001])) (.tip (readGen [] 13 137
  [0x5202000f800a008003cc002]))) (.tip (readGen [] 16 141 [0x16008000a0001]))) (.fork (.tip
  (readGen [] 6 133 [])) (.tip (readGen [] 9 135 [])))) (.fork (.fork (.tip
  (readGen [] 19 149 [0x43020103701c008000dc002])) (.tip (readGen [] 8 135 [])))
  (.fork (.tip (readGen [] 12 139 [])) (.tip (readGen [] 15 145 []))))) (.fork
  (.fork (.fork (.tip (readGen [] 6 131 [0x1600800348001])) (.tip (readGen [] 9 137
  []))) (.fork (.tip (readGen [] 17 149 [])) (.tip (readGen [] 7 135 []))))
  (.fork (.fork (.tip (readGen [] 17 147 [])) (.tip (readGen [] 10 135
  [0x13008002d0001]))) (.fork (.tip (readGen [] 11 139 [])) (.tip (readGen [] 13 137
  [0x3d02000f8011808003cc002])))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 3 125
  [0x4c020003c01180800040002])) (.tip (readGen [] 18 147 [0x46020008b007008000d8002])))
  (.fork (.tip (readGen [] 14 141
  [0x2000db00d008002f405802000af01080804268050020009a00f40804140034020005000a0080013c00b,
  0xa008003ec03402000e2010c080436c058])) (.tip (readGen [] 15 141
  [0x3c02000cb00a00800234043020107a0120080007c004])))) (.fork (.fork (.tip (readGen [] 18 147
  [0xe8080022c001])) (.tip (readGen [] 12 139 [0x3402000ea00e80800210002]))) (.fork
  (.tip (readGen [] 11 137 [0xa0080039c0410201075012008001d4003])) (.tip (readGen []
  13 143 []))))) (.fork (.fork (.fork (.tip (readGen [] 10 131
  [0x3d02010ed004008003a403602010b4008008002d004a0201072018008001c8006])) (.tip (readGen [] 15
  145 []))) (.fork (.tip (readGen [] 16 147 [])) (.tip (readGen [] 16 147
  [])))) (.fork (.fork (.tip (readGen [] 6 131 [0x4c02000d20130080010c002])) (.tip
  (readGen [] 13 139
  [0x20006e0160080016004c02000570070080013403002010480080080012003f0201033002008000cc00c,
  0x4902010ee00d0080038c04202010de01400800378046]))) (.fork (.tip (readGen [] 16 145
  [0xd008001f0001])) (.tip (readGen [] 14 141 [0x13008003ec001]))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readGen [] 2 125 [])) (.tip (readGen [] 19 147
  [0x13008001fc001]))) (.tip (readGen [] 18 149 [0x13008001f8001]))) (.fork (.tip
  (readGen [] 13 141 [])) (.tip (readGen [] 13 141 [0xe8080030c001])))) (.fork
  (.fork (.tip (readGen [] 18 149 [0xdc08041f8001])) (.tip (readGen [] 8 131
  [0x118080029c001]))) (.fork (.tip (readGen [] 17 147 [0x1600800214001])) (.tip
  (readGen [] 14 137
  [0x2000cd00d0080426804c0201050010408040d40600200035011008040bc060020002f01c0080008000c,
  0x3f02010ff008008003fc06e02010db0180080036c010]))))) (.fork (.fork (.fork (.tip (readGen []
  9 131 [0x7c02000b3013008002c803e020109b00c0080026c058020005300d0080005c006])) (.tip
  (readGen [] 9 133 [0xd00800374001]))) (.fork (.tip (readGen [] 12 137
  [0xfc08043c002002000f001300800320046020006300d00800138046020004901480800118007])) (.tip
  (readGen [] 11 135 [0xa00800364001])))) (.fork (.fork (.tip (readGen [] 19 151
  [])) (.tip (readGen [] 13 139
  [0x2010ee014008003b803a02000e30160080037804c020005800f808041200300200048007008000cc008, 0x42])))
  (.fork (.tip (readGen [] 14 145 [])) (.tip (readGen [] 17 145
  [0x4c02000f701c00800218002])))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 3 127
  [])) (.tip (readGen [] 20 153 []))) (.fork (.tip (readGen [] 13 141 [])) (.tip
  (readGen [] 16 145 [])))) (.fork (.fork (.tip (readGen [] 16 147 [])) (.tip
  (readGen [] 13 139
  [0x4102010ee015008003b804c02000de00fc080412002c020004800d008000cc006]))) (.fork (.tip
  (readGen [] 14 143 [0x3702010ef004008003bc002])) (.tip (readGen [] 14 143
  [0x13008003bc001]))))) (.fork (.fork (.fork (.tip (readGen [] 16 147 [])) (.tip
  (readGen [] 14 141 [0x3402000af00d0080019c002]))) (.fork (.tip (readGen [] 12 139
  [])) (.tip (readGen [] 14 143 [])))) (.fork (.fork (.tip (readGen [] 5 131
  [])) (.tip (readGen [] 13 139
  [0x2000ee00e8080038c03f02010de00e0080037804c0200058011c0804120060020004801f008000cc009,
  0xe408043b8020]))) (.fork (.tip (readGen [] 19 153 [])) (.tip (readGen [] 15 143
  []))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 1 121
  [0xe8080000c001])) (.tip (readGen [] 12 135 [0xf408003c4001]))) (.tip (readGen
  [] 18 147 [0x2802001030040080022c0410201036012008000d8004]))) (.fork (.tip (readGen [] 6
  131 [0xa00800348001])) (.tip (readGen [] 10 139 [])))) (.fork (.fork (.tip
  (readGen [] 17 145 [0xfc08043dc03802000f701600800224050020108601e00800218005])) (.tip
  (readGen [] 7 131 [0x1300800288001]))) (.fork (.tip (readGen [] 12 137
  [0x2802000f001f00800320046020006300d0080013803f020104600680800118006])) (.tip (readGen [] 14
  141 [0x118080038807002000db00d008002bc028020009a01900800140005]))))) (.fork (.fork (.fork (.tip
  (readGen [] 4 125 [0xf4080027c001])) (.tip (readGen [] 6 129
  [0x3a02000d301180800090002]))) (.fork (.tip (readGen [] 17 147
  [0xfc08041f4038020007d013008000b0003])) (.tip (readGen [] 8 131 [0x10c0800308001]))))
  (.fork (.fork (.tip (readGen [] 16 143 [0x16008000c8001])) (.tip (readGen [] 9 133
  [0xa008001ac001]))) (.fork (.tip (readGen [] 12 137
  [0x13008003c003402000c801300800118003])) (.tip (readGen [] 13 139 [])))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [] 4 127 [0x43020003e0118080002c002])) (.tip (readGen
  [] 18 149 [0x36020107e005008001f8002]))) (.fork (.tip (readGen [] 13 141 [])) (.tip
  (readGen [] 15 143 [0xd00800368001])))) (.fork (.fork (.tip (readGen [] 17 143
  [])) (.tip (readGen [] 10 137 []))) (.fork (.tip (readGen [] 11 139 [])) (.tip
  (readGen [] 11 135 []))))) (.fork (.fork (.fork (.tip (readGen [] 10 133
  [0x4008003a003f020109800800800260003])) (.tip (readGen [] 15 143
  [0x104080436804802000da00d008002c0058020005a007008000b8005]))) (.fork (.tip (readGen [] 14
  141 [0xd00800140001])) (.tip (readGen [] 12 139 [])))) (.fork (.fork (.tip
  (readGen [] 5 131 [])) (.tip (readGen [] 12 139 [0x3f02010c500200800314002])))
  (.fork (.tip (readGen [] 15 143 [0xd008000b8001])) (.tip (readGen [] 17 147
  [0x3e020107d00c008001f4002]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [] 1 123 [])) (.tip (readGen [] 18 143 []))) (.tip (readGen [] 18 151 [])))
  (.fork (.tip (readGen [] 12 135 [0x3d02000be010c08002d802802000ae0160080011c004])) (.tip
  (readGen [] 13 143 [])))) (.fork (.fork (.tip (readGen [] 17 145
  [0x37020108600d00800098002])) (.tip (readGen [] 10 135 [0x13008001a4001]))) (.fork (.tip
  (readGen [] 17 149 [])) (.tip (readGen [] 14 139
  [0x4008003f803e02010f500c008003d4003]))))) (.fork (.fork (.fork (.tip (readGen [] 9 133
  [0x5802000a9004008001ac002])) (.tip (readGen [] 10 135 [0x130080025c001]))) (.fork (.tip
  (readGen [] 11 137 [0x10c08041d4001])) (.tip (readGen [] 9 135
  [0xd00800304001])))) (.fork (.fork (.tip (readGen [] 15 141 [0x4c020007a00f0080007c002]))
  (.tip (readGen [] 13 141 []))) (.fork (.tip (readGen [] 12 141 [])) (.tip
  (readGen [] 15 143 [])))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 3 127
  [])) (.tip (readGen [] 16 145 []))) (.fork (.tip (readGen [] 14 143
  [0x3f02010ef00e008003bc002])) (.tip (readGen [] 15 141 [0xf80800338001])))) (.fork (.fork
  (.tip (readGen [] 15 143 [0x13008001ec001])) (.tip (readGen [] 12 137
  [0x3402000c801300800118002]))) (.fork (.tip (readGen [] 13 139
  [0x2000e30190080037803a020006e01600800160034020004d010408041200600200048013008000cc00a,
  0x3902010ee008008003b803a])) (.tip (readGen [] 11 139 []))))) (.fork (.fork (.fork (.tip
  (readGen [] 7 131 [])) (.tip (readGen [] 12 141 []))) (.fork (.tip
  (readGen [] 11 135 [0xe80800178001])) (.tip (readGen [] 10 137 [])))) (.fork
  (.fork (.tip (readGen [] 4 127 [0xe808000e4001])) (.tip (readGen [] 15 145 [])))
  (.fork (.tip (readGen [] 18 151 [])) (.tip (readGen [] 21 153
  [0x3f020108f00e0080023c002])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [] 2 125 [])) (.tip (readGen [] 19 151 []))) (.tip (readGen [] 16
  139 [0x3d020108800e008000a4002]))) (.fork (.tip (readGen [] 7 135 [])) (.tip
  (readGen [] 14 145 [])))) (.fork (.fork (.tip (readGen [] 6 131
  [0xa00800348001])) (.tip (readGen [] 8 133 [0xd00800248001]))) (.fork (.tip
  (readGen [] 13 141 [])) (.tip (readGen [] 14 143 []))))) (.fork (.fork (.fork
  (.tip (readGen [] 8 129 [0x11808002c4046020006801180800054003])) (.tip (readGen []
  8 133 [0x4c02000c000d00800248002]))) (.fork (.tip (readGen [] 10 135
  [0x4008003b407002000b4004008001c8003])) (.tip (readGen [] 7 133 [0xd00800350001]))))
  (.fork (.fork (.tip (readGen [] 14 143 [])) (.tip (readGen [] 10 135
  [0x16008003b404c02000b400d008001c8003]))) (.fork (.tip (readGen [] 11 137
  [0x13008001d4001])) (.tip (readGen [] 14 141 [])))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [] 5 131 [])) (.tip (readGen [] 19 151 []))) (.fork (.tip
  (readGen [] 12 137 [0x3402000f00190080032003a020004e00400800118004])) (.tip
  (readGen [] 16 145 [0x36020107c00e008001f0002])))) (.fork (.fork (.tip (readGen []
  17 149 [])) (.tip (readGen [] 13 139 [0xf408043b803402000de010c0804120003]))) (.fork
  (.tip (readGen [] 10 137 [])) (.tip (readGen [] 13 141
  [0x4602000ec00e8080030c002]))))) (.fork (.fork (.fork (.tip (readGen [] 6 127
  [0x1180800074001])) (.tip (readGen [] 10 135 [0x4c02000b400d008001c8002]))) (.fork (.tip
  (readGen [] 11 135 [0x160080031003a020005e00d00800170003])) (.tip (readGen [] 15
  145 [])))) (.fork (.fork (.tip (readGen [] 3 125 [0x11808000f0001])) (.tip
  (readGen [] 11 135 [0xe808002f0001]))) (.fork (.tip (readGen [] 16 147 []))
  (.tip (readGen [] 15 145 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [] 3 125 [0x4c020001000e80800020002])) (.tip (readGen [] 19 145
  [0xa0080023803f0201037002008000dc003]))) (.tip (readGen [] 19 151 []))) (.fork (.tip
  (readGen [] 13 139 [0x4602000ee00e80800120002])) (.tip (readGen [] 14 141
  [0x130080019c001])))) (.fork (.fork (.tip (readGen [] 18 147
  [0x16020008b0130080021c0410201036012008000d8004])) (.tip (readGen [] 9 135 []))) (.fork
  (.tip (readGen [] 15 145 [])) (.tip (readGen [] 12 141 []))))) (.fork (.fork
  (.fork (.tip (readGen [] 10 135 [0x16008003b405802000b400d008001c8003])) (.tip
  (readGen [] 11 139 []))) (.fork (.tip (readGen [] 14 143 [0x12408043bc001]))
  (.tip (readGen [] 13 139
  [0x2010ee012008003b804602000e30130080037803a020005800fc08041200380200048013008000cc008, 0x41]))))
  (.fork (.fork (.tip (readGen [] 20 153 [])) (.tip (readGen [] 15 143
  [0xa00800368045020107b01a008001ec04c020005a00fc08040b8038020002e01100800078007]))) (.fork (.tip
  (readGen [] 15 143 [0xfc080436803802000da013008002c0034020005a004008000b8005])) (.tip
  (readGen [] 18 149 [0x4008001f8001])))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [] 5 129 [0xe80800100001])) (.tip (readGen [] 22 157 []))) (.fork (.tip
  (readGen [] 15 145 [])) (.tip (readGen [] 17 147
  [0x4b02010850140080021403c020107d008008001f4004])))) (.fork (.fork (.tip (readGen [] 15 141
  [0xf808000c0001])) (.tip (readGen [] 15 145 []))) (.fork (.tip (readGen [] 11
  135 [0x13008001c0001])) (.tip (readGen [] 15 147 []))))) (.fork (.fork (.fork (.tip
  (readGen [] 16 145 [0x7008001f0001])) (.tip (readGen [] 5 129 []))) (.fork (.tip
  (readGen [] 12 137 [0x1002000c801f00800118002])) (.tip (readGen [] 14 141
  [0x40080036c001])))) (.fork (.fork (.tip (readGen [] 5 129 [0x28020004200d00800100002]))
  (.tip (readGen [] 7 129 [0x10c0800250001]))) (.fork (.tip (readGen [] 20 151
  [])) (.tip (readGen [] 15 141 [0x1300800234001]))))))))))

end KnightMoveScan

end Knot
