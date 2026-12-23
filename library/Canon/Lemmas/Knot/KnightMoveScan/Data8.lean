/-
Data of the scan of the diagram with 38 crossings, part 8.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data7

/-!
# Data of the scan of the counterexample, part 8

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 23 to 24 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 23. -/
noncomputable def step23 : Step where
  points := [44, 47]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x155eb9604])) (.tip ([0x2e5eb9604]))) (.tip ([0x155eb9604]))) (.fork
    (.tip ([0x2e5eb9604])) (.tip ([0x2a5eb9604])))) (.fork (.fork (.tip ([0x1b5eb9604])) (.tip
    ([0x2e5eb9604]))) (.fork (.tip ([0x1b5eb9604])) (.tip ([0x2e5eb9604]))))) (.fork (.fork (.fork
    (.tip ([0x155eb9604])) (.tip ([0x1b5eb9604]))) (.fork (.tip ([0x2a5eb9604])) (.tip
    ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2a5eb9604])) (.tip ([0x1d5eb9604]))) (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x155eb9604])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x155eb9604])) (.tip ([0x2a5eb9604]))) (.tip ([0x1b5eb9604]))) (.fork (.tip ([0x2e5eb9604]))
    (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2a5eb9604])) (.tip ([0x1b5eb9604]))) (.fork
    (.tip ([0x1d5eb9604])) (.tip ([0x2e5eb9604]))))) (.fork (.fork (.fork (.tip ([0x1d5eb9604]))
    (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x1b5eb9604])) (.tip ([0x285eb9604])))) (.fork (.fork
    (.tip ([0x155eb9604])) (.tip ([0x2a5eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x2a5eb9604]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip
    ([0x2a5eb9604]))) (.tip ([0x155eb9604]))) (.fork (.tip ([0x285eb9604])) (.tip ([0x2e5eb9604]))))
    (.fork (.fork (.tip ([0x2a5eb9604])) (.tip ([0x2e5eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip
    ([0x285eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip ([0x155eb9604]))) (.fork
    (.tip ([0x155eb9604])) (.tip ([0x285eb9604])))) (.fork (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x155eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip ([0x155eb9604])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2e5eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2a5eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip
    ([0x155eb9604])) (.tip ([0x285eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip
    ([0x1d5eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip ([0x1d5eb9604])))) (.fork (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x2a5eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x2e5eb9604])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b5eb9604]))
    (.tip ([0x2e5eb9604]))) (.tip ([0x155eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2a5eb9604])) (.tip ([0x2e5eb9604]))) (.fork (.tip
    ([0x1b5eb9604])) (.tip ([0x2e5eb9604]))))) (.fork (.fork (.fork (.tip ([0x1d5eb9604])) (.tip
    ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip ([0x285eb9604])) (.tip
    ([0x155eb9604])))))) (.fork (.fork (.fork (.fork (.tip ([0x2e5eb9604])) (.tip ([0x155eb9604])))
    (.fork (.tip ([0x2e5eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x1d5eb9604]))
    (.tip ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip ([0x285eb9604]))))) (.fork (.fork
    (.fork (.tip ([0x155eb9604])) (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x1d5eb9604])) (.tip
    ([0x285eb9604])))) (.fork (.fork (.tip ([0x1b5eb9604])) (.tip ([0x285eb9604]))) (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x2e5eb9604]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x2e5eb9604]))) (.tip ([0x1b5eb9604]))) (.fork (.tip ([0x2e5eb9604]))
    (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x1d5eb9604])) (.tip ([0x2e5eb9604]))) (.fork
    (.tip ([0x155eb9604])) (.tip ([0x2e5eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604]))
    (.tip ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip ([0x2a5eb9604])))) (.fork (.fork
    (.tip ([0x155eb9604])) (.tip ([0x1b5eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x155eb9604])))))) (.fork (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip ([0x1b5eb9604])))
    (.fork (.tip ([0x285eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x155eb9604]))
    (.tip ([0x155eb9604]))) (.fork (.tip ([0x1d5eb9604])) (.tip ([0x155eb9604]))))) (.fork (.fork
    (.fork (.tip ([0x1d5eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip
    ([0x285eb9604])))) (.fork (.fork (.tip ([0x2e5eb9604])) (.tip ([0x285eb9604]))) (.fork (.tip
    ([0x155eb9604])) (.tip ([0x285eb9604]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1b5eb9604])) (.tip ([0x2e5eb9604]))) (.tip ([0x155eb9604]))) (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x285eb9604])))) (.fork (.fork (.tip ([0x1b5eb9604])) (.tip
    ([0x2e5eb9604]))) (.fork (.tip ([0x1b5eb9604])) (.tip ([0x285eb9604]))))) (.fork (.fork (.fork
    (.tip ([0x155eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip
    ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2a5eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip
    ([0x1b5eb9604])) (.tip ([0x155eb9604])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x155eb9604])) (.tip ([0x2a5eb9604]))) (.tip ([0x1b5eb9604]))) (.fork (.tip ([0x285eb9604]))
    (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x1d5eb9604])) (.tip ([0x1b5eb9604]))) (.fork
    (.tip ([0x1d5eb9604])) (.tip ([0x2e5eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604]))
    (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x1d5eb9604])) (.tip ([0x2a5eb9604])))) (.fork (.fork
    (.tip ([0x1b5eb9604])) (.tip ([0x285eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x285eb9604]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip
    ([0x2e5eb9604]))) (.tip ([0x155eb9604]))) (.fork (.tip ([0x2a5eb9604])) (.tip ([0x2e5eb9604]))))
    (.fork (.fork (.tip ([0x1d5eb9604])) (.tip ([0x285eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip
    ([0x2e5eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip ([0x155eb9604]))) (.fork
    (.tip ([0x155eb9604])) (.tip ([0x2a5eb9604])))) (.fork (.fork (.tip ([0x155eb9604])) (.tip
    ([0x1b5eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip ([0x155eb9604])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x155eb9604])) (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x2a5eb9604])) (.tip
    ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2e5eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip
    ([0x155eb9604])) (.tip ([0x2a5eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip
    ([0x155eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x2e5eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip
    ([0x2a5eb9604])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x155eb9604]))
    (.tip ([0x2e5eb9604]))) (.tip ([0x155eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x1d5eb9604])) (.tip ([0x285eb9604]))) (.fork (.tip
    ([0x155eb9604])) (.tip ([0x2e5eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip
    ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip
    ([0x285eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x155eb9604])))))) (.fork (.fork (.fork (.fork (.tip ([0x2e5eb9604])) (.tip ([0x155eb9604])))
    (.fork (.tip ([0x2e5eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x1d5eb9604]))
    (.tip ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip ([0x285eb9604]))))) (.fork (.fork
    (.fork (.tip ([0x155eb9604])) (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2e5eb9604])) (.tip ([0x285eb9604]))) (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x2e5eb9604]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x2e5eb9604]))) (.tip ([0x1b5eb9604]))) (.fork (.tip ([0x2e5eb9604]))
    (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x1d5eb9604])) (.tip ([0x1b5eb9604]))) (.fork
    (.tip ([0x155eb9604])) (.tip ([0x2e5eb9604]))))) (.fork (.fork (.fork (.tip ([0x1d5eb9604]))
    (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip ([0x285eb9604])))) (.fork (.fork
    (.tip ([0x155eb9604])) (.tip ([0x285eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x155eb9604])))))) (.fork (.fork (.fork (.fork (.tip ([0x1b5eb9604])) (.tip ([0x1b5eb9604])))
    (.fork (.tip ([0x2e5eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x155eb9604]))
    (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x2a5eb9604])) (.tip ([0x155eb9604]))))) (.fork (.fork
    (.fork (.tip ([0x1d5eb9604])) (.tip ([0x2e5eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip
    ([0x285eb9604])))) (.fork (.fork (.tip ([0x285eb9604])) (.tip ([0x285eb9604]))) (.fork (.tip
    ([0x155eb9604])) (.tip ([0x2e5eb9604])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x155eb9604])) (.tip ([0x2e5eb9604]))) (.tip ([0x155eb9604]))) (.fork
    (.tip ([0x2e5eb9604])) (.tip ([0x285eb9604])))) (.fork (.fork (.tip ([0x1b5eb9604])) (.tip
    ([0x2e5eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip ([0x2e5eb9604]))))) (.fork (.fork (.fork
    (.tip ([0x155eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip ([0x2a5eb9604])) (.tip
    ([0x285eb9604])))) (.fork (.fork (.tip ([0x2a5eb9604])) (.tip ([0x1d5eb9604]))) (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x155eb9604])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x155eb9604])) (.tip ([0x2a5eb9604]))) (.tip ([0x1b5eb9604]))) (.fork (.tip ([0x2e5eb9604]))
    (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2a5eb9604])) (.tip ([0x1b5eb9604]))) (.fork
    (.tip ([0x1d5eb9604])) (.tip ([0x2e5eb9604]))))) (.fork (.fork (.fork (.tip ([0x1d5eb9604]))
    (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x1b5eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork
    (.tip ([0x1b5eb9604])) (.tip ([0x2a5eb9604]))) (.fork (.tip ([0x285eb9604])) (.tip
    ([0x2a5eb9604]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip
    ([0x2e5eb9604]))) (.tip ([0x155eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip ([0x285eb9604]))))
    (.fork (.fork (.tip ([0x1d5eb9604])) (.tip ([0x2e5eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip
    ([0x2e5eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip ([0x155eb9604]))) (.fork
    (.tip ([0x155eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x155eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip ([0x155eb9604])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x155eb9604])) (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2e5eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip
    ([0x155eb9604])) (.tip ([0x2a5eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip
    ([0x2a5eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip ([0x285eb9604])))) (.fork (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x2a5eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip
    ([0x2e5eb9604])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b5eb9604]))
    (.tip ([0x285eb9604]))) (.tip ([0x155eb9604]))) (.fork (.tip ([0x285eb9604])) (.tip
    ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x1d5eb9604])) (.tip ([0x2e5eb9604]))) (.fork (.tip
    ([0x155eb9604])) (.tip ([0x2e5eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip
    ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x155eb9604])))))) (.fork (.fork (.fork (.fork (.tip ([0x2e5eb9604])) (.tip ([0x155eb9604])))
    (.fork (.tip ([0x2e5eb9604])) (.tip ([0x285eb9604])))) (.fork (.fork (.tip ([0x1d5eb9604]))
    (.tip ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip ([0x285eb9604]))))) (.fork (.fork
    (.fork (.tip ([0x155eb9604])) (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x285eb9604])))) (.fork (.fork (.tip ([0x2e5eb9604])) (.tip ([0x2a5eb9604]))) (.fork (.tip
    ([0x2a5eb9604])) (.tip ([0x2e5eb9604]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x2a5eb9604]))) (.tip ([0x1b5eb9604]))) (.fork (.tip ([0x2e5eb9604]))
    (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x1d5eb9604])) (.tip ([0x1b5eb9604]))) (.fork
    (.tip ([0x155eb9604])) (.tip ([0x2e5eb9604]))))) (.fork (.fork (.fork (.tip ([0x1d5eb9604]))
    (.tip ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork
    (.tip ([0x155eb9604])) (.tip ([0x1b5eb9604]))) (.fork (.tip ([0x285eb9604])) (.tip
    ([0x155eb9604])))))) (.fork (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip ([0x1b5eb9604])))
    (.fork (.tip ([0x2e5eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x155eb9604]))
    (.tip ([0x155eb9604]))) (.fork (.tip ([0x1d5eb9604])) (.tip ([0x155eb9604]))))) (.fork (.fork
    (.fork (.tip ([0x1d5eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip
    ([0x285eb9604])))) (.fork (.fork (.tip ([0x2e5eb9604])) (.tip ([0x2e5eb9604]))) (.fork (.tip
    ([0x155eb9604])) (.tip ([0x2e5eb9604]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1b5eb9604])) (.tip ([0x2e5eb9604]))) (.tip ([0x155eb9604]))) (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2a5eb9604])) (.tip
    ([0x285eb9604]))) (.fork (.tip ([0x1b5eb9604])) (.tip ([0x2e5eb9604]))))) (.fork (.fork (.fork
    (.tip ([0x155eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip
    ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2e5eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x155eb9604])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b5eb9604])) (.tip ([0x285eb9604]))) (.tip ([0x155eb9604]))) (.fork (.tip ([0x2e5eb9604]))
    (.tip ([0x2a5eb9604])))) (.fork (.fork (.tip ([0x1d5eb9604])) (.tip ([0x1b5eb9604]))) (.fork
    (.tip ([0x1d5eb9604])) (.tip ([0x285eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604]))
    (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x1d5eb9604])) (.tip ([0x2a5eb9604])))) (.fork (.fork
    (.tip ([0x1b5eb9604])) (.tip ([0x285eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x2e5eb9604]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip
    ([0x285eb9604]))) (.tip ([0x155eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip ([0x2e5eb9604]))))
    (.fork (.fork (.tip ([0x1d5eb9604])) (.tip ([0x2e5eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip
    ([0x2e5eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip ([0x155eb9604]))) (.fork
    (.tip ([0x155eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x155eb9604])) (.tip
    ([0x1b5eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip ([0x155eb9604])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x155eb9604])) (.tip ([0x1b5eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x155eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip
    ([0x1d5eb9604])) (.tip ([0x155eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip
    ([0x155eb9604]))) (.fork (.tip ([0x285eb9604])) (.tip ([0x285eb9604])))) (.fork (.fork (.tip
    ([0x155eb9604])) (.tip ([0x2e5eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip
    ([0x2e5eb9604])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x155eb9604]))
    (.tip ([0x2e5eb9604]))) (.tip ([0x155eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2a5eb9604])) (.tip ([0x2e5eb9604]))) (.fork (.tip
    ([0x155eb9604])) (.tip ([0x2e5eb9604]))))) (.fork (.fork (.fork (.tip ([0x155eb9604])) (.tip
    ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x155eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x155eb9604])))))) (.fork (.fork (.fork (.fork (.tip ([0x2e5eb9604])) (.tip ([0x155eb9604])))
    (.fork (.tip ([0x2e5eb9604])) (.tip ([0x285eb9604])))) (.fork (.fork (.tip ([0x1d5eb9604]))
    (.tip ([0x155eb9604]))) (.fork (.tip ([0x155eb9604])) (.tip ([0x285eb9604]))))) (.fork (.fork
    (.fork (.tip ([0x155eb9604])) (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x285eb9604])))) (.fork (.fork (.tip ([0x2e5eb9604])) (.tip ([0x2e5eb9604]))) (.fork (.tip
    ([0x2e5eb9604])) (.tip ([0x2e5eb9604]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x155eb9604])) (.tip ([0x285eb9604]))) (.tip ([0x1b5eb9604]))) (.fork (.tip ([0x285eb9604]))
    (.tip ([0x2e5eb9604])))) (.fork (.fork (.tip ([0x2a5eb9604])) (.tip ([0x1b5eb9604]))) (.fork
    (.tip ([0x1d5eb9604])) (.tip ([0x285eb9604]))))) (.fork (.fork (.fork (.tip ([0x1d5eb9604]))
    (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x1b5eb9604])) (.tip ([0x285eb9604])))) (.fork (.fork
    (.tip ([0x155eb9604])) (.tip ([0x285eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip
    ([0x2a5eb9604])))))) (.fork (.fork (.fork (.fork (.tip ([0x1b5eb9604])) (.tip ([0x1b5eb9604])))
    (.fork (.tip ([0x2a5eb9604])) (.tip ([0x2a5eb9604])))) (.fork (.fork (.tip ([0x2a5eb9604]))
    (.tip ([0x1d5eb9604]))) (.fork (.tip ([0x2e5eb9604])) (.tip ([0x155eb9604]))))) (.fork (.fork
    (.fork (.tip ([0x1b5eb9604])) (.tip ([0x2e5eb9604]))) (.fork (.tip ([0x1b5eb9604])) (.tip
    ([0x2a5eb9604])))) (.fork (.fork (.tip ([0x2e5eb9604])) (.tip ([0x2e5eb9604]))) (.fork (.tip
    ([0x155eb9604])) (.tip ([0x285eb9604]))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))) (.tip
    ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2a5ebd604])))) (.fork (.fork (.tip
    ([0x1b5ebd604])) (.tip ([0x2f5ebd604]))) (.fork (.tip ([0x1b5ebd604])) (.tip ([0x2f5ebd604])))))
    (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x1b5ebd604]))) (.fork (.tip
    ([0x2a5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2a5ebd604])) (.tip
    ([0x1d5ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x155ebd604])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x2a5ebd604]))) (.tip ([0x1b5ebd604]))) (.fork
    (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2a5ebd604])) (.tip
    ([0x1b5ebd604]))) (.fork (.tip ([0x1d5ebd604])) (.tip ([0x2f5ebd604]))))) (.fork (.fork (.fork
    (.tip ([0x1d5ebd604])) (.tip ([0x1d5ebd604]))) (.fork (.tip ([0x1b5ebd604])) (.tip
    ([0x285ebd604])))) (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x2a5ebd604]))) (.fork (.tip
    ([0x2f5ebd604])) (.tip ([0x2a5ebd604]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x155ebd604])) (.tip ([0x2a5ebd604]))) (.tip ([0x155ebd604]))) (.fork (.tip ([0x285ebd604]))
    (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2a5ebd604])) (.tip ([0x2f5ebd604]))) (.fork
    (.tip ([0x155ebd604])) (.tip ([0x285ebd604]))))) (.fork (.fork (.fork (.tip ([0x155ebd604]))
    (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x285ebd604])))) (.fork (.fork
    (.tip ([0x2f5ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x155ebd604])))))) (.fork (.fork (.fork (.fork (.tip ([0x2f5ebd604])) (.tip ([0x155ebd604])))
    (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2a5ebd604]))
    (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x285ebd604]))))) (.fork (.fork
    (.fork (.tip ([0x155ebd604])) (.tip ([0x1d5ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x1d5ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2a5ebd604]))) (.fork (.tip
    ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x1b5ebd604])) (.tip ([0x2f5ebd604]))) (.tip ([0x155ebd604]))) (.fork (.tip
    ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2a5ebd604])) (.tip
    ([0x2f5ebd604]))) (.fork (.tip ([0x1b5ebd604])) (.tip ([0x2f5ebd604]))))) (.fork (.fork (.fork
    (.tip ([0x1d5ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip
    ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip
    ([0x285ebd604])) (.tip ([0x155ebd604])))))) (.fork (.fork (.fork (.fork (.tip ([0x2f5ebd604]))
    (.tip ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork
    (.tip ([0x1d5ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip
    ([0x285ebd604]))))) (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x1d5ebd604]))) (.fork
    (.tip ([0x1d5ebd604])) (.tip ([0x285ebd604])))) (.fork (.fork (.tip ([0x1b5ebd604])) (.tip
    ([0x285ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604]))) (.tip ([0x1b5ebd604])))
    (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x1d5ebd604]))
    (.tip ([0x2f5ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))))) (.fork (.fork
    (.fork (.tip ([0x155ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip
    ([0x2a5ebd604])))) (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x1b5ebd604]))) (.fork (.tip
    ([0x2f5ebd604])) (.tip ([0x155ebd604])))))) (.fork (.fork (.fork (.fork (.tip ([0x155ebd604]))
    (.tip ([0x1b5ebd604]))) (.fork (.tip ([0x285ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork
    (.tip ([0x155ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x1d5ebd604])) (.tip
    ([0x155ebd604]))))) (.fork (.fork (.fork (.tip ([0x1d5ebd604])) (.tip ([0x155ebd604]))) (.fork
    (.tip ([0x155ebd604])) (.tip ([0x285ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x285ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x285ebd604]))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b5ebd604])) (.tip ([0x2f5ebd604]))) (.tip
    ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x285ebd604])))) (.fork (.fork (.tip
    ([0x1b5ebd604])) (.tip ([0x2f5ebd604]))) (.fork (.tip ([0x1b5ebd604])) (.tip ([0x285ebd604])))))
    (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip
    ([0x155ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2a5ebd604])) (.tip
    ([0x155ebd604]))) (.fork (.tip ([0x1b5ebd604])) (.tip ([0x155ebd604])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x2a5ebd604]))) (.tip ([0x1b5ebd604]))) (.fork
    (.tip ([0x285ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x1d5ebd604])) (.tip
    ([0x1b5ebd604]))) (.fork (.tip ([0x1d5ebd604])) (.tip ([0x2f5ebd604]))))) (.fork (.fork (.fork
    (.tip ([0x155ebd604])) (.tip ([0x1d5ebd604]))) (.fork (.tip ([0x1d5ebd604])) (.tip
    ([0x2a5ebd604])))) (.fork (.fork (.tip ([0x1b5ebd604])) (.tip ([0x285ebd604]))) (.fork (.tip
    ([0x2f5ebd604])) (.tip ([0x285ebd604]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x155ebd604])) (.tip ([0x2f5ebd604]))) (.tip ([0x155ebd604]))) (.fork (.tip ([0x2a5ebd604]))
    (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x1d5ebd604])) (.tip ([0x285ebd604]))) (.fork
    (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))))) (.fork (.fork (.fork (.tip ([0x155ebd604]))
    (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x2a5ebd604])))) (.fork (.fork
    (.tip ([0x155ebd604])) (.tip ([0x1b5ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x155ebd604])))))) (.fork (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x1d5ebd604])))
    (.fork (.tip ([0x2a5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604]))
    (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x2a5ebd604]))))) (.fork (.fork
    (.fork (.tip ([0x155ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604]))) (.fork (.tip
    ([0x155ebd604])) (.tip ([0x2a5ebd604])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))) (.tip ([0x155ebd604]))) (.fork (.tip
    ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x1d5ebd604])) (.tip
    ([0x285ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))))) (.fork (.fork (.fork
    (.tip ([0x155ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip
    ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x285ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip
    ([0x2f5ebd604])) (.tip ([0x155ebd604])))))) (.fork (.fork (.fork (.fork (.tip ([0x2f5ebd604]))
    (.tip ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork
    (.tip ([0x1d5ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip
    ([0x285ebd604]))))) (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x1d5ebd604]))) (.fork
    (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x285ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604]))) (.tip ([0x1b5ebd604])))
    (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x1d5ebd604]))
    (.tip ([0x1b5ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))))) (.fork (.fork
    (.fork (.tip ([0x1d5ebd604])) (.tip ([0x1d5ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip
    ([0x285ebd604])))) (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x285ebd604]))) (.fork (.tip
    ([0x2f5ebd604])) (.tip ([0x155ebd604])))))) (.fork (.fork (.fork (.fork (.tip ([0x1b5ebd604]))
    (.tip ([0x1b5ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork
    (.tip ([0x155ebd604])) (.tip ([0x1d5ebd604]))) (.fork (.tip ([0x2a5ebd604])) (.tip
    ([0x155ebd604]))))) (.fork (.fork (.fork (.tip ([0x1d5ebd604])) (.tip ([0x2f5ebd604]))) (.fork
    (.tip ([0x155ebd604])) (.tip ([0x285ebd604])))) (.fork (.fork (.tip ([0x285ebd604])) (.tip
    ([0x285ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604])))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604])))
    (.tip ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x285ebd604])))) (.fork (.fork
    (.tip ([0x1b5ebd604])) (.tip ([0x2f5ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip
    ([0x2f5ebd604]))))) (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x155ebd604]))) (.fork
    (.tip ([0x2a5ebd604])) (.tip ([0x285ebd604])))) (.fork (.fork (.tip ([0x2a5ebd604])) (.tip
    ([0x1d5ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x155ebd604])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x2a5ebd604]))) (.tip ([0x1b5ebd604]))) (.fork
    (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2a5ebd604])) (.tip
    ([0x1b5ebd604]))) (.fork (.tip ([0x1d5ebd604])) (.tip ([0x2f5ebd604]))))) (.fork (.fork (.fork
    (.tip ([0x1d5ebd604])) (.tip ([0x1d5ebd604]))) (.fork (.tip ([0x1b5ebd604])) (.tip
    ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x1b5ebd604])) (.tip ([0x2a5ebd604]))) (.fork (.tip
    ([0x285ebd604])) (.tip ([0x2a5ebd604]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x155ebd604])) (.tip ([0x2f5ebd604]))) (.tip ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604]))
    (.tip ([0x285ebd604])))) (.fork (.fork (.tip ([0x1d5ebd604])) (.tip ([0x2f5ebd604]))) (.fork
    (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))))) (.fork (.fork (.fork (.tip ([0x155ebd604]))
    (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork
    (.tip ([0x2f5ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x155ebd604])))))) (.fork (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x1d5ebd604])))
    (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604]))
    (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x2a5ebd604]))))) (.fork (.fork
    (.fork (.tip ([0x155ebd604])) (.tip ([0x2a5ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x285ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2a5ebd604]))) (.fork (.tip
    ([0x155ebd604])) (.tip ([0x2f5ebd604])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x1b5ebd604])) (.tip ([0x285ebd604]))) (.tip ([0x155ebd604]))) (.fork (.tip
    ([0x285ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x1d5ebd604])) (.tip
    ([0x2f5ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))))) (.fork (.fork (.fork
    (.tip ([0x155ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip
    ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip
    ([0x2f5ebd604])) (.tip ([0x155ebd604])))))) (.fork (.fork (.fork (.fork (.tip ([0x2f5ebd604]))
    (.tip ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x285ebd604])))) (.fork (.fork
    (.tip ([0x1d5ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip
    ([0x285ebd604]))))) (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x1d5ebd604]))) (.fork
    (.tip ([0x2f5ebd604])) (.tip ([0x285ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x2a5ebd604]))) (.fork (.tip ([0x2a5ebd604])) (.tip ([0x2f5ebd604]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2a5ebd604]))) (.tip ([0x1b5ebd604])))
    (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x1d5ebd604]))
    (.tip ([0x1b5ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))))) (.fork (.fork
    (.fork (.tip ([0x1d5ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip
    ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x1b5ebd604]))) (.fork (.tip
    ([0x285ebd604])) (.tip ([0x155ebd604])))))) (.fork (.fork (.fork (.fork (.tip ([0x155ebd604]))
    (.tip ([0x1b5ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork
    (.tip ([0x155ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x1d5ebd604])) (.tip
    ([0x155ebd604]))))) (.fork (.fork (.fork (.tip ([0x1d5ebd604])) (.tip ([0x155ebd604]))) (.fork
    (.tip ([0x155ebd604])) (.tip ([0x285ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x2f5ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b5ebd604])) (.tip ([0x2f5ebd604]))) (.tip
    ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip
    ([0x2a5ebd604])) (.tip ([0x285ebd604]))) (.fork (.tip ([0x1b5ebd604])) (.tip ([0x2f5ebd604])))))
    (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip
    ([0x155ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x155ebd604])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1b5ebd604])) (.tip ([0x285ebd604]))) (.tip ([0x155ebd604]))) (.fork
    (.tip ([0x2f5ebd604])) (.tip ([0x2a5ebd604])))) (.fork (.fork (.tip ([0x1d5ebd604])) (.tip
    ([0x1b5ebd604]))) (.fork (.tip ([0x1d5ebd604])) (.tip ([0x285ebd604]))))) (.fork (.fork (.fork
    (.tip ([0x155ebd604])) (.tip ([0x1d5ebd604]))) (.fork (.tip ([0x1d5ebd604])) (.tip
    ([0x2a5ebd604])))) (.fork (.fork (.tip ([0x1b5ebd604])) (.tip ([0x285ebd604]))) (.fork (.tip
    ([0x2f5ebd604])) (.tip ([0x2f5ebd604]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x155ebd604])) (.tip ([0x285ebd604]))) (.tip ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604]))
    (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x1d5ebd604])) (.tip ([0x2f5ebd604]))) (.fork
    (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))))) (.fork (.fork (.fork (.tip ([0x155ebd604]))
    (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork
    (.tip ([0x155ebd604])) (.tip ([0x1b5ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip
    ([0x155ebd604])))))) (.fork (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x1b5ebd604])))
    (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x155ebd604]))
    (.tip ([0x155ebd604]))) (.fork (.tip ([0x1d5ebd604])) (.tip ([0x155ebd604]))))) (.fork (.fork
    (.fork (.tip ([0x155ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x285ebd604])) (.tip
    ([0x285ebd604])))) (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))) (.fork (.tip
    ([0x155ebd604])) (.tip ([0x2f5ebd604])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))) (.tip ([0x155ebd604]))) (.fork (.tip
    ([0x2f5ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2a5ebd604])) (.tip
    ([0x2f5ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x2f5ebd604]))))) (.fork (.fork (.fork
    (.tip ([0x155ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip
    ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip
    ([0x2f5ebd604])) (.tip ([0x155ebd604])))))) (.fork (.fork (.fork (.fork (.tip ([0x2f5ebd604]))
    (.tip ([0x155ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x285ebd604])))) (.fork (.fork
    (.tip ([0x1d5ebd604])) (.tip ([0x155ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip
    ([0x285ebd604]))))) (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x1d5ebd604]))) (.fork
    (.tip ([0x2f5ebd604])) (.tip ([0x285ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x2f5ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip ([0x2f5ebd604]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x285ebd604]))) (.tip ([0x1b5ebd604])))
    (.fork (.tip ([0x285ebd604])) (.tip ([0x2f5ebd604])))) (.fork (.fork (.tip ([0x2a5ebd604]))
    (.tip ([0x1b5ebd604]))) (.fork (.tip ([0x1d5ebd604])) (.tip ([0x285ebd604]))))) (.fork (.fork
    (.fork (.tip ([0x1d5ebd604])) (.tip ([0x1d5ebd604]))) (.fork (.tip ([0x1b5ebd604])) (.tip
    ([0x285ebd604])))) (.fork (.fork (.tip ([0x155ebd604])) (.tip ([0x285ebd604]))) (.fork (.tip
    ([0x2f5ebd604])) (.tip ([0x2a5ebd604])))))) (.fork (.fork (.fork (.fork (.tip ([0x1b5ebd604]))
    (.tip ([0x1b5ebd604]))) (.fork (.tip ([0x2a5ebd604])) (.tip ([0x2a5ebd604])))) (.fork (.fork
    (.tip ([0x2a5ebd604])) (.tip ([0x1d5ebd604]))) (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x155ebd604]))))) (.fork (.fork (.fork (.tip ([0x1b5ebd604])) (.tip ([0x2f5ebd604]))) (.fork
    (.tip ([0x1b5ebd604])) (.tip ([0x2a5ebd604])))) (.fork (.fork (.tip ([0x2f5ebd604])) (.tip
    ([0x2f5ebd604]))) (.fork (.tip ([0x155ebd604])) (.tip ([0x285ebd604])))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 0) (.tip 1179)) (.tip 587)) (.fork (.tip 281) (.tip 860))) (.fork (.fork (.tip 136) (.tip
    717)) (.fork (.tip 439) (.tip 1025)))) (.fork (.fork (.fork (.tip 72) (.tip 651)) (.fork (.tip
    369) (.tip 948))) (.fork (.fork (.tip 202) (.tip 791)) (.fork (.tip 504) (.tip 1105))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 35) (.tip 1222)) (.tip 619)) (.fork (.tip 325) (.tip 904)))
    (.fork (.fork (.tip 168) (.tip 759)) (.fork (.tip 471) (.tip 1070)))) (.fork (.fork (.fork (.tip
    104) (.tip 683)) (.fork (.tip 401) (.tip 990))) (.fork (.fork (.tip 240) (.tip 823)) (.fork
    (.tip 548) (.tip 1137)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 1202))
    (.tip 603)) (.fork (.tip 304) (.tip 881))) (.fork (.fork (.tip 152) (.tip 739)) (.fork (.tip
    455) (.tip 1048)))) (.fork (.fork (.fork (.tip 88) (.tip 667)) (.fork (.tip 385) (.tip 971)))
    (.fork (.fork (.tip 222) (.tip 807)) (.fork (.tip 526) (.tip 1121))))) (.fork (.fork (.fork
    (.fork (.tip 55) (.tip 635)) (.fork (.tip 348) (.tip 925))) (.fork (.fork (.tip 184) (.tip 775))
    (.fork (.tip 487) (.tip 1089)))) (.fork (.fork (.fork (.tip 120) (.tip 699)) (.fork (.tip 420)
    (.tip 1008))) (.fork (.fork (.tip 259) (.tip 840)) (.fork (.tip 570) (.tip 1158))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 8) (.tip 1191)) (.tip 595)) (.fork (.tip 293)
    (.tip 869))) (.fork (.fork (.tip 144) (.tip 728)) (.fork (.tip 447) (.tip 1036)))) (.fork (.fork
    (.fork (.tip 80) (.tip 659)) (.fork (.tip 377) (.tip 959))) (.fork (.fork (.tip 211) (.tip 799))
    (.fork (.tip 515) (.tip 1113))))) (.fork (.fork (.fork (.fork (.tip 43) (.tip 627)) (.fork (.tip
    336) (.tip 915))) (.fork (.fork (.tip 176) (.tip 767)) (.fork (.tip 479) (.tip 1081)))) (.fork
    (.fork (.fork (.tip 112) (.tip 691)) (.fork (.tip 409) (.tip 999))) (.fork (.fork (.tip 248)
    (.tip 831)) (.fork (.tip 559) (.tip 1146)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    24) (.tip 1212)) (.tip 611)) (.fork (.tip 314) (.tip 892))) (.fork (.fork (.tip 160) (.tip 750))
    (.fork (.tip 463) (.tip 1059)))) (.fork (.fork (.fork (.tip 96) (.tip 675)) (.fork (.tip 393)
    (.tip 981))) (.fork (.fork (.tip 232) (.tip 815)) (.fork (.tip 537) (.tip 1129))))) (.fork
    (.fork (.fork (.fork (.tip 64) (.tip 643)) (.fork (.tip 359) (.tip 937))) (.fork (.fork (.tip
    194) (.tip 783)) (.fork (.tip 495) (.tip 1097)))) (.fork (.fork (.fork (.tip 128) (.tip 707))
    (.fork (.tip 431) (.tip 1017))) (.fork (.fork (.tip 270) (.tip 850)) (.fork (.tip 579) (.tip
    1169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip 1185)) (.tip
    591)) (.fork (.tip 287) (.tip 864))) (.fork (.fork (.tip 140) (.tip 723)) (.fork (.tip 443)
    (.tip 1031)))) (.fork (.fork (.fork (.tip 76) (.tip 655)) (.fork (.tip 373) (.tip 953))) (.fork
    (.fork (.tip 206) (.tip 795)) (.fork (.tip 510) (.tip 1109))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 39) (.tip 1226)) (.tip 623)) (.fork (.tip 331) (.tip 910))) (.fork (.fork (.tip
    172) (.tip 763)) (.fork (.tip 475) (.tip 1076)))) (.fork (.fork (.fork (.tip 108) (.tip 687))
    (.fork (.tip 405) (.tip 995))) (.fork (.fork (.tip 244) (.tip 827)) (.fork (.tip 553) (.tip
    1141)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 20) (.tip 1207)) (.tip 607)) (.fork
    (.tip 309) (.tip 886))) (.fork (.fork (.tip 156) (.tip 745)) (.fork (.tip 459) (.tip 1053))))
    (.fork (.fork (.fork (.tip 92) (.tip 671)) (.fork (.tip 389) (.tip 976))) (.fork (.fork (.tip
    228) (.tip 811)) (.fork (.tip 532) (.tip 1125))))) (.fork (.fork (.fork (.fork (.tip 60) (.tip
    639)) (.fork (.tip 354) (.tip 931))) (.fork (.fork (.tip 189) (.tip 779)) (.fork (.tip 491)
    (.tip 1093)))) (.fork (.fork (.fork (.tip 124) (.tip 703)) (.fork (.tip 426) (.tip 1012)))
    (.fork (.fork (.tip 265) (.tip 844)) (.fork (.tip 575) (.tip 1164))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 12) (.tip 1196)) (.tip 599)) (.fork (.tip 298) (.tip 875)))
    (.fork (.fork (.tip 148) (.tip 734)) (.fork (.tip 451) (.tip 1042)))) (.fork (.fork (.fork (.tip
    84) (.tip 663)) (.fork (.tip 381) (.tip 965))) (.fork (.fork (.tip 217) (.tip 803)) (.fork (.tip
    520) (.tip 1117))))) (.fork (.fork (.fork (.fork (.tip 49) (.tip 631)) (.fork (.tip 342) (.tip
    920))) (.fork (.fork (.tip 180) (.tip 771)) (.fork (.tip 483) (.tip 1085)))) (.fork (.fork
    (.fork (.tip 116) (.tip 695)) (.fork (.tip 414) (.tip 1003))) (.fork (.fork (.tip 253) (.tip
    835)) (.fork (.tip 564) (.tip 1152)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 30)
    (.tip 1217)) (.tip 615)) (.fork (.tip 320) (.tip 898))) (.fork (.fork (.tip 164) (.tip 755))
    (.fork (.tip 467) (.tip 1065)))) (.fork (.fork (.fork (.tip 100) (.tip 679)) (.fork (.tip 397)
    (.tip 986))) (.fork (.fork (.tip 236) (.tip 819)) (.fork (.tip 542) (.tip 1133))))) (.fork
    (.fork (.fork (.fork (.tip 68) (.tip 647)) (.fork (.tip 364) (.tip 943))) (.fork (.fork (.tip
    198) (.tip 787)) (.fork (.tip 499) (.tip 1101)))) (.fork (.fork (.fork (.tip 132) (.tip 711))
    (.fork (.tip 435) (.tip 1021))) (.fork (.fork (.tip 276) (.tip 855)) (.fork (.tip 583) (.tip
    1174))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip
    1182)) (.tip 589)) (.fork (.tip 284) (.tip 862))) (.fork (.fork (.tip 138) (.tip 720)) (.fork
    (.tip 441) (.tip 1028)))) (.fork (.fork (.fork (.tip 74) (.tip 653)) (.fork (.tip 371) (.tip
    951))) (.fork (.fork (.tip 204) (.tip 793)) (.fork (.tip 507) (.tip 1107))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 37) (.tip 1224)) (.tip 621)) (.fork (.tip 328) (.tip 907))) (.fork
    (.fork (.tip 170) (.tip 761)) (.fork (.tip 473) (.tip 1073)))) (.fork (.fork (.fork (.tip 106)
    (.tip 685)) (.fork (.tip 403) (.tip 992))) (.fork (.fork (.tip 242) (.tip 825)) (.fork (.tip
    551) (.tip 1139)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 1204)) (.tip
    605)) (.fork (.tip 306) (.tip 884))) (.fork (.fork (.tip 154) (.tip 742)) (.fork (.tip 457)
    (.tip 1050)))) (.fork (.fork (.fork (.tip 90) (.tip 669)) (.fork (.tip 387) (.tip 973))) (.fork
    (.fork (.tip 225) (.tip 809)) (.fork (.tip 529) (.tip 1123))))) (.fork (.fork (.fork (.fork
    (.tip 58) (.tip 637)) (.fork (.tip 351) (.tip 928))) (.fork (.fork (.tip 186) (.tip 777)) (.fork
    (.tip 489) (.tip 1091)))) (.fork (.fork (.fork (.tip 122) (.tip 701)) (.fork (.tip 423) (.tip
    1010))) (.fork (.fork (.tip 262) (.tip 842)) (.fork (.tip 573) (.tip 1161))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip 1194)) (.tip 597)) (.fork (.tip 296) (.tip
    872))) (.fork (.fork (.tip 146) (.tip 731)) (.fork (.tip 449) (.tip 1039)))) (.fork (.fork
    (.fork (.tip 82) (.tip 661)) (.fork (.tip 379) (.tip 962))) (.fork (.fork (.tip 214) (.tip 801))
    (.fork (.tip 517) (.tip 1115))))) (.fork (.fork (.fork (.fork (.tip 46) (.tip 629)) (.fork (.tip
    339) (.tip 918))) (.fork (.fork (.tip 178) (.tip 769)) (.fork (.tip 481) (.tip 1083)))) (.fork
    (.fork (.fork (.tip 114) (.tip 693)) (.fork (.tip 411) (.tip 1001))) (.fork (.fork (.tip 250)
    (.tip 833)) (.fork (.tip 562) (.tip 1149)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    27) (.tip 1215)) (.tip 613)) (.fork (.tip 317) (.tip 895))) (.fork (.fork (.tip 162) (.tip 753))
    (.fork (.tip 465) (.tip 1062)))) (.fork (.fork (.fork (.tip 98) (.tip 677)) (.fork (.tip 395)
    (.tip 983))) (.fork (.fork (.tip 234) (.tip 817)) (.fork (.tip 540) (.tip 1131))))) (.fork
    (.fork (.fork (.fork (.tip 66) (.tip 645)) (.fork (.tip 361) (.tip 940))) (.fork (.fork (.tip
    196) (.tip 785)) (.fork (.tip 497) (.tip 1099)))) (.fork (.fork (.fork (.tip 130) (.tip 709))
    (.fork (.tip 433) (.tip 1019))) (.fork (.fork (.tip 273) (.tip 852)) (.fork (.tip 581) (.tip
    1171)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 1188)) (.tip
    593)) (.fork (.tip 290) (.tip 866))) (.fork (.fork (.tip 142) (.tip 726)) (.fork (.tip 445)
    (.tip 1033)))) (.fork (.fork (.fork (.tip 78) (.tip 657)) (.fork (.tip 375) (.tip 956))) (.fork
    (.fork (.tip 208) (.tip 797)) (.fork (.tip 512) (.tip 1111))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 41) (.tip 1228)) (.tip 625)) (.fork (.tip 333) (.tip 913))) (.fork (.fork (.tip
    174) (.tip 765)) (.fork (.tip 477) (.tip 1079)))) (.fork (.fork (.fork (.tip 110) (.tip 689))
    (.fork (.tip 407) (.tip 997))) (.fork (.fork (.tip 246) (.tip 829)) (.fork (.tip 556) (.tip
    1143)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 22) (.tip 1210)) (.tip 609)) (.fork
    (.tip 311) (.tip 889))) (.fork (.fork (.tip 158) (.tip 747)) (.fork (.tip 461) (.tip 1056))))
    (.fork (.fork (.fork (.tip 94) (.tip 673)) (.fork (.tip 391) (.tip 978))) (.fork (.fork (.tip
    230) (.tip 813)) (.fork (.tip 535) (.tip 1127))))) (.fork (.fork (.fork (.fork (.tip 62) (.tip
    641)) (.fork (.tip 356) (.tip 934))) (.fork (.fork (.tip 192) (.tip 781)) (.fork (.tip 493)
    (.tip 1095)))) (.fork (.fork (.fork (.tip 126) (.tip 705)) (.fork (.tip 429) (.tip 1015)))
    (.fork (.fork (.tip 268) (.tip 847)) (.fork (.tip 577) (.tip 1166))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 14) (.tip 1199)) (.tip 601)) (.fork (.tip 301) (.tip 878)))
    (.fork (.fork (.tip 150) (.tip 736)) (.fork (.tip 453) (.tip 1045)))) (.fork (.fork (.fork (.tip
    86) (.tip 665)) (.fork (.tip 383) (.tip 968))) (.fork (.fork (.tip 219) (.tip 805)) (.fork (.tip
    523) (.tip 1119))))) (.fork (.fork (.fork (.fork (.tip 52) (.tip 633)) (.fork (.tip 345) (.tip
    923))) (.fork (.fork (.tip 182) (.tip 773)) (.fork (.tip 485) (.tip 1087)))) (.fork (.fork
    (.fork (.tip 118) (.tip 697)) (.fork (.tip 417) (.tip 1006))) (.fork (.fork (.tip 256) (.tip
    837)) (.fork (.tip 567) (.tip 1155)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 33)
    (.tip 1220)) (.tip 617)) (.fork (.tip 323) (.tip 901))) (.fork (.fork (.tip 166) (.tip 757))
    (.fork (.tip 469) (.tip 1068)))) (.fork (.fork (.fork (.tip 102) (.tip 681)) (.fork (.tip 399)
    (.tip 988))) (.fork (.fork (.tip 238) (.tip 821)) (.fork (.tip 545) (.tip 1135))))) (.fork
    (.fork (.fork (.fork (.tip 70) (.tip 649)) (.fork (.tip 367) (.tip 946))) (.fork (.fork (.tip
    200) (.tip 789)) (.fork (.tip 501) (.tip 1103)))) (.fork (.fork (.fork (.tip 134) (.tip 714))
    (.fork (.tip 437) (.tip 1023))) (.fork (.fork (.tip 278) (.tip 857)) (.fork (.tip 585) (.tip
    1177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1)
    (.tip 1180)) (.tip 588)) (.fork (.tip 282) (.tip 861))) (.fork (.fork (.tip 137) (.tip 718))
    (.fork (.tip 440) (.tip 1026)))) (.fork (.fork (.fork (.tip 73) (.tip 652)) (.fork (.tip 370)
    (.tip 949))) (.fork (.fork (.tip 203) (.tip 792)) (.fork (.tip 505) (.tip 1106))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 36) (.tip 1223)) (.tip 620)) (.fork (.tip 326) (.tip 905)))
    (.fork (.fork (.tip 169) (.tip 760)) (.fork (.tip 472) (.tip 1071)))) (.fork (.fork (.fork (.tip
    105) (.tip 684)) (.fork (.tip 402) (.tip 991))) (.fork (.fork (.tip 241) (.tip 824)) (.fork
    (.tip 549) (.tip 1138)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 17) (.tip 1203))
    (.tip 604)) (.fork (.tip 305) (.tip 882))) (.fork (.fork (.tip 153) (.tip 740)) (.fork (.tip
    456) (.tip 1049)))) (.fork (.fork (.fork (.tip 89) (.tip 668)) (.fork (.tip 386) (.tip 972)))
    (.fork (.fork (.tip 223) (.tip 808)) (.fork (.tip 527) (.tip 1122))))) (.fork (.fork (.fork
    (.fork (.tip 56) (.tip 636)) (.fork (.tip 349) (.tip 926))) (.fork (.fork (.tip 185) (.tip 776))
    (.fork (.tip 488) (.tip 1090)))) (.fork (.fork (.fork (.tip 121) (.tip 700)) (.fork (.tip 421)
    (.tip 1009))) (.fork (.fork (.tip 260) (.tip 841)) (.fork (.tip 571) (.tip 1159))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 1192)) (.tip 596)) (.fork (.tip 294)
    (.tip 870))) (.fork (.fork (.tip 145) (.tip 729)) (.fork (.tip 448) (.tip 1037)))) (.fork (.fork
    (.fork (.tip 81) (.tip 660)) (.fork (.tip 378) (.tip 960))) (.fork (.fork (.tip 212) (.tip 800))
    (.fork (.tip 516) (.tip 1114))))) (.fork (.fork (.fork (.fork (.tip 44) (.tip 628)) (.fork (.tip
    337) (.tip 916))) (.fork (.fork (.tip 177) (.tip 768)) (.fork (.tip 480) (.tip 1082)))) (.fork
    (.fork (.fork (.tip 113) (.tip 692)) (.fork (.tip 410) (.tip 1000))) (.fork (.fork (.tip 249)
    (.tip 832)) (.fork (.tip 560) (.tip 1147)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    25) (.tip 1213)) (.tip 612)) (.fork (.tip 315) (.tip 893))) (.fork (.fork (.tip 161) (.tip 751))
    (.fork (.tip 464) (.tip 1060)))) (.fork (.fork (.fork (.tip 97) (.tip 676)) (.fork (.tip 394)
    (.tip 982))) (.fork (.fork (.tip 233) (.tip 816)) (.fork (.tip 538) (.tip 1130))))) (.fork
    (.fork (.fork (.fork (.tip 65) (.tip 644)) (.fork (.tip 360) (.tip 938))) (.fork (.fork (.tip
    195) (.tip 784)) (.fork (.tip 496) (.tip 1098)))) (.fork (.fork (.fork (.tip 129) (.tip 708))
    (.fork (.tip 432) (.tip 1018))) (.fork (.fork (.tip 271) (.tip 851)) (.fork (.tip 580) (.tip
    1170)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip 1186)) (.tip
    592)) (.fork (.tip 288) (.tip 865))) (.fork (.fork (.tip 141) (.tip 724)) (.fork (.tip 444)
    (.tip 1032)))) (.fork (.fork (.fork (.tip 77) (.tip 656)) (.fork (.tip 374) (.tip 954))) (.fork
    (.fork (.tip 207) (.tip 796)) (.fork (.tip 511) (.tip 1110))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 40) (.tip 1227)) (.tip 624)) (.fork (.tip 332) (.tip 911))) (.fork (.fork (.tip
    173) (.tip 764)) (.fork (.tip 476) (.tip 1077)))) (.fork (.fork (.fork (.tip 109) (.tip 688))
    (.fork (.tip 406) (.tip 996))) (.fork (.fork (.tip 245) (.tip 828)) (.fork (.tip 554) (.tip
    1142)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 1208)) (.tip 608)) (.fork
    (.tip 310) (.tip 887))) (.fork (.fork (.tip 157) (.tip 746)) (.fork (.tip 460) (.tip 1054))))
    (.fork (.fork (.fork (.tip 93) (.tip 672)) (.fork (.tip 390) (.tip 977))) (.fork (.fork (.tip
    229) (.tip 812)) (.fork (.tip 533) (.tip 1126))))) (.fork (.fork (.fork (.fork (.tip 61) (.tip
    640)) (.fork (.tip 355) (.tip 932))) (.fork (.fork (.tip 190) (.tip 780)) (.fork (.tip 492)
    (.tip 1094)))) (.fork (.fork (.fork (.tip 125) (.tip 704)) (.fork (.tip 427) (.tip 1013)))
    (.fork (.fork (.tip 266) (.tip 845)) (.fork (.tip 576) (.tip 1165))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 13) (.tip 1197)) (.tip 600)) (.fork (.tip 299) (.tip 876)))
    (.fork (.fork (.tip 149) (.tip 735)) (.fork (.tip 452) (.tip 1043)))) (.fork (.fork (.fork (.tip
    85) (.tip 664)) (.fork (.tip 382) (.tip 966))) (.fork (.fork (.tip 218) (.tip 804)) (.fork (.tip
    521) (.tip 1118))))) (.fork (.fork (.fork (.fork (.tip 50) (.tip 632)) (.fork (.tip 343) (.tip
    921))) (.fork (.fork (.tip 181) (.tip 772)) (.fork (.tip 484) (.tip 1086)))) (.fork (.fork
    (.fork (.tip 117) (.tip 696)) (.fork (.tip 415) (.tip 1004))) (.fork (.fork (.tip 254) (.tip
    836)) (.fork (.tip 565) (.tip 1153)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 31)
    (.tip 1218)) (.tip 616)) (.fork (.tip 321) (.tip 899))) (.fork (.fork (.tip 165) (.tip 756))
    (.fork (.tip 468) (.tip 1066)))) (.fork (.fork (.fork (.tip 101) (.tip 680)) (.fork (.tip 398)
    (.tip 987))) (.fork (.fork (.tip 237) (.tip 820)) (.fork (.tip 543) (.tip 1134))))) (.fork
    (.fork (.fork (.fork (.tip 69) (.tip 648)) (.fork (.tip 365) (.tip 944))) (.fork (.fork (.tip
    199) (.tip 788)) (.fork (.tip 500) (.tip 1102)))) (.fork (.fork (.fork (.tip 133) (.tip 712))
    (.fork (.tip 436) (.tip 1022))) (.fork (.fork (.tip 277) (.tip 856)) (.fork (.tip 584) (.tip
    1175))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip
    1183)) (.tip 590)) (.fork (.tip 285) (.tip 863))) (.fork (.fork (.tip 139) (.tip 721)) (.fork
    (.tip 442) (.tip 1029)))) (.fork (.fork (.fork (.tip 75) (.tip 654)) (.fork (.tip 372) (.tip
    952))) (.fork (.fork (.tip 205) (.tip 794)) (.fork (.tip 508) (.tip 1108))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 38) (.tip 1225)) (.tip 622)) (.fork (.tip 329) (.tip 908))) (.fork
    (.fork (.tip 171) (.tip 762)) (.fork (.tip 474) (.tip 1074)))) (.fork (.fork (.fork (.tip 107)
    (.tip 686)) (.fork (.tip 404) (.tip 993))) (.fork (.fork (.tip 243) (.tip 826)) (.fork (.tip
    552) (.tip 1140)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 19) (.tip 1205)) (.tip
    606)) (.fork (.tip 307) (.tip 885))) (.fork (.fork (.tip 155) (.tip 743)) (.fork (.tip 458)
    (.tip 1051)))) (.fork (.fork (.fork (.tip 91) (.tip 670)) (.fork (.tip 388) (.tip 974))) (.fork
    (.fork (.tip 226) (.tip 810)) (.fork (.tip 530) (.tip 1124))))) (.fork (.fork (.fork (.fork
    (.tip 59) (.tip 638)) (.fork (.tip 352) (.tip 929))) (.fork (.fork (.tip 187) (.tip 778)) (.fork
    (.tip 490) (.tip 1092)))) (.fork (.fork (.fork (.tip 123) (.tip 702)) (.fork (.tip 424) (.tip
    1011))) (.fork (.fork (.tip 263) (.tip 843)) (.fork (.tip 574) (.tip 1162))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 11) (.tip 1195)) (.tip 598)) (.fork (.tip 297) (.tip
    873))) (.fork (.fork (.tip 147) (.tip 732)) (.fork (.tip 450) (.tip 1040)))) (.fork (.fork
    (.fork (.tip 83) (.tip 662)) (.fork (.tip 380) (.tip 963))) (.fork (.fork (.tip 215) (.tip 802))
    (.fork (.tip 518) (.tip 1116))))) (.fork (.fork (.fork (.fork (.tip 47) (.tip 630)) (.fork (.tip
    340) (.tip 919))) (.fork (.fork (.tip 179) (.tip 770)) (.fork (.tip 482) (.tip 1084)))) (.fork
    (.fork (.fork (.tip 115) (.tip 694)) (.fork (.tip 412) (.tip 1002))) (.fork (.fork (.tip 251)
    (.tip 834)) (.fork (.tip 563) (.tip 1150)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    28) (.tip 1216)) (.tip 614)) (.fork (.tip 318) (.tip 896))) (.fork (.fork (.tip 163) (.tip 754))
    (.fork (.tip 466) (.tip 1063)))) (.fork (.fork (.fork (.tip 99) (.tip 678)) (.fork (.tip 396)
    (.tip 984))) (.fork (.fork (.tip 235) (.tip 818)) (.fork (.tip 541) (.tip 1132))))) (.fork
    (.fork (.fork (.fork (.tip 67) (.tip 646)) (.fork (.tip 362) (.tip 941))) (.fork (.fork (.tip
    197) (.tip 786)) (.fork (.tip 498) (.tip 1100)))) (.fork (.fork (.fork (.tip 131) (.tip 710))
    (.fork (.tip 434) (.tip 1020))) (.fork (.fork (.tip 274) (.tip 853)) (.fork (.tip 582) (.tip
    1172)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7) (.tip 1189)) (.tip
    594)) (.fork (.tip 291) (.tip 867))) (.fork (.fork (.tip 143) (.tip 727)) (.fork (.tip 446)
    (.tip 1034)))) (.fork (.fork (.fork (.tip 79) (.tip 658)) (.fork (.tip 376) (.tip 957))) (.fork
    (.fork (.tip 209) (.tip 798)) (.fork (.tip 513) (.tip 1112))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 42) (.tip 1229)) (.tip 626)) (.fork (.tip 334) (.tip 914))) (.fork (.fork (.tip
    175) (.tip 766)) (.fork (.tip 478) (.tip 1080)))) (.fork (.fork (.fork (.tip 111) (.tip 690))
    (.fork (.tip 408) (.tip 998))) (.fork (.fork (.tip 247) (.tip 830)) (.fork (.tip 557) (.tip
    1144)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 23) (.tip 1211)) (.tip 610)) (.fork
    (.tip 312) (.tip 890))) (.fork (.fork (.tip 159) (.tip 748)) (.fork (.tip 462) (.tip 1057))))
    (.fork (.fork (.fork (.tip 95) (.tip 674)) (.fork (.tip 392) (.tip 979))) (.fork (.fork (.tip
    231) (.tip 814)) (.fork (.tip 536) (.tip 1128))))) (.fork (.fork (.fork (.fork (.tip 63) (.tip
    642)) (.fork (.tip 357) (.tip 935))) (.fork (.fork (.tip 193) (.tip 782)) (.fork (.tip 494)
    (.tip 1096)))) (.fork (.fork (.fork (.tip 127) (.tip 706)) (.fork (.tip 430) (.tip 1016)))
    (.fork (.fork (.tip 269) (.tip 848)) (.fork (.tip 578) (.tip 1167))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 15) (.tip 1200)) (.tip 602)) (.fork (.tip 302) (.tip 879)))
    (.fork (.fork (.tip 151) (.tip 737)) (.fork (.tip 454) (.tip 1046)))) (.fork (.fork (.fork (.tip
    87) (.tip 666)) (.fork (.tip 384) (.tip 969))) (.fork (.fork (.tip 220) (.tip 806)) (.fork (.tip
    524) (.tip 1120))))) (.fork (.fork (.fork (.fork (.tip 53) (.tip 634)) (.fork (.tip 346) (.tip
    924))) (.fork (.fork (.tip 183) (.tip 774)) (.fork (.tip 486) (.tip 1088)))) (.fork (.fork
    (.fork (.tip 119) (.tip 698)) (.fork (.tip 418) (.tip 1007))) (.fork (.fork (.tip 257) (.tip
    838)) (.fork (.tip 568) (.tip 1156)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 34)
    (.tip 1221)) (.tip 618)) (.fork (.tip 324) (.tip 902))) (.fork (.fork (.tip 167) (.tip 758))
    (.fork (.tip 470) (.tip 1069)))) (.fork (.fork (.fork (.tip 103) (.tip 682)) (.fork (.tip 400)
    (.tip 989))) (.fork (.fork (.tip 239) (.tip 822)) (.fork (.tip 546) (.tip 1136))))) (.fork
    (.fork (.fork (.fork (.tip 71) (.tip 650)) (.fork (.tip 368) (.tip 947))) (.fork (.fork (.tip
    201) (.tip 790)) (.fork (.tip 502) (.tip 1104)))) (.fork (.fork (.fork (.tip 135) (.tip 715))
    (.fork (.tip 438) (.tip 1024))) (.fork (.fork (.tip 279) (.tip 858)) (.fork (.tip 586) (.tip
    1178))))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 0) (.tip 14320)) (.tip 7264)) (.fork (.tip 3808) (.tip 10896))) (.fork
    (.fork (.fork (.tip 1920) (.tip 16064)) (.tip 9040)) (.fork (.tip 5360) (.tip 12720)))) (.fork
    (.fork (.fork (.fork (.tip 896) (.tip 15088)) (.tip 8016)) (.fork (.tip 4544) (.tip 11920)))
    (.fork (.fork (.fork (.tip 2912) (.tip 16816)) (.tip 10064)) (.fork (.tip 6288) (.tip 13456)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 465) (.tip 14688)) (.tip 7633)) (.fork (.tip 4176)
    (.tip 11408))) (.fork (.fork (.fork (.tip 2432) (.tip 16433)) (.tip 9552)) (.fork (.tip 5841)
    (.tip 13088)))) (.fork (.fork (.fork (.fork (.tip 1408) (.tip 15600)) (.tip 8528)) (.fork (.tip
    4912) (.tip 12352))) (.fork (.fork (.tip 3345) (.tip 10464)) (.fork (.tip 6800) (.tip
    13856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 256) (.tip 14512)) (.tip 7441))
    (.fork (.tip 3985) (.tip 11152))) (.fork (.fork (.fork (.tip 2176) (.tip 16241)) (.tip 9296))
    (.fork (.tip 5616) (.tip 12881)))) (.fork (.fork (.fork (.fork (.tip 1152) (.tip 15344)) (.tip
    8272)) (.fork (.tip 4736) (.tip 12144))) (.fork (.fork (.tip 3168) (.tip 10272)) (.fork (.tip
    6544) (.tip 13632))))) (.fork (.fork (.fork (.fork (.fork (.tip 689) (.tip 14865)) (.tip 7824))
    (.fork (.tip 4352) (.tip 11664))) (.fork (.fork (.fork (.tip 2688) (.tip 16624)) (.tip 9808))
    (.fork (.tip 6032) (.tip 13264)))) (.fork (.fork (.fork (.fork (.tip 1664) (.tip 15856)) (.tip
    8784)) (.fork (.tip 5104) (.tip 12529))) (.fork (.fork (.tip 3584) (.tip 10641)) (.fork (.tip
    7056) (.tip 14080))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 128) (.tip
    14416)) (.tip 7360)) (.fork (.tip 3889) (.tip 11024))) (.fork (.fork (.fork (.tip 2048) (.tip
    16145)) (.tip 9168)) (.fork (.tip 5488) (.tip 12800)))) (.fork (.fork (.fork (.fork (.tip 1024)
    (.tip 15216)) (.tip 8144)) (.fork (.tip 4640) (.tip 12032))) (.fork (.fork (.fork (.tip 3040)
    (.tip 16928)) (.tip 10192)) (.fork (.tip 6416) (.tip 13536))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 592) (.tip 14769)) (.tip 7728)) (.fork (.tip 4256) (.tip 11536))) (.fork (.fork
    (.fork (.tip 2560) (.tip 16528)) (.tip 9680)) (.fork (.tip 5936) (.tip 13169)))) (.fork (.fork
    (.fork (.fork (.tip 1536) (.tip 15728)) (.tip 8656)) (.fork (.tip 5008) (.tip 12448))) (.fork
    (.fork (.tip 3456) (.tip 10545)) (.fork (.tip 6928) (.tip 13968)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 384) (.tip 14592)) (.tip 7536)) (.fork (.tip 4081) (.tip 11280)))
    (.fork (.fork (.fork (.tip 2304) (.tip 16337)) (.tip 9424)) (.fork (.tip 5744) (.tip 12992))))
    (.fork (.fork (.fork (.fork (.tip 1280) (.tip 15472)) (.tip 8400)) (.fork (.tip 4817) (.tip
    12240))) (.fork (.fork (.tip 3249) (.tip 10368)) (.fork (.tip 6672) (.tip 13744))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 784) (.tip 14960)) (.tip 7920)) (.fork (.tip 4464) (.tip
    11792))) (.fork (.fork (.fork (.tip 2816) (.tip 16720)) (.tip 9936)) (.fork (.tip 6160) (.tip
    13360)))) (.fork (.fork (.fork (.fork (.tip 1792) (.tip 15984)) (.tip 8912)) (.fork (.tip 5232)
    (.tip 12625))) (.fork (.fork (.tip 3712) (.tip 10768)) (.fork (.tip 7168) (.tip 14192))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip 14368)) (.tip 7312))
    (.fork (.tip 3856) (.tip 10960))) (.fork (.fork (.fork (.tip 1984) (.tip 16112)) (.tip 9104))
    (.fork (.tip 5424) (.tip 12753)))) (.fork (.fork (.fork (.fork (.tip 960) (.tip 15152)) (.tip
    8080)) (.fork (.tip 4592) (.tip 11984))) (.fork (.fork (.fork (.tip 2976) (.tip 16864)) (.tip
    10128)) (.fork (.tip 6352) (.tip 13489))))) (.fork (.fork (.fork (.fork (.fork (.tip 528) (.tip
    14736)) (.tip 7680)) (.fork (.tip 4209) (.tip 11472))) (.fork (.fork (.fork (.tip 2496) (.tip
    16480)) (.tip 9616)) (.fork (.tip 5888) (.tip 13136)))) (.fork (.fork (.fork (.fork (.tip 1472)
    (.tip 15664)) (.tip 8592)) (.fork (.tip 4960) (.tip 12401))) (.fork (.fork (.tip 3392) (.tip
    10512)) (.fork (.tip 6864) (.tip 13904)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    320) (.tip 14545)) (.tip 7488)) (.fork (.tip 4032) (.tip 11216))) (.fork (.fork (.fork (.tip
    2240) (.tip 16304)) (.tip 9360)) (.fork (.tip 5680) (.tip 12944)))) (.fork (.fork (.fork (.fork
    (.tip 1216) (.tip 15408)) (.tip 8336)) (.fork (.tip 4784) (.tip 12192))) (.fork (.fork (.tip
    3216) (.tip 10320)) (.fork (.tip 6608) (.tip 13681))))) (.fork (.fork (.fork (.fork (.fork (.tip
    736) (.tip 14912)) (.tip 7872)) (.fork (.tip 4401) (.tip 11728))) (.fork (.fork (.fork (.tip
    2752) (.tip 16672)) (.tip 9872)) (.fork (.tip 6096) (.tip 13312)))) (.fork (.fork (.fork (.fork
    (.tip 1728) (.tip 15920)) (.tip 8848)) (.fork (.tip 5168) (.tip 12576))) (.fork (.fork (.tip
    3648) (.tip 10704)) (.fork (.tip 7120) (.tip 14144))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 192) (.tip 14464)) (.tip 7408)) (.fork (.tip 3936) (.tip 11088))) (.fork
    (.fork (.fork (.tip 2112) (.tip 16192)) (.tip 9232)) (.fork (.tip 5552) (.tip 12848)))) (.fork
    (.fork (.fork (.fork (.tip 1088) (.tip 15280)) (.tip 8208)) (.fork (.tip 4688) (.tip 12096)))
    (.fork (.fork (.fork (.tip 3104) (.tip 16992)) (.tip 10225)) (.fork (.tip 6480) (.tip 13584)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 656) (.tip 14816)) (.tip 7776)) (.fork (.tip 4305)
    (.tip 11600))) (.fork (.fork (.fork (.tip 2624) (.tip 16576)) (.tip 9744)) (.fork (.tip 5969)
    (.tip 13216)))) (.fork (.fork (.fork (.fork (.tip 1600) (.tip 15792)) (.tip 8720)) (.fork (.tip
    5056) (.tip 12496))) (.fork (.fork (.tip 3520) (.tip 10608)) (.fork (.tip 6992) (.tip
    14032)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 432) (.tip 14641)) (.tip 7584))
    (.fork (.tip 4128) (.tip 11344))) (.fork (.fork (.fork (.tip 2368) (.tip 16400)) (.tip 9488))
    (.fork (.tip 5808) (.tip 13040)))) (.fork (.fork (.fork (.fork (.tip 1344) (.tip 15536)) (.tip
    8464)) (.fork (.tip 4864) (.tip 12288))) (.fork (.fork (.tip 3312) (.tip 10416)) (.fork (.tip
    6736) (.tip 13792))))) (.fork (.fork (.fork (.fork (.fork (.tip 832) (.tip 15024)) (.tip 7953))
    (.fork (.tip 4497) (.tip 11856))) (.fork (.fork (.fork (.tip 2865) (.tip 16768)) (.tip 10000))
    (.fork (.tip 6224) (.tip 13408)))) (.fork (.fork (.fork (.fork (.tip 1856) (.tip 16017)) (.tip
    8976)) (.fork (.tip 5296) (.tip 12672))) (.fork (.fork (.tip 3761) (.tip 10832)) (.fork (.tip
    7216) (.tip 14256))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    32) (.tip 14352)) (.tip 7281)) (.fork (.tip 3825) (.tip 10928))) (.fork (.fork (.fork (.tip
    1952) (.tip 16081)) (.tip 9072)) (.fork (.tip 5392) (.tip 12736)))) (.fork (.fork (.fork (.fork
    (.tip 928) (.tip 15120)) (.tip 8048)) (.fork (.tip 4561) (.tip 11952))) (.fork (.fork (.fork
    (.tip 2944) (.tip 16848)) (.tip 10096)) (.fork (.tip 6320) (.tip 13472))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 496) (.tip 14705)) (.tip 7664)) (.fork (.tip 4192) (.tip 11440))) (.fork
    (.fork (.fork (.tip 2464) (.tip 16464)) (.tip 9584)) (.fork (.tip 5872) (.tip 13105)))) (.fork
    (.fork (.fork (.fork (.tip 1440) (.tip 15632)) (.tip 8560)) (.fork (.tip 4928) (.tip 12384)))
    (.fork (.fork (.tip 3376) (.tip 10481)) (.fork (.tip 6832) (.tip 13873)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 288) (.tip 14528)) (.tip 7472)) (.fork (.tip 4016) (.tip
    11184))) (.fork (.fork (.fork (.tip 2208) (.tip 16272)) (.tip 9328)) (.fork (.tip 5648) (.tip
    12912)))) (.fork (.fork (.fork (.fork (.tip 1184) (.tip 15376)) (.tip 8304)) (.fork (.tip 4753)
    (.tip 12160))) (.fork (.fork (.tip 3185) (.tip 10289)) (.fork (.tip 6576) (.tip 13664)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 720) (.tip 14896)) (.tip 7840)) (.fork (.tip 4384)
    (.tip 11696))) (.fork (.fork (.fork (.tip 2720) (.tip 16640)) (.tip 9840)) (.fork (.tip 6064)
    (.tip 13280)))) (.fork (.fork (.fork (.fork (.tip 1696) (.tip 15888)) (.tip 8816)) (.fork (.tip
    5136) (.tip 12560))) (.fork (.fork (.tip 3616) (.tip 10672)) (.fork (.tip 7088) (.tip
    14112))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip 14448)) (.tip
    7377)) (.fork (.tip 3920) (.tip 11056))) (.fork (.fork (.fork (.tip 2080) (.tip 16176)) (.tip
    9200)) (.fork (.tip 5520) (.tip 12817)))) (.fork (.fork (.fork (.fork (.tip 1056) (.tip 15248))
    (.tip 8176)) (.fork (.tip 4657) (.tip 12064))) (.fork (.fork (.fork (.tip 3072) (.tip 16960))
    (.tip 10208)) (.fork (.tip 6448) (.tip 13553))))) (.fork (.fork (.fork (.fork (.fork (.tip 624)
    (.tip 14800)) (.tip 7760)) (.fork (.tip 4288) (.tip 11568))) (.fork (.fork (.fork (.tip 2592)
    (.tip 16544)) (.tip 9712)) (.fork (.tip 5952) (.tip 13200)))) (.fork (.fork (.fork (.fork (.tip
    1568) (.tip 15760)) (.tip 8688)) (.fork (.tip 5040) (.tip 12465))) (.fork (.fork (.tip 3488)
    (.tip 10576)) (.fork (.tip 6960) (.tip 14000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 401) (.tip 14624)) (.tip 7568)) (.fork (.tip 4112) (.tip 11312))) (.fork (.fork (.fork
    (.tip 2336) (.tip 16368)) (.tip 9456)) (.fork (.tip 5776) (.tip 13009)))) (.fork (.fork (.fork
    (.fork (.tip 1312) (.tip 15504)) (.tip 8432)) (.fork (.tip 4848) (.tip 12272))) (.fork (.fork
    (.tip 3280) (.tip 10385)) (.fork (.tip 6704) (.tip 13760))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 800) (.tip 14992)) (.tip 7936)) (.fork (.tip 4480) (.tip 11824))) (.fork (.fork (.fork
    (.tip 2848) (.tip 16736)) (.tip 9968)) (.fork (.tip 6192) (.tip 13392)))) (.fork (.fork (.fork
    (.fork (.tip 1824) (.tip 16000)) (.tip 8944)) (.fork (.tip 5264) (.tip 12656))) (.fork (.fork
    (.tip 3744) (.tip 10800)) (.fork (.tip 7185) (.tip 14224)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 96) (.tip 14385)) (.tip 7344)) (.fork (.tip 3872) (.tip
    10992))) (.fork (.fork (.fork (.tip 2016) (.tip 16128)) (.tip 9136)) (.fork (.tip 5456) (.tip
    12784)))) (.fork (.fork (.fork (.fork (.tip 992) (.tip 15184)) (.tip 8112)) (.fork (.tip 4624)
    (.tip 12016))) (.fork (.fork (.fork (.tip 3008) (.tip 16896)) (.tip 10160)) (.fork (.tip 6384)
    (.tip 13520))))) (.fork (.fork (.fork (.fork (.fork (.tip 560) (.tip 14752)) (.tip 7697)) (.fork
    (.tip 4240) (.tip 11504))) (.fork (.fork (.fork (.tip 2528) (.tip 16497)) (.tip 9648)) (.fork
    (.tip 5905) (.tip 13152)))) (.fork (.fork (.fork (.fork (.tip 1504) (.tip 15696)) (.tip 8624))
    (.fork (.tip 4977) (.tip 12432))) (.fork (.fork (.tip 3424) (.tip 10528)) (.fork (.tip 6896)
    (.tip 13936)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 352) (.tip 14576)) (.tip
    7505)) (.fork (.tip 4064) (.tip 11248))) (.fork (.fork (.fork (.tip 2272) (.tip 16320)) (.tip
    9392)) (.fork (.tip 5712) (.tip 12960)))) (.fork (.fork (.fork (.fork (.tip 1248) (.tip 15440))
    (.tip 8368)) (.fork (.tip 4800) (.tip 12209))) (.fork (.fork (.tip 3232) (.tip 10336)) (.fork
    (.tip 6640) (.tip 13712))))) (.fork (.fork (.fork (.fork (.fork (.tip 753) (.tip 14929)) (.tip
    7889)) (.fork (.tip 4432) (.tip 11760))) (.fork (.fork (.fork (.tip 2784) (.tip 16689)) (.tip
    9904)) (.fork (.tip 6128) (.tip 13329)))) (.fork (.fork (.fork (.fork (.tip 1760) (.tip 15952))
    (.tip 8880)) (.fork (.tip 5200) (.tip 12608))) (.fork (.fork (.tip 3680) (.tip 10736)) (.fork
    (.tip 7152) (.tip 14161))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip
    14481)) (.tip 7424)) (.fork (.tip 3968) (.tip 11120))) (.fork (.fork (.fork (.tip 2144) (.tip
    16224)) (.tip 9264)) (.fork (.tip 5584) (.tip 12864)))) (.fork (.fork (.fork (.fork (.tip 1120)
    (.tip 15312)) (.tip 8240)) (.fork (.tip 4720) (.tip 12113))) (.fork (.fork (.tip 3136) (.tip
    10256)) (.fork (.tip 6512) (.tip 13616))))) (.fork (.fork (.fork (.fork (.fork (.tip 672) (.tip
    14848)) (.tip 7793)) (.fork (.tip 4336) (.tip 11632))) (.fork (.fork (.fork (.tip 2656) (.tip
    16593)) (.tip 9776)) (.fork (.tip 6000) (.tip 13233)))) (.fork (.fork (.fork (.fork (.tip 1632)
    (.tip 15824)) (.tip 8752)) (.fork (.tip 5073) (.tip 12512))) (.fork (.fork (.tip 3552) (.tip
    10624)) (.fork (.tip 7024) (.tip 14048)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    448) (.tip 14672)) (.tip 7616)) (.fork (.tip 4145) (.tip 11376))) (.fork (.fork (.fork (.tip
    2400) (.tip 16416)) (.tip 9520)) (.fork (.tip 5824) (.tip 13072)))) (.fork (.fork (.fork (.fork
    (.tip 1376) (.tip 15568)) (.tip 8496)) (.fork (.tip 4881) (.tip 12320))) (.fork (.fork (.tip
    3328) (.tip 10432)) (.fork (.tip 6768) (.tip 13824))))) (.fork (.fork (.fork (.fork (.fork (.tip
    864) (.tip 15056)) (.tip 7984)) (.fork (.tip 4528) (.tip 11888))) (.fork (.fork (.fork (.tip
    2896) (.tip 16785)) (.tip 10032)) (.fork (.tip 6256) (.tip 13425)))) (.fork (.fork (.fork (.fork
    (.tip 1888) (.tip 16048)) (.tip 9008)) (.fork (.tip 5328) (.tip 12689))) (.fork (.fork (.tip
    3792) (.tip 10864)) (.fork (.tip 7232) (.tip 14288)))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 14336)) (.tip 7280)) (.fork (.tip 3824) (.tip
    10912))) (.fork (.fork (.fork (.tip 1936) (.tip 16080)) (.tip 9056)) (.fork (.tip 5376) (.tip
    12721)))) (.fork (.fork (.fork (.fork (.tip 912) (.tip 15104)) (.tip 8032)) (.fork (.tip 4560)
    (.tip 11936))) (.fork (.fork (.fork (.tip 2928) (.tip 16832)) (.tip 10080)) (.fork (.tip 6304)
    (.tip 13457))))) (.fork (.fork (.fork (.fork (.fork (.tip 480) (.tip 14704)) (.tip 7648)) (.fork
    (.tip 4177) (.tip 11424))) (.fork (.fork (.fork (.tip 2448) (.tip 16448)) (.tip 9568)) (.fork
    (.tip 5856) (.tip 13104)))) (.fork (.fork (.fork (.fork (.tip 1424) (.tip 15616)) (.tip 8544))
    (.fork (.tip 4913) (.tip 12368))) (.fork (.fork (.tip 3360) (.tip 10480)) (.fork (.tip 6816)
    (.tip 13872)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 272) (.tip 14513)) (.tip
    7456)) (.fork (.tip 4000) (.tip 11168))) (.fork (.fork (.fork (.tip 2192) (.tip 16256)) (.tip
    9312)) (.fork (.tip 5632) (.tip 12896)))) (.fork (.fork (.fork (.fork (.tip 1168) (.tip 15360))
    (.tip 8288)) (.fork (.tip 4752) (.tip 12145))) (.fork (.fork (.tip 3184) (.tip 10288)) (.fork
    (.tip 6560) (.tip 13648))))) (.fork (.fork (.fork (.fork (.fork (.tip 704) (.tip 14880)) (.tip
    7825)) (.fork (.tip 4368) (.tip 11680))) (.fork (.fork (.fork (.tip 2704) (.tip 16625)) (.tip
    9824)) (.fork (.tip 6048) (.tip 13265)))) (.fork (.fork (.fork (.fork (.tip 1680) (.tip 15872))
    (.tip 8800)) (.fork (.tip 5120) (.tip 12544))) (.fork (.fork (.tip 3600) (.tip 10656)) (.fork
    (.tip 7072) (.tip 14096))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 144) (.tip
    14432)) (.tip 7376)) (.fork (.tip 3904) (.tip 11040))) (.fork (.fork (.fork (.tip 2064) (.tip
    16160)) (.tip 9184)) (.fork (.tip 5504) (.tip 12816)))) (.fork (.fork (.fork (.fork (.tip 1040)
    (.tip 15232)) (.tip 8160)) (.fork (.tip 4656) (.tip 12048))) (.fork (.fork (.fork (.tip 3056)
    (.tip 16944)) (.tip 10193)) (.fork (.tip 6432) (.tip 13552))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 608) (.tip 14784)) (.tip 7744)) (.fork (.tip 4272) (.tip 11552))) (.fork (.fork
    (.fork (.tip 2576) (.tip 16529)) (.tip 9696)) (.fork (.tip 5937) (.tip 13184)))) (.fork (.fork
    (.fork (.fork (.tip 1552) (.tip 15744)) (.tip 8672)) (.fork (.tip 5024) (.tip 12464))) (.fork
    (.fork (.tip 3472) (.tip 10560)) (.fork (.tip 6944) (.tip 13984)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 400) (.tip 14608)) (.tip 7552)) (.fork (.tip 4096) (.tip 11296)))
    (.fork (.fork (.fork (.tip 2320) (.tip 16352)) (.tip 9440)) (.fork (.tip 5760) (.tip 13008))))
    (.fork (.fork (.fork (.fork (.tip 1296) (.tip 15488)) (.tip 8416)) (.fork (.tip 4832) (.tip
    12256))) (.fork (.fork (.tip 3264) (.tip 10384)) (.fork (.tip 6688) (.tip 13745))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 785) (.tip 14976)) (.tip 7921)) (.fork (.tip 4465) (.tip
    11808))) (.fork (.fork (.fork (.tip 2832) (.tip 16721)) (.tip 9952)) (.fork (.tip 6176) (.tip
    13376)))) (.fork (.fork (.fork (.fork (.tip 1808) (.tip 15985)) (.tip 8928)) (.fork (.tip 5248)
    (.tip 12640))) (.fork (.fork (.tip 3728) (.tip 10784)) (.fork (.tip 7184) (.tip 14208))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 14384)) (.tip 7328))
    (.fork (.tip 3857) (.tip 10976))) (.fork (.fork (.fork (.tip 2000) (.tip 16113)) (.tip 9120))
    (.fork (.tip 5440) (.tip 12768)))) (.fork (.fork (.fork (.fork (.tip 976) (.tip 15168)) (.tip
    8096)) (.fork (.tip 4608) (.tip 12000))) (.fork (.fork (.fork (.tip 2992) (.tip 16880)) (.tip
    10144)) (.fork (.tip 6368) (.tip 13504))))) (.fork (.fork (.fork (.fork (.fork (.tip 544) (.tip
    14737)) (.tip 7696)) (.fork (.tip 4224) (.tip 11488))) (.fork (.fork (.fork (.tip 2512) (.tip
    16496)) (.tip 9632)) (.fork (.tip 5904) (.tip 13137)))) (.fork (.fork (.fork (.fork (.tip 1488)
    (.tip 15680)) (.tip 8608)) (.fork (.tip 4976) (.tip 12416))) (.fork (.fork (.tip 3408) (.tip
    10513)) (.fork (.tip 6880) (.tip 13920)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    336) (.tip 14560)) (.tip 7504)) (.fork (.tip 4048) (.tip 11232))) (.fork (.fork (.fork (.tip
    2256) (.tip 16305)) (.tip 9376)) (.fork (.tip 5696) (.tip 12945)))) (.fork (.fork (.fork (.fork
    (.tip 1232) (.tip 15424)) (.tip 8352)) (.fork (.tip 4785) (.tip 12208))) (.fork (.fork (.tip
    3217) (.tip 10321)) (.fork (.tip 6624) (.tip 13696))))) (.fork (.fork (.fork (.fork (.fork (.tip
    752) (.tip 14928)) (.tip 7888)) (.fork (.tip 4416) (.tip 11744))) (.fork (.fork (.fork (.tip
    2768) (.tip 16688)) (.tip 9888)) (.fork (.tip 6112) (.tip 13328)))) (.fork (.fork (.fork (.fork
    (.tip 1744) (.tip 15936)) (.tip 8864)) (.fork (.tip 5184) (.tip 12592))) (.fork (.fork (.tip
    3664) (.tip 10720)) (.fork (.tip 7136) (.tip 14160))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 208) (.tip 14480)) (.tip 7409)) (.fork (.tip 3952) (.tip 11104))) (.fork
    (.fork (.fork (.tip 2128) (.tip 16208)) (.tip 9248)) (.fork (.tip 5568) (.tip 12849)))) (.fork
    (.fork (.fork (.fork (.tip 1104) (.tip 15296)) (.tip 8224)) (.fork (.tip 4704) (.tip 12112)))
    (.fork (.fork (.fork (.tip 3120) (.tip 17008)) (.tip 10240)) (.fork (.tip 6496) (.tip 13600)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 657) (.tip 14832)) (.tip 7792)) (.fork (.tip 4320)
    (.tip 11616))) (.fork (.fork (.fork (.tip 2640) (.tip 16592)) (.tip 9760)) (.fork (.tip 5984)
    (.tip 13232)))) (.fork (.fork (.fork (.fork (.tip 1616) (.tip 15808)) (.tip 8736)) (.fork (.tip
    5072) (.tip 12497))) (.fork (.fork (.tip 3536) (.tip 10609)) (.fork (.tip 7008) (.tip
    14033)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 433) (.tip 14656)) (.tip 7600))
    (.fork (.tip 4144) (.tip 11360))) (.fork (.fork (.fork (.tip 2384) (.tip 16401)) (.tip 9504))
    (.fork (.tip 5809) (.tip 13056)))) (.fork (.fork (.fork (.fork (.tip 1360) (.tip 15552)) (.tip
    8480)) (.fork (.tip 4880) (.tip 12304))) (.fork (.fork (.tip 3313) (.tip 10417)) (.fork (.tip
    6752) (.tip 13808))))) (.fork (.fork (.fork (.fork (.fork (.tip 848) (.tip 15040)) (.tip 7968))
    (.fork (.tip 4512) (.tip 11872))) (.fork (.fork (.fork (.tip 2880) (.tip 16784)) (.tip 10016))
    (.fork (.tip 6240) (.tip 13424)))) (.fork (.fork (.fork (.fork (.tip 1872) (.tip 16032)) (.tip
    8992)) (.fork (.tip 5312) (.tip 12688))) (.fork (.fork (.tip 3776) (.tip 10848)) (.fork (.tip
    7217) (.tip 14272))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    48) (.tip 14353)) (.tip 7296)) (.fork (.tip 3840) (.tip 10944))) (.fork (.fork (.fork (.tip
    1968) (.tip 16096)) (.tip 9088)) (.fork (.tip 5408) (.tip 12752)))) (.fork (.fork (.fork (.fork
    (.tip 944) (.tip 15136)) (.tip 8064)) (.fork (.tip 4576) (.tip 11968))) (.fork (.fork (.fork
    (.tip 2960) (.tip 16849)) (.tip 10112)) (.fork (.tip 6336) (.tip 13488))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 512) (.tip 14720)) (.tip 7665)) (.fork (.tip 4208) (.tip 11456))) (.fork
    (.fork (.fork (.tip 2480) (.tip 16465)) (.tip 9600)) (.fork (.tip 5873) (.tip 13120)))) (.fork
    (.fork (.fork (.fork (.tip 1456) (.tip 15648)) (.tip 8576)) (.fork (.tip 4944) (.tip 12400)))
    (.fork (.fork (.tip 3377) (.tip 10496)) (.fork (.tip 6848) (.tip 13888)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 304) (.tip 14544)) (.tip 7473)) (.fork (.tip 4017) (.tip
    11200))) (.fork (.fork (.fork (.tip 2224) (.tip 16288)) (.tip 9344)) (.fork (.tip 5664) (.tip
    12928)))) (.fork (.fork (.fork (.fork (.tip 1200) (.tip 15392)) (.tip 8320)) (.fork (.tip 4768)
    (.tip 12176))) (.fork (.fork (.tip 3200) (.tip 10304)) (.fork (.tip 6592) (.tip 13680)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 721) (.tip 14897)) (.tip 7856)) (.fork (.tip 4400)
    (.tip 11712))) (.fork (.fork (.fork (.tip 2736) (.tip 16656)) (.tip 9856)) (.fork (.tip 6080)
    (.tip 13296)))) (.fork (.fork (.fork (.fork (.tip 1712) (.tip 15904)) (.tip 8832)) (.fork (.tip
    5152) (.tip 12561))) (.fork (.fork (.tip 3632) (.tip 10688)) (.fork (.tip 7104) (.tip
    14128))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 176) (.tip 14449)) (.tip
    7392)) (.fork (.tip 3921) (.tip 11072))) (.fork (.fork (.fork (.tip 2096) (.tip 16177)) (.tip
    9216)) (.fork (.tip 5536) (.tip 12832)))) (.fork (.fork (.fork (.fork (.tip 1072) (.tip 15264))
    (.tip 8192)) (.fork (.tip 4672) (.tip 12080))) (.fork (.fork (.fork (.tip 3088) (.tip 16976))
    (.tip 10224)) (.fork (.tip 6464) (.tip 13568))))) (.fork (.fork (.fork (.fork (.fork (.tip 640)
    (.tip 14801)) (.tip 7761)) (.fork (.tip 4304) (.tip 11584))) (.fork (.fork (.fork (.tip 2608)
    (.tip 16560)) (.tip 9728)) (.fork (.tip 5968) (.tip 13201)))) (.fork (.fork (.fork (.fork (.tip
    1584) (.tip 15776)) (.tip 8704)) (.fork (.tip 5041) (.tip 12480))) (.fork (.fork (.tip 3504)
    (.tip 10592)) (.fork (.tip 6976) (.tip 14016)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 416) (.tip 14640)) (.tip 7569)) (.fork (.tip 4113) (.tip 11328))) (.fork (.fork (.fork
    (.tip 2352) (.tip 16384)) (.tip 9472)) (.fork (.tip 5792) (.tip 13024)))) (.fork (.fork (.fork
    (.fork (.tip 1328) (.tip 15520)) (.tip 8448)) (.fork (.tip 4849) (.tip 12273))) (.fork (.fork
    (.tip 3296) (.tip 10400)) (.fork (.tip 6720) (.tip 13776))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 816) (.tip 15008)) (.tip 7952)) (.fork (.tip 4496) (.tip 11840))) (.fork (.fork (.fork
    (.tip 2864) (.tip 16752)) (.tip 9984)) (.fork (.tip 6208) (.tip 13393)))) (.fork (.fork (.fork
    (.fork (.tip 1840) (.tip 16016)) (.tip 8960)) (.fork (.tip 5280) (.tip 12657))) (.fork (.fork
    (.tip 3760) (.tip 10816)) (.fork (.tip 7200) (.tip 14240)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 112) (.tip 14400)) (.tip 7345)) (.fork (.tip 3888) (.tip
    11008))) (.fork (.fork (.fork (.tip 2032) (.tip 16144)) (.tip 9152)) (.fork (.tip 5472) (.tip
    12785)))) (.fork (.fork (.fork (.fork (.tip 1008) (.tip 15200)) (.tip 8128)) (.fork (.tip 4625)
    (.tip 12017))) (.fork (.fork (.fork (.tip 3024) (.tip 16912)) (.tip 10176)) (.fork (.tip 6400)
    (.tip 13521))))) (.fork (.fork (.fork (.fork (.fork (.tip 576) (.tip 14768)) (.tip 7712)) (.fork
    (.tip 4241) (.tip 11520))) (.fork (.fork (.fork (.tip 2544) (.tip 16512)) (.tip 9664)) (.fork
    (.tip 5920) (.tip 13168)))) (.fork (.fork (.fork (.fork (.tip 1520) (.tip 15712)) (.tip 8640))
    (.fork (.tip 4992) (.tip 12433))) (.fork (.fork (.tip 3440) (.tip 10544)) (.fork (.tip 6912)
    (.tip 13952)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 368) (.tip 14577)) (.tip
    7520)) (.fork (.tip 4080) (.tip 11264))) (.fork (.fork (.fork (.tip 2288) (.tip 16336)) (.tip
    9408)) (.fork (.tip 5728) (.tip 12976)))) (.fork (.fork (.fork (.fork (.tip 1264) (.tip 15456))
    (.tip 8384)) (.fork (.tip 4816) (.tip 12224))) (.fork (.fork (.tip 3248) (.tip 10352)) (.fork
    (.tip 6656) (.tip 13728))))) (.fork (.fork (.fork (.fork (.fork (.tip 768) (.tip 14944)) (.tip
    7904)) (.fork (.tip 4448) (.tip 11776))) (.fork (.fork (.fork (.tip 2800) (.tip 16704)) (.tip
    9920)) (.fork (.tip 6144) (.tip 13344)))) (.fork (.fork (.fork (.fork (.tip 1776) (.tip 15968))
    (.tip 8896)) (.fork (.tip 5216) (.tip 12624))) (.fork (.fork (.tip 3696) (.tip 10752)) (.fork
    (.tip 7153) (.tip 14176))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 240) (.tip
    14496)) (.tip 7440)) (.fork (.tip 3984) (.tip 11136))) (.fork (.fork (.fork (.tip 2160) (.tip
    16240)) (.tip 9280)) (.fork (.tip 5600) (.tip 12880)))) (.fork (.fork (.fork (.fork (.tip 1136)
    (.tip 15328)) (.tip 8256)) (.fork (.tip 4721) (.tip 12128))) (.fork (.fork (.tip 3152) (.tip
    10257)) (.fork (.tip 6528) (.tip 13617))))) (.fork (.fork (.fork (.fork (.fork (.tip 688) (.tip
    14864)) (.tip 7808)) (.fork (.tip 4337) (.tip 11648))) (.fork (.fork (.fork (.tip 2672) (.tip
    16608)) (.tip 9792)) (.fork (.tip 6016) (.tip 13248)))) (.fork (.fork (.fork (.fork (.tip 1648)
    (.tip 15840)) (.tip 8768)) (.fork (.tip 5088) (.tip 12528))) (.fork (.fork (.tip 3568) (.tip
    10640)) (.fork (.tip 7040) (.tip 14064)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    464) (.tip 14673)) (.tip 7632)) (.fork (.tip 4160) (.tip 11392))) (.fork (.fork (.fork (.tip
    2416) (.tip 16432)) (.tip 9536)) (.fork (.tip 5840) (.tip 13073)))) (.fork (.fork (.fork (.fork
    (.tip 1392) (.tip 15584)) (.tip 8512)) (.fork (.tip 4896) (.tip 12336))) (.fork (.fork (.tip
    3344) (.tip 10448)) (.fork (.tip 6784) (.tip 13840))))) (.fork (.fork (.fork (.fork (.fork (.tip
    880) (.tip 15072)) (.tip 8000)) (.fork (.tip 4529) (.tip 11904))) (.fork (.fork (.fork (.tip
    2897) (.tip 16800)) (.tip 10048)) (.fork (.tip 6272) (.tip 13440)))) (.fork (.fork (.fork (.fork
    (.tip 1904) (.tip 16049)) (.tip 9024)) (.fork (.tip 5344) (.tip 12704))) (.fork (.fork (.tip
    3793) (.tip 10880)) (.fork (.tip 7248) (.tip 14304))))))))))) σ)
  numSlots := 1230
  kept := Store.get step23Kept
  numPivots := 306
  pivot := Store.get step23Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 0) (.tip 470)) (.tip 795)) (.fork (.tip 420) (.tip 440))) (.fork (.fork
    (.fork (.tip 207) (.tip 778)) (.tip 785)) (.fork (.tip 115) (.tip 229)))) (.fork (.fork (.fork
    (.fork (.tip 81) (.tip 602)) (.tip 53)) (.fork (.tip 739) (.tip 1329))) (.fork (.fork (.fork
    (.tip 318) (.tip 1827)) (.tip 376)) (.fork (.tip 663) (.tip 802))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 248) (.tip 1584)) (.tip 371)) (.fork (.tip 667) (.tip 539))) (.fork (.fork (.fork
    (.tip 273) (.tip 182)) (.tip 560)) (.fork (.tip 170) (.tip 178)))) (.fork (.fork (.fork (.fork
    (.tip 135) (.tip 241)) (.tip 634)) (.fork (.tip 82) (.tip 1374))) (.fork (.fork (.tip 32) (.tip
    1146)) (.fork (.tip 738) (.tip 1500)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 27)
    (.tip 784)) (.tip 677)) (.fork (.tip 467) (.tip 544))) (.fork (.fork (.fork (.tip 240) (.tip
    50)) (.tip 886)) (.fork (.tip 591) (.tip 845)))) (.fork (.fork (.fork (.fork (.tip 108) (.tip
    862)) (.tip 446)) (.fork (.tip 757) (.tip 838))) (.fork (.fork (.tip 357) (.tip 1122)) (.fork
    (.tip 705) (.tip 1476))))) (.fork (.fork (.fork (.fork (.fork (.tip 251) (.tip 509)) (.tip 10))
    (.fork (.tip 462) (.tip 368))) (.fork (.fork (.fork (.tip 303) (.tip 661)) (.tip 764)) (.fork
    (.tip 73) (.tip 871)))) (.fork (.fork (.fork (.fork (.tip 168) (.tip 1734)) (.tip 398)) (.fork
    (.tip 2) (.tip 206))) (.fork (.fork (.tip 399) (.tip 260)) (.fork (.tip 121) (.tip 1527)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 781)) (.tip 478)) (.fork (.tip
    428) (.tip 382))) (.fork (.fork (.fork (.tip 222) (.tip 326)) (.tip 993)) (.fork (.tip 355)
    (.tip 1413)))) (.fork (.fork (.fork (.fork (.tip 93) (.tip 859)) (.tip 882)) (.fork (.tip 480)
    (.tip 1347))) (.fork (.fork (.fork (.tip 339) (.tip 1839)) (.tip 301)) (.fork (.tip 793) (.tip
    1470))))) (.fork (.fork (.fork (.fork (.fork (.tip 730) (.tip 575)) (.tip 422)) (.fork (.tip
    450) (.tip 350))) (.fork (.fork (.fork (.tip 291) (.tip 184)) (.tip 851)) (.fork (.tip 367)
    (.tip 215)))) (.fork (.fork (.fork (.fork (.tip 150) (.tip 323)) (.tip 214)) (.fork (.tip 110)
    (.tip 1386))) (.fork (.fork (.tip 387) (.tip 914)) (.fork (.tip 756) (.tip 1512)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 39) (.tip 1575)) (.tip 614)) (.fork (.tip 530) (.tip
    49))) (.fork (.fork (.fork (.tip 252) (.tip 620)) (.tip 1026)) (.fork (.tip 609) (.tip 1431))))
    (.fork (.fork (.fork (.fork (.tip 120) (.tip 1677)) (.tip 568)) (.fork (.tip 338) (.tip 389)))
    (.fork (.fork (.tip 527) (.tip 1134)) (.fork (.tip 617) (.tip 493))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 625) (.tip 659)) (.tip 858)) (.fork (.tip 916) (.tip 686))) (.fork (.fork
    (.fork (.tip 315) (.tip 691)) (.tip 713)) (.fork (.tip 283) (.tip 908)))) (.fork (.fork (.fork
    (.fork (.tip 189) (.tip 1752)) (.tip 844)) (.fork (.tip 85) (.tip 116))) (.fork (.fork (.tip
    411) (.tip 668)) (.fork (.tip 475) (.tip 77)))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 6) (.tip 1554)) (.tip 92)) (.fork (.tip 460) (.tip 1197))) (.fork (.fork
    (.fork (.tip 213) (.tip 511)) (.tip 984)) (.fork (.tip 561) (.tip 374)))) (.fork (.fork (.fork
    (.fork (.tip 87) (.tip 1635)) (.tip 101)) (.fork (.tip 536) (.tip 1341))) (.fork (.fork (.fork
    (.tip 327) (.tip 1833)) (.tip 682)) (.fork (.tip 675) (.tip 746))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 250) (.tip 601)) (.tip 631)) (.fork (.tip 344) (.tip 701))) (.fork (.fork (.fork
    (.tip 282) (.tip 604)) (.tip 734)) (.fork (.tip 280) (.tip 799)))) (.fork (.fork (.fork (.fork
    (.tip 141) (.tip 590)) (.tip 125)) (.fork (.tip 513) (.tip 29))) (.fork (.fork (.tip 381) (.tip
    154)) (.fork (.tip 747) (.tip 727)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 33)
    (.tip 377)) (.tip 592)) (.fork (.tip 438) (.tip 709))) (.fork (.fork (.fork (.tip 246) (.tip
    1782)) (.tip 1017)) (.fork (.tip 600) (.tip 580)))) (.fork (.fork (.fork (.fork (.tip 114) (.tip
    1668)) (.tip 430)) (.fork (.tip 498) (.tip 1359))) (.fork (.fork (.tip 37) (.tip 796)) (.fork
    (.tip 286) (.tip 761))))) (.fork (.fork (.fork (.fork (.fork (.tip 69) (.tip 1605)) (.tip 136))
    (.fork (.tip 332) (.tip 1296))) (.fork (.fork (.fork (.tip 309) (.tip 1812)) (.tip 380)) (.fork
    (.tip 633) (.tip 1458)))) (.fork (.fork (.fork (.fork (.tip 177) (.tip 1746)) (.tip 571)) (.fork
    (.tip 857) (.tip 1398))) (.fork (.fork (.tip 405) (.tip 407)) (.fork (.tip 353) (.tip
    1533))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 1563)) (.tip 810))
    (.fork (.tip 432) (.tip 913))) (.fork (.fork (.fork (.tip 231) (.tip 1773)) (.tip 574)) (.fork
    (.tip 582) (.tip 811)))) (.fork (.fork (.fork (.fork (.tip 99) (.tip 508)) (.tip 329)) (.fork
    (.tip 486) (.tip 742))) (.fork (.fork (.fork (.tip 345) (.tip 1848)) (.tip 452)) (.fork (.tip
    562) (.tip 875))))) (.fork (.fork (.fork (.fork (.fork (.tip 328) (.tip 1596)) (.tip 843))
    (.fork (.tip 524) (.tip 1281))) (.fork (.fork (.fork (.tip 297) (.tip 517)) (.tip 707)) (.fork
    (.tip 359) (.tip 655)))) (.fork (.fork (.fork (.fork (.tip 159) (.tip 98)) (.tip 395)) (.fork
    (.tip 525) (.tip 310))) (.fork (.fork (.tip 393) (.tip 379)) (.fork (.tip 765) (.tip 400))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 100) (.tip 434)) (.tip 822)) (.fork (.tip 556)
    (.tip 362))) (.fork (.fork (.fork (.tip 261) (.tip 1791)) (.tip 842)) (.fork (.tip 166) (.tip
    716)))) (.fork (.fork (.fork (.fork (.tip 129) (.tip 1689)) (.tip 292)) (.fork (.tip 256) (.tip
    1368))) (.fork (.fork (.tip 58) (.tip 850)) (.fork (.tip 729) (.tip 1488))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 75) (.tip 1620)) (.tip 425)) (.fork (.tip 884) (.tip 1317))) (.fork
    (.fork (.fork (.tip 455) (.tip 1821)) (.tip 217)) (.fork (.tip 654) (.tip 442)))) (.fork (.fork
    (.fork (.fork (.tip 195) (.tip 749)) (.tip 969)) (.fork (.tip 88) (.tip 1407))) (.fork (.fork
    (.tip 80) (.tip 611)) (.fork (.tip 151) (.tip 314))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 3) (.tip 232)) (.tip 284)) (.fork (.tip 164) (.tip 895)))
    (.fork (.fork (.fork (.tip 210) (.tip 779)) (.tip 233)) (.fork (.tip 70) (.tip 1410)))) (.fork
    (.fork (.fork (.fork (.tip 84) (.tip 599)) (.tip 870)) (.fork (.tip 740) (.tip 1335))) (.fork
    (.fork (.fork (.tip 321) (.tip 127)) (.tip 298)) (.fork (.tip 669) (.tip 745))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 103) (.tip 665)) (.tip 831)) (.fork (.tip 444) (.tip 1257))) (.fork
    (.fork (.fork (.tip 279) (.tip 1800)) (.tip 1047)) (.fork (.tip 361) (.tip 179)))) (.fork (.fork
    (.fork (.fork (.tip 138) (.tip 181)) (.tip 637)) (.fork (.tip 510) (.tip 1380))) (.fork (.fork
    (.tip 64) (.tip 773)) (.fork (.tip 148) (.tip 569)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 30) (.tip 1569)) (.tip 816)) (.fork (.tip 733) (.tip 259))) (.fork (.fork (.fork
    (.tip 243) (.tip 8)) (.tip 1011)) (.fork (.tip 358) (.tip 818)))) (.fork (.fork (.fork (.fork
    (.tip 111) (.tip 769)) (.tip 903)) (.fork (.tip 758) (.tip 1356))) (.fork (.fork (.tip 5) (.tip
    269)) (.fork (.tip 711) (.tip 1479))))) (.fork (.fork (.fork (.fork (.fork (.tip 190) (.tip 97))
    (.tip 852)) (.fork (.tip 468) (.tip 173))) (.fork (.fork (.fork (.tip 306) (.tip 1809)) (.tip
    1077)) (.fork (.tip 133) (.tip 1452)))) (.fork (.fork (.fork (.fork (.tip 174) (.tip 1740))
    (.tip 139)) (.fork (.tip 719) (.tip 175))) (.fork (.fork (.tip 402) (.tip 541)) (.fork (.tip
    777) (.tip 1530))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 775))
    (.tip 479)) (.fork (.tip 847) (.tip 868))) (.fork (.fork (.fork (.tip 225) (.tip 265)) (.tip
    640)) (.fork (.tip 576) (.tip 572)))) (.fork (.fork (.fork (.fork (.tip 96) (.tip 1647)) (.tip
    373)) (.fork (.tip 794) (.tip 1350))) (.fork (.fork (.fork (.tip 342) (.tip 1842)) (.tip 1116))
    (.fork (.tip 690) (.tip 833))))) (.fork (.fork (.fork (.fork (.fork (.tip 65) (.tip 589)) (.tip
    840)) (.fork (.tip 456) (.tip 1275))) (.fork (.fork (.fork (.tip 294) (.tip 1803)) (.tip 1062))
    (.fork (.tip 615) (.tip 616)))) (.fork (.fork (.fork (.fork (.tip 153) (.tip 1719)) (.tip 308))
    (.fork (.tip 522) (.tip 113))) (.fork (.fork (.tip 390) (.tip 1158)) (.fork (.tip 68) (.tip
    1518)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 23) (.tip 1578)) (.tip 46)) (.fork
    (.tip 607) (.tip 1239))) (.fork (.fork (.fork (.tip 258) (.tip 158)) (.tip 760)) (.fork (.tip
    652) (.tip 635)))) (.fork (.fork (.fork (.fork (.tip 126) (.tip 1683)) (.tip 419)) (.fork (.tip
    352) (.tip 391))) (.fork (.fork (.tip 369) (.tip 830)) (.fork (.tip 911) (.tip 1485))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 72) (.tip 1614)) (.tip 424)) (.fork (.tip 883) (.tip 1311)))
    (.fork (.fork (.fork (.tip 454) (.tip 1818)) (.tip 812)) (.fork (.tip 648) (.tip 598)))) (.fork
    (.fork (.fork (.fork (.tip 192) (.tip 748)) (.tip 595)) (.fork (.tip 112) (.tip 226))) (.fork
    (.fork (.tip 414) (.tip 577)) (.fork (.tip 476) (.tip 230)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 9) (.tip 431)) (.tip 804)) (.fork (.tip 426) (.tip 772)))
    (.fork (.fork (.fork (.tip 216) (.tip 325)) (.tip 898)) (.fork (.tip 567) (.tip 490)))) (.fork
    (.fork (.fork (.fork (.tip 90) (.tip 506)) (.tip 427)) (.fork (.tip 202) (.tip 223))) (.fork
    (.fork (.fork (.tip 333) (.tip 1836)) (.tip 1110)) (.fork (.tip 681) (.tip 853))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 187) (.tip 1590)) (.tip 632)) (.fork (.tip 649) (.tip 1266)))
    (.fork (.fork (.fork (.tip 285) (.tip 605)) (.tip 917)) (.fork (.tip 281) (.tip 1443)))) (.fork
    (.fork (.fork (.fork (.tip 147) (.tip 1710)) (.tip 295)) (.fork (.tip 551) (.tip 307))) (.fork
    (.fork (.tip 384) (.tip 1152)) (.fork (.tip 203) (.tip 497)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 36) (.tip 499)) (.tip 593)) (.fork (.tip 529) (.tip 1230))) (.fork (.fork
    (.fork (.tip 249) (.tip 619)) (.tip 832)) (.fork (.tip 413) (.tip 1428)))) (.fork (.fork (.fork
    (.fork (.tip 117) (.tip 238)) (.tip 167)) (.fork (.tip 501) (.tip 578))) (.fork (.fork (.tip
    363) (.tip 1128)) (.fork (.tip 815) (.tip 689))))) (.fork (.fork (.fork (.fork (.fork (.tip 272)
    (.tip 542)) (.tip 137)) (.fork (.tip 512) (.tip 1302))) (.fork (.fork (.fork (.tip 312) (.tip
    863)) (.tip 503)) (.fork (.tip 639) (.tip 899)))) (.fork (.fork (.fork (.fork (.tip 183) (.tip
    305)) (.tip 703)) (.fork (.tip 28) (.tip 1401))) (.fork (.fork (.tip 408) (.tip 877)) (.fork
    (.tip 786) (.tip 869))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip
    782)) (.tip 676)) (.fork (.tip 466) (.tip 1215))) (.fork (.fork (.fork (.tip 234) (.tip 1776))
    (.tip 808)) (.fork (.tip 208) (.tip 1419)))) (.fork (.fork (.fork (.fork (.tip 105) (.tip 1656))
    (.tip 894)) (.fork (.tip 754) (.tip 743))) (.fork (.fork (.tip 351) (.tip 835)) (.fork (.tip
    699) (.tip 892))))) (.fork (.fork (.fork (.fork (.fork (.tip 66) (.tip 1602)) (.tip 149)) (.fork
    (.tip 670) (.tip 385))) (.fork (.fork (.fork (.tip 300) (.tip 518)) (.tip 155)) (.fork (.tip
    621) (.tip 656)))) (.fork (.fork (.fork (.fork (.tip 165) (.tip 1728)) (.tip 311)) (.fork (.tip
    17) (.tip 1392))) (.fork (.fork (.tip 396) (.tip 1164)) (.fork (.tip 143) (.tip 1524))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 45) (.tip 766)) (.tip 370)) (.fork (.tip 557)
    (.tip 1248))) (.fork (.fork (.fork (.tip 267) (.tip 1794)) (.tip 1038)) (.fork (.tip 169) (.tip
    718)))) (.fork (.fork (.fork (.fork (.tip 132) (.tip 1695)) (.tip 433)) (.fork (.tip 257) (.tip
    1371))) (.fork (.fork (.tip 375) (.tip 1140)) (.fork (.tip 608) (.tip 1494))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 78) (.tip 320)) (.tip 94)) (.fork (.tip 559) (.tip 1323))) (.fork
    (.fork (.fork (.tip 346) (.tip 239)) (.tip 797)) (.fork (.tip 629) (.tip 443)))) (.fork (.fork
    (.fork (.fork (.tip 201) (.tip 1758)) (.tip 584)) (.fork (.tip 205) (.tip 95))) (.fork (.fork
    (.tip 199) (.tip 436)) (.fork (.tip 792) (.tip 491)))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip 1551)) (.tip 91)) (.fork (.tip 457) (.tip
    1191))) (.fork (.fork (.fork (.tip 278) (.tip 1761)) (.tip 978)) (.fork (.tip 555) (.tip 263))))
    (.fork (.fork (.fork (.fork (.tip 193) (.tip 1629)) (.tip 867)) (.fork (.tip 535) (.tip 1332)))
    (.fork (.fork (.fork (.tip 347) (.tip 1830)) (.tip 1101)) (.fork (.tip 666) (.tip 725)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip 787)) (.tip 828)) (.fork (.tip 533) (.tip
    1254))) (.fork (.fork (.fork (.tip 276) (.tip 901)) (.tip 1044)) (.fork (.tip 118) (.tip 439))))
    (.fork (.fork (.fork (.fork (.tip 253) (.tip 1701)) (.tip 927)) (.fork (.tip 254) (.tip 1377)))
    (.fork (.fork (.tip 378) (.tip 706)) (.fork (.tip 741) (.tip 583)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 34) (.tip 356)) (.tip 679)) (.fork (.tip 435) (.tip 1221))) (.fork
    (.fork (.fork (.tip 401) (.tip 1779)) (.tip 1008)) (.fork (.tip 594) (.tip 1422)))) (.fork
    (.fork (.fork (.fork (.tip 334) (.tip 1662)) (.tip 900)) (.fork (.tip 492) (.tip 878))) (.fork
    (.fork (.tip 25) (.tip 220)) (.fork (.tip 708) (.tip 893))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 160) (.tip 235)) (.tip 122)) (.fork (.tip 465) (.tip 1290))) (.fork (.fork (.fork (.tip
    302) (.tip 521)) (.tip 1074)) (.fork (.tip 627) (.tip 728)))) (.fork (.fork (.fork (.fork (.tip
    171) (.tip 1737)) (.tip 951)) (.fork (.tip 531) (.tip 1395))) (.fork (.fork (.tip 626) (.tip
    1167)) (.fork (.tip 774) (.tip 800))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    526) (.tip 1560)) (.tip 807)) (.fork (.tip 429) (.tip 1206))) (.fork (.fork (.fork (.tip 176)
    (.tip 1770)) (.tip 996)) (.fork (.tip 573) (.tip 712)))) (.fork (.fork (.fork (.fork (.tip 451)
    (.tip 1644)) (.tip 885)) (.fork (.tip 472) (.tip 224))) (.fork (.fork (.fork (.tip 473) (.tip
    404)) (.tip 140)) (.fork (.tip 687) (.tip 874))))) (.fork (.fork (.fork (.fork (.fork (.tip 60)
    (.tip 1593)) (.tip 837)) (.fork (.tip 453) (.tip 1272))) (.fork (.fork (.fork (.tip 671) (.tip
    515)) (.tip 1059)) (.fork (.tip 365) (.tip 1446)))) (.fork (.fork (.fork (.fork (.tip 16) (.tip
    1716)) (.tip 939)) (.fork (.tip 519) (.tip 394))) (.fork (.fork (.tip 664) (.tip 1155)) (.fork
    (.tip 759) (.tip 1515)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 52) (.tip 500))
    (.tip 211)) (.fork (.tip 441) (.tip 1236))) (.fork (.fork (.fork (.tip 255) (.tip 1785)) (.tip
    1029)) (.fork (.tip 612) (.tip 715)))) (.fork (.fork (.fork (.fork (.tip 123) (.tip 1680)) (.tip
    915)) (.fork (.tip 504) (.tip 1365))) (.fork (.fork (.tip 366) (.tip 880)) (.fork (.tip 723)
    (.tip 644))))) (.fork (.fork (.fork (.fork (.fork (.tip 410) (.tip 1611)) (.tip 566)) (.fork
    (.tip 887) (.tip 1308))) (.fork (.fork (.fork (.tip 464) (.tip 770)) (.tip 1089)) (.fork (.tip
    645) (.tip 1464)))) (.fork (.fork (.fork (.fork (.tip 790) (.tip 245)) (.tip 963)) (.fork (.tip
    543) (.tip 1404))) (.fork (.fork (.tip 62) (.tip 1179)) (.fork (.tip 789) (.tip 1539))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 694) (.tip 316)) (.tip 801))
    (.fork (.tip 194) (.tip 1200))) (.fork (.fork (.fork (.tip 317) (.tip 218)) (.tip 987)) (.fork
    (.tip 564) (.tip 547)))) (.fork (.fork (.fork (.fork (.tip 488) (.tip 1638)) (.tip 876)) (.fork
    (.tip 415) (.tip 1344))) (.fork (.fork (.fork (.tip 330) (.tip 128)) (.tip 1107)) (.fork (.tip
    678) (.tip 1467))))) (.fork (.fork (.fork (.fork (.fork (.tip 54) (.tip 554)) (.tip 421)) (.fork
    (.tip 447) (.tip 1263))) (.fork (.fork (.fork (.tip 274) (.tip 658)) (.tip 1053)) (.fork (.tip
    538) (.tip 296)))) (.fork (.fork (.fork (.fork (.tip 144) (.tip 1707)) (.tip 933)) (.fork (.tip
    109) (.tip 1383))) (.fork (.fork (.tip 623) (.tip 383)) (.fork (.tip 750) (.tip 1506))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 40) (.tip 1572)) (.tip 613)) (.fork (.tip 854)
    (.tip 1227))) (.fork (.fork (.fork (.tip 587) (.tip 806)) (.tip 1020)) (.fork (.tip 603) (.tip
    596)))) (.fork (.fork (.fork (.fork (.tip 268) (.tip 1671)) (.tip 909)) (.fork (.tip 335) (.tip
    388))) (.fork (.fork (.tip 14) (.tip 683)) (.fork (.tip 717) (.tip 1482))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 448) (.tip 505)) (.tip 855)) (.fork (.tip 471) (.tip 1299))) (.fork
    (.fork (.fork (.tip 836) (.tip 856)) (.tip 1083)) (.fork (.tip 636) (.tip 907)))) (.fork (.fork
    (.fork (.fork (.tip 180) (.tip 1749)) (.tip 957)) (.fork (.tip 537) (.tip 722))) (.fork (.fork
    (.tip 38) (.tip 1173)) (.fork (.tip 783) (.tip 910))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 19) (.tip 586)) (.tip 482)) (.fork (.tip 848) (.tip 1212))) (.fork (.fork
    (.fork (.tip 343) (.tip 266)) (.tip 1002)) (.fork (.tip 585) (.tip 704)))) (.fork (.fork (.fork
    (.fork (.tip 102) (.tip 1653)) (.tip 891)) (.fork (.tip 489) (.tip 484))) (.fork (.fork (.fork
    (.tip 348) (.tip 1851)) (.tip 1119)) (.fork (.tip 696) (.tip 889))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 104) (.tip 1599)) (.tip 846)) (.fork (.tip 459) (.tip 1284))) (.fork (.fork
    (.fork (.tip 458) (.tip 1806)) (.tip 1068)) (.fork (.tip 618) (.tip 820)))) (.fork (.fork (.fork
    (.fork (.tip 162) (.tip 1725)) (.tip 945)) (.fork (.tip 1) (.tip 89))) (.fork (.fork (.tip 767)
    (.tip 545)) (.fork (.tip 768) (.tip 209)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    41) (.tip 1581)) (.tip 47)) (.fork (.tip 628) (.tip 1245))) (.fork (.fork (.fork (.tip 264)
    (.tip 242)) (.tip 1035)) (.fork (.tip 44) (.tip 1437)))) (.fork (.fork (.fork (.fork (.tip 337)
    (.tip 1692)) (.tip 921)) (.fork (.tip 67) (.tip 392))) (.fork (.fork (.tip 20) (.tip 896))
    (.fork (.tip 732) (.tip 1491))))) (.fork (.fork (.fork (.fork (.fork (.tip 55) (.tip 1623))
    (.tip 861)) (.fork (.tip 673) (.tip 1320))) (.fork (.fork (.fork (.tip 196) (.tip 403)) (.tip
    1095)) (.fork (.tip 657) (.tip 721)))) (.fork (.fork (.fork (.fork (.tip 198) (.tip 751)) (.tip
    972)) (.fork (.tip 549) (.tip 76))) (.fork (.fork (.tip 417) (.tip 1185)) (.fork (.tip 290)
    (.tip 1545))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 13)
    (.tip 74)) (.tip 798)) (.fork (.tip 423) (.tip 1194))) (.fork (.fork (.fork (.tip 200) (.tip
    1764)) (.tip 981)) (.fork (.tip 558) (.tip 313)))) (.fork (.fork (.fork (.fork (.tip 697) (.tip
    1632)) (.tip 873)) (.fork (.tip 477) (.tip 1338))) (.fork (.fork (.fork (.tip 324) (.tip 131))
    (.tip 1104)) (.fork (.tip 672) (.tip 685))))) (.fork (.fork (.fork (.fork (.fork (.tip 51) (.tip
    1587)) (.tip 287)) (.fork (.tip 610) (.tip 1260))) (.fork (.fork (.fork (.tip 146) (.tip 902))
    (.tip 1050)) (.fork (.tip 119) (.tip 1440)))) (.fork (.fork (.fork (.fork (.tip 550) (.tip
    1704)) (.tip 930)) (.fork (.tip 83) (.tip 124))) (.fork (.fork (.tip 35) (.tip 1149)) (.fork
    (.tip 744) (.tip 1503)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 22) (.tip 496))
    (.tip 680)) (.fork (.tip 791) (.tip 1224))) (.fork (.fork (.fork (.tip 776) (.tip 805)) (.tip
    1014)) (.fork (.tip 597) (.tip 1425)))) (.fork (.fork (.fork (.fork (.tip 904) (.tip 1665))
    (.tip 906)) (.fork (.tip 495) (.tip 839))) (.fork (.fork (.tip 360) (.tip 1125)) (.fork (.tip
    714) (.tip 688))))) (.fork (.fork (.fork (.fork (.fork (.tip 161) (.tip 236)) (.tip 11)) (.fork
    (.tip 736) (.tip 1293))) (.fork (.fork (.fork (.tip 866) (.tip 662)) (.tip 1080)) (.fork (.tip
    630) (.tip 1455)))) (.fork (.fork (.fork (.fork (.tip 553) (.tip 1743)) (.tip 954)) (.fork (.tip
    534) (.tip 299))) (.fork (.fork (.tip 26) (.tip 1170)) (.fork (.tip 780) (.tip 821))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 293)) (.tip 481)) (.fork (.tip 698)
    (.tip 1209))) (.fork (.fork (.fork (.tip 228) (.tip 710)) (.tip 999)) (.fork (.tip 579) (.tip
    1416)))) (.fork (.fork (.fork (.fork (.tip 823) (.tip 1650)) (.tip 888)) (.fork (.tip 483) (.tip
    881))) (.fork (.fork (.fork (.tip 755) (.tip 1845)) (.tip 865)) (.fork (.tip 693) (.tip
    1473))))) (.fork (.fork (.fork (.fork (.fork (.tip 63) (.tip 860)) (.tip 275)) (.fork (.tip 145)
    (.tip 1278))) (.fork (.fork (.fork (.tip 737) (.tip 185)) (.tip 1065)) (.fork (.tip 172) (.tip
    695)))) (.fork (.fork (.fork (.fork (.tip 156) (.tip 1722)) (.tip 942)) (.fork (.tip 107) (.tip
    1389))) (.fork (.fork (.tip 449) (.tip 1161)) (.fork (.tip 762) (.tip 1521)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 42) (.tip 319)) (.tip 212)) (.fork (.tip 647) (.tip 1242)))
    (.fork (.fork (.fork (.tip 650) (.tip 1788)) (.tip 1032)) (.fork (.tip 43) (.tip 1434)))) (.fork
    (.fork (.fork (.fork (.tip 523) (.tip 1686)) (.tip 918)) (.fork (.tip 341) (.tip 437))) (.fork
    (.fork (.tip 372) (.tip 1137)) (.fork (.tip 726) (.tip 494))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 79) (.tip 1617)) (.tip 406)) (.fork (.tip 841) (.tip 1314))) (.fork (.fork (.fork
    (.tip 700) (.tip 692)) (.tip 1092)) (.fork (.tip 651) (.tip 641)))) (.fork (.fork (.fork (.fork
    (.tip 829) (.tip 1755)) (.tip 966)) (.fork (.tip 546) (.tip 71))) (.fork (.fork (.tip 277) (.tip
    1182)) (.fork (.tip 289) (.tip 1542)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 646) (.tip 1557)) (.tip 653)) (.fork (.tip 463) (.tip 1203))) (.fork (.fork (.fork
    (.tip 219) (.tip 1767)) (.tip 990)) (.fork (.tip 570) (.tip 548)))) (.fork (.fork (.fork (.fork
    (.tip 227) (.tip 1641)) (.tip 879)) (.fork (.tip 416) (.tip 386))) (.fork (.fork (.fork (.tip
    336) (.tip 130)) (.tip 1113)) (.fork (.tip 684) (.tip 809))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 57) (.tip 502)) (.tip 834)) (.fork (.tip 827) (.tip 1269))) (.fork (.fork (.fork
    (.tip 288) (.tip 514)) (.tip 1056)) (.fork (.tip 364) (.tip 814)))) (.fork (.fork (.fork (.fork
    (.tip 106) (.tip 1713)) (.tip 936)) (.fork (.tip 516) (.tip 86))) (.fork (.fork (.tip 191) (.tip
    763)) (.fork (.tip 753) (.tip 1509)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 247)
    (.tip 188)) (.tip 819)) (.fork (.tip 469) (.tip 1233))) (.fork (.fork (.fork (.tip 872) (.tip
    157)) (.tip 1023)) (.fork (.tip 606) (.tip 581)))) (.fork (.fork (.fork (.fork (.tip 826) (.tip
    1674)) (.tip 912)) (.fork (.tip 142) (.tip 1362))) (.fork (.fork (.tip 412) (.tip 1131)) (.fork
    (.tip 720) (.tip 643))))) (.fork (.fork (.fork (.fork (.fork (.tip 409) (.tip 1608)) (.tip 565))
    (.fork (.tip 474) (.tip 1305))) (.fork (.fork (.fork (.tip 221) (.tip 1815)) (.tip 1086)) (.fork
    (.tip 642) (.tip 1461)))) (.fork (.fork (.fork (.fork (.tip 186) (.tip 244)) (.tip 960)) (.fork
    (.tip 540) (.tip 397))) (.fork (.fork (.tip 59) (.tip 1176)) (.fork (.tip 134) (.tip 1536)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 31) (.tip 1566)) (.tip 813)) (.fork (.tip
    349) (.tip 1218))) (.fork (.fork (.fork (.tip 237) (.tip 7)) (.tip 1005)) (.fork (.tip 588)
    (.tip 817)))) (.fork (.fork (.fork (.fork (.tip 331) (.tip 1659)) (.tip 897)) (.fork (.tip 563)
    (.tip 1353))) (.fork (.fork (.tip 354) (.tip 905)) (.fork (.tip 702) (.tip 890))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 622) (.tip 322)) (.tip 849)) (.fork (.tip 824) (.tip 1287)))
    (.fork (.fork (.fork (.tip 461) (.tip 520)) (.tip 1071)) (.fork (.tip 624) (.tip 1449)))) (.fork
    (.fork (.fork (.fork (.tip 271) (.tip 1731)) (.tip 948)) (.fork (.tip 528) (.tip 487))) (.fork
    (.fork (.tip 788) (.tip 304)) (.fork (.tip 771) (.tip 803)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 445) (.tip 731)) (.tip 825)) (.fork (.tip 532) (.tip 1251))) (.fork (.fork
    (.fork (.tip 270) (.tip 1797)) (.tip 1041)) (.fork (.tip 418) (.tip 638)))) (.fork (.fork (.fork
    (.fork (.tip 340) (.tip 1698)) (.tip 924)) (.fork (.tip 507) (.tip 485))) (.fork (.fork (.tip
    61) (.tip 1143)) (.fork (.tip 735) (.tip 1497))))) (.fork (.fork (.fork (.fork (.fork (.tip 163)
    (.tip 1626)) (.tip 864)) (.fork (.tip 674) (.tip 1326))) (.fork (.fork (.fork (.tip 197) (.tip
    1824)) (.tip 1098)) (.fork (.tip 660) (.tip 724)))) (.fork (.fork (.fork (.fork (.tip 204) (.tip
    752)) (.tip 975)) (.fork (.tip 552) (.tip 262))) (.fork (.fork (.tip 56) (.tip 1188)) (.fork
    (.tip 152) (.tip 1548))))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x305eb1733592154650e4eb536bca90])) (.tip
    ([0x305eb172f58cd5395120ec636d4a90]))) (.tip ([0x305eb173559215395118eb336bca90]))) (.fork (.tip
    ([0x305eb172f592153950d4ec636cca90])) (.tip ([0x305eb173558bd5395118ec836cca90])))) (.fork
    (.fork (.tip ([0x305eb173959215355118eaf36cca90])) (.tip ([0x305eb172f592153950d4eb33718a90])))
    (.fork (.tip ([0x305eb173959195355120eaf36cca90])) (.tip
    ([0x305eb172f59195355120eb936cca90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb1746592153950d4eb336bca90])) (.tip ([0x305eb174658d55395120eaf36cca90]))) (.fork (.tip
    ([0x305eb173558bd53950ccec63720a90])) (.tip ([0x305eb172f58e55355120ec636cca90])))) (.fork
    (.fork (.tip ([0x305eb173558bd5395118eb33720a90])) (.tip ([0x305eb174858e553550bcec636cca90])))
    (.fork (.tip ([0x305eb172f58e55335120ec636d4a90])) (.tip
    ([0x305eb174858e553550ccec636bca90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305eb173559195395120eb336bca90])) (.tip ([0x305eb173958bd53550ccec63720a90]))) (.tip
    ([0x305eb174658d55395120eaf36cca90]))) (.fork (.tip ([0x305eb172f59215395118eb336d4a90])) (.tip
    ([0x305eb172f58e55355120eb33718a90])))) (.fork (.fork (.tip
    ([0x305eb173958bd5355120eb33718a90])) (.tip ([0x305eb173558e55485118eaf36cca90]))) (.fork (.tip
    ([0x305eb173558e554850bcec636cca90])) (.tip ([0x305eb172f592153950ccec636d4a90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb174858d553950bceb33718a90])) (.tip
    ([0x305eb1735592153950bcec636cca90]))) (.fork (.tip ([0x305eb173959215355118eaf36cca90])) (.tip
    ([0x305eb173558e552f5120ec636cca90])))) (.fork (.fork (.tip
    ([0x305eb173558cd5395120ec636bca90])) (.tip ([0x305eb173558bd5395118ec836cca90]))) (.fork (.tip
    ([0x305eb172f58e55355120eb33718a90])) (.tip ([0x305eb173558bd5395120ec636cca90]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x305eb173359195395120eb536bca90])) (.tip
    ([0x305eb173558bd5395120ec636cca90]))) (.tip ([0x305eb1733592153950d4ec636bca90]))) (.fork (.tip
    ([0x305eb173558e552f5120eb33718a90])) (.tip ([0x305eb172f59215355118eb936cca90])))) (.fork
    (.fork (.tip ([0x305eb173958bd5355120ec636cca90])) (.tip ([0x305eb172f58e554850d4ec636cca90])))
    (.fork (.tip ([0x305eb174858e55355118eb336bca90])) (.tip
    ([0x305eb1735591952f5120eb336e4a90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb1735592154650e4eb336bca90])) (.tip ([0x305eb173559215395118eb336bca90]))) (.fork (.tip
    ([0x305eb173358d55395118ec836bca90])) (.tip ([0x305eb173558e552f5118eb33720a90])))) (.fork
    (.fork (.tip ([0x305eb172f58e55485118eb536cca90])) (.tip ([0x305eb173558e55485118eb336bca90])))
    (.fork (.tip ([0x305eb172f58cd5395120ec636d4a90])) (.tip
    ([0x305eb173558e55335120ec636bca90])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x305eb172f58cd5395120ec636d4a90])) (.tip ([0x305eb173558e55465120eb336bca90]))) (.fork (.tip
    ([0x305eb172f59215395118eb336d4a90])) (.tip ([0x305eb172f58d553950ccec63720a90])))) (.fork
    (.fork (.tip ([0x305eb173558bd5395120eb33718a90])) (.tip ([0x305eb173358e554850d4ec636bca90])))
    (.fork (.tip ([0x305eb173559215395118eb336bca90])) (.tip
    ([0x305eb173558e552f5120ec636cca90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb173959215355118eb336bca90])) (.tip ([0x305eb174858d553950bceb33718a90]))) (.fork (.tip
    ([0x305eb172f58e55335118ec836d4a90])) (.tip ([0x305eb1735592153950bcec636cca90])))) (.fork
    (.fork (.tip ([0x305eb172f58e554850d4eb33718a90])) (.tip ([0x305eb173958bd5355118ec836cca90])))
    (.fork (.tip ([0x305eb172f58e55465120eb536cca90])) (.tip
    ([0x305eb172f59195355120eb336e4a90])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x305eb1746592153550e4eaf36cca90])) (.tip ([0x305eb172f58e55355120ec636cca90]))) (.tip
    ([0x305eb1733592153550e4ec636bca90]))) (.fork (.tip ([0x305eb172f592153550e4eb33718a90])) (.tip
    ([0x305eb172f58e55355120ec636cca90])))) (.fork (.fork (.tip
    ([0x305eb173958bd5355118ec836cca90])) (.tip ([0x305eb172f58e55355118eb33720a90]))) (.fork (.tip
    ([0x305eb173559215395118eaf36cca90])) (.tip ([0x305eb172f592153550e4ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb174858e553550bceb33718a90])) (.tip
    ([0x305eb173558e55485118eb336bca90]))) (.fork (.tip ([0x305eb173358d55395120ec636bca90])) (.tip
    ([0x305eb172f58e55355118ec836cca90])))) (.fork (.fork (.tip
    ([0x305eb172f58e55465120eb536cca90])) (.tip ([0x305eb173558e55335118ec836bca90]))) (.fork (.tip
    ([0x305eb1735591952f5120eb936cca90])) (.tip ([0x305eb173958cd5355120ec636bca90])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x305eb172f59215395118eb336d4a90])) (.tip
    ([0x305eb174658e55355120eb336bca90]))) (.fork (.tip ([0x305eb172f58d55395120ec636cca90])) (.tip
    ([0x305eb172f58e55355120eb33718a90])))) (.fork (.fork (.tip
    ([0x305eb1739592153550bceb33718a90])) (.tip ([0x305eb1733592153550e4ec636bca90]))) (.fork (.tip
    ([0x305eb173559215395118eb336bca90])) (.tip ([0x305eb1735591952f5120eb936cca90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb173558cd5395120ec636bca90])) (.tip
    ([0x305eb174858d553950bcec636cca90]))) (.fork (.tip ([0x305eb174858e553550bcec636cca90])) (.tip
    ([0x305eb1735592152f5118eb936cca90])))) (.fork (.fork (.tip
    ([0x305eb173558e55485118eaf36cca90])) (.tip ([0x305eb173558e552f5118eb33720a90]))) (.fork (.tip
    ([0x305eb172f58d55395120eb33718a90])) (.tip ([0x305eb172f58e55355120ec636cca90]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x305eb172f592154650e4eb336d4a90])) (.tip
    ([0x305eb172f58d553950ccec63720a90]))) (.tip ([0x305eb1746592153550e4eaf36cca90]))) (.fork (.tip
    ([0x305eb172f59215395118eb336d4a90])) (.tip ([0x305eb172f592153550e4eb33718a90])))) (.fork
    (.fork (.tip ([0x305eb173558e554850bceb33718a90])) (.tip ([0x305eb172f58e55355120ec636cca90])))
    (.fork (.tip ([0x305eb173559195395120eb336bca90])) (.tip
    ([0x305eb172f58cd5355120ec636e4a90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb174858d55395118eb336bca90])) (.tip ([0x305eb173959215355118eb336bca90]))) (.fork (.tip
    ([0x305eb173559215335118eb936bca90])) (.tip ([0x305eb173558bd5395118eb33720a90])))) (.fork
    (.fork (.tip ([0x305eb1739592153550ccec636bca90])) (.tip ([0x305eb173559215395118eaf36cca90])))
    (.fork (.tip ([0x305eb172f59195355120eb336e4a90])) (.tip
    ([0x305eb1735592153950ccec636bca90])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x305eb174658e554850d4eb336bca90])) (.tip ([0x305eb173559195395120eaf36cca90]))) (.fork (.tip
    ([0x305eb173558e552f5120eb33718a90])) (.tip ([0x305eb172f58e554850d4ec636cca90])))) (.fork
    (.fork (.tip ([0x305eb173558cd5395118ec836bca90])) (.tip ([0x305eb173358d55395120ec636bca90])))
    (.fork (.tip ([0x305eb174858d553950bceb33718a90])) (.tip
    ([0x305eb1735592153950ccec636bca90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb1735592153950bcec636cca90])) (.tip ([0x305eb174658e55355120eb336bca90]))) (.fork (.tip
    ([0x305eb173359195355120eb936bca90])) (.tip ([0x305eb173558e552f5120eb33718a90])))) (.fork
    (.fork (.tip ([0x305eb172f58e55485118eb336d4a90])) (.tip ([0x305eb173558e552f5118ec836cca90])))
    (.fork (.tip ([0x305eb173558e55465120eb336bca90])) (.tip
    ([0x305eb173558e552f5120ec636cca90]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x305eb174658e554850d4eaf36cca90])) (.tip ([0x305eb172f58e55355120ec636cca90])))
    (.tip ([0x305eb173558e55485118eb336bca90]))) (.fork (.tip ([0x305eb172f58e55485118eb536cca90]))
    (.tip ([0x305eb173558cd52f5118ec836e4a90])))) (.fork (.fork (.tip
    ([0x305eb173558e55485118eaf36cca90])) (.tip ([0x305eb172f58e55355120eb33718a90]))) (.fork (.tip
    ([0x305eb173558e55465120eaf36cca90])) (.tip ([0x305eb1735592152f50e4ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb173558e55465120eb336bca90])) (.tip
    ([0x305eb173559215395118eb336bca90]))) (.fork (.tip ([0x305eb1733592153550e4ec636bca90])) (.tip
    ([0x305eb172f58e55355120ec636cca90])))) (.fork (.fork (.tip
    ([0x305eb173558bd5395118eb33720a90])) (.tip ([0x305eb173559215335118eb936bca90]))) (.fork (.tip
    ([0x305eb173559195395120eaf36cca90])) (.tip ([0x305eb174858d553950ccec636bca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x305eb1735592153950ccec636bca90])) (.tip
    ([0x305eb173558bd53950ccec63720a90]))) (.tip ([0x305eb174858e55355118eaf36cca90]))) (.fork (.tip
    ([0x305eb173558e552f5118eb33720a90])) (.tip ([0x305eb172f58d55395120eb33718a90])))) (.fork
    (.fork (.tip ([0x305eb1735592153950bceb33718a90])) (.tip ([0x305eb173558e55485118eaf36cca90])))
    (.fork (.tip ([0x305eb174858e553550bcec636cca90])) (.tip
    ([0x305eb172f58e55355120ec636cca90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb1735592153950ccec636bca90])) (.tip ([0x305eb174858e553550bcec636cca90]))) (.fork (.tip
    ([0x305eb1739592153550bcec636cca90])) (.tip ([0x305eb173558bd5395120ec636cca90])))) (.fork
    (.fork (.tip ([0x305eb173558e55465120eaf36cca90])) (.tip ([0x305eb173558e552f5118ec836cca90])))
    (.fork (.tip ([0x305eb172f58d55395120eb33718a90])) (.tip
    ([0x305eb173558e552f5120ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305eb173558e55465120eb336bca90])) (.tip ([0x305eb172f58e553550ccec63720a90]))) (.tip
    ([0x305eb174858e553550ccec636bca90]))) (.fork (.tip ([0x305eb173558bd5395120eb33718a90])) (.tip
    ([0x305eb172f58e55355118ec836cca90])))) (.fork (.fork (.tip
    ([0x305eb1735592153950bceb33718a90])) (.tip ([0x305eb173558e552f5120ec636cca90]))) (.fork (.tip
    ([0x305eb174858d55395118eb336bca90])) (.tip ([0x305eb172f592153950ccec636d4a90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb1746592153950d4eb336bca90])) (.tip
    ([0x305eb173558e55485118eb336bca90]))) (.fork (.tip ([0x305eb173558e55335120ec636bca90])) (.tip
    ([0x305eb173558bd5395118eb33720a90])))) (.fork (.fork (.tip
    ([0x305eb173559195395120eb336bca90])) (.tip ([0x305eb173558e55485118eaf36cca90]))) (.fork (.tip
    ([0x305eb172f59195395120eb336d4a90])) (.tip ([0x305eb1735592153950ccec636bca90])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x305eb173358e554850d4ec636bca90])) (.tip
    ([0x305eb174858d553950bcec636cca90]))) (.fork (.tip ([0x305eb173558bd5395118eb33720a90])) (.tip
    ([0x305eb172f592153950d4ec636cca90])))) (.fork (.fork (.tip
    ([0x305eb172f58cd5395118ec836d4a90])) (.tip ([0x305eb173358e55355120ec636bca90]))) (.fork (.tip
    ([0x305eb173559215395118eb336bca90])) (.tip ([0x305eb173958bd5355120ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb173558cd5395118ec836bca90])) (.tip
    ([0x305eb173358e55355120ec636bca90]))) (.fork (.tip ([0x305eb172f59215355118eb936cca90])) (.tip
    ([0x305eb172f58e55355120ec636cca90])))) (.fork (.fork (.tip
    ([0x305eb172f59215395118eb336d4a90])) (.tip ([0x305eb172f58cd5355118ec836e4a90]))) (.fork (.tip
    ([0x305eb1735592154650e4eb336bca90])) (.tip ([0x305eb173558bd5395120ec636cca90])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x305eb173359215395118eb536bca90])) (.tip
    ([0x305eb172f58d55395120ec636cca90]))) (.tip ([0x305eb173358e55355120ec636bca90]))) (.fork (.tip
    ([0x305eb172f592153950d4eb33718a90])) (.tip ([0x305eb172f59215355118eb936cca90])))) (.fork
    (.fork (.tip ([0x305eb1739592153550bcec636cca90])) (.tip ([0x305eb1735592152f50e4ec636cca90])))
    (.fork (.tip ([0x305eb173559215395118eb336bca90])) (.tip
    ([0x305eb172f58e55355120ec636cca90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb174658e554850d4eb336bca90])) (.tip ([0x305eb174858d55395118eb336bca90]))) (.fork (.tip
    ([0x305eb173359215395118eb536bca90])) (.tip ([0x305eb172f59215355118eb336e4a90])))) (.fork
    (.fork (.tip ([0x305eb1735592152f50e4ec636cca90])) (.tip ([0x305eb173559215395118eb336bca90])))
    (.fork (.tip ([0x305eb172f59195395120eb336d4a90])) (.tip
    ([0x305eb173558cd5395120ec636bca90])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x305eb172f592153950ccec636d4a90])) (.tip ([0x305eb174658d55395120eb336bca90]))) (.fork (.tip
    ([0x305eb172f592153950d4eb33718a90])) (.tip ([0x305eb172f58e553550ccec63720a90])))) (.fork
    (.fork (.tip ([0x305eb1735592153950bceb33718a90])) (.tip ([0x305eb1735592153350e4ec636bca90])))
    (.fork (.tip ([0x305eb173959215355118eb336bca90])) (.tip
    ([0x305eb1735592152f50ccec636e4a90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb173559215395118eb336bca90])) (.tip ([0x305eb174858e553550bceb33718a90]))) (.fork (.tip
    ([0x305eb172f58e55335120ec636d4a90])) (.tip ([0x305eb172f58e55355118ec836cca90])))) (.fork
    (.fork (.tip ([0x305eb172f58e554850d4ec636cca90])) (.tip ([0x305eb173558e552f5118eb33720a90])))
    (.fork (.tip ([0x305eb172f59195395120eb536cca90])) (.tip
    ([0x305eb172f58d55395120eb33718a90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305eb172f58e55485118eb336d4a90])) (.tip ([0x305eb172f58e553550ccec63720a90]))) (.tip
    ([0x305eb174658e554850d4eaf36cca90]))) (.fork (.tip ([0x305eb172f59215355118eb336e4a90])) (.tip
    ([0x305eb172f59215355118eb336e4a90])))) (.fork (.fork (.tip
    ([0x305eb174858d553950bceb33718a90])) (.tip ([0x305eb173558e55465120eaf36cca90]))) (.fork (.tip
    ([0x305eb173559195395120eb336bca90])) (.tip ([0x305eb172f592153550ccec636e4a90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb173558e554850bceb33718a90])) (.tip
    ([0x305eb1739592153550bcec636cca90]))) (.fork (.tip ([0x305eb173358e55355118ec836bca90])) (.tip
    ([0x305eb173558e552f5118eb33720a90])))) (.fork (.fork (.tip
    ([0x305eb1735592153950ccec636bca90])) (.tip ([0x305eb1735592152f5118eb936cca90]))) (.fork (.tip
    ([0x305eb172f58e55465120eb336d4a90])) (.tip ([0x305eb173558e554850ccec636bca90])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x305eb173559215395118eaf36cca90])) (.tip
    ([0x305eb173558e55465120eaf36cca90]))) (.fork (.tip ([0x305eb172f58d55395120eb33718a90])) (.tip
    ([0x305eb172f58d55395120ec636cca90])))) (.fork (.fork (.tip
    ([0x305eb173558e55485118eb336bca90])) (.tip ([0x305eb174858d553950bcec636cca90]))) (.fork (.tip
    ([0x305eb173558bd5395120eb33718a90])) (.tip ([0x305eb173558e554850ccec636bca90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb1739592153550bcec636cca90])) (.tip
    ([0x305eb172f592153550e4eb33718a90]))) (.fork (.tip ([0x305eb173558e55335120ec636bca90])) (.tip
    ([0x305eb173558e552f5118eb33720a90])))) (.fork (.fork (.tip
    ([0x305eb1735592152f5118eb336e4a90])) (.tip ([0x305eb173558e552f5118ec836cca90]))) (.fork (.tip
    ([0x305eb173559195395120eb336bca90])) (.tip ([0x305eb172f58cd5355120ec636e4a90])))))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305eb173358e55465120eb536bca90])) (.tip ([0x305eb172f58e55335120ec636d4a90]))) (.tip
    ([0x305eb174858e55355118eb336bca90]))) (.fork (.tip ([0x305eb172f59215395118eb536cca90])) (.tip
    ([0x305eb173558cd52f5118ec836e4a90])))) (.fork (.fork (.tip
    ([0x305eb173558e55485118eaf36cca90])) (.tip ([0x305eb172f58e554850d4eb33718a90]))) (.fork (.tip
    ([0x305eb173558cd5395120ec636bca90])) (.tip ([0x305eb172f592153550e4ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb174658e55355120eb336bca90])) (.tip
    ([0x305eb173959215355118eb336bca90]))) (.fork (.tip ([0x305eb173958bd53550ccec63720a90])) (.tip
    ([0x305eb173558e552f5120ec636cca90])))) (.fork (.fork (.tip
    ([0x305eb173558bd5395118eb33720a90])) (.tip ([0x305eb173558e554850bcec636cca90]))) (.fork (.tip
    ([0x305eb172f59195395120eb536cca90])) (.tip ([0x305eb173558e554850ccec636bca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x305eb173959195355120eb336bca90])) (.tip
    ([0x305eb173558bd53950ccec63720a90]))) (.tip ([0x305eb173959215355118eaf36cca90]))) (.fork (.tip
    ([0x305eb172f58e55355118eb33720a90])) (.tip ([0x305eb172f58d55395120eb33718a90])))) (.fork
    (.fork (.tip ([0x305eb173558bd5395120eb33718a90])) (.tip ([0x305eb174858e55355118eaf36cca90])))
    (.fork (.tip ([0x305eb174858e553550bcec636cca90])) (.tip
    ([0x305eb172f58e554850ccec636d4a90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb1735592153950bceb33718a90])) (.tip ([0x305eb173558e554850bcec636cca90]))) (.fork (.tip
    ([0x305eb173559215395118eaf36cca90])) (.tip ([0x305eb172f58e55355120ec636cca90])))) (.fork
    (.fork (.tip ([0x305eb1735592154650e4eaf36cca90])) (.tip ([0x305eb173558bd5395118ec836cca90])))
    (.fork (.tip ([0x305eb173558e552f5120eb33718a90])) (.tip
    ([0x305eb173558bd5395120ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305eb1735592154650e4eb336bca90])) (.tip ([0x305eb172f58e553550ccec63720a90]))) (.tip
    ([0x305eb1739592153550ccec636bca90]))) (.fork (.tip ([0x305eb172f58d55395120eb33718a90])) (.tip
    ([0x305eb1735592152f5118eb936cca90])))) (.fork (.fork (.tip
    ([0x305eb1739592153550bceb33718a90])) (.tip ([0x305eb172f58e55355120ec636cca90]))) (.fork (.tip
    ([0x305eb173558e55485118eb336bca90])) (.tip ([0x305eb172f592153550ccec636e4a90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb1746592153950d4eb336bca90])) (.tip
    ([0x305eb174858e55355118eb336bca90]))) (.fork (.tip ([0x305eb1735592153350e4ec636bca90])) (.tip
    ([0x305eb172f58d55395118eb33720a90])))) (.fork (.fork (.tip
    ([0x305eb172f59195395120eb536cca90])) (.tip ([0x305eb173558e55485118eb336bca90]))) (.fork (.tip
    ([0x305eb172f59195395120eb336d4a90])) (.tip ([0x305eb1739592153550ccec636bca90])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x305eb1733592153950d4ec636bca90])) (.tip
    ([0x305eb174858e553550bcec636cca90]))) (.fork (.tip ([0x305eb172f58d55395118eb33720a90])) (.tip
    ([0x305eb172f592153550e4ec636cca90])))) (.fork (.fork (.tip
    ([0x305eb172f59215395118eb336d4a90])) (.tip ([0x305eb173358e55355120ec636bca90]))) (.fork (.tip
    ([0x305eb173559215395118eb336bca90])) (.tip ([0x305eb173558bd5395120ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb174858e55355118eb336bca90])) (.tip
    ([0x305eb173958bd5355120eb33718a90]))) (.fork (.tip ([0x305eb172f59215395118eb536cca90])) (.tip
    ([0x305eb173558e552f5120ec636cca90])))) (.fork (.fork (.tip
    ([0x305eb172f58d55395120eb33718a90])) (.tip ([0x305eb173958bd5355118eb33720a90]))) (.fork (.tip
    ([0x305eb1746592153550e4eb336bca90])) (.tip ([0x305eb172f58d55395120ec636cca90])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x305eb1735592154650e4eaf36cca90])) (.tip
    ([0x305eb173558e552f5120ec636cca90]))) (.tip ([0x305eb1735592153350e4ec636bca90]))) (.fork (.tip
    ([0x305eb1735592152f50e4eb33718a90])) (.tip ([0x305eb172f58d55395120ec636cca90])))) (.fork
    (.fork (.tip ([0x305eb1735592153950bcec636cca90])) (.tip ([0x305eb172f592153550e4ec636cca90])))
    (.fork (.tip ([0x305eb173959215355118eb336bca90])) (.tip
    ([0x305eb172f58d55395120ec636cca90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb1746592153950d4eb336bca90])) (.tip ([0x305eb174858e55355118eb336bca90]))) (.fork (.tip
    ([0x305eb173359215355118eb936bca90])) (.tip ([0x305eb172f58d55395118ec836cca90])))) (.fork
    (.fork (.tip ([0x305eb172f592153550e4ec636cca90])) (.tip ([0x305eb173558e55335118ec836bca90])))
    (.fork (.tip ([0x305eb172f58e55355120ec636cca90])) (.tip
    ([0x305eb173958cd5355120ec636bca90])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x305eb172f59195395120eb336d4a90])) (.tip ([0x305eb174658d55395120eb336bca90]))) (.fork (.tip
    ([0x305eb172f58e55355120eb33718a90])) (.tip ([0x305eb173558e552f5120eb33718a90])))) (.fork
    (.fork (.tip ([0x305eb1735592153950bceb33718a90])) (.tip ([0x305eb1733592153550e4ec636bca90])))
    (.fork (.tip ([0x305eb173559195395120eb336bca90])) (.tip
    ([0x305eb173558e552f5120ec636cca90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb173958cd5355120ec636bca90])) (.tip ([0x305eb174858d553950bcec636cca90]))) (.fork (.tip
    ([0x305eb172f592153350e4ec636d4a90])) (.tip ([0x305eb173558e552f5118ec836cca90])))) (.fork
    (.fork (.tip ([0x305eb172f592153950d4ec636cca90])) (.tip ([0x305eb173558bd5395118eb33720a90])))
    (.fork (.tip ([0x305eb173558bd5395120eb33718a90])) (.tip
    ([0x305eb172f58e55355120eb33718a90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305eb172f58e55465120eb336d4a90])) (.tip ([0x305eb173558bd53950ccec63720a90]))) (.tip
    ([0x305eb1746592153950d4eaf36cca90]))) (.fork (.tip ([0x305eb172f58e55485118eb336d4a90])) (.tip
    ([0x305eb172f58e55355120eb33718a90])))) (.fork (.fork (.tip
    ([0x305eb1735592153950bceb33718a90])) (.tip ([0x305eb174658e55355120eaf36cca90]))) (.fork (.tip
    ([0x305eb173959195355120eb336bca90])) (.tip ([0x305eb172f58d55395120ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb174858e553550bceb33718a90])) (.tip
    ([0x305eb173559215395118eb336bca90]))) (.fork (.tip ([0x305eb173558e55335118ec836bca90])) (.tip
    ([0x305eb172f58e55355118eb33720a90])))) (.fork (.fork (.tip
    ([0x305eb173558e554850ccec636bca90])) (.tip ([0x305eb173959215355118eaf36cca90]))) (.fork (.tip
    ([0x305eb1735591952f5120eb336e4a90])) (.tip ([0x305eb173558e554850ccec636bca90])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x305eb173559215395118eb336bca90])) (.tip
    ([0x305eb174658e55355120eaf36cca90]))) (.fork (.tip ([0x305eb172f58d55395120eb33718a90])) (.tip
    ([0x305eb172f58e55355120ec636cca90])))) (.fork (.fork (.tip
    ([0x305eb173559215395118eb336bca90])) (.tip ([0x305eb173358e55355120ec636bca90]))) (.fork (.tip
    ([0x305eb1735592153950bceb33718a90])) (.tip ([0x305eb1735592153950ccec636bca90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb173558e554850bcec636cca90])) (.tip
    ([0x305eb173558e55465120eb336bca90]))) (.fork (.tip ([0x305eb173559195335120eb936bca90])) (.tip
    ([0x305eb1735592152f5118eb336e4a90])))) (.fork (.fork (.tip
    ([0x305eb172f59215355118eb336e4a90])) (.tip ([0x305eb172f58e55355118ec836cca90]))) (.fork (.tip
    ([0x305eb174658d55395120eb336bca90])) (.tip ([0x305eb172f58cd5355120ec636e4a90]))))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x305eb1746592153950d4eaf36cca90]))
    (.tip ([0x305eb172f58e55355120ec636cca90]))) (.tip ([0x305eb174858d55395118eb336bca90]))) (.fork
    (.tip ([0x305eb172f58e55485118eb536cca90])) (.tip ([0x305eb172f592153550e4ec636cca90])))) (.fork
    (.fork (.tip ([0x305eb173558bd5395118ec836cca90])) (.tip ([0x305eb173558e552f5120eb33718a90])))
    (.fork (.tip ([0x305eb173559215395118eaf36cca90])) (.tip
    ([0x305eb172f592153950d4ec636cca90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb174658d55395120eb336bca90])) (.tip ([0x305eb173559215395118eb336bca90]))) (.fork (.tip
    ([0x305eb173358e55355120ec636bca90])) (.tip ([0x305eb172f59215355118eb936cca90])))) (.fork
    (.fork (.tip ([0x305eb172f592154650e4eb536cca90])) (.tip ([0x305eb173559215335118eb936bca90])))
    (.fork (.tip ([0x305eb172f59195355120eb936cca90])) (.tip
    ([0x305eb174858e553550ccec636bca90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305eb173559195395120eaf36cca90])) (.tip ([0x305eb173558e552f50ccec63720a90]))) (.tip
    ([0x305eb1746592153550e4eb336bca90]))) (.fork (.tip ([0x305eb172f58d55395118eb33720a90])) (.tip
    ([0x305eb173558bd5395120eb33718a90])))) (.fork (.fork (.tip
    ([0x305eb173558e554850bceb33718a90])) (.tip ([0x305eb174858d55395118eaf36cca90]))) (.fork (.tip
    ([0x305eb1735592153950bcec636cca90])) (.tip ([0x305eb173558e552f5120ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb173558e554850ccec636bca90])) (.tip
    ([0x305eb173558e554850bcec636cca90]))) (.fork (.tip ([0x305eb1735592153950bcec636cca90])) (.tip
    ([0x305eb173958bd5355120ec636cca90])))) (.fork (.fork (.tip
    ([0x305eb173559215395118eaf36cca90])) (.tip ([0x305eb1735592152f5118eb336e4a90]))) (.fork (.tip
    ([0x305eb172f59195395120eb336d4a90])) (.tip ([0x305eb172f59195355120eb936cca90]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x305eb173558e55485118eb336bca90])) (.tip
    ([0x305eb173558e552f50ccec63720a90]))) (.tip ([0x305eb174858d553950ccec636bca90]))) (.fork (.tip
    ([0x305eb172f59215395118eb336d4a90])) (.tip ([0x305eb172f58d55395118ec836cca90])))) (.fork
    (.fork (.tip ([0x305eb174858e553550bceb33718a90])) (.tip ([0x305eb172f58d55395120ec636cca90])))
    (.fork (.tip ([0x305eb173559195395120eb336bca90])) (.tip
    ([0x305eb172f592153550ccec636e4a90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb174658d55395120eb336bca90])) (.tip ([0x305eb173959195355120eb336bca90]))) (.fork (.tip
    ([0x305eb173358d55395120ec636bca90])) (.tip ([0x305eb172f58d55395118eb33720a90])))) (.fork
    (.fork (.tip ([0x305eb1735592153950ccec636bca90])) (.tip ([0x305eb174858e55355118eaf36cca90])))
    (.fork (.tip ([0x305eb173559195395120eb336bca90])) (.tip
    ([0x305eb1735592153950ccec636bca90])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x305eb1746592153950d4eb336bca90])) (.tip ([0x305eb173959195355120eaf36cca90]))) (.fork (.tip
    ([0x305eb172f58e55355120eb33718a90])) (.tip ([0x305eb172f58e554850d4ec636cca90])))) (.fork
    (.fork (.tip ([0x305eb173558cd5395118ec836bca90])) (.tip ([0x305eb173558e55335120ec636bca90])))
    (.fork (.tip ([0x305eb1735592153950bceb33718a90])) (.tip
    ([0x305eb1739592153550ccec636bca90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb173958cd5355118ec836bca90])) (.tip ([0x305eb173359215355118eb936bca90]))) (.fork (.tip
    ([0x305eb1735592152f5118eb936cca90])) (.tip ([0x305eb1735592152f50e4eb33718a90])))) (.fork
    (.fork (.tip ([0x305eb173559215395118eb336bca90])) (.tip ([0x305eb172f58e55355118ec836cca90])))
    (.fork (.tip ([0x305eb174658e55355120eb336bca90])) (.tip
    ([0x305eb172f58e55355120ec636cca90])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x305eb173358e55485118eb536bca90])) (.tip ([0x305eb172f58d55395120ec636cca90]))) (.tip
    ([0x305eb173558e55335120ec636bca90]))) (.fork (.tip ([0x305eb172f58e55355120eb33718a90])) (.tip
    ([0x305eb172f59215395118eb536cca90])))) (.fork (.fork (.tip
    ([0x305eb173558bd5395120ec636cca90])) (.tip ([0x305eb172f592153950d4ec636cca90]))) (.fork (.tip
    ([0x305eb173559215395118eb336bca90])) (.tip ([0x305eb172f59195355120eb336e4a90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb1746592153550e4eb336bca90])) (.tip
    ([0x305eb174858d55395118eb336bca90]))) (.fork (.tip ([0x305eb173358e55355118ec836bca90])) (.tip
    ([0x305eb172f58e55355118eb33720a90])))) (.fork (.fork (.tip
    ([0x305eb172f59215395118eb536cca90])) (.tip ([0x305eb173559215395118eb336bca90]))) (.fork (.tip
    ([0x305eb172f58e55465120eb336d4a90])) (.tip ([0x305eb173558cd5395120ec636bca90])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x305eb172f58e554850ccec636d4a90])) (.tip
    ([0x305eb174658e55355120eb336bca90]))) (.fork (.tip ([0x305eb172f58d55395120eb33718a90])) (.tip
    ([0x305eb173558e552f50ccec63720a90])))) (.fork (.fork (.tip
    ([0x305eb173558e554850bceb33718a90])) (.tip ([0x305eb1733592153950d4ec636bca90]))) (.fork (.tip
    ([0x305eb173559215395118eb336bca90])) (.tip ([0x305eb173558cd52f5120ec636e4a90]))))) (.fork
    (.fork (.fork (.tip ([0x305eb173558e55485118eb336bca90])) (.tip
    ([0x305eb174858d553950bceb33718a90]))) (.fork (.tip ([0x305eb172f59215335118eb936d4a90])) (.tip
    ([0x305eb173558e552f5118ec836cca90])))) (.fork (.fork (.tip
    ([0x305eb172f592153950d4eb33718a90])) (.tip ([0x305eb172f58e55355118ec836cca90]))) (.fork (.tip
    ([0x305eb172f58e55465120eb536cca90])) (.tip ([0x305eb172f58d55395120eb33718a90]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x305eb173559215395118eb336bca90])) (.tip
    ([0x305eb173558e552f50ccec63720a90]))) (.tip ([0x305eb174658e55355120eaf36cca90]))) (.fork (.tip
    ([0x305eb1735592152f5118eb336e4a90])) (.tip ([0x305eb172f58e55355118eb33720a90])))) (.fork
    (.fork (.tip ([0x305eb173558bd5395120eb33718a90])) (.tip ([0x305eb174858e55355118eaf36cca90])))
    (.fork (.tip ([0x305eb173558e554850bcec636cca90])) (.tip
    ([0x305eb1735592152f50ccec636e4a90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb174858d553950bceb33718a90])) (.tip ([0x305eb1735592153950bcec636cca90]))) (.fork (.tip
    ([0x305eb173559215395118eaf36cca90])) (.tip ([0x305eb1735592152f50e4ec636cca90])))) (.fork
    (.fork (.tip ([0x305eb1739592153550ccec636bca90])) (.tip ([0x305eb173558e552f5118ec836cca90])))
    (.fork (.tip ([0x305eb172f59195395120eb336d4a90])) (.tip
    ([0x305eb173958bd5355120ec636cca90])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x305eb174858d55395118eaf36cca90])) (.tip ([0x305eb174658e55355120eaf36cca90]))) (.fork (.tip
    ([0x305eb173558bd5395120eb33718a90])) (.tip ([0x305eb173558bd5395120ec636cca90])))) (.fork
    (.fork (.tip ([0x305eb173958bd5355118eb33720a90])) (.tip ([0x305eb1735592153950bcec636cca90])))
    (.fork (.tip ([0x305eb172f59195335120eb936d4a90])) (.tip
    ([0x305eb174858e553550ccec636bca90]))))) (.fork (.fork (.fork (.tip
    ([0x305eb173559215395118eaf36cca90])) (.tip ([0x305eb172f592153950d4eb33718a90]))) (.fork (.tip
    ([0x305eb173559195395120eaf36cca90])) (.tip ([0x305eb173558bd5395118eb33720a90])))) (.fork
    (.fork (.tip ([0x305eb172f58d55395118eb33720a90])) (.tip ([0x305eb172f58d55395118ec836cca90])))
    (.fork (.tip ([0x305eb173959215355118eb336bca90])) (.tip
    ([0x305eb173558cd52f5120ec636e4a90]))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2c5ec1733592154650e4eb536bca90])) (.tip
    ([0x2c5ec172f58cd5395120ec636d4a90]))) (.tip ([0x2c5ec173559215395118eb336bca90]))) (.fork (.tip
    ([0x2c5ec172f592153950d4ec636cca90])) (.tip ([0x2c5ec173558bd5395118ec836cca90])))) (.fork
    (.fork (.tip ([0x2c5ec173959215355118eaf36cca90])) (.tip ([0x2c5ec172f592153950d4eb33718a90])))
    (.fork (.tip ([0x2c5ec173959195355120eaf36cca90])) (.tip
    ([0x2c5ec172f59195355120eb936cca90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec1746592153950d4eb336bca90])) (.tip ([0x2c5ec174658d55395120eaf36cca90]))) (.fork (.tip
    ([0x2c5ec173558bd53950ccec63720a90])) (.tip ([0x2c5ec172f58e55355120ec636cca90])))) (.fork
    (.fork (.tip ([0x2c5ec173558bd5395118eb33720a90])) (.tip ([0x2c5ec174858e553550bcec636cca90])))
    (.fork (.tip ([0x2c5ec172f58e55335120ec636d4a90])) (.tip
    ([0x2c5ec174858e553550ccec636bca90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ec173559195395120eb336bca90])) (.tip ([0x2c5ec173958bd53550ccec63720a90]))) (.tip
    ([0x2c5ec174658d55395120eaf36cca90]))) (.fork (.tip ([0x2c5ec172f59215395118eb336d4a90])) (.tip
    ([0x2c5ec172f58e55355120eb33718a90])))) (.fork (.fork (.tip
    ([0x2c5ec173958bd5355120eb33718a90])) (.tip ([0x2c5ec173558e55485118eaf36cca90]))) (.fork (.tip
    ([0x2c5ec173558e554850bcec636cca90])) (.tip ([0x2c5ec172f592153950ccec636d4a90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec174858d553950bceb33718a90])) (.tip
    ([0x2c5ec1735592153950bcec636cca90]))) (.fork (.tip ([0x2c5ec173959215355118eaf36cca90])) (.tip
    ([0x2c5ec173558e552f5120ec636cca90])))) (.fork (.fork (.tip
    ([0x2c5ec173558cd5395120ec636bca90])) (.tip ([0x2c5ec173558bd5395118ec836cca90]))) (.fork (.tip
    ([0x2c5ec172f58e55355120eb33718a90])) (.tip ([0x2c5ec173558bd5395120ec636cca90]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2c5ec173359195395120eb536bca90])) (.tip
    ([0x2c5ec173558bd5395120ec636cca90]))) (.tip ([0x2c5ec1733592153950d4ec636bca90]))) (.fork (.tip
    ([0x2c5ec173558e552f5120eb33718a90])) (.tip ([0x2c5ec172f59215355118eb936cca90])))) (.fork
    (.fork (.tip ([0x2c5ec173958bd5355120ec636cca90])) (.tip ([0x2c5ec172f58e554850d4ec636cca90])))
    (.fork (.tip ([0x2c5ec174858e55355118eb336bca90])) (.tip
    ([0x2c5ec1735591952f5120eb336e4a90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec1735592154650e4eb336bca90])) (.tip ([0x2c5ec173559215395118eb336bca90]))) (.fork (.tip
    ([0x2c5ec173358d55395118ec836bca90])) (.tip ([0x2c5ec173558e552f5118eb33720a90])))) (.fork
    (.fork (.tip ([0x2c5ec172f58e55485118eb536cca90])) (.tip ([0x2c5ec173558e55485118eb336bca90])))
    (.fork (.tip ([0x2c5ec172f58cd5395120ec636d4a90])) (.tip
    ([0x2c5ec173558e55335120ec636bca90])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ec172f58cd5395120ec636d4a90])) (.tip ([0x2c5ec173558e55465120eb336bca90]))) (.fork (.tip
    ([0x2c5ec172f59215395118eb336d4a90])) (.tip ([0x2c5ec172f58d553950ccec63720a90])))) (.fork
    (.fork (.tip ([0x2c5ec173558bd5395120eb33718a90])) (.tip ([0x2c5ec173358e554850d4ec636bca90])))
    (.fork (.tip ([0x2c5ec173559215395118eb336bca90])) (.tip
    ([0x2c5ec173558e552f5120ec636cca90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec173959215355118eb336bca90])) (.tip ([0x2c5ec174858d553950bceb33718a90]))) (.fork (.tip
    ([0x2c5ec172f58e55335118ec836d4a90])) (.tip ([0x2c5ec1735592153950bcec636cca90])))) (.fork
    (.fork (.tip ([0x2c5ec172f58e554850d4eb33718a90])) (.tip ([0x2c5ec173958bd5355118ec836cca90])))
    (.fork (.tip ([0x2c5ec172f58e55465120eb536cca90])) (.tip
    ([0x2c5ec172f59195355120eb336e4a90])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x2c5ec1746592153550e4eaf36cca90])) (.tip ([0x2c5ec172f58e55355120ec636cca90]))) (.tip
    ([0x2c5ec1733592153550e4ec636bca90]))) (.fork (.tip ([0x2c5ec172f592153550e4eb33718a90])) (.tip
    ([0x2c5ec172f58e55355120ec636cca90])))) (.fork (.fork (.tip
    ([0x2c5ec173958bd5355118ec836cca90])) (.tip ([0x2c5ec172f58e55355118eb33720a90]))) (.fork (.tip
    ([0x2c5ec173559215395118eaf36cca90])) (.tip ([0x2c5ec172f592153550e4ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec174858e553550bceb33718a90])) (.tip
    ([0x2c5ec173558e55485118eb336bca90]))) (.fork (.tip ([0x2c5ec173358d55395120ec636bca90])) (.tip
    ([0x2c5ec172f58e55355118ec836cca90])))) (.fork (.fork (.tip
    ([0x2c5ec172f58e55465120eb536cca90])) (.tip ([0x2c5ec173558e55335118ec836bca90]))) (.fork (.tip
    ([0x2c5ec1735591952f5120eb936cca90])) (.tip ([0x2c5ec173958cd5355120ec636bca90])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x2c5ec172f59215395118eb336d4a90])) (.tip
    ([0x2c5ec174658e55355120eb336bca90]))) (.fork (.tip ([0x2c5ec172f58d55395120ec636cca90])) (.tip
    ([0x2c5ec172f58e55355120eb33718a90])))) (.fork (.fork (.tip
    ([0x2c5ec1739592153550bceb33718a90])) (.tip ([0x2c5ec1733592153550e4ec636bca90]))) (.fork (.tip
    ([0x2c5ec173559215395118eb336bca90])) (.tip ([0x2c5ec1735591952f5120eb936cca90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec173558cd5395120ec636bca90])) (.tip
    ([0x2c5ec174858d553950bcec636cca90]))) (.fork (.tip ([0x2c5ec174858e553550bcec636cca90])) (.tip
    ([0x2c5ec1735592152f5118eb936cca90])))) (.fork (.fork (.tip
    ([0x2c5ec173558e55485118eaf36cca90])) (.tip ([0x2c5ec173558e552f5118eb33720a90]))) (.fork (.tip
    ([0x2c5ec172f58d55395120eb33718a90])) (.tip ([0x2c5ec172f58e55355120ec636cca90]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2c5ec172f592154650e4eb336d4a90])) (.tip
    ([0x2c5ec172f58d553950ccec63720a90]))) (.tip ([0x2c5ec1746592153550e4eaf36cca90]))) (.fork (.tip
    ([0x2c5ec172f59215395118eb336d4a90])) (.tip ([0x2c5ec172f592153550e4eb33718a90])))) (.fork
    (.fork (.tip ([0x2c5ec173558e554850bceb33718a90])) (.tip ([0x2c5ec172f58e55355120ec636cca90])))
    (.fork (.tip ([0x2c5ec173559195395120eb336bca90])) (.tip
    ([0x2c5ec172f58cd5355120ec636e4a90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec174858d55395118eb336bca90])) (.tip ([0x2c5ec173959215355118eb336bca90]))) (.fork (.tip
    ([0x2c5ec173559215335118eb936bca90])) (.tip ([0x2c5ec173558bd5395118eb33720a90])))) (.fork
    (.fork (.tip ([0x2c5ec1739592153550ccec636bca90])) (.tip ([0x2c5ec173559215395118eaf36cca90])))
    (.fork (.tip ([0x2c5ec172f59195355120eb336e4a90])) (.tip
    ([0x2c5ec1735592153950ccec636bca90])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ec174658e554850d4eb336bca90])) (.tip ([0x2c5ec173559195395120eaf36cca90]))) (.fork (.tip
    ([0x2c5ec173558e552f5120eb33718a90])) (.tip ([0x2c5ec172f58e554850d4ec636cca90])))) (.fork
    (.fork (.tip ([0x2c5ec173558cd5395118ec836bca90])) (.tip ([0x2c5ec173358d55395120ec636bca90])))
    (.fork (.tip ([0x2c5ec174858d553950bceb33718a90])) (.tip
    ([0x2c5ec1735592153950ccec636bca90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec1735592153950bcec636cca90])) (.tip ([0x2c5ec174658e55355120eb336bca90]))) (.fork (.tip
    ([0x2c5ec173359195355120eb936bca90])) (.tip ([0x2c5ec173558e552f5120eb33718a90])))) (.fork
    (.fork (.tip ([0x2c5ec172f58e55485118eb336d4a90])) (.tip ([0x2c5ec173558e552f5118ec836cca90])))
    (.fork (.tip ([0x2c5ec173558e55465120eb336bca90])) (.tip
    ([0x2c5ec173558e552f5120ec636cca90]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x2c5ec174658e554850d4eaf36cca90])) (.tip ([0x2c5ec172f58e55355120ec636cca90])))
    (.tip ([0x2c5ec173558e55485118eb336bca90]))) (.fork (.tip ([0x2c5ec172f58e55485118eb536cca90]))
    (.tip ([0x2c5ec173558cd52f5118ec836e4a90])))) (.fork (.fork (.tip
    ([0x2c5ec173558e55485118eaf36cca90])) (.tip ([0x2c5ec172f58e55355120eb33718a90]))) (.fork (.tip
    ([0x2c5ec173558e55465120eaf36cca90])) (.tip ([0x2c5ec1735592152f50e4ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec173558e55465120eb336bca90])) (.tip
    ([0x2c5ec173559215395118eb336bca90]))) (.fork (.tip ([0x2c5ec1733592153550e4ec636bca90])) (.tip
    ([0x2c5ec172f58e55355120ec636cca90])))) (.fork (.fork (.tip
    ([0x2c5ec173558bd5395118eb33720a90])) (.tip ([0x2c5ec173559215335118eb936bca90]))) (.fork (.tip
    ([0x2c5ec173559195395120eaf36cca90])) (.tip ([0x2c5ec174858d553950ccec636bca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2c5ec1735592153950ccec636bca90])) (.tip
    ([0x2c5ec173558bd53950ccec63720a90]))) (.tip ([0x2c5ec174858e55355118eaf36cca90]))) (.fork (.tip
    ([0x2c5ec173558e552f5118eb33720a90])) (.tip ([0x2c5ec172f58d55395120eb33718a90])))) (.fork
    (.fork (.tip ([0x2c5ec1735592153950bceb33718a90])) (.tip ([0x2c5ec173558e55485118eaf36cca90])))
    (.fork (.tip ([0x2c5ec174858e553550bcec636cca90])) (.tip
    ([0x2c5ec172f58e55355120ec636cca90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec1735592153950ccec636bca90])) (.tip ([0x2c5ec174858e553550bcec636cca90]))) (.fork (.tip
    ([0x2c5ec1739592153550bcec636cca90])) (.tip ([0x2c5ec173558bd5395120ec636cca90])))) (.fork
    (.fork (.tip ([0x2c5ec173558e55465120eaf36cca90])) (.tip ([0x2c5ec173558e552f5118ec836cca90])))
    (.fork (.tip ([0x2c5ec172f58d55395120eb33718a90])) (.tip
    ([0x2c5ec173558e552f5120ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ec173558e55465120eb336bca90])) (.tip ([0x2c5ec172f58e553550ccec63720a90]))) (.tip
    ([0x2c5ec174858e553550ccec636bca90]))) (.fork (.tip ([0x2c5ec173558bd5395120eb33718a90])) (.tip
    ([0x2c5ec172f58e55355118ec836cca90])))) (.fork (.fork (.tip
    ([0x2c5ec1735592153950bceb33718a90])) (.tip ([0x2c5ec173558e552f5120ec636cca90]))) (.fork (.tip
    ([0x2c5ec174858d55395118eb336bca90])) (.tip ([0x2c5ec172f592153950ccec636d4a90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec1746592153950d4eb336bca90])) (.tip
    ([0x2c5ec173558e55485118eb336bca90]))) (.fork (.tip ([0x2c5ec173558e55335120ec636bca90])) (.tip
    ([0x2c5ec173558bd5395118eb33720a90])))) (.fork (.fork (.tip
    ([0x2c5ec173559195395120eb336bca90])) (.tip ([0x2c5ec173558e55485118eaf36cca90]))) (.fork (.tip
    ([0x2c5ec172f59195395120eb336d4a90])) (.tip ([0x2c5ec1735592153950ccec636bca90])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x2c5ec173358e554850d4ec636bca90])) (.tip
    ([0x2c5ec174858d553950bcec636cca90]))) (.fork (.tip ([0x2c5ec173558bd5395118eb33720a90])) (.tip
    ([0x2c5ec172f592153950d4ec636cca90])))) (.fork (.fork (.tip
    ([0x2c5ec172f58cd5395118ec836d4a90])) (.tip ([0x2c5ec173358e55355120ec636bca90]))) (.fork (.tip
    ([0x2c5ec173559215395118eb336bca90])) (.tip ([0x2c5ec173958bd5355120ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec173558cd5395118ec836bca90])) (.tip
    ([0x2c5ec173358e55355120ec636bca90]))) (.fork (.tip ([0x2c5ec172f59215355118eb936cca90])) (.tip
    ([0x2c5ec172f58e55355120ec636cca90])))) (.fork (.fork (.tip
    ([0x2c5ec172f59215395118eb336d4a90])) (.tip ([0x2c5ec172f58cd5355118ec836e4a90]))) (.fork (.tip
    ([0x2c5ec1735592154650e4eb336bca90])) (.tip ([0x2c5ec173558bd5395120ec636cca90])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2c5ec173359215395118eb536bca90])) (.tip
    ([0x2c5ec172f58d55395120ec636cca90]))) (.tip ([0x2c5ec173358e55355120ec636bca90]))) (.fork (.tip
    ([0x2c5ec172f592153950d4eb33718a90])) (.tip ([0x2c5ec172f59215355118eb936cca90])))) (.fork
    (.fork (.tip ([0x2c5ec1739592153550bcec636cca90])) (.tip ([0x2c5ec1735592152f50e4ec636cca90])))
    (.fork (.tip ([0x2c5ec173559215395118eb336bca90])) (.tip
    ([0x2c5ec172f58e55355120ec636cca90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec174658e554850d4eb336bca90])) (.tip ([0x2c5ec174858d55395118eb336bca90]))) (.fork (.tip
    ([0x2c5ec173359215395118eb536bca90])) (.tip ([0x2c5ec172f59215355118eb336e4a90])))) (.fork
    (.fork (.tip ([0x2c5ec1735592152f50e4ec636cca90])) (.tip ([0x2c5ec173559215395118eb336bca90])))
    (.fork (.tip ([0x2c5ec172f59195395120eb336d4a90])) (.tip
    ([0x2c5ec173558cd5395120ec636bca90])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ec172f592153950ccec636d4a90])) (.tip ([0x2c5ec174658d55395120eb336bca90]))) (.fork (.tip
    ([0x2c5ec172f592153950d4eb33718a90])) (.tip ([0x2c5ec172f58e553550ccec63720a90])))) (.fork
    (.fork (.tip ([0x2c5ec1735592153950bceb33718a90])) (.tip ([0x2c5ec1735592153350e4ec636bca90])))
    (.fork (.tip ([0x2c5ec173959215355118eb336bca90])) (.tip
    ([0x2c5ec1735592152f50ccec636e4a90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec173559215395118eb336bca90])) (.tip ([0x2c5ec174858e553550bceb33718a90]))) (.fork (.tip
    ([0x2c5ec172f58e55335120ec636d4a90])) (.tip ([0x2c5ec172f58e55355118ec836cca90])))) (.fork
    (.fork (.tip ([0x2c5ec172f58e554850d4ec636cca90])) (.tip ([0x2c5ec173558e552f5118eb33720a90])))
    (.fork (.tip ([0x2c5ec172f59195395120eb536cca90])) (.tip
    ([0x2c5ec172f58d55395120eb33718a90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ec172f58e55485118eb336d4a90])) (.tip ([0x2c5ec172f58e553550ccec63720a90]))) (.tip
    ([0x2c5ec174658e554850d4eaf36cca90]))) (.fork (.tip ([0x2c5ec172f59215355118eb336e4a90])) (.tip
    ([0x2c5ec172f59215355118eb336e4a90])))) (.fork (.fork (.tip
    ([0x2c5ec174858d553950bceb33718a90])) (.tip ([0x2c5ec173558e55465120eaf36cca90]))) (.fork (.tip
    ([0x2c5ec173559195395120eb336bca90])) (.tip ([0x2c5ec172f592153550ccec636e4a90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec173558e554850bceb33718a90])) (.tip
    ([0x2c5ec1739592153550bcec636cca90]))) (.fork (.tip ([0x2c5ec173358e55355118ec836bca90])) (.tip
    ([0x2c5ec173558e552f5118eb33720a90])))) (.fork (.fork (.tip
    ([0x2c5ec1735592153950ccec636bca90])) (.tip ([0x2c5ec1735592152f5118eb936cca90]))) (.fork (.tip
    ([0x2c5ec172f58e55465120eb336d4a90])) (.tip ([0x2c5ec173558e554850ccec636bca90])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x2c5ec173559215395118eaf36cca90])) (.tip
    ([0x2c5ec173558e55465120eaf36cca90]))) (.fork (.tip ([0x2c5ec172f58d55395120eb33718a90])) (.tip
    ([0x2c5ec172f58d55395120ec636cca90])))) (.fork (.fork (.tip
    ([0x2c5ec173558e55485118eb336bca90])) (.tip ([0x2c5ec174858d553950bcec636cca90]))) (.fork (.tip
    ([0x2c5ec173558bd5395120eb33718a90])) (.tip ([0x2c5ec173558e554850ccec636bca90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec1739592153550bcec636cca90])) (.tip
    ([0x2c5ec172f592153550e4eb33718a90]))) (.fork (.tip ([0x2c5ec173558e55335120ec636bca90])) (.tip
    ([0x2c5ec173558e552f5118eb33720a90])))) (.fork (.fork (.tip
    ([0x2c5ec1735592152f5118eb336e4a90])) (.tip ([0x2c5ec173558e552f5118ec836cca90]))) (.fork (.tip
    ([0x2c5ec173559195395120eb336bca90])) (.tip ([0x2c5ec172f58cd5355120ec636e4a90])))))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ec173358e55465120eb536bca90])) (.tip ([0x2c5ec172f58e55335120ec636d4a90]))) (.tip
    ([0x2c5ec174858e55355118eb336bca90]))) (.fork (.tip ([0x2c5ec172f59215395118eb536cca90])) (.tip
    ([0x2c5ec173558cd52f5118ec836e4a90])))) (.fork (.fork (.tip
    ([0x2c5ec173558e55485118eaf36cca90])) (.tip ([0x2c5ec172f58e554850d4eb33718a90]))) (.fork (.tip
    ([0x2c5ec173558cd5395120ec636bca90])) (.tip ([0x2c5ec172f592153550e4ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec174658e55355120eb336bca90])) (.tip
    ([0x2c5ec173959215355118eb336bca90]))) (.fork (.tip ([0x2c5ec173958bd53550ccec63720a90])) (.tip
    ([0x2c5ec173558e552f5120ec636cca90])))) (.fork (.fork (.tip
    ([0x2c5ec173558bd5395118eb33720a90])) (.tip ([0x2c5ec173558e554850bcec636cca90]))) (.fork (.tip
    ([0x2c5ec172f59195395120eb536cca90])) (.tip ([0x2c5ec173558e554850ccec636bca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2c5ec173959195355120eb336bca90])) (.tip
    ([0x2c5ec173558bd53950ccec63720a90]))) (.tip ([0x2c5ec173959215355118eaf36cca90]))) (.fork (.tip
    ([0x2c5ec172f58e55355118eb33720a90])) (.tip ([0x2c5ec172f58d55395120eb33718a90])))) (.fork
    (.fork (.tip ([0x2c5ec173558bd5395120eb33718a90])) (.tip ([0x2c5ec174858e55355118eaf36cca90])))
    (.fork (.tip ([0x2c5ec174858e553550bcec636cca90])) (.tip
    ([0x2c5ec172f58e554850ccec636d4a90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec1735592153950bceb33718a90])) (.tip ([0x2c5ec173558e554850bcec636cca90]))) (.fork (.tip
    ([0x2c5ec173559215395118eaf36cca90])) (.tip ([0x2c5ec172f58e55355120ec636cca90])))) (.fork
    (.fork (.tip ([0x2c5ec1735592154650e4eaf36cca90])) (.tip ([0x2c5ec173558bd5395118ec836cca90])))
    (.fork (.tip ([0x2c5ec173558e552f5120eb33718a90])) (.tip
    ([0x2c5ec173558bd5395120ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ec1735592154650e4eb336bca90])) (.tip ([0x2c5ec172f58e553550ccec63720a90]))) (.tip
    ([0x2c5ec1739592153550ccec636bca90]))) (.fork (.tip ([0x2c5ec172f58d55395120eb33718a90])) (.tip
    ([0x2c5ec1735592152f5118eb936cca90])))) (.fork (.fork (.tip
    ([0x2c5ec1739592153550bceb33718a90])) (.tip ([0x2c5ec172f58e55355120ec636cca90]))) (.fork (.tip
    ([0x2c5ec173558e55485118eb336bca90])) (.tip ([0x2c5ec172f592153550ccec636e4a90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec1746592153950d4eb336bca90])) (.tip
    ([0x2c5ec174858e55355118eb336bca90]))) (.fork (.tip ([0x2c5ec1735592153350e4ec636bca90])) (.tip
    ([0x2c5ec172f58d55395118eb33720a90])))) (.fork (.fork (.tip
    ([0x2c5ec172f59195395120eb536cca90])) (.tip ([0x2c5ec173558e55485118eb336bca90]))) (.fork (.tip
    ([0x2c5ec172f59195395120eb336d4a90])) (.tip ([0x2c5ec1739592153550ccec636bca90])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x2c5ec1733592153950d4ec636bca90])) (.tip
    ([0x2c5ec174858e553550bcec636cca90]))) (.fork (.tip ([0x2c5ec172f58d55395118eb33720a90])) (.tip
    ([0x2c5ec172f592153550e4ec636cca90])))) (.fork (.fork (.tip
    ([0x2c5ec172f59215395118eb336d4a90])) (.tip ([0x2c5ec173358e55355120ec636bca90]))) (.fork (.tip
    ([0x2c5ec173559215395118eb336bca90])) (.tip ([0x2c5ec173558bd5395120ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec174858e55355118eb336bca90])) (.tip
    ([0x2c5ec173958bd5355120eb33718a90]))) (.fork (.tip ([0x2c5ec172f59215395118eb536cca90])) (.tip
    ([0x2c5ec173558e552f5120ec636cca90])))) (.fork (.fork (.tip
    ([0x2c5ec172f58d55395120eb33718a90])) (.tip ([0x2c5ec173958bd5355118eb33720a90]))) (.fork (.tip
    ([0x2c5ec1746592153550e4eb336bca90])) (.tip ([0x2c5ec172f58d55395120ec636cca90])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2c5ec1735592154650e4eaf36cca90])) (.tip
    ([0x2c5ec173558e552f5120ec636cca90]))) (.tip ([0x2c5ec1735592153350e4ec636bca90]))) (.fork (.tip
    ([0x2c5ec1735592152f50e4eb33718a90])) (.tip ([0x2c5ec172f58d55395120ec636cca90])))) (.fork
    (.fork (.tip ([0x2c5ec1735592153950bcec636cca90])) (.tip ([0x2c5ec172f592153550e4ec636cca90])))
    (.fork (.tip ([0x2c5ec173959215355118eb336bca90])) (.tip
    ([0x2c5ec172f58d55395120ec636cca90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec1746592153950d4eb336bca90])) (.tip ([0x2c5ec174858e55355118eb336bca90]))) (.fork (.tip
    ([0x2c5ec173359215355118eb936bca90])) (.tip ([0x2c5ec172f58d55395118ec836cca90])))) (.fork
    (.fork (.tip ([0x2c5ec172f592153550e4ec636cca90])) (.tip ([0x2c5ec173558e55335118ec836bca90])))
    (.fork (.tip ([0x2c5ec172f58e55355120ec636cca90])) (.tip
    ([0x2c5ec173958cd5355120ec636bca90])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ec172f59195395120eb336d4a90])) (.tip ([0x2c5ec174658d55395120eb336bca90]))) (.fork (.tip
    ([0x2c5ec172f58e55355120eb33718a90])) (.tip ([0x2c5ec173558e552f5120eb33718a90])))) (.fork
    (.fork (.tip ([0x2c5ec1735592153950bceb33718a90])) (.tip ([0x2c5ec1733592153550e4ec636bca90])))
    (.fork (.tip ([0x2c5ec173559195395120eb336bca90])) (.tip
    ([0x2c5ec173558e552f5120ec636cca90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec173958cd5355120ec636bca90])) (.tip ([0x2c5ec174858d553950bcec636cca90]))) (.fork (.tip
    ([0x2c5ec172f592153350e4ec636d4a90])) (.tip ([0x2c5ec173558e552f5118ec836cca90])))) (.fork
    (.fork (.tip ([0x2c5ec172f592153950d4ec636cca90])) (.tip ([0x2c5ec173558bd5395118eb33720a90])))
    (.fork (.tip ([0x2c5ec173558bd5395120eb33718a90])) (.tip
    ([0x2c5ec172f58e55355120eb33718a90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ec172f58e55465120eb336d4a90])) (.tip ([0x2c5ec173558bd53950ccec63720a90]))) (.tip
    ([0x2c5ec1746592153950d4eaf36cca90]))) (.fork (.tip ([0x2c5ec172f58e55485118eb336d4a90])) (.tip
    ([0x2c5ec172f58e55355120eb33718a90])))) (.fork (.fork (.tip
    ([0x2c5ec1735592153950bceb33718a90])) (.tip ([0x2c5ec174658e55355120eaf36cca90]))) (.fork (.tip
    ([0x2c5ec173959195355120eb336bca90])) (.tip ([0x2c5ec172f58d55395120ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec174858e553550bceb33718a90])) (.tip
    ([0x2c5ec173559215395118eb336bca90]))) (.fork (.tip ([0x2c5ec173558e55335118ec836bca90])) (.tip
    ([0x2c5ec172f58e55355118eb33720a90])))) (.fork (.fork (.tip
    ([0x2c5ec173558e554850ccec636bca90])) (.tip ([0x2c5ec173959215355118eaf36cca90]))) (.fork (.tip
    ([0x2c5ec1735591952f5120eb336e4a90])) (.tip ([0x2c5ec173558e554850ccec636bca90])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x2c5ec173559215395118eb336bca90])) (.tip
    ([0x2c5ec174658e55355120eaf36cca90]))) (.fork (.tip ([0x2c5ec172f58d55395120eb33718a90])) (.tip
    ([0x2c5ec172f58e55355120ec636cca90])))) (.fork (.fork (.tip
    ([0x2c5ec173559215395118eb336bca90])) (.tip ([0x2c5ec173358e55355120ec636bca90]))) (.fork (.tip
    ([0x2c5ec1735592153950bceb33718a90])) (.tip ([0x2c5ec1735592153950ccec636bca90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec173558e554850bcec636cca90])) (.tip
    ([0x2c5ec173558e55465120eb336bca90]))) (.fork (.tip ([0x2c5ec173559195335120eb936bca90])) (.tip
    ([0x2c5ec1735592152f5118eb336e4a90])))) (.fork (.fork (.tip
    ([0x2c5ec172f59215355118eb336e4a90])) (.tip ([0x2c5ec172f58e55355118ec836cca90]))) (.fork (.tip
    ([0x2c5ec174658d55395120eb336bca90])) (.tip ([0x2c5ec172f58cd5355120ec636e4a90]))))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2c5ec1746592153950d4eaf36cca90]))
    (.tip ([0x2c5ec172f58e55355120ec636cca90]))) (.tip ([0x2c5ec174858d55395118eb336bca90]))) (.fork
    (.tip ([0x2c5ec172f58e55485118eb536cca90])) (.tip ([0x2c5ec172f592153550e4ec636cca90])))) (.fork
    (.fork (.tip ([0x2c5ec173558bd5395118ec836cca90])) (.tip ([0x2c5ec173558e552f5120eb33718a90])))
    (.fork (.tip ([0x2c5ec173559215395118eaf36cca90])) (.tip
    ([0x2c5ec172f592153950d4ec636cca90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec174658d55395120eb336bca90])) (.tip ([0x2c5ec173559215395118eb336bca90]))) (.fork (.tip
    ([0x2c5ec173358e55355120ec636bca90])) (.tip ([0x2c5ec172f59215355118eb936cca90])))) (.fork
    (.fork (.tip ([0x2c5ec172f592154650e4eb536cca90])) (.tip ([0x2c5ec173559215335118eb936bca90])))
    (.fork (.tip ([0x2c5ec172f59195355120eb936cca90])) (.tip
    ([0x2c5ec174858e553550ccec636bca90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ec173559195395120eaf36cca90])) (.tip ([0x2c5ec173558e552f50ccec63720a90]))) (.tip
    ([0x2c5ec1746592153550e4eb336bca90]))) (.fork (.tip ([0x2c5ec172f58d55395118eb33720a90])) (.tip
    ([0x2c5ec173558bd5395120eb33718a90])))) (.fork (.fork (.tip
    ([0x2c5ec173558e554850bceb33718a90])) (.tip ([0x2c5ec174858d55395118eaf36cca90]))) (.fork (.tip
    ([0x2c5ec1735592153950bcec636cca90])) (.tip ([0x2c5ec173558e552f5120ec636cca90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec173558e554850ccec636bca90])) (.tip
    ([0x2c5ec173558e554850bcec636cca90]))) (.fork (.tip ([0x2c5ec1735592153950bcec636cca90])) (.tip
    ([0x2c5ec173958bd5355120ec636cca90])))) (.fork (.fork (.tip
    ([0x2c5ec173559215395118eaf36cca90])) (.tip ([0x2c5ec1735592152f5118eb336e4a90]))) (.fork (.tip
    ([0x2c5ec172f59195395120eb336d4a90])) (.tip ([0x2c5ec172f59195355120eb936cca90]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2c5ec173558e55485118eb336bca90])) (.tip
    ([0x2c5ec173558e552f50ccec63720a90]))) (.tip ([0x2c5ec174858d553950ccec636bca90]))) (.fork (.tip
    ([0x2c5ec172f59215395118eb336d4a90])) (.tip ([0x2c5ec172f58d55395118ec836cca90])))) (.fork
    (.fork (.tip ([0x2c5ec174858e553550bceb33718a90])) (.tip ([0x2c5ec172f58d55395120ec636cca90])))
    (.fork (.tip ([0x2c5ec173559195395120eb336bca90])) (.tip
    ([0x2c5ec172f592153550ccec636e4a90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec174658d55395120eb336bca90])) (.tip ([0x2c5ec173959195355120eb336bca90]))) (.fork (.tip
    ([0x2c5ec173358d55395120ec636bca90])) (.tip ([0x2c5ec172f58d55395118eb33720a90])))) (.fork
    (.fork (.tip ([0x2c5ec1735592153950ccec636bca90])) (.tip ([0x2c5ec174858e55355118eaf36cca90])))
    (.fork (.tip ([0x2c5ec173559195395120eb336bca90])) (.tip
    ([0x2c5ec1735592153950ccec636bca90])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ec1746592153950d4eb336bca90])) (.tip ([0x2c5ec173959195355120eaf36cca90]))) (.fork (.tip
    ([0x2c5ec172f58e55355120eb33718a90])) (.tip ([0x2c5ec172f58e554850d4ec636cca90])))) (.fork
    (.fork (.tip ([0x2c5ec173558cd5395118ec836bca90])) (.tip ([0x2c5ec173558e55335120ec636bca90])))
    (.fork (.tip ([0x2c5ec1735592153950bceb33718a90])) (.tip
    ([0x2c5ec1739592153550ccec636bca90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec173958cd5355118ec836bca90])) (.tip ([0x2c5ec173359215355118eb936bca90]))) (.fork (.tip
    ([0x2c5ec1735592152f5118eb936cca90])) (.tip ([0x2c5ec1735592152f50e4eb33718a90])))) (.fork
    (.fork (.tip ([0x2c5ec173559215395118eb336bca90])) (.tip ([0x2c5ec172f58e55355118ec836cca90])))
    (.fork (.tip ([0x2c5ec174658e55355120eb336bca90])) (.tip
    ([0x2c5ec172f58e55355120ec636cca90])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x2c5ec173358e55485118eb536bca90])) (.tip ([0x2c5ec172f58d55395120ec636cca90]))) (.tip
    ([0x2c5ec173558e55335120ec636bca90]))) (.fork (.tip ([0x2c5ec172f58e55355120eb33718a90])) (.tip
    ([0x2c5ec172f59215395118eb536cca90])))) (.fork (.fork (.tip
    ([0x2c5ec173558bd5395120ec636cca90])) (.tip ([0x2c5ec172f592153950d4ec636cca90]))) (.fork (.tip
    ([0x2c5ec173559215395118eb336bca90])) (.tip ([0x2c5ec172f59195355120eb336e4a90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec1746592153550e4eb336bca90])) (.tip
    ([0x2c5ec174858d55395118eb336bca90]))) (.fork (.tip ([0x2c5ec173358e55355118ec836bca90])) (.tip
    ([0x2c5ec172f58e55355118eb33720a90])))) (.fork (.fork (.tip
    ([0x2c5ec172f59215395118eb536cca90])) (.tip ([0x2c5ec173559215395118eb336bca90]))) (.fork (.tip
    ([0x2c5ec172f58e55465120eb336d4a90])) (.tip ([0x2c5ec173558cd5395120ec636bca90])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x2c5ec172f58e554850ccec636d4a90])) (.tip
    ([0x2c5ec174658e55355120eb336bca90]))) (.fork (.tip ([0x2c5ec172f58d55395120eb33718a90])) (.tip
    ([0x2c5ec173558e552f50ccec63720a90])))) (.fork (.fork (.tip
    ([0x2c5ec173558e554850bceb33718a90])) (.tip ([0x2c5ec1733592153950d4ec636bca90]))) (.fork (.tip
    ([0x2c5ec173559215395118eb336bca90])) (.tip ([0x2c5ec173558cd52f5120ec636e4a90]))))) (.fork
    (.fork (.fork (.tip ([0x2c5ec173558e55485118eb336bca90])) (.tip
    ([0x2c5ec174858d553950bceb33718a90]))) (.fork (.tip ([0x2c5ec172f59215335118eb936d4a90])) (.tip
    ([0x2c5ec173558e552f5118ec836cca90])))) (.fork (.fork (.tip
    ([0x2c5ec172f592153950d4eb33718a90])) (.tip ([0x2c5ec172f58e55355118ec836cca90]))) (.fork (.tip
    ([0x2c5ec172f58e55465120eb536cca90])) (.tip ([0x2c5ec172f58d55395120eb33718a90]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2c5ec173559215395118eb336bca90])) (.tip
    ([0x2c5ec173558e552f50ccec63720a90]))) (.tip ([0x2c5ec174658e55355120eaf36cca90]))) (.fork (.tip
    ([0x2c5ec1735592152f5118eb336e4a90])) (.tip ([0x2c5ec172f58e55355118eb33720a90])))) (.fork
    (.fork (.tip ([0x2c5ec173558bd5395120eb33718a90])) (.tip ([0x2c5ec174858e55355118eaf36cca90])))
    (.fork (.tip ([0x2c5ec173558e554850bcec636cca90])) (.tip
    ([0x2c5ec1735592152f50ccec636e4a90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec174858d553950bceb33718a90])) (.tip ([0x2c5ec1735592153950bcec636cca90]))) (.fork (.tip
    ([0x2c5ec173559215395118eaf36cca90])) (.tip ([0x2c5ec1735592152f50e4ec636cca90])))) (.fork
    (.fork (.tip ([0x2c5ec1739592153550ccec636bca90])) (.tip ([0x2c5ec173558e552f5118ec836cca90])))
    (.fork (.tip ([0x2c5ec172f59195395120eb336d4a90])) (.tip
    ([0x2c5ec173958bd5355120ec636cca90])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2c5ec174858d55395118eaf36cca90])) (.tip ([0x2c5ec174658e55355120eaf36cca90]))) (.fork (.tip
    ([0x2c5ec173558bd5395120eb33718a90])) (.tip ([0x2c5ec173558bd5395120ec636cca90])))) (.fork
    (.fork (.tip ([0x2c5ec173958bd5355118eb33720a90])) (.tip ([0x2c5ec1735592153950bcec636cca90])))
    (.fork (.tip ([0x2c5ec172f59195335120eb936d4a90])) (.tip
    ([0x2c5ec174858e553550ccec636bca90]))))) (.fork (.fork (.fork (.tip
    ([0x2c5ec173559215395118eaf36cca90])) (.tip ([0x2c5ec172f592153950d4eb33718a90]))) (.fork (.tip
    ([0x2c5ec173559195395120eaf36cca90])) (.tip ([0x2c5ec173558bd5395118eb33720a90])))) (.fork
    (.fork (.tip ([0x2c5ec172f58d55395118eb33720a90])) (.tip ([0x2c5ec172f58d55395118ec836cca90])))
    (.fork (.tip ([0x2c5ec173959215355118eb336bca90])) (.tip
    ([0x2c5ec173558cd52f5120ec636e4a90])))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x335d2154650e4eb536c0a8c])) (.tip ([0x355d2153050e4eb33718a8c]))) (.tip
    ([0x355d2153950c0eb33718a8c]))) (.fork (.tip ([0x355d2153950ccec636c0a8c])) (.tip
    ([0x305ce55355120ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x485ce55355118eb336c0a8c])) (.tip
    ([0x305ce554850ccec636d4a8c]))) (.tip ([0x465cd55395120eb336c0a8c]))) (.fork (.tip
    ([0x305d215335118eb936d4a8c])) (.tip ([0x305ce55355118ec836cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x465ce55355120eb336c0a8c])) (.tip ([0x355cc15395120ec636cca8c]))) (.tip
    ([0x355d2154650e4eb336c0a8c]))) (.fork (.tip ([0x305ce55355118eb33720a8c])) (.tip
    ([0x305d215335118eb936d4a8c])))) (.fork (.fork (.fork (.tip ([0x305cd55395120eb33718a8c])) (.tip
    ([0x355cc153950ccec63720a8c]))) (.tip ([0x395d2153550c0ec636cca8c]))) (.fork (.tip
    ([0x355d215395118eb336c0a8c])) (.tip ([0x305d2153950d4ec636cca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x355d215395118eb336c0a8c])) (.tip ([0x305d2153550ccec636e4a8c]))) (.tip
    ([0x305d195395120eb336d4a8c]))) (.fork (.tip ([0x355d215395118eb336c0a8c])) (.tip
    ([0x335d2153950d4ec636c0a8c])))) (.fork (.fork (.fork (.tip ([0x395cc15355118ec836cca8c])) (.tip
    ([0x305ce55355120ec636cca8c]))) (.tip ([0x355d215395118eb336c0a8c]))) (.fork (.tip
    ([0x335d195355120eb936c0a8c])) (.tip ([0x305d215395118eb536cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305ce554850d4eb33718a8c])) (.tip ([0x395ccd5355120ec636c0a8c]))) (.tip
    ([0x335ce55355120ec636c0a8c]))) (.fork (.tip ([0x355cc15395120eb33718a8c])) (.tip
    ([0x305d215355118eb936cca8c])))) (.fork (.fork (.tip ([0x305ce55485118eb336d4a8c])) (.tip
    ([0x465ce55355120eb336c0a8c]))) (.fork (.tip ([0x355ce554850c0ec636cca8c])) (.tip
    ([0x355d2153050e4ec636cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x335ce55485118eb536c0a8c])) (.tip ([0x305d2153950d4ec636cca8c]))) (.tip
    ([0x355d195395120eb036cca8c]))) (.fork (.tip ([0x355d215395118eb036cca8c])) (.tip
    ([0x355ce55485118eb036cca8c])))) (.fork (.fork (.fork (.tip ([0x355d215395118eb036cca8c])) (.tip
    ([0x305d195355120eb936cca8c]))) (.tip ([0x305d195395120eb536cca8c]))) (.fork (.tip
    ([0x305d215395118eb536cca8c])) (.tip ([0x355cc15395118ec836cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x355d2154650e4eb336c0a8c])) (.tip ([0x305ce554850ccec636d4a8c]))) (.tip
    ([0x355d215395118eb336c0a8c]))) (.fork (.tip ([0x305cd55395120eb33718a8c])) (.tip
    ([0x355ce55485118eb336c0a8c])))) (.fork (.fork (.fork (.tip ([0x355ce554850c0eb33718a8c])) (.tip
    ([0x355ce553050ccec63720a8c]))) (.tip ([0x485cd553950c0ec636cca8c]))) (.fork (.tip
    ([0x355d195395120eb336c0a8c])) (.tip ([0x305ce55355120ec636cca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x335d2153950d4ec636c0a8c])) (.tip ([0x355ce55305120ec636cca8c]))) (.tip
    ([0x305cd55395120eb33718a8c]))) (.fork (.tip ([0x305d2153950d4eb33718a8c])) (.tip
    ([0x485cd553950c0ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x305d2153950d4eb33718a8c])) (.tip
    ([0x305ce55355120ec636cca8c]))) (.tip ([0x355d215395118eb336c0a8c]))) (.fork (.tip
    ([0x305ccd5395120ec636d4a8c])) (.tip ([0x305cd55395120eb33718a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x355ccd5395120ec636c0a8c])) (.tip ([0x395d2153550ccec636c0a8c]))) (.tip
    ([0x465ce554850d4eb036cca8c]))) (.fork (.tip ([0x335ce55355118ec836c0a8c])) (.tip
    ([0x355d215305118eb336e4a8c])))) (.fork (.fork (.tip ([0x305ce55465120eb536cca8c])) (.tip
    ([0x355ce55305120eb33718a8c]))) (.fork (.tip ([0x395d215355118eb336c0a8c])) (.tip
    ([0x305d215355118eb936cca8c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x465d2153550e4eb036cca8c])) (.tip ([0x355cc15395118eb33720a8c]))) (.tip
    ([0x355cc15395120eb33718a8c]))) (.fork (.tip ([0x395d2153550ccec636c0a8c])) (.tip
    ([0x305ce55355120ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x305ccd5355118ec836e4a8c])) (.tip
    ([0x305cd55395120ec636cca8c]))) (.tip ([0x485ce553550c0ec636cca8c]))) (.fork (.tip
    ([0x355d215395118eb036cca8c])) (.tip ([0x355ce55305118ec836cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x485ce553550c0eb33718a8c])) (.tip ([0x355d2153950ccec636c0a8c]))) (.tip
    ([0x465cd55395120eb336c0a8c]))) (.fork (.tip ([0x305cd55395120ec636cca8c])) (.tip
    ([0x355d215395118eb336c0a8c])))) (.fork (.fork (.fork (.tip ([0x355ce554850c0eb33718a8c])) (.tip
    ([0x395cc153550ccec63720a8c]))) (.tip ([0x355ce554850c0ec636cca8c]))) (.fork (.tip
    ([0x485ce55355118eb336c0a8c])) (.tip ([0x355cc15395120ec636cca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x355d195395120eb036cca8c])) (.tip ([0x355d2153050ccec636e4a8c]))) (.tip
    ([0x305d195395120eb336d4a8c]))) (.fork (.tip ([0x305ce55485118eb536cca8c])) (.tip
    ([0x355ce55335120ec636c0a8c])))) (.fork (.fork (.fork (.tip ([0x395cc15355120ec636cca8c])) (.tip
    ([0x305ccd5395120ec636d4a8c]))) (.tip ([0x485ce55355118eb336c0a8c]))) (.fork (.tip
    ([0x355d195395120eb036cca8c])) (.tip ([0x305cd55395118ec836cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d2153950d4eb33718a8c])) (.tip ([0x355ccd5395120ec636c0a8c]))) (.tip
    ([0x485ce553550ccec636c0a8c]))) (.fork (.tip ([0x335ce55355120ec636c0a8c])) (.tip
    ([0x355cc15395118ec836cca8c])))) (.fork (.fork (.tip ([0x305cd55395118eb33720a8c])) (.tip
    ([0x305d2153950d4eb33718a8c]))) (.fork (.tip ([0x355d2153950c0ec636cca8c])) (.tip
    ([0x305ce55355120ec636cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355ce55485118eb336c0a8c])) (.tip ([0x305d195355120eb336e4a8c]))) (.tip
    ([0x305ce55355120ec636cca8c]))) (.fork (.tip ([0x305d2153950d4eb33718a8c])) (.tip
    ([0x335d2153550e4ec636c0a8c])))) (.fork (.fork (.fork (.tip ([0x305ce55485118eb536cca8c])) (.tip
    ([0x305cd55395120eb33718a8c]))) (.tip ([0x465ce55355120eb036cca8c]))) (.fork (.tip
    ([0x485ce553550c0ec636cca8c])) (.tip ([0x305d2153550e4ec636cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x465cd55395120eb336c0a8c])) (.tip ([0x305ce554850ccec636d4a8c]))) (.tip
    ([0x485cd55395118eb336c0a8c]))) (.fork (.tip ([0x355ce55305120eb33718a8c])) (.tip
    ([0x485ce55355118eb036cca8c])))) (.fork (.fork (.tip ([0x305ccd5395118ec836d4a8c])) (.tip
    ([0x485cd553950c0eb33718a8c]))) (.fork (.tip ([0x395d195355120eb336c0a8c])) (.tip
    ([0x355cc15395118eb33720a8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355d215395118eb336c0a8c])) (.tip ([0x305ce55355120ec636cca8c]))) (.tip
    ([0x355cc15395120eb33718a8c]))) (.fork (.tip ([0x305cd55395120eb33718a8c])) (.tip
    ([0x355ce554850c0ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x305ce554850d4eb33718a8c])) (.tip
    ([0x305ce553550ccec63720a8c]))) (.tip ([0x395d195355120eb336c0a8c]))) (.fork (.tip
    ([0x355d215395118eb036cca8c])) (.tip ([0x355ce55305120eb33718a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d215395118eb336d4a8c])) (.tip ([0x355d2153950ccec636c0a8c]))) (.tip
    ([0x485ce55355118eb036cca8c]))) (.fork (.tip ([0x355ce55335120ec636c0a8c])) (.tip
    ([0x355cc15395118eb33720a8c])))) (.fork (.fork (.tip ([0x305d215395118eb536cca8c])) (.tip
    ([0x355d2153050e4ec636cca8c]))) (.fork (.tip ([0x305d215395118eb336d4a8c])) (.tip
    ([0x355ce55305118ec836cca8c]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x465ce554850d4eb036cca8c])) (.tip ([0x355d215305118eb336e4a8c]))) (.tip
    ([0x355d2153950c0eb33718a8c]))) (.fork (.tip ([0x355ce554850ccec636c0a8c])) (.tip
    ([0x305ce55355120ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x305ccd5395118ec836d4a8c])) (.tip
    ([0x305ce55355120ec636cca8c]))) (.tip ([0x355ce55465120eb336c0a8c]))) (.fork (.tip
    ([0x305ce55335118ec836d4a8c])) (.tip ([0x395cc15355118eb33720a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305ce55465120eb336d4a8c])) (.tip ([0x395cc15355120ec636cca8c]))) (.tip
    ([0x305ce55355120eb33718a8c]))) (.fork (.tip ([0x305ce55355118eb33720a8c])) (.tip
    ([0x355ce55335118ec836c0a8c])))) (.fork (.fork (.fork (.tip ([0x355cc15395120eb33718a8c])) (.tip
    ([0x305ce553550ccec63720a8c]))) (.tip ([0x305d2153950d4ec636cca8c]))) (.fork (.tip
    ([0x355d215395118eb336c0a8c])) (.tip ([0x305ce554850d4ec636cca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x395d195355120eb336c0a8c])) (.tip ([0x305cd55395120ec636cca8c]))) (.tip
    ([0x355d195305120eb336e4a8c]))) (.fork (.tip ([0x355d215305118eb336e4a8c])) (.tip
    ([0x335ce55355120ec636c0a8c])))) (.fork (.fork (.fork (.tip ([0x395d2153550c0ec636cca8c])) (.tip
    ([0x305ccd5355120ec636e4a8c]))) (.tip ([0x355ce55485118eb336c0a8c]))) (.fork (.tip
    ([0x355ce55335120ec636c0a8c])) (.tip ([0x355d215305118eb936cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x485cd553950c0eb33718a8c])) (.tip ([0x395ccd5355120ec636c0a8c]))) (.tip
    ([0x335d2153950d4ec636c0a8c]))) (.fork (.tip ([0x395cc153550ccec63720a8c])) (.tip
    ([0x305ce55355118ec836cca8c])))) (.fork (.fork (.tip ([0x355cc15395118eb33720a8c])) (.tip
    ([0x305ce55465120eb336d4a8c]))) (.fork (.tip ([0x485ce553550c0ec636cca8c])) (.tip
    ([0x355ce55305120ec636cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355d2154650e4eb336c0a8c])) (.tip ([0x305cd55395120ec636cca8c]))) (.tip
    ([0x355d195305120eb936cca8c]))) (.fork (.tip ([0x305d2153950d4ec636cca8c])) (.tip
    ([0x355ce55485118eb036cca8c])))) (.fork (.fork (.fork (.tip ([0x395d215355118eb036cca8c])) (.tip
    ([0x305ce55355120eb33718a8c]))) (.tip ([0x355ce55465120eb036cca8c]))) (.fork (.tip
    ([0x355d2153950c0ec636cca8c])) (.tip ([0x355ccd5305118ec836e4a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x465d2153950d4eb336c0a8c])) (.tip ([0x485ce553550ccec636c0a8c]))) (.tip
    ([0x305ce55355118eb33720a8c]))) (.fork (.tip ([0x355cc15395118eb33720a8c])) (.tip
    ([0x355ce55485118eb036cca8c])))) (.fork (.fork (.tip ([0x355ccd5395118ec836c0a8c])) (.tip
    ([0x485ce553550c0eb33718a8c]))) (.fork (.tip ([0x355d195395120eb336c0a8c])) (.tip
    ([0x305ce55355118eb33720a8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x465d2153950d4eb336c0a8c])) (.tip ([0x305d195355120eb936cca8c]))) (.tip
    ([0x305d195395120eb336d4a8c]))) (.fork (.tip ([0x355ce55305120eb33718a8c])) (.tip
    ([0x305d2153950d4ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x305ce55355120eb33718a8c])) (.tip
    ([0x305cd55395120ec636cca8c]))) (.tip ([0x305ce55355118eb33720a8c]))) (.fork (.tip
    ([0x305ce55465120eb536cca8c])) (.tip ([0x355cc15395120eb33718a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x395ccd5355120ec636c0a8c])) (.tip ([0x305d2153950ccec636d4a8c]))) (.tip
    ([0x465cd55395120eb036cca8c]))) (.fork (.tip ([0x355d2153350e4ec636c0a8c])) (.tip
    ([0x355ce55305118eb33720a8c])))) (.fork (.fork (.tip ([0x355d2153050e4ec636cca8c])) (.tip
    ([0x305ce55355118eb33720a8c]))) (.fork (.tip ([0x355d215395118eb336c0a8c])) (.tip
    ([0x305ce55355118ec836cca8c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305d2154650e4eb536cca8c])) (.tip ([0x305d2153550e4ec636cca8c]))) (.tip
    ([0x305d195335120eb936d4a8c]))) (.fork (.tip ([0x355d2154650e4eb036cca8c])) (.tip
    ([0x355ce55465120eb036cca8c])))) (.fork (.fork (.fork (.tip ([0x355ce554850c0ec636cca8c])) (.tip
    ([0x305cd55395120ec636cca8c]))) (.tip ([0x395d195355120eb036cca8c]))) (.fork (.tip
    ([0x395d215355118eb036cca8c])) (.tip ([0x355ce55305118ec836cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x465ce554850d4eb336c0a8c])) (.tip ([0x355d2153950ccec636c0a8c]))) (.tip
    ([0x305d195395120eb336d4a8c]))) (.fork (.tip ([0x305ce55355120eb33718a8c])) (.tip
    ([0x305d215395118eb336d4a8c])))) (.fork (.fork (.fork (.tip ([0x355d2153950c0eb33718a8c])) (.tip
    ([0x355cc153950ccec63720a8c]))) (.tip ([0x355ce554850c0ec636cca8c]))) (.fork (.tip
    ([0x305ce55485118eb336d4a8c])) (.tip ([0x305ce55355120ec636cca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x305d195395120eb336d4a8c])) (.tip ([0x305d2153950ccec636d4a8c]))) (.tip
    ([0x355ce55305120eb33718a8c]))) (.fork (.tip ([0x355d2153050e4eb33718a8c])) (.tip
    ([0x335cd55395120ec636c0a8c])))) (.fork (.fork (.fork (.tip ([0x395d2153550c0eb33718a8c])) (.tip
    ([0x305ce55335120ec636d4a8c]))) (.tip ([0x305cd55395118eb33720a8c]))) (.fork (.tip
    ([0x395d195355120eb036cca8c])) (.tip ([0x305d215355118eb336e4a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d2153950ccec636d4a8c])) (.tip ([0x355ccd5395120ec636c0a8c]))) (.tip
    ([0x465d2153550e4eb036cca8c]))) (.fork (.tip ([0x335d215355118eb936c0a8c])) (.tip
    ([0x355ce55305118ec836cca8c])))) (.fork (.fork (.tip ([0x305cd55395118eb33720a8c])) (.tip
    ([0x305ce554850d4eb33718a8c]))) (.fork (.tip ([0x305d215395118eb336d4a8c])) (.tip
    ([0x395cc15355120ec636cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305ce55465120eb336d4a8c])) (.tip ([0x305d2153550ccec636e4a8c]))) (.tip
    ([0x305ce55465120eb336d4a8c]))) (.fork (.tip ([0x305cd55395120eb33718a8c])) (.tip
    ([0x355d2153350e4ec636c0a8c])))) (.fork (.fork (.fork (.tip ([0x355cc15395118ec836cca8c])) (.tip
    ([0x305cd55395120ec636cca8c]))) (.tip ([0x395d215355118eb336c0a8c]))) (.fork (.tip
    ([0x355d215305118eb936cca8c])) (.tip ([0x305cd55395120ec636cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x485ce553550c0eb33718a8c])) (.tip ([0x485ce553550ccec636c0a8c]))) (.tip
    ([0x335d2153550e4ec636c0a8c]))) (.fork (.tip ([0x305cd55395120eb33718a8c])) (.tip
    ([0x395d215355118eb036cca8c])))) (.fork (.fork (.tip ([0x305d215395118eb336d4a8c])) (.tip
    ([0x335ce55355120ec636c0a8c]))) (.fork (.tip ([0x355d195395120eb336c0a8c])) (.tip
    ([0x355cc15395118eb33720a8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x485cd55395118eb036cca8c])) (.tip ([0x355ccd5305120ec636e4a8c]))) (.tip
    ([0x305ce55465120eb536cca8c]))) (.fork (.tip ([0x305d215395118eb336d4a8c])) (.tip
    ([0x355d215335118eb936c0a8c])))) (.fork (.fork (.fork (.tip ([0x485cd553950c0eb33718a8c])) (.tip
    ([0x355ce553050ccec63720a8c]))) (.tip ([0x395d215355118eb336c0a8c]))) (.fork (.tip
    ([0x395d215355118eb336c0a8c])) (.tip ([0x355ce553050ccec63720a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305ce55485118eb336d4a8c])) (.tip ([0x355ce554850ccec636c0a8c]))) (.tip
    ([0x465ce55355120eb336c0a8c]))) (.fork (.tip ([0x335cd55395120ec636c0a8c])) (.tip
    ([0x355ce55305118eb33720a8c])))) (.fork (.fork (.tip ([0x305d195395120eb536cca8c])) (.tip
    ([0x305d2153950d4ec636cca8c]))) (.fork (.tip ([0x355d215395118eb336c0a8c])) (.tip
    ([0x355ce55305120ec636cca8c])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x335ce55465120eb536c0a8c])) (.tip ([0x355ce55305120eb33718a8c]))) (.tip
    ([0x485cd553950c0eb33718a8c]))) (.fork (.tip ([0x395d2153550ccec636c0a8c])) (.tip
    ([0x355ce55305120ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x355ccd5395118ec836c0a8c])) (.tip
    ([0x395cc15355120ec636cca8c]))) (.tip ([0x465ce55355120eb336c0a8c]))) (.fork (.tip
    ([0x355ce55335118ec836c0a8c])) (.tip ([0x395cc15355118ec836cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x355ce55465120eb336c0a8c])) (.tip ([0x305cd55395120ec636cca8c]))) (.tip
    ([0x465ce55355120eb336c0a8c]))) (.fork (.tip ([0x355ce55305118eb33720a8c])) (.tip
    ([0x355ce55335118ec836c0a8c])))) (.fork (.fork (.fork (.tip ([0x395cc15355120eb33718a8c])) (.tip
    ([0x305cd553950ccec63720a8c]))) (.tip ([0x355d2153950c0ec636cca8c]))) (.fork (.tip
    ([0x305d215395118eb336d4a8c])) (.tip ([0x305ce554850d4ec636cca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x355d195395120eb336c0a8c])) (.tip ([0x305ccd5355120ec636e4a8c]))) (.tip
    ([0x355d195395120eb336c0a8c]))) (.fork (.tip ([0x305d215355118eb336e4a8c])) (.tip
    ([0x335ce554850d4ec636c0a8c])))) (.fork (.fork (.fork (.tip ([0x355d2153950c0ec636cca8c])) (.tip
    ([0x355ce55305120ec636cca8c]))) (.tip ([0x305d215395118eb336d4a8c]))) (.fork (.tip
    ([0x355d195335120eb936c0a8c])) (.tip ([0x305d215355118eb936cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x485cd553950c0eb33718a8c])) (.tip ([0x305ccd5355120ec636e4a8c]))) (.tip
    ([0x355ce55335120ec636c0a8c]))) (.fork (.tip ([0x355cc153950ccec63720a8c])) (.tip
    ([0x355ce55305118ec836cca8c])))) (.fork (.fork (.tip ([0x395cc15355118eb33720a8c])) (.tip
    ([0x355ce55465120eb336c0a8c]))) (.fork (.tip ([0x485ce553550c0ec636cca8c])) (.tip
    ([0x305d2153550e4ec636cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x335d195395120eb536c0a8c])) (.tip ([0x305d2153550e4ec636cca8c]))) (.tip
    ([0x305d195355120eb936cca8c]))) (.fork (.tip ([0x355ce55485118eb036cca8c])) (.tip
    ([0x485ce55355118eb036cca8c])))) (.fork (.fork (.fork (.tip ([0x305d215395118eb536cca8c])) (.tip
    ([0x305ce55355120ec636cca8c]))) (.tip ([0x465ce55355120eb036cca8c]))) (.fork (.tip
    ([0x395d2153550c0ec636cca8c])) (.tip ([0x355ccd5305118ec836e4a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d2154650e4eb336d4a8c])) (.tip ([0x485ce553550ccec636c0a8c]))) (.tip
    ([0x485ce55355118eb336c0a8c]))) (.fork (.tip ([0x305cd55395118eb33720a8c])) (.tip
    ([0x305ce55485118eb336d4a8c])))) (.fork (.fork (.fork (.tip ([0x355cc15395120eb33718a8c])) (.tip
    ([0x305ce553550ccec63720a8c]))) (.tip ([0x485cd553950c0ec636cca8c]))) (.fork (.tip
    ([0x305d195395120eb336d4a8c])) (.tip ([0x305d215355118eb336e4a8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x335ce554850d4ec636c0a8c])) (.tip ([0x355d195305120eb936cca8c]))) (.tip
    ([0x305d195395120eb336d4a8c]))) (.fork (.tip ([0x305ce55355120eb33718a8c])) (.tip
    ([0x355d2153950c0ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x485ce553550c0eb33718a8c])) (.tip
    ([0x355ce55305120ec636cca8c]))) (.tip ([0x485ce55355118eb336c0a8c]))) (.fork (.tip
    ([0x355ce55465120eb036cca8c])) (.tip ([0x305cd55395120eb33718a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305ccd5395120ec636d4a8c])) (.tip ([0x355d2153950ccec636c0a8c]))) (.tip
    ([0x465ce55355120eb036cca8c]))) (.fork (.tip ([0x335cd55395118ec836c0a8c])) (.tip
    ([0x305d215355118eb336e4a8c])))) (.fork (.fork (.tip ([0x305d2153550e4ec636cca8c])) (.tip
    ([0x305ce55355120eb33718a8c]))) (.fork (.tip ([0x305d215355118eb336e4a8c])) (.tip
    ([0x355ce55305118ec836cca8c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355d2154650e4eb036cca8c])) (.tip ([0x305d195355120eb936cca8c]))) (.tip
    ([0x305d195335120eb936d4a8c]))) (.fork (.tip ([0x355ccd5395120ec636c0a8c])) (.tip
    ([0x465ce55355120eb036cca8c])))) (.fork (.fork (.fork (.tip ([0x355d2153950c0ec636cca8c])) (.tip
    ([0x355cc15395120ec636cca8c]))) (.tip ([0x485cd553950c0ec636cca8c]))) (.fork (.tip
    ([0x305d215395118eb536cca8c])) (.tip ([0x305ce55355118ec836cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x465d2153950d4eb336c0a8c])) (.tip ([0x305d2153950ccec636d4a8c]))) (.tip
    ([0x355d195395120eb336c0a8c]))) (.fork (.tip ([0x305ce55355120eb33718a8c])) (.tip
    ([0x355d215395118eb336c0a8c])))) (.fork (.fork (.fork (.tip ([0x395d2153550c0eb33718a8c])) (.tip
    ([0x355cc153950ccec63720a8c]))) (.tip ([0x485ce553550c0ec636cca8c]))) (.fork (.tip
    ([0x355ce55485118eb336c0a8c])) (.tip ([0x305cd55395120ec636cca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x305d215395118eb336d4a8c])) (.tip ([0x305d2153550ccec636e4a8c]))) (.tip
    ([0x305d195395120eb336d4a8c]))) (.fork (.tip ([0x305d2153550e4eb33718a8c])) (.tip
    ([0x305ce55335120ec636d4a8c])))) (.fork (.fork (.fork (.tip ([0x305ce55355120ec636cca8c])) (.tip
    ([0x305ccd5395120ec636d4a8c]))) (.tip ([0x485cd55395118eb336c0a8c]))) (.fork (.tip
    ([0x305d195395120eb536cca8c])) (.tip ([0x305d2153550e4eb33718a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x355d2153950ccec636c0a8c])) (.tip ([0x305ccd5395120ec636d4a8c]))) (.tip
    ([0x485cd553950ccec636c0a8c]))) (.fork (.tip ([0x335cd55395120ec636c0a8c])) (.tip
    ([0x305cd55395118ec836cca8c])))) (.fork (.fork (.tip ([0x355cc15395118eb33720a8c])) (.tip
    ([0x305d2153950d4eb33718a8c]))) (.fork (.tip ([0x355d215395118eb336c0a8c])) (.tip
    ([0x355cc15395120ec636cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305d2154650e4eb336d4a8c])) (.tip ([0x355d195305120eb336e4a8c]))) (.tip
    ([0x305d195395120eb336d4a8c]))) (.fork (.tip ([0x305ce554850d4eb33718a8c])) (.tip
    ([0x335d2153550e4ec636c0a8c])))) (.fork (.fork (.fork (.tip ([0x355ce55485118eb036cca8c])) (.tip
    ([0x305d195355120eb336e4a8c]))) (.tip ([0x465cd55395120eb036cca8c]))) (.fork (.tip
    ([0x305d215355118eb936cca8c])) (.tip ([0x305ce55355120ec636cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x485cd55395118eb336c0a8c])) (.tip ([0x485cd553950ccec636c0a8c]))) (.tip
    ([0x305cd55395118eb33720a8c]))) (.fork (.tip ([0x305cd55395120eb33718a8c])) (.tip
    ([0x355d215395118eb036cca8c])))) (.fork (.fork (.tip ([0x355d215395118eb336c0a8c])) (.tip
    ([0x395cc15355120eb33718a8c]))) (.fork (.tip ([0x305d195355120eb336e4a8c])) (.tip
    ([0x305cd55395118eb33720a8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355d215395118eb036cca8c])) (.tip ([0x355d2153050ccec636e4a8c]))) (.tip
    ([0x305d195395120eb536cca8c]))) (.fork (.tip ([0x355cc15395120eb33718a8c])) (.tip
    ([0x305ce554850d4ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x355d2153950c0eb33718a8c])) (.tip
    ([0x305ce553550ccec63720a8c]))) (.tip ([0x305d195355120eb336e4a8c]))) (.fork (.tip
    ([0x305d215395118eb536cca8c])) (.tip ([0x305ce553550ccec63720a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x355ce55485118eb336c0a8c])) (.tip ([0x305d2153950ccec636d4a8c]))) (.tip
    ([0x465d2153550e4eb336c0a8c]))) (.fork (.tip ([0x305ce55335120ec636d4a8c])) (.tip
    ([0x305cd55395118eb33720a8c])))) (.fork (.fork (.tip ([0x305ce55485118eb536cca8c])) (.tip
    ([0x305d2153550e4ec636cca8c]))) (.fork (.tip ([0x355d215395118eb336c0a8c])) (.tip
    ([0x355d2153950c0ec636cca8c]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x465d2153950d4eb036cca8c])) (.tip ([0x355ce55305118eb33720a8c]))) (.tip
    ([0x305d2153950d4eb33718a8c]))) (.fork (.tip ([0x355d2153950ccec636c0a8c])) (.tip
    ([0x305cd55395120ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x395ccd5355118ec836c0a8c])) (.tip
    ([0x355cc15395120ec636cca8c]))) (.tip ([0x305ce55465120eb336d4a8c]))) (.fork (.tip
    ([0x335ce55355118ec836c0a8c])) (.tip ([0x305ce55355118ec836cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x465cd55395120eb336c0a8c])) (.tip ([0x395d2153550ccec636c0a8c]))) (.tip
    ([0x355ce55465120eb336c0a8c]))) (.fork (.tip ([0x305cd55395118eb33720a8c])) (.tip
    ([0x305ce55335118ec836d4a8c])))) (.fork (.fork (.fork (.tip ([0x355d2153950c0eb33718a8c])) (.tip
    ([0x355ce553050ccec63720a8c]))) (.tip ([0x355d2153950c0ec636cca8c]))) (.fork (.tip
    ([0x305d215395118eb336d4a8c])) (.tip ([0x305cd55395120ec636cca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x355d2153950ccec636c0a8c])) (.tip ([0x305d2153550ccec636e4a8c]))) (.tip
    ([0x305ce55465120eb336d4a8c]))) (.fork (.tip ([0x305d2153950d4ec636cca8c])) (.tip
    ([0x335ce55355120ec636c0a8c])))) (.fork (.fork (.fork (.tip ([0x355cc15395120ec636cca8c])) (.tip
    ([0x355ccd5305120ec636e4a8c]))) (.tip ([0x305ce55485118eb336d4a8c]))) (.fork (.tip
    ([0x305ce55335120ec636d4a8c])) (.tip ([0x305ce55355118ec836cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x355d2153950c0eb33718a8c])) (.tip ([0x305ccd5355120ec636e4a8c]))) (.tip
    ([0x395d2153550ccec636c0a8c]))) (.fork (.tip ([0x335d2153550e4ec636c0a8c])) (.tip
    ([0x355cc15395118ec836cca8c])))) (.fork (.fork (.tip ([0x355cc15395118eb33720a8c])) (.tip
    ([0x305d2153550e4eb33718a8c]))) (.fork (.tip ([0x305ce55355120ec636cca8c])) (.tip
    ([0x305ce55355120ec636cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x355ce55465120eb336c0a8c])) (.tip ([0x305ce55355120ec636cca8c]))) (.tip
    ([0x305ce55355120ec636cca8c]))) (.fork (.tip ([0x305ce554850d4ec636cca8c])) (.tip
    ([0x485cd55395118eb036cca8c])))) (.fork (.fork (.fork (.tip ([0x355ce55485118eb036cca8c])) (.tip
    ([0x305cd55395120eb33718a8c]))) (.tip ([0x305ce55465120eb536cca8c]))) (.fork (.tip
    ([0x305d2153950d4ec636cca8c])) (.tip ([0x305ccd5355118ec836e4a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x465d2153950d4eb336c0a8c])) (.tip ([0x355ce554850ccec636c0a8c]))) (.tip
    ([0x355ce55485118eb336c0a8c]))) (.fork (.tip ([0x305ce55355120eb33718a8c])) (.tip
    ([0x305ce55485118eb536cca8c])))) (.fork (.fork (.tip ([0x355ccd5395118ec836c0a8c])) (.tip
    ([0x485cd553950c0eb33718a8c]))) (.fork (.tip ([0x305d195395120eb336d4a8c])) (.tip
    ([0x355ce55305118eb33720a8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x465ce554850d4eb336c0a8c])) (.tip ([0x355ce55305120ec636cca8c]))) (.tip
    ([0x305cd55395120eb33718a8c]))) (.fork (.tip ([0x305ce55355120eb33718a8c])) (.tip
    ([0x485ce553550c0ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x355ce554850c0eb33718a8c])) (.tip
    ([0x355cc15395120ec636cca8c]))) (.tip ([0x355ce55485118eb336c0a8c]))) (.fork (.tip
    ([0x355d215395118eb036cca8c])) (.tip ([0x305ce55355120eb33718a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x355d215395118eb336c0a8c])) (.tip ([0x355d2153950ccec636c0a8c]))) (.tip
    ([0x395d215355118eb036cca8c]))) (.fork (.tip ([0x305d2153350e4ec636d4a8c])) (.tip
    ([0x305ce55355118eb33720a8c])))) (.fork (.fork (.tip ([0x305d2153550e4ec636cca8c])) (.tip
    ([0x305d2153550e4ec636cca8c]))) (.fork (.tip ([0x355d215395118eb336c0a8c])) (.tip
    ([0x305ce55355118ec836cca8c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x335d215395118eb536c0a8c])) (.tip ([0x355d2153050e4ec636cca8c]))) (.tip
    ([0x305ce55335120ec636d4a8c]))) (.fork (.tip ([0x355ce55465120eb036cca8c])) (.tip
    ([0x485ce55355118eb036cca8c])))) (.fork (.fork (.fork (.tip ([0x395d2153550c0ec636cca8c])) (.tip
    ([0x355ce55305120ec636cca8c]))) (.tip ([0x355d195395120eb036cca8c]))) (.fork (.tip
    ([0x355d215395118eb036cca8c])) (.tip ([0x305cd55395118ec836cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x465d2153550e4eb336c0a8c])) (.tip ([0x355ce554850ccec636c0a8c]))) (.tip
    ([0x395d215355118eb336c0a8c]))) (.fork (.tip ([0x305d2153950d4eb33718a8c])) (.tip
    ([0x355ce55485118eb336c0a8c])))) (.fork (.fork (.fork (.tip ([0x355d2153950c0eb33718a8c])) (.tip
    ([0x305cd553950ccec63720a8c]))) (.tip ([0x305ce554850d4ec636cca8c]))) (.fork (.tip
    ([0x485cd55395118eb336c0a8c])) (.tip ([0x355ce55305120ec636cca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x305ce554850ccec636d4a8c])) (.tip ([0x305ce55355120ec636cca8c]))) (.tip
    ([0x305cd55395120eb33718a8c]))) (.fork (.tip ([0x305d2153550e4eb33718a8c])) (.tip
    ([0x335ce55355120ec636c0a8c])))) (.fork (.fork (.fork (.tip ([0x355d2153950c0eb33718a8c])) (.tip
    ([0x305ce55335120ec636d4a8c]))) (.tip ([0x485cd55395118eb336c0a8c]))) (.fork (.tip
    ([0x355ccd5395120ec636c0a8c])) (.tip ([0x305ce55355120eb33718a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x355ce554850ccec636c0a8c])) (.tip ([0x355ce55335120ec636c0a8c]))) (.tip
    ([0x465d2153950d4eb036cca8c]))) (.fork (.tip ([0x335d215395118eb536c0a8c])) (.tip
    ([0x305ce55355118ec836cca8c])))) (.fork (.fork (.tip ([0x305d2154650e4eb536cca8c])) (.tip
    ([0x305ce55355120eb33718a8c]))) (.fork (.tip ([0x355d195395120eb336c0a8c])) (.tip
    ([0x355d215305118eb936cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305ce55485118eb336d4a8c])) (.tip ([0x305d2153950ccec636d4a8c]))) (.tip
    ([0x305ccd5395120ec636d4a8c]))) (.fork (.tip ([0x305d215395118eb336d4a8c])) (.tip
    ([0x305d2153350e4ec636d4a8c])))) (.fork (.fork (.fork (.tip ([0x305cd55395118ec836cca8c])) (.tip
    ([0x355cc15395120ec636cca8c]))) (.tip ([0x355d215395118eb336c0a8c]))) (.fork (.tip
    ([0x305d215355118eb936cca8c])) (.tip ([0x305d215355118eb936cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x355ce554850c0eb33718a8c])) (.tip ([0x305ce553550ccec63720a8c]))) (.tip
    ([0x355d2153350e4ec636c0a8c]))) (.fork (.tip ([0x305cd55395120eb33718a8c])) (.tip
    ([0x355d215305118eb936cca8c])))) (.fork (.fork (.tip ([0x355ce55485118eb336c0a8c])) (.tip
    ([0x335d215355118eb936c0a8c]))) (.fork (.tip ([0x355ce554850c0ec636cca8c])) (.tip
    ([0x355ce55305118eb33720a8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x465d2153950d4eb336c0a8c])) (.tip ([0x355ce55305120ec636cca8c]))) (.tip
    ([0x465d2153550e4eb336c0a8c]))) (.fork (.tip ([0x355d215305118eb336e4a8c])) (.tip
    ([0x355d215335118eb936c0a8c])))) (.fork (.fork (.fork (.tip ([0x355cc15395120eb33718a8c])) (.tip
    ([0x305cd553950ccec63720a8c]))) (.tip ([0x355d215395118eb336c0a8c]))) (.fork (.tip
    ([0x305d215355118eb336e4a8c])) (.tip ([0x305cd553950ccec63720a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x395d215355118eb336c0a8c])) (.tip ([0x355ce554850ccec636c0a8c]))) (.tip
    ([0x465cd55395120eb336c0a8c]))) (.fork (.tip ([0x355d215335118eb936c0a8c])) (.tip
    ([0x305ce55355118eb33720a8c])))) (.fork (.fork (.tip ([0x355d195395120eb336c0a8c])) (.tip
    ([0x305ce554850d4ec636cca8c]))) (.fork (.tip ([0x305d215395118eb336d4a8c])) (.tip
    ([0x305ce55355120ec636cca8c]))))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x305cd55395120eb33718a8c])) (.tip ([0x305ce553550ccec63720a8c]))) (.tip
    ([0x305ce55355118ec836cca8c]))) (.fork (.tip ([0x305ce554850d4eb33718a8c])) (.tip
    ([0x305ce55355118ec836cca8c])))) (.fork (.fork (.fork (.tip ([0x305ce554850ccec636d4a8c])) (.tip
    ([0x305d2153950d4eb33718a8c]))) (.tip ([0x305ce55465120eb336d4a8c]))) (.fork (.tip
    ([0x305d195395120eb536cca8c])) (.tip ([0x305ce55485118eb336d4a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305ce55355120ec636cca8c])) (.tip ([0x305cd55395120eb33718a8c]))) (.tip
    ([0x305d2153550ccec636e4a8c]))) (.fork (.tip ([0x305ccd5395120ec636d4a8c])) (.tip
    ([0x305ccd5395120ec636d4a8c])))) (.fork (.fork (.fork (.tip ([0x305d2153950d4eb33718a8c])) (.tip
    ([0x305ce55355120ec636cca8c]))) (.tip ([0x305cd55395118eb33720a8c]))) (.fork (.tip
    ([0x305d2153950d4eb33718a8c])) (.tip ([0x305d215355118eb936cca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x305d2154650e4eb536cca8c])) (.tip ([0x305ce55355118eb33720a8c]))) (.tip
    ([0x305ccd5395120ec636d4a8c]))) (.fork (.tip ([0x305cd55395120eb33718a8c])) (.tip
    ([0x305ccd5355120ec636e4a8c])))) (.fork (.fork (.fork (.tip ([0x305cd55395120eb33718a8c])) (.tip
    ([0x305cd55395118eb33720a8c]))) (.tip ([0x305ce55355120ec636cca8c]))) (.fork (.tip
    ([0x305d215355118eb336e4a8c])) (.tip ([0x305d215395118eb336d4a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d195355120eb936cca8c])) (.tip ([0x305d215395118eb336d4a8c]))) (.tip
    ([0x305d2153950d4eb33718a8c]))) (.fork (.tip ([0x305cd55395120ec636cca8c])) (.tip
    ([0x305d2153550e4eb33718a8c])))) (.fork (.fork (.tip ([0x305ce55335120ec636d4a8c])) (.tip
    ([0x305ccd5355120ec636e4a8c]))) (.fork (.tip ([0x305d215335118eb936d4a8c])) (.tip
    ([0x305cd55395118ec836cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305ce55465120eb536cca8c])) (.tip ([0x305d2153550e4ec636cca8c]))) (.tip
    ([0x305ce55355118ec836cca8c]))) (.fork (.tip ([0x305d215395118eb536cca8c])) (.tip
    ([0x305d2153550ccec636e4a8c])))) (.fork (.fork (.fork (.tip ([0x305ce55355120eb33718a8c])) (.tip
    ([0x305ce55355118ec836cca8c]))) (.tip ([0x305ce55355118eb33720a8c]))) (.fork (.tip
    ([0x305d2153550e4eb33718a8c])) (.tip ([0x305cd55395118ec836cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305ce55485118eb536cca8c])) (.tip ([0x305ce55355118eb33720a8c]))) (.tip
    ([0x305ce55485118eb336d4a8c]))) (.fork (.tip ([0x305cd55395118eb33720a8c])) (.tip
    ([0x305cd553950ccec63720a8c])))) (.fork (.fork (.tip ([0x305ccd5355120ec636e4a8c])) (.tip
    ([0x305ce55355120ec636cca8c]))) (.fork (.tip ([0x305ce55485118eb336d4a8c])) (.tip
    ([0x305d215355118eb336e4a8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305ce55465120eb536cca8c])) (.tip ([0x305ccd5355120ec636e4a8c]))) (.tip
    ([0x305ce55355120eb33718a8c]))) (.fork (.tip ([0x305ce55355120eb33718a8c])) (.tip
    ([0x305d195395120eb336d4a8c])))) (.fork (.fork (.fork (.tip ([0x305d195335120eb936d4a8c])) (.tip
    ([0x305ce55355120ec636cca8c]))) (.tip ([0x305cd55395120ec636cca8c]))) (.fork (.tip
    ([0x305d195355120eb336e4a8c])) (.tip ([0x305cd55395120ec636cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305ce55355120ec636cca8c])) (.tip ([0x305d215355118eb336e4a8c]))) (.tip
    ([0x305cd55395118eb33720a8c]))) (.fork (.tip ([0x305d2153950d4ec636cca8c])) (.tip
    ([0x305cd55395120ec636cca8c])))) (.fork (.fork (.tip ([0x305ce55335120ec636d4a8c])) (.tip
    ([0x305ce55465120eb536cca8c]))) (.fork (.tip ([0x305d215355118eb336e4a8c])) (.tip
    ([0x305cd55395120ec636cca8c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305ce55355120ec636cca8c])) (.tip ([0x305d2153950d4ec636cca8c]))) (.tip
    ([0x305cd55395118ec836cca8c]))) (.fork (.tip ([0x305ce554850d4ec636cca8c])) (.tip
    ([0x305ce55355120ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x305d215395118eb336d4a8c])) (.tip
    ([0x305cd55395120ec636cca8c]))) (.tip ([0x305d215395118eb536cca8c]))) (.fork (.tip
    ([0x305d2153950d4ec636cca8c])) (.tip ([0x305d195395120eb336d4a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305ce554850d4ec636cca8c])) (.tip ([0x305ce55355120eb33718a8c]))) (.tip
    ([0x305d2153550e4ec636cca8c]))) (.fork (.tip ([0x305ce55485118eb336d4a8c])) (.tip
    ([0x305ce55355120eb33718a8c])))) (.fork (.fork (.tip ([0x305d195395120eb536cca8c])) (.tip
    ([0x305d215355118eb336e4a8c]))) (.fork (.tip ([0x305ce55485118eb536cca8c])) (.tip
    ([0x305cd55395120ec636cca8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305ce55485118eb536cca8c])) (.tip ([0x305d2153950d4ec636cca8c]))) (.tip
    ([0x305d215395118eb336d4a8c]))) (.fork (.tip ([0x305ce55355118ec836cca8c])) (.tip
    ([0x305d2153950d4ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x305ce553550ccec63720a8c])) (.tip
    ([0x305d2153550e4ec636cca8c]))) (.tip ([0x305cd55395120eb33718a8c]))) (.fork (.tip
    ([0x305d2153550ccec636e4a8c])) (.tip ([0x305cd55395120eb33718a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d2153950d4ec636cca8c])) (.tip ([0x305d215395118eb336d4a8c]))) (.tip
    ([0x305cd55395120eb33718a8c]))) (.fork (.tip ([0x305ce554850ccec636d4a8c])) (.tip
    ([0x305ce55355120ec636cca8c])))) (.fork (.fork (.tip ([0x305d215355118eb936cca8c])) (.tip
    ([0x305ce55485118eb336d4a8c]))) (.fork (.tip ([0x305d215395118eb536cca8c])) (.tip
    ([0x305ce55355120eb33718a8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305d215395118eb536cca8c])) (.tip ([0x305d2153550ccec636e4a8c]))) (.tip
    ([0x305cd553950ccec63720a8c]))) (.fork (.tip ([0x305d195355120eb336e4a8c])) (.tip
    ([0x305ce55355120eb33718a8c])))) (.fork (.fork (.fork (.tip ([0x305ce55355118ec836cca8c])) (.tip
    ([0x305d215395118eb336d4a8c]))) (.tip ([0x305d195355120eb336e4a8c]))) (.fork (.tip
    ([0x305ce55355120ec636cca8c])) (.tip ([0x305ce553550ccec63720a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d215395118eb336d4a8c])) (.tip ([0x305d2153950d4eb33718a8c]))) (.tip
    ([0x305d2153950d4eb33718a8c]))) (.fork (.tip ([0x305ce55355120ec636cca8c])) (.tip
    ([0x305ce55355118eb33720a8c])))) (.fork (.fork (.tip ([0x305d2153950d4eb33718a8c])) (.tip
    ([0x305ce55355118eb33720a8c]))) (.fork (.tip ([0x305cd55395120ec636cca8c])) (.tip
    ([0x305d215355118eb336e4a8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305d2153350e4ec636d4a8c])) (.tip ([0x305cd55395120eb33718a8c]))) (.tip
    ([0x305cd55395120eb33718a8c]))) (.fork (.tip ([0x305ce554850ccec636d4a8c])) (.tip
    ([0x305ccd5355120ec636e4a8c])))) (.fork (.fork (.fork (.tip ([0x305d2153550e4eb33718a8c])) (.tip
    ([0x305ce55355120ec636cca8c]))) (.tip ([0x305d2153950d4eb33718a8c]))) (.fork (.tip
    ([0x305cd55395120eb33718a8c])) (.tip ([0x305ce553550ccec63720a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d195355120eb936cca8c])) (.tip ([0x305d2153550ccec636e4a8c]))) (.tip
    ([0x305ce55335120ec636d4a8c]))) (.fork (.tip ([0x305d195355120eb936cca8c])) (.tip
    ([0x305ce55485118eb536cca8c])))) (.fork (.fork (.tip ([0x305d195355120eb336e4a8c])) (.tip
    ([0x305ce55355120eb33718a8c]))) (.fork (.tip ([0x305cd55395120ec636cca8c])) (.tip
    ([0x305ce55355120ec636cca8c]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x305d2154650e4eb536cca8c])) (.tip ([0x305d2153950d4ec636cca8c]))) (.tip
    ([0x305ce55355118ec836cca8c]))) (.fork (.tip ([0x305ccd5395118ec836d4a8c])) (.tip
    ([0x305ce55355120eb33718a8c])))) (.fork (.fork (.fork (.tip ([0x305ce55465120eb336d4a8c])) (.tip
    ([0x305ce55355120ec636cca8c]))) (.tip ([0x305ccd5355118ec836e4a8c]))) (.fork (.tip
    ([0x305d2153950d4ec636cca8c])) (.tip ([0x305ccd5395120ec636d4a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d2154650e4eb336d4a8c])) (.tip ([0x305ce55355120ec636cca8c]))) (.tip
    ([0x305cd55395118ec836cca8c]))) (.fork (.tip ([0x305d195355120eb936cca8c])) (.tip
    ([0x305d215395118eb536cca8c])))) (.fork (.fork (.fork (.tip ([0x305d195395120eb336d4a8c])) (.tip
    ([0x305d215395118eb336d4a8c]))) (.tip ([0x305ce55485118eb536cca8c]))) (.fork (.tip
    ([0x305cd55395120eb33718a8c])) (.tip ([0x305ce55355118ec836cca8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x305d2153550e4ec636cca8c])) (.tip ([0x305ce55355120eb33718a8c]))) (.tip
    ([0x305d2153550e4ec636cca8c]))) (.fork (.tip ([0x305ce554850d4eb33718a8c])) (.tip
    ([0x305ce55355120ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x305d2153550e4ec636cca8c])) (.tip
    ([0x305cd55395118eb33720a8c]))) (.tip ([0x305d2153950ccec636d4a8c]))) (.fork (.tip
    ([0x305d2153550e4ec636cca8c])) (.tip ([0x305d215395118eb336d4a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d2153550e4eb33718a8c])) (.tip ([0x305cd55395120eb33718a8c]))) (.tip
    ([0x305ce554850d4eb33718a8c]))) (.fork (.tip ([0x305ce554850d4eb33718a8c])) (.tip
    ([0x305ce55355120ec636cca8c])))) (.fork (.fork (.tip ([0x305d215355118eb936cca8c])) (.tip
    ([0x305d215395118eb536cca8c]))) (.fork (.tip ([0x305d215395118eb536cca8c])) (.tip
    ([0x305ce55355120ec636cca8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305cd55395120eb33718a8c])) (.tip ([0x305cd55395120ec636cca8c]))) (.tip
    ([0x305ce55355118ec836cca8c]))) (.fork (.tip ([0x305ce55355118ec836cca8c])) (.tip
    ([0x305d195395120eb336d4a8c])))) (.fork (.fork (.fork (.tip ([0x305cd55395120ec636cca8c])) (.tip
    ([0x305ce55355118eb33720a8c]))) (.tip ([0x305ce55355120ec636cca8c]))) (.fork (.tip
    ([0x305ce55355120ec636cca8c])) (.tip ([0x305cd55395118eb33720a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d195395120eb536cca8c])) (.tip ([0x305ce55355118eb33720a8c]))) (.tip
    ([0x305ce554850ccec636d4a8c]))) (.fork (.tip ([0x305d215395118eb336d4a8c])) (.tip
    ([0x305ce55355120ec636cca8c])))) (.fork (.fork (.tip ([0x305d2153950ccec636d4a8c])) (.tip
    ([0x305cd55395120ec636cca8c]))) (.fork (.tip ([0x305cd55395120eb33718a8c])) (.tip
    ([0x305cd55395120eb33718a8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305ce55465120eb336d4a8c])) (.tip ([0x305d215355118eb336e4a8c]))) (.tip
    ([0x305ce55465120eb536cca8c]))) (.fork (.tip ([0x305d195355120eb936cca8c])) (.tip
    ([0x305ce554850d4ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x305d195395120eb536cca8c])) (.tip
    ([0x305d2153950d4eb33718a8c]))) (.tip ([0x305cd55395120ec636cca8c]))) (.fork (.tip
    ([0x305d215395118eb336d4a8c])) (.tip ([0x305ce55355120eb33718a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d215355118eb936cca8c])) (.tip ([0x305ce553550ccec63720a8c]))) (.tip
    ([0x305ce55355118eb33720a8c]))) (.fork (.tip ([0x305ce55335118ec836d4a8c])) (.tip
    ([0x305d2153550ccec636e4a8c])))) (.fork (.fork (.tip ([0x305ce55355120ec636cca8c])) (.tip
    ([0x305ce55355120ec636cca8c]))) (.fork (.tip ([0x305ce55355120ec636cca8c])) (.tip
    ([0x305cd55395118eb33720a8c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305cd55395120eb33718a8c])) (.tip ([0x305cd55395120eb33718a8c]))) (.tip
    ([0x305cd55395120ec636cca8c]))) (.fork (.tip ([0x305d215395118eb336d4a8c])) (.tip
    ([0x305d2153550e4ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x305cd55395120eb33718a8c])) (.tip
    ([0x305ce55355118eb33720a8c]))) (.tip ([0x305ce55355118eb33720a8c]))) (.fork (.tip
    ([0x305d215355118eb936cca8c])) (.tip ([0x305ce55355120eb33718a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d215395118eb536cca8c])) (.tip ([0x305d2153550e4eb33718a8c]))) (.tip
    ([0x305d215355118eb936cca8c]))) (.fork (.tip ([0x305d195395120eb336d4a8c])) (.tip
    ([0x305ce553550ccec63720a8c])))) (.fork (.fork (.tip ([0x305ce554850d4ec636cca8c])) (.tip
    ([0x305ce55335118ec836d4a8c]))) (.fork (.tip ([0x305ccd5395118ec836d4a8c])) (.tip
    ([0x305d2153950ccec636d4a8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305d195395120eb536cca8c])) (.tip ([0x305ce55355118ec836cca8c]))) (.tip
    ([0x305ce55335120ec636d4a8c]))) (.fork (.tip ([0x305cd55395118ec836cca8c])) (.tip
    ([0x305ce55485118eb536cca8c])))) (.fork (.fork (.fork (.tip ([0x305ce553550ccec63720a8c])) (.tip
    ([0x305ce55355120ec636cca8c]))) (.tip ([0x305ce55355120ec636cca8c]))) (.fork (.tip
    ([0x305d2153950ccec636d4a8c])) (.tip ([0x305d2153950d4ec636cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305cd55395118eb33720a8c])) (.tip ([0x305d2153550e4ec636cca8c]))) (.tip
    ([0x305ce55485118eb336d4a8c]))) (.fork (.tip ([0x305cd55395120eb33718a8c])) (.tip
    ([0x305ce55355120ec636cca8c])))) (.fork (.fork (.tip ([0x305d2153550e4ec636cca8c])) (.tip
    ([0x305cd55395118eb33720a8c]))) (.fork (.tip ([0x305ce55465120eb336d4a8c])) (.tip
    ([0x305cd55395118eb33720a8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305d2154650e4eb336d4a8c])) (.tip ([0x305d215355118eb336e4a8c]))) (.tip
    ([0x305ce55465120eb536cca8c]))) (.fork (.tip ([0x305ce554850d4ec636cca8c])) (.tip
    ([0x305ce55355120ec636cca8c])))) (.fork (.fork (.fork (.tip ([0x305d215335118eb936d4a8c])) (.tip
    ([0x305d215395118eb336d4a8c]))) (.tip ([0x305cd55395120ec636cca8c]))) (.fork (.tip
    ([0x305d215355118eb936cca8c])) (.tip ([0x305ce554850d4ec636cca8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305cd55395118ec836cca8c])) (.tip ([0x305ce55355118ec836cca8c]))) (.tip
    ([0x305d215395118eb336d4a8c]))) (.fork (.tip ([0x305ce55355120eb33718a8c])) (.tip
    ([0x305d2153950d4ec636cca8c])))) (.fork (.fork (.tip ([0x305d2153350e4ec636d4a8c])) (.tip
    ([0x305ce55355120eb33718a8c]))) (.fork (.tip ([0x305d215355118eb936cca8c])) (.tip
    ([0x305ccd5355118ec836e4a8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x305d195355120eb336e4a8c])) (.tip ([0x305ce554850d4ec636cca8c]))) (.tip
    ([0x305d2153550e4ec636cca8c]))) (.fork (.tip ([0x305cd553950ccec63720a8c])) (.tip
    ([0x305d195395120eb336d4a8c])))) (.fork (.fork (.fork (.tip ([0x305d2153950d4eb33718a8c])) (.tip
    ([0x305ce55355120ec636cca8c]))) (.tip ([0x305d2153550e4ec636cca8c]))) (.fork (.tip
    ([0x305ce55355120eb33718a8c])) (.tip ([0x305cd553950ccec63720a8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x305d2153550e4eb33718a8c])) (.tip ([0x305ce553550ccec63720a8c]))) (.tip
    ([0x305d195395120eb336d4a8c]))) (.fork (.tip ([0x305d195395120eb336d4a8c])) (.tip
    ([0x305ce55355120eb33718a8c])))) (.fork (.fork (.tip ([0x305d2153950ccec636d4a8c])) (.tip
    ([0x305cd55395120ec636cca8c]))) (.fork (.tip ([0x305ce554850d4ec636cca8c])) (.tip
    ([0x305d2153950ccec636d4a8c])))))))))) i)

/-- The stage with 24 crossings scanned. -/
noncomputable def stage24 : Stage :=
  readStage 24 618 1 [44, 47, 14, 45, 36, 43, 38, 41, 34, 39, 32, 37, 0, 35,
  30, 33, 9, 31, 24, 28, 23, 26, 17, 25, 20, 22, 19, 3, 18, 5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1,
  2, 7] [(1, 7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15,
  3), (5, 17), (16, 14), (3, 19), (18, 14), (19, 21), (20, 22), (22, 14), (17, 25), (25, 23), (23,
  27), (26, 14), (24, 28), (28, 0), (9, 31), (31, 29), (30, 32), (33, 29), (0, 34), (35, 29), (32,
  36), (37, 29), (34, 38), (39, 27), (38, 40), (41, 29), (36, 42), (43, 29), (14, 44), (45, 27),
  (44, 46), (47, 21)] (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [] 0 128
  [0x2081506c10102cc04102b8a820203b80820571b040400a01040a83a080800e0208154741010004005])) (.tip
  (readGen [0x2e36a0a84] 4 132
  [0x1f813654101081c0410274a820210100820551d040420100fc0ae5008082e601f815074101018c005]))) (.tip
  (readGen [0xb8d9d50a0a86] 11 141
  [0x4102a8e820208200820572a040410100fc09d2a08081fa020815ca810100c4004]))) (.fork (.tip
  (readGen [0xb8e9d50a0d86] 5 133
  [0xfc0aa3a080810a01f8154a0101020803f02b940202040807e04e95040405101040ae3a6c1810094008,
  0x20815054101087403f0274a82020fe808204e9b04041a4])) (.tip (readGen [0xa8ea836b8a86] 8 137
  [0xa0208154a0101060c04102b9402020c080820541d040417f00fc0ae3a08082ca01f813654101026400a,
  0x10409d2a08084ba01f815ca8101090404102a8a8202119807e05415040419500fc0ae3608083])))) (.fork (.fork
  (.fork (.tip (readGen [0x283a7552a5cb8d88] 6 134
  [0x40415e00fc0ae54a0181054003f02a94025c74102050003f02b951d060402700fc0ae5074181009800c,
  0x50080834e0208150b8d83020d1007c0571d360c08326020813654101061c04102b8a82020bd007e0572a,
  0x8204e9b040422901040ae5408e9b040822301040ae])) (.tip (readGen [0xb8e9d54a9428366ca8a] 13
  143 [0x1040a82a08084d201f813a54101067404102a94023a6c10203fc003]))) (.tip (readGen
  [0x2a3a754285cb8d88] 7 136
  [0xae01f813654101053403f02a9402020a0807e0572a04040ea01040aa3a080805401f8154a01010080008,
  0x4102b8a82020ec80820571b040419601040ae3a08082]))) (.fork (.tip (readGen
  [0x2e50a0e9d366ca88] 4 132
  [0x1f81505410107e003f02b8a82020cf007e0551d040410500fc0aa36080818402081506c10100f0005])) (.tip
  (readGen [0x283a7552a36b8a88] 11 140
  [0x3a6c181066c03f0274d8202085807e0551b04040cf00fc0aa5008d9504080a9010409b505418101c0008,
  0x7e055280474d820412700820572a04041c101040ae5008d9504081be01040ae]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0xa8ea85cb8d86] 8 137
  [0x1040ae3a08081c8020815c54101026403f02a941d060402b01040aa500808046020815ca01010084007,
  0x41026ca82020c2807e0572a04040ec])) (.tip (readGen [0xa8e9d50a0d9b5cb8a8a] 10 139
  [0x36a8a830207b807e0551d04040ca01040ae5408d9504080a8010409b2a080813a01f813654101018800b,
  0x820572a040422100fc0aa50080843001f813a6c101072004102b951d060419800fc0aa36080821001f01,
  0x4102b94020211100]))) (.tip (readGen [0xb8d82] 3 131
  [0x20815054101080003f02b94020209e80820541b040412f01040a83a0808250020815474101048c005]))) (.fork
  (.tip (readGen [0xb8d9b50a0e9d54a8a8a] 10 139
  [0x5ca0101028403f02b950202038808204e95040405a01040ae3a5418100b803f02a94025c5410200b400a,
  0x7e04d9504041c000fc0aa2a08081f201f8154a0a830207b007e0541504040e601040aa50080814602081, 0x0]))
  (.tip (readGen [0x2e50a0e9d366ca88] 7 136
  [0x3f02a0a82020d800820541b04041a600fc0aa360808346020813a6c101063c004])))) (.fork (.fork (.fork
  (.tip (readGen [0xb8d9b54a8e9d50a0a8a] 9 137
  [0x5ca0181026804102a941d060409700f809d545418101b804102a971d060405701040a854541810088012,
  0x58803f02a9715060411100fc0aa5008d9504080f300fc09d5454181038404202a8d9506040d500fc0aa,
  0x40824200fc09b545418108d403f02b95023a5410206f004102a94023654102060803f02a8e823654102,
  0x2fcd8182540c1080024c5c05faa0304e8182540c1080024b00fc0ae5408d95040824300fc0aa5008d95,
  0x3e026d515060425454060a8])) (.tip (readGen [0x2e3a7542836a8a88] 11 140
  [0x2130808204e95040425b01040aa5008e9b04081be00fc0aa3a54181066403e0274d82545410203ec006,
  0x150182a00bf3605f950304200099803f02b9502]))) (.tip (readGen [0xa0d9d5cb8a86] 8 137
  [0xca020815ca0101058c04102b9402020b0808204e9b04040c601040ae3a08080f201f8136541010158009,
  0x1f81547410109040410274a820211c007e0571d040417d00fc0ae5408082]))) (.fork (.tip (readGen
  [0x283ab8d84] 9 138
  [0x2201f8154a0101039403f02b8a8202070808204d9504040c701040a82a080813e01f813a54101015c006,
  0xfc0aa3a08082])) (.tip (readGen [0x7542836b8a86] 5 133
  [0x5c54102063404102b8e8202028807e04e9b040404900fc09b5c54181009403f02a94025c6c102000800a,
  0x3a54101083c04102a0e820210480820571d04041fd01040aa3a08083c601f8154a0101078403f02a0e82,
  0x2081])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x283ab8d84] 2 130
  [0x10020813a6c10100d403f02b8e820200d008205715040401501040aa3a08080220208154a01010030008,
  0x4102b94020209380820541b04040bf010409b2a08081])) (.tip (readGen [0xa0dae3a74a86] 7 135
  [0x2a08102a201f013a6ca830204a80820541d2a0c0812601f815c54101021003f02b8d823a54102001000d,
  0x474d82040dc008204d9d2a0c0836001f813a6c1282a081034c020815ca011d2a08102f801f813a6c128,
  0x8205515040425c00fc0aa3a080846201f8150b8a8302112280304e817e6c0bf2a05f8400109807e05728, 0x0])))
  (.tip (readGen [0x2854a8eae366ca88] 9 138
  [0x4102a8a8202125807e0551b040423500fc0aa3a08080dc0208154a01010088004]))) (.fork (.tip
  (readGen [0x283ab8d84] 6 134
  [0x2a0a8202049007e04e9b040408300fc0aa3608080d4020813a54101019804102b8e823654102000c008,
  0x7e05515040420401040ae5008082bc020815ca8101055403f])) (.tip (readGen [0x1d50a0d84] 7 136
  [0x20815c74101089803f02a8e82020cb007e05528040419100fc0ae2a08082fc020815c6c10100a8005])))) (.fork
  (.fork (.fork (.tip (readGen [0xa8d9b50a0e9d5cb8a8a] 7 135
  [0xbc01f815ca012a3608101b8020815ca012a36081018801f815ca012a2a08100d6020813a6c1010150010,
  0x4a0a82040d1807e0572a360c08312020815ca811d36081030001f815474d83020b0007c04daa2a0c081,
  0x54080838601f813654101070803f02b9402020d9807e0572a500c083620208154b8d83020d8007e0572a,
  0xfc0ae5408e9b040824900fc09d3609515040823201040ae])) (.tip (readGen [0xa8ea836b8a86] 13 143
  [0xfc0ae5008084a201f815074101067404102a9402365410202bc003]))) (.tip (readGen
  [0x283ab8d84] 7 136
  [0xd401f815ca01010378041026ca8202062007e04e95040406700f80ae3a080805402081507410100a000a,
  0xfc09d36080844c01f815ca8101055c03f02a9402020a9007e05715040415101040aa3a08081]))) (.fork (.tip
  (readGen [0xa152a3a74d86] 3 131
  [0x1f815c54101081404102a8e82020b780820551b040416e01040ae5008081a2020815c6c1010048005])) (.tip
  (readGen [0x283ab8a84] 4 132
  [0xa802081506c101074403f026ca8202047807e0571b0404048010409b2a0808078020815c6c1010074007,
  0x7e04e9b040420800fc0aa3608083]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0xb8d9b3a7552a50a0a8a] 13 143
  [0x41026ca82020ce808205528040410300fc0aa5008e9504080ff00fc0aa507418102b8004])) (.tip
  (readGen [0xb952a3aa0d86] 7 135
  [0x546c181037804102a8e82020420082057280474d8204035808205515040405400fc0ae546c181008000e,
  0x65804102b9515060418000fc09d5454181058003f02b951b060414100fc0ae500951b04080ea010409d,
  0x360608400119007e05715040423100fc0ae500951d040822601040aa3a09715040821301040aa5ca0181,
  0x2a03054017e740c1]))) (.tip (readGen [0x2a3aa0d84] 4 132
  [0xe0020815c6c10104f803f02b8e820209a008205728040413101040ae5008081a40208154a010102f8008,
  0x3f02b8a82020fa00820551d040418c00fc0ae3608082]))) (.fork (.tip (readGen
  [0x2e36a8e9d50a0a88] 15 146 [])) (.tip (readGen [0xa0e9d36b8a86] 8 137
  [0x3f026ca82020dc80820551b04041b200fc09d3608082fa02081506c1010374004])))) (.fork (.fork (.tip
  (readGen [0x2a50a0eae366ca88] 12 142
  [0x3f0274d8202120007e0541504041bf01040aa5008081f801f813a5410100c0004])) (.tip (readGen
  [0xa8ea85cb8d86] 5 133
  [0xfc0ae5008082e2020815ca81010570041026ca82020a4807e0571d040404000fc0aa50741810094008,
  0x4102b8d82020c900820551d04b8d82040c6807e057150404177]))) (.fork (.tip (readGen
  [0x7552a50a0d9b5cb8a8a] 8 137
  [0x3e01f813a6c101062803f02b8e82020bf80820552804040f400fc0ae5008081e402081365410101a0007,
  0x8204e95040422701040a83a08084])) (.tip (readGen [0xa0d9b5cb8a86] 3 131
  [0x1f813a6c10107dc03f02a8e82020f9007e0572804041f100fc0a82a080825e01f8150741010114007,
  0x7e05728040420600fc09b2a08084]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x2a50a0e84] 2 130
  [0x2081506c10102e004102a94020205b808205715040407d010409d360808032020815c6c1010030005])) (.tip
  (readGen [0x7542836b8a86] 5 133
  [0x50741010824041026ca82020ba007e0571d0404051010409b5c54181009404102a94025c6c1020008007,
  0x7e04e95040420f01040aa3a080841401f81]))) (.tip (readGen [0x2854a8e9b5cb8a88] 11 140
  [0x3f02a8d820212d807e04dae2a0c0822a02081506c101042804102a8e82365410203ec004]))) (.fork (.tip
  (readGen [0xa0e9b5cb8a86] 3 131
  [0x7601f815c7410104dc03f026ca8202094007e055280404089010409d36080808a01f8154741010050007,
  0x820541b04041f700fc0ae5008082])) (.tip (readGen [0x2a50a0e9b5cb8a88] 8 136
  [0x820552e500c0818c0210154a012e3a08d95040c02b00fc0a83a08d95040802101040a854741810014011,
  0x7e05528046ca82040ac00820541d04b8d820408f007e05728046ca8204072007e05528046ca820407000,
  0x20c2807e0541d360c0830201f815c74d83020bf8082057280474d82040b2807e055280474d82040b180,
  0x3654181089c04102a0d82020e22e03054017e740bf3605f84000d52a02fca81820800314020815ca0e83,
  0x10409d])))) (.fork (.fork (.fork (.tip (readGen [0xa0e9b5cb8a86] 5 133
  [0x20020813a6c101014403f02a8d8202027007e05528040404b00fc0ae50080809401f815c6c101012400a,
  0x10409d3608083fa01f81506c1010748041026ca82020a780820551d0404147010409b2a08081])) (.tip
  (readGen [0x2854a8e9d36b8a88] 7 136
  [0x3f026ca8202126807e0551b040424901040aa3a080836001f81506c1010474004]))) (.tip (readGen
  [0xa152a3ab8a86] 7 135
  [0xfc0aa500808296b80c15405f9d02fcd817e100023a01f81365410103a403f02a8e825c6c1020370005,
  0x820551b04041e5]))) (.fork (.tip (readGen [0x283ab8a84] 11 140
  [0x1040aa3a08d95040811501040a836080819e01f813a6c101032c03f02a9402365410201c0004])) (.tip
  (readGen [0x283aa8d9b5cb8a88] 11 140
  [0x360c083320210136a8a830207e807c04daa2a0c081f601f815ca811b2a081015201f81365410101c800a,
  0xcc020813a6c101096c03f02b95023a6c102093804102b9402020e0808405528046ca82040df007e0551d,
  0x7e04e9b2a0c084]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0xb8d82] 8 137
  [0x20815074101038003f02a0a820204b008205715040402901040aa3a080804201f8136541010014005])) (.tip
  (readGen [0xb8e9d54a9428366ca8a] 10 139
  [0x2a0a820213100820541d040425600fc0ae2a080847c02081505410108bc04102a94023a6c10203d8005, 0x41])))
  (.tip (readGen [0x283ab8d84] 4 132
  [0x9c01f8154a010104ac03f0274d8202040007e0551d040407f010409d2a08080c601f815c74101007c008,
  0x3f02a0a820210100820541b040419e01040ae5008082]))) (.fork (.tip (readGen
  [0xb8d9b54a8e9d50a0a8a] 11 141
  [0x1f815454101046404102b95020208200820571d040410100fc09d2a0808152020815c7410100c4005])) (.tip
  (readGen [0xa94283ab8d86] 8 137
  [0x7402081365410106a804102b8a82020d4807e0552804040e000fc0aa5008080da01f8150741010084007,
  0x8204e9b040422b00fc0a82a08083])))) (.fork (.fork (.fork (.tip (readGen [0x2e367552a50a0a88]
  9 138 [0x274a8202072807e0552804b8e8204053808205528040405d01040ae5008080b2020815ca01010090009,
  0x7e0541d04041dc010409b2a08082c801f813a54101056c04102a94023a5410203d4041])) (.tip (readGen
  [0xa0d9b5cb8e9d54a8a8a] 13 143 [0xfc0ae5008084d201f813a54101094404102a94023a6c10201d4003])))
  (.tip (readGen [0x75428366d52a5cb8a8a] 10 139
  [0x3654102040004102a940202066007e0571d046ca8204054007e04d95040405e00fc09b3a5418100b4009,
  0x820571d04a8a820412a807e0571d040424601040ae5408e95040823c540609b0304100066004102b9502, 0x0])))
  (.fork (.tip (readGen [0xa152a3ab8d86] 7 135
  [0x2a08081d20208154a011b2a08101b201f815474d8302035807e05515040405f00fc0aa5ca0181008000c,
  0x7e0572a360c0832c01f8150a8d83020ca00820551d040415f54060a802fcd8182540c108000ea00fc0ae,
  0x20815ca012a360810464020813aa8d8302113007e0551d04a0a82040dc00])) (.tip (readGen
  [0xa8ea836b8a86] 8 137
  [0xb601f813a6c101071403f02b8a82020cb80820571d04040f201040a83608081b402081547410101e4008,
  0x3f02b94020210f808205528040421200fc09b2a08083])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x1d50a0d84] 2 130
  [0x6e01f81547410102d404102b8a8202045007e0571d040403501040ae3608080340208154a01010064007,
  0x820541d040412e00fc09d3608081])) (.tip (readGen [0x2a3aa0d9b5cb8a88] 11 140
  [0x211f807e04d9d2a0c0837c01f81546c101042803f02b94023654102029803f02a0e82365410200bc007,
  0x4102a94020212d80820542e2a0c084ae01f813aa0a83]))) (.tip (readGen [0xb8d9b54a8e9d50a0a8a] 13
  143 [0xfc0aa3a0808206a80c1500609b0304a8182100015c020813a5410101d0003]))) (.fork (.tip
  (readGen [0x2e366ce9d50a0a88] 9 138
  [0x7e04e9504040e35405fa802fcd817e540bf08000a701040aa3a080813801f815c741010174004])) (.tip
  (readGen [0x75428366d52a5cb8a8a] 11 141
  [0x1f815c74101093803f02a9402020cd807e0572a040419900f809b2a080820201f81365410100c4005])))) (.fork
  (.fork (.fork (.tip (readGen [0x2e366ce9d50a0a88] 11 140
  [0x3a5418108f403f026ca820206580820542a3a0c0814c01f8154a011d2a08100e001f8154a01010170006,
  0x1040aa3a08d95040825a00fc09b])) (.tip (readGen [0xa8ea836b8a86] 10 139
  [0xfc09d36080836e01f815074101059c042026d415060411300fc09b2a080813602081547410101ec006,
  0x4102a94150604255]))) (.tip (readGen [0x283ab8d84] 9 138
  [0xf0020815ca8101039c04102b8a8202070807e04d9504040c7010409d2a08080ba020813a54101015c00a,
  0xfc09d36080847601f81545410107b8041026ca82020d6808205528040415b01040ae5008081]))) (.fork (.tip
  (readGen [0xb952a3a75428366ca8a] 7 135
  [0x82055283a0c0831eb80c1500609d02fcd817e100021e02081546c10103a40410274d825c5410201ac00c,
  0x40822400fc0aa2a08083ca021013aa8d83020d3007c055280474d82040d1807e0552804b8a82040ca00,
  0x1f81546c1282a081049a01f8150a8a8302124807e05415040423101040aa3a09715])) (.tip (readGen
  [0xb8d9b54a8e9d50a0a8a] 7 135
  [0x2a02101547411b2a081012601f815ca8101017c03f02a8e825c5410200a803f02a94025c54102008000f,
  0xd6020813a54101055803f0275515060415100f80ae3654181053403f02a8a8202074807e055283a0c081,
  0x3042000764041026d715060419601040aa5008d95040818000fc0aa3a08d95040817e00fc0ae3a08082,
  0x4102a9402365410207a150182a00bf3606095]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x2e54a8e9d50a0d88] 4 132
  [0x7c01f81546c10101fc03f0274d8202020808205728040403a01040ae2a080807201f815474101004c009,
  0x2081545410107d404102a8d8202092807e0552804040d201040ae5408081])) (.tip (readGen
  [0x2e3aa0d84] 9 138
  [0x7601f815ca010108e403f02b950202117008205715040421500fc09d3608081f001f813a541010324007,
  0x8205515040426400fc0ae5008084]))) (.tip (readGen [0x6ce9d54a94285cb8a8a] 5 133
  [0x1040a83a0808292020815c74101012c03f02a9402365410200957017ea80c13605f9502fc2000008005,
  0x7e0571b04041e1]))) (.fork (.tip (readGen [0xa0e9d54a8d86] 3 131
  [0xa601f81546c10105bc03f0274d8202098007e0571b040412900fc0ae50080818201f8154a010102e4006,
  0xfc0ae2a08083])) (.tip (readGen [0xb8da83a74a86] 8 137
  [0x2801f81546c101072803f02a8a82020dd00820572804041b900fc09d2a080812c01f81505410101b4006,
  0xfc09d3608084])))) (.fork (.fork (.tip (readGen [0x2a3ab8a84] 2 130
  [0x2081506c101073403f02b8d8202043807e05528040407e00fc0a83a08080fa0208136541010038005])) (.tip
  (readGen [0xa8eae36a0a86] 7 135
  [0x5008082f201f01506ca830206c80820572804a8e820404a808205528040405f01040ae5054181008000c,
  0xf809d505418106a0042026d415060419400fc0ae5008d95040818000fc0aa3a08d95040817c00fc0ae,
  0x10409d2a08083d6020813654101079c0410274d9506041b1]))) (.fork (.tip (readGen
  [0xa0e9d5cb8d86] 10 139
  [0x2a08081f202081545410101c404102b9528060406f00fc0ae5408e95040802e01040aa5ca018100b4008,
  0x4102b94023a6c10208f003f026ca82020d700820572804040fa01040ae])) (.tip (readGen
  [0xa0e9d36b8a86] 5 133
  [0x20e900820542e2a0c0833e01f813a6c12e2a081031a01f0154741282a081020c01f81506c1010124008,
  0x7e0551d040421a01040aa3608083f401f81365410107a404102b9402])))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readGen [0x6d4285cb8a86] 8 137
  [0x2a8e82020c280820571d04040c601040ae3608080f202081507411b2a0810056020815ca01010014005, 0x41]))
  (.tip (readGen [0xa0eae36a8a86] 7 135
  [0x2058807c04daa2a0c080d601f813a54101017c04202b8e82545410200a804102a0e82545410200a0012,
  0x6041a801080aa2a08082be020815ca8a83020ab807e0572a040415600fc0aa365418103100410274d82,
  0x76403f02b9402020e1007a055282a0c0837001f81365410106cc04102a9402365410206c403f02a1515,
  0x20813a6c12a2a081044c01f813a6c12a2a08104480208154a010107ac04102b95023a54102]))) (.tip
  (readGen [0x2e36a8e9d50a0a88] 12 142
  [0x2a9715060411a00f809d545418103f803f02b950202056808204e9504040aa01040ae547418100c8006,
  0x1f815ca8101046c041]))) (.fork (.tip (readGen [0x2e3aa0d84] 8 136
  [0x2059007e0571d2a0c080f2020815ca011d3608100da021013a6ca830202b0082057283a6c20100ac012,
  0x5008e9504080f401040ae5408e9504080f201040ae5408e9b04080e400fc09b3a54181031803f02a8a82,
  0xfc0ae5474181065c04102b8e95060417d01040ae5408e9b040815901040ae5008e9b040815800fc0ae,
  0x5c05fa80304e817e6c0bf080023801040ae54a0181089c03f02b9415060422500fc09d360971504081b9,
  0x1040aa3a097150408252])) (.tip (readGen [0xa8ea836b8a86] 10 139
  [0x404247010409d2a080845e01f815c74101033004102a9402365410202a004102b8e82365410200b8007,
  0x20813a54101098804102a0a820212b007e05728])))) (.fork (.fork (.fork (.tip (readGen
  [0xb952a366d4283a74a8a] 7 135
  [0x2a8d82505410205440410274d825054102043c03f02a8d825c54102037804102a8d823a54102025400b,
  0x3a6c12e2a0810464020813a6c10108c404102a8e9b060421301040ae500808392020815454101070c041,
  0x7e04eaa360c0849a01f813a6c12a2a081049201f81])) (.tip (readGen [0x2a3a7542836b8a88] 11 140
  [0x2a0c084ae021013aa8a830211e808204daa2a0c0822a01f815474101032c03f02a940236541020298007,
  0x3f0274a8202130aa02fd4017e6c0bf2a05f840012d007e0542a]))) (.tip (readGen
  [0x28367552a5cb8a88] 6 134
  [0x5c74d83020a6008205528040414500fc0ae3a09415040810700fc0ae5008081de020815ca8101014800e,
  0x2b8e82020f3007e0571d2a0c0832601f813a6c101061c03f02b951d060417b00fc09b2a08082d401f81,
  0x7e0571d04a8d8204124008204e95040422900fc0ae3a0808438021015c7410107fc03f]))) (.fork (.tip
  (readGen [0xa0e9b5cb8a86] 8 137
  [0x2a8e820206a00820572804040c601040ae36080818a021015c7411b2a08100560208150741010014008,
  0x820572a040418b00fc09d3608081e8020813654101038803f])) (.tip (readGen
  [0xa0e9d54a8d9b5cb8a8a] 9 137
  [0x4080cd01040aa506c181031c03f02b940236541020280041026d515060409f00fc0aa3a6c18101e8015,
  0x820541d360c082cc0208136a0a83020ad807c04daa505420103d403e026d41506040e500fc0ae500951b,
  0xdca80c12a05f82000e32e02fd40182740c13606084000db008205528360c0835a020813aa0d83020c300,
  0x8a01f8154a011d36081048601f815ca011d36081048401f813a6c1282a081046e01f8154a011b2a08103,
  0x8204e9b2a0c084bc020815ca011d3608104b0020813a6c12a2a08104a601f8154a011d3608104]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x7552a5cb8d9b50a0a8a] 10 139
  [0x1040ae3a080814a01f815ca011d2a08100de01f815ca0101016d50182a00bf3605f9502fc20000b8006,
  0x8205528046ca82040cc008404d9504040cc])) (.tip (readGen [0xb8e9d50a0d86] 8 137
  [0x680208154a010108ac04102b8a8202112808205415040421400fc09d2a08082c2020813a6c1010380006,
  0x1040aa3a08084]))) (.tip (readGen [0x2a3a754285cb8d88] 4 132
  [0x58020815ca8101049404102b8d820205f008205715040408e00fc0ae5408080fe01f815474101007c008,
  0x3f02a9402020b8008204d95040413a01040ae3a08082]))) (.fork (.tip (readGen
  [0x2a3a7542836b8a88] 9 138
  [0x1f8154a01010960041026ca8202125807e05515040423500fc09d36080836a0208154741010588005])) (.tip
  (readGen [0x283ab8d84] 6 134
  [0x547412e2a081021a020813654101036c03f02a0a8202049007e0551b040406a01040ae5074181009c00a,
  0xfc0a8365418106bc04102a9402020d3ae03055017ea00c13a05f84000d2807e0571d360c0832001f81,
  0xfc0ae5008e9b0408223])))) (.fork (.fork (.fork (.tip (readGen [0x2e367552a50a0a88] 6 134
  [0x1040a83a08082f001f815ca010105a803f026ca82020778082055280404066010809d36541810134007,
  0x7c0571d046ca82040f1008204e9504041a7])) (.tip (readGen [0xb8ea836a8a86] 10 139
  [0x4102b94020213280820572a0404262010409d2a0808444020813a6c10101c4004]))) (.tip (readGen
  [0x7552a50a0d9b5cb8a8a] 10 139
  [0x404247010409d2a080847c0208154a011b2a081020001f815ca0101033004102b9402365410200b8005,
  0x7e0541d]))) (.fork (.tip (readGen [0x283a7552a5cb8d88] 9 138
  [0x2a940202073807e0572804040e500fc0ae2a0808140020813a54101016404102a94025c7410200b0008,
  0x41026ca82020d6007e0572a04040f800fc0ae54a018103d403f])) (.tip (readGen
  [0xa8e9d50a0d9b5cb8a8a] 7 135
  [0x3a0c082f801f815ca012a3a08102c00210136a8a8302075008404eaa360c081b801f813654101017c00e,
  0x7940410274d82020d98082055280474d82040d8807e0572a2a0c0832c01f8154b8e83020bf007e05528,
  0x1040ae50095150408232010409d545418108980410275515060422401040aa5008083ce01f815ca8101]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x2854a8e9b5cb8a88] 4 132
  [0xea020815ca0101051804102b95020209d008204d95040407f01040aa3a080809001f8154741010074007,
  0x7e0541b040421900fc0aa3608083])) (.tip (readGen [0x28366d72e3a74a88] 9 138
  [0xbc01f815474101094c04102a0a820211c807e05728040421500fc09d36080813e020813a5410101e8006,
  0xfc0aa2a08084]))) (.tip (readGen [0x2854a8eae366ca88] 11 140
  [0x821000232020815454101045d7017e740c1040011501040aa3a0971504080fb01040a8545418102ac006,
  0x7e0551b2a0c0849ca80c1500609b0304a81]))) (.fork (.tip (readGen [0xa94283ab8a86] 8 137
  [0x8a020815c6c10106280410274d82020bf807e04d95040415300fc0a83a08081b401f8154a01010314006,
  0x1040a83608083])) (.tip (readGen [0xa8eae50a0d86] 8 137
  [0x208154a010108d004102a0e8202115808205715040419500fc0a82a080830201f81506c1010084005])))) (.fork
  (.fork (.fork (.tip (readGen [0x2836a8e9d5cb8a88] 8 136
  [0x205900840572a046ca820404c80820552e3a0c080f201f01547411b2a08100ac020815ca81010154011,
  0x2b9402547410203d003f02b951d06040f201040ae500951b04080d4010409d546c18103180410274a82,
  0xfc0ae5008e9b04081b401080ae546c181061403f02b9502507410205fc04102b940254741020584041,
  0x2fcd8182540c1080024100fc0ae5009515040823401040ae5408d9504081db01040ae5008d9504081da,
  0x5c060a8])) (.tip (readGen [0xb952a3a75428366ca8a] 10 139
  [0x5c060aa02fce817e540bf080025501040aa2a080848c01f81547412e2a081047801f81546c1010450005,
  0x82055280404256]))) (.tip (readGen [0x283a7552a5cb8d88] 6 134
  [0x20af008205528040415501040ae3a08d95040814c01040ae5008d95040804d01040ae5074181009800b,
  0x4041ea00fc0a85c6c181068804102b8e9b060419300fc0ae2a08082f4020813a5410105a804102b9502,
  0x3f0274d8202114807e05715]))) (.fork (.tip (readGen [0x2854a8e9b5cb8a88] 9 138
  [0x26ca8202077007e0572804040d600fc0ae3608081aa020815474101031c04102b9502365410200b0008,
  0x7e0551b040422000fc0aa3a080835a0208154a01010618041])) (.tip (readGen [0xa0eaa36b8a86] 5 133
  [0x140208154a010107ec041026ca820209680820572a040404e01040aa2a080808401f815c6c1010078006,
  0xfc09d3608084]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x2e366ce9d50a0a88] 15 146
  [])) (.tip (readGen [0x2e54a8e9d50a0d88] 9 138
  [0x20815054101094c03f02a8a820212180820551d040423900fc0ae2a080846a02081546c1010444005]))) (.tip
  (readGen [0xa972e3aa0d86] 5 133
  [0xa8020813a54101051003f02a94020209a807e05728040408201040ae540808102020813a6c1010100009,
  0xfc0ae2a08083ba01f815c74101064804102b951d060418d010409d3608082]))) (.fork (.tip (readGen
  [0x2a3aa0d84] 2 130
  [0x4201f81546c101034003f02b94020205e007e04e9b04040b801040aa50080816a01f8150741010064007,
  0x7e0571504041cd00fc0ae3608082])) (.tip (readGen [0x283aa8d9b5cb8a88] 9 138
  [0x1f813a6c101090c03f026ca82020de00820552804041b600fc0ae54080836a02081546c101031c005])))) (.fork
  (.fork (.tip (readGen [0x283ab8d9b54a8a88] 14 144
  [0x5405fa802fcd817e540bf080007601040aa3a5418100d0002])) (.tip (readGen [0x2e366ce9d50a0a88]
  6 134 [0x408140010409d2a080813c01f815c74101019803f02a0e825c54102009c03e02a94025c54102009800b,
  0x7e0541d046ca82040bdae03095017ea00c13605f95030428005d403e0275715060415000f80aa3a09715,
  0xfc0aa5008d9504081e201040aa3a08083b001f8136b8a83020c800]))) (.fork (.tip (readGen
  [0x1d50a0d9b5cb8a88] 9 138
  [0x3674a830207a807e0572804040c901080ae3a08d9504080a701040a83a08080f401f8136541010174008,
  0x4102a8e8202110008204e9b04041ad01040ae5408082d201f01])) (.tip (readGen [0xa8ea836b8a86] 5
  133 [0x40414900fc0ae3a080828801f81546c1282a081020c01f815054101034c04102a0e825c6c102000800a,
  0x2a940202105007e0551d040420901040ae5008083fc020813a541010774041026ca82020eb807e0571b,
  0x41]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xa94283ab8d86] 3 131
  [0x1201f8154a010100ec0410274d820201b808205528040401c00fc0ae3a080803601f815c54101003c008,
  0x4102b94020209480820541b04040c1010409b2a08081])) (.tip (readGen [0xb8d9b50a152a3a74a8a] 5
  133 [0xfc0aa2a08082ee020815c54101057004102a0a8202093007e04da82a0c0820c01f8154741010244008,
  0x1f813654101086804102a8d8202108807e05728040420d]))) (.tip (readGen [0xa8ea836b8a86] 13 143
  [0xfc09d2a08084d2020815074101067404102a9402365410202b8003]))) (.fork (.tip (readGen
  [0x2e366ce9d50a0a88] 4 132
  [0xe6020813a54101023c04102a8e8202047008205528040408d00fc0ae3a08080c6020815c54101007c007,
  0x7e04d9504041e000fc0a83a08082])) (.tip (readGen [0xa0d82] 5 133
  [0xfc0aa3a0808324b80c15005f9d0304d8182100031a020815c74101020403f02a0e825c6c1020094006,
  0x7e05715040420900fc0ae5008e9b040819f])))) (.fork (.fork (.fork (.tip (readGen
  [0xa94283ab8a86] 7 135
  [0x20c00082055280474d82040bf008205528046ca82040a8807e0541d040414b5405f9503041000250008,
  0x820541b04041c3010409d3609715040819100fc0ae36080831001f815074d83])) (.tip (readGen
  [0xb8d9b54a8e9d50a0a8a] 10 139
  [0xaa0208136541010918041026ca820211080820552804040a501040ae54080813a01f8154741010160006,
  0x7e04daa2a0c084]))) (.tip (readGen [0x2a3a6d4285cb8a88] 7 136
  [0xd0020815c74101062403f02a9402020a6808204d95040414100fc0ae5008081b201f8154741010010006,
  0x1040ae3608083]))) (.fork (.tip (readGen [0x28367552a5cb8a88] 11 140
  [0x411fa80304d8182080033601f815c74101042c04102a94023654102040403f02b9402365410200bc005,
  0x7e057280474a82])) (.tip (readGen [0x2836b8a84] 2 130
  [0xaa020813a6c101073c04102a8e82020e6807e0571b040413600fc0a82a080817601f8150741010228007,
  0x820572804041f0010409b2a08083]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x2a3a754285cb8d88] 10 140 [0x7e0572a04040f701040ae2a0808150020815c7410100b4003])) (.tip
  (readGen [0xb8e9d54a9428366ca8a] 10 139
  [0x3f02a94020211d007e05415040422f00fc09d2a08082ce020813a6c1010398004]))) (.tip (readGen
  [0xa0eaa5cb8d86] 5 133
  [0xfc0ae2a080825a01f815ca8101024003f02a940202020007e0572a3a0c0804a020813654101007800a,
  0x1040ae54080834801f815ca812836081033e01f815ca8101053c03f02b8e820209f808204e9b0404135]))) (.fork
  (.tip (readGen [0xa8eae36a0a86] 13 143
  [0x2a08084a201f8154a0101047004102b952806040ae00fc0aa5008e95040807501040aa507418100cc005,
  0x10409b])) (.tip (readGen [0x6d4283a7552a5cb8a8a] 10 139
  [0x5c0208154a011d360810330020813a6c101033003f02b9402365410201bc03f02a9402365410200b4006,
  0x7e0571b04041c000fc0ae5408083])))) (.fork (.fork (.tip (readGen [0x283ab952a366ca88] 9 138
  [0x1f813a6c10108d404102a0a82020e580820551504041b500fc0aa3608081c201f81546c10101b8005])) (.tip
  (readGen [0x2a5cb8d9d50a0a88] 9 138
  [0x1f815c74101093003f026ca82020b4807e04d95040416800fc0ae5408080ae0208154a01010090005]))) (.fork
  (.tip (readGen [0x2854a8e9d5cb8d88] 9 138
  [0xfc0ae5008081dc01f815c5410103b4041026ca820206b007e05515040406101040aa5ca018100b0007,
  0x4102b940202088807e0551d04040f8])) (.tip (readGen [0xa0eae36a8a86] 9 137
  [0x28004102a9415060409f01040ae5408e95040809c01040ae5008e95040806101040aa3a54181015c015,
  0x2a05f82545410103d404102b951506040e701040a85454181039403f02a971506040e301040aa5ca0181,
  0x5405f9d02fca817e100037802101546ca83020d6807e04eaa2a0c08222021015ca012a2a08101f06c0bf,
  0x3a6ca8302122807e04e9b2a0c08486a80bf500609b02fca817e10003dc0208154a011b2a081038cb80c1,
  0x5ca011d3608104c801f815ca811d3608104be01f8154a011d3608104bc01f815ca811d2a081049601f81,
  0x2081])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x283ab8d84] 4 132
  [0xfe01f813a54101018c04102a94020201e80840571d040401f00fc09b2a080803a01f813a6c101004c00a,
  0xfc0ae50080829c01f815ca810104b003f02a8e8202092808205715040408f01040aa3a08080])) (.tip
  (readGen [0xa8ea836b8a86] 7 135
  [0x5054102063c03f02b9402547410205f0041026ca82020bc807e0541b040414b00fc0aa5054181043c00c,
  0x820552804041e501040ae5008e9b04081b100f809d546c18106c00420274d825054102068c03e02a8e82,
  0x41026d515060424d5c05faa030540182740c136060950304300092404102a8a820211880]))) (.tip
  (readGen [0x2e36a8e9d50a0a88] 14 144 [0x500609b030410002c0001]))) (.fork (.tip
  (readGen [0xb8d9b54a8e9d50a0a8a] 10 139
  [0x274a820205180820572a040409d00fc0ae5408080c4020815c74101017803f02a94025c7410200b8008,
  0x1f815c7411b2a081033001f81545410104515017ea00bf3605f9502fc20002a0041])) (.tip (readGen
  [0x7552a50a0d9b5cb8a8a] 13 143 [0xfc0a83a08084a201f815c74101067404102a9402365410200cc003]))))
  (.fork (.fork (.fork (.tip (readGen [0xb8d9b3a7552a50a0a8a] 12 141
  [0x46803f02a941d060411800fc0a83a08d95040810c00fc0aa5008e9504080fc5405f9b02fc10000c0007,
  0x1f813674a8302120007e05528046ca82040cd007e055283a54201])) (.tip (readGen
  [0x2836b8e9d54a8a88] 8 136
  [0x3a5418103c80410274d825c54102039003f02b950202059008404e9b2a0c08132020813a541010154016,
  0x2b8d823a54102061404102a8e95060417d010409d3609715040815900fc09d3609415040815301040ae,
  0x4081b900fc09b3a5418106c80410274d82505410206a403f0275715060419700fc09d50541810654041,
  0x40821401040aa5008e95040821201040aa5008e9b04081ed00fc0ae5008e9b04081ba00fc09d3609515,
  0x3a05f9b02fc20009740420275515060425201040a85c5418108ac04102a1715060422701040ae5009515,
  0x15017ea00c1]))) (.tip (readGen [0x2854a8e9d5cb8d88] 6 134
  [0x20ae807e0572a046ca82040a600820552e500c0828001f815ca010103a004102b950250741020098009,
  0x1f81546c10108c004102b951b060419301040aa2a08082da01f815474101057804102b8a82]))) (.fork (.tip
  (readGen [0xa0e9b5cb8a86] 8 137
  [0x6801f8154a010106a803f0274d82020b080820571b04040dd00fc09b2a08080da0208150741010014006,
  0x1040aa3608083])) (.tip (readGen [0xa8eae36a0a86] 10 139
  [0x8205528040409d00f809d505418101bc03f02a940202031008205728040405a00fc0ae507418100b800b,
  0x8204e9504041ef01040a85c54181044c03f02a941d060410000fc0aa505418103dc04102b94020205280,
  0x3f026ca820212380]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0xa0eae366ca86] 5 133
  [0x2a8e8202093007c0551d04a0d8204083007e04d95040404901040aa3608080840208154a010100f8007,
  0xfc0a82a08083d2020815c54101069003f])) (.tip (readGen [0xb8e9d50a0d86] 11 141
  [0x20815454101099804102a94020211f807e05715040423d00fc09d2a080833201f813a6c10103ec005]))) (.tip
  (readGen [0x6d4283a7552a5cb8a8a] 5 133
  [0xfc09d36080828801f815ca0101012c04102b950202025007e05528040401e01040ae50741810008009,
  0xfc0ae3608083f601f815c6c10107e803f026ca82020aa007e0571d0404149]))) (.fork (.tip (readGen
  [0xa8eae50a0d86] 3 131
  [0x4601f81546c10103440410274d8202060807e0571504040bd01040aa50080807002081507410100dc009,
  0x1f81505410107c804102b9402020b7007e05728040413001040a83608082])) (.tip (readGen
  [0xa0eae36a8a86] 10 139
  [0x3a6c12a2a0810478020815ca810106f403f02a940202050807e04e95040409d00f80a8545418101bc006,
  0x10409d3608084c001f01])))) (.fork (.fork (.tip (readGen [0x283ab8a84] 2 130
  [0x9e01f813a6c101022803f02b8d820204400820551d040407e01040aa5008080fa01f8136541010054006,
  0x1040a83608083])) (.tip (readGen [0xa0d9b5cb8a86] 8 137
  [0x28020815474101060404102b9402020be807e0541d0404161010409b2a080812c02081506c1010014006,
  0x10409d2a08084]))) (.fork (.tip (readGen [0xa0eae366ca86] 13 143
  [0x10409d2a0808206a80c1500609b0304a818210001fe01f81545410101d0003])) (.tip (readGen
  [0xa0e9d54a8d9b5cb8a8a] 7 135
  [0x2a0c0834602081506c101062004102b94023a6c102060003f02a941b06040dc00fc0aa505418101ac00d,
  0x500808366b80bf5405f9d0304a817e1000362020815ca012a3608103600208136a0a83020d4007e0542e,
  0xfc0ae5008e9b040824900fc09b2a08083d601f8154541010724041026d51506041b800fc0aa]))))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x6ce9d54a94285cb8a8a] 6
  135 [0x20815c6c101078803f02a0e82020a6007e0571d040404d010409b2a080804c0208154a0101000c005]))
  (.tip (readGen [0xb8da83a74a86] 5 133
  [0xd201f813654101074804102a0a82020d2007e05415040414f00fc0ae50080812201f8150541010240009,
  0x1f813a6c101087403f02a8e8202106807e05515040420300fc0ae5008083]))) (.tip (readGen
  [0xb8d9d50a0a86] 13 143 [0x4102a8e820208e007e0571d04041035005f9b02fc10000cc003]))) (.fork (.tip
  (readGen [0x2e3a7552a50a0d88] 6 134
  [0x3a09715040810700fc09d2a08081de0208154a0101020c041026ce95060404d01040ae3a6c181009800b,
  0x3a54181078803f02a0a82020ef008204e9b04041a700fc09d506c181068804102a151d060418e01040a8,
  0x7e05728040422900fc0ae])) (.tip (readGen [0xa8ea836b8a86] 10 139
  [0xfc0aa50080848801f813a5410108bc03f02a0e82020b3808204da82a0c0822601f813654101026c006,
  0x3f02a94150604255])))) (.fork (.fork (.fork (.tip (readGen [0x283ab952a366ca88] 6 134
  [0xe01f813a6c101036004102a8d820204f008205715040406a00fc0aa2a080809e01f8150541010110007,
  0x8404eaa360c0821a0210154a011d3608102])) (.tip (readGen [0xa8ea836b8a86] 10 139
  [0x8801f813a5410108bc04102a8d8202084807e04d95040409b00fc0aa3a08080f601f8136541010168009,
  0x1f815ca0101096403f02a0a820212b007e05528040424600fc0aa5008084]))) (.tip (readGen
  [0x2a3ab8d84] 9 138
  [0x6e020815054101077004102a0e82020ad807e05715040414300fc0aa5008081dc01f8150741010394006,
  0xfc0a83608084]))) (.fork (.tip (readGen [0xb94283a7552a366ca8a] 5 133
  [0x546c12e2a081033e01f013aa8d8302083007e04e9b04040d301040aa50080808402081506c10100f8007,
  0x7e0541504041fa01040ae2a080834202081])) (.tip (readGen [0x283a7572e36a8a88] 8 136
  [0x3180410274d820205900840572804a8a820403680820551d2a0c080ac020815ca0e83545410200ac019,
  0x5409415040815300fc09d545418103b004102b94025454102038003f02a971506040df00f80aa3654181,
  0x2b9502365410206c803f02b9502505410206a404102b9515060415901080ae5009515040815801040ae,
  0x76803f02b95023654102071404102b952806041ba00fc0aa5c5418106e403f02b9402365410206d0041,
  0x4a8a820411c007e0552e500c083da01f815ca010107b004102b95023a54102076c04102b94023a54102,
  0x21015ca811d3608104ba01f815ca811d2a0810494021013a6ca8302120807c04e9b]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0xa8eae366ca86] 10 139
  [0x3f02a941b06042555405fa802fcd817e540bf080011301040a83a08081cc020815054101026c004])) (.tip
  (readGen [0x2836a8e9d5cb8a88] 11 140
  [0x36020815ca012a3a0810332020815ca8101042c03f02b94023654102041003f02b950236541020298009,
  0x8205728040425b01040ae5409415040825701040aa5ca018109380410274d82020e080820572a3a0c083, 0x0])))
  (.tip (readGen [0x2a3ab8d9b50a0a88] 4 132
  [0x202081365410107cc03f02b8a820209f008204e95040412a00fc0aa50080811c01f8150741010234007,
  0x8205515040420c01040ae5008084]))) (.fork (.tip (readGen [0xb8d9b50a0e9d54a8a8a] 12 141
  [0x80411a00fc0aa5008e95040811800fc09d3654181043003e02a941506040fc01040a83a5418100c0007,
  0x1f8154a011d3608104cea80c1500609b0304a8182100037e01f813aa9415])) (.tip (readGen
  [0x2e50a0e9d54a8d88] 7 136
  [0x1f81505410106c404102a0d82020d4007e0571504041a300fc09d36080832801f8154a010101ac005])))) (.fork
  (.fork (.fork (.tip (readGen [0x2e36a8e9d50a0a88] 11 140
  [0x5ca8e8302080807e0552e500c081560208154b940302053008204e95040407201040a8547418100bc00d,
  0x3201f815ca8101045c03f02a94020208b00820552e2a0c0822aa80bf5005f9b02fca817e100020801f81,
  0x10409b2a08084b6020815ca811b2a08104b4020815ca811b2a081049c02081547411b2a08103])) (.tip
  (readGen [0x2836b8e9d54a8a88] 11 140
  [0x2a080821601f813a6ca83020558082055280474d8204054808204e9b2a0c0814c020813a6c101028800a,
  0x2131807e05528040426101040aa5008e95040825a00fc09d5054181095c03f02b8e95060419b00fc09d,
  0x3f02b9402]))) (.tip (readGen [0x7542836b8a86] 10 139
  [0x88020813a5410108e803f02a9402020b3808204e9b04040c801040a83a08080f601f8136541010160006,
  0xfc0aa3a08084]))) (.fork (.tip (readGen [0x283ab8d84] 9 138
  [0x3605f9502fc20003d404102a8e8202077007e0572a04040e700fc0ae2a08081c601f813a541010174005,
  0x15017ea00bf])) (.tip (readGen [0x1d54a942836b8a88] 7 136
  [0xd001f815c541010644041026ca82020bb00820571d04040f0010409d3608081280208154a0101024c006,
  0x1040a83a08083])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x2854a8e9d5cb8d88] 4 132
  [0x18020815ca810105c0041026ca82020a3007e05728040412501040aa3a080807e02081546c10100e8006,
  0xfc0ae2a08084])) (.tip (readGen [0x2a3a7542836b8a88] 9 138
  [0x5c7410105a403f02a8d820206a807e0551d046ca8204053808204d95040409c010809b5c5418100b0008,
  0x3f02b950202110007e05528040421700fc09d36080838e01f81]))) (.tip (readGen
  [0x2e36a152a3a74a88] 11 140
  [0x3f02a8a820208b007e0542e2a0c0822a020813654101042804102a8e82505410203ec004]))) (.fork (.tip
  (readGen [0xb8da83a74a86] 7 135
  [0x2a0c0835001f8150b8a83020d3007e05415040415f00fc0ae5008e95040809500fc09d505418100a000d,
  0x2fd50182a00c13a0609b0304a8182180037001f81546ca83020d8808205728046ca82040d8008205528,
  0x3a081049a020813a6c1282a081044801f815ca011d36081042601f81545410107ac03f02a8d82020e4ae,
  0x20815ca012a])) (.tip (readGen [0x2a3aa0d84] 6 134
  [0x3a05f9b02fc200064c03f02a8e825c5410205ec03f02a94025c6c102050003f02a0e825c6c1020098008,
  0x820572a040423001040ae3a0808452020815c5410107fc04102b94023a6c10206897017ea00c1])))) (.fork (.fork
  (.fork (.tip (readGen [0xa0d9d5cb8a86] 7 135
  [0x5074181024c0410274a8202042007e05728046ca820403380820551d040405400fc0ae3a6c181001000e,
  0x7e6c0c12a06084000b000820572a04040f101040ae5008e9b04080dc01040ae5008e9b04080c400fc0ae,
  0x54020815ca011d2a081044801f813ab8d83020d800820572a3a0c0830001f8150b8e83020be2a02fd401,
  0x1f815ca811d2a08104])) (.tip (readGen [0x2836b952a3a74a88] 9 138
  [0x20815454101096004102a0a820211a807e0551d040421500fc09d36080839601f8154541010608005]))) (.tip
  (readGen [0xa94283ab8d86] 8 137
  [0x2a0e82020a100820572804040e400fc0aa5008081c401f813a5410101a003e02a94025c7410200ac008,
  0x7e04e9b040422700fc0ae5008082b2020815c54101054c03f]))) (.fork (.tip (readGen
  [0xa8eae50a0d86] 5 133
  [0x3aa8d83020cf80820572804a8e82040c6807e0541b040417100fc0aa5008081ae01f815c54101034c007,
  0x7e05415040421b00fc09d36080834202081])) (.tip (readGen [0x283a74d9b5cb8a88] 6 134
  [0x2fc10006bc03f02a171506041a000fc0ae5008e9b040817b01040a83608081b601f8136541010248007,
  0x7e0572804a8e820412400820551b04041fc5c0609d]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x2a5cb8d9d50a0a88] 13 144 [0x1040ae3a080815e01f815ca810100cc002])) (.tip
  (readGen [0xb952a3aa0d86] 8 137
  [0x70020815ca010108d804102b94020211a008205715040423301040ae54080832e01f81546c10103b0007,
  0x7e05515040424101040aa3a08084]))) (.tip (readGen [0x1d50a0d84] 4 132
  [0x20815c54101082003f02a0e82020c6007e0551d04040be00fc0ae36080803e020815c74101004c005]))) (.fork
  (.tip (readGen [0xb8ea836a8a86] 9 137
  [0x3cc04102a8d823a54102035803f02a8e9506040c900f80ae5408e9b04080a000f809d36541810184013,
  0x7e0572a0474d82040ad007c04e9b04a8a820407c0082057280474d82545410303d403f02b95023a54102,
  0x2e01f8154b8a830210a807e057280474d82040f7007e057280474d82040de00820572a0474d82040dd80,
  0x5c01f815ca81282a081045801f815ca81282a081045001f815ca011d2a081044001f015ca811d2a08104,
  0x2e02fd40182740bf3605f840013200820572a0474a820412c00820572a2a0c084])) (.tip (readGen
  [0x283a7552a36b8a88] 9 138
  [0x1f815454101072c03f026ca82020dd807e0552804041b501040a8360808356020813a6c1010608005])))) (.fork
  (.fork (.tip (readGen [0xa0eae36a8a86] 12 141
  [0x40562a0305401826c0c12a06084000552e03054017e6c0c12a060840003980820572a3a5420100c800b,
  0x40811b00fc0ae5408e9504081183605f1502f812a2a08081fc01f0154b8a830207e007e055280474a82,
  0xfc0ae5408e9b0408267010409d3654181093c04102a972806041bf01040ae5408e95])) (.tip (readGen
  [0xa8eae366ca86] 7 135
  [0x10409b2a0808296b80bf500609d0304a8182100021c01f8154a010103a403f02a8e825c5410200a0008,
  0x7e0541d04b8a82040d400820541b04b8a82040ca00820551d04a0d82040c7807e054150404179]))) (.fork (.tip
  (readGen [0x28367552a5cb8a88] 9 138
  [0xd2020815ca0101059003f02b8e8202079807e0572a04040c9010409b2a08080b2020813654101009000a,
  0x10409d2a080845c01f815c74101085c03f0274d82020d6007e0571d040418401040aa5008082])) (.tip
  (readGen [0x2a3aa0d9b5cb8a88] 4 132
  [0xf20208154a010107d404102b9402020fa00820572804041f301040a82a080826201f8150741010118009,
  0x2081546c101086403f02b940202105807e04d95040420100fc09d3608083]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0xb8d82] 1 129
  [0x3e02081506c10102e8041026ca8202043007e0541d040401000fc0ae2a080801a01f815474101002c006,
  0x1040ae5008082])) (.tip (readGen [0x2a3a7542836b8a88] 6 134
  [0x5454181043404102a1515060410700fc0aa2a08081b0020815ca8101014c03f02a8e825c6c102000c00d,
  0xf602081547411b2a08102ea0208154a012e360810298020815c741010514041026d7150604140010409b,
  0xfc0aa5008083fe01f813a54101077c03f026ca82020ec0082055283a0c082]))) (.tip (readGen
  [0xa152a3a74d9b5cb8a8a] 12 141
  [0x10409b50b8a840208d007e0572804a8d8204086007e0551d046d41506080fe010409b545418102b0007,
  0x4102a8d823a5410209a003f02a151b060424f00fc0a83a0951b040819c]))) (.fork (.tip (readGen
  [0x7542836b8a86] 3 131
  [0x9c020815c6c10104dc03f026ca8202046007e05528040408b00fc0ae3a080808a01f813a5410100d8008,
  0x3f02a0e8202103007e04e9b04041d000fc0aa3a08083])) (.tip (readGen [0x2a50a0e9b5cb8a88] 9 138
  [0x5a020815ca010106b004102a0e82020c3008204e9b040416400fc09b2a08082b60208136541010394007,
  0x820541b04041c601040aa5008083])))) (.fork (.fork (.fork (.tip (readGen [0x1b50a0e9d5cb8a88]
  6 134 [0x5ca0101036c0410274d8202029007e0551b040405001040ae3a08d95040802700fc0ae5074181000c00b,
  0x360c0835e020815c6c1282a0810340020815ca8101061c04102b8e9b060417b010409b2a08082bc01f81,
  0x820551d04b8d8204124007e0542e])) (.tip (readGen [0x2a3ab8d9b50a0a88] 9 138
  [0xb00208154a0101092c0410274a82020dd807e04d95040418201040aa3a080812e0208150541010088006,
  0x10409b2a08084]))) (.tip (readGen [0xa8e9b5cb8a86] 7 135
  [0x3605f9502fc200036404102a8e82365410200a004102b94023654102008003f02b94025474102001000a,
  0x6c404102a0d95060419401040a83a080831001f815c6c101052c04102a9402365410203a950182a00bf,
  0x820541b04041e701040a83a6c181]))) (.fork (.tip (readGen [0x1d50a0d9b5cb8a88] 11 140
  [0x2a081047ea00c13606082000cc808204d9d2a0c081f601f815c74101032c04102a9402365410200bc006,
  0xfc0aa3a08084b60208154a011d])) (.tip (readGen [0x2e54a8da83a74a88] 9 138
  [0x410274d8202129807e0572804041cb00fc0aa2a080836c02081546c101027c004]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x754285cb8d86] 8 137
  [0x7e0571d04040e201040ae2a0808130a80c1500609b0304a8182100005601f815474101008c004])) (.tip
  (readGen [0xa972e3aa0d86] 8 137
  [0x5a020815ca010108ac04102b940202113807e0571d040419700fc09d2a08082ca020813a6c1010390008,
  0x4102b8a820212e807e0572a040423801040aa5008084]))) (.tip (readGen [0xb8d9b50a0e9d54a8a8a] 5
  133 [0xba020813a54101075c04102b8a82020aa008205528040412d01040aa2a080812201f81505410100f8008,
  0x3f02b940202101808204d9504041fa010409d3608083]))) (.fork (.tip (readGen [0xa0eae36a8a86] 13
  143 [0x5408e9504080af01040ae5408e9504080ae5c060aa02fce817e540bf080007501080aa3a5418100cc004,
  0xfc0ae])) (.tip (readGen [0x2a50a0e9b5cb8a88] 9 138
  [0x6c01f815c6c10106ac04102a0e82020c3008204e9b040416600fc09b2a08081ca0208154a0101031c006,
  0x1040a83608083])))) (.fork (.fork (.tip (readGen [0xa0eae54a8d86] 7 135
  [0x406f2e02fd50182740c13606115030428001ac03f02b8e82546c10200a803f02a0e82546c10200a000e,
  0x3a6c102065803f02a94023a6c102065003f02a8d82020af808204e9b04b8a8204087807e0572804a8d82,
  0x89804202a8e9b060422401040a82a080839202081546c1282a081037002081545410106cc04102b9502,
  0xfc0ae5008e9b040823200fc0aa3a6c181])) (.tip (readGen [0x7552a5cb8d9b50a0a8a] 7 135
  [0xd6020815ca811b2a08102c0020815c741282a081021c02081365410103c403f02b9402365410203c000b,
  0x5ca011d2a081035001f813a6ca83020c4807e0571d046ca82040c0007e0571d040417900fc0aa5008082,
  0x8204d9d2a0c0845401f815c7411b2a08103d001f81]))) (.fork (.tip (readGen [0xa152a3ab8d86] 8
  137 [0x84020815ca010103b004102b8a8202075808204d9504040d400fc0ae54080804601f8154a01010084009,
  0x2081546c10108d804102a8a82020ed00820551d040415800fc0aa5008082])) (.tip (readGen
  [0xb8d9b50a0e9d54a8a8a] 7 135
  [0x5054181043803f02a971506040de01040aa3a54181025404102a0d95060409400fc09d5c54181008000d,
  0x3654101070c03f0274d95060418000fc09d2a08082f201f8154a0101055804102a94150604151010809d,
  0x10409d3609715040822a010409d3609515040821300fc0ae5008083d602081])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x754285cb8d86] 3 131
  [0x6e01f815c6c10104c803f02a8e8202092008205715040408c00fc0ae3a080803801f8154a0101006c007,
  0x7e0541d040413d00fc09b2a08082])) (.tip (readGen [0x2854a8e9d36b8a88] 6 134
  [0x547410206bc04202a8e8250541020680041026ca82020ae807e0541b040414800fc09b50541810434007,
  0x2e02fd50182a00c13a0609b0304a8182180049002081546c101087003f02b9402]))) (.tip (readGen
  [0x2854a8eae366ca88] 13 144 [0xfc0aa3a08081fe01f81545410102b8002]))) (.fork (.tip
  (readGen [0xa8eae36a0a86] 10 139
  [0x3002081545410104480410274a8202050807e05528040409d01040ae50080813601f815074101016c006,
  0x10409b2a08084])) (.tip (readGen [0x7542836b8a86] 13 143
  [0x3f02a9402020ce807e04d95040410300fc09b3a5418103fc03f02a8e82365410202b8004])))) (.fork (.fork
  (.fork (.tip (readGen [0x2a3ab8d9b50a0a88] 11 140
  [0xfc0aa50080822e01f815ca0101045803f026ca8202085a802fca817e08001560208150741010170006,
  0x3f02a94150604119])) (.tip (readGen [0x2a3a7542836b8a88] 12 142
  [0x10409d2a08084ce01f8154741010668041026d515060411a010409b2a080823001f8154a01010430005]))) (.tip
  (readGen [0xb8d9b50a0e9d54a8a8a] 10 139
  [0x54a011d2a081015001f813a54101029403f02a940202051807e04e95040405a00fc0ae3a5418100b800a,
  0x274d8202131007e04e9b040422f01040ae5008083de020813aa0a83020898084055282a0c081ec01f81, 0x3f])))
  (.fork (.tip (readGen [0x2a3ab8a84] 9 138
  [0x20815c6c1010618041026ca82020a1807e0541b04040f301040aa5008081aa01f8154741010018005])) (.tip
  (readGen [0x2e36a8e9d50a0a88] 9 138
  [0xdc020815ca8101027004102a94020204d008205728040406100fc0aa3a08080ba01f815474101015c00c,
  0x404245010409b2a0808440020813a5410107b804102a9402020ee008205515040411100fc0aa2a08081,
  0x3f02b950202126008204d95]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0xb952a3aa0d86]
  5 133 [0x1040aa5c74181063403f02a8d82020ae007e0572804040d701040aa3a080810201f813a6c101010c008,
  0x20815c54101084404102a8a82020fb007e0572a0404192])) (.tip (readGen [0x2e3a75428366ca88] 11
  140 [0xfc0aa2a08084c2a80c15005f9b02fca8182100047a01f813a54101032c03f02a94023a6c10201c0004])))
  (.tip (readGen [0x6d52a3a754285cb8a8a] 5 133
  [0x5ca8101051c03f026ca820209f807e0551d046ca8204012807e0571d040401e01040a854741810008008,
  0x3f02b8d8202105007e0571b04041e301040aa50080829202081]))) (.fork (.tip (readGen
  [0x2e50a0d84] 2 130
  [0x5c01f81506c10104800410274d820205f80820551d04040bc01040ae2a080817602081507410100d4007,
  0x7e0541504041f000fc0ae5008082])) (.tip (readGen [0x2e36a0e9d54a8a88] 9 138
  [0x7801f815ca010106ec041026ca82020db007e0541504040e500fc0aa2a080813e01f813a541010268007,
  0x8204e9b040425e01040aa5008083])))) (.fork (.fork (.tip (readGen [0xa0d9b5cb8a86] 10 139
  [0x4102a8e820210c007e04e9b04040ce01040a83a0808194020815ca010101ec004])) (.tip (readGen
  [0xb8d9b50a0e9d54a8a8a] 7 135
  [0x505418105440410275715060414100fc09d5054181043803f02a8e950604095010409d5c541810080018,
  0x62403f0274d95060418000fc0a83a5418105d804102a94025c54102055c04102a1715060415200fc0aa,
  0x1040aa365418106c003f02a171506041a800fc0aa50541810698041026d41506041a300fc0ae3654181,
  0x3a54102076403f026ca82020e1807e0572a04041c200fc0ae500951504081b801040ae5008d9504081b1,
  0x8204eaa2a0c0849a020813a6c12e2a081045401f813a6c12a2a0810426020815ca010107ac04102a9402,
  0x3f0274d820212e00]))) (.fork (.tip (readGen [0x283ab8d84] 11 140
  [0x2a0810202a80c1500609b0304a818210001fab80bf5405f9d0304a817e10001f601f81545410101c8007,
  0x7e04e9b04a8a820413300820542a2a0c0837c01f81547412e2a081022a020815ca811d])) (.tip (readGen
  [0x283a7552a36b8a88] 6 134
  [0x4b8a82040c9808404e9b04a0a8204083807e05528040404f00fc0a836080809801f815454101011000b,
  0x210e007e0572804041fc010409b2a08083d401f815ca012a36081035e0208150b8a83020d1007e04e9b,
  0x10809d546c18109200410274d82])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0xb8a82] 10 139 [0xfc0aa3a08d95040811301040a83a080819002081506c10101ec003]))
  (.tip (readGen [0x2836b8a84] 4 132
  [0x10020815ca0101081c03f02a8e82020fa007e04e9b04041d1010409b2a08082e601f815c74101011c008,
  0x3f0274a820210700820551d040420b01040a83a08084]))) (.tip (readGen [0xb942854a8e9d366ca8a] 6
  135 [0x3f02a0a8202124007e0551d04041a001040a836080821a02081546c101041c004]))) (.fork (.tip
  (readGen [0x1b5cb8a84] 2 130
  [0x2081506c10107c003f02b94020209b008204d95040412001040a83a0808110020815474101021c005])) (.tip
  (readGen [0xa8e9b5cb8a86] 10 139
  [0x3f02a0d820210c007e04dae2a0c0822601f8154a0101042004102a0e82365410201bc004])))) (.fork (.fork
  (.fork (.tip (readGen [0x7552a50a0d9b5cb8a8a] 5 133
  [0xc201f815ca0101051003f0274a8202041008204d95040406401040aa5008080a2020813a6c101012c007,
  0x820541d04041fe00fc0ae3a08083])) (.tip (readGen [0x2a3a7542836b8a88] 11 140
  [0x2a971d0604199010409b54541810464041026ca820208b807e04daa2a0c0822a01f8154a0101042c00a,
  0x5c05faa0304e8182540c1080025a01040a85454181095d5017e6c0bf040024e00f809d545418108f403f,
  0x1040ae5408e950408266]))) (.tip (readGen [0x6d42854a8e9d5cb8a8a] 5 133
  [0x26ca82020ae007e0572a040414900fc0ae50080828e01f815c6c1282a081020c0208154741010128007,
  0xfc0ae36080843401f81546c10107d8041]))) (.fork (.tip (readGen [0x1b50a0e9d5cb8a88] 9 138
  [0x2b9402365410203d403f02a8e820206b00820571b04040cd00fc09d36080819201f815ca0101031c006,
  0x20815ca810106b0041])) (.tip (readGen [0xa0e9d54a8d9b5cb8a8a] 10 139
  [0xfc09b2a08083de01f8154a0101072004102b9402020e0007e0551b04040ce010409b505418101bc007,
  0x410274d8202123808204e9b0404218]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x1d54a94285cb8d88] 7 136
  [0x20815c6c101064403f02b8a82020bb00820571d040415201040a83a080828201f8154a010100a8005])) (.tip
  (readGen [0xb8e9d50a0d86] 8 137
  [0x6c020815ca810108b404102a940202113808205715040421600fc09d2a08082c6020813a6c1010388006,
  0x1040aa3a08084]))) (.tip (readGen [0x2854a8eae366ca88] 6 134
  [0x20b9008205415040415d00fc09b2a0808290b80bf54060a802fce8182100021a01f81546c1010360008,
  0x1040a83654181092003f02a8e825c54102069404202a8e82506c102068003f02a9402]))) (.fork (.tip
  (readGen [0x2a3ab8d9b50a0a88] 12 142
  [0xfc09d2a080837e01f8154a0a830208d007e055280404118010409b2a080821801f81507410100c0005])) (.tip
  (readGen [0xa0eae366ca86] 8 137
  [0x4a01f81505410106e404102a9402020d4808204d9504040dd00fc0aa3608080d802081507410100a4006,
  0xfc09d3608084])))) (.fork (.fork (.fork (.tip (readGen [0xb8d9d50a0a86] 7 135
  [0x7e0551b0474a8204035aa03054017e6c0c12a0608400033807e0551d040405f01040ae3a5418100a8011,
  0x40780082057280474a820406f007c04e9b2a0c0818801f815ca0e830204a80840571d046ca820404980,
  0x507411b2a08102f801f815ca810105ac04102b9402365410205800410274a82020af807e05528046ca82,
  0x8404d9d2a0c0844c01f813674a8302112007e04ea82a0c0837001f815c7411b2a08102fc02081])) (.tip
  (readGen [0x2e3a7542836a8a88] 12 142
  [0x3f02a94020213400820572a040426700fc09d2a080849e01f813a6c10101cc004]))) (.tip (readGen
  [0x7552a50a0d9b5cb8a8a] 10 139
  [0x1040a83a0808430020815c74101059c04102a940202065007e04d9d2a0c080de020813654101016c007,
  0x7e0541d040425900fc0aa5008e95040823c]))) (.fork (.tip (readGen [0x2a50a0eae366ca88] 11 140
  [0xfc0aa5008e9b040823d00fc0a82a0808144a80bf5005f9b02fca817e10000e0020813a541010170004])) (.tip
  (readGen [0xa8ea836b8a86] 7 135
  [0x2a081012a01f8154a0e8302049807e0572a0404054010409b5c54181008004102a8e825c6c1020010011,
  0x60004102a971d060416001040a83608082960208136b8a83020a080820542e360c081b202081547411b,
  0x5405f95030410007a003f02b9402020f3807e04e9b04041c3010409d360941504081a35405fa80304100,
  0xfc09d2a08084b801f8154b8a83021190082055150404231])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x2854a8eae366ca88] 4 132
  [0xa020815474101023c04102a8a8202047007e05715040407f00fc0aa3a080807801f81546c10100e4007,
  0x7e05415040420c00fc0a83608082])) (.tip (readGen [0x2e3a75428366ca88] 9 138
  [0xfc0aa3a08084a8020815c5410108ec04102a940202114008204e9b04040e3010409d3654181029c006,
  0x7e05515040425f]))) (.tip (readGen [0xa8eae36a0a86] 12 141
  [0x40860082055283a0c08204020813aa941508040fe540609b030410002b003f02a94023a5410201cc00a,
  0x3654102093c03f02a0e823654102067003f02a942e2a100823401f815ca94030208c007e05728046ca82,
  0x10409b3a5418109a003f02a9402]))) (.fork (.tip (readGen [0x2e36a0a84] 9 138
  [0x20813a54101027c04102a8e820204d007e05728040409700fc09b2a08080f401f815074101015c005])) (.tip
  (readGen [0xa8e9d50a0d86] 8 137
  [0x20815ca810108d804102b8e8202116808205528040419700fc0ae2a080830601f815c6c101008c005])))) (.fork
  (.fork (.fork (.tip (readGen [0x1d5cb8d9b50a0a88] 9 138
  [0x9201f815c74101025c03f02a8e8202030807e05728040405d00fc0ae5408080b201f815ca0101015c007,
  0x7e04e9504040f800fc09b2a08081])) (.tip (readGen [0x2a3ab9428366ca88] 11 140
  [0x8208004ae02081507412e2a081047e0208154a0d830208c808205415040410b01040a8365418102ac005,
  0x2e02fce81]))) (.tip (readGen [0x283ab8d9b54a8a88] 8 136
  [0x20628082055280474a820404c807e04e95040406000fc0a83a09515040802900fc09d5c54181008c013,
  0x8204eaa2a0c081d60208154a012e2a08101c801f8154b8a8302071007e0552e2a0c081c001f81546ca83,
  0x46ca82040e2807e04e9b2a0c0830601f8154b8a83020ac007e0542a2a0c082a6021013aa8a830208800,
  0x10409d3609715040822d010409d36095150408225500609b02fc10007b404102b9502020f6008205528,
  0xfc0aa5008e9b040825d]))) (.fork (.tip (readGen [0x6d42854a8e9d5cb8a8a] 10 139
  [0x2a8d8202111007e0551d04041ae00fc0ae36080821201f815ca0101042003f02b9402365410203dc005, 0x3f]))
  (.tip (readGen [0x2e366d4283a74a88] 4 132
  [0x402081365410107e00410274a82020b9807e05715040414e00fc0aa2a080825401f815054101023c008,
  0x3f0274d8202107007e0551d040420c01040ae5008084]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x2e3a75428366ca88] 4 132
  [0x1c020813a54101078004102b8a8202040007e04e9b040403c00fc0aa3a080807201f8154a0101005c006,
  0x1040a82a08084])) (.tip (readGen [0x2e54a8e9d50a0d88] 9 138
  [0x20815c54101095003f02a8a820212280820551d040423b00fc0aa50080846e01f81546c10103b8005]))) (.tip
  (readGen [0x6d4285cb8a86] 3 131
  [0xc01f815c6c10107c403f026ca820209e807e0571d040413b00fc0aa3a080827201f81507410104dc006,
  0xfc0ae3608084]))) (.fork (.tip (readGen [0x283a74d84] 2 130
  [0x5c01f815c6c101049c04102a8e8202068007e0572804040bf01040aa36080817002081506c10102dc007,
  0x7e0571504041cf00fc09d3608082])) (.tip (readGen [0xa0e9d54a8d9b5cb8a8a] 10 139
  [0x10409d3608084b2020815ca010106dc03f02a8d8202067007e04d9504040a100fc09b505418101bc005])))) (.fork
  (.fork (.tip (readGen [0x283ab8d9b54a8a88] 15 146 [])) (.tip (readGen
  [0xb8d9b3a7552a50a0a8a] 8 137
  [0x26ca82020bf808204e95040415300fc0aa50080813001f815c7410101a003f02a94025c5410200ac006,
  0x20815074101076c03f]))) (.fork (.tip (readGen [0xa0eae366ca86] 11 141
  [0x7e0551d040411901040ae2a08081fa01f81545410102a4003])) (.tip (readGen [0x2836a8e9d5cb8a88]
  6 134 [0x365410105b403f02b951b060414c00fc0ae5409415040810701040aa3a08080a401f813a6c101014000a,
  0xfc0aa2a080846001f815ca8101087004102b9502020ff807e0572a04041e600fc0ae5008083c802081])))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xa8eae366ca86] 3 131
  [0x1f815c54101048c03f02a0a8202091007e0541b04040bd00fc0aa50080802c020815074101003c005])) (.tip
  (readGen [0xa0dae3a74a86] 5 133
  [0xfc09d2a080841201f813a6c10107a403f02a8a82020ee808204eae2a0c0831a020815c541010204008,
  0x1f815ca0101087403f02a8e8202108807e05415040420f]))) (.tip (readGen [0xa8eae366ca86] 8 137
  [0x9401f81507410106a404102a0d82020ca807e04d95040411e01040aa50080822001f81547410100a4006,
  0xfc0a82a08084]))) (.fork (.tip (readGen [0xb8d9b54a8e9d50a0a8a] 5 133
  [0x40412d01040aa2a080824c02081506c12a2a081020c01f815ca810101a404202a8e825c541020094009,
  0x8204d9504041e300fc0aa5008082ee02081547410105d004102b8a820209f808204e95])) (.tip (readGen
  [0x2e50a0d84] 7 136
  [0x20815074101089003f02a8e82020ca007e05715040418f00fc0a82a08082f801f81506c10100a0005])))) (.fork
  (.fork (.fork (.tip (readGen [0x283aa8d9b5cb8a88] 6 134
  [0x3a6c101014c04102b94020202800820572a040404f00fc0a8546c181013403f02b8e82546c102000c00a,
  0x7e04d95040420400fc0aa5008083f801f8136a8a83020a8007e0551b04040db00fc0aa2a08080d402081, 0x0]))
  (.tip (readGen [0x2a3a7542836b8a88] 12 142
  [0x208154a0101094004102b950202127807e0551d040419a00f809b2a080823601f81365410102b4005]))) (.tip
  (readGen [0xa0e9d5cb8d86] 5 133
  [0xfc0ae50080829e01f815c54101024403f0274d8202040808204e95040406501040ae5074181009400a,
  0x1f815c5410107a404102a171b060419f00f80ae3a6c181063403f02a8e82020ae007e0572a0404154]))) (.fork
  (.tip (readGen [0x283a74d9b5cb8a88] 11 140
  [0x26d51506041be01040a83a6c181066403f02a8e8202085008204da82a0c081f601f815ca0101033c005, 0x3f]))
  (.tip (readGen [0x2a3a7542836b8a88] 4 132
  [0x10020815ca810107d40410274d82020ea007e0571b040413a00fc09b2a080811c02081545410100e4007,
  0x7e05528040420b01040aa3a08084]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x7552a5cb8d9b50a0a8a] 11 141
  [0x41026ca82020cd80820571d04040ab00fc0aa50080806201f815ca010100bc004])) (.tip (readGen
  [0xa972e3aa0d86] 10 139
  [0x5ca010108f804102b8a8202117807e04e9504040cc010409d365418100b803f02a94023a6c10200b4006,
  0x1040ae2a08084c401f81]))) (.tip (readGen [0xa0d82] 3 131
  [0xdc020815c6c10104f403f02b8e8202099807e0541d040413200fc0aa3a080826001f815ca010104bc008,
  0x4102b8a8202103008204e9b040416f01040aa3a08082]))) (.fork (.tip (readGen
  [0xb8d9b54a8e9d50a0a8a] 14 145 [0x10409d2a08080ec01f81547410100d0002])) (.tip (readGen
  [0x1b50a0e9d5cb8a88] 11 140
  [0x3601f815ca011d360810332020815ca011b2a08101fa01f815ca011b2a08101f6020815c6c101033c006,
  0xfc0aa36080838201f815ca811d3608103])))) (.fork (.fork (.tip (readGen [0xa0eae366ca86] 10
  139 [0x3f0274d820211d007e0551504041bd01040aa5008081cc020813a541010160004])) (.tip
  (readGen [0x2a3aa0d84] 4 132
  [0x16020815474101063003f02b8d82020b800820572804040d200fc09d36080818601f815ca810100e8006,
  0xfc0ae2a08084]))) (.fork (.tip (readGen [0xa152a3ab8d86] 10 139
  [0x208a007e0551d04040fa5405fa802fcd817e540bf08000f701040aa2a080813a01f8154541010188005,
  0x3f02b8a82])) (.tip (readGen [0xa0eae36a8a86] 10 139
  [0x9001f01545410103e803f02b950202051807e0552804040a101040ae5008080e201f813a541010188009,
  0x1f813a6c101099403f0274d8202130007e0552804041ef010409b2a08083])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0x283a6d52a5cb8a88] 6 134
  [0x3a6c101051403f02b8e823654102050003f02b95020206d80820571b040404f00fc0aa5ca01810134009,
  0x8205528040418700fc09b2a08082aa01f815ca811b2a08102a001f8154a012e3a081029801f81])) (.tip
  (readGen [0xa0d9b5cb952a3a74a8a] 7 135
  [0x1040a85c54181043c03f02a8d82505410203a804102a0d82545410203640420274d82505410201ac011,
  0x6e00410274d82545410206c404102b95025054102065803f02a9415060419401040ae50095150408180,
  0x2a8e825054102089804102b94025474102084c03f02a8a82020f3808204e9b04041c900f809d546c181,
  0x7e0572804a8d8204126807e0572804a8a8204124807e057282a0c0846401f815ca010108c403f]))) (.tip
  (readGen [0x2a3ab8a84] 9 138
  [0x3f02a0d820212c007e0541d04041ab00fc09b2a08080440208154741010018004]))) (.fork (.tip
  (readGen [0xa0eae366ca86] 7 135
  [0x1040aa5008d95040809400fc0aa3609715040806b010409d5c5418100a804102a0e825c5410200a000f,
  0xfc020815c54101057c03f02a8a82020ab280304d817e08002a202081547410103a404102a0e950604095,
  0x4b8a8204112008204e9b04a0a8204109807e057282a0c0837001f815074d83020c7807e04e9b2a0c082,
  0x8204e9b04b8a8204113007e04e9b])) (.tip (readGen [0xb94283a74d86] 5 133
  [0x546c10106857017ea00bf3a0609b02fc200067c04102b94023a6c102063404102a8e825c541020418006,
  0x7e0541504041d201040a836080834801f81])))) (.fork (.fork (.fork (.tip (readGen
  [0x2a5cb8d9d50a0a88] 11 140
  [0x2a081033201f815c74101045d401826c0bf040010100fc0ae5408e9504080fb00fc0aa5ca018100bc005,
  0x1f815ca811b])) (.tip (readGen [0xa0d9b5cb8e9d54a8a8a] 10 139
  [0x1f8154a0101098003f0274a820212c807e05728040422f010409d2a0808430020813a6c1010284005]))) (.tip
  (readGen [0xa0e9d5cb8d86] 7 135
  [0x3a05f9b02fca817e10001bc01f813a6c101021004102b94023a54102019c04102b8e8236541020010011,
  0x3654181058003f02b9402020af80820552e500c082ae020815ca9403020a900820572a3a0c08282a80bf,
  0x4109807e0551504041c201040ae365418106c003f02b941506041a600fc0ae5408d95040818900fc09d,
  0x2081547412e2a081049a01f815474d830211900820572a0474d8204115007e04e9b04b8a82]))) (.fork (.tip
  (readGen [0xa0e9d5cb8d86] 8 137
  [0xc8020815ca0101038804102b94020207000820571504040df010409b2a080818c01f813a541010158007,
  0x820551d04040ec00fc0ae5408081])) (.tip (readGen [0xa0d9b5cb8e9d54a8a8a] 7 135
  [0x20ca007e04e9b04a0a82040a9007e0541d2a0c081e002081506c11d2a08101b201f8154a010102c400e,
  0x7e04e9b04041eb00fc09d2a08083ce01f813a6c12a2a0810370020813a6c1282a081035001f813aa0a83,
  0x212e007e057280474a82041248082057282a0c0845401f8154a0a830211200820572804a8a820410980,
  0x3f02b9402]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x2a50a0eae366ca88] 6 134
  [0x2081505410107a803f02b8a82020d3807e0541d040417200fc0aa50080813c01f8136541010130005])) (.tip
  (readGen [0x2e3a7552a50a0d88] 11 140
  [0x5c54102095d7017ea00c13a06095030420008fc03f02b94023a54102066c04102a94023a6c10203f4005,
  0x1f815054101098c03f02a0e82]))) (.tip (readGen [0xa8ea85cb8d86] 5 133
  [0x2b8a82020bb80820572a040415c01040ae3a08082a801f8154a010104fc04102a0e8236541020008007,
  0x1040ae2a08083ae020815c6c101064803f]))) (.fork (.tip (readGen [0xa8e9d50a0d86] 5 133
  [0x140208154a0101064804102b8d820209f807e0571d040413501040ae5408081ae020815ca81010214006,
  0x1040ae2a08084])) (.tip (readGen [0x2e36a0e9d54a8a88] 12 142
  [0xfc09d3608084d0020815ca010106fc04202a941506040fe00fc09d2a080815801f8154a010101cc005])))) (.fork
  (.fork (.tip (readGen [0xa152a3ab8a86] 3 131
  [0x2081506c101081403f02a8e82020e8007e0551b04041ce00fc09b2a080802c01f815c6c1010050005])) (.tip
  (readGen [0x7542836b8a86] 8 137
  [0x1040aa3a08083060208154a010105fc03f02b8e82020b1808204d950404098010409b5c5418100ac006,
  0x8204e950404216]))) (.fork (.tip (readGen [0x283ab8d84] 13 144
  [0x7e0571504040ff00fc0aa2a08080ea020813a5410100cc003])) (.tip (readGen [0x2a3aa0d9b5cb8a88]
  6 134 [0xfc09b2a08082f002081506c101052803f02a0e8202077807e055280404053010409d506c181013400d,
  0x3a0c083c401f813a541010778041027551b06041af00fc09d360941504081a201040aa3a09415040818e,
  0x1f815ca012a36081049001f815ca0101087004102b9402020ff807e0542e])))))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xa8e82] 1 129
  [0x2081506c10102d004102b8a820203c00820571b040400b01040aa5008080120208150741010020005])) (.tip
  (readGen [0xa8eae36a0a86] 5 133
  [0x602081365410107f804102b9402020eb807e05728040417700fc0aa5008080d201f8150741010190008,
  0x41026ca820210d808205515040420d010409d2a08084]))) (.tip (readGen [0x2a5cb8d9d50a0a88] 12
  142 [0x4102b8e820208d80820572a04041025005f9b02fc10000c8003]))) (.fork (.tip (readGen
  [0x2e3aa0d84] 6 134
  [0x21080082057280474d82040d28082057280474d82040a8007e04e95040405201080ae3a6c181009c008,
  0x820551d040423001040ae540808452a00c13a05f1b02fc180088c03f02b8a82])) (.tip (readGen
  [0x2a3aa0d9b5cb8a88] 9 138
  [0xa601f8154a0101090c03f02a0d82020c3007e05728040418200fc0a83a08082cc01f8136541010268007,
  0x8204e95040425e01040aa2a08084])))) (.fork (.fork (.fork (.tip (readGen [0xa0eae54a8d86] 5
  133 [0x274d8202042807e05515040404e00fc0ae50080808601f815c54101010804102b8e82546c102009400b,
  0x1040aa5008083420208154a0d83020cf80820551b040414f00fc09d3608081ae02081546c101024003f,
  0x7e0551b04041a4])) (.tip (readGen [0x2836a8e9d5cb8a88] 9 138
  [0x8601f815ca8101090803f02b9502020c2007e0551b04040d600fc0aa3a08081920208136541010184008,
  0x410274a8202132007e05728040424500fc0ae5008084]))) (.tip (readGen [0xa8ea85cb8d86] 8 137
  [0x1040ae3a08082b2020815ca0101050803f02b8e82020720084055283a0c0805601f8154a0101008c007,
  0x4102b8a82020ed80820571b0404197]))) (.fork (.tip (readGen [0x2e50a0e9d54a8d88] 4 132
  [0x5601f813a6c101034804102b94020206180820571504040c201040aa50080808202081506c10100f4009,
  0x1f81505410107e404102a8d82020cf007e04e9b040413100fc0a83608082])) (.tip (readGen
  [0xa8d9b50a0e9d5cb8a8a] 12 141
  [0x5ca811d36081021801f015ca011b545418203f804102b9402365410202a804102b9402365410201cc007,
  0x20815ca811d3608104a0020815ca011d36081049e01f815ca811b2a081037e02081]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x2a3ab8d84] 9 138
  [0x20813654101061804102a94020208880820541d04040e501040a82a080813401f815c541010088005])) (.tip
  (readGen [0x2a3a7542836b8a88] 11 140
  [0x36a8a830208c807e04d95040411700fc0aa50080821601f815474101032c03f02a9402365410202ac007,
  0x3f02b95020212da802fca8182080049c01f81]))) (.tip (readGen [0xa8ea85cb8d86] 3 131
  [0x5201f8154a0101049003f02b940202091807e05715040412200fc0a83a080803601f815ca81010048009,
  0x1f815c6c10105b8041026ca820209c80820571b040413001040ae3a08082]))) (.fork (.tip (readGen
  [0x2e36a0e9d54a8a88] 11 140
  [0x82540c108001be010409d2a080822c01f0154a0a830207d807e0572804040a201040a83a5418100bc006,
  0xfc0aa5008e9b040826654060a80304d81])) (.tip (readGen [0x2e50a0e9d54a8d88] 6 134
  [0x4401f81546c12e2a081034001f815ca011d360810326020813a6c12e2a081020e01f8154a010101a8008,
  0x1f81505410107f004102a0d82020d3807e05528360c0834ab80c154060a80304e817e10003])))) (.fork (.fork
  (.fork (.tip (readGen [0xa8e9d5cb8d9b50a0a8a] 10 139
  [0xfc0ae54080813601f813a5410101c404102b940202031007e0572a040405a01040ae547418100b8007,
  0x1f813654101088804102a972806040a8])) (.tip (readGen [0xb8e9d50a0d9b54a8a8a] 12 141
  [0x3401f813a6d515080411a00fc09d3654181046003f02a94023a54102043003e0274d82545410203f0007,
  0x2a03054017e6c0bf2a06084001338082055280474d82040df807e0551d2a0c083]))) (.tip (readGen
  [0x1d50a0d9b5cb8a88] 9 138
  [0x7201f8154a0101059803f02b8e82020b1008204e9b04040c701040a83a08080f401f813654101015c007,
  0x7e0551d0404243010409d2a08084]))) (.fork (.tip (readGen [0xa0eae366ca86] 10 139
  [0x1040a85474181044c03f02a0a820207c807e0552804040e6010409b2a080819001f813a541010160006,
  0x4102a8e9b0604255])) (.tip (readGen [0x1d54a942836b8a88] 6 134
  [0x365410205d404102a0e825c6c102053004102b8e8202077808204e9b040404c00f809b5c54181009800b,
  0x7e540bf08001e201040a83a09715040819300fc0aa5009715040819001040a8547418105ec04102a9402,
  0x3f02a0e82020ff80820541d04041e6540609d0304d81])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0xa152a3ab8d86] 3 131
  [0x7602081546c10100e003f02a8e820200e0082057150404016010409b2a080802801f815ca01010048008,
  0x3f02b950202092007e0541b04040d101040aa3a08080])) (.tip (readGen [0x2836b952a3a74a88] 6 134
  [0x1040aa2a08083cc02081546c101057404102a9415060410701040a82a08081b0020813a6c1010110009,
  0x1040ae2a080846001f815ca0101087804102a8a820210e00820551d0404210]))) (.tip (readGen
  [0xa152a3ab8d86] 10 139
  [0x54a012e2a081022601f8150541010448041026ca8202084008205515040409d01040a8547418101bc007,
  0x7e0551b04b8a820412a808204eaa360c0847801f81]))) (.fork (.tip (readGen [0x2e366d4283a74a88]
  6 134 [0x5c54101057804102a8e825054102043404102b94020204900820551b040404400fc09d5c54181009c00b,
  0x3a6c1010840041026d41506041a0010409d365418105ec04102a8a82020bd007e0541d2a0c082ea01f81,
  0x1f81547411b2a081049002081])) (.tip (readGen [0x7552a50a0d86] 8 137
  [0x820571d040422700fc0a83a080832e01f815c5410105fc04102a94025c6c10200ac004])))) (.fork (.fork
  (.fork (.tip (readGen [0x1d50a0d9b5cb8a88] 6 134
  [0x3654101019804102a8e8202029808205728040405200fc0aa5008e9b040804d00fc0ae3a6c181000c00c,
  0x2a0c08320020815c7411b2a08102ea01f813674a83020a800820572a0404145010409d2a080810601f81,
  0x208154a012e3a08103c401f813aa0d83020d7807e0571d])) (.tip (readGen [0x2a3aa0d9b5cb8a88] 14
  144 [0x4102a9402365410202c0001]))) (.tip (readGen [0xa0eae366ca86] 8 137
  [0xd601f815c54101038003f02a0a820206f808204d9504040c500fc09d2a080813002081507410100a400a,
  0xfc09d36080842c02081545410107b403f02b8a82020ac007e05528040415301040aa3a08081]))) (.fork (.tip
  (readGen [0x2e50a152a3a74d88] 4 132
  [0x1f815054101086404102a8e82020cf00820541b040412500fc0ae2a080820a01f81546c1010348005])) (.tip
  (readGen [0xa0e9d36b8a86] 5 133
  [0x2a8d82020fd807e0572804041d201040aa3a09415040810600fc09b2a080812201f815c6c1010128006,
  0x1f813a6c1010824041]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x2a5cb8d9d50a0a88]
  12 142 [0xfc0ae540808204020815ca811d2a08101fc020815c7410102b55017ea00c13606095030420000c8004]))
  (.tip (readGen [0x2836b952a3a74a88] 8 136
  [0x40c0808204eaa2a0c082fa01f81546c1282a08101d6020813a6c1282a08100d8020815454101015400c,
  0x4a8e820410a0082057280474d82040e5007e04eaa360c0837201f8154a0a83020ca80820572804a8a82,
  0xb80bf540609d0304a818210004a401f8150b8a830211a2a03054017e6c0c12a0608400119808205728]))) (.tip
  (readGen [0xa8eae50a0d86] 5 133
  [0x274d82020d0807e05728040419200fc0aa3609715040810600fc0aa50080810a01f8150741010208007,
  0x1040a82a080843602081505410107f8041]))) (.fork (.tip (readGen [0x2e3a7542836a8a88] 8 136
  [0x1040aa3608e9504080d401040ae500808164020815ca811d2a0810148020815c74d83545410200ac016,
  0x60416301040aa3a54181058403f02a8e9506040f4010409d360951504080e200fc09d360951504080e0,
  0xda020813a6c10107b00410274d9506041da01040aa5008e9b04081ba00fc09b3a5418106d003f02a8e95,
  0x2a081043e0208154b8a830210b007e055282a0c0842801f815ca811d2a081042401f815ca811d3608103,
  0x20813aa8a830211b007e04eaa2a0c08468020815ca8a8302116807e0542a2a0c0845601f8154a011d])) (.tip
  (readGen [0xa0e9d54a8d9b5cb8a8a] 8 137
  [0x9401f81365410106e803f02a9402020da00820572804041b201040a8360808354020813a6c1010604006,
  0xfc0aa2a08083])))) (.fork (.fork (.tip (readGen [0x283a7572e36a8a88] 11 140
  [0x3654101070404102b95023a5410202ac03f02a972806040a900fc0ae540808144020815ca010101c8005, 0x1f81]))
  (.tip (readGen [0x2a3ab8d84] 6 134
  [0x2a0a82020bc0082057150404172010409b2a080829401f8154a010103a003f02b94025474102009c008,
  0x7e0541d04041a701040ae506c181064c04102a8e82506c102063803f]))) (.fork (.tip (readGen
  [0x28367552a5cb8a88] 8 136
  [0xe401f815c7411b2a0810132020815ca011b2a08100d0020815ca811b2a08100ac01f815c741010154015,
  0x2fcd818208002ca020815ca9403020b1807e04d9d2a0c082b201f815ca94030207a2a0304a817e08001,
  0x2a01f8154a011d36081031601f8154a012e3a081030601f815ca8e83020be807e05528046ca82040b628,
  0x4109007e0571d046ca82040ed808204eae360c08364020815ca011d360810354020815c741282a08103,
  0x7e0571d04a8a8204129007e0571d04a8a82041198082055280474a8204116807e0552804b8e82])) (.tip
  (readGen [0x2836b8a84] 4 132
  [0x1c01f815ca0101081c03f0274d82020fc007e0551d04041f301040a83a08083c001f815c541010630006,
  0x10409d2a08084]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x2854a8e84] 2 130
  [0x2081506c101034003f02a8e820205b807e0551b04040b501040ae2a08080fc020815c6c1010044005])) (.tip
  (readGen [0x2836b8a84] 6 134
  [0x500609b02fca817e10002f602081507411b2a08102ea01f815c74101014804102a0e825c6c102000c008,
  0x7e04e95040421000fc0aa3a08083fe020815ca011d36081035e01f813a6c1282a0810340a80c1]))) (.tip
  (readGen [0x2854a8e9d36b8a88] 11 140
  [0x8204da82a0c0822a01f81546c101042c03f02b940202085007e0551d04040cf010409b54541810298008,
  0x7e0551b04a0a820412b807e0542a360c0849c0208136a0a830208c80]))) (.fork (.tip (readGen
  [0x2a50a0e9b5cb8a88] 4 132
  [0x7801f815c7410104e0041026ca8202095807e055280404048010409d36080808c0208154a01010074007,
  0x820541b04041f900fc0ae5008082])) (.tip (readGen [0x6d4283a7552a5cb8a8a] 8 137
  [0x14020815c74101061403f026ca82020ac807e04e9b04040f2010409b2a08081c8020815ca81010318008,
  0x4102b8d82020e2808205528040418b01040ae5008083])))) (.fork (.fork (.fork (.tip (readGen
  [0x283ab8a84] 6 134
  [0xf6020815474101052004102b8d820206d808204d95040409e00fc0aa36080809e01f8154a01010130007,
  0x7e04e9b04b8a82040c8007e0541d360c082])) (.tip (readGen [0xa8ea836b8a86] 8 137
  [0xa402081365410109280410274d82020d9007e0551d040417d01040a836080823c01f8154a01010290006,
  0xfc0aa2a08084]))) (.tip (readGen [0x2a3a6d4285cb8a88] 6 134
  [0x1040aa5008d95040814001040aa3a08d95040802701040a83a08d95040802600fc0aa5074181000c00b,
  0x2b8d95060419301040ae3a080830e02081547412e3608102f6a80c12a05f82000a6008205728040414a,
  0xfc0ae3608083fe020815c6c1010798041]))) (.fork (.tip (readGen [0xa0d9d5cb8a86] 10 139
  [0x54b9403020cc008205728046ca820408000820572a04040cc01040ae500808194020815c7410101ec007,
  0x820551d0404222010409d36080835c02081])) (.tip (readGen [0x2e54a8da83a74a88] 8 136
  [0x2a8d825054102038804202a8d825054102038004102b9402546c102037c03f02a8d823a54102025800d,
  0x5005f9d02fcd817e100039401f815454101071003f0274d825454102060404102a8d8250541020560041,
  0x8204e9b04a0a820411b008404e9b04a0a820411a0082057280474d8204119807c0551d360c08428b80c1,
  0x82057280474d820412900]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x2e366ca84] 9 138
  [0x4102a0e8202070807e05415040409701040aa3a080804401f8136541010018004])) (.tip (readGen
  [0xa972e3aa0d86] 7 135
  [0x3a6c18105040410274a8202078807e0572a0474d820406f007e0572a040408400fc0ae3a6c181008000d,
  0x5008e9b04081a800fc0aa500971d040819601040aa5008e9b040815701040ae5008e9b040815201040ae,
  0x8205715040425c5005f9d0304d8182540bf080022a01040ae54a0181089803f02b9515060421300fc0ae, 0x0])))
  (.tip (readGen [0x283a7552a5cb8d88] 4 132
  [0x58020815ca010104ac04102b8a8202095007e0571b04040c301040ae54080807e01f815ca010100f400a,
  0x1040ae3a08082e001f815c7410104f8041026ca820209e008204e9b040413401040aa5008082]))) (.fork (.tip
  (readGen [0x283ab8d9b54a8a88] 12 142
  [0x8204e95040411b010409d545418104680410274a820205680820572a04040aa01040ae3a5418100c8005, 0x0]))
  (.tip (readGen [0x2a50a0eae366ca88] 9 138
  [0x5801f81505410106ec041026ca82020d5807e0552804040e100fc0aa5008080dc01f8150741010088006,
  0x10409d3608084])))) (.fork (.fork (.fork (.tip (readGen [0x2e36a8e9d50a0a88] 6 134
  [0x7e0572a2a0c0828001f8154b8a8302086807e0551504040e800fc0aa3a08080cc01f813654101014c00c,
  0x1040ae5408083b001f813aa8a83020d2807e05528040417800fc0aa5c7418105d403f02b9402020b680,
  0x410274a8202102008204d9504041e4])) (.tip (readGen [0x2836b8e9d54a8a88] 14 144
  [0x4102a94023a6c10201d8001]))) (.tip (readGen [0x75428366d52a5cb8a8a] 10 139
  [0x206500820571d046ca8204054008204d95040405e00fc0aa5008d95040802e010409b3a5418100b4009,
  0x3f02b8e8202110a80304a817e080033001f815ca811b2a08102000208154a0101033004102b9502]))) (.fork (.tip
  (readGen [0x2854a8eae366ca88] 8 136
  [0x406d00820551d04b8a8204036807e05515040406000fc0aa507418100a403f02a94025c54102008400b,
  0x50a8d83020caae02fd50182740c12a06084000882a03054017e6c0c12a0608400075808205528046ca82,
  0x820551b04b8a820411a00820551b04a0a8204119808204eaa360c0844a01f81])) (.tip (readGen
  [0x2e366d4283a74a88] 6 134
  [0x54741282a081021a01f815054101027803f02b940202049007e0551b0404044010409d5c54181009c00c,
  0x4041ea00fc0ae5008d9504081af01040a85c5418106940410274d95060417b00fc0aa3a08082ba01f81,
  0x820551d046ca8204124007e04e9b04b8a8204111808205515])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x7552a50a0d86] 3 131
  [0x208154a010104c804102a0e8202098008205715040408b00fc0ae3a080806e020815c6c101006c005])) (.tip
  (readGen [0xa152a3a74d9b5cb8a8a] 5 133
  [0x2b94020210d008204d95040420d00fc0aa3a08083a40208154741282a081033e01f81506c101051c006,
  0x2081546c101086c03f]))) (.tip (readGen [0x2854a8eae366ca88] 12 142
  [0x3f02a8a820208dae0304e817e080023401f81547412e2a08101fc01f81545410102b4004]))) (.fork (.tip
  (readGen [0x2a3ab8d9b50a0a88] 9 138
  [0x4001f8154a0101027003f02b94020204d007e0572a040406100fc0ae3a08080b20208150541010088009,
  0x10409b2a080842e01f81545410103b404102a941d06040a7010409d2a08081])) (.tip (readGen
  [0x1d50a0d9b5cb8a88] 12 142
  [0xfc0aa3a080849e01f8154a0101067004102b8e82020cd007e04d95040410200fc09b3a5418103f8005])))) (.fork
  (.fork (.fork (.tip (readGen [0x7552a5cb8d9b50a0a8a] 10 139
  [0x54a0101017804102b94020202d80820571d040405a5006095030410000b803f02a94023a5410200b4008,
  0x4102b9528060410000fc09b2a080819801f8154a012e3a081015001f81])) (.tip (readGen
  [0x2a3aa0d9b5cb8a88] 11 140
  [0x2a1715060425700fc09d505418108fc04102a941d0604199010409b2a080822c01f81546c1010428007,
  0xfc0aa5008e95040826601040ae54a01810968041]))) (.tip (readGen [0x283a7552a5cb8d88] 9 138
  [0x5ca810103e004102b952806040f500fc0ae2a080814001f8154a012e3a081005801f813a541010090009,
  0x1f813a6c10108b8041026ca82020d6007e05728040415b00fc0ae2a08082b401f81]))) (.fork (.tip
  (readGen [0xa8e9b5cb8a86] 8 137
  [0x14020815ca01010614041026ca82020a100820571b04040da01040aa5008081a801f8154741010014007,
  0x7e0541b040421f01040a83a08083])) (.tip (readGen [0xb8d9b54a8e9d50a0a8a] 8 137
  [0x601f815c7410105b004102a8a8202075808205528040409900fc0aa3a080813001f815c54101008c00a,
  0x10409b2a0808424020813a5410107b404102a9402020ed80820572a04041da010409b2a08083]))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [0xb952a3a75428366ca8a] 5 133
  [0x1040aa36080824c0208154a0d8302083007e0552804040d300fc0ae2a080810a01f813a6c1010108008,
  0x1f815054101084404102a8e820210780820551504041e3])) (.tip (readGen [0xb8e9d50a0d86] 10 139
  [0x54060a802fcd817e540c1080023c01040ae2a080847401f813a54101032803f02a94023a6c10201bc005,
  0x7e055150404260]))) (.tip (readGen [0x2a3a6d4285cb8a88] 4 132
  [0xe6020815ca8101051803f026ca820209f007e0571d040413c01040aa50080827401f81507410104e0008,
  0x3f02b8d820210580820571b04041f401040ae3608083]))) (.fork (.tip (readGen [0x283aa8d84] 4 132
  [0x1f815c54101075003f02b8d8202096007e0552804040c300fc09d36080817c01f815ca81010104005])) (.tip
  (readGen [0x2e366d4283a74a88] 9 138
  [0x1f813a6c101085403f02a8d82020e5807e0551504041bb00fc09d2a080812e01f81505410101b8005])))) (.fork
  (.fork (.tip (readGen [0x2836b8a84] 9 138
  [0x274d820206680820571d04040c900fc0a83a08d9504080a700fc0ae5008080f402081506c1010018006,
  0x20815474101085c03f])) (.tip (readGen [0x2a3ab8d9b50a0a88] 8 136
  [0x5474102025804102a940202030007e04d95040405500fc0aa3a09415040802901040a85c541810084010,
  0x2b94023654102060403e02a8e82365410205f403f02a0d95060411e00fc0a83654181036804102b9402,
  0x60423301040ae5008e9504081ba010409d365418106c803e027541506041a9010c09b5054181065403f,
  0xfc09b5454181094970182a00bf3a05f9502fc200092803e026d515]))) (.fork (.tip (readGen
  [0x2e366d4283a74a88] 11 140
  [0x505410208f404102a8e8250541020454041026ca820206780820551504040a201040aa505418101c0005,
  0x410274d82])) (.tip (readGen [0xa0e9d54a8d9b5cb8a8a] 5 133
  [0x2a8d82020e900820541504041a101040aa3609415040819f00fc0aa50080809c01f81506c101012c009,
  0x3f026ca8202101807e04e9b04041fe00fc0ae5008083f601f815ca010107e803f])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x1b5cb8a84] 9 138
  [0x4102a8e82020c300820541d04040c701040a83608080f401f815c6c1010018004])) (.tip (readGen
  [0x2854a8e9d36b8a88] 4 132
  [0x3201f813654101083003f02a8d820210580820551d04041d101040ae36080828c01f8150541010414006,
  0xfc0ae5008084]))) (.tip (readGen [0xb942854a8e9d366ca8a] 5 133
  [0xfc0aa3a09715040819f00fc0a836080824cb80bf540609d0304a8182100020c02081546c101034c005,
  0x8205415040421a]))) (.fork (.tip (readGen [0x2e54a8e9d50a0d88] 6 134
  [0x4b8a8204086807e0552804b8a8204083807e0551d040408300fc09d3608080d401f815454101014c00c,
  0xc801f813aa8d83020d28082055280474d82040d1007e055283a0c0831c020815ca8d83020a0007e0551b,
  0x3f02b940202118008205415040421e01040aa2a08083])) (.tip (readGen [0x2a3a6d4285cb8a88] 9 138
  [0x2b8d820210b807e0571d04041ac00fc0ae50080830c020815ca8101035803f02a9402365410200b0005,
  0x3f])))) (.fork (.fork (.fork (.tip (readGen [0x1d50a0d9b5cb8a88] 4 132
  [0xc001f813a541010200041026ca8202031808204e9b040404801040ae50080808e0208154a01010118009,
  0x1f815c74101082003f02a0e8202103807e0551d04041f500fc0ae3a08083])) (.tip (readGen
  [0xa8e9d50a0d9b5cb8a8a] 10 139
  [0x5474181066003f02a8e8236541020400041026d51506040f700fc09b2a080813a020813654101018800a,
  0x274a8202132808204e95040426001040aa50080848e020815ca8101091803e0275515060423c00fc0ae, 0x41])))
  (.tip (readGen [0x75428366d52a5cb8a8a] 7 135
  [0x408e807e0552804040f100fc0aa5ca018103c003f02b95023a6c102037004202b95023654102019c010,
  0x2b9502507410205f003f026ca82020b580820572a500c082c001f013674a83020ab807e0571d04a8d82,
  0xd0020815c74101079403e02b8e823654102076403f02a94023a6c102062403f02a94025c741020600041,
  0x208154a011d2a081045401f815ca811d2a081044801f8154a012e3a08103]))) (.fork (.tip (readGen
  [0x283ab8a84] 9 138
  [0x8e020815c6c10106b4041026ca8202071807e0551d04040d500fc0a836080819a0208150741010018006,
  0xfc0aa3608083])) (.tip (readGen [0x283a7552a36b8a88] 9 138
  [0x8c01f815c6c10106b003f0274d82020c2007e04d95040415a00fc09d3608081e601f81546c1010334007,
  0x7e0552804041c700fc0ae5008083]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x754285cb8d86] 6 135
  [0xea020815c74101054004102a8e82020a000820541d040402701040aa50080804c01f813654101000c007,
  0x820571b040419000fc0ae2a08082])) (.tip (readGen [0x2e3a75428366ca88] 9 138
  [0x2081547410108d404102a940202116008205415040421500fc09d2a08082c4020813a6c1010384005]))) (.tip
  (readGen [0xa152a3ab8d86] 5 133
  [0x2a8e82506c102067c03f02a9402020b8807e04d95040414700fc0ae2a080824c01f81546c101035c007,
  0x1040a82a080841a01f8154741010690042]))) (.fork (.tip (readGen [0x2a3ab8d9b50a0a88] 11 140
  [0x2a0608400055ae02fce8182080014c01f813aa0a8302038007e0541d040405c00fc0a85c7418100bc009,
  0x54a011b2a081049c01f815ca011d2a081037c020815ca01010458042026ca8202085aa02fd401826c0c1, 0x2081]))
  (.tip (readGen [0x283ab8d84] 7 136
  [0x700208154a010106a003f02b8a82020d3008204d9504040dc00fc0aa3608080d602081507410100a0007,
  0x7e04e9b040422400fc0a82a08083])))) (.fork (.fork (.fork (.tip (readGen [0x1d5cb8d9b50a0a88]
  6 134 [0x2b9502020b5007e04e95040415e00fc0ae5008e95040815000fc0ae5008080cc01f8136541010148009,
  0x1f813674a83021118082057280474a82040d28082057283a0c082ea02081547410105b4041])) (.tip
  (readGen [0x2e3a7542836a8a88] 11 140
  [0x2a08104b401f815ca811d2a081049c01f815474a83020cc808204e9b2a0c0820801f813a6c10101c8009,
  0x5c05fa80304100099804102a94020213180820572a040426100fc09d2a08084b601f815ca811d]))) (.tip
  (readGen [0x28367552a5cb8a88] 9 138
  [0x401f8154a010105a003f02b9402020b3007e05728040416401040ae540808192020813654101016400b,
  0x40424200fc09d2a080845c020815c74101085c0410274d82020d600820571d040418400fc0ae3a08083,
  0x820571d]))) (.fork (.tip (readGen [0xa94283ab8d86] 10 139
  [0x411e00820571504040e600fc0a82a0808142a80bf5005f9b02fca817e10000de020813a54101016c005,
  0x7e055280474d82])) (.tip (readGen [0x2a3a7542836b8a88] 8 136
  [0x37404102a151b06040da5c05faa0304e81826c0c108000a400fc09b2a08080c001f8154a0101015400e,
  0xfc0aa507418105f403f02a971d060416100fc0a8546c1810478042026d51506040eb010809d546c181,
  0x60425201040aa5c5418108d00410275515060422501040ae5408e9b04081b401040aa5008e9b04081b2,
  0x3f02a9415])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xa0eae366ca86] 3 131
  [0x5002081506c10103000410274a8202046008204e9b040403600fc0aa3a080802c0208154a0101003c007,
  0x820541504041d601040ae2a08082])) (.tip (readGen [0xa0dae3a74a86] 10 139
  [0x2a8e825054102095404102a0a820211d008205515040422f010409d3608081f2020813a5410101ec005, 0x41])))
  (.tip (readGen [0x2854a8eae366ca88] 12 142
  [0x54060a80304d8182540c1080011a01040aa2a080823002081547410103f0003]))) (.fork (.tip (readGen
  [0xb8d9b50a0a86] 8 137
  [0x32020815074101026004102b94020204b007e04d95040407900fc0ae3a08080ac01f81505410100a4007,
  0x8204e9504040df01040aa3a08081])) (.tip (readGen [0x2a3ab9428366ca88] 9 138
  [0x4102a94020211a80820541d040422c00fc0a82a080830401f81506c1010088004])))) (.fork (.fork (.fork
  (.tip (readGen [0xa8ea836b8a86] 9 137
  [0xf80aa3a08d95040809700fc0ae500951d040807a00f809b5054181008803f02a8e82506c1020018016,
  0x5054181050d5017e540c104000f3010809b545418103b404102a941b06040d501040ae5008d95040809a,
  0x6d803f02a94023a6c10206d404102a171b060418601040a85c74181059804102a941d060416200fc09b,
  0x2a94150604235010409d505418108b00410275515060421500fc09b3a5418106ec04102b94023a6c102,
  0x2fc200096004102b94025454102094c04102a94023654102093150182a00bf36060950304200090803f,
  0x170182a80bf3a05f95])) (.tip (readGen [0xb952a3a75428366ca8a] 11 141
  [0x4102a8a820212d008205528040425700fc0aa3a080847a01f81546c1010454004]))) (.tip (readGen
  [0xa0eaa5cb8d86] 7 135
  [0x50403f02b95023654102031003f02a971b060406b00fc0ae5408e95040806701040ae547418100a8010,
  0x2a06084000ab807e05715040415600fc0aa5ca0181054804102b8e823654102053403f02a94025c74102,
  0x5ca81282a08103700208154a011b2a0810312020813a5410105ac04102b9502020afa802fce81826c0c1,
  0x7e055280474d820411500820572a0474d820411300820571d2a0c083b201f81]))) (.fork (.tip (readGen
  [0xa152a3ab8a86] 10 139
  [0x26ca820208a007e05528046ca820408980820541b040410901040ae3608082100208154741010320006,
  0x1f81546c101088403f])) (.tip (readGen [0xb8d9b50a0a86] 3 131
  [0x1f81365410107c403f0274a82020eb007e05715040413d00fc0aa3a080824401f8150741010230006,
  0x1040ae5008084]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0xb8e9d50a0d86] 3 131
  [0x5e01f813a54101011403f0274d820201d807e0551d040403800fc0aa50080806e01f815c5410100d8008,
  0x3f02b940202099807e0571d040413200fc0a83a08082])) (.tip (readGen [0xb952a3a75428366ca8a] 10
  139 [0x15017ea00bf3605f9502fc200095403f02a8a820212200820551d040423a00fc0a8546c181044c004])))
  (.tip (readGen [0x2a5cb8e9d50a0d88] 6 134
  [0x54a012e3a0810326020815ca8e83020c8008204e9b0404155010409d2a080828a01f815ca8101020c009,
  0x208154a010108a404102b9528060422300fc0ae2a08083be020815ca811d36081034a01f81]))) (.fork (.tip
  (readGen [0xa8e9d50a0d86] 3 131
  [0x9c0208154a010105b804102a8e8202099007e0571b040412400fc09d360808172020815ca810100e0006,
  0xfc0ae2a08083])) (.tip (readGen [0xa0eaa36b8a86] 10 139
  [0x3f0274d8202122007e04d9504041bd01040aa50080836e02081546c1010320004])))) (.fork (.fork (.tip
  (readGen [0xa0eae36a8a86] 14 145 [0x10409d2a0808160020815ca810101d8002])) (.tip
  (readGen [0x2e366ce9d50a0a88] 7 136
  [0xec01f813a54101054403f02a0e820204a808204d95040409300fc0ae3a08080ce01f815c5410100a8008,
  0x4102a8e82020ec807e04d95040417e00fc0aa5008082]))) (.fork (.tip (readGen [0x283ab8d84] 10
  140 [0x410274a8202080007e0551d04040f701040ae2a08081ec020815ca810100b4004])) (.tip
  (readGen [0xa8e9d50a0d9b5cb8a8a] 5 133
  [0xc602081546c101051c04102a8a8202042807e04d95040406901040aa3a08080a201f813a6c1010138009,
  0x1f8154a0101086c03f02b950202105007e0572804041f600fc0ae5408083]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x2e366ca84] 2 130
  [0x1f815054101075404102b8a820209000820541b04040bb00fc0a83a080802a0208154741010038005])) (.tip
  (readGen [0x2e36a152a3a74a88] 6 134
  [0xfc0aa2a08082f0020815ca0101057403f02a1715060410d00fc0a82a08081d001f8154741010248009,
  0x8205728046ca8204124007e0551b040421e01040aa3a08d9504081af00fc0aa3a0941504081a5]))) (.tip
  (readGen [0x2854a8eae366ca88] 7 136
  [0x1f815054101093404102a8e82020d3007e04d95040411d00fc0aa36080821e0208154a01010438005]))) (.fork
  (.tip (readGen [0xb8d9b3a7552a50a0a8a] 5 133
  [0x54a010105d003f02b8e8202032007e04e95040403e00f80aa5009715040802500f80ae36541810008007,
  0x7e04d9504041e101040a83a08083ae01f81])) (.tip (readGen [0xa0d82] 6 135
  [0x4601f815474101064c04102a0e82020c8008205728040418e00fc0ae2a08082f601f815c6c101009c006,
  0x1040ae3a08084])))) (.fork (.fork (.fork (.tip (readGen [0x2a50a0e9b5cb8a88] 7 136
  [0x1202081365410105480410274d820207800820541d04040d901040aa500808188020815c6c1010250006,
  0xfc0ae5008083])) (.tip (readGen [0xb8d9b50a152a3a74a8a] 8 137
  [0x4102a8d8202129007e05515040424a00fc0aa3a08083720208150541010440004]))) (.tip (readGen
  [0x6d52a3a754285cb8a8a] 8 137
  [0x2b8e82020c5807e05528040418500fc0ae5408081a802081547411b2a081005601f813654101008c006,
  0x20815c6c1010848041]))) (.fork (.tip (readGen [0xa0e9d36b8a86] 10 139
  [0xfc0aa3a080821201f8136a0a830207b00820572804040ce01040a8360808190020813a6c10101ec007,
  0x4102a8d82020e000820571b04041ae])) (.tip (readGen [0xa8ea836b8a86] 3 131
  [0xa601f8154a0101073803f02b8d820209c808204d95040412201040a82a080817a01f815074101022c008,
  0x4102a8d820210280820572804041f2010409d3608083]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0xa0eaa5cb8d86] 11 141
  [0x3f0274a8202080807e0572a04040fd01040ae2a080815201f813a5410100c4004])) (.tip (readGen
  [0x2a5cb8e9d50a0d88] 9 138
  [0x20815c54101097c03f02b95020211d807e05528040422e00fc09d2a08082d0020813a6c101039c005]))) (.tip
  (readGen [0x283ab8d9b54a8a88] 6 134
  [0x820551d2a0c082ea01f815c54101055403f0275515060410d00fc0aa2a080813c020813654101013c00a,
  0x820572a040420400fc09d3608083be01f813a54101076003f02a0d825454102068003f02a9402020bd00, 0x0])))
  (.fork (.tip (readGen [0xb8d9b54a8e9d50a0a8a] 13 143
  [0x82a00bf3605f9502fc20002bd7017e740c104000ae01040ae5408e95040807500fc0aa5c7418100cc007,
  0x4102b95020208e007e0551d0404103010409d545418103fd501])) (.tip (readGen [0xa0e9b5cb8a86] 10
  139 [0x474d82040cc00820551d040410800fc09b2a08081f402081506c101033804102b9502365410200b4007,
  0x2081546c101072004102b9402020d7007e0572a])))) (.fork (.fork (.tip (readGen [0x283ab8d84] 9
  138 [0x1f813a6c10108e403f02a8a82020de00820552804040e500fc0ae2a08080dc020813a54101015c005]))
  (.tip (readGen [0xa8e9d5cb8d9b50a0a8a] 7 135
  [0x545410203a803f027551506040de01040ae500951d040806700fc0ae5008080be020813654101015000f,
  0x540941d040817600f80aa3a08d95040816001040ae5454181050403f02b95025054102043804102b9402,
  0x4081e800fc0aa5ca0181076403f0274a82020e100840572a046ca82040c000820572a040417901040ae,
  0x4102a9715060424d01040ae5408d95]))) (.fork (.tip (readGen [0xb8d9b50a152a3a74a8a] 10 139
  [0x2601f815ca0101044803f026ca8202084807e0551d04040f901040aa2a08081360208154541010168008,
  0x3f02a8d825054102095404102a0a820208a007e055282a0c082])) (.tip (readGen [0x283ab8d9b54a8a88]
  9 138 [0xb4020815c54101039c03f02a8a820207180820551504040e100fc0aa500808140020813a54101027000a,
  0xfc09d3608084be01f813a54101093003f02b9502020f7008204d9504041c700fc0aa5008082])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readGen [0xa0e9b5cb8a86] 5 133
  [0x40404b00fc0ae36080809201f815c7411b2a081004a01f815ca8101007804102a94025c741020008008,
  0x10409d3608083fa020813654101053c04102a8e82020a3807e05528])) (.tip (readGen
  [0x28366d72e3a74a88] 6 134
  [0x60418e00fc0ae5008e95040817b010409d36094150408150010409d360808124020815054101020c009,
  0x20815ca0a830211180820551d040421e00fc0ae50080842001f81545410107780410275415]))) (.tip
  (readGen [0xa152a3ab8a86] 8 137
  [0x3f02a94020208f007e04d95040411001040aa3a08081ba02081546c1010290004]))) (.fork (.tip
  (readGen [0x2e36a8e9d50a0a88] 11 140
  [0x2a081037c02081547411b2a081033201f8154a0101045804102a972806040a601040a8547418100bc008,
  0x3f026ce950604266010409b2a08084b6020815ca811b2a08104b40208154a011d])) (.tip (readGen
  [0x1d54a942836b8a88] 14 144 [0x4102a9402365410200d0001])))) (.fork (.fork (.fork (.tip
  (readGen [0xb8d9d50a0a86] 10 139
  [0xfc09d2a08081f4020815474101027403f02a8e820203100820572a040405e00fc0aa5ca018100b8007,
  0xfc0ae5408d9504081985405fa802fcd817e540bf0800100])) (.tip (readGen [0x2836b8e9d54a8a88] 9
  138 [0x5802081505410108a00410274a820210b808205515040421500fc09d2a0808304020813a6c101028000b,
  0x40426400fc0aa5008084be01f815ca010109780410274a8202121007e05715040422e01040a82a08084,
  0x820572a]))) (.tip (readGen [0xb8d9b50a152a3a74a8a] 7 135
  [0x365410206c003f02a8e825054102069803f02a8a82020bc8082055282a0c0821c01f81505410103a4008,
  0x2e02fce8182080049a01f81546c10108c403f02b9402547410206e004102a8e82]))) (.fork (.tip
  (readGen [0x283ab8a84] 9 138
  [0x2081546c10106d403f02a9402020d5807e04e9b040416200fc09b2a08080dc0208150741010018005])) (.tip
  (readGen [0x2836b8e9d54a8a88] 6 134
  [0x2a9402020ef80820572804041de00fc09d5c54181064c03f02a8e95060417b00f809d5054181041c00d,
  0xfc0aa2a0808420020813a5410107fc03f0274d82020f5007e04e9504041e601040a83a541810788041,
  0x3f02a8d823a54102092004102b8a8202114807e04e95040421c]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0xa94283ab8d86] 5 133
  [0x40404b00fc0ae50080808001f815c5410100f803f02a94025c74102009403f02b8e8236541020008009,
  0x7e0541d040417100fc0ae5008082a801f8154a0101053c03f0274a8202032007e04d95])) (.tip (readGen
  [0x2e3a75428366ca88] 12 142
  [0x4102a8a8202133808205528040424000fc09d2a080833401f813a6c10103f0004]))) (.tip (readGen
  [0x285cb8d84] 4 132
  [0x20815c6c101063003f02b8a82020b980820571d040414e01040aa3a080827c01f815074101007c005]))) (.fork
  (.tip (readGen [0x2a3ab9428366ca88] 4 132
  [0xe601f815c5410104c404102a8d8202082808204e9b04040c201040aa500808072020815074101005c006,
  0xfc0a82a08083])) (.tip (readGen [0x283ab8d9b54a8a88] 11 140
  [0x212d007c04e9b04a8a820411e8082055280474a8204053007e0552804040a200f80a8545418101c0006,
  0x10409d3608084c2020813a6ca83])))) (.fork (.fork (.tip (readGen [0xa94283ab8a86] 3 131
  [0x2081506c101074c04102a9402020e8007e04e9b040408b00fc0ae360808112020813654101003c005])) (.tip
  (readGen [0x2836b8a84] 9 138
  [0x20813a54101085404102a8e82020c1007e0541d0404162010409b2a080812e02081506c1010018005]))) (.fork
  (.tip (readGen [0x283ab8d84] 12 142
  [0x547412e2a0810234b80c15405f9d02fca817e10001fc02081545410102a804102b95023a5410200c8004, 0x2081]))
  (.tip (readGen [0x1d50a0d9b5cb8a88] 6 134
  [0x10809b3a54181054003f02b9502020a280820552804040ef010409d3608081b6020813654101019800b,
  0x5474101079004102b8e95060419001040a83a54181063803f02b941d060417b00f80ae3a08d950408175,
  0x20815ca011d2a081044601f81]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x1b3a754285cb8a88] 7 136
  [0x1f815474101053404102b8e8202062007e0571b0404093010409b2a080805401f8150741010010005])) (.tip
  (readGen [0x2e36a0e9d54a8a88] 6 134
  [0x5ca010105e80410274a82020bc008205515040409201040a83654181013404102b8e825054102009800b,
  0x7e04d9504041fc00fc0ae5008083d4020813a6c101077803f02a8d9506041af01040a82a080834e01f81,
  0x4102a94020210200]))) (.tip (readGen [0x2e366ce9d50a0a88] 14 144
  [0x5005f9b02fc10000d0001]))) (.fork (.tip (readGen [0xb8e9d50a0d86] 7 135
  [0x5ca0101021003e027551b060406b010409d3654181019c04202b8e9b060402a01040a83a6c18100a0013,
  0x40810f00fc0aa5008e9504080f000fc09b3a54181031003f02a8a820205880820571d2a0c0812601f81,
  0x7e0571d2a0c082fc020815074a83020be008204e9b040415f01040ae5408e9b040815700fc0aa3a09715,
  0x2fce817c6c0bf2a05f8500112007c04e9b04a0a82040dc007e0572a3a0c0832c0208150a8e83020ca00,
  0xb80c1540609d0308d8182540c10a002265405fa8])) (.tip (readGen [0x2a3a7542836b8a88] 9 138
  [0xfc0ae54080848a01f8154a0101061003f02b8e82020b4007e04d95040409c00fc09b5c5418100b0007,
  0x410274a820212f8082055150404254])))) (.fork (.fork (.fork (.tip (readGen
  [0x283a7572e54a8d88] 6 134
  [0x4a8d82040a8007e05728040406a00fc0aa2a08080a0020815c54101011004102b8e82546c102009c00a,
  0x8c003f02a8e9b060422300fc0ae500951b04081a501040ae54a0181068804102a8d82020af008205728,
  0x20813a6c101])) (.tip (readGen [0xa8e9d50a0d9b5cb8a8a] 10 139
  [0x1040ae540808488021013aa8a830211e00820551b040410800fc0aa3a08081940208136541010274007,
  0x3f0274a82021300082055280404259]))) (.tip (readGen [0xa8eae366ca86] 10 139
  [0x54a0101045170182740bf040011301040a82a080814a01f81507412e2a08100de0208150541010168006,
  0xfc0a83608084ac02081]))) (.fork (.tip (readGen [0xa0e9d54a8d86] 5 133
  [0x1f815c5410107ec03f02b9402020d0807e04e9b040419201040ae540808086020815c6c1010100005])) (.tip
  (readGen [0x283a7552a36b8a88] 8 136
  [0x36a8a830206f80820552e360c0818c01f8154a0d8302062807e04d9d2a0c0813201f813a6c1010154011,
  0x2a081032e01f815474d83020be808204da82a0c082a6020813aa0d830208f007e04dae2a0c081c802081,
  0xfc0aa5008d9504081ed540609502fc100071404102b9402020e21d0304d81820800364020813a6c12e,
  0x410274d95060425d00fc09d3609515040825200fc0ae5408e9b0408241]))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [0x2a3a754285cb8d88] 9 138
  [0x7e0572a04040ee01040ae3a08081ce020815c54101027150182a00c13606095030420000b0004])) (.tip
  (readGen [0x2e3aa0d84] 7 136
  [0x5401f815ca0101089803f02b940202112008205715040421300fc09d2a08082c0020813a6c1010378007,
  0x820551d040423201040ae5408084]))) (.tip (readGen [0x2a3ab8d84] 4 132
  [0x1f815054101080404102b94020209f00820541b040413101040a83a08082560208154a010101fc005]))) (.fork
  (.tip (readGen [0x283ab8d9b54a8a88] 11 140
  [0x840552e2a0c081f60208154a011d2a0810156a80bf5005f9b02fca817e1000152020815ca810101c800a,
  0x274d95060424e00fc0aa5ca018106f80410274a820208b808204eaa2a0c0822a01f815c74a830208080,
  0x4102b95023a6c102099803f])) (.tip (readGen [0xb94283a7552a366ca8a] 8 137
  [0x3f02a0a82020d900820541b04041a900fc09d36080832a01f8154a010101b0004])))) (.fork (.fork (.fork
  (.tip (readGen [0xb8d9d50a0a86] 5 133
  [0xfc0aa3a08080d201f815ca0101019403f02a940202032007e04d95040405101040ae3a54181009400a,
  0x7e04d9504041fd010409d2a0808348020815c7410105d003f0274a82020a7807e04e950404090])) (.tip
  (readGen [0xa0d9b5cb8e9d54a8a8a] 12 141
  [0x1040ae5008e95040825000f80a83a54181067003f02b94023a54102043004102a94023a6c10202a8005,
  0x5c05fa80304e8182540c10800268]))) (.tip (readGen [0x1d50a0d9b5cb8a88] 9 138
  [0x5ca810105a003f02a9402020b2007e04d9d2a0c081ea020815c7411b2a081014e01f8136541010174007,
  0x7e0551d0404245010409d2a080847601f81]))) (.fork (.tip (readGen [0xa0eae366ca86] 10 139
  [0x7e0551d040411401040ae2a08081f4a80bf5005f9b02fca817e10001ec020815454101028c004])) (.tip
  (readGen [0x2a3a7542836b8a88] 6 134
  [0x50a8a830208380820551504040d800fc0ae5408080a601f813a6c101013c04102a8e825c6c102000c00e,
  0x40819001040aa3a08d95040817501040aa3608082900208136b8a83020a0007e04daa2a0c0821a01f81,
  0x820552804041e601040ae5408083c80208150a8e83020f1008204e9504041df00fc0aa3a09715])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0xb8e9d50a0d86] 5 133
  [0x1040aa3a08081ae020815474101021404102b940202040808204e95040405100fc0ae3a6c1810094009,
  0x8205715040420f00fc09d506c181067c03f0274d82020a7807e0572a0404135])) (.tip (readGen
  [0xa0dae3a74a86] 8 137
  [0x4a020815054101085804102b94020210a007e04e95040417d00fc09d3608081be020813a5410101e4009,
  0x1f815454101097404102b8a820211c007e0551d040423301040a82a08084]))) (.tip (readGen
  [0xa8eae366ca86] 11 141
  [0x3f02a0d820212b808205528040411501040a82a080814c01f81507410101c0004]))) (.fork (.tip
  (readGen [0x7542836b8a86] 8 137
  [0xfc0ae3a08081e8020813a6c1010314041026ca820204c007e0541d0404079010809b5c5418100ac006,
  0x7e0551d0404212])) (.tip (readGen [0x2a3aa0d84] 7 136
  [0x5401f8154a0101065803f02b9402020ca007e0541d040419100fc0ae2a080830001f815c6c1010080007,
  0x820572a040423201040ae3a08084])))) (.fork (.fork (.fork (.tip (readGen
  [0xa8e9d50a0d9b5cb8a8a] 7 135
  [0x604093010409d3609515040806b00fc0aa3a08d95040806700fc09b2a08080be01f815ca01010150015,
  0x2075008204eaa360c081b80208150a8d830206c808204eaa360c08188020813a5410102c403f02a971d,
  0xf801f815ca8d83020a680820552e360c0823a0208154b8a830208780820542a3a0c081e00208136a8a83,
  0x5408083ca020815ca811b2a08103b20208154a011d36081036201f8150a8a83020ca007e055283a0c082,
  0xfc09d545418108980420275515060422400fc0ae])) (.tip (readGen [0xa0d9b5cb952a3a74a8a] 10 139
  [0x4102a8a820212c807e0542e2a0c084aa0208154741282a081047802081546c1010448004]))) (.tip
  (readGen [0x2a50a0eae366ca88] 9 138
  [0x2a0a82020ad007e0541d040414301040ae2a08081ca01f8154a0101038c04102a94023a54102029c007,
  0xfc09d36080845001f815c54101056c03f]))) (.fork (.tip (readGen [0x2a3ab9428366ca88] 6 134
  [0x1040aa3a09715040818e00fc0a83608082e4b80c13a05f9b02fca817e100020e01f8154a01010360007,
  0x1f815054101087003f0274d825c541020688042027551b06041a0])) (.tip (readGen
  [0x283a7552a36b8a88] 4 132
  [0xe80208154a0101075003f02a8d82020e8807e0571b040413c00fc09b2a080825401f8150541010308007,
  0x820572804041f9010409d3608083]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0xb8d9d50a0a86] 14 145 [0x1040aa3a0808160020815c7410100d0002])) (.tip (readGen
  [0x2836b952a3a74a88] 9 138
  [0xa801f815ca0101094c03f02a8a8202121008205415040423500fc0aa3a080842a01f81546c10103b4006,
  0xfc0a82a08084]))) (.tip (readGen [0x2e3aa0d84] 4 132
  [0x6801f815ca0101020003f0274a8202023807e04e9b040403f00fc0aa3a080807401f815ca0101004c008,
  0x3f02b8a8202107008204e9b040414e01040ae5408082]))) (.fork (.tip (readGen [0xa0d82] 1 129
  [0x9801f815c6c101047c03f02b94020205d007e04e9b04040b600fc0aa3a080816801f8150741010060006,
  0xfc0ae2a08083])) (.tip (readGen [0x283aa8d9b5cb8a88] 8 136
  [0x7c04daa2a0c081c0020815ca012a36081018c020815ca811d360810148020815c7411b545418200ac010,
  0x474d82040c1807e0551d360c082c6020815474d83020b0807c04daa2a0c082b001f8136a8a830207100,
  0x8204d9504041ec01040aa500808388b80c15405f9d02fcd817e100036801f8150a8d83020c500820572a,
  0x7e057280474d8204120807e04e9b04a8a820411b007e04e9b04a8a820411a00])))) (.fork (.fork (.tip
  (readGen [0xa0eae36a8a86] 13 143
  [0x410274a820208e2a02fd4017e6c0bf2a05f840003a807e0572a040407401040aa3a5418100cc004])) (.tip
  (readGen [0xb8d9b50a0a86] 5 133
  [0x2a8e82020bb807e0541d040417400fc09d2a0808122020815c74101019403f02a0e825c541020094008,
  0x7e04d95040420900fc09d2a08083d2020815474101075c03f]))) (.fork (.tip (readGen
  [0xa8ea836b8a86] 10 139
  [0xfc09b5054181044c04102a8d8202084808204d9504040a500fc0aa3a08080f60208136541010168008,
  0x1f815054101095803f02a940202110807e057280404218])) (.tip (readGen [0xa8ea836b8a86] 5 133
  [0x4041e100fc09d2a08083ba020815c54101064804202a8d825054102041803f02a0e825c6c102000800b,
  0x2a8d820210d007e05515040421100fc0ae5008083fc01f813a6c10107e804102a9402020f1807e0541d,
  0x1f815ca0101086c041]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x2a3ab8d84] 2 130
  [0x4202081506c10102f0041026ca8202043807e05528040401100fc0ae2a080801c01f8150741010030006,
  0x1040ae5008082])) (.tip (readGen [0xa8ea836b8a86] 5 133
  [0x12020813a6c10107ec03f02b9502020fb008204d95040417700fc0ae36080829201f815054101034c008,
  0x3f02b94020210d807e05515040421100fc0aa3a08084]))) (.tip (readGen [0xa8ea836b8a86] 12 141
  [0x1040aa5008d95040811b5c0609d02fc100043003f02b9402365410202b003f02a0e82365410200c0008,
  0x3f02b94023a5410209a14017e6c0bf040025000fc09d5054181090004102a171d060419c]))) (.fork (.tip
  (readGen [0x1d54a942836b8a88] 4 132
  [0x1002081507410107d004102b8d820209c007e04d95040408d00fc0ae3a080808c020813a54101005c006,
  0xfc0aa5008084])) (.tip (readGen [0x283a6d52a5cb8a88] 9 138
  [0x40416901040ae5408d9504080f5010409b2a08081ce020815ca8101031c03f02b8e82365410200b0008,
  0x1040ae36080838e01f815ca810106b403f02a9402020d6008204e9b])))) (.fork (.fork (.fork (.tip
  (readGen [0x2a50a0e9b5cb8a88] 6 134
  [0x3a05f9b02fca817e100009a020815c6c101013003f02b8e823654102009804102a94025c74102000c009,
  0x3a6c181078803f02b9402020c3808205528046ca82040a8007e0541d040414a010409d3608081dea80c1,
  0x1040ae])) (.tip (readGen [0xb8d9b54a8e9d50a0a8a] 10 139
  [0xfc09b2a080848801f813a5410106f404102a1515060411300fc0aa5008081360208154741010160006,
  0x3f026d5150604255]))) (.tip (readGen [0x2a3ab8a84] 8 136
  [0x6d007e0541b040405501040aa3a08d950408029010409b5c54181008403f02a8e825c6c102001400d,
  0x506ca83020ca807e0551d04a0d82040beae02fce8182080023c0208154a011b2a08101d6a80c12a05f82,
  0x7e0541b04a8a8204129007e0541b04a8a820411980820541d360c0836402081507412e36081035402081, 0x0])))
  (.fork (.tip (readGen [0x7542836b8a86] 12 141
  [0x46804102a8e823654102046004102a151d060410c010409b3a5418103f004102a9402365410200c0007,
  0x208154a011d2a0810480a00c13606082000cd008204daa3a54201])) (.tip (readGen
  [0xb952a366d4283a74a8a] 10 139 [0xfc09d3609415040825500fc0aa2a080836e01f81546c10103e4003])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [0x754285cb8d86] 9 139
  [0x7e0571d04040f501040ae2a080814e02081547410100b0003])) (.tip (readGen [0x2e3a7552a50a0d88]
  9 138 [0x20815054101097803f02a94020211c807e05715040422c00fc09d2a08082cc020813a6c1010394005])))
  (.tip (readGen [0xa94283ab8d86] 5 133
  [0x2b9402020aa0082055280404090010409d36080810401f813a54101019003f02b8e8236541020008008,
  0x4102a0a8202101807e0541b04041a100fc0a8546c181067c03f]))) (.fork (.tip (readGen
  [0x2a3ab8d9b50a0a88] 12 142
  [0x41026ca820212800820552804040ad01040ae50080815802081507410100c0004])) (.tip (readGen
  [0xa94283ab8a86] 10 139
  [0x2a0d82020db808204e9b040416700fc0a83a08d95040811300fc09b2a08081cc0208154a01010320005, 0x41]))))
  (.fork (.fork (.tip (readGen [0xa0eae54a8d86] 8 137
  [0x68020815054101072804102a8a82020da007e0551b04040e000fc0aa3608080da020815c5410101b0006,
  0xfc09d3608084])) (.tip (readGen [0x2a5cb8d9d50a0a88] 8 136
  [0xe4020815ca811d2a08101c001f815ca81283a081012c020815ca811d2a08100da01f815c74101018000f,
  0xc6020815ca811b2a08102c2020815c7412a2a081022001f015ca811b2a08101e80208154a011b2a08101,
  0x5c7411b2a0810306a80bf500609b02fca817e10002d801f8154a011b2a08102ca021015ca811b2a08102,
  0x21013674a8302116807c0571d046ca8204109007c04e9b2a0c0831601f01]))) (.fork (.tip (readGen
  [0x2854a8eae366ca88] 9 138
  [0x8601f815c54101044404102a0a8202076807e0551d04040e1010409b2a08081aa01f8154a01010088008,
  0x3f02a8d820212a008205515040424c00fc0aa5008082])) (.tip (readGen [0x2e36a0e9d54a8a88] 8 136
  [0x7e0572804a8a820406f807e057280474a820404c80820571d04a9415060802b00f809d5054181008400f,
  0x88b80c15005f9d02fca817e100037402081506ca83020c5007e057282a0c081c801f8154a0a830207000,
  0x4a0a8204115808204e9b04a0a8204113808204e9b04a8a820410a007e0552804041ec010409b2a08083,
  0x82057280474d820412e807e057280474a8204125008204e9b])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x1d54a94285cb8d88] 4 132
  [0xe001f81507410104f803f026ca820209c008205715040408d00fc0ae3a080807a0208154a0101007c006,
  0x1040a83a08082])) (.tip (readGen [0x2a3aa0d9b5cb8a88] 6 134
  [0x4081a200fc0aa3a09415040818e00fc0ae500951d040817b010409b2a08082f001f81506c101052800a,
  0x210f008205728040421c010409d3608083f80208154a0101079003f027551b06041af010409d3609415,
  0x4102a8a82]))) (.tip (readGen [0xb8d9b54a8e9d50a0a8a] 13 143
  [0x3f02b95020208e00820551d0404103500609b030410002bc003]))) (.fork (.tip (readGen
  [0x2a3ab8d9b50a0a88] 11 140
  [0x95c04102a9415060411554060a80304d8182540c108000a6010409d2a080814401f8150741010170006,
  0x1040aa5008d95040825a00fc09b5054181])) (.tip (readGen [0x28367552a5cb8a88] 12 142
  [0xfc0ae3a08084a0020815ca0101067004102a9402365410200c8003])))) (.fork (.fork (.fork (.tip
  (readGen [0x2e367552a50a0a88] 11 140
  [0x3654102066404102a0e820208b007e055280474a820407d807e0571d040405c5405f9b02fc10000bc006,
  0xfc09b3a5418108fc03f02a9402])) (.tip (readGen [0xa8e9d50a0d9b5cb8a8a] 12 141
  [0x1802081547411b2a081020402081367551508040fe01040aa5008d9504080ac00fc09b3a5418101cc00a,
  0x2fc100093c03f02a151d060419c00fc09b54b8a840208d007e0572a046ca820408c007e0552e500c082,
  0x1040aa5008e9504082685005f9b]))) (.tip (readGen [0xa94283ab8d86] 10 139
  [0xfc0a82a0808142b80bf5405f9d0304d817e10000de020813a54101016c04102b94023a5410200b800b,
  0x505410107bc03f02a0e825c54102044c04102a94023a54102040003f02a94020207d00820571504040e6,
  0x10409d36080847c01f8154a011d36081047801f81]))) (.fork (.tip (readGen [0xa0e9b5cb8a86] 7 135
  [0x7ea80c13a0609b0304200037004102a8d95060406b00fc0a83a08d95040802801040ae5074181001000d,
  0x20bf007e0541d360c082f801f815ca011d3608102c001f813654101057c03f02a8e825c6c1020475701,
  0x8204e9b2a0c084480208136a0a83020dc00820551b04041b300fc0aa50080831001f815c74d83])) (.tip
  (readGen [0x2a3ab8d9b50a0a88] 9 138
  [0x54a0e8302053808205528040409c01040ae3a08080b20208154a012e2a0810058020815c741010090009,
  0x1f815ca01010770041026ca82020c2008204e95040415a01040a82a080828601f01]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x283ab8d84] 4 132
  [0x9002081546c101010404102b94020201f808205528040403d01040ae2a0808078020815c74101007c00b,
  0x40419e00fc0ae50080829c01f815474101049404102a8e820203f807e04e95040406300fc09b2a08080,
  0x820541b])) (.tip (readGen [0xb8e9d50a0d86] 10 139
  [0x3055017e740bf2a05f840011e007e0572a0474a82040cc007e04e9b2a0c0820001f813a6c10103e8008,
  0x1040aa2a08084ca020815454101098004102a8e825c54102095404102a94020211f2e]))) (.tip (readGen
  [0x1b50a0e9d5cb8a88] 4 132
  [0xa201f813654101053803f02a8e82020a300820572a040413c010409d36080808e01f815ca01010074007,
  0x820571b04041f801040ae3608083]))) (.fork (.tip (readGen [0xb9428366ca86] 3 131
  [0x1f81505410107c403f02b8a8202097808204e9b04040c001040aa3a080817a02081507410100d8005])) (.tip
  (readGen [0xb8d9b50a0e9d54a8a8a] 10 139
  [0x5e0208154a010106f4041026ca82020db80820551504040f900fc0a82a08081cc01f813a54101026c006,
  0xfc09d3608084])))) (.fork (.fork (.tip (readGen [0x2836b8a84] 11 140
  [0xfc0aa3a09415040825700fc09d36080819e020815074101032c04102a8e8236541020298004])) (.tip
  (readGen [0x2836b8a84] 7 136
  [0x1f81507410105f803f02b9402020be007e0571d0404160010409b2a080812a020815c6c1010010008,
  0x410274a8202109807e05415040418f01040aa3a08083]))) (.fork (.tip (readGen [0x283ab8d84] 12
  142 [0x8204e95040410254060a80304d8182540c108000fe01040ae2a08081f801f81545410101cc004])) (.tip
  (readGen [0x283a7552a36b8a88] 6 134
  [0x5474d83020bd808204d95040417a00fc09d3609415040810700fc0ae5408080a00208154541010110009,
  0x3f0274d82020ff80820572804041fc01040aa360941504081a001040ae36080830e02081])))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xa0e82] 1 129
  [0x6c020815c5410101f00410274d820200c00820571b040401000fc0aa3a080801201f8154a01010020006,
  0x1040a83608081])) (.tip (readGen [0xa0d9b5cb8a86] 5 133
  [0x36020815ca0101082404102a8e82020ff00820541d04041fd00fc09d3608083a40208150741010144007,
  0x7e04e95040421d01040aa3a08084]))) (.tip (readGen [0x2a3ab9428366ca88] 7 136
  [0x1f815054101092403f0274d82020d180820551d040418f01040aa50080821e01f81506c1010438005]))) (.fork
  (.tip (readGen [0xa8e9b5cb8a86] 3 131
  [0x2081506c10107c803f02b94020209c807e04d95040412301040a83a08081120208154a01010050005])) (.tip
  (readGen [0x6d4283a7552a5cb8a8a] 7 135
  [0x40a0807e04e9b04040f100fc0ae5408d9504080de01040ae54a0181031003f02b8e823654102008000c,
  0x20c0007e05528046ca82040ab807e05728046ca82040a9007e0552804b8e82040a6807e0571d046ca82,
  0x20815c6c101070d5017e540c1040018900fc0ae50080831001f815c74d83])))) (.fork (.fork (.fork (.tip
  (readGen [0xa0d9d5cb8a86] 5 133
  [0xfc0ae3a54181063404102b9502020a2007e04e950404081010409b2a08080ca020813a6c1010128008,
  0x20815c74101082404102b9402020fe807e0551d04041f6])) (.tip (readGen [0x2a3aa0d9b5cb8a88] 11
  140 [0x211f807e057283a0c08336020815ca0101042c04102a94023654102041004102b9402365410202ac007,
  0x3f0274a8202131807e0542e2a0c084ae021013aa0a83]))) (.tip (readGen [0x2854a8e9b5cb8a88] 6 134
  [0x2081546c101079003f02a9402020a500820571b040414800fc09b2a08081d001f815474101036c005]))) (.fork
  (.tip (readGen [0xa0e9b5cb8a86] 10 139
  [0x2a8e820208400820541b04040ce00fc09d360808194020815c6c101032003f02a9402365410201bc005, 0x41]))
  (.tip (readGen [0xa0eaa36b8a86] 10 139
  [0x2b8e9b060419800fc09b545418103d803f02a8d8202064008204d9504040a3010409b5c5418100b4008,
  0x8204e9b040422101040ae54080839001f8154a0101070003f]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x285cb8d84] 7 136
  [0xbc01f815c54101025404102a0e8202015007e05728040402801040aa3a080804001f8136541010010006,
  0x1040ae3a08081])) (.tip (readGen [0x2e3a7552a50a0d88] 9 138
  [0x2a0e820211b808205728040422e00fc0ae2a080845001f813a54101059004102a94023a6c10203d4005, 0x41])))
  (.tip (readGen [0xa0e9d5cb8d86] 3 131
  [0x76020813a6c10104cc03f02b950202094807e05728040412800fc0ae5008080380208154741010048009,
  0x1f815c54101075803f02b8d82020b7807e0571d040413d010409b2a08082]))) (.fork (.tip (readGen
  [0x2e366ce9d50a0a88] 10 140 [0x820571d0404100010409d2a08081ec01f81547410102a0003])) (.tip
  (readGen [0xa94283ab8d86] 7 135
  [0x40810e00fc0aa5ca0181037804102a941b060406b00fc0aa500971d040802a00fc0ae5074181008000f,
  0x6a003f02a0e9b060419400fc0ae3a6c1810644041026ca82020c4007e05528040415f01040a83a09715,
  0x41130082055280474d8204112007e0541504041eb01040a8545418106e17017ea00c13a060950304200,
  0x82057280474d8204115007e055280474d82])))) (.fork (.fork (.fork (.tip (readGen
  [0xb8d9d50a0a86] 8 137
  [0xc4020813a54101038003f02b8e820204c007e0541d040409601040aa5008080d0020815ca0101015800b,
  0x4041da00fc0ae5408082d8020813654101058c0410274a82020ac007e04d9504040f4010409d2a08081,
  0x820551d])) (.tip (readGen [0xb8e9d50a0d9b54a8a8a] 13 143
  [0x3f02a940202134807e04e9b2a0c0815c01f813a6c10101d0003]))) (.tip (readGen
  [0x1d54a942836b8a88] 11 140
  [0x3a5410208f404102a94020206580820541d046ca8204053007e04d9d2a0c080e00208136541010170006,
  0x1040aa5074181096803f02a9402]))) (.fork (.tip (readGen [0xa0eaa5cb8d86] 10 139
  [0xfc0ae2a080814601f813a54101017804102a94023a5410200b95017ea00bf3605f9502fc20000b4006,
  0x20813a6ca83020cc007e0572a04040fa])) (.tip (readGen [0x2a3aa0d9b5cb8a88] 8 136
  [0x404b00820572804a8e820403c807e057280404055010809b5054181008403f02a8e82506c102001401c,
  0x36a0a83020a1007e0542e360c0823c0208150b8d830206d007e05728046ca820404c80820551d046ca82,
  0xc080820542e3a0c082fe01f815ca012a3a08102fa01f815ca0e83020b28082055283a0c082c602101,
  0x8204d9d2a0c083740208154a011d360810368020813aa0d83020d5008204ea8360c08314a00c12a06082,
  0x82a00bf3605f9502fc200087c03f02a9402365410207680410274d825454102072803f0274d82020e200,
  0x60423600fc0aa505418108d003f02b9402545410208cc03f0275415060422b00fc09d5054181089d501,
  0x3f02b94025454102094803f02a9415])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0xb8e9d54a9428366ca8a] 5 133
  [0x4a8d820408300820541d04040d300fc0ae2a080810401f813a6c10100f803f02b8d823a541020008008,
  0xfc0aa50080841e01f813a54101078403f02a0a82020ee80820541d])) (.tip (readGen [0xa8ea836b8a86]
  10 139 [0x5c741020660041026d415060411300fc0aa36080821201f815c74101033003f02a9402365410202a0008,
  0x7e0572a040422201040ae500808430020813a6c101070003f02a9402]))) (.tip (readGen
  [0xb8d9b54a8e9d50a0a8a] 12 141
  [0x60410200fc09d545418103f003f02a972806040ac01040ae5408e95040807300fc0a8547418100c0009,
  0x2b95023654102093c03f02a8e8236541020669401826c0bf040011b5c0609d02fc100046003f02a971d, 0x41])))
  (.fork (.tip (readGen [0xb8d9b50a0a86] 10 139
  [0x3f0274a820207c80820551d040409b00fc09b2a08080f601f8150741010160004])) (.tip (readGen
  [0x2a3aa0d84] 9 138
  [0x8205728040423701040ae3a080845c01f815c54101061004102a94025c6c10200b0004])))) (.fork (.fork
  (.fork (.tip (readGen [0xb8d9d50a0a86] 10 139
  [0x26ca8202065007e0551d040409d00fc0aa5008e95040806f00fc0aa5008080b6020815c741010160006,
  0xfc09b3a5418108f003f])) (.tip (readGen [0x2a3ab9428366ca88] 12 142
  [0x4102a0e8202120008205528360c082340208150541010430003]))) (.tip (readGen [0xa0eaa5cb8d86] 8
  137 [0x16020813a5410105b004102a9402020ac80820572a040415801040ae5408081c4020815c74101008c008,
  0x3f0274d8202116807e0571504041ed010409b2a08083]))) (.fork (.tip (readGen
  [0x2e54a8e9d50a0d88] 6 134
  [0x820552e3a0c083200208154a0e83020c700820551b04040e801040ae2a08081b0020813a6c10101a800b,
  0x5054101087803f02a8a82020f2008404eaa360c0834a01f0154a011d36081034401f8154b9403020c980,
  0x20815ca012a3a081044601f81])) (.tip (readGen [0x2a3ab8d9b50a0a88] 6 134
  [0x5ca010105e003f02a0a82020b9007e0571d040416a00fc0ae3654181053004102a8e825c54102009c00b,
  0x2a08083d4020813654101079803f02a0e823654102078804102a9402020ec008204dae2a0c0832602081,
  0x7e04d9504041ff010409d]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x2e3a7552a50a0d88] 4 132
  [0x62020815074101034803f0274a8202023007e04e9b040403d01040ae2a080802e0208154a0101004c007,
  0x7e05728040413401040a83a08082])) (.tip (readGen [0xa8eae50a0d86] 10 139
  [0x20815c54101095803f02a0a820212380820541d040423e01040aa506c18103dc004]))) (.tip (readGen
  [0x1b3a754285cb8a88] 4 132
  [0x1001f815c6c101078003f02a8e820209d0082055280404138010409b2a080803e020815c741010074006,
  0xfc0ae3608084]))) (.fork (.tip (readGen [0xa0e82] 3 131
  [0xa002081506c10105bc03f0274d820209900820551b04040b901040ae36080807601f815c6c1010070006,
  0xfc0ae2a08083])) (.tip (readGen [0x283a7552a36b8a88] 11 140
  [0x3a6c102096803f0274d825054102095c03f02a8d8202067807e04d9504040a200fc09b505418101c0005,
  0x3f02a9402])))) (.fork (.fork (.tip (readGen [0xb8a82] 1 129
  [0x2081506c101073003f02b8d8202043007e0541d040407c00fc0aa3a08080f00208136541010034005])) (.tip
  (readGen [0x2a3ab8d9b50a0a88] 6 134
  [0xfc0ae3654181053004102a94025c54102050004102a8e825c54102009c04102a0e825c54102009800d,
  0x5e804102b9402020bc0082055283a0c082ea01f81505410105c804102b9502020b6808205515040415d,
  0x41026ca82020f3008204dae2a0c0832601f81547411b2a08102f601f813a54101]))) (.fork (.tip
  (readGen [0xa152a3ab8d86] 11 141 [0x7e05715040411901040aa2a080820801f81547410103f4003]))
  (.tip (readGen [0x283a74d9b5cb8a88] 4 132
  [0x402081546c10107e404102b9402020fc00820572804041d101040a82a080833c01f81506c1010120008,
  0x3f02a8e820210c808204e9b040420700fc09b2a08084]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x2a50a0eae366ca88] 4 132
  [0x5402081506c101030804102a940202047807e04e95040408d00fc0aa500808078020813a6c101005c007,
  0x8205715040412b01040a82a08082])) (.tip (readGen [0x2e3a75428366ca88] 6 134
  [0x50a8e8302083807e0551d04040d8010409d36080813c01f815c54101020c03f02b8d823a54102000c00c,
  0x2a08083be020813aa0d83020d0008204eae2a0c0832001f813a6ca83020ba80820551d360c0821a02081,
  0x8205415040421000fc0aa5008e9504081e200fc0aa]))) (.tip (readGen [0xb952a3a75428366ca8a] 8
  137 [0xa401f815474101089404102a9402020ca80820551b040411000fc0aa2a080814801f813a6c10101b0006,
  0xfc0a82a08084]))) (.fork (.tip (readGen [0xa0eae366ca86] 5 133
  [0xfc0a82a080812201f815c54101024003f026ca8202024808205528040403e00f809d5c54181009400c,
  0x1040ae2a080834801f813a5410105d003f02a8a8202096807e0551d040412600fc0aa3a0941b0408106,
  0x410274d8202107807e0541504041e9])) (.tip (readGen [0xb9428366ca86] 8 137
  [0x4102a0e8202112807e0551d040419500fc0a82a08082fa01f81506c10100a4004])))) (.fork (.fork (.fork
  (.tip (readGen [0xa0eaa36b8a86] 7 135
  [0x5474d83020bf007e04d95040415600fc09b5454181054403e027551b060411d01040a8546c1810250009,
  0x410274d82020f2807e0552804041c301040ae540808366020813a6c12e2a081032c01f81])) (.tip (readGen
  [0xa8e9d50a0d9b5cb8a8a] 13 143
  [0x2128807e04d95040411c00fc0ae5408d9504080ae010409b3a5418101d403f02a8e82365410200cc005,
  0x4102a9402]))) (.tip (readGen [0x283ab8d84] 6 134
  [0xfc0aa5008d95040804d01040ae5074181009c03f02a94025c74102009803f02b8e823654102000c00d,
  0x5408082aaa00c13a05f9b02fca817e10002a002081547410103a004102b8a820204f007e04e950404066,
  0x3f02b94023a6c102088c03f02b8e9b060419000fc0a83a6c181063804102b8e95060417500fc0ae]))) (.fork (.tip
  (readGen [0xa0e9d36b8a86] 12 141
  [0x20df80820541d360c0833401f81547411b5054182046804102a8e9b060410c010409b505418103f0005,
  0x1f8136a8a83])) (.tip (readGen [0xa0e9d36b8a86] 3 131
  [0xee020813654101075803f02a8d82020e9807e0541b04041d000fc0ae3608082760208150541010300008,
  0x3f0274d8202103007e0551d040420501040ae5008083]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x2e367552a50a0a88] 12 142
  [0x26ca82020ce008205528040410200fc0aa5008e9504080fe01040a83a0808158020815c7410100c0005, 0x41]))
  (.tip (readGen [0x2836b8e9d54a8a88] 11 140
  [0x4102a940202130807e055280474a820412d007e04e9b2a0c0814c01f813a6c1010288004]))) (.tip
  (readGen [0x2e50a0d84] 4 132
  [0x20815054101081c03f0274d82020cf008205728040418c00fc0aa3a08082620208150741010200005]))) (.fork
  (.tip (readGen [0xb8d9b54a8e9d50a0a8a] 14 145 [0x1040ae54080816002081547410100d0002]))
  (.tip (readGen [0x283a74d9b5cb8a88] 7 136
  [0x1f81365410106e004102a8d82020d8807e0572804041b000fc09d3608082f802081506c1010370005])))) (.fork
  (.fork (.tip (readGen [0xa94283ab8d86] 11 141
  [0x1f813a6c10108fc03f02a0a82020df00820552804040fb00fc0ae2a08080e001f813a5410100bc005])) (.tip
  (readGen [0x283a74d84] 4 132
  [0x20815c54101074403f02b9402020cf007e04e9b040418c01040aa36080818601f815c6c10100fc005]))) (.fork
  (.tip (readGen [0x7552a50a0d9b5cb8a8a] 7 135
  [0x8404d9d2a0c082a401f815ca010103c57017ea80bf3606095030420003c004102a94023654102019c00e,
  0x64403f02b94023a6c10206240410274d82020c4007e0552804b8e82040bf007c0571d046ca82040bb00,
  0x4c01f815ca0e83020f400820541d04041e7010409d506c18106c404102a0e95060419401040ae3a54181,
  0x208154a011d2a08104])) (.tip (readGen [0x2e36a0e9d54a8a88] 11 140
  [0x207d8082057280474a8204055807e057280474a8204053008205528040407200f80a83a5418100bc00a,
  0x5c060aa02fd4017c740bf2a05f85000df0082055280474a8204082007c055282a0c081fa0210154a0a83,
  0x82055280474d8204133007e04e9b0404263])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x754285cb8d86] 5 133
  [0xfc0ae3a080829e01f81547410104fd70182a00c13605f950304200009404102a940236541020008006,
  0x7e0541d04b8d82040c68082057150404174])) (.tip (readGen [0x2a3aa0d9b5cb8a88] 9 138
  [0xb8020813a6c101071804102a0d82020c300820541d040416400fc0ae5008081e601f81547410101e8009,
  0x1f81505410108dc03f02a940202110007e057280404217010409b2a08083]))) (.tip (readGen
  [0x285cb8d84] 2 130
  [0x6c020815c6c10104b804102b8e820209380820551d040412101040ae50080824001f8150741010068007,
  0x7e0571504041d5010409b2a08082]))) (.fork (.tip (readGen [0xb8da83a74a86] 10 139
  [0xfc0aa3a080822401f815ca010103e403f026ca8202067007e0551504040a100fc0aa505418101bc006,
  0xfc09d3609415040823c])) (.tip (readGen [0xb94283a74d86] 6 135
  [0x1f81505410106bc04102a0d82020d2807e0551b04041a201040ae2a0808340020813a6c1010638005])))) (.fork
  (.fork (.fork (.tip (readGen [0x2e36a8e9d50a0a88] 8 136
  [0x3a0c0813001f013aa8a830203680820572a040406001040ae500951d040805600fc0ae5454181008c013,
  0xc2020815ca012a2a08101d801f813aa8a830207000840551b2a0c081a801f8154b94030204c807e0552e,
  0xb4020815ca811b2a08103060208154a011b2a081030201f81547411b2a08102c601f81547411b2a08102,
  0x8d803f026d515060423400fc0aa5008d95040821f010409d2a08083d8a80c15005f9b0304a818210003,
  0xfc0ae5008d950408241010409b5454181])) (.tip (readGen [0xb8e9d50a0d9b54a8a8a] 10 139
  [0x7e04e95040424601040aa50080845e01f815c74a83020cc007e04e9b2a0c08150020813a6c101028c009,
  0x4102b950202132808205528040426201040ae5408084c0021013aa8a830212a80]))) (.tip (readGen
  [0x283ab8d84] 8 136
  [0x5ca011d2a08100aca80bf5005f825c7410100ac03f02a0e825c5410200a404102a0e823654102001401b,
  0x3001f815074a830204b2e03055017ca00bf3a05f9b02fca817c18000da02081546c12e2a08100d802081,
  0x5c54102044004102a972806040e45405f9b02fc10003895017c6c0bf2a05f8300070007e0571d2a0c081,
  0x6041b400fc0aa5008d95040818a00fc09d365418105855017ea00c13605f9502fc200056004102a8e82,
  0x2c01f813a6c1282a081042802081545410107b003f02a151506041ba01040ae505418106e404102a8d95,
  0x680208154a011d36081045601f8154a011d36081044e020813a6c12e2a081044a01f813a6c12e2a08104,
  0x1f815ca011d36081047001f815474d830211b007e0551d360c084]))) (.fork (.tip (readGen
  [0x2e366d4283a74a88] 9 138
  [0xc6020815054101038403f026ca8202066807e0551504040a000fc0ae50080813e01f813a54101025c008,
  0x3f02b8a820207c00820551d04040ed01040a82a08081])) (.tip (readGen [0xb8e9d50a0d9b54a8a8a] 7
  135 [0x2a081029a01f81546c11d2a081023a020813aa8a830208780820572a04040b100fc0aa3a54181024c00d,
  0x274d9506041d900fc09d360951504081a600fc09d3609715040815700fc09d3608082ac020815c6c11d,
  0x4102a94020212e007e0552e2a0c0844c01f8154a011d2a08103d0020813a54101079403f]))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [0xa0e9d5cb8d86] 5 133
  [0xfc09d36080810201f813654101012804102a8d820202180820572a040404001040ae50741810094009,
  0x3f02b9402020d200840542e360c0833e01f015c74d83020c6807e057150404091])) (.tip (readGen
  [0x2e3a7552a50a0d88] 12 142
  [0x8205415040426801040ae2a080848001f813a54101067004102a94023a6c10203f8004]))) (.tip (readGen
  [0x2a3a754285cb8d88] 6 134
  [0x2fd401826c0bf2a05f84000a0007e0572a04040e801040a85474181009804102a8e823654102000c009,
  0x76004102a94025c6c102064c03f02a8e825c5410205d404102b8e82020aa807e05528046ca82040a62e,
  0x20815c54101]))) (.fork (.tip (readGen [0xb94283a74d86] 3 131
  [0x5e02081506c10104a004102a8e8202068807e0551b04040c100fc0ae2a080818002081506c10100ec008,
  0x3f02a0a82020fb808205728040416f010409d3608082])) (.tip (readGen [0xb8d9b50a0e9d54a8a8a] 13
  143 [0x3f0274d82021348084055282a0c081fe0208154a011d2a081015c01f8154a010101d0004])))) (.fork
  (.fork (.tip (readGen [0xa152a3ab8d86] 5 133
  [0x2b95020209f80820541b04b8a8204083007e0551d040409001040aa36080810a01f81545410101a4008,
  0x1040a82a080841a02081547412836081033e01f815ca01010570041])) (.tip (readGen
  [0x1d54a942836b8a88] 9 138
  [0x7e04e95040422801040a83a080830801f815c74101059004102a94023654102029c004]))) (.fork (.tip
  (readGen [0xa0eae366ca86] 14 145 [0xfc0aa2a08080ec020813a5410100d0002])) (.tip
  (readGen [0xa8ea836b8a86] 7 135
  [0x40814d00fc0ae3a08081e202081547411b2a081012a01f815ca8101015004102a8e825c6c1020010011,
  0x2fc200060003f02a941d060417e00fc0ae500951d040817c00fc0a83a08d95040817600fc0aa500971b,
  0x76404102b94023a6c10206c40410274d825054102068c03f02a8e825054102063d7017ea00c13605f95,
  0xfc09d2a08084b802081545410108c40410275715060422a010409d5454181084c04102a94023654102])))))))))))

/-- The kept slots of step 24. -/
noncomputable def step24Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 1 1 [0x3102fc0800000001])) (.tip (readKept 819 1 [0x1040ae546c1810380001])))
  (.fork (.tip (readKept 398 1 [])) (.tip (readKept 1168 1
  [0xfc0aa507418102d004102b94023a6c102021803f02b9402547410201c403f02a0e825c6c10200e8008,
  0x4102b95020206c00820571d04040d700fc0aa500971b04080d501040aa3a0971b04080b6])))) (.fork (.fork
  (.tip (readKept 230 1 [])) (.tip (readKept 1018 1 [0x1f81546c101008c001]))) (.fork (.tip (readKept
  607 1 [])) (.tip (readKept 1346 1 []))))) (.fork (.fork (.fork (.tip (readKept 129 1 [])) (.tip
  (readKept 916 1 [0x7e040011a0208154a012e3a081008a020813a6c10100ac003]))) (.fork (.tip (readKept
  507 1 [])) (.tip (readKept 1250 1 [])))) (.fork (.fork (.tip (readKept 322 1 [0x10408000c0001]))
  (.tip (readKept 1087 1 []))) (.tip (readKept 697 1
  [0xfc0ae3a08081420208154a012e3a0810134b80bf3a05f9b02fc180021003f02b9502506c10201ec006,
  0x4102b950202064007e0572a04040b7]))))) (.fork (.fork (.fork (.fork (.tip (readKept 78 1 [])) (.tip
  (readKept 877 1 []))) (.fork (.tip (readKept 463 1 [])) (.tip (readKept 1211 1 [])))) (.fork
  (.fork (.tip (readKept 275 1 [])) (.tip (readKept 1052 1 [0x1f813a6c10100e4001]))) (.fork (.tip
  (readKept 643 1 [])) (.tip (readKept 1380 1
  [0x3f02b950202039807e05528040404d01040ae3a6c1810118003]))))) (.fork (.fork (.fork (.tip (readKept
  189 1 [0x20815c741010314001])) (.tip (readKept 973 1 []))) (.fork (.tip (readKept 561 1 [])) (.tip
  (readKept 1306 1 [])))) (.fork (.fork (.tip (readKept 360 1 [])) (.tip (readKept 1129 1 [])))
  (.tip (readKept 760 1 [0xfc0b15c741810380001])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 39 1 [])) (.tip (readKept 846 1 [0x8204e9b040406200fc0ae3a6c1810118002]))) (.fork (.tip
  (readKept 431 1 [0x18817e040002402081506c1010024002])) (.tip (readKept 1190 1
  [0x1040ae540808192020815c6c1010288002])))) (.fork (.fork (.tip (readKept 250 1 [])) (.tip
  (readKept 1035 1 []))) (.fork (.tip (readKept 623 1 [0x208154741010300001])) (.tip (readKept 1364
  1 [0x1f8150741010080001]))))) (.fork (.fork (.fork (.tip (readKept 160 1 [])) (.tip (readKept 953
  1 []))) (.fork (.tip (readKept 533 1 [0x3f02a94023a6c1020220001])) (.tip (readKept 1278 1
  [0x1040ae54a0181021403f02b94023a6c102011c002])))) (.fork (.fork (.tip (readKept 341 1
  [0x3f02b941d06040df0104080034804102b940202061807c0542e360c0816a020813a6c1010258005])) (.tip
  (readKept 1112 1 [0x2081547412e3608101be01f815ca81010324002]))) (.tip (readKept 731 1
  [0x3f020007600fc0aa5008080b001f815ca01010038003]))))) (.fork (.fork (.fork (.fork (.tip (readKept
  106 1 [])) (.tip (readKept 894 1 [0xfc0aa500971b040804501040a83a080807201f815c7410100ac003])))
  (.fork (.tip (readKept 479 1 [])) (.tip (readKept 1229 1 [0x1040b15ca01810350001])))) (.fork
  (.fork (.tip (readKept 292 1 [])) (.tip (readKept 1070 1 [0x20815c6c1010160001]))) (.fork (.tip
  (readKept 659 1 [])) (.tip (readKept 1400 1 []))))) (.fork (.fork (.fork (.tip (readKept 209 1
  [0xfc0a85c6c181014003f02b9528060404301040a85c741810108003])) (.tip (readKept 1002 1 []))) (.fork
  (.tip (readKept 586 1 [])) (.tip (readKept 1329 1 [])))) (.fork (.fork (.tip (readKept 379 1 []))
  (.tip (readKept 1150 1 [0x4102000a501040aa3a080812c01f81546c10101c0003]))) (.tip (readKept 786 1
  [0x2e02fc080036404202b8e8202063007c057283a0c0816c0208154a010102a4004]))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 17 1 [0x3102fc0800008001])) (.tip (readKept 833 1 [])))
  (.fork (.tip (readKept 408 1 [])) (.tip (readKept 1181 1 [])))) (.fork (.fork (.tip (readKept 238
  1 [])) (.tip (readKept 1026 1 [0x20813a6c10102ec03f02000b100fc0a83a080811c02081546c101011c004])))
  (.fork (.tip (readKept 615 1 [])) (.tip (readKept 1354 1 []))))) (.fork (.fork (.fork (.tip
  (readKept 141 1 [0x1040a83a08080c0b80bf5005f9d02fc18000ec002])) (.tip (readKept 933 1
  [0x208154a010100e0001]))) (.fork (.tip (readKept 519 1 [])) (.tip (readKept 1265 1
  [0x208154a01010138001])))) (.fork (.fork (.tip (readKept 330 1
  [0x3f020009900fc0aa3a08080b001f8150741010070003])) (.tip (readKept 1103 1 []))) (.tip (readKept
  717 1 [0x8204e9b040407801040ae54a018100ecd8182040006e020815ca0101007c004]))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 92 1 [])) (.tip (readKept 885 1 []))) (.fork (.tip (readKept 471 1
  [])) (.tip (readKept 1220 1 [0x1f81547410101ec001])))) (.fork (.fork (.tip (readKept 284 1 []))
  (.tip (readKept 1061 1 []))) (.fork (.tip (readKept 651 1 [])) (.tip (readKept 1391 1 [])))))
  (.fork (.fork (.fork (.tip (readKept 198 1 [])) (.tip (readKept 989 1 []))) (.fork (.tip (readKept
  572 1 [])) (.tip (readKept 1321 1 [])))) (.fork (.fork (.tip (readKept 371 1
  [0x820572a040405601040ae54a018100d4002])) (.tip (readKept 1141 1 [0x1f8162b810101e8001]))) (.tip
  (readKept 771 1 [0x1f815074101037803f02b9402547410202d8002])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 57 1 [])) (.tip (readKept 863 1
  [0x1f815c6c10103597017ea80bf3605f830004d007e0542e360c080fe01f815ca810101e4004]))) (.fork (.tip
  (readKept 452 1 [])) (.tip (readKept 1199 1 [0xfc0ae62741810328001])))) (.fork (.fork (.tip
  (readKept 263 1 [])) (.tip (readKept 1043 1 []))) (.fork (.tip (readKept 633 1 [])) (.tip
  (readKept 1372 1 [0xfc09d546c181015c001]))))) (.fork (.fork (.fork (.tip (readKept 177 1
  [0x208154a010100ec04102b94020201b80820541d04040280104080007c004])) (.tip (readKept 961 1 [])))
  (.fork (.tip (readKept 549 1
  [0x7e0572a3a0c08130020815ca012a3a0810116b80c1500609b02fc180018c04102b9402546c10200b0007,
  0xfc0aa3a080815a020815ca010102ac04102b94020205000])) (.tip (readKept 1288 1
  [0x1f8154741010138001])))) (.fork (.fork (.tip (readKept 350 1 [])) (.tip (readKept 1120 1
  [0x3a0941b040808e500610100042808204ea8360c080b801f8154a011d36081008e01f01506c10100d000a,
  0x4040c101040aa506c18102e004102a941d06040b001080ae506c181029803f02b941d060409c01040aa,
  0x820541d]))) (.tip (readKept 747 1 [0x4102a94025c6c1020380001]))))) (.fork (.fork (.fork (.fork
  (.tip (readKept 119 1 [0x3f02b95020203600820552e3a0c08032b80bf5405f9d02fc180002c003])) (.tip
  (readKept 905 1 []))) (.fork (.tip (readKept 494 1 [])) (.tip (readKept 1238 1
  [0x4102b9402546c1020064001])))) (.fork (.fork (.tip (readKept 308 1 [])) (.tip (readKept 1079 1
  []))) (.tip (readKept 678 1 [0x4102a8e820205bb102fc08001f8002])))) (.fork (.fork (.fork (.tip
  (readKept 219 1 [])) (.tip (readKept 1010 1 []))) (.fork (.tip (readKept 598 1 [])) (.tip
  (readKept 1338 1 [])))) (.fork (.fork (.tip (readKept 389 1 [0x1f815ca8101009c001])) (.tip
  (readKept 1158 1 [0x1f815ca012a36081016a01f815ca0101026c002]))) (.tip (readKept 802 1 []))))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 11 1 [])) (.tip (readKept 827 1
  []))) (.fork (.tip (readKept 402 1 [])) (.tip (readKept 1175 1 [])))) (.fork (.fork (.tip
  (readKept 234 1 [])) (.tip (readKept 1022 1 []))) (.fork (.tip (readKept 611 1
  [0xfc09d36080810c02081547410101c4002])) (.tip (readKept 1350 1 []))))) (.fork (.fork (.fork (.tip
  (readKept 133 1 [])) (.tip (readKept 927 1 [0x2e02fc08001c4001]))) (.fork (.tip (readKept 513 1
  [0xfc0ae5008081b8b80bf020009700fc0a85c741810238003])) (.tip (readKept 1260 1
  [0x4801f8154b8e830204eae02fd5017e740bf060009c00fc0ae3a6c181020003f02b94023a6c1020170009,
  0x3f02b94020206080820572a500c0817601f815c7410102e804102b952806040b001040ae5408081])))) (.fork
  (.fork (.tip (readKept 326 1 [])) (.tip (readKept 1095 1 []))) (.tip (readKept 706 1
  [0x20815ca010101e8001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 86 1
  [0x20815074101032c04102a940202055a802fc0800140041027541b060404201040aa506c18100b0005])) (.tip
  (readKept 881 1 []))) (.fork (.tip (readKept 467 1 [])) (.tip (readKept 1216 1
  [0x4102a94025c6c1020118001])))) (.fork (.fork (.tip (readKept 280 1 [])) (.tip (readKept 1056 1
  [0x1040aa5c6c18100d4001]))) (.fork (.tip (readKept 647 1 [])) (.tip (readKept 1384 1 [])))))
  (.fork (.fork (.fork (.tip (readKept 194 1 [])) (.tip (readKept 981 1 []))) (.fork (.tip (readKept
  566 1 [0x7e04e9b040408b00f80ae3a6c1810114002])) (.tip (readKept 1314 1 [])))) (.fork (.fork (.tip
  (readKept 365 1 [0x1040a85474181027c001])) (.tip (readKept 1135 1 []))) (.tip (readKept 766 1
  [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 50 1
  [0x7e0572804040c401040aa3a080814ec40bf020008901040ae5408e9b04080845c05fa802fc10000c8006,
  0x410274d820206780])) (.tip (readKept 853 1 []))) (.fork (.tip (readKept 441 1
  [0x2b8d8202050807e0552804b8d820404d008204eae360c0810801f8154b94030203fb102fc0800124007,
  0xfc0aa5008081ac020815ca8101029c041])) (.tip (readKept 1194 1 [0x7e0572a040409a00fc08001e4002]))))
  (.fork (.fork (.tip (readKept 257 1 [])) (.tip (readKept 1039 1 []))) (.fork (.tip (readKept 627 1
  [])) (.tip (readKept 1368 1 []))))) (.fork (.fork (.fork (.tip (readKept 171 1 [])) (.tip
  (readKept 957 1 []))) (.fork (.tip (readKept 542 1 [])) (.tip (readKept 1283 1
  [0x1040ae500808086020815ca010100b0002])))) (.fork (.fork (.tip (readKept 346 1 [])) (.tip
  (readKept 1116 1 [0xfc0aa5c7418102ec001]))) (.tip (readKept 737 1
  [0x1040ae3a08081340208100046008205528040408400fc0ae3a08080ca020815ca01010164005]))))) (.fork
  (.fork (.fork (.fork (.tip (readKept 113 1 [0x2e02fc0800114001])) (.tip (readKept 899 1 [])))
  (.fork (.tip (readKept 489 1 [0xf809d546c18102d4001])) (.tip (readKept 1234 1
  [0xfc0ae546c1810118001])))) (.fork (.fork (.tip (readKept 296 1 [])) (.tip (readKept 1074 1 [])))
  (.tip (readKept 670 1 [])))) (.fork (.fork (.fork (.tip (readKept 214 1 [])) (.tip (readKept 1006
  1 [0x8205728040406c00fc0ae500951d040801901040aa5ca0181002c003]))) (.fork (.tip (readKept 593 1
  [0x2a02fc080004c001])) (.tip (readKept 1334 1 [])))) (.fork (.fork (.tip (readKept 383 1 []))
  (.tip (readKept 1154 1 [0x20815ca010101ec001]))) (.tip (readKept 794 1 []))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 29 1 [0x3102fc0800020001])) (.tip (readKept 841 1
  []))) (.fork (.tip (readKept 419 1 [0x3102fc0800044001])) (.tip (readKept 1186 1
  [0x1f815c6c10101f0001])))) (.fork (.fork (.tip (readKept 243 1
  [0x2b8e82020632e02fd4017e080018002081546c10102f004102b941d06040b600fc0ae3a6c18102d0008,
  0x208100071007e0572a3a0c081aa020815ca8101033403f])) (.tip (readKept 1030 1
  [0xfc080032c04102a94020203a00820541d040405000fc09d3608080840208154a0101008c005]))) (.fork (.tip
  (readKept 619 1 [0x1040a85c741810080001])) (.tip (readKept 1360 1 [0x1f8154741010220001])))))
  (.fork (.fork (.fork (.tip (readKept 149 1
  [0x2b951b060409a01040ae54a018101fc04102a8d820203cb102fc080014403f02b9402547410200c8007,
  0x1040ae5408081ac01f8154741010310041])) (.tip (readKept 946 1 []))) (.fork (.tip (readKept 526 1
  [])) (.tip (readKept 1272 1 [])))) (.fork (.fork (.tip (readKept 335 1 [])) (.tip (readKept 1107 1
  [0x4102c570250741020328001]))) (.tip (readKept 726 1 []))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 100 1 [0x1f815c6c10100e0001])) (.tip (readKept 889 1 []))) (.fork (.tip (readKept 475 1
  [])) (.tip (readKept 1224 1 [0x8204eaa360c0816a020813a6c101026c002])))) (.fork (.fork (.tip
  (readKept 288 1 [])) (.tip (readKept 1066 1 []))) (.fork (.tip (readKept 655 1 [])) (.tip
  (readKept 1396 1 []))))) (.fork (.fork (.fork (.tip (readKept 202 1 [])) (.tip (readKept 997 1
  []))) (.fork (.tip (readKept 579 1 [0x4102b94023a6c1020220001])) (.tip (readKept 1325 1 []))))
  (.fork (.fork (.tip (readKept 375 1 [])) (.tip (readKept 1146 1
  [0x820571b040409a00fc0ae5008080fe01f815c6c1010194003]))) (.tip (readKept 776 1 [])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 67 1 [0x3f02a0e820201f3102fc0800078002])) (.tip
  (readKept 869 1 []))) (.fork (.tip (readKept 459 1 [])) (.tip (readKept 1206 1
  [0x1f815c6c10101a404102a8e825c6c1020114002])))) (.fork (.fork (.tip (readKept 268 1 [])) (.tip
  (readKept 1048 1 [0x20813a6c10102e803f02b95023a6c102027403f02a971b0604097010409d5c6c1810200004])))
  (.fork (.tip (readKept 639 1 [])) (.tip (readKept 1376 1
  [0x9c01f813a6c10102600410274d8202037807e0572a040404400fc0ae3a0808072020815ca010100ac006,
  0x8204001]))))) (.fork (.fork (.fork (.tip (readKept 184 1 [])) (.tip (readKept 965 1 []))) (.fork
  (.tip (readKept 555 1 [])) (.tip (readKept 1295 1 [])))) (.fork (.fork (.tip (readKept 354 1 []))
  (.tip (readKept 1125 1 [0x3f02c57023a6c1020350001]))) (.tip (readKept 756 1 []))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 124 1 [])) (.tip (readKept 910 1
  [0x1040ae5008081bc020813a6c101035c03f02b951d06040b601040ae3a0808164020815ca010102a4005]))) (.fork
  (.tip (readKept 501 1 [])) (.tip (readKept 1245 1 [])))) (.fork (.fork (.tip (readKept 318 1
  [0xfc0800024001])) (.tip (readKept 1083 1 []))) (.tip (readKept 687 1 [])))) (.fork (.fork (.fork
  (.tip (readKept 224 1 [])) (.tip (readKept 1014 1 []))) (.fork (.tip (readKept 602 1 [])) (.tip
  (readKept 1342 1 [])))) (.fork (.fork (.tip (readKept 394 1 [])) (.tip (readKept 1163 1 [])))
  (.tip (readKept 811 1 []))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 7 1 [])) (.tip (readKept 821 1 []))) (.fork (.tip (readKept 400 1 [])) (.tip (readKept
  1171 1 [])))) (.fork (.fork (.tip (readKept 232 1 [])) (.tip (readKept 1020 1 []))) (.fork (.tip
  (readKept 609 1 [0x2081547410102d4001])) (.tip (readKept 1348 1 [0x10409d546c181004c001])))))
  (.fork (.fork (.fork (.tip (readKept 131 1 [])) (.tip (readKept 919 1 []))) (.fork (.tip (readKept
  510 1 [])) (.tip (readKept 1255 1 [])))) (.fork (.fork (.tip (readKept 324 1
  [0x7e040009e020813a6c10100ec002])) (.tip (readKept 1091 1 []))) (.tip (readKept 700 1 [])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 83 1 [0x1040aa500808172a80c1500609b02fc1800298002]))
  (.tip (readKept 879 1 [0x1040ae626c1810380001]))) (.fork (.tip (readKept 465 1 [])) (.tip
  (readKept 1213 1 [])))) (.fork (.fork (.tip (readKept 278 1 [])) (.tip (readKept 1054 1
  [0x7e0541b040409301040a83608080ea020813a6c1010068003]))) (.fork (.tip (readKept 645 1 [])) (.tip
  (readKept 1382 1 []))))) (.fork (.fork (.fork (.tip (readKept 191 1
  [0x206f00820552804b8d820406c8082055280474d820405a008204e9b0404067010409d5c6c18100e8005,
  0x4102b8d82])) (.tip (readKept 978 1 [0x2e02fc0800218001]))) (.fork (.tip (readKept 564 1 []))
  (.tip (readKept 1309 1 [])))) (.fork (.fork (.tip (readKept 362 1 [])) (.tip (readKept 1132 1
  [0x1f810005f807e0572a04040a300fc0ae54080811601f815c7410101a4004]))) (.tip (readKept 762 1 []))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 44 1 [0x3102fc08000bc001])) (.tip (readKept 849
  1 []))) (.fork (.tip (readKept 436 1 [0x18817e040009002081506c1010054002])) (.tip (readKept 1192 1
  [0x20815c6c1010268001])))) (.fork (.fork (.tip (readKept 255 1
  [0x1040aa3a6c18102ec03f02a8d8202058807e0541d04a8d82040472802fc080011c004])) (.tip (readKept 1037 1
  []))) (.fork (.tip (readKept 625 1 [0x208150741010204001])) (.tip (readKept 1366 1 []))))) (.fork
  (.fork (.fork (.tip (readKept 165 1
  [0x30c03f02a172a36100816a020815ca811d36081012c01f815ca011d360810122020815ca0101017c00b,
  0x500c081ba01f813a6c101036c04102b9502020693102fc080031c04102b941d06040c501040ae54a0181,
  0x1040ae54a0e840206f80820572a])) (.tip (readKept 955 1 []))) (.fork (.tip (readKept 537 1 []))
  (.tip (readKept 1281 1
  [0x2b9402547410202c003f02a8e82020521d0304080027404102b951d060409c01040ae546c1810200007,
  0x1f815ca012a3a0810176020815ca810102e803f])))) (.fork (.fork (.tip (readKept 344 1 [])) (.tip
  (readKept 1114 1 [0xfc0aa5c7418102d0001]))) (.tip (readKept 734 1 []))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 108 1 [])) (.tip (readKept 896 1
  [0x20815c6c101029803f02b95020204e807e0571d040409c01040ae50080810a0208154a010101c8005]))) (.fork
  (.tip (readKept 484 1 [0x4102a8e8202030b102fc080006c002])) (.tip (readKept 1231 1 [])))) (.fork
  (.fork (.tip (readKept 294 1 [])) (.tip (readKept 1072 1 []))) (.tip (readKept 665 1 [])))) (.fork
  (.fork (.fork (.tip (readKept 212 1 [])) (.tip (readKept 1004 1
  [0x7e0551d04040640104080015570182a80c1500609b030420000d4003]))) (.fork (.tip (readKept 588 1 []))
  (.tip (readKept 1331 1 [])))) (.fork (.fork (.tip (readKept 381 1 [0xfc0a85c74181027c001])) (.tip
  (readKept 1152 1 [0x41020006100fc0a836080806c01f813a6c10100a0003]))) (.tip (readKept 789 1
  []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 23 1 [0x3102fc0800018001]))
  (.tip (readKept 837 1 []))) (.fork (.tip (readKept 413 1 [0x3102fc0800040001])) (.tip (readKept
  1183 1 [])))) (.fork (.fork (.tip (readKept 240 1 [])) (.tip (readKept 1028 1 []))) (.fork (.tip
  (readKept 617 1 [])) (.tip (readKept 1357 1 []))))) (.fork (.fork (.fork (.tip (readKept 144 1
  [0x4102a8d820204a3102fc08001a8002])) (.tip (readKept 944 1 [0x2802fc0800214001]))) (.fork (.tip
  (readKept 521 1 [])) (.tip (readKept 1268 1
  [0x2b950202020807e0552804b8e820401c80820552e3a0c080580208154b9403020159d02fc080007400a,
  0x33803f0274d820205f807e055280474d820404c0082055280474d8204037807e0572a3a6c2010114041,
  0x208154a0101])))) (.fork (.fork (.tip (readKept 332 1 [0x1040aa5008080f801f8150741010194002]))
  (.tip (readKept 1105 1 []))) (.tip (readKept 720 1
  [0x7e04000da020815c74d8302032807e057280474d820402c807e05728040405200fc0ae54a018100c8009,
  0x20815c74101035803f02b950202062007e04e9b040408c01080a85c7418101fd881]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 96 1 [0x17017e04001be01f8154a01010314002])) (.tip (readKept 887 1 [])))
  (.fork (.tip (readKept 473 1 [])) (.tip (readKept 1222 1 [0x3e02b9402547410202d4001])))) (.fork
  (.fork (.tip (readKept 286 1 [])) (.tip (readKept 1064 1 []))) (.fork (.tip (readKept 653 1 []))
  (.tip (readKept 1394 1 [0x1f813a6c101015c001]))))) (.fork (.fork (.fork (.tip (readKept 200 1 []))
  (.tip (readKept 994 1 [0x1040aa5008e9b04080bb00fc0aa50080816201f8150a8e83020472e02fc0800204004])))
  (.fork (.tip (readKept 575 1 [])) (.tip (readKept 1323 1 [])))) (.fork (.fork (.tip (readKept 373
  1 [0x500609d0304100027c001])) (.tip (readKept 1143 1 []))) (.tip (readKept 773 1
  [0x3f02a8e825c6c1020238001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 61 1
  [0x3102fc080003c001])) (.tip (readKept 866 1
  [0xbe01f8154a0e830206e807e055283a0c0818601f8154a0101019803f02a0e820202fb102fc0800178006,
  0x3f02a942e3a10081]))) (.fork (.tip (readKept 457 1 [])) (.tip (readKept 1203 1 [])))) (.fork
  (.fork (.tip (readKept 266 1 [])) (.tip (readKept 1045 1 []))) (.fork (.tip (readKept 636 1 []))
  (.tip (readKept 1374 1
  [0x2cc03e02b8e9b06040a600fc0ae5008e9b040808100fc0ae3a6c181020003f02b94023a6c1020170008,
  0x3f02b950202068007e0572804040c100fc0ae3a0808174020813a6c101]))))) (.fork (.fork (.fork (.tip
  (readKept 180 1 [])) (.tip (readKept 963 1 []))) (.fork (.tip (readKept 551 1
  [0x1040ae5008080c801f815ca010100f0002])) (.tip (readKept 1291 1
  [0x80404500fc0aa3a0808082b80bf5405f9d02fc18000b003f02a151d060402b01040a8546c18100a4008,
  0x820551b04040a000fc0aa50080810e020815ca012a3608100c6020815c7551b])))) (.fork (.fork (.tip
  (readKept 352 1 [])) (.tip (readKept 1123 1 []))) (.tip (readKept 750 1 []))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 121 1 [0xfc0ae50080813e01f8154a0101002c002])) (.tip (readKept 908 1
  []))) (.fork (.tip (readKept 498 1
  [0xbe020813aa8d830206e808204eaa360c08186c40bf02000be00fc09d36080812a02081546c1010198006,
  0x4102b8eaa3610081])) (.tip (readKept 1241 1 [0x3102fc0800350001])))) (.fork (.fork (.tip
  (readKept 314 1 [])) (.tip (readKept 1081 1 []))) (.tip (readKept 681 1 [])))) (.fork (.fork
  (.fork (.tip (readKept 222 1 [])) (.tip (readKept 1012 1 [0x10409d36080810a0208154a0101011c002])))
  (.fork (.tip (readKept 600 1 [])) (.tip (readKept 1340 1 [])))) (.fork (.fork (.tip (readKept 392
  1 [])) (.tip (readKept 1160 1 [0x20815ca0101026c001]))) (.tip (readKept 805 1 [])))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 14 1 [])) (.tip (readKept 831 1 [])))
  (.fork (.tip (readKept 404 1 [])) (.tip (readKept 1179 1 [])))) (.fork (.fork (.tip (readKept 236
  1 [])) (.tip (readKept 1024 1 []))) (.fork (.tip (readKept 613 1 [])) (.tip (readKept 1352 1
  []))))) (.fork (.fork (.fork (.tip (readKept 136 1 [0x18817e040006201f8150741010094002])) (.tip
  (readKept 930 1 []))) (.fork (.tip (readKept 516 1 [])) (.tip (readKept 1263 1
  [0x8204e9b04040cb01040aa5008e9b040807401040aa5074181010cd818204000840208154a01010100005, 0x0]))))
  (.fork (.fork (.tip (readKept 328 1 [0x1f815c7410100ec001])) (.tip (readKept 1099 1 []))) (.tip
  (readKept 712 1 [0x20815ca01010308001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 88 1 []))
  (.tip (readKept 883 1 []))) (.fork (.tip (readKept 469 1 [])) (.tip (readKept 1218 1
  [0xfc09d506c181027c001])))) (.fork (.fork (.tip (readKept 282 1 [])) (.tip (readKept 1058 1
  [0xfc0aa36080815802081546c10101b003f027551b060401901040ae546c181002c004]))) (.fork (.tip (readKept
  649 1 [])) (.tip (readKept 1387 1 []))))) (.fork (.fork (.fork (.tip (readKept 196 1 [])) (.tip
  (readKept 986 1 [0x2e02fc0800300001]))) (.fork (.tip (readKept 569 1 [0x2e02fc08000d4001])) (.tip
  (readKept 1317 1 [])))) (.fork (.fork (.tip (readKept 368 1 [])) (.tip (readKept 1138 1
  [0x7e040004a02081506c101001c002]))) (.tip (readKept 768 1 [])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 55 1 [])) (.tip (readKept 857 1
  [0x4102a8e82020343102fc080013004102b9402547410200a0003]))) (.fork (.tip (readKept 447 1 [])) (.tip
  (readKept 1196 1 [0x7e0551d04040c300fc0800198002])))) (.fork (.fork (.tip (readKept 261 1 []))
  (.tip (readKept 1041 1 []))) (.fork (.tip (readKept 629 1 [])) (.tip (readKept 1370 1 [])))))
  (.fork (.fork (.fork (.tip (readKept 175 1 [0x20815ca012a3608101b201f815ca010102f0002])) (.tip
  (readKept 959 1 []))) (.fork (.tip (readKept 545 1 [])) (.tip (readKept 1286 1
  [0x4040ab00fc09d546c18101d15017ea00bf3a05f8300021807e0551d0404040540609b030410000b0005,
  0x820551b])))) (.fork (.fork (.tip (readKept 348 1 [])) (.tip (readKept 1118 1
  [0x1040ae5408081b002101547412e36081016c01f815c6c10102c804102b94023a6c1020218004]))) (.tip
  (readKept 741 1 [0x20815c6c10101e8001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 116 1
  [0x2e02fc0800118001])) (.tip (readKept 901 1 []))) (.fork (.tip (readKept 492 1 [])) (.tip
  (readKept 1236 1 [])))) (.fork (.fork (.tip (readKept 302 1 [])) (.tip (readKept 1076 1
  [0x1f815ca010101ec001]))) (.tip (readKept 675 1
  [0x20815474101026404102b95020204a2e02fc0800160003])))) (.fork (.fork (.fork (.tip (readKept 216 1
  [])) (.tip (readKept 1008 1 []))) (.fork (.tip (readKept 595 1 [])) (.tip (readKept 1336 1 []))))
  (.fork (.fork (.tip (readKept 386 1 [])) (.tip (readKept 1156 1
  [0x1f8100055008204e9b040407f00fc0aa3608080f602081506c1010164004]))) (.tip (readKept 800 1
  []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 35 1 [])) (.tip (readKept 843
  1 []))) (.fork (.tip (readKept 425 1 [0x3102fc0800060001])) (.tip (readKept 1188 1
  [0x2081507412e3608101be020815ca011d36081016a01f815c741010258003])))) (.fork (.fork (.tip (readKept
  246 1 [])) (.tip (readKept 1032 1 []))) (.fork (.tip (readKept 621 1 [])) (.tip (readKept 1362 1
  []))))) (.fork (.fork (.fork (.tip (readKept 155 1 [])) (.tip (readKept 949 1
  [0x54a010102e803f02b8d820205c807e0552804b8d820405300820552804b8d82040402e02fc08001c8005,
  0x2081]))) (.fork (.tip (readKept 529 1 [])) (.tip (readKept 1274 1 [])))) (.fork (.fork (.tip
  (readKept 337 1 [])) (.tip (readKept 1109 1 [0x4102c570250741020380001]))) (.tip (readKept 729 1
  [0x1f8150741010268001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 103 1 [])) (.tip (readKept
  891 1 []))) (.fork (.tip (readKept 477 1 [])) (.tip (readKept 1226 1
  [0x4202b94023a6c102021803e02b9402547410201c4002])))) (.fork (.fork (.tip (readKept 290 1 []))
  (.tip (readKept 1068 1 []))) (.fork (.tip (readKept 657 1 [])) (.tip (readKept 1398 1
  [0x4102a94023a6c102004c001]))))) (.fork (.fork (.fork (.tip (readKept 206 1 [])) (.tip (readKept
  1000 1 []))) (.fork (.tip (readKept 583 1 [])) (.tip (readKept 1327 1 [])))) (.fork (.fork (.tip
  (readKept 377 1 [0x1040ae540808158020815ca810101b003f02a971d06040195c060aa0304100002c004])) (.tip
  (readKept 1148 1 [0x82040014e01f81546c101014c002]))) (.tip (readKept 781 1
  [0x1080ae3a6c1810328001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 73 1
  [0x6205f810004f007c0571d040409900fc0aa3a080812801f815ca010101e003f02b94023a6c10200dc005])) (.tip
  (readKept 873 1 []))) (.fork (.tip (readKept 461 1 [])) (.tip (readKept 1208 1
  [0x4040bb00fc0ae50080816001f810005200820551d040409d01040ae540808138020813a6c101025c006,
  0x7e05728])))) (.fork (.fork (.tip (readKept 272 1 [])) (.tip (readKept 1050 1
  [0xe801f815c7412a506c182011403f02a94023a6c102010c03f02a0e9b060402b010409d506c18100a400a,
  0x9601f8154a0d830205180820541b040408d00fc0aa506c181022c03f0274d8202043807e05528360c080,
  0xfc0a83608081]))) (.fork (.tip (readKept 641 1 [])) (.tip (readKept 1378 1 []))))) (.fork (.fork
  (.fork (.tip (readKept 186 1 [])) (.tip (readKept 970 1 [0x2e02fc08002d4001]))) (.fork (.tip
  (readKept 557 1 [0xfc0b15c7418100e0001])) (.tip (readKept 1301 1 [])))) (.fork (.fork (.tip
  (readKept 357 1 [0x20815c74101026004102a940202034808205728040405000fc0aa50741810114004])) (.tip
  (readKept 1127 1 []))) (.tip (readKept 758 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept
  126 1 [])) (.tip (readKept 913 1 []))) (.fork (.tip (readKept 504 1 [])) (.tip (readKept 1247 1
  [])))) (.fork (.fork (.tip (readKept 320 1 [0xfc0800054001])) (.tip (readKept 1085 1 []))) (.tip
  (readKept 692 1 [])))) (.fork (.fork (.fork (.tip (readKept 228 1 [])) (.tip (readKept 1016 1
  [0x27404102a0e82546c102023804102b95023a6c10201c804102b951b060405d01040a8546c1810170009,
  0x1f81546c101038c04102a8d8202070807e04eaa360c0817002101546c10102c403f02b94023a6c102]))) (.fork
  (.tip (readKept 604 1 [])) (.tip (readKept 1344 1 [])))) (.fork (.fork (.tip (readKept 396 1 []))
  (.tip (readKept 1165 1 [0x4102b940262741020350001]))) (.tip (readKept 813 1 [])))))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 4 1 [0x3102fc0800004001]))
  (.tip (readKept 820 1 [0x1f815ca0101034c03f02b940254741020300002]))) (.fork (.tip (readKept 399 1
  [])) (.tip (readKept 1169 1 [])))) (.fork (.fork (.tip (readKept 231 1
  [0x7e0572a04040ab01040aa5ca0181014004102a971b060402c00fc0aa5c74181008c004])) (.tip (readKept 1019
  1 []))) (.fork (.tip (readKept 608 1 [])) (.tip (readKept 1347 1 []))))) (.fork (.fork (.fork
  (.tip (readKept 130 1 [])) (.tip (readKept 917 1 []))) (.fork (.tip (readKept 509 1 [])) (.tip
  (readKept 1253 1 [])))) (.fork (.fork (.tip (readKept 323 1 [])) (.tip (readKept 1089 1
  [0x1040ae626c1810380001]))) (.tip (readKept 698 1 [0x1040aa50080818e01f813a6c10101b8002])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 81 1 [0x4102a0e825c6c1020328001])) (.tip (readKept 878
  1 [0x4102a941d06040df00fc0a83a080818a01f815ca810101c0003]))) (.fork (.tip (readKept 464 1 []))
  (.tip (readKept 1212 1 [0x1f815ca01010138001])))) (.fork (.fork (.tip (readKept 276 1 [])) (.tip
  (readKept 1053 1 []))) (.fork (.tip (readKept 644 1 [0x1040aa5c74181015c001])) (.tip (readKept
  1381 1 []))))) (.fork (.fork (.fork (.tip (readKept 190 1 [])) (.tip (readKept 976 1
  [0x3f02b94023a6c1020380001]))) (.fork (.tip (readKept 563 1 [])) (.tip (readKept 1308 1
  [0x2e02fc0800220001])))) (.fork (.fork (.tip (readKept 361 1 [])) (.tip (readKept 1131 1 [])))
  (.tip (readKept 761 1 [0x4102a94020206b80820571d360c081aa020813a6c1010334003])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 41 1 [0x3102fc0800058001])) (.tip (readKept 847 1 [])))
  (.fork (.tip (readKept 434 1 [])) (.tip (readKept 1191 1 [])))) (.fork (.fork (.tip (readKept 253
  1 [])) (.tip (readKept 1036 1 [0x3e02b95023a6c1020220001]))) (.fork (.tip (readKept 624 1 []))
  (.tip (readKept 1365 1 []))))) (.fork (.fork (.fork (.tip (readKept 162 1
  [0x20813a6c101031004102b94020205bb102fc080022804102b94023a6c10200c8004])) (.tip (readKept 954 1
  [0x1f813a6c101002c001]))) (.fork (.tip (readKept 534 1 [])) (.tip (readKept 1279 1 [])))) (.fork
  (.fork (.tip (readKept 342 1 [])) (.tip (readKept 1113 1 []))) (.tip (readKept 732 1 [])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 107 1 [])) (.tip (readKept 895 1 []))) (.fork (.tip
  (readKept 481 1 [0x3102fc0800034001])) (.tip (readKept 1230 1 [0x1f813a6c10102f0001])))) (.fork
  (.fork (.tip (readKept 293 1 [])) (.tip (readKept 1071 1 []))) (.fork (.tip (readKept 661 1
  [0x18817e040002801f815ca01010024002])) (.tip (readKept 1401 1 []))))) (.fork (.fork (.fork (.tip
  (readKept 210 1 [])) (.tip (readKept 1003 1 []))) (.fork (.tip (readKept 587 1 [])) (.tip
  (readKept 1330 1 [0xf80aa5c741810220001])))) (.fork (.fork (.tip (readKept 380 1 [])) (.tip
  (readKept 1151 1 []))) (.tip (readKept 787 1 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 20 1 [0x3102fc0800014001])) (.tip (readKept 835 1 []))) (.fork (.tip (readKept 410
  1 [0x3102fc0800010001])) (.tip (readKept 1182 1
  [0x7e0571d040403700fc0ae500808050020815c6c1010070003])))) (.fork (.fork (.tip (readKept 239 1
  [0x4102a94025c74102037c04102a94020206e80820572804040920104080017c004])) (.tip (readKept 1027 1
  []))) (.fork (.tip (readKept 616 1 [])) (.tip (readKept 1355 1 []))))) (.fork (.fork (.fork (.tip
  (readKept 142 1 [0x3f0274d8202054008205528040408901040a83a08080fa01f815ca010101b4004])) (.tip
  (readKept 941 1 [0x18817e04001c001f815074101019c03f02a0e825c6c10200e8003]))) (.fork (.tip
  (readKept 520 1 [])) (.tip (readKept 1266 1 [])))) (.fork (.fork (.tip (readKept 331 1 [])) (.tip
  (readKept 1104 1 [0x20815ca8101036804102b8e9b06040d500fc0ae5408e9b04080c000fc0ae547418102d0004])))
  (.tip (readKept 718 1 [0x3f0274d8202045007e05728040408901040ae5408080da01f8154741010144004])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 94 1 [])) (.tip (readKept 886 1
  [0x820571b04040b600fc0a83a080816801f815ca010101c4003]))) (.fork (.tip (readKept 472 1
  [0x3f02b94023a6c102027c001])) (.tip (readKept 1221 1 [])))) (.fork (.fork (.tip (readKept 285 1
  [0x4102a0e825c6c1020114001])) (.tip (readKept 1063 1 []))) (.fork (.tip (readKept 652 1 [])) (.tip
  (readKept 1393 1 []))))) (.fork (.fork (.fork (.tip (readKept 199 1
  [0x206c007e0551b04040d101040ae500951b04080c000fc0ae3a0951b04080b600fc0ae54a01810218005,
  0x3f0274d82])) (.tip (readKept 992 1 [0x1040ae3a6c18100e0001]))) (.fork (.tip (readKept 574 1
  [0xfc0aa3a08080d8740c1020001900fc0ae5474181002c003])) (.tip (readKept 1322 1 [])))) (.fork (.fork
  (.tip (readKept 372 1 [])) (.tip (readKept 1142 1
  [0x41020006000fc0a83a080807601f81506c1010038003]))) (.tip (readKept 772 1 [])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 59 1 [])) (.tip (readKept 864 1
  [0x7e0551d04b8d820406500820571d04040c700fc0ae360808184020815ca01010178004]))) (.fork (.tip
  (readKept 454 1 [0x20813a6c101035804102b9402020550082057280474d820403fb102fc0800098004])) (.tip
  (readKept 1201 1 [])))) (.fork (.fork (.tip (readKept 265 1 [0x1d02fc080027c001])) (.tip (readKept
  1044 1 [0x4102b9402546c102015c03f02b9402546c102009c002]))) (.fork (.tip (readKept 635 1 [])) (.tip
  (readKept 1373 1 []))))) (.fork (.fork (.fork (.tip (readKept 178 1 [])) (.tip (readKept 962 1
  []))) (.fork (.tip (readKept 550 1 [])) (.tip (readKept 1289 1 [])))) (.fork (.fork (.tip
  (readKept 351 1 [0xfc0a83a08080e801f8154741010140002])) (.tip (readKept 1121 1 []))) (.tip
  (readKept 749 1 [0xb80bf02000d500fc0aa3a080818c0208154a010102c8003]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 120 1 [])) (.tip (readKept 907 1 []))) (.fork (.tip (readKept 496 1 []))
  (.tip (readKept 1239 1 [])))) (.fork (.fork (.tip (readKept 311 1 [])) (.tip (readKept 1080 1
  []))) (.tip (readKept 680 1 [0x3e02a8e82506c10202d4001])))) (.fork (.fork (.fork (.tip (readKept
  220 1 [])) (.tip (readKept 1011 1 []))) (.fork (.tip (readKept 599 1 [])) (.tip (readKept 1339 1
  [])))) (.fork (.fork (.tip (readKept 390 1 [])) (.tip (readKept 1159 1
  [0x3f02c57023a6c1020380001]))) (.tip (readKept 804 1
  [0x6601f815ca811d36081016001f815ca8e8302047ae02fd5017e740bf060005d00fc0aa5ca01810170008,
  0xfc0ae5408081c2020815c7410102e404102a971d06040b801040aa5008081])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 13 1 [])) (.tip (readKept 829 1 []))) (.fork (.tip
  (readKept 403 1 [])) (.tip (readKept 1177 1 [])))) (.fork (.fork (.tip (readKept 235 1
  [0x580208150a8e830204f80820551d040406c54060a80304e817e6c0c1080001901040ae5474181002c005,
  0x1040aa3a08081])) (.tip (readKept 1023 1 []))) (.fork (.tip (readKept 612 1 [])) (.tip (readKept
  1351 1 []))))) (.fork (.fork (.fork (.tip (readKept 134 1 [])) (.tip (readKept 928 1 []))) (.fork
  (.tip (readKept 514 1 [])) (.tip (readKept 1261 1 [])))) (.fork (.fork (.tip (readKept 327 1 []))
  (.tip (readKept 1097 1 []))) (.tip (readKept 708 1
  [0x18004102a94025c6c102016003f02a171d060403b01040ae500951d040802801040a85c6c1810038008,
  0x6205f810003b80820571b040407601040aa3a08080d0020815ca0101]))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 87 1 [])) (.tip (readKept 882 1 [0x3f02a171b060408501080a85c741810204002]))) (.fork
  (.tip (readKept 468 1 [0x4102a94023a6c102027c001])) (.tip (readKept 1217 1 [])))) (.fork (.fork
  (.tip (readKept 281 1 [])) (.tip (readKept 1057 1 []))) (.fork (.tip (readKept 648 1 [])) (.tip
  (readKept 1385 1 []))))) (.fork (.fork (.fork (.tip (readKept 195 1
  [0x206480820551b04040c300fc0aa506c18102d403f02a94020204d8082040012a01f81546c1010150008,
  0x1f815c7412a3608101be01f81546c10103740410274d82])) (.tip (readKept 984 1
  [0x3f02b94023a6c1020350001]))) (.fork (.tip (readKept 567 1 [])) (.tip (readKept 1316 1
  [0x2e02fc0800080001])))) (.fork (.fork (.tip (readKept 366 1 [])) (.tip (readKept 1137 1 [])))
  (.tip (readKept 767 1 [0x1f815c6c101034c001])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 53 1 [])) (.tip (readKept 855 1 []))) (.fork (.tip (readKept 444 1
  [0xc40bf020003300fc0a8360808060020813a6c1010094003])) (.tip (readKept 1195 1 [])))) (.fork (.fork
  (.tip (readKept 258 1 [])) (.tip (readKept 1040 1 []))) (.fork (.tip (readKept 628 1 [])) (.tip
  (readKept 1369 1 []))))) (.fork (.fork (.fork (.tip (readKept 173 1
  [0x1040aa50b8d840205a807e04e9b04040a500fc0aa3a6c181025804102b94020204ab102fc0800208009,
  0x3f02b941d06a8d820406f807e0572804a8d820406e807e0551b04040d200fc0ae500951b04080c3])) (.tip
  (readKept 958 1 []))) (.fork (.tip (readKept 544 1
  [0x54b940302053007e0552e3a0c0811e01f815ca8e830202e807e0542a3a0c080b80208154a010100d000a,
  0x1f815474101038404102a8e820206e007e0572a04040b93a060810005c007e04eaa360c0816001f01])) (.tip
  (readKept 1284 1 [])))) (.fork (.fork (.tip (readKept 347 1 [])) (.tip (readKept 1117 1 [])))
  (.tip (readKept 738 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 114 1 [])) (.tip
  (readKept 900 1 []))) (.fork (.tip (readKept 490 1 [])) (.tip (readKept 1235 1 [])))) (.fork
  (.fork (.tip (readKept 299 1 [])) (.tip (readKept 1075 1 []))) (.tip (readKept 673 1 [])))) (.fork
  (.fork (.fork (.tip (readKept 215 1 [0xfc09d5c6c1810220001])) (.tip (readKept 1007 1 []))) (.fork
  (.tip (readKept 594 1 [])) (.tip (readKept 1335 1 [])))) (.fork (.fork (.tip (readKept 384 1 []))
  (.tip (readKept 1155 1 [0x4102c57023a6c1020328001]))) (.tip (readKept 797 1
  [0x1040ae3a6c1810380001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 32 1
  [0x3102fc08000b8001])) (.tip (readKept 842 1 [0x3f02a94025c741020220001]))) (.fork (.tip (readKept
  422 1 [0x3102fc0800090001])) (.tip (readKept 1187 1 [])))) (.fork (.fork (.tip (readKept 244 1
  [])) (.tip (readKept 1031 1 []))) (.fork (.tip (readKept 620 1 [])) (.tip (readKept 1361 1 [])))))
  (.fork (.fork (.fork (.tip (readKept 152 1
  [0x2b8e820204c807e0551d040409400fc0ae5008080f002081506c101018403f02b94023a6c10200dc006,
  0x3102fc08002b803f])) (.tip (readKept 947 1 []))) (.fork (.tip (readKept 528 1
  [0x2fc03f02b950202056ae02fd5017e740bf060009801040ae54a0181022c03f02b94023a6c1020108006,
  0xfc0ae5008081960208154a0101])) (.tip (readKept 1273 1 [])))) (.fork (.fork (.tip (readKept 336 1
  [0x1f81000678082040019001f810005b807e0572a040408401040ae3a08080f801f81506c10101ec006])) (.tip
  (readKept 1108 1 [0x208154a012e3608101be021015c6c1010314002]))) (.tip (readKept 728 1 [])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 102 1 [0xfc0a83a080818ca00c13a0609b02fc18002d8002]))
  (.tip (readKept 890 1 []))) (.fork (.tip (readKept 476 1 [])) (.tip (readKept 1225 1 [])))) (.fork
  (.fork (.tip (readKept 289 1 [])) (.tip (readKept 1067 1 []))) (.fork (.tip (readKept 656 1 []))
  (.tip (readKept 1397 1 []))))) (.fork (.fork (.fork (.tip (readKept 204 1 [])) (.tip (readKept 999
  1 []))) (.fork (.tip (readKept 580 1 [])) (.tip (readKept 1326 1 [0x1080aa5c741810220001]))))
  (.fork (.fork (.tip (readKept 376 1 [])) (.tip (readKept 1147 1 []))) (.tip (readKept 778 1
  [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 70 1
  [0x1f8154a0101026403f02a0e820203b007e055283a0c080b0c40bf020002200fc0ae50741810038005])) (.tip
  (readKept 871 1 []))) (.fork (.tip (readKept 460 1 [0x20815474101018c001])) (.tip (readKept 1207 1
  [])))) (.fork (.fork (.tip (readKept 270 1 [])) (.tip (readKept 1049 1 []))) (.fork (.tip
  (readKept 640 1 [])) (.tip (readKept 1377 1 []))))) (.fork (.fork (.fork (.tip (readKept 185 1
  [0x3f027571b06040df00fc0ae3608081ba01f815c6c101030c003])) (.tip (readKept 968 1
  [0x3f02b94023a6c1020328001]))) (.fork (.tip (readKept 556 1
  [0x5ca0101035c03f02a94025c7410202d003e0274d820205480820571d040406700fc0ae3a6c18100e8006,
  0xfc09d3608081bc02081])) (.tip (readKept 1298 1 [])))) (.fork (.fork (.tip (readKept 356 1 []))
  (.tip (readKept 1126 1 [0x1040ae54a01810364001]))) (.tip (readKept 757 1
  [0x208154a01010190001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 125 1 [])) (.tip (readKept
  911 1 []))) (.fork (.tip (readKept 503 1 [])) (.tip (readKept 1246 1 [])))) (.fork (.fork (.tip
  (readKept 319 1 [])) (.tip (readKept 1084 1 [0x7e040007c01f815ca0101001c002]))) (.tip (readKept
  689 1 [0x203b007e0552804b8e820402c007e05728040404f01040ae5008e9b040803b00fc0a85c741810038006,
  0x3102fc080020c03f02b8e82])))) (.fork (.fork (.fork (.tip (readKept 226 1 [])) (.tip (readKept
  1015 1 []))) (.fork (.tip (readKept 603 1 [])) (.tip (readKept 1343 1 [])))) (.fork (.fork (.tip
  (readKept 395 1 [0xfc0aa5074181004c001])) (.tip (readKept 1164 1
  [0x7c0571d360c081be01f813a6c101030c002]))) (.tip (readKept 812 1
  [0x5ca0101024c03f02b94020203a808204e9b040404d01040aa500971d040804600f80ae54a018100d4005,
  0x2081]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 9 1 []))
  (.tip (readKept 824 1 []))) (.fork (.tip (readKept 401 1 [])) (.tip (readKept 1173 1 [])))) (.fork
  (.fork (.tip (readKept 233 1 [0x820551d040405600fc0aa5ca01810118002])) (.tip (readKept 1021 1
  []))) (.fork (.tip (readKept 610 1 [])) (.tip (readKept 1349 1 []))))) (.fork (.fork (.fork (.tip
  (readKept 132 1 [])) (.tip (readKept 924 1 [0x3102fc0800328001]))) (.fork (.tip (readKept 511 1
  [])) (.tip (readKept 1258 1 [])))) (.fork (.fork (.tip (readKept 325 1 [])) (.tip (readKept 1093 1
  []))) (.tip (readKept 702 1 [0xc40bf020005a01040ae36080807c01f815ca01010094003]))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 84 1 [])) (.tip (readKept 880 1 []))) (.fork (.tip (readKept 466 1
  [])) (.tip (readKept 1215 1 [])))) (.fork (.fork (.tip (readKept 279 1 [])) (.tip (readKept 1055 1
  []))) (.fork (.tip (readKept 646 1 [])) (.tip (readKept 1383 1 []))))) (.fork (.fork (.fork (.tip
  (readKept 192 1 [0x3f02c57023a6c10200e0001])) (.tip (readKept 979 1 []))) (.fork (.tip (readKept
  565 1 [])) (.tip (readKept 1311 1 [])))) (.fork (.fork (.tip (readKept 364 1 [])) (.tip (readKept
  1133 1 []))) (.tip (readKept 764 1 [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 47
  1 [0x3102fc0800084001])) (.tip (readKept 851 1 []))) (.fork (.tip (readKept 439 1 [])) (.tip
  (readKept 1193 1 [])))) (.fork (.fork (.tip (readKept 256 1 [])) (.tip (readKept 1038 1
  [0x1f8154a0101015c001]))) (.fork (.tip (readKept 626 1 [])) (.tip (readKept 1367 1 []))))) (.fork
  (.fork (.fork (.tip (readKept 168 1
  [0x32004102a8d820205b807e0552804040aa00fc09d36080814ec40bf020009001040aa506c18101ec006,
  0x1f81546c101])) (.tip (readKept 956 1 []))) (.fork (.tip (readKept 540 1 [])) (.tip (readKept
  1282 1 [])))) (.fork (.fork (.tip (readKept 345 1 [0x1f815c6c101023c001])) (.tip (readKept 1115 1
  []))) (.tip (readKept 736 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 111 1 [])) (.tip
  (readKept 897 1 []))) (.fork (.tip (readKept 487 1 [0x410274d82020553102fc08001f4002])) (.tip
  (readKept 1233 1 [])))) (.fork (.fork (.tip (readKept 295 1 [])) (.tip (readKept 1073 1 [])))
  (.tip (readKept 667 1 [0x18817e040009401f815ca01010054002])))) (.fork (.fork (.fork (.tip
  (readKept 213 1 [0x208154a010101d4001])) (.tip (readKept 1005 1 []))) (.fork (.tip (readKept 591 1
  [])) (.tip (readKept 1333 1 [])))) (.fork (.fork (.tip (readKept 382 1 [])) (.tip (readKept 1153 1
  []))) (.tip (readKept 792 1 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 26
  1 [0x3102fc080000c001])) (.tip (readKept 839 1 []))) (.fork (.tip (readKept 416 1
  [0x3102fc080005c001])) (.tip (readKept 1185 1 [])))) (.fork (.fork (.tip (readKept 242 1
  [0xfc09d626c1810350001])) (.tip (readKept 1029 1 []))) (.fork (.tip (readKept 618 1 [])) (.tip
  (readKept 1359 1 []))))) (.fork (.fork (.fork (.tip (readKept 147 1 [])) (.tip (readKept 945 1
  []))) (.fork (.tip (readKept 524 1 [])) (.tip (readKept 1269 1 [])))) (.fork (.fork (.tip
  (readKept 333 1 [])) (.tip (readKept 1106 1 []))) (.tip (readKept 723 1
  [0x274d820205780820571d360c0814401f8154b940302048b102fc08001b804102b95023a6c102015000a,
  0x206f80840572a0474d820406e807e0552804040db00fc0ae540808198021015ca811d506c18202d4041,
  0x10c0ae5474d84]))))) (.fork (.fork (.fork (.fork (.tip (readKept 97 1 [])) (.tip (readKept 888 1
  [0x7e0541d04040bb01040a836080811c0208154741010214003]))) (.fork (.tip (readKept 474 1
  [0x1040a85c6c18100d4001])) (.tip (readKept 1223 1 [])))) (.fork (.fork (.tip (readKept 287 1 []))
  (.tip (readKept 1065 1 []))) (.fork (.tip (readKept 654 1 [])) (.tip (readKept 1395 1 [])))))
  (.fork (.fork (.fork (.tip (readKept 201 1
  [0x206f807e04e9b04040dd0104080033004102a8e8202064807e04ea8360c0816a020815ca01010258006,
  0x1f815c74d83])) (.tip (readKept 995 1 []))) (.fork (.tip (readKept 578 1 [])) (.tip (readKept
  1324 1 [])))) (.fork (.fork (.tip (readKept 374 1 [])) (.tip (readKept 1145 1
  [0x1f8162b81010308001]))) (.tip (readKept 774 1 [])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 64 1 [0x3102fc0800028001])) (.tip (readKept 868 1
  [0x1f8154a0101034c04102a8e82506c10201c4002]))) (.fork (.tip (readKept 458 1 [])) (.tip (readKept
  1205 1 [])))) (.fork (.fork (.tip (readKept 267 1 [0x20813a6c1010080001])) (.tip (readKept 1047 1
  []))) (.fork (.tip (readKept 637 1 [])) (.tip (readKept 1375 1 []))))) (.fork (.fork (.fork (.tip
  (readKept 182 1 [0x1040b15c741810328001])) (.tip (readKept 964 1 []))) (.fork (.tip (readKept 552
  1 [])) (.tip (readKept 1292 1 [])))) (.fork (.fork (.tip (readKept 353 1 [])) (.tip (readKept 1124
  1 [0x82057283a0c081be020815ca01010374002]))) (.tip (readKept 753 1 []))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 122 1 [])) (.tip (readKept 909 1 []))) (.fork (.tip (readKept 500 1
  [0x2081546c101034c042027551b06040c000f80aa5008e9b040808601040aa507418101c4004])) (.tip (readKept
  1244 1 [0x1d02fc08002ec001])))) (.fork (.fork (.tip (readKept 317 1 [])) (.tip (readKept 1082 1
  [0x20815c6c1010210001]))) (.tip (readKept 683 1
  [0xc40bf020004b00fc0ae3a080807c020815ca010100c0003])))) (.fork (.fork (.fork (.tip (readKept 223 1
  [0x10409d5c6c1810080001])) (.tip (readKept 1013 1 []))) (.fork (.tip (readKept 601 1 [])) (.tip
  (readKept 1341 1 [])))) (.fork (.fork (.tip (readKept 393 1 [])) (.tip (readKept 1161 1 [])))
  (.tip (readKept 808 1 [])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept
  15 1 [])) (.tip (readKept 832 1 [0x1f815c741010138001]))) (.fork (.tip (readKept 406 1 [])) (.tip
  (readKept 1180 1 [])))) (.fork (.fork (.tip (readKept 237 1
  [0x2000c800fc08002dc03f02b8e820203e007e0541b040407b01040ae5008080b601f815474101014c006, 0x41]))
  (.tip (readKept 1025 1 []))) (.fork (.tip (readKept 614 1 [])) (.tip (readKept 1353 1 [])))))
  (.fork (.fork (.fork (.tip (readKept 139 1 [])) (.tip (readKept 932 1
  [0x5c6c101031804102a0e825c6c10202d97017e040016801f8154a0101019c03f02a94025c6c10200e8005,
  0x1f81]))) (.fork (.tip (readKept 518 1
  [0x7e0552804040cb00fc0aa3a0808156a00bf020007400fc0aa5008e9b040804200fc0aa3a6c18100b0005, 0x0]))
  (.tip (readKept 1264 1 [])))) (.fork (.fork (.tip (readKept 329 1 [])) (.tip (readKept 1101 1
  [0xfc0ae62741810380001]))) (.tip (readKept 714 1
  [0x820571b040409900fc0a83a08080d0c40bf020003d00fc0ae507418100a0004]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 89 1 [])) (.tip (readKept 884 1
  [0x7e0572a04040d100fc0ae3a080816401f815ca010102a404102a171b060408600fc0ae507418100e8007,
  0x1f815ca94030206c807e0552804b8e820406a80]))) (.fork (.tip (readKept 470 1
  [0x3f02a94025c741020080001])) (.tip (readKept 1219 1 [])))) (.fork (.fork (.tip (readKept 283 1
  [])) (.tip (readKept 1059 1 []))) (.fork (.tip (readKept 650 1 [])) (.tip (readKept 1389 1 [])))))
  (.fork (.fork (.fork (.tip (readKept 197 1 [0x3f02a971b06040d900fc0aa3a6c18102d0002])) (.tip
  (readKept 987 1 []))) (.fork (.tip (readKept 570 1 [])) (.tip (readKept 1319 1 [])))) (.fork
  (.fork (.tip (readKept 370 1 [])) (.tip (readKept 1139 1 []))) (.tip (readKept 770 1
  [0x1040b15c6c1810380001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 56 1
  [0x82040012801f815ca81010160002])) (.tip (readKept 860 1
  [0x1f813a6c10101a003f02b940202030b102fc08000fc03f02b94023a6c10200a0004]))) (.fork (.tip (readKept
  449 1 [0x6205f810003580820551b040406100fc09d3608080c002081506c101013c004])) (.tip (readKept 1197 1
  [])))) (.fork (.fork (.tip (readKept 262 1 [0x20813a6c1010138001])) (.tip (readKept 1042 1 [])))
  (.fork (.tip (readKept 630 1 [])) (.tip (readKept 1371 1 []))))) (.fork (.fork (.fork (.tip
  (readKept 176 1 [])) (.tip (readKept 960 1 []))) (.fork (.tip (readKept 547 1 [])) (.tip (readKept
  1287 1 [])))) (.fork (.fork (.tip (readKept 349 1 [0xfc0ae3a080812e01f815074101023c002])) (.tip
  (readKept 1119 1 []))) (.tip (readKept 744 1 [0x1f815c6c1010308001]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 117 1 [])) (.tip (readKept 903 1 []))) (.fork (.tip (readKept 493 1
  [0x1f815c6c1010190001])) (.tip (readKept 1237 1 [])))) (.fork (.fork (.tip (readKept 305 1
  [0xa00c13a05f1b02fc1800350001])) (.tip (readKept 1077 1 []))) (.tip (readKept 676 1
  [0x1040ae5408080fc020815c6c1010124002])))) (.fork (.fork (.fork (.tip (readKept 218 1 [])) (.tip
  (readKept 1009 1 []))) (.fork (.tip (readKept 596 1 [])) (.tip (readKept 1337 1 [])))) (.fork
  (.fork (.tip (readKept 388 1 [])) (.tip (readKept 1157 1 []))) (.tip (readKept 801 1
  [0x2c403f02a94025c74102029803f02b951d060408f01080ae540941d040808e00fc0ae3a6c18101c8009,
  0x3f02b95020207180820572a04040dc00fc0ae5408e9b04080bb00fc0ae3a0808172021015ca8101]))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 37 1 [])) (.tip (readKept 845 1 []))) (.fork
  (.tip (readKept 428 1 [0x3102fc0800030001])) (.tip (readKept 1189 1 [])))) (.fork (.fork (.tip
  (readKept 248 1 [])) (.tip (readKept 1033 1 []))) (.fork (.tip (readKept 622 1 [])) (.tip
  (readKept 1363 1 []))))) (.fork (.fork (.fork (.tip (readKept 157 1
  [0x6205f8100054008205728040408c01040ae54a0181021003f02b941d06040655c060a803041000164006,
  0x820552804040cf])) (.tip (readKept 950 1 []))) (.fork (.tip (readKept 532 1 [])) (.tip (readKept
  1277 1 [])))) (.fork (.fork (.tip (readKept 340 1 [])) (.tip (readKept 1111 1
  [0x208162b810100e0001]))) (.tip (readKept 730 1 []))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 105 1 [0x1b02fc0800238001])) (.tip (readKept 893 1 []))) (.fork (.tip (readKept 478 1
  [])) (.tip (readKept 1227 1 [])))) (.fork (.fork (.tip (readKept 291 1 [])) (.tip (readKept 1069 1
  []))) (.fork (.tip (readKept 658 1 [])) (.tip (readKept 1399 1 []))))) (.fork (.fork (.fork (.tip
  (readKept 208 1 [])) (.tip (readKept 1001 1 []))) (.fork (.tip (readKept 585 1
  [0x2a02fc080015c001])) (.tip (readKept 1328 1 [0xfc0aa3a08080e60208154a01010068002])))) (.fork
  (.fork (.tip (readKept 378 1 [])) (.tip (readKept 1149 1 []))) (.tip (readKept 784 1
  [0x3f02b94023a6c1020350001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 76 1 []))
  (.tip (readKept 875 1 []))) (.fork (.tip (readKept 462 1 [])) (.tip (readKept 1209 1 [])))) (.fork
  (.fork (.tip (readKept 274 1 [])) (.tip (readKept 1051 1 []))) (.fork (.tip (readKept 642 1
  [0xfc0aa5074181015c001])) (.tip (readKept 1379 1 []))))) (.fork (.fork (.fork (.tip (readKept 188
  1 [])) (.tip (readKept 971 1 []))) (.fork (.tip (readKept 559 1 [])) (.tip (readKept 1303 1 []))))
  (.fork (.fork (.tip (readKept 358 1 [])) (.tip (readKept 1128 1
  [0x2a94025c74102023c03e02a151d060408e01040ae54a0181017550182a00c13a05f9b02fc200017000d,
  0x36081017601f8154a0e830205c007c0552804040b101040aa5008e9b04080b001040aa5ca0181025c042,
  0x208154a0101038c04102a940202070807e0552804040dc00fc09d3608081820208154a011d]))) (.tip (readKept
  759 1 [0x1f810006d80820572a0404096010409d36080812401f815ca01010244004]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 128 1 [])) (.tip (readKept 915 1 []))) (.fork (.tip (readKept 505 1 []))
  (.tip (readKept 1249 1
  [0x7e04e9b04040dc00fc0aa500808182740bf02000b000fc0a83a6c181023803f02a94023a6c1020170005, 0x0]))))
  (.fork (.fork (.tip (readKept 321 1 [])) (.tip (readKept 1086 1
  [0x1f810003c007e04e9b040403701040ae50080806c020815c741010070004]))) (.tip (readKept 695 1 []))))
  (.fork (.fork (.fork (.tip (readKept 229 1
  [0x5c74181023c04102a151b060408501040ae546c18101c803f02b951d060405d00fc0a85474181017000d,
  0x304e81826c0bf08000b800f809d546c18102c003f02a972806040a600fc0ae500951b040809d00fc0aa,
  0xfc0aa3a08081c601f815474101038404102a8e820206e007e0572a04040b95405fa8])) (.tip (readKept 1017 1
  []))) (.fork (.tip (readKept 606 1 [])) (.tip (readKept 1345 1 [])))) (.fork (.fork (.tip
  (readKept 397 1 [0x1040aa5c74181004c001])) (.tip (readKept 1167 1 []))) (.tip (readKept 816 1
  [])))))))))))

/-- The pivots of step 24. -/
noncomputable def step24Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 0 2 1 1 [] [])) (.tip (readPivot 751 1096 1 1 [] [0x20815ca01010bc8001]))) (.fork (.tip
  (readPivot 1210 1300 1 1 [] [0x280304080144c001])) (.tip (readPivot 985 988 1 (-1) [] []))))
  (.fork (.fork (.tip (readPivot 1315 1318 1 1 [] [])) (.tip (readPivot 491 554 1 1
  [0x20815ca0101018c001] [0xb80bf5005f9b030418008a4001]))) (.fork (.tip (readPivot 438 711 1 (-1)
  [0x1f81507410100ec001] [0xb80bf5005f9d02fc1800b18001])) (.tip (readPivot 940 942 1 (-1) []
  [0x1f8150741010e98001]))))) (.fork (.fork (.fork (.tip (readPivot 412 414 1 1 [] [])) (.tip
  (readPivot 167 169 1 (-1) [] []))) (.fork (.tip (readPivot 85 359 1 1 [] [])) (.tip (readPivot 312
  407 1 (-1) []
  [0x144004102b952806044e300fc0ae54741810edc04102b95023a6c1020ca404102b94023a6c102040c005,
  0x17017ea00c13a05f9b02fc200])))) (.fork (.fork (.tip (readPivot 54 686 1 1 []
  [0x2e03040800ab4001])) (.tip (readPivot 1248 834 1 (-1) [] []))) (.tip (readPivot 817 854 1 1 []
  [0x1f815ca01010868001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 28 30 1 1 [] [])) (.tip
  (readPivot 1307 1310 1 (-1) [] []))) (.fork (.tip (readPivot 435 437 1 (-1) []
  [0x2081506c1010a7c001])) (.tip (readPivot 183 339 1 1 [0x1f81506c10101ec001]
  [0x2802fcd817e08007ac0208150a8d83021e71b03040800548003])))) (.fork (.fork (.tip (readPivot 704
  1184 1 1 [] [0x2081507410104b0001])) (.tip (readPivot 156 158 1 (-1) [] [0x1f815ca01010c6c001])))
  (.tip (readPivot 1140 921 1 (-1) [0x20815ca010100a0001]
  [0x1f815ca011d36081078ca00c1020039800fc0ae500951d04082c601040a85c7418104b0004])))) (.fork (.fork
  (.fork (.tip (readPivot 424 426 1 (-1) [] [])) (.tip (readPivot 527 217 1 1 [] []))) (.fork (.tip
  (readPivot 674 334 1 1 [] [])) (.tip (readPivot 1275 207 1 1 []
  [0x7e0572a360c085de02081547410104e0002])))) (.fork (.fork (.tip (readPivot 934 936 1 1 [] []))
  (.tip (readPivot 543 1094 1 1 [] [0x1f8154a01010bc8001]))) (.tip (readPivot 735 780 1 (-1)
  [0x20813a6c10100dc001] [0x1d03040800c2c03f02b94023a6c10204b0002])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 409 411 1 (-1) [] [])) (.tip (readPivot 696 77 1 1 [] []))) (.fork (.tip
  (readPivot 1296 1390 1 1 [] [0xfc0ae500808a3001f815ca0101144c002])) (.tip (readPivot 1198 304 1 1
  [0x20815ca010100c8001]
  [0x20815ca011d3608107ac01f815ca012a3a081027601f815ca9403020992802fc08004bc004])))) (.fork (.fork
  (.tip (readPivot 421 423 1 (-1) [] [])) (.tip (readPivot 828 1297 1 1
  [0xfc0aa3a080813a01f815ca81010270002] [0x2e03040801440001]))) (.tip (readPivot 553 638 1 (-1) []
  [0x1f8154741010914001])))) (.fork (.fork (.fork (.tip (readPivot 660 662 1 1 []
  [0x20815ca01010a5c001])) (.tip (readPivot 52 298 1 1 [] [0x1b030408004a4001]))) (.fork (.tip
  (readPivot 338 1178 1 (-1) [] [])) (.tip (readPivot 1240 1242 1 (-1) [] [])))) (.fork (.fork (.tip
  (readPivot 502 755 1 1 [] [0x1b03040800bc8001])) (.tip (readPivot 931 892 1 (-1) []
  [0x1f8154a01010e98001]))) (.tip (readPivot 517 369 1 1 [] []))))) (.fork (.fork (.fork (.fork
  (.tip (readPivot 427 429 1 1 [] [])) (.tip (readPivot 691 796 1 1
  [0xfc0ae3a08080ca020815ca01010164002]
  [0x7e0552e3a0c08662b80bf5005f9d02fc1800c6c04102b94023a6c10204c8003]))) (.fork (.tip (readPivot 856
  858 1 1 [] [])) (.tip (readPivot 1200 310 1 (-1) [0xfc09d506c18102d4001] [0x2e02fc08004d4001]))))
  (.fork (.fork (.tip (readPivot 1290 1358 1 1 [] [])) (.tip (readPivot 581 271 1 (-1)
  [0x41020006c00fc0aa3a0808032020815ca8101002c003] [0x17017ea80c1500609b03042000934001]))) (.tip
  (readPivot 597 590 1 (-1) [0xfc0aa3a0808032020815ca8101002c002] [0x2e02fc0800934001])))) (.fork
  (.fork (.fork (.tip (readPivot 739 870 1 (-1) [] [])) (.tip (readPivot 1259 838 1 (-1) [] [])))
  (.fork (.tip (readPivot 790 247 1 (-1) [] [0x1f8150741010bc8001])) (.tip (readPivot 456 523 1 1
  [0x208150741010238001] [0x1b03040800828001])))) (.fork (.fork (.tip (readPivot 631 634 1 (-1) []
  [])) (.tip (readPivot 251 1060 1 1 [] []))) (.tip (readPivot 79 872 1 1 [] []))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 16 18 1 (-1) [] [])) (.tip (readPivot 172 174 1 1 []
  []))) (.fork (.tip (readPivot 1262 840 1 (-1) [] [0x1f8154a0101144c001])) (.tip (readPivot 937 939
  1 1 [] [0x20815ca810113ec001])))) (.fork (.fork (.tip (readPivot 69 71 1 1 [] [])) (.tip
  (readPivot 745 1090 1 1 [] [0x1f815ca81010868001]))) (.fork (.tip (readPivot 535 227 1 (-1) []
  [0x1f815ca81010914001])) (.tip (readPivot 343 826 1 (-1) [0x2e02fd4017e080018002081546c10102f0002]
  [0x5405fa802fcd817e0c00672a80bf3605f825c7410101b4002]))))) (.fork (.fork (.fork (.tip (readPivot
  430 432 1 1 [] [0x1f81506c1010a5c001])) (.tip (readPivot 795 848 1 1 [] []))) (.fork (.tip
  (readPivot 179 307 1 (-1) [] [0x1d02fc08004c8001])) (.tip (readPivot 187 823 1 1
  [0x4102b940202061807e0542e360c0816a020813a6c1010258003]
  [0x820551d360c089f6020815ca9403021ef1b03040800cd803f02b9402546c10203ec004])))) (.fork (.fork (.tip
  (readPivot 300 1228 1 1 [] [])) (.tip (readPivot 775 752 1 1 [] [0x1b03040800bbc001]))) (.tip
  (readPivot 948 902 1 (-1) [] []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 63 65 1 (-1) []
  [])) (.tip (readPivot 161 163 1 (-1) [] []))) (.fork (.tip (readPivot 666 668 1 (-1) []
  [0x1f815ca01010a7c001])) (.tip (readPivot 923 925 1 1 [] [])))) (.fork (.fork (.tip (readPivot 836
  1313 1 1 [0x1f8150741010068001] [0x2802fc0801480001])) (.tip (readPivot 451 975 1 1 []
  [0x2e03040800f38001]))) (.tip (readPivot 143 145 1 1 [] [])))) (.fork (.fork (.fork (.tip
  (readPivot 1293 1332 1 (-1) [] [])) (.tip (readPivot 862 769 1 1 [] [0x20815ca81010cc4001])))
  (.fork (.tip (readPivot 701 703 1 (-1) [] [0x1040ae3608085c601f815ca01010b00002])) (.tip
  (readPivot 309 405 1 (-1) [0x1f815c7410102d0001]
  [0x820552804b8e82041d3007e05728040413801040ae3a6c18101b4003])))) (.fork (.fork (.tip (readPivot 98
  876 1 (-1) [] [])) (.tip (readPivot 1122 952 1 (-1) [0x20815c6c1010200001]
  [0x1b03040800edc041027571b060432901040a85c6c1810bc803f02a94025c6c1020168004]))) (.tip (readPivot
  920 922 1 (-1) [] [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 22 24 1 1 [] []))
  (.tip (readPivot 977 980 1 (-1) [] []))) (.fork (.tip (readPivot 115 387 1 1 [] [])) (.tip
  (readPivot 8 110 1 1 [0x1f81507410102d8001] [0xa00bf3a05f9b030418001b4001])))) (.fork (.fork (.tip
  (readPivot 453 455 1 (-1) [] [])) (.tip (readPivot 82 906 1 1 [] []))) (.tip (readPivot 765 539 1
  (-1) [] [0x1b02fc0800868001])))) (.fork (.fork (.fork (.tip (readPivot 40 42 1 1 [] [])) (.tip
  (readPivot 303 203 1 (-1) [] []))) (.fork (.tip (readPivot 576 269 1 1 [] [0x20815ca01010914001]))
  (.tip (readPivot 1144 938 1 1 [0x20815ca010101fc001]
  [0x82057280474d82041e72802fc0800ea403f02b9528060413b00fc0a85c7418104c8004])))) (.fork (.fork (.tip
  (readPivot 685 1174 1 (-1) [] [0x1f813a6c10104b0001])) (.tip (readPivot 101 10 1 (-1) [] [])))
  (.tip (readPivot 669 743 1 (-1) [0x1040aa5008080b0020815ca01010038002]
  [0x2803040800b9804102a171b06042c601040a85c741810ad4003]))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 671 1172 1 (-1) [] [])) (.tip (readPivot 104 12 1 (-1) [] []))) (.fork (.tip (readPivot
  1299 1302 1 1 [] [])) (.tip (readPivot 562 1271 1 1
  [0x7e04e9b0404098010409d3608080de01f815c7410100e4003]
  [0x3a05f9b02fc18013d803f02b94023a6c1020cb804102a94023a6c102085c04102b94023a6c1020848005,
  0x7e0542e3a0c08a1ab80bf])))) (.fork (.fork (.tip (readPivot 31 33 1 (-1) [] [])) (.tip (readPivot
  151 153 1 1 [] [0x4102a0d82021e3007e05728040430b01040aa3a0808252020815c74101013c004]))) (.tip
  (readPivot 722 724 1 1 [] [])))) (.fork (.fork (.fork (.tip (readPivot 66 68 1 (-1) [] [])) (.tip
  (readPivot 72 74 1 1 [] [0x7e05728040430b01040aa3a0808252021015c74101013c003]))) (.fork (.tip
  (readPivot 865 867 1 1 [] [])) (.tip (readPivot 990 912 1 1 []
  [0xfc0ae3a6c1810e9803f02a94025c7410201b4002])))) (.fork (.fork (.tip (readPivot 725 740 1 (-1) []
  [0x1b02fc0800b8c001])) (.tip (readPivot 497 499 1 1 [] [0x1040aa360808434020813a6c10103ec002])))
  (.tip (readPivot 677 679 1 (-1) [] [])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 3 5 1 (-1) [] [])) (.tip (readPivot 993 996 1 1 [] []))) (.fork (.tip (readPivot
  1214 1305 1 1 [0x1040aa3a08080580208154a010100ac002] [0xb80c1540609d03041801460001])) (.tip
  (readPivot 558 1252 1 1 [0x20813a6c1010170001]
  [0x6c0bf02004e300fc0ae5008e9b040832900fc0a83a6c1810bc8003])))) (.fork (.fork (.tip (readPivot 46
  48 1 1 [] [])) (.tip (readPivot 733 746 1 (-1) [0xfc0aa500808134020815c741010210002]
  [0x7e0572a500c08662b80bf3a05f9b02fc1800ba4002]))) (.fork (.tip (readPivot 446 967 1 (-1) []
  [0x2e02fc0800f18001])) (.tip (readPivot 245 807 1 1
  [0x70020813a6c10102c004102b8e8202047807e0541d040408e01040ae5408080ba0208154a01010170007,
  0x3f02000dc00fc0aa3a08081] [0x2e03040800c994017e740c1040020a01040ae54741810168003]))))) (.fork
  (.fork (.fork (.tip (readPivot 418 420 1 1 [] [])) (.tip (readPivot 306 1102 1 (-1) []
  [0x20813a6c1010f78001]))) (.fork (.tip (readPivot 148 150 1 (-1) [] [])) (.tip (readPivot 822 1046
  1 (-1) [0xfc0ae500808180020815c7410102d8002]
  [0x820572a500c0862c020815ca8e8302177807e04e9b040413801040ae507418101b4004])))) (.fork (.fork (.tip
  (readPivot 135 137 1 (-1) [] [0x1f8150741010b00001])) (.tip (readPivot 508 260 1 (-1)
  [0x208150741010238001] [0x1b02fc080040c001]))) (.tip (readPivot 926 929 1 (-1) [] []))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 34 664 1 1 [] [0x2e03040800a5c001])) (.tip (readPivot 49 51
  1 (-1) [] []))) (.fork (.tip (readPivot 440 442 1 (-1) [] [])) (.tip (readPivot 315 205 1 (-1) []
  [0xfc0ae5008089f601f813a6c10103ec002])))) (.fork (.fork (.tip (readPivot 754 1098 1 1 [] []))
  (.tip (readPivot 193 791 1 1 [] [0x1b03040800c58001]))) (.tip (readPivot 90 363 1 1 [] []))))
  (.fork (.fork (.fork (.tip (readPivot 573 605 1 1 [] [])) (.tip (readPivot 727 80 1 1 []
  [0x1b0304080013c001]))) (.fork (.tip (readPivot 693 1176 1 1 [] [0x20813a6c10104c8001])) (.tip
  (readPivot 785 788 1 (-1) [] [0xfc0aa50080862c01f015c7410101b4002])))) (.fork (.fork (.tip
  (readPivot 951 904 1 (-1) [] [])) (.tip (readPivot 777 91 1 (-1) [0x208154a01010298001]
  [0xa80c1500609b02fc1800168001]))) (.tip (readPivot 763 818 1 1 [] [0x1b03040800cc4001]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 19 21 1 1 [] [])) (.tip (readPivot 943 898 1
  (-1) [] []))) (.fork (.tip (readPivot 112 385 1 1 [] [])) (.tip (readPivot 6 99 1 1 []
  [0x1b03040800188001])))) (.fork (.fork (.tip (readPivot 433 705 1 (-1) [] [0x2e02fc0800b00001]))
  (.tip (readPivot 1204 1276 1 1 [] [0x2e030408013ec001]))) (.tip (readPivot 742 1088 1 1 [] []))))
  (.fork (.fork (.fork (.tip (readPivot 36 672 1 (-1) [] [0x2e02fc0800a7c001])) (.tip (readPivot 170
  252 1 1 [] [0x2e030408003ec001]))) (.fork (.tip (readPivot 525 582 1 1
  [0x170182a80c1500609b030420000d4001] [0x2e03040800914001])) (.tip (readPivot 748 1092 1 1 []
  [0xfc0aa5008085de02081547410101b4002])))) (.fork (.fork (.tip (readPivot 568 571 1 1 [] [])) (.tip
  (readPivot 969 972 1 1 [] []))) (.tip (readPivot 530 221 1 1 [] []))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 480 482 1 (-1) [] [])) (.tip (readPivot 793 815 1 (-1)
  [0x1f8154a012e3a081008a01f813a6c10100ac002] [0x1f815074d8302286ae02fc0800cb8002]))) (.fork (.tip
  (readPivot 1270 1386 1 1 [] [0x1f815ca01011480001])) (.tip (readPivot 798 850 1 1 []
  [0x3f02a9728060431600fc0aa500971d04082ef01040ae547418101b4003])))) (.fork (.fork (.tip (readPivot
  1312 1388 1 (-1) [] [])) (.tip (readPivot 211 577 1 (-1) [0x1040ae54080813001f815ca0101022c002]
  [0xb80bf5405f9d02fc180090003f02b9402547410208a4002]))) (.tip (readPivot 719 721 1 (-1) []
  [0x1f815ca010104c8001])))) (.fork (.fork (.fork (.tip (readPivot 1267 844 1 (-1) [] [])) (.tip
  (readPivot 1280 1320 1 (-1) [] []))) (.fork (.tip (readPivot 803 852 1 1 [] [])) (.tip (readPivot
  782 367 1 1 [] [0xfc0ae54080863c020815474101086803f02a94025c741020188003])))) (.fork (.fork (.tip
  (readPivot 713 715 1 1 [] [])) (.tip (readPivot 1202 313 1 (-1) [0xfc0ae3a6c18102d8001]
  [0x2e02fc08004e0001]))) (.tip (readPivot 486 488 1 (-1) [] []))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 25 27 1 (-1) [] [])) (.tip (readPivot 688 690 1 1 []
  [0xfc0ae3a08085cc020815ca01010ad4002]))) (.fork (.tip (readPivot 1285 1356 1 1 []
  [0x20815474101144c001])) (.tip (readPivot 982 506 1 1 []
  [0x1040aa5008087bc01f81546c10103ec002])))) (.fork (.fork (.tip (readPivot 259 1034 1 (-1) [] []))
  (.tip (readPivot 806 1134 1 (-1) [0x104080022c001]
  [0x7e04e9b040451801040aa50080865c02081547410108a4003]))) (.fork (.tip (readPivot 548 495 1 1 []
  [])) (.tip (readPivot 825 1130 1 1
  [0x62020813a6c10102c004202b8e8202047807c0541d040408e01040ae5408080ba0208154a0101017000a,
  0x208100070807e04001b8020813a6c10102ec03f02a8e820205c007c04001]
  [0x7ea00c13605f84001932e02fd5017ea00bf3605f84001052e03055017ca00bf3a05f9b0304280040c005,
  0x7e057280474d8204288007e055280474d8204271ae0305501]))))) (.fork (.fork (.fork (.tip (readPivot
  592 277 1 (-1) [] [])) (.tip (readPivot 814 1136 1 (-1) [0xfc08001d4001]
  [0x10409d360808a4001f8154a01010914002]))) (.fork (.tip (readPivot 297 249 1 (-1) [] [])) (.tip
  (readPivot 538 541 1 (-1) [] [])))) (.fork (.fork (.tip (readPivot 443 445 1 (-1) []
  [0x10409d36080858002081506c1010ab4002])) (.tip (readPivot 914 810 1 (-1) [0x1f815c741010298001]
  [0x1b02fc0800ca4001]))) (.tip (readPivot 1304 1392 1 1 []
  [0x1040aa500808a4001f813a6c1010914002]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 118 127 1
  (-1) [] [])) (.tip (readPivot 522 225 1 (-1) [] []))) (.fork (.tip (readPivot 682 684 1 (-1) []
  [0xfc0ae3a08085c601f815ca01010ab4002])) (.tip (readPivot 998 531 1 (-1) [0x20813a6c1010108001]
  [0x7e055280474d82042899d03040800848002])))) (.fork (.fork (.tip (readPivot 1251 1254 1 (-1) []
  [])) (.tip (readPivot 546 632 1 (-1) [0x2081546c10100b0001]
  [0x20813aa8d830228c007e0542a360c08a1ab80bf02002775405f9b02fc10008a4004]))) (.tip (readPivot 448
  450 1 1 [] [0x820551b04043c600fc09d36080858c01f81506c1010ad4003])))) (.fork (.fork (.fork (.tip
  (readPivot 483 485 1 1 [] [])) (.tip (readPivot 974 1162 1 (-1) []
  [0x1040a83608087bc01f8154a010103ec002]))) (.fork (.tip (readPivot 779 241 1 1 [] [])) (.tip
  (readPivot 1100 1257 1 1 [0x20815ca01010244001]
  [0x14017e04009d0020815ca011d3608107bc020815ca94030209a8082057283a6c2010188004])))) (.fork (.fork
  (.tip (readPivot 140 58 1 1 [] [])) (.tip (readPivot 1243 830 1 (-1) [] []))) (.tip (readPivot 966
  1078 1 (-1) [] [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 663 1170 1 1 [] []))
  (.tip (readPivot 1232 1294 1 (-1) [0x1f81506c10100a4001] [0x1b03040801434001]))) (.fork (.tip
  (readPivot 254 1062 1 1 [] [])) (.tip (readPivot 164 166 1 1 []
  [0x820572804043de00fc0ae50741810188002])))) (.fork (.fork (.tip (readPivot 589 391 1 1 [] []))
  (.tip (readPivot 146 316 1 (-1) [] [0x2e02fc08004ec001]))) (.tip (readPivot 1110 935 1 (-1)
  [0x20815c6c10100e8001] [0x1b03040800e98001])))) (.fork (.fork (.fork (.tip (readPivot 415 417 1
  (-1) [] [])) (.tip (readPivot 512 515 1 1 [] []))) (.fork (.tip (readPivot 584 273 1 (-1) [] []))
  (.tip (readPivot 1256 560 1 1 [] [0x82057280474d820418b00820571d360c085de01f815ca810104e0003]))))
  (.fork (.fork (.tip (readPivot 716 181 1 (-1) [] [0x1f815ca010104b0001])) (.tip (readPivot 154 983
  1 1 [] [0x2e03040800f58001]))) (.tip (readPivot 707 709 1 1 []
  [0x820551d040439801040ae3608085cc020815ca01010b18003]))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 60 62 1 1 [] [])) (.tip (readPivot 109 355 1 1 [] []))) (.fork (.tip (readPivot 38 694
  1 1 [0x1f813a6c10100ec001] [0x2e03040800ad4001])) (.tip (readPivot 75 783 1 1
  [0x20815ca81010210001]
  [0x2e03055018208007acb80bf5405f9b03041800c3803f02b951d06042e95c05faa02fc1000548004])))) (.fork
  (.fork (.tip (readPivot 43 45 1 (-1) [] [])) (.tip (readPivot 699 799 1 (-1)
  [0x1040ae3a0808144020815ca81010150002]
  [0xb80c1540609d03041800c7803f02a971d060421a00fc0aa5c6c18103ec003]))) (.tip (readPivot 809 93 1
  (-1) [] [])))) (.fork (.fork (.fork (.tip (readPivot 138 301 1 1 [] [0x2e030408004b0001])) (.tip
  (readPivot 264 123 1 (-1) [] []))) (.fork (.tip (readPivot 159 991 1 (-1) []
  [0x2e02fc0800f78001])) (.tip (readPivot 95 874 1 (-1) [] [0x208154a01010188001])))) (.fork (.fork
  (.tip (readPivot 859 861 1 1 [] [])) (.tip (readPivot 918 536 1 1 [] [0x1b0304080085c001]))) (.tip
  (readPivot 710 1166 1 1 [] [0x1f81507410104c8001])))))))))

end KnightMoveScan

end Knot
