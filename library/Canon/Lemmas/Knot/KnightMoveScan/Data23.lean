/-
Data of the scan of the diagram with 38 crossings, part 23.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data22

/-!
# Data of the scan of the counterexample, part 23

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 35 to 37 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 35. -/
noncomputable def step35 : Step where
  points := [66, 70, 71]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x763c68d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x11239d8d1a106]))) (.fork
    (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x1123c48d1a106]))))
    (.fork (.fork (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x1123c48d1a106]))) (.tip
    ([0x1123c68d1a106]))) (.fork (.fork (.tip ([0x1123c48d1a106])) (.tip ([0x1123c68d1a106]))) (.tip
    ([0x11239d8d1a106]))))) (.fork (.fork (.fork (.fork (.tip ([0x763c68d1a106])) (.tip
    ([0x763c68d1a106]))) (.tip ([0x7639d8d1a106]))) (.fork (.fork (.tip ([0x1123c48d1a106])) (.tip
    ([0x7639d8d1a106]))) (.tip ([0x11239d8d1a106])))) (.fork (.fork (.fork (.tip
    ([0x11239d8d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x1123c48d1a106]))) (.fork (.fork (.tip
    ([0x7639d8d1a106])) (.tip ([0x763c68d1a106]))) (.tip ([0x7639d8d1a106])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x7639d8d1a106]))) (.tip
    ([0x1123c48d1a106]))) (.fork (.fork (.tip ([0x1123c68d1a106])) (.tip ([0x1123c68d1a106]))) (.tip
    ([0x1123c68d1a106])))) (.fork (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip
    ([0x763c68d1a106]))) (.tip ([0x1123c48d1a106]))) (.fork (.fork (.tip ([0x1123c68d1a106])) (.tip
    ([0x763c68d1a106]))) (.tip ([0x7639d8d1a106]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x7639d8d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x7639d8d1a106]))) (.fork (.fork (.tip
    ([0x7639d8d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x1123c48d1a106])))) (.fork (.fork
    (.fork (.tip ([0x1123c68d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x7639d8d1a106]))) (.fork
    (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x763c68d1a106]))) (.tip ([0x11239d8d1a106])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1123c68d1a106])) (.tip ([0x1123c68d1a106])))
    (.tip ([0x1123c48d1a106]))) (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x1123c68d1a106])))
    (.tip ([0x1123c68d1a106])))) (.fork (.fork (.fork (.tip ([0x1123c48d1a106])) (.tip
    ([0x1123c48d1a106]))) (.tip ([0x1123c48d1a106]))) (.fork (.fork (.tip ([0x1123c68d1a106])) (.tip
    ([0x763c68d1a106]))) (.tip ([0x1123c68d1a106]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x763c68d1a106])) (.tip ([0x763c68d1a106]))) (.tip ([0x7639d8d1a106]))) (.fork (.fork (.tip
    ([0x7639d8d1a106])) (.tip ([0x763c68d1a106]))) (.tip ([0x11239d8d1a106])))) (.fork (.fork (.fork
    (.tip ([0x763c68d1a106])) (.tip ([0x763c68d1a106]))) (.tip ([0x1123c48d1a106]))) (.fork (.fork
    (.tip ([0x7639d8d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x11239d8d1a106])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1123c48d1a106])) (.tip ([0x7639d8d1a106]))) (.tip
    ([0x1123c48d1a106]))) (.fork (.fork (.tip ([0x1123c68d1a106])) (.tip ([0x1123c68d1a106]))) (.tip
    ([0x7639d8d1a106])))) (.fork (.fork (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x11239d8d1a106])))
    (.tip ([0x1123c48d1a106]))) (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x1123c48d1a106])))
    (.tip ([0x11239d8d1a106]))))) (.fork (.fork (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip
    ([0x763c68d1a106]))) (.tip ([0x1123c68d1a106]))) (.fork (.fork (.tip ([0x1123c68d1a106])) (.tip
    ([0x1123c68d1a106]))) (.tip ([0x1123c68d1a106])))) (.fork (.fork (.fork (.tip
    ([0x7639d8d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x11239d8d1a106]))) (.fork (.tip
    ([0x7639d8d1a106])) (.tip ([0x11239d8d1a106])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x763c68d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x7639d8d1a106]))) (.fork
    (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x1123c68d1a106]))))
    (.fork (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x1123c68d1a106]))) (.tip
    ([0x1123c68d1a106]))) (.fork (.fork (.tip ([0x1123c68d1a106])) (.tip ([0x763c68d1a106]))) (.tip
    ([0x11239d8d1a106]))))) (.fork (.fork (.fork (.fork (.tip ([0x1123c68d1a106])) (.tip
    ([0x763c68d1a106]))) (.tip ([0x7639d8d1a106]))) (.fork (.fork (.tip ([0x7639d8d1a106])) (.tip
    ([0x763c68d1a106]))) (.tip ([0x1123c68d1a106])))) (.fork (.fork (.fork (.tip ([0x7639d8d1a106]))
    (.tip ([0x11239d8d1a106]))) (.tip ([0x1123c48d1a106]))) (.fork (.fork (.tip ([0x7639d8d1a106]))
    (.tip ([0x763c68d1a106]))) (.tip ([0x11239d8d1a106])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x1123c48d1a106])) (.tip ([0x7639d8d1a106]))) (.tip ([0x1123c68d1a106]))) (.fork (.fork
    (.tip ([0x1123c48d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x1123c68d1a106])))) (.fork
    (.fork (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x11239d8d1a106]))) (.tip ([0x1123c48d1a106])))
    (.fork (.fork (.tip ([0x1123c68d1a106])) (.tip ([0x7639d8d1a106]))) (.tip ([0x7639d8d1a106])))))
    (.fork (.fork (.fork (.fork (.tip ([0x763c68d1a106])) (.tip ([0x1123c48d1a106]))) (.tip
    ([0x763c68d1a106]))) (.fork (.fork (.tip ([0x1123c48d1a106])) (.tip ([0x1123c68d1a106]))) (.tip
    ([0x1123c68d1a106])))) (.fork (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip
    ([0x1123c68d1a106]))) (.tip ([0x11239d8d1a106]))) (.fork (.tip ([0x11239d8d1a106])) (.tip
    ([0x7639d8d1a106]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x7639d8d1a106]))
    (.tip ([0x1123c68d1a106]))) (.tip ([0x1123c48d1a106]))) (.fork (.fork (.tip ([0x11239d8d1a106]))
    (.tip ([0x1123c68d1a106]))) (.tip ([0x1123c48d1a106])))) (.fork (.fork (.fork (.tip
    ([0x1123c48d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x1123c48d1a106]))) (.fork (.fork (.tip
    ([0x1123c48d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x7639d8d1a106]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x763c68d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x7639d8d1a106])))
    (.fork (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x1123c68d1a106]))))
    (.fork (.fork (.fork (.tip ([0x1123c68d1a106])) (.tip ([0x763c68d1a106]))) (.tip
    ([0x1123c48d1a106]))) (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x763c68d1a106]))) (.tip
    ([0x11239d8d1a106])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip
    ([0x11239d8d1a106]))) (.tip ([0x7639d8d1a106]))) (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip
    ([0x7639d8d1a106]))) (.tip ([0x11239d8d1a106])))) (.fork (.fork (.fork (.tip ([0x7639d8d1a106]))
    (.tip ([0x11239d8d1a106]))) (.tip ([0x1123c68d1a106]))) (.fork (.fork (.tip ([0x7639d8d1a106]))
    (.tip ([0x1123c68d1a106]))) (.tip ([0x7639d8d1a106]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x7639d8d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x1123c48d1a106]))) (.fork (.fork (.tip
    ([0x1123c48d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x11239d8d1a106])))) (.fork (.fork
    (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x7639d8d1a106]))) (.fork
    (.tip ([0x11239d8d1a106])) (.tip ([0x763c68d1a106]))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x763c68d1a106])) (.tip ([0x1123c68d1a106]))) (.tip
    ([0x7639d8d1a106]))) (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x1123c68d1a106]))) (.tip
    ([0x1123c68d1a106])))) (.fork (.fork (.fork (.tip ([0x7639d8d1a106])) (.tip
    ([0x1123c68d1a106]))) (.tip ([0x1123c48d1a106]))) (.fork (.fork (.tip ([0x1123c48d1a106])) (.tip
    ([0x11239d8d1a106]))) (.tip ([0x11239d8d1a106]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x763c68d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x11239d8d1a106]))) (.fork (.fork (.tip
    ([0x7639d8d1a106])) (.tip ([0x763c68d1a106]))) (.tip ([0x11239d8d1a106])))) (.fork (.fork (.fork
    (.tip ([0x11239d8d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x1123c68d1a106]))) (.fork (.fork
    (.tip ([0x7639d8d1a106])) (.tip ([0x7639d8d1a106]))) (.tip ([0x11239d8d1a106])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x7639d8d1a106]))) (.tip
    ([0x763c68d1a106]))) (.fork (.fork (.tip ([0x1123c68d1a106])) (.tip ([0x763c68d1a106]))) (.tip
    ([0x1123c48d1a106])))) (.fork (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip
    ([0x7639d8d1a106]))) (.tip ([0x1123c68d1a106]))) (.fork (.fork (.tip ([0x1123c48d1a106])) (.tip
    ([0x1123c68d1a106]))) (.tip ([0x11239d8d1a106]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x763c68d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x11239d8d1a106]))) (.fork (.fork (.tip
    ([0x1123c48d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x1123c48d1a106])))) (.fork (.fork
    (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x7639d8d1a106]))) (.fork
    (.tip ([0x7639d8d1a106])) (.tip ([0x11239d8d1a106]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x1123c48d1a106]))) (.fork
    (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x763c68d1a106]))) (.tip ([0x1123c68d1a106])))) (.fork
    (.fork (.fork (.tip ([0x1123c48d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x1123c48d1a106])))
    (.fork (.fork (.tip ([0x1123c48d1a106])) (.tip ([0x763c68d1a106]))) (.tip ([0x763c68d1a106])))))
    (.fork (.fork (.fork (.fork (.tip ([0x763c68d1a106])) (.tip ([0x1123c68d1a106]))) (.tip
    ([0x7639d8d1a106]))) (.fork (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x763c68d1a106]))) (.tip
    ([0x1123c68d1a106])))) (.fork (.fork (.fork (.tip ([0x1123c48d1a106])) (.tip
    ([0x763c68d1a106]))) (.tip ([0x1123c68d1a106]))) (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip
    ([0x763c68d1a106]))) (.tip ([0x11239d8d1a106])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11239d8d1a106])) (.tip ([0x11239d8d1a106]))) (.tip ([0x1123c68d1a106]))) (.fork (.fork (.tip
    ([0x7639d8d1a106])) (.tip ([0x763c68d1a106]))) (.tip ([0x7639d8d1a106])))) (.fork (.fork (.fork
    (.tip ([0x7639d8d1a106])) (.tip ([0x11239d8d1a106]))) (.tip ([0x1123c68d1a106]))) (.fork (.fork
    (.tip ([0x7639d8d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x7639d8d1a106]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x1123c48d1a106])))
    (.fork (.fork (.tip ([0x1123c48d1a106])) (.tip ([0x1123c68d1a106]))) (.tip
    ([0x1123c68d1a106])))) (.fork (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip
    ([0x1123c48d1a106]))) (.tip ([0x11239d8d1a106]))) (.fork (.tip ([0x11239d8d1a106])) (.tip
    ([0x763c68d1a106])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1123c68d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x7639d8d1a106]))) (.fork (.fork (.tip
    ([0x11239d8d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x1123c68d1a106])))) (.fork (.fork
    (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x1123c48d1a106]))) (.fork
    (.fork (.tip ([0x1123c48d1a106])) (.tip ([0x763c68d1a106]))) (.tip ([0x11239d8d1a106])))))
    (.fork (.fork (.fork (.fork (.tip ([0x763c68d1a106])) (.tip ([0x763c68d1a106]))) (.tip
    ([0x7639d8d1a106]))) (.fork (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x763c68d1a106]))) (.tip
    ([0x1123c68d1a106])))) (.fork (.fork (.fork (.tip ([0x7639d8d1a106])) (.tip
    ([0x11239d8d1a106]))) (.tip ([0x1123c68d1a106]))) (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip
    ([0x1123c68d1a106]))) (.tip ([0x11239d8d1a106])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1123c48d1a106])) (.tip ([0x11239d8d1a106]))) (.tip ([0x1123c48d1a106]))) (.fork (.fork (.tip
    ([0x1123c48d1a106])) (.tip ([0x763c68d1a106]))) (.tip ([0x1123c48d1a106])))) (.fork (.fork
    (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x11239d8d1a106]))) (.tip ([0x1123c68d1a106]))) (.fork
    (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x763c68d1a106]))) (.tip ([0x11239d8d1a106]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x1123c68d1a106]))) (.tip
    ([0x763c68d1a106]))) (.fork (.fork (.tip ([0x1123c48d1a106])) (.tip ([0x1123c48d1a106]))) (.tip
    ([0x1123c68d1a106])))) (.fork (.fork (.fork (.tip ([0x7639d8d1a106])) (.tip
    ([0x1123c68d1a106]))) (.tip ([0x11239d8d1a106]))) (.fork (.tip ([0x7639d8d1a106])) (.tip
    ([0x7639d8d1a106]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x11239d8d1a106]))
    (.tip ([0x1123c68d1a106]))) (.tip ([0x1123c48d1a106]))) (.fork (.fork (.tip ([0x763c68d1a106]))
    (.tip ([0x763c68d1a106]))) (.tip ([0x1123c48d1a106])))) (.fork (.fork (.fork (.tip
    ([0x7639d8d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x1123c68d1a106]))) (.fork (.fork (.tip
    ([0x1123c48d1a106])) (.tip ([0x763c68d1a106]))) (.tip ([0x7639d8d1a106]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x1123c68d1a106]))) (.tip ([0x11239d8d1a106])))
    (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x1123c48d1a106]))) (.tip
    ([0x1123c68d1a106])))) (.fork (.fork (.fork (.tip ([0x1123c48d1a106])) (.tip
    ([0x1123c48d1a106]))) (.tip ([0x7639d8d1a106]))) (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip
    ([0x763c68d1a106]))) (.tip ([0x11239d8d1a106])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1123c48d1a106])) (.tip ([0x11239d8d1a106]))) (.tip ([0x7639d8d1a106]))) (.fork (.fork (.tip
    ([0x1123c48d1a106])) (.tip ([0x7639d8d1a106]))) (.tip ([0x11239d8d1a106])))) (.fork (.fork
    (.fork (.tip ([0x11239d8d1a106])) (.tip ([0x11239d8d1a106]))) (.tip ([0x1123c68d1a106]))) (.fork
    (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x1123c48d1a106]))) (.tip ([0x7639d8d1a106]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x7639d8d1a106])) (.tip ([0x1123c68d1a106]))) (.tip
    ([0x1123c48d1a106]))) (.fork (.fork (.tip ([0x1123c68d1a106])) (.tip ([0x1123c68d1a106]))) (.tip
    ([0x11239d8d1a106])))) (.fork (.fork (.fork (.tip ([0x11239d8d1a106])) (.tip
    ([0x1123c68d1a106]))) (.tip ([0x7639d8d1a106]))) (.fork (.tip ([0x7639d8d1a106])) (.tip
    ([0x1123c48d1a106])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x763c78d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x11239d8d1e106]))) (.fork (.fork
    (.tip ([0x11239d8d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x11e3c48d1e106])))) (.fork
    (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x1123c78d1e106])))
    (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip ([0x1123c78d1e106]))) (.tip
    ([0x11239d8d1e106]))))) (.fork (.fork (.fork (.fork (.tip ([0x763c78d1e106])) (.tip
    ([0x763c78d1e106]))) (.tip ([0x11e39d8d1e106]))) (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip
    ([0x11e39d8d1e106]))) (.tip ([0x11239d8d1e106])))) (.fork (.fork (.fork (.tip
    ([0x11239d8d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork (.fork (.tip
    ([0x11e39d8d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11e39d8d1e106])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x11e39d8d1e106]))) (.tip
    ([0x11e3c48d1e106]))) (.fork (.fork (.tip ([0x1123c78d1e106])) (.tip ([0x1123c78d1e106]))) (.tip
    ([0x1123c78d1e106])))) (.fork (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip
    ([0x763c78d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork (.fork (.tip ([0x1123c78d1e106])) (.tip
    ([0x763c78d1e106]))) (.tip ([0x11e39d8d1e106]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x11e39d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x11e39d8d1e106]))) (.fork (.fork (.tip
    ([0x11e39d8d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x11e3c48d1e106])))) (.fork (.fork
    (.fork (.tip ([0x1123c78d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x11e39d8d1e106]))) (.fork
    (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11239d8d1e106])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1123c78d1e106])) (.tip ([0x1123c78d1e106])))
    (.tip ([0x11e3c48d1e106]))) (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x1123c78d1e106])))
    (.tip ([0x1123c78d1e106])))) (.fork (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip
    ([0x11e3c48d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork (.fork (.tip ([0x1123c78d1e106])) (.tip
    ([0x763c78d1e106]))) (.tip ([0x1123c78d1e106]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x763c78d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11e39d8d1e106]))) (.fork (.fork (.tip
    ([0x11e39d8d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11239d8d1e106])))) (.fork (.fork
    (.fork (.tip ([0x763c78d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x11239d8d1e106]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip ([0x11e39d8d1e106]))) (.tip
    ([0x11e3c48d1e106]))) (.fork (.fork (.tip ([0x1123c78d1e106])) (.tip ([0x1123c78d1e106]))) (.tip
    ([0x11e39d8d1e106])))) (.fork (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip
    ([0x11239d8d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip
    ([0x11e3c48d1e106]))) (.tip ([0x11239d8d1e106]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x11239d8d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x1123c78d1e106]))) (.fork (.fork (.tip
    ([0x1123c78d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x1123c78d1e106])))) (.fork (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x11239d8d1e106]))) (.fork
    (.tip ([0x11e39d8d1e106])) (.tip ([0x11239d8d1e106])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x763c78d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x11e39d8d1e106])))
    (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip
    ([0x1123c78d1e106])))) (.fork (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip
    ([0x1123c78d1e106]))) (.tip ([0x1123c78d1e106]))) (.fork (.fork (.tip ([0x1123c78d1e106])) (.tip
    ([0x763c78d1e106]))) (.tip ([0x11239d8d1e106]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1123c78d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11e39d8d1e106]))) (.fork (.fork (.tip
    ([0x11e39d8d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x1123c78d1e106])))) (.fork (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x11239d8d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11239d8d1e106]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip ([0x11e39d8d1e106]))) (.tip
    ([0x1123c78d1e106]))) (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip ([0x1123c78d1e106]))) (.tip
    ([0x1123c78d1e106])))) (.fork (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip
    ([0x11239d8d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork (.fork (.tip ([0x1123c78d1e106])) (.tip
    ([0x11e39d8d1e106]))) (.tip ([0x11e39d8d1e106]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x763c78d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x763c78d1e106]))) (.fork (.fork (.tip
    ([0x11e3c48d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x1123c78d1e106])))) (.fork (.fork
    (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x11239d8d1e106]))) (.fork
    (.tip ([0x11239d8d1e106])) (.tip ([0x11e39d8d1e106]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork
    (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x11e3c48d1e106]))))
    (.fork (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip
    ([0x11e3c48d1e106]))) (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip ([0x1123c78d1e106]))) (.tip
    ([0x11e39d8d1e106]))))) (.fork (.fork (.fork (.fork (.tip ([0x763c78d1e106])) (.tip
    ([0x1123c78d1e106]))) (.tip ([0x11e39d8d1e106]))) (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip
    ([0x11e3c48d1e106]))) (.tip ([0x1123c78d1e106])))) (.fork (.fork (.fork (.tip
    ([0x1123c78d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork (.fork (.tip
    ([0x11239d8d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11239d8d1e106])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x11239d8d1e106]))) (.tip
    ([0x11e39d8d1e106]))) (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x11e39d8d1e106]))) (.tip
    ([0x11239d8d1e106])))) (.fork (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip
    ([0x11239d8d1e106]))) (.tip ([0x1123c78d1e106]))) (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip
    ([0x1123c78d1e106]))) (.tip ([0x11e39d8d1e106]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x11e39d8d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork (.fork (.tip
    ([0x11e3c48d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x11239d8d1e106])))) (.fork (.fork
    (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x11e39d8d1e106]))) (.fork
    (.tip ([0x11239d8d1e106])) (.tip ([0x763c78d1e106]))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x763c78d1e106])) (.tip ([0x1123c78d1e106]))) (.tip
    ([0x11e39d8d1e106]))) (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip
    ([0x1123c78d1e106])))) (.fork (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip
    ([0x1123c78d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip
    ([0x11239d8d1e106]))) (.tip ([0x11239d8d1e106]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x763c78d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x11239d8d1e106]))) (.fork (.fork (.tip
    ([0x11e39d8d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11239d8d1e106])))) (.fork (.fork
    (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x1123c78d1e106]))) (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x11e39d8d1e106]))) (.tip ([0x11239d8d1e106]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x11e39d8d1e106]))) (.tip
    ([0x763c78d1e106]))) (.fork (.fork (.tip ([0x1123c78d1e106])) (.tip ([0x763c78d1e106]))) (.tip
    ([0x11e3c48d1e106])))) (.fork (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip
    ([0x11e39d8d1e106]))) (.tip ([0x1123c78d1e106]))) (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip
    ([0x1123c78d1e106]))) (.tip ([0x11239d8d1e106]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x763c78d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x11239d8d1e106]))) (.fork (.fork (.tip
    ([0x11e3c48d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x11e3c48d1e106])))) (.fork (.fork
    (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x11e39d8d1e106]))) (.fork
    (.tip ([0x11e39d8d1e106])) (.tip ([0x11239d8d1e106]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x1123c78d1e106])))) (.fork
    (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x11e3c48d1e106])))
    (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x763c78d1e106])))))
    (.fork (.fork (.fork (.fork (.tip ([0x763c78d1e106])) (.tip ([0x1123c78d1e106]))) (.tip
    ([0x11e39d8d1e106]))) (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x763c78d1e106]))) (.tip
    ([0x1123c78d1e106])))) (.fork (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip
    ([0x763c78d1e106]))) (.tip ([0x1123c78d1e106]))) (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip
    ([0x763c78d1e106]))) (.tip ([0x11239d8d1e106])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11239d8d1e106])) (.tip ([0x11239d8d1e106]))) (.tip ([0x1123c78d1e106]))) (.fork (.fork (.tip
    ([0x11e39d8d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11e39d8d1e106])))) (.fork (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x11239d8d1e106]))) (.tip ([0x1123c78d1e106]))) (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x11e39d8d1e106])))))
    (.fork (.fork (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip
    ([0x11e3c48d1e106]))) (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip ([0x1123c78d1e106]))) (.tip
    ([0x1123c78d1e106])))) (.fork (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip
    ([0x11e3c48d1e106]))) (.tip ([0x11239d8d1e106]))) (.fork (.tip ([0x11239d8d1e106])) (.tip
    ([0x763c78d1e106])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1123c78d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x11e39d8d1e106]))) (.fork (.fork (.tip
    ([0x11239d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x1123c78d1e106])))) (.fork (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork
    (.fork (.tip ([0x11e3c48d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11239d8d1e106])))))
    (.fork (.fork (.fork (.fork (.tip ([0x763c78d1e106])) (.tip ([0x763c78d1e106]))) (.tip
    ([0x11e39d8d1e106]))) (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x763c78d1e106]))) (.tip
    ([0x1123c78d1e106])))) (.fork (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip
    ([0x11239d8d1e106]))) (.tip ([0x1123c78d1e106]))) (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip
    ([0x1123c78d1e106]))) (.tip ([0x11239d8d1e106])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e3c48d1e106])) (.tip ([0x11239d8d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork (.fork (.tip
    ([0x11e3c48d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11e3c48d1e106])))) (.fork (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x11239d8d1e106]))) (.tip ([0x1123c78d1e106]))) (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11239d8d1e106])))))
    (.fork (.fork (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip
    ([0x763c78d1e106]))) (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip
    ([0x1123c78d1e106])))) (.fork (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip
    ([0x1123c78d1e106]))) (.tip ([0x11239d8d1e106]))) (.fork (.tip ([0x11e39d8d1e106])) (.tip
    ([0x11e39d8d1e106]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x11239d8d1e106]))
    (.tip ([0x1123c78d1e106]))) (.tip ([0x11e3c48d1e106]))) (.fork (.fork (.tip ([0x763c78d1e106]))
    (.tip ([0x763c78d1e106]))) (.tip ([0x11e3c48d1e106])))) (.fork (.fork (.fork (.tip
    ([0x11e39d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x1123c78d1e106]))) (.fork (.fork (.tip
    ([0x11e3c48d1e106])) (.tip ([0x763c78d1e106]))) (.tip ([0x11e39d8d1e106]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip ([0x11239d8d1e106])))
    (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip
    ([0x1123c78d1e106])))) (.fork (.fork (.fork (.tip ([0x11e3c48d1e106])) (.tip
    ([0x11e3c48d1e106]))) (.tip ([0x11e39d8d1e106]))) (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip
    ([0x763c78d1e106]))) (.tip ([0x11239d8d1e106])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e3c48d1e106])) (.tip ([0x11239d8d1e106]))) (.tip ([0x11e39d8d1e106]))) (.fork (.fork (.tip
    ([0x11e3c48d1e106])) (.tip ([0x11e39d8d1e106]))) (.tip ([0x11239d8d1e106])))) (.fork (.fork
    (.fork (.tip ([0x11239d8d1e106])) (.tip ([0x11239d8d1e106]))) (.tip ([0x1123c78d1e106]))) (.fork
    (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x11e3c48d1e106]))) (.tip ([0x11e39d8d1e106])))))
    (.fork (.fork (.fork (.fork (.tip ([0x11e39d8d1e106])) (.tip ([0x1123c78d1e106]))) (.tip
    ([0x11e3c48d1e106]))) (.fork (.fork (.tip ([0x1123c78d1e106])) (.tip ([0x1123c78d1e106]))) (.tip
    ([0x11239d8d1e106])))) (.fork (.fork (.fork (.tip ([0x11239d8d1e106])) (.tip
    ([0x1123c78d1e106]))) (.tip ([0x11e39d8d1e106]))) (.fork (.tip ([0x11e39d8d1e106])) (.tip
    ([0x11e3c48d1e106]))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 701)) (.tip 349)) (.fork (.fork (.tip 174) (.tip 881)) (.tip 533))) (.fork (.fork
    (.fork (.tip 89) (.tip 793)) (.tip 441)) (.fork (.fork (.tip 262) (.tip 977)) (.tip 622))))
    (.fork (.fork (.fork (.fork (.tip 43) (.tip 745)) (.tip 396)) (.fork (.fork (.tip 215) (.tip
    929)) (.tip 579))) (.fork (.fork (.fork (.tip 133) (.tip 835)) (.tip 489)) (.fork (.fork (.tip
    309) (.tip 1024)) (.tip 663))))) (.fork (.fork (.fork (.fork (.fork (.tip 23) (.tip 725)) (.tip
    372)) (.fork (.fork (.tip 192) (.tip 905)) (.tip 557))) (.fork (.fork (.fork (.tip 112) (.tip
    817)) (.tip 465)) (.fork (.fork (.tip 286) (.tip 1000)) (.tip 642)))) (.fork (.fork (.fork
    (.fork (.tip 67) (.tip 769)) (.tip 418)) (.fork (.fork (.tip 238) (.tip 953)) (.tip 600)))
    (.fork (.fork (.fork (.tip 155) (.tip 857)) (.tip 513)) (.fork (.fork (.tip 329) (.tip 1048))
    (.tip 680)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 713)) (.tip 360))
    (.fork (.fork (.tip 182) (.tip 893)) (.tip 545))) (.fork (.fork (.fork (.tip 100) (.tip 805))
    (.tip 453)) (.fork (.fork (.tip 274) (.tip 988)) (.tip 630)))) (.fork (.fork (.fork (.fork (.tip
    55) (.tip 757)) (.tip 407)) (.fork (.fork (.tip 227) (.tip 941)) (.tip 589))) (.fork (.fork
    (.fork (.tip 143) (.tip 845)) (.tip 501)) (.fork (.fork (.tip 320) (.tip 1036)) (.tip 672)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 736)) (.tip 384)) (.fork (.fork (.tip 204)
    (.tip 917)) (.tip 569))) (.fork (.fork (.fork (.tip 122) (.tip 827)) (.tip 477)) (.fork (.fork
    (.tip 298) (.tip 1012)) (.tip 652)))) (.fork (.fork (.fork (.fork (.tip 78) (.tip 781)) (.tip
    429)) (.fork (.fork (.tip 250) (.tip 965)) (.tip 612))) (.fork (.fork (.fork (.tip 165) (.tip
    869)) (.tip 523)) (.fork (.tip 339) (.tip 690))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 6) (.tip 707)) (.tip 354)) (.fork (.fork (.tip 178) (.tip 887)) (.tip 539))) (.fork
    (.fork (.fork (.tip 95) (.tip 799)) (.tip 447)) (.fork (.fork (.tip 268) (.tip 982)) (.tip
    626)))) (.fork (.fork (.fork (.fork (.tip 49) (.tip 751)) (.tip 401)) (.fork (.fork (.tip 221)
    (.tip 935)) (.tip 583))) (.fork (.fork (.fork (.tip 137) (.tip 841)) (.tip 495)) (.fork (.fork
    (.tip 315) (.tip 1030)) (.tip 668))))) (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 731))
    (.tip 378)) (.fork (.fork (.tip 198) (.tip 911)) (.tip 563))) (.fork (.fork (.fork (.tip 116)
    (.tip 823)) (.tip 471)) (.fork (.fork (.tip 292) (.tip 1006)) (.tip 647)))) (.fork (.fork (.fork
    (.fork (.tip 73) (.tip 775)) (.tip 423)) (.fork (.fork (.tip 244) (.tip 959)) (.tip 606)))
    (.fork (.fork (.fork (.tip 160) (.tip 863)) (.tip 519)) (.fork (.tip 334) (.tip 684)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 719)) (.tip 366)) (.fork (.fork (.tip 187)
    (.tip 899)) (.tip 551))) (.fork (.fork (.fork (.tip 106) (.tip 811)) (.tip 459)) (.fork (.fork
    (.tip 280) (.tip 994)) (.tip 636)))) (.fork (.fork (.fork (.fork (.tip 61) (.tip 763)) (.tip
    413)) (.fork (.fork (.tip 233) (.tip 947)) (.tip 594))) (.fork (.fork (.fork (.tip 149) (.tip
    851)) (.tip 507)) (.fork (.fork (.tip 325) (.tip 1042)) (.tip 676))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 38) (.tip 741)) (.tip 390)) (.fork (.fork (.tip 210) (.tip 923)) (.tip
    575))) (.fork (.fork (.fork (.tip 128) (.tip 831)) (.tip 483)) (.fork (.fork (.tip 303) (.tip
    1018)) (.tip 657)))) (.fork (.fork (.fork (.fork (.tip 83) (.tip 787)) (.tip 435)) (.fork (.fork
    (.tip 256) (.tip 971)) (.tip 618))) (.fork (.fork (.fork (.tip 170) (.tip 875)) (.tip 527))
    (.fork (.tip 344) (.tip 695)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 3) (.tip 704)) (.tip 351)) (.fork (.fork (.tip 176) (.tip 884)) (.tip 536))) (.fork (.fork
    (.fork (.tip 92) (.tip 796)) (.tip 444)) (.fork (.fork (.tip 265) (.tip 980)) (.tip 624))))
    (.fork (.fork (.fork (.fork (.tip 46) (.tip 748)) (.tip 399)) (.fork (.fork (.tip 218) (.tip
    932)) (.tip 581))) (.fork (.fork (.fork (.tip 135) (.tip 838)) (.tip 492)) (.fork (.fork (.tip
    312) (.tip 1027)) (.tip 666))))) (.fork (.fork (.fork (.fork (.fork (.tip 25) (.tip 728)) (.tip
    375)) (.fork (.fork (.tip 195) (.tip 908)) (.tip 560))) (.fork (.fork (.fork (.tip 114) (.tip
    820)) (.tip 468)) (.fork (.fork (.tip 289) (.tip 1003)) (.tip 645)))) (.fork (.fork (.fork
    (.fork (.tip 70) (.tip 772)) (.tip 421)) (.fork (.fork (.tip 241) (.tip 956)) (.tip 603)))
    (.fork (.fork (.fork (.tip 158) (.tip 860)) (.tip 516)) (.fork (.tip 331) (.tip 682)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 716)) (.tip 363)) (.fork (.fork (.tip 184)
    (.tip 896)) (.tip 548))) (.fork (.fork (.fork (.tip 103) (.tip 808)) (.tip 456)) (.fork (.fork
    (.tip 277) (.tip 991)) (.tip 633)))) (.fork (.fork (.fork (.fork (.tip 58) (.tip 760)) (.tip
    410)) (.fork (.fork (.tip 230) (.tip 944)) (.tip 591))) (.fork (.fork (.fork (.tip 146) (.tip
    848)) (.tip 504)) (.fork (.fork (.tip 323) (.tip 1039)) (.tip 674))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 36) (.tip 739)) (.tip 387)) (.fork (.fork (.tip 207) (.tip 920)) (.tip
    572))) (.fork (.fork (.fork (.tip 125) (.tip 829)) (.tip 480)) (.fork (.fork (.tip 300) (.tip
    1015)) (.tip 654)))) (.fork (.fork (.fork (.fork (.tip 80) (.tip 784)) (.tip 432)) (.fork (.fork
    (.tip 253) (.tip 968)) (.tip 615))) (.fork (.fork (.fork (.tip 168) (.tip 872)) (.tip 525))
    (.fork (.tip 342) (.tip 692))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9)
    (.tip 710)) (.tip 357)) (.fork (.fork (.tip 180) (.tip 890)) (.tip 542))) (.fork (.fork (.fork
    (.tip 97) (.tip 802)) (.tip 450)) (.fork (.fork (.tip 271) (.tip 985)) (.tip 628)))) (.fork
    (.fork (.fork (.fork (.tip 52) (.tip 754)) (.tip 404)) (.fork (.fork (.tip 224) (.tip 938))
    (.tip 586))) (.fork (.fork (.fork (.tip 140) (.tip 843)) (.tip 498)) (.fork (.fork (.tip 318)
    (.tip 1033)) (.tip 670))))) (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip 734)) (.tip 381))
    (.fork (.fork (.tip 201) (.tip 914)) (.tip 566))) (.fork (.fork (.fork (.tip 119) (.tip 825))
    (.tip 474)) (.fork (.fork (.tip 295) (.tip 1009)) (.tip 650)))) (.fork (.fork (.fork (.fork
    (.tip 76) (.tip 778)) (.tip 426)) (.fork (.fork (.tip 247) (.tip 962)) (.tip 609))) (.fork
    (.fork (.fork (.tip 162) (.tip 866)) (.tip 521)) (.fork (.tip 336) (.tip 687)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 21) (.tip 722)) (.tip 369)) (.fork (.fork (.tip 189) (.tip
    902)) (.tip 554))) (.fork (.fork (.fork (.tip 109) (.tip 814)) (.tip 462)) (.fork (.fork (.tip
    283) (.tip 997)) (.tip 639)))) (.fork (.fork (.fork (.fork (.tip 64) (.tip 766)) (.tip 416))
    (.fork (.fork (.tip 236) (.tip 950)) (.tip 597))) (.fork (.fork (.fork (.tip 152) (.tip 854))
    (.tip 510)) (.fork (.fork (.tip 327) (.tip 1045)) (.tip 678))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 40) (.tip 743)) (.tip 393)) (.fork (.fork (.tip 212) (.tip 926)) (.tip 577)))
    (.fork (.fork (.fork (.tip 131) (.tip 833)) (.tip 486)) (.fork (.fork (.tip 306) (.tip 1021))
    (.tip 660)))) (.fork (.fork (.fork (.fork (.tip 86) (.tip 790)) (.tip 438)) (.fork (.fork (.tip
    259) (.tip 974)) (.tip 620))) (.fork (.fork (.fork (.tip 172) (.tip 878)) (.tip 530)) (.fork
    (.tip 346) (.tip 698))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 2) (.tip 702)) (.tip 350)) (.fork (.fork (.tip 175) (.tip 882)) (.tip 534))) (.fork (.fork
    (.fork (.tip 90) (.tip 794)) (.tip 443)) (.fork (.fork (.tip 263) (.tip 979)) (.tip 623))))
    (.fork (.fork (.fork (.fork (.tip 45) (.tip 747)) (.tip 397)) (.fork (.fork (.tip 216) (.tip
    930)) (.tip 580))) (.fork (.fork (.fork (.tip 134) (.tip 836)) (.tip 490)) (.fork (.fork (.tip
    310) (.tip 1026)) (.tip 664))))) (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 726)) (.tip
    373)) (.fork (.fork (.tip 194) (.tip 907)) (.tip 559))) (.fork (.fork (.fork (.tip 113) (.tip
    819)) (.tip 466)) (.fork (.fork (.tip 288) (.tip 1002)) (.tip 643)))) (.fork (.fork (.fork
    (.fork (.tip 68) (.tip 771)) (.tip 419)) (.fork (.fork (.tip 239) (.tip 954)) (.tip 601)))
    (.fork (.fork (.fork (.tip 157) (.tip 858)) (.tip 514)) (.fork (.fork (.tip 330) (.tip 1050))
    (.tip 681)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip 715)) (.tip 361))
    (.fork (.fork (.tip 183) (.tip 895)) (.tip 547))) (.fork (.fork (.fork (.tip 101) (.tip 806))
    (.tip 454)) (.fork (.fork (.tip 276) (.tip 990)) (.tip 632)))) (.fork (.fork (.fork (.fork (.tip
    57) (.tip 759)) (.tip 408)) (.fork (.fork (.tip 228) (.tip 943)) (.tip 590))) (.fork (.fork
    (.fork (.tip 145) (.tip 847)) (.tip 502)) (.fork (.fork (.tip 321) (.tip 1038)) (.tip 673)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 34) (.tip 737)) (.tip 385)) (.fork (.fork (.tip 206)
    (.tip 919)) (.tip 570))) (.fork (.fork (.fork (.tip 123) (.tip 828)) (.tip 478)) (.fork (.fork
    (.tip 299) (.tip 1013)) (.tip 653)))) (.fork (.fork (.fork (.fork (.tip 79) (.tip 783)) (.tip
    431)) (.fork (.fork (.tip 252) (.tip 967)) (.tip 614))) (.fork (.fork (.fork (.tip 166) (.tip
    871)) (.tip 524)) (.fork (.tip 340) (.tip 691))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 8) (.tip 708)) (.tip 355)) (.fork (.fork (.tip 179) (.tip 888)) (.tip 541))) (.fork
    (.fork (.fork (.tip 96) (.tip 801)) (.tip 449)) (.fork (.fork (.tip 270) (.tip 984)) (.tip
    627)))) (.fork (.fork (.fork (.fork (.tip 51) (.tip 753)) (.tip 402)) (.fork (.fork (.tip 222)
    (.tip 937)) (.tip 585))) (.fork (.fork (.fork (.tip 138) (.tip 842)) (.tip 496)) (.fork (.fork
    (.tip 316) (.tip 1032)) (.tip 669))))) (.fork (.fork (.fork (.fork (.fork (.tip 28) (.tip 732))
    (.tip 380)) (.fork (.fork (.tip 199) (.tip 913)) (.tip 565))) (.fork (.fork (.fork (.tip 117)
    (.tip 824)) (.tip 472)) (.fork (.fork (.tip 294) (.tip 1007)) (.tip 648)))) (.fork (.fork (.fork
    (.fork (.tip 75) (.tip 776)) (.tip 425)) (.fork (.fork (.tip 245) (.tip 961)) (.tip 608)))
    (.fork (.fork (.fork (.tip 161) (.tip 865)) (.tip 520)) (.fork (.tip 335) (.tip 685)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 19) (.tip 721)) (.tip 367)) (.fork (.fork (.tip 188)
    (.tip 901)) (.tip 552))) (.fork (.fork (.fork (.tip 107) (.tip 812)) (.tip 460)) (.fork (.fork
    (.tip 281) (.tip 996)) (.tip 637)))) (.fork (.fork (.fork (.fork (.tip 63) (.tip 765)) (.tip
    414)) (.fork (.fork (.tip 234) (.tip 948)) (.tip 596))) (.fork (.fork (.fork (.tip 151) (.tip
    853)) (.tip 508)) (.fork (.fork (.tip 326) (.tip 1044)) (.tip 677))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 39) (.tip 742)) (.tip 391)) (.fork (.fork (.tip 211) (.tip 924)) (.tip
    576))) (.fork (.fork (.fork (.tip 129) (.tip 832)) (.tip 485)) (.fork (.fork (.tip 304) (.tip
    1020)) (.tip 658)))) (.fork (.fork (.fork (.fork (.tip 84) (.tip 788)) (.tip 436)) (.fork (.fork
    (.tip 257) (.tip 972)) (.tip 619))) (.fork (.fork (.fork (.tip 171) (.tip 876)) (.tip 528))
    (.fork (.tip 345) (.tip 697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 5) (.tip 706)) (.tip 352)) (.fork (.fork (.tip 177) (.tip 886)) (.tip 538))) (.fork (.fork
    (.fork (.tip 93) (.tip 798)) (.tip 445)) (.fork (.fork (.tip 266) (.tip 981)) (.tip 625))))
    (.fork (.fork (.fork (.fork (.tip 48) (.tip 750)) (.tip 400)) (.fork (.fork (.tip 219) (.tip
    934)) (.tip 582))) (.fork (.fork (.fork (.tip 136) (.tip 839)) (.tip 494)) (.fork (.fork (.tip
    313) (.tip 1028)) (.tip 667))))) (.fork (.fork (.fork (.fork (.fork (.tip 26) (.tip 729)) (.tip
    377)) (.fork (.fork (.tip 197) (.tip 910)) (.tip 561))) (.fork (.fork (.fork (.tip 115) (.tip
    821)) (.tip 470)) (.fork (.fork (.tip 290) (.tip 1005)) (.tip 646)))) (.fork (.fork (.fork
    (.fork (.tip 72) (.tip 774)) (.tip 422)) (.fork (.fork (.tip 242) (.tip 958)) (.tip 604)))
    (.fork (.fork (.fork (.tip 159) (.tip 862)) (.tip 517)) (.fork (.tip 332) (.tip 683)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 718)) (.tip 364)) (.fork (.fork (.tip 185)
    (.tip 898)) (.tip 550))) (.fork (.fork (.fork (.tip 104) (.tip 810)) (.tip 457)) (.fork (.fork
    (.tip 278) (.tip 993)) (.tip 635)))) (.fork (.fork (.fork (.fork (.tip 60) (.tip 762)) (.tip
    411)) (.fork (.fork (.tip 231) (.tip 946)) (.tip 593))) (.fork (.fork (.fork (.tip 147) (.tip
    850)) (.tip 506)) (.fork (.fork (.tip 324) (.tip 1041)) (.tip 675))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 37) (.tip 740)) (.tip 389)) (.fork (.fork (.tip 208) (.tip 922)) (.tip
    573))) (.fork (.fork (.fork (.tip 126) (.tip 830)) (.tip 482)) (.fork (.fork (.tip 301) (.tip
    1016)) (.tip 655)))) (.fork (.fork (.fork (.fork (.tip 81) (.tip 786)) (.tip 433)) (.fork (.fork
    (.tip 254) (.tip 970)) (.tip 617))) (.fork (.fork (.fork (.tip 169) (.tip 873)) (.tip 526))
    (.fork (.tip 343) (.tip 694))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 11)
    (.tip 711)) (.tip 358)) (.fork (.fork (.tip 181) (.tip 892)) (.tip 544))) (.fork (.fork (.fork
    (.tip 98) (.tip 803)) (.tip 451)) (.fork (.fork (.tip 272) (.tip 987)) (.tip 629)))) (.fork
    (.fork (.fork (.fork (.tip 54) (.tip 756)) (.tip 405)) (.fork (.fork (.tip 225) (.tip 940))
    (.tip 588))) (.fork (.fork (.fork (.tip 141) (.tip 844)) (.tip 500)) (.fork (.fork (.tip 319)
    (.tip 1035)) (.tip 671))))) (.fork (.fork (.fork (.fork (.fork (.tip 31) (.tip 735)) (.tip 382))
    (.fork (.fork (.tip 202) (.tip 916)) (.tip 567))) (.fork (.fork (.fork (.tip 120) (.tip 826))
    (.tip 476)) (.fork (.fork (.tip 296) (.tip 1011)) (.tip 651)))) (.fork (.fork (.fork (.fork
    (.tip 77) (.tip 780)) (.tip 428)) (.fork (.fork (.tip 248) (.tip 963)) (.tip 611))) (.fork
    (.fork (.fork (.tip 163) (.tip 868)) (.tip 522)) (.fork (.tip 337) (.tip 688)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 22) (.tip 724)) (.tip 370)) (.fork (.fork (.tip 191) (.tip
    904)) (.tip 555))) (.fork (.fork (.fork (.tip 110) (.tip 816)) (.tip 464)) (.fork (.fork (.tip
    284) (.tip 999)) (.tip 640)))) (.fork (.fork (.fork (.fork (.tip 65) (.tip 768)) (.tip 417))
    (.fork (.fork (.tip 237) (.tip 951)) (.tip 599))) (.fork (.fork (.fork (.tip 153) (.tip 855))
    (.tip 511)) (.fork (.fork (.tip 328) (.tip 1047)) (.tip 679))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 41) (.tip 744)) (.tip 394)) (.fork (.fork (.tip 213) (.tip 927)) (.tip 578)))
    (.fork (.fork (.fork (.tip 132) (.tip 834)) (.tip 488)) (.fork (.fork (.tip 307) (.tip 1022))
    (.tip 661)))) (.fork (.fork (.fork (.fork (.tip 87) (.tip 792)) (.tip 439)) (.fork (.fork (.tip
    261) (.tip 976)) (.tip 621))) (.fork (.fork (.fork (.tip 173) (.tip 880)) (.tip 531)) (.fork
    (.tip 347) (.tip 699)))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 0) (.tip 11776)) (.tip 5873)) (.fork (.tip 3008) (.tip 8944))) (.fork (.fork
    (.tip 1472) (.tip 7408)) (.fork (.tip 4480) (.tip 10400)))) (.fork (.fork (.fork (.tip 736)
    (.tip 6608)) (.fork (.tip 3712) (.tip 9680))) (.fork (.fork (.tip 2304) (.tip 8224)) (.fork
    (.tip 5185) (.tip 11073))))) (.fork (.fork (.fork (.fork (.tip 369) (.tip 6256)) (.fork (.tip
    3344) (.tip 9281))) (.fork (.fork (.tip 1856) (.tip 7808)) (.fork (.tip 4832) (.tip 10737))))
    (.fork (.fork (.fork (.tip 1104) (.tip 6992)) (.fork (.tip 4144) (.tip 10049))) (.fork (.fork
    (.tip 2656) (.tip 8576)) (.fork (.tip 5536) (.tip 11425)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 176) (.tip 11937)) (.tip 6096)) (.fork (.tip 3184) (.tip 9120))) (.fork (.fork
    (.tip 1665) (.tip 7601)) (.fork (.tip 4656) (.tip 10561)))) (.fork (.fork (.fork (.tip 928)
    (.tip 6817)) (.fork (.tip 3936) (.tip 9888))) (.fork (.fork (.tip 2480) (.tip 8385)) (.fork
    (.tip 5360) (.tip 11248))))) (.fork (.fork (.fork (.fork (.tip 560) (.tip 6432)) (.fork (.tip
    3536) (.tip 9456))) (.fork (.fork (.tip 2080) (.tip 8048)) (.fork (.tip 5024) (.tip 10912))))
    (.fork (.fork (.fork (.tip 1280) (.tip 7200)) (.fork (.tip 4305) (.tip 10224))) (.fork (.fork
    (.tip 2833) (.tip 8769)) (.fork (.tip 5712) (.tip 11601))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 80) (.tip 11856)) (.tip 5968)) (.fork (.tip 3089) (.tip 9040)))
    (.fork (.fork (.tip 1584) (.tip 7504)) (.fork (.tip 4561) (.tip 10480)))) (.fork (.fork (.fork
    (.tip 816) (.tip 6721)) (.fork (.tip 3824) (.tip 9777))) (.fork (.fork (.tip 2385) (.tip 8305))
    (.fork (.tip 5280) (.tip 11168))))) (.fork (.fork (.fork (.fork (.tip 480) (.tip 6352)) (.fork
    (.tip 3440) (.tip 9376))) (.fork (.fork (.tip 1952) (.tip 7936)) (.fork (.tip 4929) (.tip
    10817)))) (.fork (.fork (.fork (.tip 1200) (.tip 7073)) (.fork (.tip 4224) (.tip 10144))) (.fork
    (.fork (.tip 2737) (.tip 8688)) (.fork (.tip 5616) (.tip 11520)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 272) (.tip 12032)) (.tip 6176)) (.fork (.tip 3264) (.tip 9200))) (.fork
    (.fork (.tip 1760) (.tip 7696)) (.fork (.tip 4752) (.tip 10656)))) (.fork (.fork (.fork (.tip
    1009) (.tip 6912)) (.fork (.tip 4032) (.tip 9969))) (.fork (.fork (.tip 2576) (.tip 8480))
    (.fork (.tip 5456) (.tip 11344))))) (.fork (.fork (.fork (.fork (.tip 641) (.tip 6513)) (.fork
    (.tip 3616) (.tip 9552))) (.fork (.fork (.tip 2208) (.tip 8129)) (.fork (.tip 5105) (.tip
    10993)))) (.fork (.fork (.fork (.tip 1392) (.tip 7312)) (.fork (.tip 4385) (.tip 10320))) (.fork
    (.fork (.tip 2928) (.tip 8864)) (.fork (.tip 5792) (.tip 11696)))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 11824)) (.tip 5920)) (.fork (.tip 3041) (.tip
    8992))) (.fork (.fork (.tip 1520) (.tip 7441)) (.fork (.tip 4513) (.tip 10433)))) (.fork (.fork
    (.fork (.tip 784) (.tip 6672)) (.fork (.tip 3760) (.tip 9744))) (.fork (.fork (.tip 2337) (.tip
    8272)) (.fork (.tip 5233) (.tip 11121))))) (.fork (.fork (.fork (.fork (.tip 416) (.tip 6304))
    (.fork (.tip 3392) (.tip 9329))) (.fork (.fork (.tip 1905) (.tip 7872)) (.fork (.tip 4881) (.tip
    10784)))) (.fork (.fork (.fork (.tip 1152) (.tip 7040)) (.fork (.tip 4177) (.tip 10096))) (.fork
    (.fork (.tip 2704) (.tip 8624)) (.fork (.tip 5569) (.tip 11472)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 209) (.tip 11984)) (.tip 6129)) (.fork (.tip 3216) (.tip 9168))) (.fork
    (.fork (.tip 1713) (.tip 7648)) (.fork (.tip 4704) (.tip 10608)))) (.fork (.fork (.fork (.tip
    976) (.tip 6864)) (.fork (.tip 3984) (.tip 9921))) (.fork (.fork (.tip 2528) (.tip 8432)) (.fork
    (.tip 5408) (.tip 11296))))) (.fork (.fork (.fork (.fork (.tip 608) (.tip 6465)) (.fork (.tip
    3569) (.tip 9504))) (.fork (.fork (.tip 2144) (.tip 8096)) (.fork (.tip 5072) (.tip 10960))))
    (.fork (.fork (.fork (.tip 1344) (.tip 7264)) (.fork (.tip 4352) (.tip 10272))) (.fork (.fork
    (.tip 2880) (.tip 8816)) (.fork (.tip 5744) (.tip 11648))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 128) (.tip 11904)) (.tip 6032)) (.fork (.tip 3136) (.tip 9072)))
    (.fork (.fork (.tip 1632) (.tip 7552)) (.fork (.tip 4608) (.tip 10528)))) (.fork (.fork (.fork
    (.tip 864) (.tip 6768)) (.fork (.tip 3888) (.tip 9840))) (.fork (.fork (.tip 2432) (.tip 8352))
    (.fork (.tip 5328) (.tip 11216))))) (.fork (.fork (.fork (.fork (.tip 513) (.tip 6385)) (.fork
    (.tip 3488) (.tip 9424))) (.fork (.fork (.tip 2016) (.tip 8000)) (.fork (.tip 4976) (.tip
    10864)))) (.fork (.fork (.fork (.tip 1233) (.tip 7136)) (.fork (.tip 4272) (.tip 10192))) (.fork
    (.fork (.tip 2784) (.tip 8736)) (.fork (.tip 5664) (.tip 11553)))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 336) (.tip 6209)) (.fork (.tip 3312) (.tip 9248))) (.fork (.fork (.tip 1793) (.tip
    7744)) (.fork (.tip 4785) (.tip 10704)))) (.fork (.fork (.fork (.tip 1056) (.tip 6960)) (.fork
    (.tip 4081) (.tip 10016))) (.fork (.fork (.tip 2609) (.tip 8528)) (.fork (.tip 5488) (.tip
    11392))))) (.fork (.fork (.fork (.fork (.tip 688) (.tip 6560)) (.fork (.tip 3664) (.tip 9616)))
    (.fork (.fork (.tip 2256) (.tip 8177)) (.fork (.tip 5152) (.tip 11040)))) (.fork (.fork (.fork
    (.tip 1425) (.tip 7360)) (.fork (.tip 4432) (.tip 10352))) (.fork (.fork (.tip 2960) (.tip
    8897)) (.fork (.tip 5840) (.tip 11728))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 16) (.tip 11792)) (.tip 5904)) (.fork (.tip 3025) (.tip 8961))) (.fork
    (.fork (.tip 1489) (.tip 7424)) (.fork (.tip 4497) (.tip 10416)))) (.fork (.fork (.fork (.tip
    753) (.tip 6640)) (.fork (.tip 3729) (.tip 9712))) (.fork (.fork (.tip 2320) (.tip 8240)) (.fork
    (.tip 5216) (.tip 11104))))) (.fork (.fork (.fork (.fork (.tip 400) (.tip 6273)) (.fork (.tip
    3376) (.tip 9312))) (.fork (.fork (.tip 1888) (.tip 7840)) (.fork (.tip 4864) (.tip 10768))))
    (.fork (.fork (.fork (.tip 1136) (.tip 7009)) (.fork (.tip 4160) (.tip 10080))) (.fork (.fork
    (.tip 2673) (.tip 8593)) (.fork (.tip 5552) (.tip 11456)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 192) (.tip 11968)) (.tip 6112)) (.fork (.tip 3200) (.tip 9136))) (.fork (.fork
    (.tip 1696) (.tip 7632)) (.fork (.tip 4688) (.tip 10592)))) (.fork (.fork (.fork (.tip 945)
    (.tip 6848)) (.fork (.tip 3953) (.tip 9904))) (.fork (.fork (.tip 2496) (.tip 8416)) (.fork
    (.tip 5392) (.tip 11265))))) (.fork (.fork (.fork (.fork (.tip 577) (.tip 6449)) (.fork (.tip
    3552) (.tip 9473))) (.fork (.fork (.tip 2112) (.tip 8064)) (.fork (.tip 5041) (.tip 10928))))
    (.fork (.fork (.fork (.tip 1312) (.tip 7232)) (.fork (.tip 4336) (.tip 10256))) (.fork (.fork
    (.tip 2864) (.tip 8800)) (.fork (.tip 5728) (.tip 11617))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 97) (.tip 11873)) (.tip 6000)) (.fork (.tip 3120) (.tip 9056)))
    (.fork (.fork (.tip 1616) (.tip 7520)) (.fork (.tip 4592) (.tip 10497)))) (.fork (.fork (.fork
    (.tip 833) (.tip 6752)) (.fork (.tip 3856) (.tip 9808))) (.fork (.fork (.tip 2416) (.tip 8321))
    (.fork (.tip 5297) (.tip 11184))))) (.fork (.fork (.fork (.fork (.tip 497) (.tip 6368)) (.fork
    (.tip 3456) (.tip 9392))) (.fork (.fork (.tip 1984) (.tip 7968)) (.fork (.tip 4960) (.tip
    10848)))) (.fork (.fork (.fork (.tip 1216) (.tip 7104)) (.fork (.tip 4241) (.tip 10161))) (.fork
    (.fork (.tip 2768) (.tip 8705)) (.fork (.tip 5648) (.tip 11536)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 304) (.tip 12048)) (.tip 6192)) (.fork (.tip 3281) (.tip 9232))) (.fork
    (.fork (.tip 1777) (.tip 7712)) (.fork (.tip 4768) (.tip 10672)))) (.fork (.fork (.fork (.tip
    1040) (.tip 6929)) (.fork (.tip 4064) (.tip 10000))) (.fork (.fork (.tip 2592) (.tip 8497))
    (.fork (.tip 5472) (.tip 11361))))) (.fork (.fork (.fork (.fork (.tip 672) (.tip 6544)) (.fork
    (.tip 3633) (.tip 9584))) (.fork (.fork (.tip 2225) (.tip 8160)) (.fork (.tip 5121) (.tip
    11024)))) (.fork (.fork (.fork (.tip 1408) (.tip 7329)) (.fork (.tip 4416) (.tip 10336))) (.fork
    (.fork (.tip 2944) (.tip 8880)) (.fork (.tip 5808) (.tip 11712)))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip 11840)) (.tip 5937)) (.fork (.tip 3072) (.tip
    9008))) (.fork (.fork (.tip 1552) (.tip 7472)) (.fork (.tip 4544) (.tip 10464)))) (.fork (.fork
    (.fork (.tip 800) (.tip 6704)) (.fork (.tip 3792) (.tip 9760))) (.fork (.fork (.tip 2368) (.tip
    8288)) (.fork (.tip 5264) (.tip 11137))))) (.fork (.fork (.fork (.fork (.tip 448) (.tip 6320))
    (.fork (.tip 3408) (.tip 9360))) (.fork (.fork (.tip 1936) (.tip 7904)) (.fork (.tip 4912) (.tip
    10800)))) (.fork (.fork (.fork (.tip 1169) (.tip 7056)) (.fork (.tip 4208) (.tip 10113))) (.fork
    (.fork (.tip 2720) (.tip 8656)) (.fork (.tip 5600) (.tip 11489)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 240) (.tip 12001)) (.tip 6160)) (.fork (.tip 3248) (.tip 9184))) (.fork
    (.fork (.tip 1729) (.tip 7665)) (.fork (.tip 4721) (.tip 10625)))) (.fork (.fork (.fork (.tip
    992) (.tip 6881)) (.fork (.tip 4000) (.tip 9952))) (.fork (.fork (.tip 2545) (.tip 8464)) (.fork
    (.tip 5424) (.tip 11328))))) (.fork (.fork (.fork (.fork (.tip 624) (.tip 6496)) (.fork (.tip
    3600) (.tip 9521))) (.fork (.fork (.tip 2176) (.tip 8112)) (.fork (.tip 5088) (.tip 10976))))
    (.fork (.fork (.fork (.tip 1361) (.tip 7296)) (.fork (.tip 4369) (.tip 10288))) (.fork (.fork
    (.tip 2897) (.tip 8833)) (.fork (.tip 5776) (.tip 11665))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 144) (.tip 11920)) (.tip 6064)) (.fork (.tip 3152) (.tip 9089)))
    (.fork (.fork (.tip 1649) (.tip 7584)) (.fork (.tip 4625) (.tip 10544)))) (.fork (.fork (.fork
    (.tip 896) (.tip 6800)) (.fork (.tip 3904) (.tip 9857))) (.fork (.fork (.tip 2448) (.tip 8368))
    (.fork (.tip 5344) (.tip 11232))))) (.fork (.fork (.fork (.fork (.tip 544) (.tip 6401)) (.fork
    (.tip 3505) (.tip 9440))) (.fork (.fork (.tip 2048) (.tip 8017)) (.fork (.tip 4993) (.tip
    10881)))) (.fork (.fork (.fork (.tip 1264) (.tip 7168)) (.fork (.tip 4288) (.tip 10208))) (.fork
    (.fork (.tip 2816) (.tip 8752)) (.fork (.tip 5680) (.tip 11584)))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 352) (.tip 6240)) (.fork (.tip 3328) (.tip 9264))) (.fork (.fork (.tip 1824) (.tip
    7776)) (.fork (.tip 4816) (.tip 10720)))) (.fork (.fork (.fork (.tip 1073) (.tip 6976)) (.fork
    (.tip 4112) (.tip 10032))) (.fork (.fork (.tip 2640) (.tip 8544)) (.fork (.tip 5520) (.tip
    11408))))) (.fork (.fork (.fork (.fork (.tip 705) (.tip 6577)) (.fork (.tip 3680) (.tip 9648)))
    (.fork (.fork (.tip 2273) (.tip 8208)) (.fork (.tip 5169) (.tip 11056)))) (.fork (.fork (.fork
    (.tip 1456) (.tip 7377)) (.fork (.tip 4464) (.tip 10369))) (.fork (.fork (.tip 2992) (.tip
    8928)) (.fork (.tip 5856) (.tip 11760)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 1) (.tip 11777)) (.tip 5888)) (.fork (.tip 3024) (.tip 8960))) (.fork
    (.fork (.tip 1488) (.tip 7409)) (.fork (.tip 4496) (.tip 10401)))) (.fork (.fork (.fork (.tip
    752) (.tip 6624)) (.fork (.tip 3728) (.tip 9696))) (.fork (.fork (.tip 2305) (.tip 8225)) (.fork
    (.tip 5200) (.tip 11088))))) (.fork (.fork (.fork (.fork (.tip 384) (.tip 6272)) (.fork (.tip
    3360) (.tip 9296))) (.fork (.fork (.tip 1872) (.tip 7824)) (.fork (.tip 4848) (.tip 10752))))
    (.fork (.fork (.fork (.tip 1120) (.tip 7008)) (.fork (.tip 4145) (.tip 10064))) (.fork (.fork
    (.tip 2672) (.tip 8592)) (.fork (.tip 5537) (.tip 11440)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 177) (.tip 11952)) (.tip 6097)) (.fork (.tip 3185) (.tip 9121))) (.fork (.fork
    (.tip 1680) (.tip 7616)) (.fork (.tip 4672) (.tip 10576)))) (.fork (.fork (.fork (.tip 944)
    (.tip 6832)) (.fork (.tip 3952) (.tip 9889))) (.fork (.fork (.tip 2481) (.tip 8400)) (.fork
    (.tip 5376) (.tip 11264))))) (.fork (.fork (.fork (.fork (.tip 576) (.tip 6448)) (.fork (.tip
    3537) (.tip 9472))) (.fork (.fork (.tip 2096) (.tip 8049)) (.fork (.tip 5040) (.tip 10913))))
    (.fork (.fork (.fork (.tip 1296) (.tip 7216)) (.fork (.tip 4320) (.tip 10240))) (.fork (.fork
    (.tip 2848) (.tip 8784)) (.fork (.tip 5713) (.tip 11616))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 96) (.tip 11872)) (.tip 5984)) (.fork (.tip 3104) (.tip 9041)))
    (.fork (.fork (.tip 1600) (.tip 7505)) (.fork (.tip 4576) (.tip 10496)))) (.fork (.fork (.fork
    (.tip 832) (.tip 6736)) (.fork (.tip 3840) (.tip 9792))) (.fork (.fork (.tip 2400) (.tip 8320))
    (.fork (.tip 5296) (.tip 11169))))) (.fork (.fork (.fork (.fork (.tip 496) (.tip 6353)) (.fork
    (.tip 3441) (.tip 9377))) (.fork (.fork (.tip 1968) (.tip 7952)) (.fork (.tip 4944) (.tip
    10832)))) (.fork (.fork (.fork (.tip 1201) (.tip 7088)) (.fork (.tip 4240) (.tip 10160))) (.fork
    (.fork (.tip 2752) (.tip 8704)) (.fork (.tip 5632) (.tip 11521)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 288) (.tip 12033)) (.tip 6177)) (.fork (.tip 3280) (.tip 9216))) (.fork
    (.fork (.tip 1776) (.tip 7697)) (.fork (.tip 4753) (.tip 10657)))) (.fork (.fork (.fork (.tip
    1024) (.tip 6928)) (.fork (.tip 4048) (.tip 9984))) (.fork (.fork (.tip 2577) (.tip 8496))
    (.fork (.tip 5457) (.tip 11360))))) (.fork (.fork (.fork (.fork (.tip 656) (.tip 6528)) (.fork
    (.tip 3632) (.tip 9568))) (.fork (.fork (.tip 2224) (.tip 8144)) (.fork (.tip 5120) (.tip
    11008)))) (.fork (.fork (.fork (.tip 1393) (.tip 7328)) (.fork (.tip 4400) (.tip 10321))) (.fork
    (.fork (.tip 2929) (.tip 8865)) (.fork (.tip 5793) (.tip 11697)))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip 11825)) (.tip 5936)) (.fork (.tip 3056) (.tip
    8993))) (.fork (.fork (.tip 1536) (.tip 7456)) (.fork (.tip 4528) (.tip 10448)))) (.fork (.fork
    (.fork (.tip 785) (.tip 6688)) (.fork (.tip 3776) (.tip 9745))) (.fork (.fork (.tip 2352) (.tip
    8273)) (.fork (.tip 5248) (.tip 11136))))) (.fork (.fork (.fork (.fork (.tip 432) (.tip 6305))
    (.fork (.tip 3393) (.tip 9344))) (.fork (.fork (.tip 1920) (.tip 7888)) (.fork (.tip 4896) (.tip
    10785)))) (.fork (.fork (.fork (.tip 1168) (.tip 7041)) (.fork (.tip 4192) (.tip 10112))) (.fork
    (.fork (.tip 2705) (.tip 8640)) (.fork (.tip 5584) (.tip 11488)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 224) (.tip 12000)) (.tip 6144)) (.fork (.tip 3232) (.tip 9169))) (.fork
    (.fork (.tip 1728) (.tip 7664)) (.fork (.tip 4720) (.tip 10624)))) (.fork (.fork (.fork (.tip
    977) (.tip 6880)) (.fork (.tip 3985) (.tip 9936))) (.fork (.fork (.tip 2544) (.tip 8448)) (.fork
    (.tip 5409) (.tip 11312))))) (.fork (.fork (.fork (.fork (.tip 609) (.tip 6480)) (.fork (.tip
    3584) (.tip 9520))) (.fork (.fork (.tip 2160) (.tip 8097)) (.fork (.tip 5073) (.tip 10961))))
    (.fork (.fork (.fork (.tip 1360) (.tip 7280)) (.fork (.tip 4368) (.tip 10273))) (.fork (.fork
    (.tip 2896) (.tip 8832)) (.fork (.tip 5760) (.tip 11664))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 129) (.tip 11905)) (.tip 6048)) (.fork (.tip 3137) (.tip 9088)))
    (.fork (.fork (.tip 1648) (.tip 7568)) (.fork (.tip 4624) (.tip 10529)))) (.fork (.fork (.fork
    (.tip 880) (.tip 6784)) (.fork (.tip 3889) (.tip 9856))) (.fork (.fork (.tip 2433) (.tip 8353))
    (.fork (.tip 5329) (.tip 11217))))) (.fork (.fork (.fork (.fork (.tip 528) (.tip 6400)) (.fork
    (.tip 3504) (.tip 9425))) (.fork (.fork (.tip 2032) (.tip 8016)) (.fork (.tip 4992) (.tip
    10880)))) (.fork (.fork (.fork (.tip 1248) (.tip 7152)) (.fork (.tip 4273) (.tip 10193))) (.fork
    (.fork (.tip 2800) (.tip 8737)) (.fork (.tip 5665) (.tip 11568)))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 337) (.tip 6224)) (.fork (.tip 3313) (.tip 9249))) (.fork (.fork (.tip 1808) (.tip
    7760)) (.fork (.tip 4800) (.tip 10705)))) (.fork (.fork (.fork (.tip 1072) (.tip 6961)) (.fork
    (.tip 4096) (.tip 10017))) (.fork (.fork (.tip 2624) (.tip 8529)) (.fork (.tip 5504) (.tip
    11393))))) (.fork (.fork (.fork (.fork (.tip 704) (.tip 6576)) (.fork (.tip 3665) (.tip 9632)))
    (.fork (.fork (.tip 2272) (.tip 8192)) (.fork (.tip 5168) (.tip 11041)))) (.fork (.fork (.fork
    (.tip 1440) (.tip 7376)) (.fork (.tip 4448) (.tip 10368))) (.fork (.fork (.tip 2976) (.tip
    8912)) (.fork (.tip 5841) (.tip 11744))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 32) (.tip 11808)) (.tip 5905)) (.fork (.tip 3040) (.tip 8976))) (.fork
    (.fork (.tip 1504) (.tip 7440)) (.fork (.tip 4512) (.tip 10432)))) (.fork (.fork (.fork (.tip
    768) (.tip 6656)) (.fork (.tip 3744) (.tip 9728))) (.fork (.fork (.tip 2336) (.tip 8256)) (.fork
    (.tip 5232) (.tip 11120))))) (.fork (.fork (.fork (.fork (.tip 401) (.tip 6288)) (.fork (.tip
    3377) (.tip 9328))) (.fork (.fork (.tip 1904) (.tip 7856)) (.fork (.tip 4880) (.tip 10769))))
    (.fork (.fork (.fork (.tip 1137) (.tip 7024)) (.fork (.tip 4176) (.tip 10081))) (.fork (.fork
    (.tip 2688) (.tip 8608)) (.fork (.tip 5568) (.tip 11457)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 208) (.tip 11969)) (.tip 6128)) (.fork (.tip 3201) (.tip 9152))) (.fork (.fork
    (.tip 1712) (.tip 7633)) (.fork (.tip 4689) (.tip 10593)))) (.fork (.fork (.fork (.tip 960)
    (.tip 6849)) (.fork (.tip 3968) (.tip 9920))) (.fork (.fork (.tip 2512) (.tip 8417)) (.fork
    (.tip 5393) (.tip 11280))))) (.fork (.fork (.fork (.fork (.tip 592) (.tip 6464)) (.fork (.tip
    3568) (.tip 9488))) (.fork (.fork (.tip 2128) (.tip 8080)) (.fork (.tip 5056) (.tip 10944))))
    (.fork (.fork (.fork (.tip 1328) (.tip 7248)) (.fork (.tip 4337) (.tip 10257))) (.fork (.fork
    (.tip 2865) (.tip 8801)) (.fork (.tip 5729) (.tip 11632))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 112) (.tip 11888)) (.tip 6016)) (.fork (.tip 3121) (.tip 9057)))
    (.fork (.fork (.tip 1617) (.tip 7536)) (.fork (.tip 4593) (.tip 10512)))) (.fork (.fork (.fork
    (.tip 848) (.tip 6753)) (.fork (.tip 3872) (.tip 9824))) (.fork (.fork (.tip 2417) (.tip 8336))
    (.fork (.tip 5312) (.tip 11200))))) (.fork (.fork (.fork (.fork (.tip 512) (.tip 6384)) (.fork
    (.tip 3472) (.tip 9408))) (.fork (.fork (.tip 2000) (.tip 7984)) (.fork (.tip 4961) (.tip
    10849)))) (.fork (.fork (.fork (.tip 1232) (.tip 7120)) (.fork (.tip 4256) (.tip 10176))) (.fork
    (.fork (.tip 2769) (.tip 8720)) (.fork (.tip 5649) (.tip 11552)))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 320) (.tip 6208)) (.fork (.tip 3296) (.tip 9233))) (.fork (.fork (.tip 1792) (.tip
    7728)) (.fork (.tip 4784) (.tip 10688)))) (.fork (.fork (.fork (.tip 1041) (.tip 6944)) (.fork
    (.tip 4080) (.tip 10001))) (.fork (.fork (.tip 2608) (.tip 8512)) (.fork (.tip 5473) (.tip
    11376))))) (.fork (.fork (.fork (.fork (.tip 673) (.tip 6545)) (.fork (.tip 3648) (.tip 9600)))
    (.fork (.fork (.tip 2240) (.tip 8176)) (.fork (.tip 5136) (.tip 11025)))) (.fork (.fork (.fork
    (.tip 1424) (.tip 7344)) (.fork (.tip 4417) (.tip 10337))) (.fork (.fork (.tip 2945) (.tip
    8896)) (.fork (.tip 5824) (.tip 11713)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 65) (.tip 11841)) (.tip 5952)) (.fork (.tip 3088) (.tip 9024))) (.fork (.fork (.tip
    1568) (.tip 7488)) (.fork (.tip 4560) (.tip 10465)))) (.fork (.fork (.fork (.tip 801) (.tip
    6720)) (.fork (.tip 3808) (.tip 9776))) (.fork (.fork (.tip 2384) (.tip 8304)) (.fork (.tip
    5265) (.tip 11152))))) (.fork (.fork (.fork (.fork (.tip 464) (.tip 6336)) (.fork (.tip 3424)
    (.tip 9361))) (.fork (.fork (.tip 1937) (.tip 7920)) (.fork (.tip 4928) (.tip 10816)))) (.fork
    (.fork (.fork (.tip 1184) (.tip 7072)) (.fork (.tip 4209) (.tip 10128))) (.fork (.fork (.tip
    2736) (.tip 8672)) (.fork (.tip 5601) (.tip 11504)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 256) (.tip 12016)) (.tip 6161)) (.fork (.tip 3249) (.tip 9185))) (.fork (.fork
    (.tip 1744) (.tip 7680)) (.fork (.tip 4736) (.tip 10640)))) (.fork (.fork (.fork (.tip 1008)
    (.tip 6896)) (.fork (.tip 4016) (.tip 9968))) (.fork (.fork (.tip 2560) (.tip 8465)) (.fork
    (.tip 5440) (.tip 11329))))) (.fork (.fork (.fork (.fork (.tip 640) (.tip 6512)) (.fork (.tip
    3601) (.tip 9536))) (.fork (.fork (.tip 2192) (.tip 8128)) (.fork (.tip 5104) (.tip 10992))))
    (.fork (.fork (.fork (.tip 1376) (.tip 7297)) (.fork (.tip 4384) (.tip 10304))) (.fork (.fork
    (.tip 2912) (.tip 8848)) (.fork (.tip 5777) (.tip 11680))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 160) (.tip 11936)) (.tip 6080)) (.fork (.tip 3168) (.tip 9104)))
    (.fork (.fork (.tip 1664) (.tip 7600)) (.fork (.tip 4640) (.tip 10560)))) (.fork (.fork (.fork
    (.tip 912) (.tip 6816)) (.fork (.tip 3920) (.tip 9872))) (.fork (.fork (.tip 2464) (.tip 8384))
    (.fork (.tip 5345) (.tip 11233))))) (.fork (.fork (.fork (.fork (.tip 545) (.tip 6416)) (.fork
    (.tip 3520) (.tip 9441))) (.fork (.fork (.tip 2064) (.tip 8032)) (.fork (.tip 5008) (.tip
    10896)))) (.fork (.fork (.fork (.tip 1265) (.tip 7184)) (.fork (.tip 4304) (.tip 10209))) (.fork
    (.fork (.tip 2832) (.tip 8768)) (.fork (.tip 5696) (.tip 11600)))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 368) (.tip 6241)) (.fork (.tip 3329) (.tip 9280))) (.fork (.fork (.tip 1840) (.tip
    7792)) (.fork (.tip 4817) (.tip 10736)))) (.fork (.fork (.fork (.tip 1088) (.tip 6977)) (.fork
    (.tip 4128) (.tip 10048))) (.fork (.fork (.tip 2641) (.tip 8560)) (.fork (.tip 5521) (.tip
    11424))))) (.fork (.fork (.fork (.fork (.tip 720) (.tip 6592)) (.fork (.tip 3696) (.tip 9664)))
    (.fork (.fork (.tip 2288) (.tip 8209)) (.fork (.tip 5184) (.tip 11072)))) (.fork (.fork (.fork
    (.tip 1457) (.tip 7392)) (.fork (.tip 4465) (.tip 10384))) (.fork (.fork (.tip 2993) (.tip
    8929)) (.fork (.tip 5872) (.tip 11761))))))))))) σ)
  numSlots := 1051
  kept := Store.get step35Kept
  numPivots := 415
  pivot := Store.get step35Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 1) (.tip 193)) (.tip 305)) (.fork (.tip 460) (.tip 217))) (.fork (.fork
    (.tip 133) (.tip 1090)) (.fork (.tip 258) (.tip 1048)))) (.fork (.fork (.fork (.tip 48) (.tip
    446)) (.fork (.tip 204) (.tip 1213))) (.fork (.fork (.tip 154) (.tip 502)) (.fork (.tip 647)
    (.tip 630))))) (.fork (.fork (.fork (.fork (.tip 92) (.tip 674)) (.fork (.tip 854) (.tip 731)))
    (.fork (.fork (.tip 1153) (.tip 435)) (.fork (.tip 291) (.tip 1190)))) (.fork (.fork (.fork
    (.tip 797) (.tip 437)) (.fork (.tip 1120) (.tip 564))) (.fork (.fork (.tip 334) (.tip 430))
    (.fork (.tip 463) (.tip 642)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 88) (.tip
    657)) (.tip 283)) (.fork (.tip 823) (.tip 883))) (.fork (.fork (.tip 791) (.tip 422)) (.fork
    (.tip 236) (.tip 606)))) (.fork (.fork (.fork (.tip 62) (.tip 248)) (.fork (.tip 1063) (.tip
    265))) (.fork (.fork (.tip 166) (.tip 474)) (.fork (.tip 5) (.tip 293))))) (.fork (.fork (.fork
    (.fork (.tip 425) (.tip 360)) (.fork (.tip 553) (.tip 728))) (.fork (.fork (.tip 337) (.tip
    1096)) (.fork (.tip 1129) (.tip 22)))) (.fork (.fork (.fork (.tip 69) (.tip 968)) (.fork (.tip
    1238) (.tip 908))) (.fork (.fork (.tip 548) (.tip 275)) (.fork (.tip 382) (.tip 635)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 59) (.tip 110)) (.tip 290)) (.fork (.tip
    449) (.tip 838))) (.fork (.fork (.tip 520) (.tip 835)) (.fork (.tip 371) (.tip 671)))) (.fork
    (.fork (.fork (.tip 40) (.tip 857)) (.fork (.tip 216) (.tip 1202))) (.fork (.fork (.tip 1226)
    (.tip 1106)) (.fork (.tip 904) (.tip 679))))) (.fork (.fork (.fork (.fork (.tip 440) (.tip
    1195)) (.fork (.tip 910) (.tip 439))) (.fork (.fork (.tip 443) (.tip 1009)) (.fork (.tip 294)
    (.tip 1232)))) (.fork (.fork (.fork (.tip 63) (.tip 98)) (.fork (.tip 598) (.tip 856))) (.fork
    (.fork (.tip 800) (.tip 107)) (.fork (.tip 544) (.tip 970)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 74) (.tip 16)) (.tip 601)) (.fork (.tip 644) (.tip 350))) (.fork (.fork
    (.tip 769) (.tip 426)) (.fork (.tip 282) (.tip 1033)))) (.fork (.fork (.fork (.tip 467) (.tip
    263)) (.fork (.tip 234) (.tip 860))) (.fork (.fork (.tip 79) (.tip 1051)) (.fork (.tip 688)
    (.tip 1070))))) (.fork (.fork (.fork (.fork (.tip 1235) (.tip 893)) (.fork (.tip 637) (.tip
    977))) (.fork (.fork (.tip 1126) (.tip 456)) (.fork (.tip 1085) (.tip 881)))) (.fork (.fork
    (.fork (.tip 295) (.tip 86)) (.fork (.tip 1100) (.tip 472))) (.fork (.fork (.tip 171) (.tip
    498)) (.fork (.tip 394) (.tip 654)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 3) (.tip 109)) (.tip 330)) (.fork (.tip 461) (.tip 1015))) (.fork (.fork (.tip 87)
    (.tip 1118)) (.fork (.tip 707) (.tip 591)))) (.fork (.fork (.fork (.tip 289) (.tip 937)) (.fork
    (.tip 632) (.tip 540))) (.fork (.fork (.tip 50) (.tip 814)) (.fork (.tip 365) (.tip 1205)))))
    (.fork (.fork (.fork (.fork (.tip 24) (.tip 1093)) (.fork (.tip 1240) (.tip 494))) (.fork (.fork
    (.tip 713) (.tip 1016)) (.fork (.tip 869) (.tip 621)))) (.fork (.fork (.fork (.tip 659) (.tip
    757)) (.fork (.tip 1061) (.tip 749))) (.fork (.fork (.tip 691) (.tip 641)) (.fork (.tip 1001)
    (.tip 542)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 53) (.tip 32)) (.tip 296))
    (.fork (.tip 824) (.tip 886))) (.fork (.fork (.tip 1178) (.tip 406)) (.fork (.tip 568) (.tip
    851)))) (.fork (.fork (.fork (.tip 565) (.tip 259)) (.fork (.tip 228) (.tip 596))) (.fork (.fork
    (.tip 144) (.tip 1201)) (.fork (.tip 100) (.tip 633))))) (.fork (.fork (.fork (.fork (.tip 358)
    (.tip 530)) (.fork (.tip 1004) (.tip 1162))) (.fork (.fork (.tip 721) (.tip 268)) (.fork (.tip
    297) (.tip 694)))) (.fork (.fork (.fork (.tip 232) (.tip 955)) (.fork (.tip 246) (.tip 579)))
    (.fork (.fork (.tip 165) (.tip 278)) (.fork (.tip 383) (.tip 479))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 49) (.tip 10)) (.tip 122)) (.fork (.tip 130) (.tip 1241)))
    (.fork (.fork (.tip 208) (.tip 322)) (.fork (.tip 264) (.tip 1039)))) (.fork (.fork (.fork (.tip
    127) (.tip 725)) (.fork (.tip 805) (.tip 1189))) (.fork (.fork (.tip 135) (.tip 471)) (.fork
    (.tip 303) (.tip 292))))) (.fork (.fork (.fork (.fork (.tip 36) (.tip 1196)) (.fork (.tip 189)
    (.tip 528))) (.fork (.fork (.tip 111) (.tip 1108)) (.fork (.tip 527) (.tip 617)))) (.fork (.fork
    (.fork (.tip 1157) (.tip 352)) (.fork (.tip 808) (.tip 573))) (.fork (.fork (.tip 162) (.tip
    301)) (.fork (.tip 321) (.tip 1010)))))) (.fork (.fork (.fork (.fork (.fork (.tip 1225) (.tip
    348)) (.fork (.tip 853) (.tip 730))) (.fork (.fork (.tip 1172) (.tip 1000)) (.fork (.tip 71)
    (.tip 615)))) (.fork (.fork (.fork (.tip 958) (.tip 355)) (.fork (.tip 455) (.tip 561))) (.fork
    (.fork (.tip 629) (.tip 709)) (.fork (.tip 689) (.tip 751))))) (.fork (.fork (.fork (.fork (.tip
    626) (.tip 366)) (.fork (.tip 1165) (.tip 515))) (.fork (.fork (.tip 485) (.tip 218)) (.fork
    (.tip 646) (.tip 328)))) (.fork (.fork (.fork (.tip 482) (.tip 399)) (.fork (.tip 892) (.tip
    473))) (.fork (.fork (.tip 998) (.tip 140)) (.fork (.tip 327) (.tip 590))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 37) (.tip 389)) (.tip 190)) (.fork (.tip
    839) (.tip 507))) (.fork (.fork (.tip 572) (.tip 405)) (.fork (.tip 782) (.tip 1049)))) (.fork
    (.fork (.fork (.tip 191) (.tip 614)) (.fork (.tip 965) (.tip 799))) (.fork (.fork (.tip 155)
    (.tip 661)) (.fork (.tip 364) (.tip 1204))))) (.fork (.fork (.fork (.fork (.tip 67) (.tip 354))
    (.fork (.tip 901) (.tip 505))) (.fork (.fork (.tip 712) (.tip 438)) (.fork (.tip 868) (.tip
    618)))) (.fork (.fork (.fork (.tip 676) (.tip 128)) (.fork (.tip 240) (.tip 567))) (.fork (.fork
    (.tip 989) (.tip 431)) (.fork (.tip 464) (.tip 541)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 47) (.tip 31)) (.tip 345)) (.fork (.tip 397) (.tip 880))) (.fork (.fork (.tip 496)
    (.tip 420)) (.fork (.tip 273) (.tip 850)))) (.fork (.fork (.fork (.tip 41) (.tip 262)) (.fork
    (.tip 1091) (.tip 266))) (.fork (.fork (.tip 141) (.tip 841)) (.fork (.tip 415) (.tip 563)))))
    (.fork (.fork (.fork (.fork (.tip 131) (.tip 944)) (.fork (.tip 1006) (.tip 531))) (.fork (.fork
    (.tip 120) (.tip 313)) (.fork (.tip 1130) (.tip 23)))) (.fork (.fork (.fork (.tip 72) (.tip
    393)) (.fork (.tip 961) (.tip 700))) (.fork (.fork (.tip 115) (.tip 277)) (.fork (.tip 324)
    (.tip 833))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 866)) (.tip
    254)) (.fork (.tip 286) (.tip 516))) (.fork (.fork (.tip 244) (.tip 414)) (.fork (.tip 235)
    (.tip 597)))) (.fork (.fork (.fork (.tip 57) (.tip 724)) (.fork (.tip 222) (.tip 1121))) (.fork
    (.fork (.tip 157) (.tip 980)) (.fork (.tip 905) (.tip 221))))) (.fork (.fork (.fork (.fork (.tip
    500) (.tip 934)) (.fork (.tip 186) (.tip 499))) (.fork (.fork (.tip 108) (.tip 447)) (.fork
    (.tip 526) (.tip 616)))) (.fork (.fork (.fork (.tip 1156) (.tip 733)) (.fork (.tip 599) (.tip
    863))) (.fork (.fork (.tip 1057) (.tip 492)) (.fork (.tip 412) (.tip 971)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 94) (.tip 17)) (.tip 602)) (.fork (.tip 890) (.tip 517)))
    (.fork (.fork (.tip 770) (.tip 429)) (.fork (.tip 285) (.tip 1034)))) (.fork (.fork (.fork (.tip
    514) (.tip 260)) (.fork (.tip 454) (.tip 748))) (.fork (.fork (.tip 150) (.tip 1052)) (.fork
    (.tip 309) (.tip 639))))) (.fork (.fork (.fork (.fork (.tip 625) (.tip 445)) (.fork (.tip 638)
    (.tip 794))) (.fork (.fork (.tip 1127) (.tip 459)) (.fork (.tip 605) (.tip 627)))) (.fork (.fork
    (.fork (.tip 481) (.tip 396)) (.fork (.tip 754) (.tip 582))) (.fork (.fork (.tip 997) (.tip 68))
    (.fork (.tip 668) (.tip 589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 58) (.tip 82)) (.tip 95)) (.fork (.tip 523) (.tip 513))) (.fork (.fork (.tip 538) (.tip
    1181)) (.fork (.tip 370) (.tip 670)))) (.fork (.fork (.fork (.tip 61) (.tip 677)) (.fork (.tip
    1012) (.tip 543))) (.fork (.fork (.tip 247) (.tip 1105)) (.fork (.tip 697) (.tip 506))))) (.fork
    (.fork (.fork (.fork (.tip 30) (.tip 1207)) (.fork (.tip 902) (.tip 220))) (.fork (.fork (.tip
    811) (.tip 444)) (.fork (.tip 551) (.tip 1103)))) (.fork (.fork (.fork (.tip 740) (.tip 758))
    (.fork (.tip 1180) (.tip 570))) (.fork (.fork (.tip 159) (.tip 284)) (.fork (.tip 928) (.tip
    648)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 89) (.tip 660)) (.tip 1114)) (.fork
    (.tip 991) (.tip 349))) (.fork (.fork (.tip 497) (.tip 407)) (.fork (.tip 569) (.tip 1154))))
    (.fork (.fork (.fork (.tip 60) (.tip 381)) (.fork (.tip 231) (.tip 1237))) (.fork (.fork (.tip
    224) (.tip 483)) (.fork (.tip 416) (.tip 925))))) (.fork (.fork (.fork (.fork (.tip 359) (.tip
    755)) (.fork (.tip 201) (.tip 1163))) (.fork (.fork (.tip 706) (.tip 427)) (.fork (.tip 604)
    (.tip 624)))) (.fork (.fork (.fork (.tip 233) (.tip 85)) (.fork (.tip 809) (.tip 701))) (.fork
    (.fork (.tip 1208) (.tip 269)) (.fork (.tip 667) (.tip 761))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 91) (.tip 11)) (.tip 169)) (.fork (.tip 325) (.tip 1073))) (.fork
    (.fork (.tip 209) (.tip 790)) (.fork (.tip 686) (.tip 603)))) (.fork (.fork (.fork (.tip 391)
    (.tip 1141)) (.fork (.tip 225) (.tip 335))) (.fork (.fork (.tip 158) (.tip 815)) (.fork (.tip 4)
    (.tip 562))))) (.fork (.fork (.fork (.fork (.tip 424) (.tip 935)) (.fork (.tip 938) (.tip 727)))
    (.fork (.fork (.tip 114) (.tip 1055)) (.fork (.tip 524) (.tip 1109)))) (.fork (.fork (.fork
    (.tip 66) (.tip 390)) (.fork (.tip 715) (.tip 907))) (.fork (.fork (.tip 547) (.tip 302)) (.fork
    (.tip 413) (.tip 832)))))) (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 673)) (.fork (.tip
    183) (.tip 518))) (.fork (.fork (.tip 842) (.tip 432)) (.fork (.tip 829) (.tip 1027)))) (.fork
    (.fork (.fork (.tip 959) (.tip 436)) (.fork (.tip 452) (.tip 1151))) (.fork (.fork (.tip 156)
    (.tip 486)) (.fork (.tip 312) (.tip 752))))) (.fork (.fork (.fork (.fork (.tip 45) (.tip 428))
    (.fork (.tip 1094) (.tip 964))) (.fork (.fork (.tip 2) (.tip 385)) (.fork (.tip 1244) (.tip
    329)))) (.fork (.fork (.fork (.tip 81) (.tip 1013)) (.fork (.tip 1021) (.tip 585))) (.fork
    (.fork (.tip 844) (.tip 145)) (.fork (.tip 304) (.tip 559)))))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 134)) (.tip 376)) (.fork (.tip 556)
    (.tip 124))) (.fork (.fork (.tip 388) (.tip 1193)) (.fork (.tip 196) (.tip 588)))) (.fork (.fork
    (.fork (.tip 253) (.tip 369)) (.fork (.tip 207) (.tip 916))) (.fork (.fork (.tip 129) (.tip
    465)) (.fork (.tip 281) (.tip 743))))) (.fork (.fork (.fork (.fork (.tip 118) (.tip 586)) (.fork
    (.tip 649) (.tip 491))) (.fork (.fork (.tip 99) (.tip 628)) (.fork (.tip 830) (.tip 1198))))
    (.fork (.fork (.fork (.tip 922) (.tip 241)) (.fork (.tip 1169) (.tip 739))) (.fork (.fork (.tip
    985) (.tip 640)) (.fork (.tip 206) (.tip 188)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 38) (.tip 26)) (.tip 299)) (.fork (.tip 821) (.tip 519))) (.fork (.fork (.tip 950) (.tip
    417)) (.fork (.tip 270) (.tip 609)))) (.fork (.fork (.fork (.tip 151) (.tip 512)) (.fork (.tip
    1069) (.tip 555))) (.fork (.fork (.tip 56) (.tip 947)) (.fork (.tip 306) (.tip 7))))) (.fork
    (.fork (.fork (.fork (.tip 643) (.tip 1159)) (.fork (.tip 848) (.tip 403))) (.fork (.fork (.tip
    1097) (.tip 983)) (.fork (.tip 1147) (.tip 509)))) (.fork (.fork (.fork (.tip 1228) (.tip 566))
    (.fork (.tip 776) (.tip 576))) (.fork (.fork (.tip 142) (.tip 310)) (.fork (.tip 458) (.tip
    508))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 34) (.tip 184)) (.tip 336))
    (.fork (.tip 97) (.tip 845))) (.fork (.fork (.tip 64) (.tip 1124)) (.fork (.tip 664) (.tip
    487)))) (.fork (.fork (.fork (.tip 274) (.tip 920)) (.fork (.tip 219) (.tip 546))) (.fork (.fork
    (.tip 132) (.tip 468)) (.fork (.tip 1036) (.tip 353))))) (.fork (.fork (.fork (.fork (.tip 781)
    (.tip 434)) (.fork (.tip 1145) (.tip 522))) (.fork (.fork (.tip 812) (.tip 763)) (.fork (.tip
    179) (.tip 974)))) (.fork (.fork (.fork (.tip 1136) (.tip 287)) (.fork (.tip 817) (.tip 919)))
    (.fork (.fork (.tip 1222) (.tip 373)) (.fork (.tip 343) (.tip 651)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 229) (.tip 83)) (.tip 734)) (.fork (.tip 820) (.tip 136))) (.fork
    (.fork (.tip 655) (.tip 251)) (.fork (.tip 539) (.tip 612)))) (.fork (.fork (.fork (.tip 173)
    (.tip 448)) (.fork (.tip 1060) (.tip 242))) (.fork (.fork (.tip 161) (.tip 682)) (.fork (.tip
    1115) (.tip 766))))) (.fork (.fork (.fork (.fork (.tip 932) (.tip 346)) (.fork (.tip 631) (.tip
    534))) (.fork (.fork (.tip 484) (.tip 149)) (.fork (.tip 1243) (.tip 865)))) (.fork (.fork
    (.fork (.tip 170) (.tip 181)) (.fork (.tip 1067) (.tip 1046))) (.fork (.fork (.tip 1019) (.tip
    119)) (.fork (.tip 653) (.tip 719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 52) (.tip 521)) (.tip 316)) (.fork (.tip 557) (.tip 510))) (.fork (.fork (.tip 90)
    (.tip 411)) (.fork (.tip 197) (.tip 760)))) (.fork (.fork (.fork (.tip 317) (.tip 680)) (.fork
    (.tip 213) (.tip 1184))) (.fork (.fork (.tip 113) (.tip 662)) (.fork (.tip 607) (.tip 775)))))
    (.fork (.fork (.fork (.fork (.tip 27) (.tip 357)) (.fork (.tip 398) (.tip 1219))) (.fork (.fork
    (.tip 105) (.tip 441)) (.fork (.tip 205) (.tip 1028)))) (.fork (.fork (.fork (.tip 1186) (.tip
    387)) (.fork (.tip 1210) (.tip 940))) (.fork (.fork (.tip 764) (.tip 146)) (.fork (.tip 1079)
    (.tip 1138)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 43)) (.tip 418))
    (.fork (.tip 180) (.tip 1187))) (.fork (.fork (.tip 93) (.tip 423)) (.fork (.tip 276) (.tip
    211)))) (.fork (.fork (.fork (.tip 332) (.tip 103)) (.fork (.tip 1133) (.tip 692))) (.fork
    (.fork (.tip 160) (.tip 480)) (.fork (.tip 338) (.tip 636))))) (.fork (.fork (.fork (.fork (.tip
    42) (.tip 1160)) (.fork (.tip 198) (.tip 976))) (.fork (.fork (.tip 634) (.tip 453)) (.fork
    (.tip 1148) (.tip 545)))) (.fork (.fork (.fork (.tip 298) (.tip 1117)) (.fork (.tip 249) (.tip
    803))) (.fork (.fork (.tip 168) (.tip 226)) (.fork (.tip 952) (.tip 718))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 35) (.tip 395)) (.tip 139)) (.fork (.tip 177) (.tip
    736))) (.fork (.fork (.tip 307) (.tip 163)) (.fork (.tip 267) (.tip 600)))) (.fork (.fork (.fork
    (.tip 361) (.tip 1171)) (.fork (.tip 1175) (.tip 552))) (.fork (.fork (.tip 230) (.tip 875))
    (.fork (.tip 698) (.tip 1217))))) (.fork (.fork (.fork (.fork (.tip 39) (.tip 1087)) (.fork
    (.tip 877) (.tip 1022))) (.fork (.fork (.tip 623) (.tip 982)) (.fork (.tip 967) (.tip 1075))))
    (.fork (.fork (.fork (.tip 913) (.tip 250)) (.fork (.tip 788) (.tip 1031))) (.fork (.fork (.tip
    1058) (.tip 392)) (.fork (.tip 344) (.tip 1025)))))) (.fork (.fork (.fork (.fork (.fork (.tip
    77) (.tip 351)) (.fork (.tip 992) (.tip 137))) (.fork (.fork (.tip 656) (.tip 1054)) (.fork
    (.tip 898) (.tip 995)))) (.fork (.fork (.fork (.tip 796) (.tip 239)) (.fork (.tip 237) (.tip
    716))) (.fork (.fork (.tip 1081) (.tip 215)) (.fork (.tip 469) (.tip 926))))) (.fork (.fork
    (.fork (.fork (.tip 271) (.tip 613)) (.fork (.tip 533) (.tip 537))) (.fork (.fork (.tip 28)
    (.tip 462)) (.fork (.tip 280) (.tip 101)))) (.fork (.fork (.fork (.tip 745) (.tip 402)) (.fork
    (.tip 255) (.tip 442))) (.fork (.fork (.tip 871) (.tip 80)) (.fork (.tip 593) (.tip 703)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 46) (.tip 367)) (.tip 377))
    (.fork (.tip 174) (.tip 202))) (.fork (.fork (.tip 84) (.tip 408)) (.fork (.tip 261) (.tip
    478)))) (.fork (.fork (.fork (.tip 51) (.tip 802)) (.fork (.tip 210) (.tip 1183))) (.fork (.fork
    (.tip 112) (.tip 874)) (.fork (.tip 859) (.tip 1078))))) (.fork (.fork (.fork (.fork (.tip 116)
    (.tip 433)) (.fork (.tip 650) (.tip 580))) (.fork (.fork (.tip 102) (.tip 1223)) (.fork (.tip
    550) (.tip 1199)))) (.fork (.fork (.fork (.tip 923) (.tip 577)) (.fork (.tip 243) (.tip 476)))
    (.fork (.fork (.tip 595) (.tip 489)) (.fork (.tip 315) (.tip 645)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 73) (.tip 194)) (.tip 106)) (.fork (.tip 257) (.tip 574))) (.fork
    (.fork (.tip 784) (.tip 362)) (.fork (.tip 164) (.tip 1040)))) (.fork (.fork (.fork (.tip 374)
    (.tip 378)) (.fork (.tip 1132) (.tip 558))) (.fork (.fork (.tip 167) (.tip 477)) (.fork (.tip
    1037) (.tip 8))))) (.fork (.fork (.fork (.fork (.tip 889) (.tip 409)) (.fork (.tip 195) (.tip
    532))) (.fork (.fork (.tip 123) (.tip 70)) (.fork (.tip 475) (.tip 929)))) (.fork (.fork (.fork
    (.tip 571) (.tip 1111)) (.fork (.tip 818) (.tip 962))) (.fork (.fork (.tip 143) (.tip 495))
    (.fork (.tip 323) (.tip 14))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 76)
    (.tip 185)) (.tip 339)) (.fork (.tip 356) (.tip 584))) (.fork (.fork (.tip 65) (.tip 836))
    (.fork (.tip 665) (.tip 488)))) (.fork (.fork (.fork (.tip 331) (.tip 375)) (.fork (.tip 1174)
    (.tip 549))) (.fork (.fork (.tip 341) (.tip 773)) (.fork (.tip 379) (.tip 895))))) (.fork (.fork
    (.fork (.fork (.tip 19) (.tip 943)) (.fork (.tip 911) (.tip 525))) (.fork (.fork (.tip 554)
    (.tip 988)) (.fork (.tip 1229) (.tip 914)))) (.fork (.fork (.fork (.tip 1177) (.tip 1234))
    (.fork (.tip 787) (.tip 1030))) (.fork (.fork (.tip 308) (.tip 466)) (.fork (.tip 560) (.tip
    1024)))))) (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 610)) (.fork (.tip 175) (.tip
    887))) (.fork (.fork (.tip 96) (.tip 1231)) (.fork (.tip 288) (.tip 994)))) (.fork (.fork (.fork
    (.tip 311) (.tip 104)) (.fork (.tip 451) (.tip 578))) (.fork (.fork (.tip 153) (.tip 214))
    (.fork (.tip 320) (.tip 767))))) (.fork (.fork (.fork (.fork (.tip 1007) (.tip 347)) (.fork
    (.tip 404) (.tip 536))) (.fork (.fork (.tip 126) (.tip 493)) (.fork (.tip 779) (.tip 695))))
    (.fork (.fork (.fork (.tip 78) (.tip 182)) (.fork (.tip 252) (.tip 917))) (.fork (.fork (.tip
    410) (.tip 501)) (.fork (.tip 592) (.tip 200)))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 29) (.tip 368)) (.tip 333)) (.fork (.tip 619) (.tip 583))) (.fork (.fork
    (.tip 652) (.tip 1123)) (.fork (.tip 622) (.tip 594)))) (.fork (.fork (.fork (.tip 54) (.tip
    372)) (.fork (.tip 884) (.tip 1216))) (.fork (.fork (.tip 340) (.tip 772)) (.fork (.tip 608)
    (.tip 581))))) (.fork (.fork (.fork (.fork (.tip 33) (.tip 587)) (.fork (.tip 1144) (.tip 386)))
    (.fork (.fork (.tip 878) (.tip 401)) (.fork (.tip 178) (.tip 973)))) (.fork (.fork (.fork (.tip
    1135) (.tip 535)) (.fork (.tip 1211) (.tip 941))) (.fork (.fork (.tip 847) (.tip 125)) (.fork
    (.tip 318) (.tip 1139)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 44)) (.tip
    419)) (.fork (.tip 326) (.tip 575))) (.fork (.fork (.tip 785) (.tip 1072)) (.fork (.tip 279)
    (.tip 212)))) (.fork (.fork (.fork (.tip 793) (.tip 238)) (.fork (.tip 1003) (.tip 1150)))
    (.fork (.fork (.tip 147) (.tip 1214)) (.fork (.tip 319) (.tip 1064))))) (.fork (.fork (.fork
    (.fork (.tip 931) (.tip 363)) (.fork (.tip 1112) (.tip 529))) (.fork (.fork (.tip 685) (.tip
    148)) (.fork (.tip 778) (.tip 1084)))) (.fork (.fork (.fork (.tip 75) (.tip 314)) (.fork (.tip
    1066) (.tip 1045))) (.fork (.fork (.tip 1018) (.tip 227)) (.fork (.tip 953) (.tip 199)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 25)) (.tip 342)) (.fork (.tip
    256) (.tip 737))) (.fork (.fork (.tip 1099) (.tip 949)) (.fork (.tip 1043) (.tip 1042)))) (.fork
    (.fork (.fork (.tip 421) (.tip 511)) (.fork (.tip 806) (.tip 986))) (.fork (.fork (.tip 138)
    (.tip 946)) (.fork (.tip 380) (.tip 896))))) (.fork (.fork (.fork (.fork (.tip 20) (.tip 1088))
    (.fork (.tip 192) (.tip 722))) (.fork (.fork (.tip 117) (.tip 450)) (.fork (.tip 620) (.tip
    1076)))) (.fork (.fork (.fork (.tip 1142) (.tip 152)) (.fork (.tip 862) (.tip 956))) (.fork
    (.fork (.tip 400) (.tip 172)) (.fork (.tip 457) (.tip 13)))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 223) (.tip 1220)) (.fork (.tip 176) (.tip 490))) (.fork (.fork (.tip 683) (.tip
    245)) (.fork (.tip 899) (.tip 1102)))) (.fork (.fork (.fork (.tip 503) (.tip 384)) (.fork (.tip
    1168) (.tip 658))) (.fork (.fork (.tip 1082) (.tip 710)) (.fork (.tip 470) (.tip 187))))) (.fork
    (.fork (.fork (.fork (.tip 272) (.tip 611)) (.fork (.tip 1166) (.tip 979))) (.fork (.fork (.tip
    55) (.tip 203)) (.fork (.tip 300) (.tip 742)))) (.fork (.fork (.fork (.tip 746) (.tip 1192))
    (.fork (.tip 827) (.tip 826))) (.fork (.fork (.tip 872) (.tip 504)) (.fork (.tip 121) (.tip
    704))))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x12a3c28d22246851ce8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d1e2488518e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.tip ([0x12a3c28d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d22246851ce8a])) (.tip ([0x12a3c28d22246851ce8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d222478518e8a]))) (.tip ([0x12a3c28d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d222478518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d222478518e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2468520e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d22246851ce8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2468520e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.tip ([0x12a3c28d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2468520e8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2488518e8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x12a3c28d1e2468520e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1a2478520e8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2468520e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2468520e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d22246851ce8a])) (.tip ([0x12a3c28d22246851ce8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d22246851ce8a])) (.tip ([0x12a3c28d22246851ce8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip ([0x12a3c28d222478518e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2468520e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d222478518e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2488518e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.tip ([0x12a3c28d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d22246851ce8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2468520e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1e2488518e8a]))) (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d1e2488518e8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x12a3c28d22246851ce8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2468520e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d1e2468520e8a])) (.tip ([0x12a3c28d22246851ce8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2488518e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip ([0x12a3c28d222478518e8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2488518e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2468520e8a])) (.tip
    ([0x12a3c28d222478518e8a]))) (.tip ([0x12a3c28d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d22246851ce8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d22246851ce8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1e2488518e8a]))) (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d222478518e8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1a2478520e8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d22246851ce8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2468520e8a])) (.tip ([0x12a3c28d22246851ce8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d1e2488518e8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d222478518e8a]))) (.tip ([0x12a3c28d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2488518e8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.tip ([0x12a3c28d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x12a3c28d22246851ce8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d1e2488518e8a]))) (.tip ([0x12a3c28d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d22246851ce8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1e2488518e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d222478518e8a]))) (.tip ([0x12a3c28d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d222478518e8a]))) (.tip
    ([0x12a3c28d22246851ce8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2468520e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d222478518e8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d22246851ce8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1e2488518e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d1e2488518e8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1a2478520e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d22246851ce8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d22246851ce8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1a2478520e8a])) (.tip ([0x12a3c28d22246851ce8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d1e2488518e8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d222478518e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2488518e8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.tip ([0x12a3c28d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d1e2488518e8a]))) (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d22246851ce8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2468520e8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d22246851ce8a])) (.tip ([0x12a3c28d22246851ce8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2488518e8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip ([0x12a3c28d1e2488518e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2488518e8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d22246851ce8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1e2488518e8a]))) (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d222478518e8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d22246851ce8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1e2488518e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.tip ([0x12a3c28d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1a2478520e8a])) (.tip ([0x12a3c28d1a2478520e8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2488518e8a])) (.tip
    ([0x12a3c28d22246851ce8a]))) (.tip ([0x12a3c28d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip ([0x12a3c28d1e2488518e8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.fork (.tip ([0x12a3c28d1a2478520e8a])) (.tip
    ([0x12a3c28d222478518e8a]))) (.tip ([0x12a3c28d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d1e2488518e8a]))) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.fork (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.tip ([0x12a3c28d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x12a3c28d222478518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d1a2478520e8a]))) (.fork (.fork (.tip ([0x12a3c28d1e2468520e8a])) (.tip
    ([0x12a3c28d1e2468520e8a]))) (.tip ([0x12a3c28d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x12a3c28d1e2488518e8a])) (.tip ([0x12a3c28d1e2468520e8a]))) (.tip
    ([0x12a3c28d222478518e8a]))) (.fork (.tip ([0x12a3c28d222478518e8a])) (.tip
    ([0x12a3c28d1a2478520e8a])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10a3ca8d22246851ce8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d1e2488518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.tip ([0x10a3ca8d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d22246851ce8a])) (.tip ([0x10a3ca8d22246851ce8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d222478518e8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d222478518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d222478518e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2468520e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d22246851ce8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2468520e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.tip ([0x10a3ca8d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2468520e8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2488518e8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x10a3ca8d1e2468520e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1a2478520e8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2468520e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2468520e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d22246851ce8a])) (.tip ([0x10a3ca8d22246851ce8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d22246851ce8a])) (.tip ([0x10a3ca8d22246851ce8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip ([0x10a3ca8d222478518e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2468520e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d222478518e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2488518e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.tip ([0x10a3ca8d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d22246851ce8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2468520e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1e2488518e8a]))) (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d1e2488518e8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10a3ca8d22246851ce8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2468520e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d1e2468520e8a])) (.tip ([0x10a3ca8d22246851ce8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2488518e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip ([0x10a3ca8d222478518e8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2488518e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2468520e8a])) (.tip
    ([0x10a3ca8d222478518e8a]))) (.tip ([0x10a3ca8d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d22246851ce8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1e2488518e8a]))) (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d222478518e8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1a2478520e8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d22246851ce8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2468520e8a])) (.tip ([0x10a3ca8d22246851ce8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d1e2488518e8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d222478518e8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2488518e8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10a3ca8d22246851ce8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d1e2488518e8a]))) (.tip ([0x10a3ca8d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d22246851ce8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1e2488518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d222478518e8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d222478518e8a]))) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2468520e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d222478518e8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d22246851ce8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1e2488518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d1e2488518e8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1a2478520e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d22246851ce8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d22246851ce8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1a2478520e8a])) (.tip ([0x10a3ca8d22246851ce8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d1e2488518e8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d222478518e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2488518e8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.tip ([0x10a3ca8d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d1e2488518e8a]))) (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2468520e8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d22246851ce8a])) (.tip ([0x10a3ca8d22246851ce8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2488518e8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip ([0x10a3ca8d1e2488518e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2488518e8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2488518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1e2488518e8a]))) (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d222478518e8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d22246851ce8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1a2478520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1e2488518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.tip ([0x10a3ca8d1e2468520e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1a2478520e8a])) (.tip ([0x10a3ca8d1a2478520e8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2488518e8a])) (.tip
    ([0x10a3ca8d22246851ce8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip ([0x10a3ca8d1e2488518e8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1a2478520e8a])) (.tip
    ([0x10a3ca8d222478518e8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d1e2488518e8a]))) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.tip ([0x10a3ca8d222478518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x10a3ca8d222478518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d1a2478520e8a]))) (.fork (.fork (.tip ([0x10a3ca8d1e2468520e8a])) (.tip
    ([0x10a3ca8d1e2468520e8a]))) (.tip ([0x10a3ca8d1e2488518e8a])))) (.fork (.fork (.fork (.tip
    ([0x10a3ca8d1e2488518e8a])) (.tip ([0x10a3ca8d1e2468520e8a]))) (.tip
    ([0x10a3ca8d222478518e8a]))) (.fork (.tip ([0x10a3ca8d222478518e8a])) (.tip
    ([0x10a3ca8d1a2478520e8a]))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))))
    (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x488928e84])))) (.fork
    (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84])))
    (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84])))) (.fork (.fork (.tip ([0x4a8920e84]))
    (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x4a8920e84]))
    (.tip ([0x488928e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84])))) (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.fork (.tip ([0x488928e84])) (.tip
    ([0x488928e84])))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x488928e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x4a8920e84]))) (.tip ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork (.tip ([0x488928e84]))
    (.tip ([0x488928e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84])))) (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip
    ([0x488928e84])))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84])))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip ([0x488928e84])))) (.fork (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))))
    (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip ([0x488928e84]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.fork (.tip
    ([0x488928e84])) (.tip ([0x4a8920e84])))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84])))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x488928e84])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x488928e84])))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x488928e84])))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84]))) (.tip ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork (.tip ([0x488928e84]))
    (.tip ([0x488928e84]))) (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84])))) (.fork (.fork
    (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip ([0x488928e84])))) (.fork (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x488928e84]))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork (.tip
    ([0x488928e84])) (.tip ([0x4a8920e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x488928e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84])))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x488928e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork
    (.tip ([0x488928e84])) (.tip ([0x488928e84])))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x488928e84]))) (.tip ([0x4a8920e84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x488928e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))))
    (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84])))) (.fork
    (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x488928e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84])))
    (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84])))) (.fork (.fork (.tip ([0x4a8920e84]))
    (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84]))
    (.tip ([0x4a8920e84]))) (.tip ([0x488928e84]))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84]))) (.tip ([0x4a8920e84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))))
    (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84])))) (.fork
    (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x488928e84]))))) (.fork (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84])))
    (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84])))) (.fork (.fork (.tip ([0x4a8920e84]))
    (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84]))
    (.tip ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84])))) (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84])))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84]))) (.tip ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork (.tip ([0x488928e84]))
    (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84])))) (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x488928e84]))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x488928e84]))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84])))
    (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84])))) (.fork (.fork (.tip ([0x4a8920e84]))
    (.tip ([0x4a8920e84]))) (.tip ([0x488928e84])))) (.fork (.fork (.fork (.tip ([0x4a8920e84]))
    (.tip ([0x488928e84]))) (.tip ([0x4a8920e84]))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84]))) (.tip ([0x4a8920e84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x488928e84]))) (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))))
    (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84])))) (.fork
    (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))) (.fork
    (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.tip
    ([0x488928e84]))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x488928e84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84])))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84]))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x488928e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.fork (.tip ([0x488928e84])) (.tip
    ([0x488928e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x488928e84])))) (.fork (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84]))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x488928e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84])))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x488928e84])))) (.fork (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x488928e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.tip
    ([0x488928e84]))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x4a8920e84]))
    (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84])))) (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x488928e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84]))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x488928e84]))) (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84])))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x488928e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84]))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x488928e84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84])))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x488928e84])))) (.fork (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x488928e84]))) (.tip ([0x488928e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.fork (.tip ([0x488928e84])) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.tip
    ([0x488928e84]))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x488928e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84])))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x488928e84]))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x488928e84]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))))
    (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84])))) (.fork
    (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x488928e84]))) (.fork
    (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x488928e84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.tip
    ([0x488928e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x488928e84]))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x488928e84]))) (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84])))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x488928e84]))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x488928e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84]))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84])))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x488928e84])))) (.fork (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84]))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip
    ([0x488928e84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84])))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip ([0x488928e84])))) (.fork (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x488928e84]))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x488928e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip
    ([0x488928e84])))) (.fork (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x488928e84]))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x4a8920e84]))
    (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84])))) (.fork (.fork
    (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork
    (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x488928e84]))) (.tip ([0x488928e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x488928e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x488928e84])))) (.fork (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip
    ([0x488928e84]))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x4a8920e84])) (.tip
    ([0x4a8920e84]))) (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84])))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x488928e84]))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.fork (.tip ([0x488928e84])) (.tip
    ([0x488928e84])))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84]))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x488928e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84])))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84])))) (.fork (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip
    ([0x488928e84])))) (.fork (.fork (.tip ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x4a8920e84])))) (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip
    ([0x488928e84]))) (.fork (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84]))) (.tip
    ([0x4a8920e84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x488928e84])) (.tip
    ([0x4a8920e84]))) (.fork (.tip ([0x488928e84])) (.tip ([0x488928e84])))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x488928e84])))) (.fork (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x488928e84]))) (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x488928e84])) (.tip ([0x4a8920e84]))) (.tip ([0x4a8920e84]))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x488928e84]))) (.tip ([0x488928e84])))) (.fork (.fork (.fork (.tip
    ([0x488928e84])) (.tip ([0x488928e84]))) (.tip ([0x4a8920e84]))) (.fork (.fork (.tip
    ([0x4a8920e84])) (.tip ([0x4a8920e84]))) (.tip ([0x488928e84])))))))))) i)

/-- The stage with 36 crossings scanned. -/
noncomputable def stage36 : Stage :=
  readStage 36 221 12 [66, 70, 71, 58, 69, 62, 64, 67, 27, 65, 60, 63, 56, 61,
  42, 59, 52, 57, 46, 54, 55, 40, 53, 49, 50, 51, 21, 48, 44, 47, 14, 45, 36, 43, 38, 41, 34, 39,
  32, 37, 0, 35, 30, 33, 9, 31, 24, 28, 23, 26, 17, 25, 20, 22, 19, 3, 18, 5, 16, 12, 15, 10, 13, 6,
  11, 4, 8, 1, 2, 7] [(1, 7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5),
  (12, 14), (15, 3), (5, 17), (16, 14), (3, 19), (18, 14), (19, 21), (20, 22), (22, 14), (17, 25),
  (25, 23), (23, 27), (26, 14), (24, 28), (28, 0), (9, 31), (31, 29), (30, 32), (33, 29), (0, 34),
  (35, 29), (32, 36), (37, 29), (34, 38), (39, 27), (38, 40), (41, 29), (36, 42), (43, 29), (14,
  44), (45, 27), (44, 46), (47, 21), (21, 48), (49, 50), (51, 46), (40, 52), (53, 27), (46, 54),
  (55, 27), (52, 56), (57, 29), (42, 58), (59, 29), (56, 60), (61, 27), (60, 62), (63, 29), (27,
  65), (62, 66), (64, 67), (58, 68), (69, 29), (66, 70), (71, 29)] (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [] 0 122 [0xe819804000060260188741010008002]))
  (.tip (readGen [0x110e82] 7 131
  [0x887410142962018c740ba0400082880631d0318100020620174740ba04000743a06c0188741010050005,
  0x3a05e81]))) (.fork (.tip (readGen [] 14 144 [])) (.tip (readGen [0x110e82] 11 139
  [0x220168740cc04000c1880661d02d01000270002])))) (.fork (.fork (.tip (readGen [0x110e82]
  16 147 [0x3a08080b0740be02010573a058010002b807e0621d040504c00e00c43a080809802c0188741010058007,
  0x7e0621d040505800e00c4])) (.tip (readGen [] 12 140
  [0xd00c43a0808186740d802000a100d00c43a080813f100f03a078020001a9d0330080008c005]))) (.tip
  (readGen [] 21 154 [])))) (.fork (.fork (.fork (.tip (readGen [] 5 130
  [0x1401887410102a004c0310e820203f9d02a008001ca201b0740f00400019880661d03301000044005])) (.tip
  (readGen [0x110e82] 10 135
  [0x2d01000118e81200621d04040443a0608188741014108e81900621d04040423a0480188741010104011,
  0x40007788741410104100414a21d058006004000523a05e8188741014140e81500621d0404050880661d,
  0x4000bc880661d02d0100024a20198740cc040009101040c43a080a11c030018874101023a20150740a8,
  0x221d04f003c04010c0887410800201000302201b0740d8]))) (.fork (.tip (readGen [] 11 138
  [0x880661d0330100021c0340310e820203e9d02400c43a08080a6740a80200051880541d02a010000fc008,
  0x3a06c01887410102fc04c0310e820205680980621d040409e])) (.tip (readGen [0x110e82] 13 141
  [0x3a066020005ac40360e81b0080015d100ba3a05d020002a80740621d04040483a06c0188741010100006,
  0x1180c43a0808191100cc])))) (.fork (.fork (.tip (readGen [0x110e82] 4 129
  [0x220168040014c02601887410101ba20168740b4040003100e80c43a080802001a018874101002c005])) (.tip
  (readGen [0x110e82] 16 147 [0x4c0310e820202c1d0240080015c002]))) (.tip (readGen
  [0x110e82] 6 131
  [0x310e820204c1d02fc0c43a080a0e6740b80310e8202039c40330e81c808000de01a018874101004c007,
  0x980621d04040a48805a1d02d01000264028]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x110e82] 3 127 [0x1100cc02000713a05a01000184402d00800028003])) (.tip (readGen [] 13 142
  [0x200621d04040ae8804e1d02101000100002]))) (.fork (.tip (readGen [] 14 142
  [0x8805a1d033010003500580310e82020654403c00800324e81b00621d04040af3a06c0188741010090005])) (.tip
  (readGen [] 14 142 [0xb00621d04040ca8805a1d03301000324002])))) (.fork (.fork (.tip
  (readGen [0x110e82] 14 143
  [0x2be20198740b404000693a06c0100024c40308080409220188740b404000248805a1d0330100007c009,
  0x980621d04040d400100c43a0808192740c102010af880781d0320100])) (.tip (readGen [0x110e82] 6
  131 [0x8805a1d03301000264001]))) (.tip (readGen [0x110e82] 18 149
  [0x8805f0100868c402c0080034620150740d8040006c01080c43a080a0bc0280188741010178005])))) (.fork
  (.fork (.fork (.tip (readGen [0x110e82] 17 147
  [0x310e820282c9d02e00c43a08080b3100be3a05e82008154402f0e8168080005401d018874101006c008,
  0x23018874101021220168740cc040006b00d00c43a08080ba740bf])) (.tip (readGen [] 7 132
  [0xe8120040014a01d01887410101d0002]))) (.fork (.tip (readGen [] 17 148
  [0x1d02a00800164001])) (.tip (readGen [] 13 140
  [0x98740b402000c800a00c43a080818e0230188741010314e81820621d04050ae3a07001887410102b8007,
  0x1100ba3a063020006cc40330e819808001])))) (.fork (.fork (.tip (readGen [0x110e82] 13 141
  [0x310e82020434403d8e818c08000aa0230188741010120e81880621d04050403a07c018874101010000b,
  0x88741010322201b0740d804000b5880661d033010002d220188740c404010ae8807c1d03e010002b804c,
  0xa00c43a080819802301])) (.tip (readGen [] 15 144
  [0x88741014158e81480621d0404056880541d02a0100012a20182740c10401021880611d0308100008400b,
  0x3a05c01000671d02e008002e8e81820621d04050b03a06401887410102c220184740c204000963a05481,
  0x22017c740b604000cf]))) (.tip (readGen [0x110e82] 13 141
  [0x8874101021a201bc740d204000553a0610188741014100e81a00621d04040408805a1d033010000f800c,
  0xb0080016b100cc3a066020005a440304e8188080215d100f83a0640200057440318e8174080011402601,
  0x14018874101033004c0310e82020644403c0e81])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x110e82] 2 125
  [0x4402d008000bce81980400011100b43a05a0200003c402d00800014004])) (.tip (readGen [] 18 148
  [0x3a0480188741010344001]))) (.fork (.tip (readGen [] 11 138
  [0x2601887410102b620198740cc04000a000d00c43a080813c740a802000458807e1d039010000fc005])) (.tip
  (readGen [] 13 140 [0x440330e81c8080019801d0188741010314002])))) (.fork (.fork (.tip
  (readGen [0x110e82] 15 145 [0x8805a1d02d01000158001])) (.tip (readGen [] 7 132
  [0x8805e9d02f4100429404c0310e820204080680621d04040748806c1d03601000050004]))) (.tip (readGen
  [0x110e82] 16 147 [0x380621d040405800d00c43a080809802c0188741010088003])))) (.fork (.fork
  (.fork (.tip (readGen [] 8 134 [0x340310e820204dc402a008001e8002])) (.tip (readGen
  [0x110e82] 13 141
  [0x8807c1d03501000154e81a40621d04050403a0780188741010100e81e0040007c01a01887410100d000f,
  0x98740cc04000b4880649d035410042ba201e0740f004000ae880541d0210100022a20182740c10401055,
  0x260188741010366201b0740d804000d300d00c43a0808191100bf02010b58804a1d021010002d6201]))) (.fork
  (.tip (readGen [0x110e82] 13 141
  [0x33010002d6201987408404000ae8805e9d030c100022a20198740b40400055880619d02f410000f8005,
  0x8805a1d])) (.tip (readGen [] 15 144
  [0xe818a0621d04050563a074018874101015a2018c740c6040004a880571d02b81000084004])))) (.fork (.fork
  (.tip (readGen [] 14 142
  [0x887410101e4e81980621d04040493a07801887410100e4e81880621d04050243a0640188741010090009,
  0x3a066010006a00b00621d04040ca3a06101887410142bce81d00621d04040af3a04e01])) (.tip (readGen
  [0x110e82] 14 143 [0x500621d04040c98807e1d039010002be20168740cc0400069880781d03c01000090004])))
  (.tip (readGen [0x110e82] 8 133 [0x740d8020009b8806c1d02a010001d4002]))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [] 8 132
  [0x45c43a09a00c808000f4740c60310e820202680b00621d040403b8805a01000071d03180800034007,
  0x1d03180c43a080813710e827402302])) (.tip (readGen [] 10 138
  [0x220198740e4040008e00a00c43a08080c60080188741010148003]))) (.fork (.tip (readGen [] 17 148
  [0x880661d03f01000164001])) (.tip (readGen [] 14 142 [0x260188741010328001])))) (.fork
  (.fork (.tip (readGen [0x110e82] 4 129
  [0x2980340310e82020371d033008000c620198740b4040002d01180c43a0808020026018874101002c006,
  0x440330080])) (.tip (readGen [0x110e82] 14 143
  [0x2d010000ea20168740b40400039880609d02f81004092201d87408c04000248806c1d0360100007c00e,
  0x2010af8806a1d033010002be20198740cc04000798804e1d039010001a6201507409004000498805a1d,
  0x1a018874101035004c0310e820206680680621d04040c901300c43a0808171100c1]))) (.tip (readGen
  [0x110e82] 19 151 [0x44030808041b6201a004000da01a018874101016c003])))) (.fork (.fork (.fork
  (.tip (readGen [0x110e82] 16 145
  [0x400621d0404058887413d00f4100415c04c0310e8202013c40240e8120080003c0260188741010074009,
  0x220182740c10401066880701d0380100019a201b0740a804000653a05f8188741014160e81])) (.tip
  (readGen [0x110e82] 12 141 [0x220168740cc04000c201300c43a080814203e01887410100d4003])))
  (.fork (.tip (readGen [] 18 148 [0xe81e00621d04040d1880421d03301000178002])) (.tip
  (readGen [] 19 148 [0x887414c0130100017c001])))) (.fork (.fork (.tip (readGen
  [0x110e82] 10 135
  [0x88741010140e81e00621d04040443a05f8188741014108e81700621d04040423a078018874101010400f,
  0x680800125100b43a05a0200048807a0621d040508e8806c1d03c010001dce81860621d04050503a06c01,
  0x860443a0b800c00800181100a83a054020005e443a0a0807e080213b10e829001c020004ec40330e81,
  0x110e828c02202])) (.tip (readGen [0x110e82] 11 137
  [0x2fc10041f620190740b8040007d880661d02d0100013e201b0740a804000478804e1d039010000dc009,
  0x8806c1d02a010002fa20150740d804000ad8805a1d033010002ae20108740fc040009e880609d]))) (.tip
  (readGen [0x110e82] 11 139
  [0x880661d02d0100027004c0310e820204380680621d040405100d00c43a080808a02c01887410100fc007,
  0x3a06c010005f80980621d04040a0]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x110e82] 1 123 [0x8806601000031d03300800010002])) (.tip (readGen
  [0x110e82] 8 133
  [0x2201b0740d804000b2880541d02a0100026ce81200621d040407a8806c1d03601000134004]))) (.fork (.tip
  (readGen [] 11 138
  [0x320e8190080010e740be0310e82028299d02c00c43a08080a6740a802000438804e1d027010000fc00b,
  0x3800c43a080817e02601887410102f80580310e8202056c40390e81c80800141100c13a0608200843c4,
  0x740c10310e820285f9d])) (.tip (readGen [0x110e82] 13 143 [0x1d0188741010100001]))))
  (.fork (.fork (.tip (readGen [] 17 148 [])) (.tip (readGen [0x110e82] 14 141
  [0x2fc100409620170740b80400025887413d00f4100409221d04a002804000248805a1d02d0100005c011,
  0x310e8202064c43a09e807a080215f10e825001402000579d0360080028ce81200621d04040298805f9d,
  0x3a08081a8740900310e8202066c402fce817e0802195100b83a05c02000651d03100c43a080a192740e0,
  0x400c43a08081aa740c10310e820286a1d03800c4]))) (.tip (readGen [] 16 142
  [0x3a05f02008114402c0e81600800044021818874101407a21d04a0028040001d88741580160100006800c,
  0x9a08020b1100e03a070020002c1d02280c43a080a0af10e827e01f8200813c43a09c0070080004f100be,
  0x2081887410141940600310e8202032c40334e81])))) (.fork (.fork (.fork (.tip (readGen [] 6 130
  [0xe8198040014801a0188741010200002])) (.tip (readGen [0x110e82] 11 137
  [0x8874101421ce81700621d04040878805a1d02d0100011e201b0740f00400037880661d033010000d8009,
  0x8807e1d03f010002b620198740cc04000ab3a05f8188741014280e81100621d04040a03a05f81]))) (.fork (.tip
  (readGen [0x110e82] 11 139 [0x1100cc3a05a020004e4402a0080014c002])) (.tip (readGen
  [0x110e82] 15 143
  [0x2c010001aa21d0508042040105688741500140100015a20178740c404000268805e1d03101000070006,
  0xe81b00621d0404096880501d])))) (.fork (.fork (.tip (readGen [] 12 138
  [0x3a09c8072080206b10e821001c020001a9d033008000ce21d04f403d0401023887412800a0100008c019,
  0x3a05a0188741010224e8168040010a740a80310e820203c1d02a00c43a08080a8740b40310e820201c44,
  0x4fc03f04010a1887413800e01000284e81980621d04040958805d1d02b8100024ce81680621d040408f,
  0x8c740cc02000c43a061818874101430c0440310e820286100c00621d04040c23a05a01887410102da21d,
  0x3a066010006c1d02fc0c43a080a1a0740b80310e82020681d02fc0804318e817004001])) (.tip (readGen
  [0x110e82] 9 135
  [0x390e81380800167100d83a06c0200041c402d0e819808000f7100be020104e8805e1d02d01000138006,
  0x1100b43a066020005dc4]))) (.tip (readGen [] 6 132
  [0x500621d04040a98805a1d027010001cc002]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x110e82] 4 129 [0x3a066010005300680621d040406e01180c43a0808020026018874101002c004])) (.tip
  (readGen [0x110e82] 14 143
  [0x330e819808000f3100b43a05a0200024c402a0e81500800072740bd02010248807e1d02701000090008,
  0x680621d04040d401600c43a08081931009c3a04e0200057c4]))) (.fork (.tip (readGen [] 16 146
  [0x880781d02401000162201b0740a8040004c880421d02d01000088003])) (.tip (readGen [0x110e82] 15
  143 [0x8805d1d0318100032c001])))) (.fork (.fork (.tip (readGen [0x110e82] 18 149
  [0x4402d0e816808001a20260188741010178002])) (.tip (readGen [0x110e82] 11 137
  [0x2201b0740d804000ad8805a1d033010002ac002]))) (.tip (readGen [0x110e82] 16 145
  [0xe81c80621d04040228805a1d03301000078002])))) (.fork (.fork (.fork (.tip (readGen [] 17 146
  [0x240080017221d050403f0401059887416000801000164e817e0621d040502a3a05001887410100a8008,
  0x880781d03c01000210e818204020bb100cc3a06a020002e9d])) (.tip (readGen [0x110e82] 8 135
  [0x1a01887410101e8001]))) (.fork (.tip (readGen [] 19 150
  [0x740c20310e82028369d03400c43a08080db100e43a04e020002f9d02a0080016c004])) (.tip (readGen
  [0x110e82] 17 147
  [0x100c43a08080ba740bd0310e820282c9d02100c43a08080b3100be020102a880461d039010000a8008,
  0x2c0621d0404084880661d02d010001ae2018c740c60400068])))) (.fork (.fork (.tip (readGen
  [0x110e82] 15 145
  [0x3a0660200032440308e818408020ad100fa3a07d020002b00440621d04040218805e1d02f01000080008,
  0x3e0310e820206780780621d04040ba00f80c43a080812d100cc])) (.tip (readGen [] 16 146
  [0x4130e81a00400099100c23a06282008114403d0e81880800044740bf0201016880541d02e0100005800a,
  0x4402fce817e08020b1100b83a05c020002c1d03100c43a080a0ae740e00310e820202b9d0308080]))) (.tip
  (readGen [] 9 136 [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x110e82] 2 125 [0x1d033008000be201680400011100cc3a06602000039d03300800014004])) (.tip
  (readGen [] 14 142
  [0x22018c740ba04000d48805a1d02d01000324e81200621d04040af3a0480188741010090004]))) (.fork (.tip
  (readGen [0x110e82] 11 137
  [0x2a0e8150080015a740a80310e8202043c402d0e8168080008e740900310e820201f9d02a008000dc005, 0x44]))
  (.tip (readGen [] 13 140 [0xe8198040019801d018874101031c002])))) (.fork (.fork (.tip
  (readGen [0x110e82] 16 145
  [0x220150740d804000653a0608188741014088e81900621d04040228806c1d02a01000078004])) (.tip
  (readGen [0x110e82] 5 131 [0xd00c43a08080e402c0188741010064002]))) (.tip (readGen
  [0x110e82] 17 147 [0xe81500621d04040598805a1d033010000a8002])))) (.fork (.fork (.fork (.tip
  (readGen [] 17 148 [0x740c10201059880571d03f81000164002])) (.tip (readGen [] 16 146
  [0x880721d03901000088001]))) (.fork (.tip (readGen [0x110e82] 16 147
  [0x8806c1d02a0100015c001])) (.tip (readGen [] 12 138
  [0x1180c43a08081af100cc3a07202000631d02d00800310003])))) (.fork (.fork (.tip (readGen
  [0x110e82] 12 139
  [0x350100015220174740a204000383a05c01887410140d4e81600621d04040353a066018874101008c016,
  0x8c740ba04000893a04e01887410102200460310e8202042c40348e81bc08000f0740c102010548807e1d,
  0x3a060820084fc40340e81f0080013f100ba3a05d020004ac40318e81740800128023018874101024e201,
  0x8c740f002000c388741420108100430a21d054005004000c23a066010005b1d02a00c43a0808143100c2,
  0x220150740e404000d001300c43a08081])) (.tip (readGen [0x110e82] 13 141
  [0x88741014100e81e00621d0404040880631d03a810000fa20198740cc04000288805d1d02e81000054010,
  0x3a0660200857440320e81b0080015d100ba3a04b02000454403040804156201c0740d804000553a06301,
  0x3a0808191100ba3a05d020005bc402fce817e080216b100b83a05c020005ac402d0e81680800169100c1,
  0x980621d04040d900a00c4]))) (.tip (readGen [0x110e82] 10 135
  [0x1100cc0200077880631d02e81000118002]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 9
  134 [0xe81e0040016202c01887410101d8002])) (.tip (readGen [] 11 140
  [0x14018874101014c001]))) (.fork (.tip (readGen [0x110e82] 10 137
  [0x2d0100030220198740b4040009d8805a1d033010001f220198740b404000638806c1d02a01000148005,
  0x880661d])) (.tip (readGen [] 16 146
  [0x8874101015e201c8740e4040004c880609d0304100408a201d8740ec0400022880541d02a01000058008,
  0x220182740c10401058880641d03201000160e81780621d04050573a05001])))) (.fork (.fork (.tip
  (readGen [] 2 126 [0xd00c43a080800e01a0188741010014002])) (.tip (readGen [0x110e82]
  14 143 [0x880631d02e81000090001]))) (.tip (readGen [] 5 130
  [0x8c0621d040407f3a066010000c9d03300800044003])))) (.fork (.fork (.fork (.tip (readGen
  [0x110e82] 17 147 [0x1300c43a08081080260188741010174002])) (.tip (readGen [0x110e82] 12
  139 [0x880631d02e81000342201c87408404000c3880631d02e8100012c003]))) (.tip (readGen [] 19
  150 []))) (.fork (.fork (.tip (readGen [0x110e82] 14 143
  [0x8874101032620168740b404000af8805a1d02d0100012620168740b404000398805a1d02101000090006,
  0xd00c43a08081a803801])) (.tip (readGen [0x110e82] 12 139
  [0x304080427e201a874084040009f8805d1d03181000226201b07409004000543a07801887410100d4008,
  0x1100b43a0660200068443a08800200800185100c63a05d020005b44]))) (.tip (readGen [0x110e82] 5
  129 [0x880661d033010002a220168740cc040007f880661d02d010001c0003])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [] 1 124
  [0x3a066010001700980621d040402b01300c43a080800c0260188741010010004])) (.tip (readGen
  [0x110e82] 8 133 [0x1100a83a06c02000591d02a0080026ce81e00621d040407a8805a1d03301000134004])))
  (.fork (.tip (readGen [] 11 138
  [0x3040804146201f8740d40400051880661d03301000116201687409c04000438806c1d036010000fc00f,
  0x304e8182080210f100c83a064020004380820621d040507d01200c43a08080fa740900310e82020299d,
  0x3a07801887410102fc0580310e820205f00380621d04040ad8807e1d03f010002800040310e820204f44])) (.tip
  (readGen [0x110e82] 12 141 [0x220168740cc04000c201300c43a080806a01d018874101008c003]))))
  (.fork (.fork (.tip (readGen [] 16 146 [0x880661d02701000088001])) (.tip (readGen
  [] 13 142 [0xf80621d04040ae8806f1d03781000100002]))) (.tip (readGen [0x110e82] 16 145
  [0x8874101008a20186740bd040101e880781d02401000060e81820621d04050163a070018874101005800e,
  0x404058887411c0070100415ce817c0621d040504c3a0580188741010130e81860621d04050223a06c01,
  0x2201e07409004000da8805f1d0318100419a20160740f004000663a0668188741014160e81c00621d])))) (.fork
  (.fork (.fork (.tip (readGen [] 6 132 [0x1d036008001cc001])) (.tip (readGen
  [0x110e82] 11 137
  [0x8874101010ce81820621d040503f3a06401887410100fe20198740b4040003d880721d027010000dc016,
  0x40105388741600180100014ce81820621d04050513a064018874101014620120740f004000473a05401,
  0x3c740b8020009e3a060818874101421ce81900621d04040873a060810083e9d032008001f621d0504041,
  0xb0040017c740a802000ad8806c1d02a010002ace81820621d04050a03a0640188741010280e817e04021,
  0x8874158016010002fce81]))) (.fork (.tip (readGen [] 12 140
  [0x310e820204fc40318e818c0800110026018874101015220150740a804000358805a1d02d0100008c006,
  0x26018874101030c04c])) (.tip (readGen [0x110e82] 19 151 [0x880541d036010001b4001]))))
  (.fork (.fork (.tip (readGen [0x110e82] 5 131 [0x880661d02d0100029c001])) (.tip
  (readGen [] 10 136 [0x1d01887410101dc001]))) (.tip (readGen [0x110e82] 4 129
  [0x8805a1d02d010000c4001]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 4 128
  [0x3a05401887410102980460310e820203f440330e819808000dd100b40200010880541d02d0100002c005])) (.tip
  (readGen [0x110e82] 13 141
  [0x26010002ba201c87409c04000553a05f0188741014100e81300621d0404040880661d033010000a0008,
  0x220168740b404000d38805a1d02d010002d22017c740be04010ae8804c1d]))) (.fork (.tip (readGen
  [0x110e82] 15 145 [0x8805f1d02f8100415a201187408c040005600e80c43a08080940290188741010084004]))
  (.tip (readGen [] 15 144 [])))) (.fork (.fork (.tip (readGen [] 15 144
  [0x887410142c0e81900621d04040b0880611d03081000258e81380621d0404056880631d03181000084007,
  0x4402f8e817c080019e740b802000ce3a06081])) (.tip (readGen [0x110e82] 7 133
  [0x8805a1d03301000268001]))) (.tip (readGen [0x110e82] 15 145
  [0x8805a1d033010002c00420310e820204b4402a0e812008000ac0230188741010084004])))) (.fork (.fork
  (.fork (.tip (readGen [] 6 132 [0x340310e82020549d02a008001cc002])) (.tip (readGen
  [0x110e82] 7 133 [0x100310e8202052c40360e81b0080013401a018874101025c003]))) (.fork (.tip
  (readGen [] 18 150 [])) (.tip (readGen [] 14 142
  [0x88741010124e817e0621d04050393a05c01887410100e4e817e0621d04050243a044018874101009000c,
  0x4010c98806e1d03d01000324e81b00621d04040af3a07801887410101e4e817e0621d04050493a05c01,
  0x440270e813808001a8038018874101032a20184740c2])))) (.fork (.fork (.tip (readGen [0x110e82]
  15 145 [0x8805a1d0330100019220198740e40400056880621d02f01000080003])) (.tip (readGen []
  14 140 [0xe00c43a080a15e01801887410102be21d04a0058040002900e00c43a080a048018018874101009000a,
  0x687409c04000d53a054018874101034a21d04a005804000cd88741430108100432621d05c005004000c9, 0x2201])))
  (.tip (readGen [0x110e82] 15 145 [0x8805a1d03301000190001])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x110e82] 3 127
  [0x4402d008001c620198740cc0400030880661d033010000b0003])) (.tip (readGen [] 13 140
  [0x330e8168080010c740cc0310e820202ac40330080012221d05080410401040887416801e0100010000a,
  0x1100a83a06c02000661d02a0080032004c0310e82020639d02a00c43a080816a740c60310e820285744]))) (.fork
  (.tip (readGen [] 12 140
  [0x400c43a0808187100cc3a066020005080680621d040409f880721d0360100008c004])) (.tip (readGen
  [0x110e82] 14 141 [0x880608100865440380080032a20168740cc04000a3880781d02401000094004]))))
  (.fork (.fork (.tip (readGen [0x110e82] 15 143
  [0x8874101025a20170740b8040006a88741100040100015a20184740c204000263a0660188741010084006,
  0x22018c740ba04000cb3a06401])) (.tip (readGen [] 8 134 [0x1e818874101026c001]))) (.tip
  (readGen [0x110e82] 17 147 [0x980621d040405c8806c1d036010000a8002])))) (.fork (.fork
  (.fork (.tip (readGen [0x110e82] 14 143
  [0x2fc10042be201287409404000af880481d024010001e6201e0740f004000398805a1d02d01000090008,
  0x2c01887410103500340310e820206680200621d04040c98805f9d])) (.tip (readGen [0x110e82] 13 141
  [0x3a05c0188741014100e81300621d04040403a04e010001f00980621d0404034880541d02a010000a0012,
  0x880631d03d810002280340310e82020434402fce817e08020ab100ac3a050020002a80680621d0404048,
  0x740621d04040c88806c1d036010002d62017e740b404010ae8805c1d02a010002ba2018c740ba04000ac,
  0x740621d04040d9880691d0318100034c0640310e820206600]))) (.fork (.tip (readGen [0x110e82] 14
  143 [0x220168740b404000af8805a1d02d01000090002])) (.tip (readGen [] 15 142
  [0x887413c00b01000258e81b00621d040406a00f80c43a080a0ac0180188741010158004])))) (.fork (.fork (.tip
  (readGen [] 13 142 [0x340310e82020571d02d00800100002])) (.tip (readGen [0x110e82]
  14 143 [0x980621d04040c98805a1d03301000090002]))) (.tip (readGen [0x110e82] 9 135
  [0x220168740b404000b3880631d02e810001ec002]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [] 9 134
  [0x310e820283d9d02c00c43a08080f6740be0310e82028271d02c00c43a080809c02c01887410100f000e,
  0x1600c43a08081200208100846c43a0ac0090080011b10e825002c02000461d03c00c43a0808106740be,
  0xe817c0621d04050b33a05801887410102ce201820402163100e002000b1])) (.tip (readGen [] 10 138
  [0x140188741010300e8150040011c02c0188741010148003]))) (.fork (.tip (readGen [0x110e82] 9 135
  [0x42ce20170740c804000b3880541d02a0100020e201c87409c040007b8806181008271d02400800138007,
  0x2201b0740a804000bb8805f9d0304100])) (.tip (readGen [] 15 144
  [0x2f01000258e81960621d04050563a068018874101015a20198740cc040004a8804e1d02701000084006,
  0x220178740c404000ce880621d])))) (.fork (.fork (.tip (readGen [0x110e82] 5 131
  [0x220198040014e0230188741010044002])) (.tip (readGen [0x110e82] 12 139
  [0x880631d02e81000340001]))) (.tip (readGen [0x110e82] 20 153 [0x260188741010180001]))))
  (.fork (.fork (.fork (.tip (readGen [] 17 146
  [0x3c0080021220168740fc040005d887414300f4100416621d05c00100400059880661d02d0100006c005, 0x1d]))
  (.tip (readGen [0x110e82] 11 139
  [0xe81500400182026018874101028220168740cc040009c00d00c43a080808a03201887410100fc005]))) (.tip
  (readGen [] 18 148 [0xe81e00621d04040d1880541d03601000178002]))) (.fork (.fork (.tip
  (readGen [0x110e82] 12 139
  [0x3a042020001c1d02d80c43a080a06a740b80310e820201a808c0621d04040333a05e818874101408c018,
  0x224e81080621d040408801300c43a080810b100de3a06f020003c44030408041522019004000a9100b4,
  0x880621d0308100427e201f0740e8040009f8805d1d02e8100025620174740ba040008f880631d02b8100,
  0x8710e828601f0200861443a0b800600800185100cc02000b63a05f8188741014284e81700621d04040a1,
  0x11009c3a066020006800b00621d04040c63a0630100861c40360e81e008001])) (.tip (readGen
  [0x110e82] 11 139
  [0x282201500400138002018874101021e20168740b4040005301300c43a080808602601887410100fc007,
  0x440270e8108080017e01a018874101]))) (.tip (readGen [0x110e82] 12 139
  [0x220198740b404000d0880661d02d0100030e2018c740ba0400089880631d02e8100012c004]))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 1 124
  [0xd00c43a080800c01a0188741010010002])) (.tip (readGen [0x110e82] 10 137
  [0x880661d02d010002f620198740b404000638806c1d02a01000148003]))) (.fork (.tip (readGen [] 12
  140 [0x310e820204fc40360e81b0080011003e01887410101522017c740be0401035880521d029010000d4007,
  0xe81e00621d04040c2880661d03301000284070])) (.tip (readGen [0x110e82] 13 141
  [0x880631d02e81000154001])))) (.fork (.fork (.tip (readGen [] 13 142
  [0x500621d04040ae8805a1d02d01000100002])) (.tip (readGen [0x110e82] 15 143
  [0x8c100415a21d046001804000563a0480188741010128e81860621d04050213a07e018874101008400b,
  0x4040ce8805a1d02d0100032ce81c00621d04040968804c1d026010001aa20184740c204000618874123,
  0x3a05c018874101033ce81700621d]))) (.tip (readGen [0x110e82] 11 139
  [0x8805a1d033010002fe20168740cc040009c8806c1d02a0100014c003])))) (.fork (.fork (.fork (.tip
  (readGen [] 7 132
  [0x2201e07409004000a58806c010004b80980621d04040818805a1d03301000050004])) (.tip (readGen []
  13 140 [0x2b00c43a080807c740d802000343a05f81887410140a0e81700621d04040283a0660188741010054015,
  0x4154e81100621d0404055880660100024443a0960056080208110e82600400080740bf0310e820281f1d,
  0x3a04e01887410142b8e81820621d040508a3a076018874101022a20150740a804000863a05e018874101,
  0xb00621d04040d3880781d03c0100033220198740a804000c83a06601887410102dce81e00621d04040b5,
  0x880541d02d01000364e81]))) (.fork (.tip (readGen [0x110e82] 12 141
  [0x8805a1d03301000308001])) (.tip (readGen [0x110e82] 14 143
  [0x700c43a0808193100a83a0780200057c40390e813808000d2740d80200049880661d03301000090006,
  0x980621d04040d4])))) (.fork (.fork (.tip (readGen [] 13 140
  [0x4c00800100e817e0621d040503e3a05c01887410100fa20198740e404000343a06c01887410100a0016,
  0x8874101022a20198740b404000863a054018874101015620198740b4040004888741260094100410221d,
  0x4040b53a05401887410102d0e81100621d04050ae3a05801887410102b8e81820621d040508a3a07c01,
  0xa6740b80310e8202069c402fc0804332201400400199100f002000c83a06181887410142d4e81e00621d,
  0x1100b43a05a020006c9d02fc0c43a080a1])) (.tip (readGen [0x110e82] 10 137
  [0x220168740cc04000c08805a1d03301000274002]))) (.tip (readGen [] 7 134 []))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [] 5 130
  [0x1300c43a0808150740d802000728805a1d02701000064003])) (.tip (readGen [] 9 136
  [0x1100cc3a05a0200046c40330e816808001180140188741010138003]))) (.fork (.tip (readGen
  [0x110e82] 13 141
  [0x2d620198740cc04000b4880481d024010002b8e818204020aa740e002000553a0480188741010100008,
  0x280310e820206600980621d04040c88806c1d0360100])) (.tip (readGen [0x110e82] 16 145
  [0x2201b0740d804000663a078018874101016221d04f403d04010573a0540188741010088004])))) (.fork (.fork
  (.tip (readGen [0x110e82] 2 125
  [0x880661d02d010000be20198740b40400008880660100003c403300800014004])) (.tip (readGen
  [0x110e82] 12 139
  [0x8874101021620174740ba04000383a05e81887410140d4e81200621d04040353a054018874101008c00f,
  0x2e810002da20150740a8040009f880631d0318100025403a0310e82020499d02d00c43a080811001d01,
  0x4408001a001a018874101031a20168740b404000c388741420108100430a21d054005004000c28805d1d,
  0x440288e81]))) (.tip (readGen [0x110e82] 18 149
  [0x220198740cc040006c01900c43a08080bc01a0188741010168003])))) (.fork (.fork (.fork (.tip
  (readGen [] 18 148
  [0xe81900621d04050d13a068018874101034620174740bc040105e880541d02e01000178004])) (.tip
  (readGen [0x110e82] 9 135 [0x880661d02d010001ec001]))) (.fork (.tip (readGen [] 20
  152 [0x8806101008304403400800180002])) (.tip (readGen [] 18 146
  [0x880611d02f81000370001])))) (.fork (.fork (.tip (readGen [0x110e82] 9 133
  [0x19008002cce8174040012001a0188741010234064020007b3a066010003b4402e808000f0006])) (.tip
  (readGen [0x110e82] 10 137
  [0xa401f81887410141400380310e820202800680621d040404401600c43a080808401a018874101010400e,
  0x3c00c43a080811d100fc3a042020003e440210e81f808000c7100be3a06082008294402c0e81c008000,
  0x22017c0402181100a43a07202000604402fce8182080213b100a03a070020004e9d]))) (.tip (readGen
  [0x110e82] 10 137 [0xe81500621d040408e8806c1d03601000148002])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0x110e82] 3 127
  [0x1d033008001c620168740b404000308805a1d02d010000b0003])) (.tip (readGen [] 12 140
  [0x310e820204fc402e8e818c080011002601887410101522017e740bf04010358805c1d028010000d4007,
  0xe81e00621d04040c28805a1d02d0100028404c]))) (.fork (.tip (readGen [0x110e82] 12 139
  [0x2d00c43a0808111100c63a063020003c1d02d008000e0e81500621d04040353a04e018874101008c009,
  0x22016804001a1100cc3a07e0200061c43a0b800200800185100d83a06c020004f9d])) (.tip (readGen
  [0x110e82] 14 141 [0x1100d802000ca880661d02d01000094002])))) (.fork (.fork (.tip (readGen
  [] 17 146 [0x220198740e404000848805a1d03f01000176201b0740a8040005c887411001c01000164004]))
  (.tip (readGen [0x110e82] 6 133 [0x1a01887410101cc001]))) (.tip (readGen [0x110e82]
  16 145 [0x4e740c10310e82028111d03200c43a0808044740a8020001e01180c43a080803a023018874101006800d,
  0x194e81820621d04050583a064018874101016221d04f003704010578874120020005700d00c43a08080,
  0x440304e818208020cd100c83a06402000331d0360080])))) (.fork (.fork (.fork (.tip (readGen
  [0x110e82] 15 143
  [0x2400c43a0808095100a802000263a0610188741014084e81b80621d04040218805c1d0320100007000f,
  0x3a0540200035440320e817008000cf100c23a0610200030c43a096005c08020ad10e8260008020002b1d,
  0x3a080819d100d83a0480200065c43a09f007c080216110e826001802000581d03600c43a080812d10088,
  0x1d03200c4])) (.tip (readGen [] 8 134 [0x980621d040409b8804e1d02d010001e8002]))) (.fork
  (.tip (readGen [0x110e82] 17 149 [0x1d0188741010164001])) (.tip (readGen [0x110e82]
  13 139 [0x2e8100028a21d051003c0401055887414800e0100015621d04d004c040003e887413401301000054008,
  0x880780100063c402d0080031621d05c001004000ae880631d])))) (.fork (.fork (.tip (readGen
  [0x110e82] 12 139
  [0x2d010001522018c740c604000383a06181887410140d4e81e00621d04040353a066018874101008c00c,
  0x4000c23a06c0188741010286201387409c040009f3a066018874101022220174740ba04000788805a1d,
  0x22018c740c604000d08805a1d02d0100030e21d0440010])) (.tip (readGen [0x110e82] 14 143
  [0x2a010000ea2017e740bf04010398805c1d02e010000e62017e740c104010248804a1d0350100009000f,
  0x3a0610200857c40310e8188080015f100f03a078020003c9d02fc080412620150740b804000498806c1d,
  0xfc0c43a080a1a801c018874101035004c0310e820206680880621d04050c901200c43a0808193100c2]))) (.tip
  (readGen [0x110e82] 11 137 [0x8805a1d033010000dc001]))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [] 10 134
  [0x887417001c0100011221d04fc03f0401042887413800201000108041020104188741580120100010400f,
  0x3040c43a080a0ee740e00310e820203b80740621d040505288741440110100414221d05200780400050,
  0xa00621d04050c001800c43a0808180740900310e820205e440304e8182080211d100e03a07002000471d, 0x0]))
  (.tip (readGen [0x110e82] 13 141
  [0x3a04c0188741010102201bc740ae040003e01300c43a0808069100e43a07202000141d02d00800054013,
  0x5d100c63a05d02000564402b8e81bc0800114740c20201055880781d03701000154e81760621d0405040,
  0x2e8e8174080016f100cc3a066020005ac402a0e81500800169100bd3a0590200857440240e816008001,
  0x460310e820206cc40288e812c08001a600e018874101033003a0310e820206444]))) (.fork (.tip
  (readGen [0x110e82] 12 139
  [0x348100012e2018c740de04000383a05e81887410140d4e81500621d04040353a05a018874101008c01a,
  0xc80621d040408800d00c43a080810b100b43a05a020003c1d03080804152201b0740e80400054880631d,
  0x2fce8184080213f100943a07a020004fc40318e818c080012b100ba3a05d02000479d03c00800224e81,
  0x3a0420200061c43a09f8082080218510e824003002000614402e8e81a4080016c740f00310e8202050c4,
  0x4040d83a05a0100068007e0621d04050c600e00c43a080818c0260188741010310e81740402187100b4,
  0x980621d])) (.tip (readGen [] 16 146
  [0x4130e81600400099100be3a05e02008114402c0e81400800044740c102010168806c1d0320100005800a,
  0x440304e818208020b1100c83a064020002c1d02f00c43a080a0ae740a00310e820202b9d02f8080])))) (.fork
  (.fork (.tip (readGen [0x110e82] 3 127
  [0xe81980400061100cc3a06602000161d02d00800028003])) (.tip (readGen [0x110e82] 15 145
  [0x1100b43a06602000584403600800158002]))) (.tip (readGen [0x110e82] 7 133
  [0x700310e8202052c40330e8198080013401a0188741010050003])))) (.fork (.fork (.fork (.tip
  (readGen [0x110e82] 15 145
  [0x3a0630200032440304e818208020ad100ce3a067020002b00680621d04040218805f1d02f81000080009,
  0x1080c43a080819e021018874101033a2015c740ae04000b000f80c43a080812d100c6])) (.tip (readGen
  [0x110e82] 13 141 [0x880631d02e810002d620198740b404000ae8805d1d03181000154003]))) (.tip
  (readGen [] 20 152 [0x880541d03601000180001]))) (.fork (.fork (.tip (readGen [] 12
  140 [0xd00c43a0808187100b43a05a020001a9d0330080008c003])) (.tip (readGen [0x110e82] 12
  141 [0x11009c3a05a020006100980621d04040a101180c43a080811003201887410100d4004]))) (.tip
  (readGen [0x110e82] 6 131 [0x220198740cc04000a98805a1d033010001bc002])))))))))

/-- The kept slots of step 36. -/
noncomputable def step36Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 1 1 [0x4902fc0800030001])) (.tip (readKept 531 1 [0x4902fc0800050001]))) (.tip (readKept
  277 1 [0x1040c93a080808001f81927410100c803e0324e820200d007c0649d04040193a05d0192741010004006,
  0x860649d040404b]))) (.fork (.tip (readKept 138 2
  [0x324e820202d9d02fc0c93a080a0ae740a80324e820202b9d02e80c93a08080ac02101927410100f400c,
  0x324e820204100820649d040407d01100c93a08080e8740c80324e82020359d03080c93a08080bc740bc,
  0x1080c93a08081100208192741010214041])) (.tip (readKept 397 3
  [0x927410101b4e81bc0649d040406c3a0660192741010194e81020649d04040493a05c019274101011c007,
  0x3a06101927410101e4e81a40649d040406f3a06101])))) (.fork (.fork (.tip (readKept 67 1
  [0x1d02f80800004001])) (.tip (readKept 336 1 [0x41020008601040800170002]))) (.fork (.tip (readKept
  205 1 [])) (.tip (readKept 455 1
  [0x6022819274101020403d0324e820203a80820649d040407300fc0c93a08080d201f819274101017c006,
  0x1240c93a08081]))))) (.fork (.fork (.fork (.tip (readKept 22 1 [0x9205f01000214902fc0800078002]))
  (.tip (readKept 304 1
  [0x202201927410101d803f0324e820203980820649d040406a00f80c93a08080be020819274101014c007,
  0x7c0649d040408300fc0c93a08081]))) (.fork (.tip (readKept 162 1
  [0x30c10001a248184740be04000679205d9d031c100019a48174740c60400060920621d02e81000140006,
  0x1240bf02000849205f9d])) (.tip (readKept 423 1 [])))) (.fork (.fork (.tip (readKept 106 1
  [0xe818804000fd240c13a061820003e4902fc0800130003])) (.tip (readKept 363 2
  [0x3f02000880104080021c0420200085010808001fc03c02000743a06101008359d03a008001ac007]))) (.fork
  (.tip (readKept 252 1 [0x3e0324e820202a007e0649d040403e00f40c93a080806c0210192741010024004]))
  (.tip (readKept 485 1 [])))))) (.fork (.fork (.fork (.fork (.tip (readKept 13 1 [])) (.tip
  (readKept 291 1 []))) (.fork (.tip (readKept 147 1 [])) (.tip (readKept 413 1 [])))) (.fork (.fork
  (.tip (readKept 94 1 [])) (.tip (readKept 351 2
  [0xf80c93a08080c802081927410101740450324e820202e008c0649d040402f3a07e0192741010014007,
  0x3d0324e8202043007e0649d0404080]))) (.fork (.tip (readKept 213 1 [])) (.tip (readKept 467 1
  []))))) (.fork (.fork (.fork (.tip (readKept 39 1 [0x124e827802202000374902fc08000f0002])) (.tip
  (readKept 315 1 [0x1d02f008000ec001]))) (.fork (.tip (readKept 189 1
  [0x1f819274101017403f0324e820202e00840649d040402f3a0620192741010014004])) (.tip (readKept 436 1
  [0x20819274101002c001])))) (.fork (.fork (.tip (readKept 120 1 [])) (.tip (readKept 383 1
  [0x2301927410101d803f0324e820203a807e0649d040407300f40c93a08080be020819274101014c005]))) (.fork
  (.tip (readKept 263 1 [])) (.tip (readKept 504 1 [0x1d02d008001f0001]))))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 7 1 [])) (.tip (readKept 287 1 []))) (.fork (.tip (readKept 142 2
  [0xf80c93a08080c401f81927410101740410324e820202e00880649d040402f3a0460192741010014006,
  0x7e0649d0404063])) (.tip (readKept 407 1 [0x1f8192741010004001])))) (.fork (.fork (.tip (readKept
  82 6 [0xf202181927410101bc03f0324e8202036807a0649d040406c01180c93a0808092020819274101011c006,
  0xfc0c93a08080])) (.tip (readKept 343 1 [0x920609d030c100008c001]))) (.fork (.tip (readKept 209 1
  [])) (.tip (readKept 461 1 []))))) (.fork (.fork (.fork (.tip (readKept 30 1 [0x10c08000ec001]))
  (.tip (readKept 310 1 []))) (.fork (.tip (readKept 177 1
  [0x3a061019274101020ce81840649d04040813a062019274101017c003])) (.tip (readKept 431 1 [])))) (.fork
  (.fork (.tip (readKept 113 2
  [0x410324e820202d00840649d040403f00f80c93a080805a01f01927410100b0004])) (.tip (readKept 377 1
  [0x1f8192741010010001]))) (.fork (.tip (readKept 258 2
  [0x820649d040404a01040c93a0808074740cc0324e820201b00880649d04040273a066019274101002400b,
  0xf80c93a08080f601f0192741010154e81840649d04050543a06201927410101500360324e820202880,
  0x840649d0404089])) (.tip (readKept 498 1
  [0x1240c13a05e8200038c902e8e817408000df240bf020006d9205d1d031810001b0004])))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 17 1 [])) (.tip (readKept 296 1 []))) (.fork (.tip (readKept 152 2
  [0x324e820202d9d02fc0c93a080a0ae740940324e820202b9d02d80c93a08080ac02201927410100f400d,
  0x324e820203e80820649d040407801180c93a08080e8740d00324e82020359d02800c93a08080bc740b4,
  0x7a0649d040408700f40c93a080810a02081927410101fc042])) (.tip (readKept 419 1 [])))) (.fork (.fork
  (.tip (readKept 98 1 [])) (.tip (readKept 355 1
  [0x927410101d8e81740649d04040733a05d01927410101a8e81840649d04040693a05d019274101017c007,
  0x3a05c019274101020ce81740649d04040813a06601]))) (.fork (.tip (readKept 244 1
  [0x740bc02000713a04201000379d033008001b0003])) (.tip (readKept 474 1 [0x4902fc08000f4001])))))
  (.fork (.fork (.fork (.tip (readKept 61 1 [0x740bc020007e3a058010003e1d02e00800184003])) (.tip
  (readKept 323 1 [0x740c10200087920609d030410002164817e04000fb240be02000749274134019010001ac005])))
  (.fork (.tip (readKept 196 1 [])) (.tip (readKept 445 4
  [0x3a0a200a808000e124e828c017020002ec93a0af00cc08000b9240c13a05e820002c4902f008000ac006,
  0x124e8260018020004349])))) (.fork (.fork (.tip (readKept 124 1 [])) (.tip (readKept 387 1 [])))
  (.fork (.tip (readKept 270 1 [0x20819274101000c001])) (.tip (readKept 517 1 [])))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 5 1 [0x1d02fc0800060001])) (.tip (readKept 279
  1 []))) (.fork (.tip (readKept 140 1
  [0x927410101ace81820649d040405e3a061019274101016ce81a80649d04040573a0608192741010158005,
  0x3a06101])) (.tip (readKept 402 1 [0x4902fc0800080001])))) (.fork (.fork (.tip (readKept 77 3
  [0x2e8e81740800113240c83a064020003dc93a09d007408020a9240df3a0698200028c902f408000e8005, 0x49]))
  (.tip (readKept 339 1 [0x4902fc08000a4001]))) (.fork (.tip (readKept 207 1 [])) (.tip (readKept
  459 2 [0x440324e820203580840649d040405b01180c93a08080ae0208192741010158004]))))) (.fork (.fork
  (.fork (.tip (readKept 27 1 [0x3a05f810001f9d03080800090002])) (.tip (readKept 307 1
  [0x1d02f808000fc001]))) (.fork (.tip (readKept 166 1
  [0x20e48174740ba04000813a063010003ac902f4e817a08000e6740c20200069920619d030c100017c006,
  0x9205d1d02c8100])) (.tip (readKept 429 1 [])))) (.fork (.fork (.tip (readKept 111 1 [])) (.tip
  (readKept 372 1 [0x4902fc0800064001]))) (.fork (.tip (readKept 255 1 [0x1d02f00800150001])) (.tip
  (readKept 487 1 [0xe81880649d04040363a05f0192741010024002])))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 15 1 [])) (.tip (readKept 293 1 []))) (.fork (.tip (readKept 149 1
  [0x1d031008001b8001])) (.tip (readKept 417 1
  [0xf801f81927410101e80410324e8202039007a0649d040406101040c93a080808a01f819274101002c007,
  0x840649d040407e00fc0c93a08080])))) (.fork (.fork (.tip (readKept 96 1 [0x1d02f008001f0001]))
  (.tip (readKept 353 1
  [0x324e82020331d02a00c93a08080c0740bc0324e820202c9d03400c93a08080a0024019274101008c008,
  0x1d02f00c93a0808108740bc0324e82020341d03200c93a08080ce740ac]))) (.fork (.tip (readKept 216 2
  [0x208192741010018001])) (.tip (readKept 471 1 [0x3a05e010002e9d02f00800170002]))))) (.fork (.fork
  (.fork (.tip (readKept 49 1 [0x3a06101000259d03040800100002])) (.tip (readKept 317 1 []))) (.fork
  (.tip (readKept 194 1 [])) (.tip (readKept 439 1 [0x1100800218041020007000e80800170003])))) (.fork
  (.fork (.tip (readKept 122 2
  [0x3f0324e820202d007c0649d040403f01080c93a080805a02101927410100b0004])) (.tip (readKept 385 1
  []))) (.fork (.tip (readKept 266 1 [0xfc0c93a08080440218192741010028002])) (.tip (readKept 507 1
  [0x820649d040407a01040c93a08080c201e819274101002c003]))))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 11 1 [])) (.tip (readKept 289 1 []))) (.fork (.tip (readKept 144 1 [])) (.tip
  (readKept 411 1 [])))) (.fork (.fork (.tip (readKept 86 1 [0x4902fc0800124001])) (.tip (readKept
  348 1 [0x4902fc080008c001]))) (.fork (.tip (readKept 211 1 [])) (.tip (readKept 465 2
  [0x208192741010014001]))))) (.fork (.fork (.fork (.tip (readKept 33 1 [])) (.tip (readKept 313 1
  [0x1d031008000ec001]))) (.fork (.tip (readKept 179 1
  [0xe81980649d040406b3a05e8192741010178e817c0649d04040573a05f8192741010158004])) (.tip (readKept
  433 1 [0x1080800170001])))) (.fork (.fork (.tip (readKept 117 1 [0x4902fc0800060001])) (.tip
  (readKept 379 1 []))) (.fork (.tip (readKept 260 1 [0x260192741010028001])) (.tip (readKept 502 1
  [])))))) (.fork (.fork (.fork (.fork (.tip (readKept 19 1 [])) (.tip (readKept 301 1 []))) (.fork
  (.tip (readKept 154 1 [0x7e0649d040407a00fc0c93a08080c2022019274101002c003])) (.tip (readKept 421
  1 [])))) (.fork (.fork (.tip (readKept 103 1 [0x3f020008601080800170002])) (.tip (readKept 357 1
  [0x3a063019274101020ce818c0649d04040813a06501927410101cc003]))) (.fork (.tip (readKept 247 1
  [0x1240e03a0500200037c93a0a2007808000a524e827c0210200026c902fc08000e4004])) (.tip (readKept 477 1
  []))))) (.fork (.fork (.fork (.tip (readKept 64 2
  [0x1980c93a080808c02101927410101040410324e8202013007e0649d040401f3a0660192741010018005])) (.tip
  (readKept 334 1 [0x1d029008001ac001]))) (.fork (.tip (readKept 200 1
  [0x740be02000663a05f81000301d03080800140003])) (.tip (readKept 452 1 [])))) (.fork (.fork (.tip
  (readKept 135 1 [0x3a05f0100035c902fc080015c002])) (.tip (readKept 395 1
  [0x324e820203d1d02f00c93a08080e4740bc0324e820202600780649d04040313a06c019274101002c007,
  0x740b80324e820203f1d02f00c93a08080f8740c8]))) (.fork (.tip (readKept 273 1 [0x1d02fc0800048001]))
  (.tip (readKept 526 2
  [0x2a019274101011804a0324e8202020808e0649d040401f3a0750192741010018004]))))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 4 1 [0x1d02fc080004c001])) (.tip (readKept 278
  1 []))) (.fork (.tip (readKept 139 1 [0x3a05f01000419d030808001d8002])) (.tip (readKept 399 1
  [0x1240be3a0610200025c902fc0800100002])))) (.fork (.fork (.tip (readKept 75 1
  [0x3c00c93a08080a801801927410101440410324e820201d1d02e00c93a080806c01f019274101009c009,
  0x420324e820204480780649d040407b01040c93a08080aa740c20324e820282a1d])) (.tip (readKept 337 1
  [0x7e0649d040407a00fc0c93a08080c2021019274101002c003]))) (.fork (.tip (readKept 206 1 [])) (.tip
  (readKept 457 1 [0x3a062019274101015c001]))))) (.fork (.fork (.fork (.tip (readKept 25 2
  [0x410324e820202d00840649d040403f00f80c93a080805a01f01927410100b0004])) (.tip (readKept 306 1
  []))) (.fork (.tip (readKept 165 1 [0x3a06101000341d02fc080019c002])) (.tip (readKept 425 1
  [0x2081927410100d8001])))) (.fork (.fork (.tip (readKept 109 1 [0x208192741010028001])) (.tip
  (readKept 364 2
  [0x820649d040405d00e80c93a08080b801d01927410100bce81820649d04050053a06e019274101001400a,
  0x440324e820204300820649d040408000f80c93a08080c8021019274101018c0420324e820203100]))) (.fork (.tip
  (readKept 254 1 [0xec0c93a080808c01f81927410100d0002])) (.tip (readKept 486 1
  [0x1d02f008001bc001])))))) (.fork (.fork (.fork (.fork (.tip (readKept 14 1 [])) (.tip (readKept
  292 1 []))) (.fork (.tip (readKept 148 1 [0x2081927410100c0001])) (.tip (readKept 415 2
  [0x324e82020359d02f00c93a08080bc740980324e820202b9d02f80c93a08080ac01f01927410100f400a,
  0xf80c93a080811001f819274101021403f0324e8202041007e0649d040407d00f00c93a08080e8740d8])))) (.fork
  (.fork (.tip (readKept 95 1 [])) (.tip (readKept 352 1 [0x1d02f008001b8001]))) (.fork (.tip
  (readKept 214 1 [])) (.tip (readKept 469 1 [0x4902fc08000cc001]))))) (.fork (.fork (.fork (.tip
  (readKept 48 1 [0x1d02fc0800034001])) (.tip (readKept 316 1 [0x3a05e0192741010010001]))) (.fork
  (.tip (readKept 193 1 [])) (.tip (readKept 438 1
  [0xf40c93a080810c01f81927410102000420324e820202e808c0649d040405c3a04e0192741010014005])))) (.fork
  (.fork (.tip (readKept 121 1 [0x1040800108001])) (.tip (readKept 384 1 []))) (.fork (.tip
  (readKept 264 1 [0x3a0618192741010024001])) (.tip (readKept 505 1 [0x3a05f019274101011c001])))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 9 1 [0x4902fc0800058001])) (.tip (readKept 288
  1 []))) (.fork (.tip (readKept 143 1 [])) (.tip (readKept 409 1 [])))) (.fork (.fork (.tip
  (readKept 84 1 [0x2e0324e820202a00740649d040403e00e80c93a080806c02101927410100b8004])) (.tip
  (readKept 345 1 [0x4902fc08000c0001]))) (.fork (.tip (readKept 210 1 [])) (.tip (readKept 463 2
  [0x840649d040406b00fc0c93a08080bc021019274101015c003]))))) (.fork (.fork (.fork (.tip (readKept 31
  2 [0x493a09f80820800053240be0200015927413e01181000010003])) (.tip (readKept 312 1
  [0x3a06201927410100ece817c0649d04040283a0680192741010080003]))) (.fork (.tip (readKept 178 1
  [0x740c202000833a05d010003b1d02f808001d4003])) (.tip (readKept 432 1 [])))) (.fork (.fork (.tip
  (readKept 115 2 [0x1f8192741010048001])) (.tip (readKept 378 1 []))) (.fork (.tip (readKept 259 1
  [0xd00800118001])) (.tip (readKept 501 2
  [0x1040c93a080810c020819274101018c03f0324e820202e807c0649d040405c3a05e0192741010014005]))))))
  (.fork (.fork (.fork (.fork (.tip (readKept 18 1 [])) (.tip (readKept 297 1 []))) (.fork (.tip
  (readKept 153 1 [0x41020008600fc0800170002])) (.tip (readKept 420 1 [])))) (.fork (.fork (.tip
  (readKept 99 1 [0x3a0630192741010024001])) (.tip (readKept 356 1 []))) (.fork (.tip (readKept 245
  1 [0x927410100f8e81820649d04050363a06401927410100d8e81900649d040402e3a0690192741010024006,
  0xe81200649d04040543a05a01])) (.tip (readKept 476 1 [0x3a05f810002e9d02fc0800170002]))))) (.fork
  (.fork (.fork (.tip (readKept 62 3
  [0x927410101bce81bc0649d040406c3a0660192741010194e81320649d04040493a05d019274101011c007,
  0x3a05f01927410101e4e817c0649d04040713a07501])) (.tip (readKept 329 1
  [0x24817e740bf04000839205f81000409d030808001d4003]))) (.fork (.tip (readKept 198 2
  [0x2700c93a08080ae740c60324e820202b00840649d040404800d00c93a080807a02101927410100cc00d,
  0x7c0649d040407d00f00c93a08080e8740e80324e82020359d02f80c93a08080bc740c80324e820202d9d,
  0x1040c93a0808110021019274101021c0420324e820204280])) (.tip (readKept 451 1
  [0xec0c93a08080cc01d019274101018003f0324e820202c80880649d04040503a062019274101008c008,
  0x1f819274101021003f0324e820203400840649d0404067])))) (.fork (.fork (.tip (readKept 126 1
  [0x7a08000ef24e82c0035020003b493a09c00a408000ea740bf020004f3a05f01000274902fc080010c007,
  0x124e82840160200041c90304e81])) (.tip (readKept 389 1
  [0x740c202000763a05f010003ac902fc08001cc003]))) (.fork (.tip (readKept 272 1
  [0x3a05f81000169d02f808000b0002])) (.tip (readKept 518 1 [])))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 6 1 [])) (.tip (readKept 286 1 []))) (.fork (.tip (readKept 141 1
  [0x7e040010a020810003a1d038008001ac003])) (.tip (readKept 405 1
  [0x820649d040403500fc0c93a080805401f0192741010084003])))) (.fork (.fork (.tip (readKept 80 1
  [0x7c0649d040404600fc0c93a080808201f819274101007c003])) (.tip (readKept 342 1
  [0x1d02fc0800074001]))) (.fork (.tip (readKept 208 1 [])) (.tip (readKept 460 1 []))))) (.fork
  (.fork (.fork (.tip (readKept 28 1 [0x740be02000353a06101000151d03100800084003])) (.tip (readKept
  308 1 []))) (.fork (.tip (readKept 176 1 [])) (.tip (readKept 430 1 [])))) (.fork (.fork (.tip
  (readKept 112 1 [0xfc0800108001])) (.tip (readKept 375 1
  [0x7a0649d040403b01040c93a080804a0220192741010080003]))) (.fork (.tip (readKept 256 1
  [0x3a0610192741010018001])) (.tip (readKept 489 2
  [0x490304e817e08000bb240c13a05f820002e4902f808000bc003])))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 16 1 [])) (.tip (readKept 295 2
  [0xf80c93a08080c401f019274101017403f0324e820202e00880649d040402f3a0540192741010014006,
  0x820649d0404086]))) (.fork (.tip (readKept 150 1
  [0x324e82020331d03600c93a08080c0740c40324e820202c9d02c00c93a08080a0018019274101008c008,
  0x1d03100c93a0808108740c40324e82020341d02e00c93a08080ce740d4])) (.tip (readKept 418 1 []))))
  (.fork (.fork (.tip (readKept 97 3 [0xe817a0649d04040493a05f019274101011c002])) (.tip (readKept
  354 1 [0x1d030808001a0e817c04000ce740c602000663a06301000301d02e80800140005]))) (.fork (.tip
  (readKept 239 1 [0x1240be3a05f020000e4902fc080006c002])) (.tip (readKept 472 1 []))))) (.fork
  (.fork (.fork (.tip (readKept 57 1
  [0x3e0324e820203f00840649d040407a00fc0c93a08080e401e019274101002c004])) (.tip (readKept 318 1
  []))) (.fork (.tip (readKept 195 1 [])) (.tip (readKept 440 1
  [0x2101927410101f803a0324e820203d00820649d040407200f00c93a08080c202b019274101002c005])))) (.fork
  (.fork (.tip (readKept 123 1 [])) (.tip (readKept 386 1 []))) (.fork (.tip (readKept 268 1
  [0xd00c93a0808038020819274101003c002])) (.tip (readKept 515 1 [0x4902fc080005c001]))))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 12 1 [])) (.tip (readKept 290 1 []))) (.fork (.tip
  (readKept 146 6
  [0xde02081927410101b403a0324e8202036009e0649d040404901040c93a080808e0210192741010110007,
  0x820649d040407100e80c93a08080])) (.tip (readKept 412 1 [])))) (.fork (.fork (.tip (readKept 89 1
  [0x4902fc0800024001])) (.tip (readKept 350 2
  [0x3d020008800f4080021c042020007f3a06081008359d036008001ac005]))) (.fork (.tip (readKept 212 1
  [])) (.tip (readKept 466 1 []))))) (.fork (.fork (.fork (.tip (readKept 34 1
  [0x124e827c01d02000184902e00800044002])) (.tip (readKept 314 1 [0x3a0620192741010010001]))) (.fork
  (.tip (readKept 184 2 [0x420324e820203780840649d040406c01040c93a08080ca01e8192741010124004]))
  (.tip (readKept 434 1 [0x1f019274101002c001])))) (.fork (.fork (.tip (readKept 119 1 [])) (.tip
  (readKept 381 1 [0x8a0649d040406b01040c93a08080b6022819274101015c003]))) (.fork (.tip (readKept
  262 6 [0xf40c93a080809201f819274101011c002])) (.tip (readKept 503 1 [])))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 20 1 [])) (.tip (readKept 302 1 [0x3a05f019274101008c001]))) (.fork (.tip
  (readKept 156 1 [0x3a061010003b4902fc080017c002])) (.tip (readKept 422 1 [])))) (.fork (.fork
  (.tip (readKept 104 1 [0x820649d040407a01040c93a08080c201d819274101002c003])) (.tip (readKept 362
  1 [0x820649d040406401040c93a08080ba0228192741010170e817e0649d04050053a04e0192741010014007,
  0x1e819274101021803f0324e820204000]))) (.fork (.tip (readKept 250 1 [])) (.tip (readKept 480 1
  [0x9205f9d0304100002c001]))))) (.fork (.fork (.fork (.tip (readKept 66 1
  [0x3a05f01000151d02fc0800084002])) (.tip (readKept 335 1 [0x3a0670192741010014001]))) (.fork (.tip
  (readKept 201 1
  [0x7a0800107240bf3a05f82000409d02f008001d8e818404000ea740c2020006a920611d0308100017c006,
  0x4902fce81])) (.tip (readKept 453 1 [])))) (.fork (.fork (.tip (readKept 137 1
  [0x1d0320080020c04102000773a05f010003b1d02e808001d4004])) (.tip (readKept 396 1
  [0x740c4020007e3a05a010003e1d02e00800184003]))) (.fork (.tip (readKept 275 1
  [0x7c0649d040403b01040c93a080805001e0192741010080003])) (.tip (readKept 528 1
  [0x4902fc0800038001]))))))))))

/-- The pivots of step 36. -/
noncomputable def step36Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 276 51 1 (-12) [] [0x1d02d008000c8001])) (.tip (readPivot 522 524 1 12
  [0x3e020005d00c40800170002] [0x1d02a00800784001]))) (.tip (readPivot 398 400 1 (-12) [] [])))
  (.fork (.tip (readPivot 401 403 1 12 [] [])) (.tip (readPivot 199 305 1 (-12) [] [])))) (.fork
  (.fork (.tip (readPivot 267 227 1 (-12) [] [0x1d02d00800388001])) (.tip (readPivot 382 174 1 (-12)
  [] [0x1d02d008002b4001]))) (.fork (.tip (readPivot 344 346 1 12 [] [])) (.tip (readPivot 56 492 1
  (-12) [0x1100800170001] [0x1d02d008007ac001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 416
  442 1 12 [] [0x1d033008006e4001])) (.tip (readPivot 437 523 1 12 [0x2101000439d03e008001ac002]
  [0x1d03300800828001]))) (.tip (readPivot 519 521 1 (-12) [] []))) (.fork (.tip (readPivot 53 55 1
  12 [] [])) (.tip (readPivot 454 168 1 12 [] [0x1d0330080029c001])))) (.fork (.fork (.tip
  (readPivot 116 118 1 12 [] [])) (.tip (readPivot 394 512 1 (-48) [] [0x1d024008007fc001]))) (.fork
  (.tip (readPivot 32 427 1 96 [] [])) (.tip (readPivot 128 130 1 (-12)
  [0x4202000743a05e01008359d02c008001ac003] [0x740a802000b400400800278002])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readPivot 298 300 1 (-12) [] [])) (.tip (readPivot 161 163 1 (-12)
  [0x10408001a003e020006701140800198046020006000f00800140005]
  [0x740bf02010ca3a04401000651d0360080029c003]))) (.tip (readPivot 447 449 1 12 [] []))) (.fork
  (.tip (readPivot 404 281 1 (-12) [] [0x1d02d00800460001])) (.tip (readPivot 131 133 1 12
  [0x3f020005d00fc0800170002] [0x1d02a00800784001])))) (.fork (.fork (.tip (readPivot 530 532 1
  (-12) [] [])) (.tip (readPivot 215 221 1 (-6) [] [0x1d02e80800370001]))) (.fork (.tip (readPivot
  229 231 1 12 [] [])) (.tip (readPivot 500 181 1 (-6) [0x1d031008001ac001]
  [0x1d02e808002d0001]))))) (.fork (.fork (.fork (.tip (readPivot 0 2 1 12 [] [])) (.tip (readPivot
  105 107 1 (-12) [] []))) (.fork (.tip (readPivot 114 45 1 6 [] [0x1d031808000b0001])) (.tip
  (readPivot 251 191 1 (-12) [] [0x1d02d008002f8001])))) (.fork (.fork (.tip (readPivot 269 242 1 12
  [] [0x1d033008003c4001])) (.tip (readPivot 435 482 1 12 [] [0x1d03300800784001]))) (.fork (.tip
  (readPivot 38 40 1 12 [] [])) (.tip (readPivot 261 366 1 2 [] [0x1d030808005b4001]))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 265 224 1 (-12) [] [0x1d02d0080037c001]))
  (.tip (readPivot 358 360 1 (-12) [0x4202000743a05e81008359d02c008001ac003]
  [0xe81680400168008010004f1d0360080020c003]))) (.tip (readPivot 24 42 1 6 []
  [0x1d031808000a4001]))) (.fork (.tip (readPivot 223 225 1 (-12) [] [0x1d02a00800388001])) (.tip
  (readPivot 325 327 1 12 [0x1040800170001] [])))) (.fork (.fork (.tip (readPivot 44 46 1 12 [] []))
  (.tip (readPivot 257 69 1 6 [0x1040800134001] [0x1d03180800110001]))) (.fork (.tip (readPivot 50
  52 1 (-12) [0x1080800068001] [0x1d02a008005c0001])) (.tip (readPivot 491 493 1 (-12)
  [0x1080800184001] []))))) (.fork (.fork (.fork (.tip (readPivot 235 237 1 (-12) [] [])) (.tip
  (readPivot 68 70 1 (-12) [] [0x1d02400800394001]))) (.fork (.tip (readPivot 406 284 1 (-12) []
  [0x1d02d0080046c001])) (.tip (readPivot 202 204 1 12 [] [])))) (.fork (.fork (.tip (readPivot 374
  369 1 (-12) [] [0x1d02d008005c0001])) (.tip (readPivot 41 43 1 (-12)
  [0x10808000fc03e020002d00f808000b0003] [0x3a06c010008c1d02a008000b0002]))) (.fork (.tip (readPivot
  76 72 1 12 [] [0x1d02d0080011c001])) (.tip (readPivot 508 510 1 (-12) [0x1040800184001] []))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 220 222 1 12 [] [])) (.tip (readPivot 506 509
  1 12 [0x10c0800170001] [0x1d033008007f0001]))) (.tip (readPivot 108 236 1 12 []
  [0x1d033008003ac001]))) (.fork (.tip (readPivot 71 73 1 12 [] [])) (.tip (readPivot 303 203 1
  (-12) [0xfc0800140001] [0x1d02d00800328001])))) (.fork (.fork (.tip (readPivot 8 10 1 (-12) []
  [])) (.tip (readPivot 331 333 1 (-12) [] []))) (.fork (.tip (readPivot 217 219 1 (-12) [] []))
  (.tip (readPivot 462 92 1 (-6) [] [0x1d02e8080016c001]))))) (.fork (.fork (.fork (.tip (readPivot
  527 529 1 12 [] [])) (.tip (readPivot 151 129 1 6 [] [0x1d03180800200001]))) (.fork (.tip
  (readPivot 58 60 1 (-12) [] [])) (.tip (readPivot 450 171 1 (-12) [] [0x1d02d008002a8001]))))
  (.fork (.fork (.tip (readPivot 21 23 1 12 [] [])) (.tip (readPivot 91 93 1 (-12) [] []))) (.fork
  (.tip (readPivot 190 192 1 (-12) [] [])) (.tip (readPivot 81 495 1 2 [0x10408001f0001]
  [0x1d030808007b8001])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 283
  285 1 (-12) [] [])) (.tip (readPivot 328 330 1 12 [0x10408001d4001] []))) (.tip (readPivot 232 234
  1 12 [] []))) (.fork (.tip (readPivot 65 410 1 (-12) [] [])) (.tip (readPivot 183 186 1 (-6) []
  [0x1d02e808002e4001])))) (.fork (.fork (.tip (readPivot 426 428 1 12 [] [])) (.tip (readPivot 79
  320 1 12 [] [0x1d033008004fc001]))) (.fork (.tip (readPivot 511 513 1 (-12) [] [])) (.tip
  (readPivot 83 59 1 24 [0x34020006f00e808001b0002] [0x1d036008000e8001]))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 88 90 1 (-12) [] [])) (.tip (readPivot 63 78 6 (-36)
  [0x1c010003d9d031808041500210200051010c08000e8004]
  [0x34008004fce818604021d0740d802000e800a8080437002002000dc3a05f81008239d02e0080011c008,
  0x3a061010089f9d]))) (.tip (readPivot 85 87 1 12 [] []))) (.fork (.tip (readPivot 338 340 1 (-12)
  [] [])) (.tip (readPivot 167 169 1 12 [] [])))) (.fork (.fork (.tip (readPivot 371 373 1 (-12) []
  [])) (.tip (readPivot 170 172 1 (-12) [] [0x1d02a008002b4001]))) (.fork (.tip (readPivot 246 248 1
  12 [] [])) (.tip (readPivot 494 496 1 12 [0x10408001c4037020006f00f408001b0003] [])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 158 160 1 12 [] [])) (.tip (readPivot 294 326 1 12
  [0x1d036008001ac001] [0x1d03300800514001]))) (.tip (readPivot 441 443 1 (-12) []
  [0x1d02e008006fc001]))) (.fork (.tip (readPivot 368 370 1 12 [] [])) (.tip (readPivot 185 187 1 12
  [] [])))) (.fork (.fork (.tip (readPivot 35 37 1 (-12) [] [])) (.tip (readPivot 100 102 1 (-12)
  [0x1d02e0080015003f020005100f8080009c003] [0x3a06c010009f9d0240080039404102010dc01800800370004])))
  (.fork (.tip (readPivot 280 282 1 12 [0x3f020002a00f80800084002] [0x1d0360080046c001])) (.tip
  (readPivot 380 392 1 12 [] [0x1d0330080061c001]))))) (.fork (.fork (.fork (.tip (readPivot 47 311
  1 (-12) [] [])) (.tip (readPivot 74 101 1 12 [] [0x1d03300800190001]))) (.fork (.tip (readPivot
  271 309 1 6 [] [0x1d033008000b0001])) (.tip (readPivot 497 499 1 12 []
  [0x3a05f010085f1d02c008002f8002])))) (.fork (.fork (.tip (readPivot 341 249 1 (-24) [] [])) (.tip
  (readPivot 478 484 1 24 [0x1040800170001] [0x1d03600800784001]))) (.fork (.tip (readPivot 473 475
  1 (-12) [] [])) (.tip (readPivot 322 324 1 (-12) [0x21010003a1d039008001ac002]
  [0x740b402000b400400800278002]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot
  241 243 1 (-12) [] [])) (.tip (readPivot 458 332 1 6 [0xfc08001d4001] [0x1d0318080052c001])))
  (.tip (readPivot 125 127 1 12 [] []))) (.fork (.tip (readPivot 347 349 1 (-12) [] [])) (.tip
  (readPivot 180 182 1 12 [0x3f020005d00ec0800170002] [0x3a05f81008f09d02e00800784002])))) (.fork
  (.fork (.tip (readPivot 3 110 1 12 [] [])) (.tip (readPivot 173 175 1 12 [] []))) (.fork (.tip
  (readPivot 468 470 1 (-12) [] [])) (.tip (readPivot 388 390 1 12 [] []))))) (.fork (.fork (.fork
  (.tip (readPivot 481 483 1 (-12) [] [])) (.tip (readPivot 274 54 1 (-12) []
  [0x1d02d008000d4001]))) (.fork (.tip (readPivot 444 446 1 12 [] [])) (.tip (readPivot 464 159 1
  (-6) [] [0x1d02e80800278001])))) (.fork (.fork (.tip (readPivot 238 240 1 12 [] [])) (.tip
  (readPivot 391 393 1 (-12) [] []))) (.fork (.tip (readPivot 376 299 1 (-12) []
  [0x1d02d008004a8001])) (.tip (readPivot 525 233 2 (-36) [0xe817e04020a8740ac0200054011c0800144003]
  [0x1d027008003a0001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 29 36 1 (-12) []
  [])) (.tip (readPivot 188 479 1 12 [0x1d02e008001ac001] [0x1d03300800778001]))) (.tip (readPivot
  365 367 1 12 [] []))) (.fork (.tip (readPivot 253 230 1 12 [] [0x1d03300800394001])) (.tip
  (readPivot 164 456 1 12 [] [])))) (.fork (.fork (.tip (readPivot 514 516 1 12 [] [])) (.tip
  (readPivot 134 136 1 (-12) [] []))) (.fork (.tip (readPivot 145 448 1 (-4) []
  [0x1d02f008006fc001])) (.tip (readPivot 414 359 1 (-6) [0x1d02f008001d8001]
  [0x1d02e80800598001]))))) (.fork (.fork (.fork (.tip (readPivot 226 228 1 12 [] [])) (.tip
  (readPivot 197 520 1 12 [] [0x1d0330080081c001]))) (.fork (.tip (readPivot 488 490 1 12 [] []))
  (.tip (readPivot 424 218 1 12 [] [0x1d03300800364001])))) (.fork (.fork (.tip (readPivot 319 321 1
  12 [] [])) (.tip (readPivot 155 157 1 12 [] []))) (.fork (.tip (readPivot 26 408 1 12 []
  [0x1d03600800460001])) (.tip (readPivot 361 132 1 (-12) [0x3a06181008359d032008001ac002]
  [0x1d02d0080020c001])))))))))

/-- The step that scans crossing 36. -/
noncomputable def step36 : Step where
  points := [68, 72]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.fork (.tip ([0x489122204])) (.tip
    ([0x1d9122204])))) (.fork (.fork (.tip ([0x1d9122204])) (.tip ([0x489122204]))) (.tip
    ([0x489122204])))) (.fork (.fork (.fork (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.fork
    (.tip ([0x489122204])) (.tip ([0x1d9122204])))) (.fork (.fork (.tip ([0x1d9122204])) (.tip
    ([0x1d9122204]))) (.tip ([0x1d9122204]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d9122204]))
    (.tip ([0x489122204]))) (.fork (.tip ([0x489122204])) (.tip ([0x489122204])))) (.fork (.fork
    (.tip ([0x1d9122204])) (.tip ([0x1d9122204]))) (.tip ([0x1d9122204])))) (.fork (.fork (.fork
    (.tip ([0x1d9122204])) (.tip ([0x489122204]))) (.fork (.tip ([0x489122204])) (.tip
    ([0x489122204])))) (.fork (.fork (.tip ([0x1d9122204])) (.tip ([0x489122204]))) (.tip
    ([0x1d9122204])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d9122204])) (.tip
    ([0x489122204]))) (.fork (.tip ([0x489122204])) (.tip ([0x489122204])))) (.fork (.fork (.tip
    ([0x1d9122204])) (.tip ([0x489122204]))) (.tip ([0x1d9122204])))) (.fork (.fork (.fork (.tip
    ([0x489122204])) (.tip ([0x1d9122204]))) (.fork (.tip ([0x1d9122204])) (.tip ([0x489122204]))))
    (.fork (.fork (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.tip ([0x1d9122204]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x489122204])) (.tip ([0x489122204]))) (.fork (.tip
    ([0x489122204])) (.tip ([0x489122204])))) (.fork (.fork (.tip ([0x1d9122204])) (.tip
    ([0x1d9122204]))) (.tip ([0x1d9122204])))) (.fork (.fork (.fork (.tip ([0x1d9122204])) (.tip
    ([0x1d9122204]))) (.fork (.tip ([0x489122204])) (.tip ([0x489122204])))) (.fork (.fork (.tip
    ([0x1d9122204])) (.tip ([0x1d9122204]))) (.tip ([0x1d9122204]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1d9122204])) (.tip ([0x1d9122204]))) (.fork (.tip ([0x489122204])) (.tip
    ([0x1d9122204])))) (.fork (.fork (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.tip
    ([0x489122204])))) (.fork (.fork (.fork (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.fork
    (.tip ([0x1d9122204])) (.tip ([0x1d9122204])))) (.fork (.fork (.tip ([0x489122204])) (.tip
    ([0x1d9122204]))) (.tip ([0x489122204]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d9122204]))
    (.tip ([0x1d9122204]))) (.fork (.tip ([0x489122204])) (.tip ([0x1d9122204])))) (.fork (.fork
    (.tip ([0x1d9122204])) (.tip ([0x1d9122204]))) (.tip ([0x1d9122204])))) (.fork (.fork (.fork
    (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.fork (.tip ([0x489122204])) (.tip
    ([0x1d9122204])))) (.fork (.fork (.tip ([0x1d9122204])) (.tip ([0x489122204]))) (.tip
    ([0x489122204])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d9122204])) (.tip
    ([0x489122204]))) (.fork (.tip ([0x1d9122204])) (.tip ([0x489122204])))) (.fork (.fork (.tip
    ([0x1d9122204])) (.tip ([0x1d9122204]))) (.tip ([0x1d9122204])))) (.fork (.fork (.fork (.tip
    ([0x489122204])) (.tip ([0x489122204]))) (.fork (.tip ([0x1d9122204])) (.tip ([0x489122204]))))
    (.fork (.fork (.tip ([0x1d9122204])) (.tip ([0x1d9122204]))) (.tip ([0x1d9122204]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x489122204])) (.tip ([0x489122204]))) (.fork (.tip
    ([0x1d9122204])) (.tip ([0x489122204])))) (.fork (.fork (.tip ([0x489122204])) (.tip
    ([0x1d9122204]))) (.tip ([0x489122204])))) (.fork (.fork (.fork (.tip ([0x1d9122204])) (.tip
    ([0x1d9122204]))) (.tip ([0x489122204]))) (.fork (.fork (.tip ([0x1d9122204])) (.tip
    ([0x1d9122204]))) (.tip ([0x1d9122204])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.fork (.tip ([0x489122204])) (.tip
    ([0x1d9122204])))) (.fork (.fork (.tip ([0x489122204])) (.tip ([0x489122204]))) (.tip
    ([0x1d9122204])))) (.fork (.fork (.fork (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.fork
    (.tip ([0x489122204])) (.tip ([0x1d9122204])))) (.fork (.fork (.tip ([0x1d9122204])) (.tip
    ([0x489122204]))) (.tip ([0x1d9122204]))))) (.fork (.fork (.fork (.fork (.tip ([0x489122204]))
    (.tip ([0x1d9122204]))) (.fork (.tip ([0x1d9122204])) (.tip ([0x489122204])))) (.fork (.fork
    (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.tip ([0x1d9122204])))) (.fork (.fork (.fork
    (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.fork (.tip ([0x489122204])) (.tip
    ([0x489122204])))) (.fork (.fork (.tip ([0x1d9122204])) (.tip ([0x489122204]))) (.tip
    ([0x1d9122204])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d9122204])) (.tip
    ([0x489122204]))) (.fork (.tip ([0x489122204])) (.tip ([0x1d9122204])))) (.fork (.fork (.tip
    ([0x1d9122204])) (.tip ([0x489122204]))) (.tip ([0x1d9122204])))) (.fork (.fork (.fork (.tip
    ([0x1d9122204])) (.tip ([0x1d9122204]))) (.fork (.tip ([0x1d9122204])) (.tip ([0x489122204]))))
    (.fork (.fork (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.tip ([0x1d9122204]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x489122204])) (.tip ([0x489122204]))) (.fork (.tip
    ([0x1d9122204])) (.tip ([0x489122204])))) (.fork (.fork (.tip ([0x1d9122204])) (.tip
    ([0x1d9122204]))) (.tip ([0x1d9122204])))) (.fork (.fork (.fork (.tip ([0x489122204])) (.tip
    ([0x1d9122204]))) (.tip ([0x489122204]))) (.fork (.fork (.tip ([0x1d9122204])) (.tip
    ([0x1d9122204]))) (.tip ([0x1d9122204]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x489122204])) (.tip ([0x1d9122204]))) (.fork (.tip ([0x489122204])) (.tip ([0x1d9122204]))))
    (.fork (.fork (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.tip ([0x1d9122204])))) (.fork
    (.fork (.fork (.tip ([0x489122204])) (.tip ([0x489122204]))) (.fork (.tip ([0x1d9122204])) (.tip
    ([0x1d9122204])))) (.fork (.fork (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.tip
    ([0x489122204]))))) (.fork (.fork (.fork (.fork (.tip ([0x489122204])) (.tip ([0x489122204])))
    (.fork (.tip ([0x1d9122204])) (.tip ([0x1d9122204])))) (.fork (.fork (.tip ([0x1d9122204]))
    (.tip ([0x1d9122204]))) (.tip ([0x1d9122204])))) (.fork (.fork (.fork (.tip ([0x489122204]))
    (.tip ([0x1d9122204]))) (.fork (.tip ([0x489122204])) (.tip ([0x489122204])))) (.fork (.fork
    (.tip ([0x1d9122204])) (.tip ([0x1d9122204]))) (.tip ([0x1d9122204])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1d9122204])) (.tip ([0x489122204]))) (.fork (.tip ([0x1d9122204])) (.tip
    ([0x1d9122204])))) (.fork (.fork (.tip ([0x489122204])) (.tip ([0x1d9122204]))) (.tip
    ([0x1d9122204])))) (.fork (.fork (.fork (.tip ([0x1d9122204])) (.tip ([0x489122204]))) (.fork
    (.tip ([0x1d9122204])) (.tip ([0x1d9122204])))) (.fork (.fork (.tip ([0x1d9122204])) (.tip
    ([0x1d9122204]))) (.tip ([0x1d9122204]))))) (.fork (.fork (.fork (.fork (.tip ([0x489122204]))
    (.tip ([0x1d9122204]))) (.fork (.tip ([0x1d9122204])) (.tip ([0x489122204])))) (.fork (.fork
    (.tip ([0x1d9122204])) (.tip ([0x1d9122204]))) (.tip ([0x1d9122204])))) (.fork (.fork (.fork
    (.tip ([0x1d9122204])) (.tip ([0x1d9122204]))) (.tip ([0x489122204]))) (.fork (.fork (.tip
    ([0x489122204])) (.tip ([0x1d9122204]))) (.tip ([0x1d9122204]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x499126204])) (.tip ([0x1d9126204]))) (.fork (.tip
    ([0x499126204])) (.tip ([0x1d9126204])))) (.fork (.fork (.tip ([0x1d9126204])) (.tip
    ([0x499126204]))) (.tip ([0x499126204])))) (.fork (.fork (.fork (.tip ([0x499126204])) (.tip
    ([0x1d9126204]))) (.fork (.tip ([0x499126204])) (.tip ([0x1d9126204])))) (.fork (.fork (.tip
    ([0x1d9126204])) (.tip ([0x1d9126204]))) (.tip ([0x1d9126204]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d9126204])) (.tip ([0x499126204]))) (.fork (.tip ([0x499126204])) (.tip
    ([0x499126204])))) (.fork (.fork (.tip ([0x1d9126204])) (.tip ([0x1d9126204]))) (.tip
    ([0x1d9126204])))) (.fork (.fork (.fork (.tip ([0x1d9126204])) (.tip ([0x499126204]))) (.fork
    (.tip ([0x499126204])) (.tip ([0x499126204])))) (.fork (.fork (.tip ([0x1d9126204])) (.tip
    ([0x499126204]))) (.tip ([0x1d9126204])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d9126204])) (.tip ([0x499126204]))) (.fork (.tip ([0x499126204])) (.tip ([0x499126204]))))
    (.fork (.fork (.tip ([0x1d9126204])) (.tip ([0x499126204]))) (.tip ([0x1d9126204])))) (.fork
    (.fork (.fork (.tip ([0x499126204])) (.tip ([0x1d9126204]))) (.fork (.tip ([0x1d9126204])) (.tip
    ([0x499126204])))) (.fork (.fork (.tip ([0x499126204])) (.tip ([0x1d9126204]))) (.tip
    ([0x1d9126204]))))) (.fork (.fork (.fork (.fork (.tip ([0x499126204])) (.tip ([0x499126204])))
    (.fork (.tip ([0x499126204])) (.tip ([0x499126204])))) (.fork (.fork (.tip ([0x1d9126204]))
    (.tip ([0x1d9126204]))) (.tip ([0x1d9126204])))) (.fork (.fork (.fork (.tip ([0x1d9126204]))
    (.tip ([0x1d9126204]))) (.fork (.tip ([0x499126204])) (.tip ([0x499126204])))) (.fork (.fork
    (.tip ([0x1d9126204])) (.tip ([0x1d9126204]))) (.tip ([0x1d9126204]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1d9126204])) (.tip ([0x1d9126204]))) (.fork (.tip
    ([0x499126204])) (.tip ([0x1d9126204])))) (.fork (.fork (.tip ([0x499126204])) (.tip
    ([0x1d9126204]))) (.tip ([0x499126204])))) (.fork (.fork (.fork (.tip ([0x499126204])) (.tip
    ([0x1d9126204]))) (.fork (.tip ([0x1d9126204])) (.tip ([0x1d9126204])))) (.fork (.fork (.tip
    ([0x499126204])) (.tip ([0x1d9126204]))) (.tip ([0x499126204]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d9126204])) (.tip ([0x1d9126204]))) (.fork (.tip ([0x499126204])) (.tip
    ([0x1d9126204])))) (.fork (.fork (.tip ([0x1d9126204])) (.tip ([0x1d9126204]))) (.tip
    ([0x1d9126204])))) (.fork (.fork (.fork (.tip ([0x499126204])) (.tip ([0x1d9126204]))) (.fork
    (.tip ([0x499126204])) (.tip ([0x1d9126204])))) (.fork (.fork (.tip ([0x1d9126204])) (.tip
    ([0x499126204]))) (.tip ([0x499126204])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d9126204])) (.tip ([0x499126204]))) (.fork (.tip ([0x1d9126204])) (.tip ([0x499126204]))))
    (.fork (.fork (.tip ([0x1d9126204])) (.tip ([0x1d9126204]))) (.tip ([0x1d9126204])))) (.fork
    (.fork (.fork (.tip ([0x499126204])) (.tip ([0x499126204]))) (.fork (.tip ([0x1d9126204])) (.tip
    ([0x499126204])))) (.fork (.fork (.tip ([0x1d9126204])) (.tip ([0x1d9126204]))) (.tip
    ([0x1d9126204]))))) (.fork (.fork (.fork (.fork (.tip ([0x499126204])) (.tip ([0x499126204])))
    (.fork (.tip ([0x1d9126204])) (.tip ([0x499126204])))) (.fork (.fork (.tip ([0x499126204]))
    (.tip ([0x1d9126204]))) (.tip ([0x499126204])))) (.fork (.fork (.fork (.tip ([0x1d9126204]))
    (.tip ([0x1d9126204]))) (.tip ([0x499126204]))) (.fork (.fork (.tip ([0x1d9126204])) (.tip
    ([0x1d9126204]))) (.tip ([0x1d9126204])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x499126204])) (.tip ([0x1d9126204]))) (.fork (.tip ([0x499126204])) (.tip
    ([0x1d9126204])))) (.fork (.fork (.tip ([0x499126204])) (.tip ([0x499126204]))) (.tip
    ([0x1d9126204])))) (.fork (.fork (.fork (.tip ([0x499126204])) (.tip ([0x1d9126204]))) (.fork
    (.tip ([0x499126204])) (.tip ([0x1d9126204])))) (.fork (.fork (.tip ([0x1d9126204])) (.tip
    ([0x499126204]))) (.tip ([0x1d9126204]))))) (.fork (.fork (.fork (.fork (.tip ([0x499126204]))
    (.tip ([0x1d9126204]))) (.fork (.tip ([0x1d9126204])) (.tip ([0x499126204])))) (.fork (.fork
    (.tip ([0x499126204])) (.tip ([0x1d9126204]))) (.tip ([0x1d9126204])))) (.fork (.fork (.fork
    (.tip ([0x499126204])) (.tip ([0x1d9126204]))) (.fork (.tip ([0x499126204])) (.tip
    ([0x499126204])))) (.fork (.fork (.tip ([0x1d9126204])) (.tip ([0x499126204]))) (.tip
    ([0x1d9126204])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d9126204])) (.tip
    ([0x499126204]))) (.fork (.tip ([0x499126204])) (.tip ([0x1d9126204])))) (.fork (.fork (.tip
    ([0x1d9126204])) (.tip ([0x499126204]))) (.tip ([0x1d9126204])))) (.fork (.fork (.fork (.tip
    ([0x1d9126204])) (.tip ([0x1d9126204]))) (.fork (.tip ([0x1d9126204])) (.tip ([0x499126204]))))
    (.fork (.fork (.tip ([0x499126204])) (.tip ([0x1d9126204]))) (.tip ([0x1d9126204]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x499126204])) (.tip ([0x499126204]))) (.fork (.tip
    ([0x1d9126204])) (.tip ([0x499126204])))) (.fork (.fork (.tip ([0x1d9126204])) (.tip
    ([0x1d9126204]))) (.tip ([0x1d9126204])))) (.fork (.fork (.fork (.tip ([0x499126204])) (.tip
    ([0x1d9126204]))) (.tip ([0x499126204]))) (.fork (.fork (.tip ([0x1d9126204])) (.tip
    ([0x1d9126204]))) (.tip ([0x1d9126204]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x499126204])) (.tip ([0x1d9126204]))) (.fork (.tip ([0x499126204])) (.tip ([0x1d9126204]))))
    (.fork (.fork (.tip ([0x499126204])) (.tip ([0x1d9126204]))) (.tip ([0x1d9126204])))) (.fork
    (.fork (.fork (.tip ([0x499126204])) (.tip ([0x499126204]))) (.fork (.tip ([0x1d9126204])) (.tip
    ([0x1d9126204])))) (.fork (.fork (.tip ([0x499126204])) (.tip ([0x1d9126204]))) (.tip
    ([0x499126204]))))) (.fork (.fork (.fork (.fork (.tip ([0x499126204])) (.tip ([0x499126204])))
    (.fork (.tip ([0x1d9126204])) (.tip ([0x1d9126204])))) (.fork (.fork (.tip ([0x1d9126204]))
    (.tip ([0x1d9126204]))) (.tip ([0x1d9126204])))) (.fork (.fork (.fork (.tip ([0x499126204]))
    (.tip ([0x1d9126204]))) (.fork (.tip ([0x499126204])) (.tip ([0x499126204])))) (.fork (.fork
    (.tip ([0x1d9126204])) (.tip ([0x1d9126204]))) (.tip ([0x1d9126204])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1d9126204])) (.tip ([0x499126204]))) (.fork (.tip ([0x1d9126204])) (.tip
    ([0x1d9126204])))) (.fork (.fork (.tip ([0x499126204])) (.tip ([0x1d9126204]))) (.tip
    ([0x1d9126204])))) (.fork (.fork (.fork (.tip ([0x1d9126204])) (.tip ([0x499126204]))) (.fork
    (.tip ([0x1d9126204])) (.tip ([0x1d9126204])))) (.fork (.fork (.tip ([0x1d9126204])) (.tip
    ([0x1d9126204]))) (.tip ([0x1d9126204]))))) (.fork (.fork (.fork (.fork (.tip ([0x499126204]))
    (.tip ([0x1d9126204]))) (.fork (.tip ([0x1d9126204])) (.tip ([0x499126204])))) (.fork (.fork
    (.tip ([0x1d9126204])) (.tip ([0x1d9126204]))) (.tip ([0x1d9126204])))) (.fork (.fork (.fork
    (.tip ([0x1d9126204])) (.tip ([0x1d9126204]))) (.tip ([0x499126204]))) (.fork (.fork (.tip
    ([0x499126204])) (.tip ([0x1d9126204]))) (.tip ([0x1d9126204])))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip
    311)) (.fork (.tip 158) (.tip 460))) (.fork (.fork (.tip 83) (.tip 388)) (.tip 241))) (.fork
    (.fork (.fork (.tip 41) (.tip 352)) (.fork (.tip 199) (.tip 500))) (.fork (.fork (.tip 121)
    (.tip 424)) (.tip 276)))) (.fork (.fork (.fork (.fork (.tip 19) (.tip 331)) (.fork (.tip 180)
    (.tip 478))) (.fork (.fork (.tip 103) (.tip 408)) (.tip 259))) (.fork (.fork (.fork (.tip 63)
    (.tip 371)) (.fork (.tip 217) (.tip 519))) (.fork (.fork (.tip 141) (.tip 441)) (.tip 294)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 11) (.tip 319)) (.fork (.tip 170) (.tip 468))) (.fork
    (.fork (.tip 94) (.tip 398)) (.tip 251))) (.fork (.fork (.fork (.tip 53) (.tip 361)) (.fork
    (.tip 209) (.tip 508))) (.fork (.fork (.tip 131) (.tip 433)) (.tip 286)))) (.fork (.fork (.fork
    (.fork (.tip 29) (.tip 341)) (.fork (.tip 190) (.tip 488))) (.fork (.fork (.tip 112) (.tip 416))
    (.tip 267))) (.fork (.fork (.fork (.tip 74) (.tip 380)) (.fork (.tip 229) (.tip 530))) (.fork
    (.fork (.tip 149) (.tip 452)) (.tip 303)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6)
    (.tip 315)) (.fork (.tip 164) (.tip 464))) (.fork (.fork (.tip 88) (.tip 394)) (.tip 246)))
    (.fork (.fork (.fork (.tip 47) (.tip 356)) (.fork (.tip 205) (.tip 504))) (.fork (.fork (.tip
    125) (.tip 429)) (.tip 280)))) (.fork (.fork (.fork (.fork (.tip 24) (.tip 336)) (.fork (.tip
    185) (.tip 484))) (.fork (.fork (.tip 108) (.tip 412)) (.tip 263))) (.fork (.fork (.fork (.tip
    68) (.tip 376)) (.fork (.tip 223) (.tip 525))) (.fork (.fork (.tip 145) (.tip 447)) (.tip
    298))))) (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 325)) (.fork (.tip 176) (.tip 473)))
    (.fork (.fork (.tip 98) (.tip 404)) (.tip 255))) (.fork (.fork (.fork (.tip 58) (.tip 365))
    (.fork (.tip 213) (.tip 514))) (.fork (.fork (.tip 137) (.tip 437)) (.tip 290)))) (.fork (.fork
    (.fork (.fork (.tip 35) (.tip 347)) (.fork (.tip 195) (.tip 494))) (.fork (.fork (.tip 116)
    (.tip 420)) (.tip 271))) (.fork (.fork (.fork (.tip 79) (.tip 384)) (.tip 235)) (.fork (.fork
    (.tip 153) (.tip 456)) (.tip 307))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    3) (.tip 313)) (.fork (.tip 161) (.tip 462))) (.fork (.fork (.tip 85) (.tip 391)) (.tip 244)))
    (.fork (.fork (.fork (.tip 44) (.tip 354)) (.fork (.tip 202) (.tip 502))) (.fork (.fork (.tip
    123) (.tip 426)) (.tip 278)))) (.fork (.fork (.fork (.fork (.tip 21) (.tip 334)) (.fork (.tip
    183) (.tip 481))) (.fork (.fork (.tip 105) (.tip 410)) (.tip 261))) (.fork (.fork (.fork (.tip
    65) (.tip 374)) (.fork (.tip 220) (.tip 522))) (.fork (.fork (.tip 143) (.tip 444)) (.tip
    296))))) (.fork (.fork (.fork (.fork (.fork (.tip 13) (.tip 322)) (.fork (.tip 173) (.tip 471)))
    (.fork (.fork (.tip 96) (.tip 401)) (.tip 253))) (.fork (.fork (.fork (.tip 56) (.tip 363))
    (.fork (.tip 211) (.tip 511))) (.fork (.fork (.tip 134) (.tip 435)) (.tip 288)))) (.fork (.fork
    (.fork (.fork (.tip 32) (.tip 344)) (.fork (.tip 193) (.tip 491))) (.fork (.fork (.tip 114)
    (.tip 418)) (.tip 269))) (.fork (.fork (.fork (.tip 76) (.tip 382)) (.tip 232)) (.fork (.fork
    (.tip 151) (.tip 454)) (.tip 305)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 8) (.tip
    317)) (.fork (.tip 167) (.tip 466))) (.fork (.fork (.tip 91) (.tip 396)) (.tip 249))) (.fork
    (.fork (.fork (.tip 50) (.tip 358)) (.fork (.tip 207) (.tip 506))) (.fork (.fork (.tip 128)
    (.tip 431)) (.tip 283)))) (.fork (.fork (.fork (.fork (.tip 26) (.tip 338)) (.fork (.tip 188)
    (.tip 486))) (.fork (.fork (.tip 110) (.tip 414)) (.tip 265))) (.fork (.fork (.fork (.tip 71)
    (.tip 378)) (.fork (.tip 226) (.tip 527))) (.fork (.fork (.tip 147) (.tip 450)) (.tip 301)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 17) (.tip 328)) (.fork (.tip 178) (.tip 476))) (.fork
    (.fork (.tip 100) (.tip 406)) (.tip 257))) (.fork (.fork (.fork (.tip 61) (.tip 368)) (.fork
    (.tip 215) (.tip 517))) (.fork (.fork (.tip 139) (.tip 439)) (.tip 292)))) (.fork (.fork (.fork
    (.fork (.tip 38) (.tip 350)) (.fork (.tip 197) (.tip 497))) (.fork (.fork (.tip 119) (.tip 422))
    (.tip 274))) (.fork (.fork (.fork (.tip 81) (.tip 386)) (.tip 238)) (.fork (.fork (.tip 155)
    (.tip 458)) (.tip 309)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2)
    (.tip 312)) (.fork (.tip 160) (.tip 461))) (.fork (.fork (.tip 84) (.tip 390)) (.tip 243)))
    (.fork (.fork (.fork (.tip 43) (.tip 353)) (.fork (.tip 201) (.tip 501))) (.fork (.fork (.tip
    122) (.tip 425)) (.tip 277)))) (.fork (.fork (.fork (.fork (.tip 20) (.tip 333)) (.fork (.tip
    182) (.tip 480))) (.fork (.fork (.tip 104) (.tip 409)) (.tip 260))) (.fork (.fork (.fork (.tip
    64) (.tip 373)) (.fork (.tip 219) (.tip 521))) (.fork (.fork (.tip 142) (.tip 443)) (.tip
    295))))) (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 321)) (.fork (.tip 172) (.tip 470)))
    (.fork (.fork (.tip 95) (.tip 400)) (.tip 252))) (.fork (.fork (.fork (.tip 55) (.tip 362))
    (.fork (.tip 210) (.tip 510))) (.fork (.fork (.tip 133) (.tip 434)) (.tip 287)))) (.fork (.fork
    (.fork (.fork (.tip 31) (.tip 343)) (.fork (.tip 192) (.tip 490))) (.fork (.fork (.tip 113)
    (.tip 417)) (.tip 268))) (.fork (.fork (.fork (.tip 75) (.tip 381)) (.fork (.tip 231) (.tip
    532))) (.fork (.fork (.tip 150) (.tip 453)) (.tip 304)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 7) (.tip 316)) (.fork (.tip 166) (.tip 465))) (.fork (.fork (.tip 90) (.tip 395))
    (.tip 248))) (.fork (.fork (.fork (.tip 49) (.tip 357)) (.fork (.tip 206) (.tip 505))) (.fork
    (.fork (.tip 127) (.tip 430)) (.tip 282)))) (.fork (.fork (.fork (.fork (.tip 25) (.tip 337))
    (.fork (.tip 187) (.tip 485))) (.fork (.fork (.tip 109) (.tip 413)) (.tip 264))) (.fork (.fork
    (.fork (.tip 70) (.tip 377)) (.fork (.tip 225) (.tip 526))) (.fork (.fork (.tip 146) (.tip 449))
    (.tip 300))))) (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 327)) (.fork (.tip 177) (.tip
    475))) (.fork (.fork (.tip 99) (.tip 405)) (.tip 256))) (.fork (.fork (.fork (.tip 60) (.tip
    367)) (.fork (.tip 214) (.tip 516))) (.fork (.fork (.tip 138) (.tip 438)) (.tip 291)))) (.fork
    (.fork (.fork (.fork (.tip 37) (.tip 349)) (.fork (.tip 196) (.tip 496))) (.fork (.fork (.tip
    118) (.tip 421)) (.tip 273))) (.fork (.fork (.fork (.tip 80) (.tip 385)) (.tip 237)) (.fork
    (.fork (.tip 154) (.tip 457)) (.tip 308))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 5) (.tip 314)) (.fork (.tip 163) (.tip 463))) (.fork (.fork (.tip 87) (.tip 393)) (.tip
    245))) (.fork (.fork (.fork (.tip 46) (.tip 355)) (.fork (.tip 204) (.tip 503))) (.fork (.fork
    (.tip 124) (.tip 428)) (.tip 279)))) (.fork (.fork (.fork (.fork (.tip 23) (.tip 335)) (.fork
    (.tip 184) (.tip 483))) (.fork (.fork (.tip 107) (.tip 411)) (.tip 262))) (.fork (.fork (.fork
    (.tip 67) (.tip 375)) (.fork (.tip 222) (.tip 524))) (.fork (.fork (.tip 144) (.tip 446)) (.tip
    297))))) (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip 324)) (.fork (.tip 175) (.tip 472)))
    (.fork (.fork (.tip 97) (.tip 403)) (.tip 254))) (.fork (.fork (.fork (.tip 57) (.tip 364))
    (.fork (.tip 212) (.tip 513))) (.fork (.fork (.tip 136) (.tip 436)) (.tip 289)))) (.fork (.fork
    (.fork (.fork (.tip 34) (.tip 346)) (.fork (.tip 194) (.tip 493))) (.fork (.fork (.tip 115)
    (.tip 419)) (.tip 270))) (.fork (.fork (.fork (.tip 78) (.tip 383)) (.tip 234)) (.fork (.fork
    (.tip 152) (.tip 455)) (.tip 306)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip
    318)) (.fork (.tip 169) (.tip 467))) (.fork (.fork (.tip 93) (.tip 397)) (.tip 250))) (.fork
    (.fork (.fork (.tip 52) (.tip 360)) (.fork (.tip 208) (.tip 507))) (.fork (.fork (.tip 130)
    (.tip 432)) (.tip 285)))) (.fork (.fork (.fork (.fork (.tip 28) (.tip 340)) (.fork (.tip 189)
    (.tip 487))) (.fork (.fork (.tip 111) (.tip 415)) (.tip 266))) (.fork (.fork (.fork (.tip 73)
    (.tip 379)) (.fork (.tip 228) (.tip 529))) (.fork (.fork (.tip 148) (.tip 451)) (.tip 302)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 330)) (.fork (.tip 179) (.tip 477))) (.fork
    (.fork (.tip 102) (.tip 407)) (.tip 258))) (.fork (.fork (.fork (.tip 62) (.tip 370)) (.fork
    (.tip 216) (.tip 518))) (.fork (.fork (.tip 140) (.tip 440)) (.tip 293)))) (.fork (.fork (.fork
    (.fork (.tip 40) (.tip 351)) (.fork (.tip 198) (.tip 499))) (.fork (.fork (.tip 120) (.tip 423))
    (.tip 275))) (.fork (.fork (.fork (.tip 82) (.tip 387)) (.tip 240)) (.fork (.fork (.tip 157)
    (.tip 459)) (.tip 310))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 6817)) (.tip 3280)) (.fork (.tip 1632) (.tip 5056))) (.fork (.fork (.tip
    784) (.tip 4225)) (.fork (.tip 2448) (.tip 5953)))) (.fork (.fork (.fork (.tip 416) (.tip 3744))
    (.fork (.tip 2064) (.tip 5504))) (.fork (.fork (.tip 1184) (.tip 4608)) (.fork (.tip 2881) (.tip
    6416))))) (.fork (.fork (.fork (.fork (.fork (.tip 208) (.tip 7009)) (.tip 3521)) (.fork (.tip
    1840) (.tip 5264))) (.fork (.fork (.tip 976) (.tip 4416)) (.fork (.tip 2672) (.tip 6208))))
    (.fork (.fork (.fork (.tip 577) (.tip 3984)) (.fork (.tip 2240) (.tip 5744))) (.fork (.fork
    (.tip 1408) (.tip 4832)) (.fork (.tip 3056) (.tip 6608)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 96) (.tip 6913)) (.tip 3408)) (.fork (.tip 1712) (.tip 5153))) (.fork (.fork (.tip
    865) (.tip 4320)) (.fork (.tip 2561) (.tip 6080)))) (.fork (.fork (.fork (.tip 496) (.tip 3872))
    (.fork (.tip 2145) (.tip 5632))) (.fork (.fork (.tip 1296) (.tip 4720)) (.fork (.tip 2976) (.tip
    6528))))) (.fork (.fork (.fork (.fork (.tip 320) (.tip 3648)) (.fork (.tip 1968) (.tip 5376)))
    (.fork (.fork (.tip 1088) (.tip 4512)) (.fork (.tip 2800) (.tip 6320)))) (.fork (.fork (.fork
    (.tip 672) (.tip 4112)) (.fork (.tip 2352) (.tip 5872))) (.fork (.fork (.tip 1520) (.tip 4928))
    (.fork (.tip 3152) (.tip 6720))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 33)
    (.tip 6864)) (.tip 3344)) (.fork (.tip 1665) (.tip 5120))) (.fork (.fork (.tip 832) (.tip 4272))
    (.fork (.tip 2512) (.tip 6016)))) (.fork (.fork (.fork (.tip 449) (.tip 3808)) (.fork (.tip
    2112) (.tip 5568))) (.fork (.fork (.tip 1248) (.tip 4672)) (.fork (.tip 2928) (.tip 6464)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 272) (.tip 7056)) (.tip 3584)) (.fork (.tip 1904) (.tip
    5312))) (.fork (.fork (.tip 1040) (.tip 4464)) (.fork (.tip 2736) (.tip 6272)))) (.fork (.fork
    (.fork (.tip 624) (.tip 4048)) (.fork (.tip 2304) (.tip 5808))) (.fork (.fork (.tip 1472) (.tip
    4865)) (.fork (.tip 3104) (.tip 6656)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 144)
    (.tip 6960)) (.tip 3472)) (.fork (.tip 1776) (.tip 5216))) (.fork (.fork (.tip 928) (.tip 4353))
    (.fork (.tip 2608) (.tip 6144)))) (.fork (.fork (.fork (.tip 544) (.tip 3920)) (.fork (.tip
    2192) (.tip 5680))) (.fork (.fork (.tip 1344) (.tip 4784)) (.fork (.tip 3009) (.tip 6561)))))
    (.fork (.fork (.fork (.fork (.tip 368) (.tip 3681)) (.fork (.tip 2017) (.tip 5440))) (.fork
    (.fork (.tip 1121) (.tip 4545)) (.fork (.tip 2848) (.tip 6368)))) (.fork (.fork (.fork (.tip
    720) (.tip 4176)) (.fork (.tip 2400) (.tip 5920))) (.fork (.fork (.tip 1584) (.tip 4992)) (.fork
    (.tip 3216) (.tip 6784)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16)
    (.tip 6848)) (.tip 3312)) (.fork (.tip 1648) (.tip 5088))) (.fork (.fork (.tip 801) (.tip 4256))
    (.fork (.tip 2480) (.tip 5984)))) (.fork (.fork (.fork (.tip 432) (.tip 3776)) (.fork (.tip
    2081) (.tip 5536))) (.fork (.fork (.tip 1216) (.tip 4640)) (.fork (.tip 2912) (.tip 6433)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 240) (.tip 7040)) (.tip 3552)) (.fork (.tip 1872) (.tip
    5281))) (.fork (.fork (.tip 1008) (.tip 4448)) (.fork (.tip 2704) (.tip 6240)))) (.fork (.fork
    (.fork (.tip 608) (.tip 4016)) (.fork (.tip 2272) (.tip 5776))) (.fork (.fork (.tip 1440) (.tip
    4848)) (.fork (.tip 3073) (.tip 6625)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112)
    (.tip 6944)) (.tip 3440)) (.fork (.tip 1744) (.tip 5184))) (.fork (.fork (.tip 896) (.tip 4336))
    (.fork (.tip 2592) (.tip 6112)))) (.fork (.fork (.fork (.tip 513) (.tip 3904)) (.fork (.tip
    2176) (.tip 5664))) (.fork (.fork (.tip 1313) (.tip 4752)) (.fork (.tip 2992) (.tip 6544)))))
    (.fork (.fork (.fork (.fork (.tip 352) (.tip 3664)) (.fork (.tip 2000) (.tip 5408))) (.fork
    (.fork (.tip 1104) (.tip 4528)) (.fork (.tip 2817) (.tip 6337)))) (.fork (.fork (.fork (.tip
    704) (.tip 4144)) (.fork (.tip 2369) (.tip 5889))) (.fork (.fork (.tip 1552) (.tip 4960)) (.fork
    (.tip 3184) (.tip 6752))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip
    6896)) (.tip 3376)) (.fork (.tip 1696) (.tip 5136))) (.fork (.fork (.tip 848) (.tip 4289))
    (.fork (.tip 2544) (.tip 6048)))) (.fork (.fork (.fork (.tip 480) (.tip 3840)) (.fork (.tip
    2128) (.tip 5600))) (.fork (.fork (.tip 1264) (.tip 4704)) (.fork (.tip 2945) (.tip 6496)))))
    (.fork (.fork (.fork (.fork (.tip 289) (.tip 3616)) (.fork (.tip 1936) (.tip 5344))) (.fork
    (.fork (.tip 1057) (.tip 4481)) (.fork (.tip 2768) (.tip 6288)))) (.fork (.fork (.fork (.tip
    641) (.tip 4080)) (.fork (.tip 2320) (.tip 5840))) (.fork (.fork (.tip 1488) (.tip 4896)) (.fork
    (.tip 3136) (.tip 6688)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 176) (.tip 6992))
    (.tip 3504)) (.fork (.tip 1808) (.tip 5248))) (.fork (.fork (.tip 944) (.tip 4384)) (.fork (.tip
    2640) (.tip 6176)))) (.fork (.fork (.fork (.tip 560) (.tip 3952)) (.fork (.tip 2209) (.tip
    5712))) (.fork (.fork (.tip 1376) (.tip 4801)) (.fork (.tip 3040) (.tip 6592))))) (.fork (.fork
    (.fork (.fork (.tip 385) (.tip 3712)) (.fork (.tip 2048) (.tip 5472))) (.fork (.fork (.tip 1152)
    (.tip 4576)) (.fork (.tip 2864) (.tip 6400)))) (.fork (.fork (.fork (.tip 752) (.tip 4208))
    (.fork (.tip 2432) (.tip 5936))) (.fork (.fork (.tip 1601) (.tip 5024)) (.fork (.tip 3248) (.tip
    6800))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip
    6832)) (.tip 3296)) (.fork (.tip 1633) (.tip 5072))) (.fork (.fork (.tip 800) (.tip 4240))
    (.fork (.tip 2464) (.tip 5968)))) (.fork (.fork (.fork (.tip 417) (.tip 3760)) (.fork (.tip
    2080) (.tip 5520))) (.fork (.fork (.tip 1200) (.tip 4624)) (.fork (.tip 2896) (.tip 6432)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip 7024)) (.tip 3536)) (.fork (.tip 1856) (.tip
    5280))) (.fork (.fork (.tip 992) (.tip 4432)) (.fork (.tip 2688) (.tip 6224)))) (.fork (.fork
    (.fork (.tip 592) (.tip 4000)) (.fork (.tip 2256) (.tip 5760))) (.fork (.fork (.tip 1424) (.tip
    4833)) (.fork (.tip 3072) (.tip 6624)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 97)
    (.tip 6928)) (.tip 3424)) (.fork (.tip 1728) (.tip 5168))) (.fork (.fork (.tip 880) (.tip 4321))
    (.fork (.tip 2576) (.tip 6096)))) (.fork (.fork (.fork (.tip 512) (.tip 3888)) (.fork (.tip
    2160) (.tip 5648))) (.fork (.fork (.tip 1312) (.tip 4736)) (.fork (.tip 2977) (.tip 6529)))))
    (.fork (.fork (.fork (.fork (.tip 336) (.tip 3649)) (.fork (.tip 1984) (.tip 5392))) (.fork
    (.fork (.tip 1089) (.tip 4513)) (.fork (.tip 2816) (.tip 6336)))) (.fork (.fork (.fork (.tip
    688) (.tip 4128)) (.fork (.tip 2368) (.tip 5888))) (.fork (.fork (.tip 1536) (.tip 4944)) (.fork
    (.tip 3168) (.tip 6736))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip
    6880)) (.tip 3360)) (.fork (.tip 1680) (.tip 5121))) (.fork (.fork (.tip 833) (.tip 4288))
    (.fork (.tip 2528) (.tip 6032)))) (.fork (.fork (.fork (.tip 464) (.tip 3824)) (.fork (.tip
    2113) (.tip 5584))) (.fork (.fork (.tip 1249) (.tip 4688)) (.fork (.tip 2944) (.tip 6480)))))
    (.fork (.fork (.fork (.fork (.tip 288) (.tip 3600)) (.fork (.tip 1920) (.tip 5328))) (.fork
    (.fork (.tip 1056) (.tip 4480)) (.fork (.tip 2752) (.tip 6273)))) (.fork (.fork (.fork (.tip
    640) (.tip 4064)) (.fork (.tip 2305) (.tip 5824))) (.fork (.fork (.tip 1473) (.tip 4880)) (.fork
    (.tip 3120) (.tip 6672)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip 6976))
    (.tip 3488)) (.fork (.tip 1792) (.tip 5232))) (.fork (.fork (.tip 929) (.tip 4368)) (.fork (.tip
    2624) (.tip 6160)))) (.fork (.fork (.fork (.tip 545) (.tip 3936)) (.fork (.tip 2208) (.tip
    5696))) (.fork (.fork (.tip 1360) (.tip 4800)) (.fork (.tip 3024) (.tip 6576))))) (.fork (.fork
    (.fork (.fork (.tip 384) (.tip 3696)) (.fork (.tip 2032) (.tip 5456))) (.fork (.fork (.tip 1136)
    (.tip 4560)) (.fork (.tip 2849) (.tip 6384)))) (.fork (.fork (.fork (.tip 736) (.tip 4192))
    (.fork (.tip 2416) (.tip 5921))) (.fork (.fork (.tip 1600) (.tip 5008)) (.fork (.tip 3232) (.tip
    6785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip 6849))
    (.tip 3328)) (.fork (.tip 1664) (.tip 5104))) (.fork (.fork (.tip 816) (.tip 4257)) (.fork (.tip
    2496) (.tip 6000)))) (.fork (.fork (.fork (.tip 448) (.tip 3792)) (.fork (.tip 2096) (.tip
    5552))) (.fork (.fork (.tip 1232) (.tip 4656)) (.fork (.tip 2913) (.tip 6448))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 256) (.tip 7041)) (.tip 3568)) (.fork (.tip 1888) (.tip 5296)))
    (.fork (.fork (.tip 1024) (.tip 4449)) (.fork (.tip 2720) (.tip 6256)))) (.fork (.fork (.fork
    (.tip 609) (.tip 4032)) (.fork (.tip 2288) (.tip 5792))) (.fork (.fork (.tip 1456) (.tip 4864))
    (.fork (.tip 3088) (.tip 6640)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 128) (.tip
    6945)) (.tip 3456)) (.fork (.tip 1760) (.tip 5200))) (.fork (.fork (.tip 912) (.tip 4352))
    (.fork (.tip 2593) (.tip 6128)))) (.fork (.fork (.fork (.tip 528) (.tip 3905)) (.fork (.tip
    2177) (.tip 5665))) (.fork (.fork (.tip 1328) (.tip 4768)) (.fork (.tip 3008) (.tip 6560)))))
    (.fork (.fork (.fork (.fork (.tip 353) (.tip 3680)) (.fork (.tip 2016) (.tip 5424))) (.fork
    (.fork (.tip 1120) (.tip 4544)) (.fork (.tip 2832) (.tip 6352)))) (.fork (.fork (.fork (.tip
    705) (.tip 4160)) (.fork (.tip 2384) (.tip 5904))) (.fork (.fork (.tip 1568) (.tip 4976)) (.fork
    (.tip 3200) (.tip 6768))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip
    6912)) (.tip 3392)) (.fork (.tip 1697) (.tip 5152))) (.fork (.fork (.tip 864) (.tip 4304))
    (.fork (.tip 2560) (.tip 6064)))) (.fork (.fork (.fork (.tip 481) (.tip 3856)) (.fork (.tip
    2144) (.tip 5616))) (.fork (.fork (.tip 1280) (.tip 4705)) (.fork (.tip 2960) (.tip 6512)))))
    (.fork (.fork (.fork (.fork (.tip 304) (.tip 3632)) (.fork (.tip 1952) (.tip 5360))) (.fork
    (.fork (.tip 1072) (.tip 4496)) (.fork (.tip 2784) (.tip 6304)))) (.fork (.fork (.fork (.tip
    656) (.tip 4096)) (.fork (.tip 2336) (.tip 5856))) (.fork (.fork (.tip 1504) (.tip 4912)) (.fork
    (.tip 3137) (.tip 6704)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 192) (.tip 7008))
    (.tip 3520)) (.fork (.tip 1824) (.tip 5249))) (.fork (.fork (.tip 960) (.tip 4400)) (.fork (.tip
    2656) (.tip 6192)))) (.fork (.fork (.fork (.tip 576) (.tip 3968)) (.fork (.tip 2224) (.tip
    5728))) (.fork (.fork (.tip 1392) (.tip 4816)) (.fork (.tip 3041) (.tip 6593))))) (.fork (.fork
    (.fork (.fork (.tip 400) (.tip 3728)) (.fork (.tip 2049) (.tip 5488))) (.fork (.fork (.tip 1168)
    (.tip 4592)) (.fork (.tip 2880) (.tip 6401)))) (.fork (.fork (.fork (.tip 768) (.tip 4224))
    (.fork (.tip 2433) (.tip 5952))) (.fork (.fork (.tip 1616) (.tip 5040)) (.fork (.tip 3264) (.tip
    6816)))))))))) σ)
  numSlots := 533
  kept := Store.get step36Kept
  numPivots := 138
  pivot := Store.get step36Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 37) (.tip 266)) (.tip 345)) (.fork (.tip 361) (.tip 555))) (.fork (.fork (.tip 90)
    (.tip 245)) (.fork (.tip 188) (.tip 167)))) (.fork (.fork (.fork (.tip 169) (.tip 399)) (.fork
    (.tip 17) (.tip 25))) (.fork (.fork (.tip 126) (.tip 507)) (.fork (.tip 8) (.tip 717))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 33) (.tip 765)) (.tip 375)) (.fork (.tip 210) (.tip 194)))
    (.fork (.fork (.tip 105) (.tip 480)) (.fork (.tip 297) (.tip 322)))) (.fork (.fork (.fork (.tip
    75) (.tip 432)) (.fork (.tip 249) (.tip 639))) (.fork (.fork (.tip 153) (.tip 112)) (.fork (.tip
    83) (.tip 365)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 67) (.tip 239)) (.tip 363))
    (.fork (.tip 263) (.tip 353))) (.fork (.fork (.tip 176) (.tip 388)) (.fork (.tip 282) (.tip
    311)))) (.fork (.fork (.fork (.tip 182) (.tip 420)) (.fork (.tip 314) (.tip 334))) (.fork (.fork
    (.tip 141) (.tip 392)) (.fork (.tip 196) (.tip 142))))) (.fork (.fork (.fork (.fork (.tip 199)
    (.tip 160)) (.fork (.tip 228) (.tip 191))) (.fork (.fork (.tip 28) (.tip 145)) (.fork (.tip 318)
    (.tip 705)))) (.fork (.fork (.fork (.tip 337) (.tip 447)) (.fork (.tip 261) (.tip 657))) (.fork
    (.fork (.tip 168) (.tip 178)) (.fork (.tip 173) (.tip 744))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 3) (.tip 71)) (.tip 354)) (.fork (.tip 383) (.tip 346))) (.fork
    (.fork (.tip 223) (.tip 377)) (.fork (.tip 276) (.tip 666)))) (.fork (.fork (.fork (.tip 23)
    (.tip 411)) (.fork (.tip 310) (.tip 615))) (.fork (.fork (.tip 256) (.tip 519)) (.fork (.tip 47)
    (.tip 281))))) (.fork (.fork (.fork (.fork (.fork (.tip 45) (.tip 62)) (.tip 1)) (.fork (.tip
    219) (.tip 109))) (.fork (.fork (.tip 111) (.tip 125)) (.fork (.tip 309) (.tip 154)))) (.fork
    (.fork (.fork (.tip 152) (.tip 441)) (.fork (.tip 298) (.tip 648))) (.fork (.fork (.tip 73)
    (.tip 534)) (.fork (.tip 324) (.tip 349)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    21) (.tip 386)) (.tip 369)) (.fork (.tip 198) (.tip 573))) (.fork (.fork (.tip 175) (.tip 395))
    (.fork (.tip 320) (.tip 681)))) (.fork (.fork (.fork (.tip 55) (.tip 14)) (.fork (.tip 269)
    (.tip 53))) (.fork (.fork (.tip 211) (.tip 531)) (.fork (.tip 212) (.tip 338))))) (.fork (.fork
    (.fork (.fork (.tip 57) (.tip 128)) (.fork (.tip 237) (.tip 597))) (.fork (.fork (.tip 356)
    (.tip 498)) (.fork (.tip 19) (.tip 711)))) (.fork (.fork (.fork (.tip 140) (.tip 459)) (.fork
    (.tip 406) (.tip 130))) (.fork (.fork (.tip 180) (.tip 352)) (.fork (.tip 336) (.tip 367))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 38) (.tip 70)) (.tip 348)) (.fork
    (.tip 362) (.tip 561))) (.fork (.fork (.tip 93) (.tip 376)) (.fork (.tip 270) (.tip 331))))
    (.fork (.fork (.fork (.tip 69) (.tip 405)) (.fork (.tip 240) (.tip 609))) (.fork (.fork (.tip
    132) (.tip 513)) (.fork (.tip 46) (.tip 278))))) (.fork (.fork (.fork (.fork (.fork (.tip 39)
    (.tip 61)) (.tip 226)) (.fork (.tip 213) (.tip 582))) (.fork (.fork (.tip 108) (.tip 124))
    (.fork (.tip 303) (.tip 693)))) (.fork (.fork (.fork (.tip 151) (.tip 435)) (.fork (.tip 255)
    (.tip 645))) (.fork (.fork (.tip 133) (.tip 113)) (.fork (.tip 86) (.tip 732)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 68) (.tip 385)) (.tip 366)) (.fork (.tip 192) (.tip 265)))
    (.fork (.fork (.tip 232) (.tip 389)) (.fork (.tip 319) (.tip 394)))) (.fork (.fork (.fork (.tip
    200) (.tip 13)) (.fork (.tip 268) (.tip 52))) (.fork (.fork (.tip 144) (.tip 525)) (.fork (.tip
    197) (.tip 143))))) (.fork (.fork (.fork (.fork (.tip 190) (.tip 161)) (.fork (.tip 234) (.tip
    101))) (.fork (.fork (.tip 29) (.tip 146)) (.fork (.tip 335) (.tip 708)))) (.fork (.fork (.fork
    (.tip 139) (.tip 453)) (.fork (.tip 293) (.tip 26))) (.fork (.fork (.tip 174) (.tip 543)) (.fork
    (.tip 333) (.tip 403))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip
    759)) (.tip 357)) (.fork (.tip 262) (.tip 347))) (.fork (.fork (.tip 224) (.tip 401)) (.fork
    (.tip 279) (.tip 313)))) (.fork (.fork (.fork (.tip 181) (.tip 400)) (.fork (.tip 246) (.tip
    621))) (.fork (.fork (.tip 257) (.tip 391)) (.fork (.tip 119) (.tip 723))))) (.fork (.fork
    (.fork (.fork (.tip 48) (.tip 387)) (.fork (.tip 225) (.tip 127))) (.fork (.fork (.tip 114)
    (.tip 489)) (.fork (.tip 315) (.tip 155)))) (.fork (.fork (.fork (.tip 227) (.tip 444)) (.fork
    (.tip 299) (.tip 651))) (.fork (.fork (.tip 74) (.tip 79)) (.fork (.tip 172) (.tip 738))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 762)) (.tip 372)) (.fork (.tip 204)
    (.tip 193))) (.fork (.fork (.tip 413) (.tip 474)) (.fork (.tip 291) (.tip 355)))) (.fork (.fork
    (.fork (.tip 56) (.tip 429)) (.fork (.tip 242) (.tip 633))) (.fork (.fork (.tip 59) (.tip 374))
    (.fork (.tip 82) (.tip 364))))) (.fork (.fork (.fork (.fork (.tip 60) (.tip 393)) (.fork (.tip
    16) (.tip 358))) (.fork (.fork (.tip 120) (.tip 501)) (.fork (.tip 20) (.tip 280)))) (.fork
    (.fork (.fork (.tip 87) (.tip 465)) (.fork (.tip 187) (.tip 131))) (.fork (.fork (.tip 183)
    (.tip 241)) (.fork (.tip 339) (.tip 368))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 0) (.tip 149)) (.tip 247)) (.fork (.tip 236) (.tip 558))) (.fork
    (.fork (.tip 100) (.tip 95)) (.fork (.tip 267) (.tip 206)))) (.fork (.fork (.fork (.tip 66)
    (.tip 402)) (.fork (.tip 397) (.tip 606))) (.fork (.fork (.tip 129) (.tip 510)) (.fork (.tip
    104) (.tip 34))))) (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip 44)) (.tip 378)) (.fork
    (.tip 166) (.tip 97))) (.fork (.fork (.tip 379) (.tip 483)) (.fork (.tip 300) (.tip 690))))
    (.fork (.fork (.fork (.tip 78) (.tip 290)) (.fork (.tip 252) (.tip 642))) (.fork (.fork (.tip
    156) (.tip 80)) (.fork (.tip 10) (.tip 328)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    15) (.tip 218)) (.tip 7)) (.fork (.tip 189) (.tip 275))) (.fork (.fork (.tip 116) (.tip 471))
    (.fork (.tip 285) (.tip 675)))) (.fork (.fork (.fork (.tip 271) (.tip 423)) (.fork (.tip 317)
    (.tip 627))) (.fork (.fork (.tip 229) (.tip 382)) (.fork (.tip 371) (.tip 729))))) (.fork (.fork
    (.fork (.fork (.tip 51) (.tip 110)) (.fork (.tip 231) (.tip 591))) (.fork (.fork (.tip 117)
    (.tip 495)) (.fork (.tip 163) (.tip 184)))) (.fork (.fork (.fork (.tip 81) (.tip 450)) (.fork
    (.tip 304) (.tip 208))) (.fork (.fork (.tip 171) (.tip 540)) (.fork (.tip 89) (.tip 747)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 756)) (.tip 373)) (.fork (.tip
    302) (.tip 567))) (.fork (.fork (.tip 248) (.tip 295)) (.fork (.tip 238) (.tip 669)))) (.fork
    (.fork (.fork (.tip 65) (.tip 414)) (.fork (.tip 243) (.tip 618))) (.fork (.fork (.tip 233)
    (.tip 522)) (.fork (.tip 157) (.tip 720))))) (.fork (.fork (.fork (.fork (.tip 91) (.tip 384))
    (.fork (.tip 222) (.tip 585))) (.fork (.fork (.tip 220) (.tip 88)) (.fork (.tip 312) (.tip
    699)))) (.fork (.fork (.fork (.tip 121) (.tip 137)) (.fork (.tip 350) (.tip 409))) (.fork (.fork
    (.tip 162) (.tip 77)) (.fork (.tip 327) (.tip 735)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 24) (.tip 370)) (.tip 85)) (.fork (.tip 201) (.tip 576))) (.fork (.fork (.tip 102)
    (.tip 260)) (.fork (.tip 288) (.tip 684)))) (.fork (.fork (.fork (.tip 134) (.tip 426)) (.fork
    (.tip 250) (.tip 630))) (.fork (.fork (.tip 147) (.tip 214)) (.fork (.tip 32) (.tip 344)))))
    (.fork (.fork (.fork (.fork (.tip 22) (.tip 5)) (.fork (.tip 287) (.tip 600))) (.fork (.fork
    (.tip 284) (.tip 107)) (.fork (.tip 254) (.tip 714)))) (.fork (.fork (.fork (.tip 84) (.tip
    462)) (.fork (.tip 264) (.tip 660))) (.fork (.fork (.tip 202) (.tip 549)) (.fork (.tip 118)
    (.tip 404)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 58) (.tip 753))
    (.tip 351)) (.fork (.tip 301) (.tip 564))) (.fork (.fork (.tip 96) (.tip 468)) (.fork (.tip 273)
    (.tip 663)))) (.fork (.fork (.fork (.tip 64) (.tip 408)) (.fork (.tip 398) (.tip 612))) (.fork
    (.fork (.tip 135) (.tip 516)) (.fork (.tip 50) (.tip 35))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 42) (.tip 768)) (.tip 381)) (.fork (.tip 216) (.tip 98))) (.fork (.fork (.tip 340) (.tip
    486)) (.fork (.tip 306) (.tip 696)))) (.fork (.fork (.fork (.tip 2) (.tip 438)) (.fork (.tip
    258) (.tip 277))) (.fork (.fork (.tip 159) (.tip 76)) (.fork (.tip 11) (.tip 329)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 410)) (.tip 49)) (.fork (.tip 195) (.tip
    570))) (.fork (.fork (.tip 99) (.tip 259)) (.fork (.tip 308) (.tip 678)))) (.fork (.fork (.fork
    (.tip 272) (.tip 179)) (.fork (.tip 332) (.tip 170))) (.fork (.fork (.tip 230) (.tip 528))
    (.fork (.tip 31) (.tip 343))))) (.fork (.fork (.fork (.fork (.tip 54) (.tip 4)) (.fork (.tip
    286) (.tip 594))) (.fork (.fork (.tip 283) (.tip 106)) (.fork (.tip 164) (.tip 185)))) (.fork
    (.fork (.fork (.tip 341) (.tip 456)) (.fork (.tip 305) (.tip 209))) (.fork (.fork (.tip 177)
    (.tip 546)) (.fork (.tip 325) (.tip 750))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 12) (.tip 217)) (.tip 360)) (.fork (.tip 186) (.tip 274))) (.fork (.fork (.tip 115) (.tip
    296)) (.fork (.tip 289) (.tip 672)))) (.fork (.fork (.fork (.tip 72) (.tip 417)) (.fork (.tip
    316) (.tip 624))) (.fork (.fork (.tip 138) (.tip 359)) (.fork (.tip 158) (.tip 726))))) (.fork
    (.fork (.fork (.fork (.tip 92) (.tip 390)) (.fork (.tip 235) (.tip 588))) (.fork (.fork (.tip
    221) (.tip 492)) (.fork (.tip 253) (.tip 702)))) (.fork (.fork (.fork (.tip 122) (.tip 41))
    (.fork (.tip 292) (.tip 654))) (.fork (.fork (.tip 165) (.tip 537)) (.fork (.tip 330) (.tip
    741)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip 43)) (.tip 136)) (.fork
    (.tip 207) (.tip 579))) (.fork (.fork (.tip 244) (.tip 477)) (.fork (.tip 294) (.tip 687))))
    (.fork (.fork (.fork (.tip 40) (.tip 307)) (.fork (.tip 251) (.tip 636))) (.fork (.fork (.tip
    150) (.tip 215)) (.fork (.tip 321) (.tip 380))))) (.fork (.fork (.fork (.fork (.tip 63) (.tip
    396)) (.fork (.tip 323) (.tip 603))) (.fork (.fork (.tip 123) (.tip 504)) (.fork (.tip 103)
    (.tip 407)))) (.fork (.fork (.fork (.tip 412) (.tip 94)) (.fork (.tip 326) (.tip 205))) (.fork
    (.fork (.tip 203) (.tip 552)) (.fork (.tip 342) (.tip 148)))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.tip ([0x4b93124488928e88])))) (.fork
    (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.tip ([0x4b931244a8920e88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.fork
    (.tip ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.tip ([0x4b931244a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88]))) (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88])))
    (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b93124488928e88])))) (.fork
    (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b93124488928e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.tip ([0x4b93124488928e88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.fork
    (.tip ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88]))) (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88]))) (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b93124488928e88])))) (.fork
    (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip
    ([0x4b93124488928e88]))) (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip
    ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88]))) (.tip ([0x4b931244a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.tip ([0x4b931244a8920e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.tip ([0x4b931244a8920e88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.fork
    (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.tip ([0x4b931244a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88]))) (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.tip
    ([0x4b93124488928e88]))) (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip
    ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88]))) (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b93124488928e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88]))) (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.fork
    (.tip ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88]))) (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip ([0x4b931244a8920e88]))) (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b93124488928e88])))) (.fork (.fork (.tip
    ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x4b931244a8920e88])) (.tip ([0x4b931244a8920e88]))) (.tip
    ([0x4b93124488928e88]))) (.fork (.fork (.tip ([0x4b93124488928e88])) (.tip
    ([0x4b931244a8920e88]))) (.tip ([0x4b931244a8920e88]))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.tip ([0x44932e4488928e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.tip ([0x44932e44a8920e88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.fork
    (.tip ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.tip ([0x44932e44a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88]))) (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88])))
    (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e4488928e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e4488928e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.tip ([0x44932e4488928e88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.fork
    (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88]))) (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88]))) (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e4488928e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip
    ([0x44932e4488928e88]))) (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip
    ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88]))) (.tip ([0x44932e44a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.tip ([0x44932e44a8920e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.tip ([0x44932e44a8920e88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.fork
    (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.tip ([0x44932e44a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88]))) (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.tip
    ([0x44932e4488928e88]))) (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip
    ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88]))) (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e4488928e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88]))) (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.fork
    (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88]))) (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip ([0x44932e44a8920e88]))) (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e4488928e88])))) (.fork (.fork (.tip
    ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88])))) (.fork
    (.fork (.fork (.tip ([0x44932e44a8920e88])) (.tip ([0x44932e44a8920e88]))) (.tip
    ([0x44932e4488928e88]))) (.fork (.fork (.tip ([0x44932e4488928e88])) (.tip
    ([0x44932e44a8920e88]))) (.tip ([0x44932e44a8920e88])))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.tip ([0x4a932ce84]))) (.fork (.tip
    ([0x4a932ce84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84]))))) (.fork (.fork (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4a932ce84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip
    ([0x4a932ce84])) (.tip ([0x4a932ce84])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b9328e84]))
    (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84])))) (.fork (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4a932ce84]))))) (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork
    (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4a932ce84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4a932ce84])))) (.fork (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84]))) (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4a932ce84]))))) (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4a932ce84]))) (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84])))) (.fork (.fork (.tip
    ([0x4a932ce84])) (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4b9328e84])))))) (.fork (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84])))
    (.fork (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip ([0x4b9328e84]))
    (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))))) (.fork (.fork
    (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84]))) (.fork (.tip
    ([0x4a932ce84])) (.tip ([0x4b9328e84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84]))))
    (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4a932ce84]))))) (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4a932ce84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84]))) (.fork (.tip
    ([0x4a932ce84])) (.tip ([0x4b9328e84]))))) (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84])))) (.fork (.fork (.tip
    ([0x4a932ce84])) (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4a932ce84]))))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4a932ce84]))) (.fork (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84])))))
    (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip
    ([0x4a932ce84])) (.tip ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4a932ce84]))) (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4a932ce84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84]))) (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4a932ce84]))))) (.fork (.fork (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84])))) (.fork (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4a932ce84]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x4b9328e84]))
    (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84])))) (.fork (.fork
    (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4a932ce84]))))) (.fork (.fork (.fork (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84]))) (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4a932ce84]))) (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4a932ce84])))) (.fork (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84]))) (.fork (.tip
    ([0x4a932ce84])) (.tip ([0x4b9328e84]))))) (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4a932ce84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4a932ce84]))))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip
    ([0x4a932ce84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84])))))
    (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84]))) (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84]))) (.fork (.tip
    ([0x4a932ce84])) (.tip ([0x4b9328e84]))))) (.fork (.fork (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4a932ce84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip
    ([0x4a932ce84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84])))))
    (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84]))) (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4a932ce84]))) (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84]))) (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4a932ce84]))))) (.fork (.fork (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4a932ce84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4b9328e84]))))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84])))) (.fork (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4a932ce84])) (.tip ([0x4b9328e84])))))
    (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84]))) (.fork (.tip
    ([0x4a932ce84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4a932ce84]))) (.fork (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84])))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4a932ce84])) (.tip ([0x4a932ce84]))) (.fork (.tip
    ([0x4a932ce84])) (.tip ([0x4b9328e84]))))) (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4a932ce84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4a932ce84])))) (.fork (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4a932ce84])) (.tip
    ([0x4b9328e84])))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84]))
    (.tip ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84]))
    (.tip ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84]))
    (.tip ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))))) (.fork (.fork (.fork (.tip ([0x4b9328e84]))
    (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84])))) (.fork (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))))
    (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))))) (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.tip ([0x4b9328e84]))) (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))))) (.fork (.fork (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.tip ([0x4b9328e84]))) (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.tip ([0x4b9328e84]))) (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.tip ([0x4b9328e84]))) (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))))) (.fork (.fork (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84]))
    (.tip ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))))) (.fork (.fork (.fork (.tip ([0x4b9328e84]))
    (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84])))) (.fork (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))))
    (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))))) (.fork (.fork (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))) (.fork
    (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84])))) (.fork (.fork (.tip ([0x4b9328e84])) (.tip
    ([0x4b9328e84]))) (.fork (.tip ([0x4b9328e84])) (.tip ([0x4b9328e84]))))))))) i)

/-- The stage with 37 crossings scanned. -/
noncomputable def stage37 : Stage :=
  readStage 37 257 12 [68, 72, 66, 70, 71, 58, 69, 62, 64, 67, 27, 65, 60, 63,
  56, 61, 42, 59, 52, 57, 46, 54, 55, 40, 53, 49, 50, 51, 21, 48, 44, 47, 14, 45, 36, 43, 38, 41,
  34, 39, 32, 37, 0, 35, 30, 33, 9, 31, 24, 28, 23, 26, 17, 25, 20, 22, 19, 3, 18, 5, 16, 12, 15,
  10, 13, 6, 11, 4, 8, 1, 2, 7] [(1, 7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12),
  (13, 5), (12, 14), (15, 3), (5, 17), (16, 14), (3, 19), (18, 14), (19, 21), (20, 22), (22, 14),
  (17, 25), (25, 23), (23, 27), (26, 14), (24, 28), (28, 0), (9, 31), (31, 29), (30, 32), (33, 29),
  (0, 34), (35, 29), (32, 36), (37, 29), (34, 38), (39, 27), (38, 40), (41, 29), (36, 42), (43, 29),
  (14, 44), (45, 27), (44, 46), (47, 21), (21, 48), (49, 50), (51, 46), (40, 52), (53, 27), (46,
  54), (55, 27), (52, 56), (57, 29), (42, 58), (59, 29), (56, 60), (61, 27), (60, 62), (63, 29),
  (27, 65), (62, 66), (64, 67), (58, 68), (69, 29), (66, 70), (71, 29), (68, 72)] (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 0 121
  [0x740cc02000059205a1d0330100000c002])) (.tip (readGen [] 19 147
  [0x9274134013010001ac001]))) (.tip (readGen [0x124e82] 7 132
  [0x1240cc3a0660200059c902a008001fc002]))) (.fork (.tip (readGen [0x124e82] 13 140
  [0x3081004196481f0740e804000653a066019274101013648174740a204000443a05401927410100b8017,
  0x4000af3a066019274101028248198740b4040009f920661d0360100022ce81080649d0404066920609d,
  0x4334e81c00649d04040cd920621d030c10042f2481c0740f004000bc9205d1d02e810002c648198740b4,
  0x873493a0b000c008001cc740b40324e820206d4902a00800364e81500649d04040d63a06b019274101,
  0x1240903a066020007a9d030408043a0e81c004001d124e828202082])) (.tip (readGen [0x124e82] 16
  144 [0xfc10081a649d04a002804010699274108002010001a4e815e0649d04050273a052019274101009c00d,
  0x401079920441d022010001e649d05140450401070927416801a010001c24818c740c6040006d927413f,
  0x9204e1d027010003ca49d050c04304010d19274158016010003464817e740bf])))) (.fork (.fork (.tip
  (readGen [] 7 133 [0x1a0192741010318001])) (.tip (readGen [] 14 143
  [0x360e8120040019e0260192741010284e81b004001187409002000453a05f01008141d02c008000a0008,
  0x1300c93a08081f4026019274101]))) (.fork (.tip (readGen [] 11 139
  [0xe815004000c401a0192741010184002])) (.tip (readGen [0x124e82] 12 140
  [0x920721d0360100038a481087409c04000b79205a1d02d0100018c003]))))) (.fork (.fork (.fork (.tip
  (readGen [] 4 127
  [0x1240ba3a0630200049490330e819808000fa740b402000123a05a0192741010044004])) (.tip (readGen
  [0x124e82] 12 140 [0x490360e81b008001cb240b402000e2920661d02d010002dc003]))) (.fork (.tip
  (readGen [] 11 137
  [0x20100018a48182740bf040105f920641d02e0100017e48150740d804000529207e1d0210100013c00e,
  0x3a06c01927410102e0e817e040213a740a0020009d3a054019274101024249d050403f04010629274148,
  0x3a054019274101038248198740b404000cb920661d027010002f648168740cc04000b9])) (.tip (readGen
  [0x124e82] 16 146 [0x1240b43a0660200068c9036008001a4002])))) (.fork (.fork (.tip (readGen
  [] 15 143 [0x7a1d02e00c93a08080ee0228100834493a08e00e808000d0740a802000263a05c0192741010090006,
  0x1240c23a06302])) (.tip (readGen [] 13 141
  [0x22ce818404020cc740e8020006600d00c93a08080b0740a8020004d3a05f81008171d022008000b8011,
  0x364e818404021ac740d002000d63a06f010086680680649d04040b100a00c93a080815e01a019274101,
  0x2c01927410103d4e81620649d04050e63a0480192741010398e819804001b4026019274101]))) (.fork (.tip
  (readGen [0x124e82] 17 148 [0x920661d033010001a8001])) (.tip (readGen [0x124e82] 16
  144 [0x9205d1d031810003c8001])))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 3 127
  [0x3a05a01000409d036008000e4e81b0040006601a0192741010024004])) (.tip (readGen [0x124e82]
  11 136 [0x1240cc020008a920631d02e81000150002]))) (.fork (.tip (readGen [] 9 133
  [0x2000d43a05d01000548068040014a03201000471d0330080021ce8174040009401a0192741010124007, 0x64]))
  (.tip (readGen [0x124e82] 12 138 [0x2481b0740d804000cc9205d1d03181000324002])))) (.fork
  (.fork (.tip (readGen [] 15 145 [0xe815004000d001a01927410100a4002])) (.tip
  (readGen [0x124e82] 14 142
  [0x304e8182080205f240c83a06402000179d02e40c93a080a050740a00324e82020141d02a0080006c016,
  0x324e8202046490304e818808020cf240e03a07c0200033c903f0e8138080009c740a80324e8202022c9,
  0x3a080819f240b93a0520200867490280e8140080019d240cc3a05a0200065490270e81f80800142740d8,
  0x6dc90304e818208021b1240d43a06a020006c490240e812008001ae740ba0324e82028679d02400c9,
  0x1240bf3a05f820087d490280e811008001f5240b43a05a02]))) (.fork (.tip (readGen [] 16 147
  [0x2601927410101a4001])) (.tip (readGen [0x124e82] 14 142 [0x920631d02e8100019c001])))))
  (.fork (.fork (.fork (.tip (readGen [] 10 133
  [0x180100022648192740b7040106092741580160100017a49d04a0028040005192741580160100014000a,
  0x4010e392741700040100037a48178740c404010a6920501d0380100029a49d04fc04104010899274120,
  0x24816e740c9])) (.tip (readGen [] 8 133
  [0xe81e004001a47409002000b53a04801927410102d004c0324e820204c9d03c00800164005]))) (.fork (.tip
  (readGen [0x124e82] 14 142
  [0x248198740cc04000d8920661d0330100035e481207409004000ce3a06081008339d0380080019c005])) (.tip
  (readGen [0x124e82] 15 144 [0x9205a1d033010000a4001])))) (.fork (.fork (.tip
  (readGen [0x124e82] 4 128 [0xe818c0400075240c63a063020001a1d02e80800044003])) (.tip
  (readGen [0x124e82] 12 140 [0x1240e43a06c0200072c902a008002dc002]))) (.fork (.tip
  (readGen [] 16 145 [0x4c0324e820203c9d0390080009c002])) (.tip (readGen [] 15 143
  [0xd00c93a08081f27409002000783a06c01927410101dc05202010683a05f81008131d02e00800098006])))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x124e82] 2 124
  [0x9206601000059d0330080001c002])) (.tip (readGen [0x124e82] 9 134
  [0x740d802000b69206c1d02a01000218002]))) (.fork (.tip (readGen [0x124e82] 14 142
  [0x3c0e81e0080019d240c10201067920761d0330100019ce81820649d04050283a06401927410100a000a,
  0x3a07e020006c490360e81b008001ae740c10324e82028679d03200c93a080819f240c93a064820086749,
  0x1240fc])) (.tip (readGen [0x124e82] 7 134 [])))) (.fork (.fork (.tip (readGen
  [0x124e82] 16 146
  [0x8e740c704010699206a1d035010001a40410324e820281380900649d04040279205a1d02d01000094007,
  0x24817e740bf04010d19205c1d02e01000346481])) (.tip (readGen [] 11 139
  [0x500649d040406f3a05f81008314902a0e817008000c40080192741010184004]))) (.fork (.tip (readGen
  [] 13 141 [0xe8120040019a01a0192741010194002])) (.tip (readGen [0x124e82] 12 140
  [0x248174740c604000e5920661d02d010002dc002]))))) (.fork (.fork (.fork (.tip (readGen [] 8
  131 [0x2000b501900c93a08081680230100051008c04000b2740d802000483a063010000b4903180800054007,
  0x46])) (.tip (readGen [0x124e82] 7 132 [0x248198740cc04000c69205a1d033010001fc002])))
  (.fork (.tip (readGen [0x124e82] 12 138
  [0x3600c93a08080c9240b43a05a020002b1d02a00800108e817e0649d040503e3a04401927410100f8009,
  0x1d02400c93a08081cf24e829802602000714902a0e81500800198740d80324e820205d9d])) (.tip (readGen
  [] 10 137 [0x260192741010354001])))) (.fork (.fork (.tip (readGen [0x124e82] 5 130
  [0x1240d802000c33a06c010001e49036008000d4003])) (.tip (readGen [0x124e82] 9 136 [])))
  (.fork (.tip (readGen [0x124e82] 17 146
  [0xac10041aa49d0420028040006a920609d0304100408e481f0740c804000239205a1d02d0100007800a,
  0x3a066020007f1d02a00c93a08080eb240c23a0610200839c90340e81a008000e72409002000719274130,
  0x1240cc])) (.tip (readGen [] 16 145
  [0xe817c0649d04050d13a0580192741010344e817c040204e740b002000273a0540192741010094005])))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [] 3 127
  [0x3a06601000409d02a008000e4e8150040006601a0192741010034004])) (.tip (readGen [] 15 145
  [0x1a0192741010234001]))) (.fork (.tip (readGen [0x124e82] 13 140
  [0x3400800196481c8740e404000583a0540192741010136481687408404000443a06c01927410100b801b,
  0x920661d0270100027e481e0740f0040008b3a05e0192741014198e81280649d0404066920610100832c9,
  0xe0740d004000bc9205d1d02e810002c648168740b404000af9205d1d02e810002a0e81c80649d04040a0,
  0x92741014358e81600649d04040d63a0630192741014334e81e00649d04040cd920649d031410042f2481,
  0x3a06681008744903c0e81c008001d124e828401e8200873493a0a8002008001cd240d802000d93a05f01,
  0x4902fc08043d648170740a804000f5])) (.tip (readGen [0x124e82] 13 140
  [0x920619d02f410003d4001])))) (.fork (.fork (.tip (readGen [] 16 145
  [0x980649d040402d3a06081008139d0320080009c003])) (.tip (readGen [0x124e82] 12 138
  [0x3c0100015a4818c740ba040004c920721d02701000108e817e0649d040503e3a05001927410100f8015,
  0x3a06081008489d03200800244e81500649d040406492741410104100418e49d05800600400063920481d,
  0x3a06c01000709d02a0080033248198740b404000c93a06c01927410102ece817e0402174740b802000ba,
  0x820649d04050e73a064019274101039e49d050404104010e592741480120100039649d047001c04000e2, 0xe81])))
  (.fork (.tip (readGen [] 16 145
  [0x28381d03400c93a08080e002601927410101b4e818e040204e740f802000273a048019274101009400a,
  0x1d02d40c93a080a1a2740b00324e82020689d031008041c8e81c004000e4740c20324e82])) (.tip (readGen
  [] 13 139 [0x740c602000f3920631d02e810003b4002]))))) (.fork (.fork (.fork (.tip (readGen
  [] 15 143 [0x341d03c00c93a08080ae740a8020002c3a04e01000131d03200c93a080804801e019274101007400d,
  0xe8740a802000f13a05f810083c1d02c008001e0e81c00649d04040773a0620100036009c04020d002801,
  0xe817004001])) (.tip (readGen [] 13 139
  [0x927412001801000334e81680649d040408b0108080419a49d05f005c04000663a05a019274101016000c,
  0x9205a1d033010003b403e0324e820287300600649d04040e6927415801c0100035a49d04fc04a04010cd,
  0x1d03300c93a08081ea740b402000f3]))) (.fork (.tip (readGen [0x124e82] 11 138
  [0x2d0100039248198740b404000b89205a1d0330100024248198740b4040006f9206c1d02a01000184005,
  0x920661d])) (.tip (readGen [] 14 139
  [0x40a2481e0740b004000280104080407249d04a0048040001c01100c93a080a036030019274101006c019,
  0x401045010c08040c249d05c00700400030927413e011810040aa49d04c0070040002a920691d0298100,
  0x2c0100033c03f02010bf927415800e010002fce81500649d04040be9205d1d028810042324818c740de,
  0x3a0a4005008001de02601927410143600700324e820206c1d02fc080833e4818c740aa04010cf920781d,
  0xe80c93a080a1f524e828201f820087c493a0b0004008001f124e828201e8200877c9])))) (.fork (.fork (.tip
  (readGen [0x124e82] 6 132 [0x920661d02d01000310001])) (.tip (readGen [0x124e82] 14
  142 [0x920631d02e8100036248198740b404000ce9205d1d0318100019c003]))) (.fork (.tip (readGen
  [0x124e82] 21 154 [])) (.tip (readGen [] 13 139
  [0x680649d04040fd3a07801000769d02d008003a8003])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [] 2 125
  [0x2601927410100c8e81980400018026019274101002ce81980400010026019274101001c005])) (.tip
  (readGen [0x124e82] 5 130 [0x9205a1d02d010000f0001]))) (.fork (.tip (readGen
  [0x124e82] 13 140
  [0x92741014336481387409c04000bc9205e9d02f4100022e48168740b40400065920619d030c1000110008,
  0x248186740c304000f59205a1d02d010003a249d047001c04000e63a05e81])) (.tip (readGen [] 8 133
  [0x920619d02f410002d4001])))) (.fork (.fork (.tip (readGen [] 17 145
  [0x927410141a8e816e0649d04050233a054019274101008ce81820649d040501e3a064019274101007800a,
  0x927410143f8e81400649d04040fe9274141010410041d649d0580060040007501040c93a080c0d402401,
  0x3a05f81])) (.tip (readGen [] 9 135
  [0x9205a1d02d0100029648168740b404000a39206c1d02a0100016c003]))) (.fork (.tip (readGen [] 12
  141 [0x26019274101018c001])) (.tip (readGen [0x124e82] 13 142
  [0x920421d02701000398001]))))) (.fork (.fork (.fork (.tip (readGen [] 5 129
  [0x1d02a00c93a0808186740d8020001f9205a1d0330100004c003])) (.tip (readGen [] 5 129
  [0x680649d04040933a06c010000f9d0360080004c003]))) (.fork (.tip (readGen [] 12 139
  [0x2e0e81e008000c8740be0324e82028319d02c00c93a08080c6740bd020103e920721d02d010000f800d,
  0xc202c019274101033248138740fc04000bb3a06081927410142dce81900649d04040b79205f810083249,
  0x3a05f8192741014388e81700649d04040e201300c93a08081])) (.tip (readGen [] 9 135
  [0xd00c93a08081a6740f0020009a3a05f010082d9d02c0080016c004])))) (.fork (.fork (.tip (readGen
  [0x124e82] 3 126 [0x920661d02d010000e248198740b4040000f920660100006c903300800024004])) (.tip
  (readGen [] 7 131 [0x7409002000c2920631d02e8100020c002]))) (.fork (.tip (readGen []
  17 147 [0x680649d04040733a06c01927410101a8002])) (.tip (readGen [0x124e82] 17 146
  [0x9206c1d036010001ce49d04fc03f040106a9274120008010001a8003])))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [] 2 125
  [0x740cc02000373a05a01000071d0360080003004c0324e82020059d03300800020005])) (.tip (readGen
  [0x124e82] 12 138 [0x9205a1d03301000108001]))) (.fork (.tip (readGen [] 10 135
  [0x8449d0320080022403d02010603a05f810082f1d02e00800178e81b004000a2026019274101012c00c,
  0x10c080438c07002000e33a048010006f1d03c00c93a08081ba740a802000ab3a06081])) (.tip (readGen
  [0x124e82] 15 144
  [0x3a05f0200023c902d0e8168080008d240c13a05f0200814c903b0e8118080005200e019274101009800d,
  0x98080011b240bc3a064020003b9d03140c93a080a0d0740c40324e8202034490318e817408000af240be,
  0x2101927410103d24818204021a1240d43a0660200068490330e81])))) (.fork (.fork (.tip (readGen []
  15 143
  [0x3a058010003c1d03200c93a08080ee02181008341d031008000b003c0324e82020159d02d00800098006])) (.tip
  (readGen [0x124e82] 11 136
  [0x1801000184e81820649d040505f3a064019274101017e48198740b404000543a0540192741010148012,
  0x1c0100024248150740a8040008a01040c93a080a0c4030019274101018a49d050404104010619274160,
  0x4000df927413d00f410042e248198740b404000ae920661d033010002b249d050c04304010909274170,
  0x927413c00f0100439249d042000804000e4927417001c01000382481b0740d8]))) (.fork (.tip (readGen
  [0x124e82] 18 150 [])) (.tip (readGen [] 14 141
  [0x3a048010007780980649d04040eb3a0480192741010360003]))))) (.fork (.fork (.fork (.tip
  (readGen [] 7 131
  [0x2fc0804308e81400400184740cc020009600d00c93a080812a740b402000833a05401927410101fc006, 0x1d]))
  (.tip (readGen [] 10 137 [0x26019274101026c001]))) (.fork (.tip (readGen [0x124e82]
  10 136 [0x435648170740c804000d5920541d02a0100026e481c87409c040008f92061810082e1d02400800170007,
  0x2481b0740a804000dd9205f9d0304100])) (.tip (readGen [] 14 143
  [0xe00c93a08081b0740c202010cf3a06801000679d02400800114e81e00400050026019274101006c009,
  0x3801927410103e804c0324e820206d807e0649d04050d8])))) (.fork (.fork (.tip (readGen
  [0x124e82] 5 130 [0x4902a0080030e48150740a8040003c9205a1d02d010000d4003])) (.tip (readGen
  [0x124e82] 13 140 [0x920619d02f410003d6481c87408404000e8920631d02e81000160003]))) (.fork (.tip
  (readGen [0x124e82] 19 150 [0x490330e819808000f600e01927410101ac002])) (.tip
  (readGen [0x124e82] 15 144
  [0x248150740f004000d0920631d02e810001de48174740c60400057920661d033010000a4004]))))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [] 2 125
  [0x740b402000373a06601000071d02a00800030e81680400010026019274101001c005])) (.tip (readGen
  [0x124e82] 10 136 [0x248168740b404000d5920631d02e8100023c002]))) (.fork (.tip (readGen
  [0x124e82] 16 146 [0x9205a1d033010001c248198740e40400069920621d02f01000094003])) (.tip
  (readGen [0x124e82] 8 134 [0x9205a1d033010002d0001])))) (.fork (.fork (.tip
  (readGen [] 16 145 [0x9205a1d0270100009c001])) (.tip (readGen [] 11 139
  [0x9206c1d02a01000188001]))) (.fork (.tip (readGen [] 14 143
  [0x1d02a0080033c04c0324e82020339d02a008000a0003])) (.tip (readGen [0x124e82] 14 144
  []))))) (.fork (.fork (.fork (.tip (readGen [] 9 133
  [0x28c070020009a00f80804238030020008e00f8080416c030020005b3a06c01000254902d0080005c00d,
  0x1f010086a006004001a8740d802000a90104080429404802000a50160080])) (.tip (readGen [] 8 133
  [0x3a054010005a9d03c00c93a0808168026019274101025c003]))) (.fork (.tip (readGen [0x124e82] 13
  140 [0x3080c93a080a19a740d00324e8202066c90360e81b00800179240c33a06182000459d02e80800110009,
  0x24817404001eb240cc3a07e0200074007e04021cd24e822001002000731d])) (.tip (readGen [] 14 143
  [0x1600c93a08081b0026019274101035ce8182040219e740e002000cf3a06081008141d038008000a0006]))))
  (.fork (.fork (.tip (readGen [] 2 125 [0x248198740b4040000c920661d02d01000020002])) (.tip
  (readGen [0x124e82] 10 136 [0x920661d02d0100023c001]))) (.fork (.tip (readGen
  [0x124e82] 19 150 [0x24817c04021ef240b002000f7920541d036010001ec003])) (.tip (readGen []
  19 151 [0x1a01927410103dc001])))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 3 127
  [0x1d03300800204e8168040007201a019274101003c003])) (.tip (readGen [] 10 137
  [0x1d02a0080029804c0324e82020479d03c00800180003]))) (.fork (.tip (readGen [0x124e82] 15 144
  [0x9205a1d02d0100034248168740b404000469205a1d021010000a4003])) (.tip (readGen [0x124e82]
  15 144 [0x920631d02e810000a4001])))) (.fork (.fork (.tip (readGen [] 14 143
  [0x1600c93a08081b0740c102010cf3a070010006780980649d040402f3a06081008141d038008000a0007,
  0x680649d04040fa])) (.tip (readGen [0x124e82] 12 138
  [0x2d0100015a481b0740f00400042920631d03181000100e81880649d040503e3a06401927410100f800d,
  0x4000cc920631d03181000324e81200649d04040bb3a0608192741014190e81900649d04040649205a1d,
  0x3a05f819274101439ce81100649d04040e792741640190100038a481f8740fc]))) (.fork (.tip (readGen
  [] 16 141 [0x248186740bd0401072920631d02e8100409e481e0740900400027927414800e01000088004]))
  (.tip (readGen [0x124e82] 15 142 [0x1240d802000f0920621d02f010000ac002]))))) (.fork
  (.fork (.fork (.tip (readGen [0x124e82] 18 148
  [0xe817a0649d04050f63a04801927410103da48150740d8040007a9206181008189d03c008000c4005])) (.tip
  (readGen [] 13 141
  [0x3a00c93a08081cc740a802000d63a05d81008669d02c008003340340324e820204f9d036008000b8007,
  0x740c20324e82028731d]))) (.fork (.tip (readGen [] 11 137
  [0xe81500649d04040b83a054010004e9d03600c93a0808121240b43a066020002f9d0360080013c005])) (.tip
  (readGen [] 11 137 [0x1a019274101037c001])))) (.fork (.fork (.tip (readGen [] 13
  141 [0xe81980649d04040e6920661d02d01000334002])) (.tip (readGen [0x124e82] 15 142
  [0xf410040a649d04a002804000293a078019274101009a49d054005004000249205e1d02f01000074011,
  0x927410101e249d0520048040007700f40c93a080a0d000801927410101a248150740a8040002b927413d,
  0x3a05c0200078493a09e807a08021a124e825001402000681d03200800300e817e0649d04050783a05001,
  0x740b80324e820207a4902fce817e08021e1240b8]))) (.fork (.tip (readGen [] 6 131
  [0x460324e820204a1d03300800080002])) (.tip (readGen [0x124e82] 18 148
  [0x927410103da481b0740a8040007a920661d033010001da4817e740c40401031920441d03e010000c4006,
  0xe81760649d04050f63a05801]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [] 1 123 [0x740cc02000369205a1d03301000008002])) (.tip (readGen [] 4 129
  [0x4c0324e82020411d02a008000ec002]))) (.fork (.tip (readGen [] 12 139
  [0x388e817e0402176740b802000bb3a05401000321d0330080010c04c0324e82020211d030c08040f8009,
  0x1d02a0080039ce81980649d04040e53a05a019274101])) (.tip (readGen [] 7 131
  [0x248182740bf04010c2920701d0280100030a48168740cc0400096920661d02d0100020c004])))) (.fork (.fork
  (.tip (readGen [0x124e82] 17 146
  [0x3c008001c649d04b802e040106a920611d0308100408e481a0740d004000239205a1d02d01000078009,
  0x490360e81b008001fc740900324e820203ac90304e818208020e7240e03a0700200039c9])) (.tip (readGen
  [0x124e82] 15 144
  [0x270e813808001a1240cc3a0660200046c902a0e8150080008c740bd02010299207e1d027010000a4005, 0x49])))
  (.fork (.tip (readGen [0x124e82] 12 140 [0x1240cc3a05a020005bc902a0080018c002])) (.tip
  (readGen [0x124e82] 13 140
  [0x2400c93a080819b240c102010bc9206a1d021010002f248174740c6040009f9206c1d02401000194008,
  0x1240ba3a063020007ac93a094005008001cd240c63a05d020006c9d]))))) (.fork (.fork (.fork (.tip
  (readGen [0x124e82] 5 130 [0x740d802000c3920661d033010000d4002])) (.tip (readGen
  [0x124e82] 13 140
  [0x24818c740ba04000f5920661d02d010003a24818c740ba040009f920631d02e81000160004]))) (.fork (.tip
  (readGen [] 11 137
  [0x380e8150040017a740bf020109d3a044010004e802004000c5240b43a06602000291d0360080013c007,
  0x3a054019274101])) (.tip (readGen [0x124e82] 17 148 [0x1d02a008001a8001])))) (.fork
  (.fork (.tip (readGen [0x124e82] 19 150 [0x9205a1d02d010003dc001])) (.tip (readGen
  [0x124e82] 14 142
  [0x92741014114e81300649d0404045920481d024010000bce816e0649d04050283a05401927410100a0015,
  0x28461d03e00c93a0808119240be3a05e8200833c90260080019ce817e040209c740b8020004e3a05f01,
  0x4010ce920581d0240100033a48198740b404000ca3a0608100850c90330e81d80800142740c10324e82,
  0x43ea481a8740fc04000fa920541d02a01000360e81780649d04050cf3a05c019274101033e4817c740a8,
  0x490304080]))) (.fork (.tip (readGen [0x124e82] 18 148
  [0x3a06081927410143d8e81900649d04040f69204e1d027010000c4003])) (.tip (readGen [] 16 145
  [0x2601927410103c8e81200649d04040d13a07801000391d02a0080009c004])))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [0x124e82] 4 128 [0x4902d0080020a4818c740c6040003a920631d031810000d0003]))
  (.tip (readGen [] 11 137 [0x1a0192741010228001]))) (.fork (.tip (readGen [0x124e82]
  10 134 [0x4040e301900800354e8174040015403201000479d033008002200580324e82020304902e8080012c007,
  0x500649d])) (.tip (readGen [0x124e82] 13 140
  [0x318100022ce81f80649d04040663a05a019274101013648174740ba04000443a06c01927410100b800f,
  0x4050cd3a0700192741010336481207409004000bc920631d031810002c4e81680649d04040a0920631d,
  0x3d648150740a804000e83a066019274101036a48198740cc04000d93a06c0192741010358e81880649d,
  0x9205d1d02e8100])))) (.fork (.fork (.tip (readGen [0x124e82] 16 146
  [0x9205a1d02d010001a4001])) (.tip (readGen [] 10 135
  [0xfc080429802002000a63a0480100044808c04020c0740c1020105e3a064010002f1d02a0080014400d,
  0x7c04021c601801000719d03c00800378e81200649d04040dd3a06c010005580980649d04040aa]))) (.fork (.tip
  (readGen [0x124e82] 17 148 [0x920661d02d010001a8001])) (.tip (readGen [] 13 139
  [0x248174740d204000f3920631d02e810003a8002]))))) (.fork (.fork (.fork (.tip (readGen [] 6
  129 [0x740cc02000c1920661d02d01000068002])) (.tip (readGen [0x124e82] 9 134
  [0x9206c1d0360100034e48150740a804000b69206c1d03601000168003]))) (.fork (.tip (readGen [] 9
  135 [0x3a048010004d1d0308080416ce81a004000b601a0192741010168004])) (.tip (readGen
  [0x124e82] 14 142
  [0x92741014114e81900649d0404045920661d033010000bce81e00649d04040289205d1d02e8100006c011,
  0x3a04b02000509d02400c93a0808119240c10201067920701d0360100019e4818c740ea040004e3a06081,
  0x6808001ae740bf0324e82028679d02800c93a080819f240c13a0660200867490320e81b0080019d240ba,
  0x490270e813808001f5240ba3a05d020006dc902d0e81])))) (.fork (.fork (.tip (readGen [] 4 129
  [0x740a8020003b01180c93a08080740230192741010044003])) (.tip (readGen [] 12 139
  [0xe815004001ce02601927410102e8002]))) (.fork (.tip (readGen [0x124e82] 17 146
  [0x9205a1d0330100008c001])) (.tip (readGen [0x124e82] 16 144
  [0x14010001a648178740c4040002d3a05f819274101409ce81700649d04040279205e1d03101000084007,
  0x920501d02c010001e649d050804204010699274150]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [] 1 123 [0x248198740b4040000a920661d02d01000018002])) (.tip (readGen [] 9
  135 [0xe815004001a801a0192741010218002]))) (.fork (.tip (readGen [] 15 145
  [0xe81e004000d001a0192741010118002])) (.tip (readGen [0x124e82] 7 132
  [0x9205a1d033010002cc001])))) (.fork (.fork (.tip (readGen [0x124e82] 17 148
  [0x1240c1020106a920761d039010001a8002])) (.tip (readGen [] 10 137
  [0x490360e815008001c6740a802000a6920541d03601000180003]))) (.fork (.tip (readGen [0x124e82]
  14 142 [0x3301000362481987408404000ce9205e9d030c100028648198740b40400067920619d02f41000138005,
  0x9205a1d])) (.tip (readGen [0x124e82] 13 142 [0x4902a00800398001]))))) (.fork (.fork
  (.fork (.tip (readGen [] 9 133
  [0x51c90240080021e49d0560028040005b3a06601927410101680700324e82020249d0330080005c008,
  0x740cc0324e820205b493a09a0098080014b24e826802602])) (.tip (readGen [0x124e82] 8 132
  [0x927410102d649d05c007004000b4920631d02e810002664818c740c604000979205d1d02e81000210005,
  0x3a05401]))) (.fork (.tip (readGen [] 12 139
  [0x3c008002ece81500649d04040b701300c93a08080ac740b402000433a05f010081f1d02c008000f800a,
  0x740c102010e73a06401000739d02700c93a08081ca740cc0324e82020711d])) (.tip (readGen [0x124e82]
  11 138 [0x248168740cc04000e49205a1d033010002e0002])))) (.fork (.fork (.tip (readGen
  [0x124e82] 6 132 [0x4903600800310001])) (.tip (readGen [] 9 135
  [0x1a01927410102d8001]))) (.fork (.tip (readGen [] 18 149
  [0x740c202010f63a068010007b00980649d040407600f80c93a080a06201801927410100c4005])) (.tip
  (readGen [0x124e82] 14 142
  [0x33010003e8e81e00649d04040cf920781d03c0100033a48168740b404000673a07801927410100a0005,
  0x920661d])))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x124e82] 4 128
  [0x1d0330080020a48174740ba040003a9205d1d02e810000d0003])) (.tip (readGen [0x124e82] 16 146
  [0x9205a1d033010001c0001]))) (.fork (.tip (readGen [] 14 143
  [0x2601927410103e80340324e820206c00980649d040404e3a05401000229d024008000a0005])) (.tip
  (readGen [] 14 143 [0x260192741010338001])))) (.fork (.fork (.tip (readGen
  [0x124e82] 17 146 [0x248150740d804000719206c1d02a0100008c002])) (.tip (readGen [] 11 137
  [0x4040ae3a05f810084e9d02e00800274e815004000aa740c102010413a06401000209d036008000fc00b,
  0x1d0304080432ce81f00400196740bf02010bd3a044010005e80680649d]))) (.fork (.tip (readGen
  [0x124e82] 17 146
  [0x3c010001ce49d04cc033040106a9274120008010001aa48186740bd04010239206c1d02a01000078007,
  0x9206c1d02a010003fa4817c740c60401073920581d])) (.tip (readGen [] 14 141
  [0x3a05a010007780980649d04040ee3a05a0192741010360003]))))) (.fork (.fork (.fork (.tip
  (readGen [0x124e82] 16 144
  [0x2e008000b4e81640649d04050273a05e019274101009e49d04a00280400025920541d03601000084012,
  0x927416801a010001c24818c740c6040006d9274104002010041a649d044003004000699205f8100816c9,
  0x52004804000d19205f1d02fc10041e648130740b80400079920661d02d010001d249d05140450401070,
  0x920609d02f810043ca48190740b004000f292741410104100434649d])) (.tip (readGen [] 12 139
  [0x9274101038a48168740cc04000bb3a06c01927410102de48168740cc0400064920721d02d010000f8005,
  0x3a05a01]))) (.fork (.tip (readGen [0x124e82] 13 140
  [0x340100019648168740cc04000583a07801927410101364818c740de04000443a06c01927410100b801a,
  0x3a070010004fc902a0e81500800116740c60324e82028331d03c00c93a08080cc740c50201065920781d,
  0x79240a83a074020005e490318e818c0800163240ba3a05d02000541d02400c93a0808140740c1020109f,
  0x2a0e81b008001b2740c10324e820286b1d03200c93a08081ac740d50324e8202866c902f4e818a08021,
  0x3a05981008744902a0e811008001d124e827601f0200873493a098006008001cc740b40324e820206d49,
  0x2481b0740cc04000f5])) (.tip (readGen [0x124e82] 11 138
  [0x3e0080024248108740fc040006f3a054019274101018a4817c740c10401061920581d0380100018400b,
  0x872490290e81c808001c9240cc3a06602000704902f808042e248160740f004000b892060810084849,
  0x9205f01])))) (.fork (.fork (.tip (readGen [] 12 137
  [0x40405d3a05a019274101013004202010430110080010e49d050c069040103e9274170014010000f8018,
  0x130100029e49d053001c040009e9205d1d02e8100027003b0201064927415800601000190e81740649d,
  0x4040c900cc08042ee49d044000804000bb01040c93a080a16e03c01927410102dc03a02000b09274146,
  0x4a0080039c0460324e820287280f80649d04040e500fc0c93a080a1c400a0192741010388e81680649d,
  0x248168740b404000ec927413d00f4100439e49d])) (.tip (readGen [] 12 139
  [0x2d0100039ce81980649d04040e5920661d02d010002ece81500649d04040b7920481d024010000f8005,
  0x920661d]))) (.fork (.tip (readGen [] 5 129
  [0x4902d0e819808000fc740cc0324e820201a9d0330080007c003])) (.tip (readGen [0x124e82] 14 140
  [0x2e810002fa49d051003c0401067927414800e0100019e49d04d004c040004e92741340130100006c008,
  0x9207801000774902d008003ae49d05c001004000ce920631d])))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [] 1 123 [0x1d03300800028e8198040000c01a0192741010010003])) (.tip
  (readGen [] 8 133 [0xe81b0040016a0260192741010210002]))) (.fork (.tip (readGen []
  13 141 [0x4040f53a05e8192741014398e8188040219a740e002000cd01180c93a080811601d0192741010110006,
  0x740649d])) (.tip (readGen [0x124e82] 6 132 [0x9205a1d02d01000310001])))) (.fork (.fork
  (.tip (readGen [0x124e82] 18 148 [0xe81e00649d04040f6920541d02a010000c4002])) (.tip
  (readGen [] 10 137 [0x740d802000a6920661d02d01000290002]))) (.fork (.tip (readGen
  [0x124e82] 13 142 [0x9205d1d03181000398001])) (.tip (readGen [] 11 139
  [0x1a0192741010390001]))))) (.fork (.fork (.fork (.tip (readGen [] 6 131
  [0x260192741010314e81b00649d04040c49205a1d03301000080003])) (.tip (readGen [0x124e82] 6 130
  [0x920661d0330100031648168740cc0400094920661d02d01000200003]))) (.fork (.tip (readGen []
  11 137 [0xe81200400196740a8020009d3a054010002a80680649d04040543a04801000279d02a00800104006]))
  (.tip (readGen [0x124e82] 10 136
  [0x390e813808001ab240d83a06c020004dc902d0e8198080011f240be020105c9205e1d02d01000170006,
  0x1240b43a066020006ec9])))) (.fork (.fork (.tip (readGen [] 4 129
  [0x740cc020003b01180c93a080806801d0192741010044003])) (.tip (readGen [0x124e82] 8 134
  [0x9205a1d02d010002d0001]))) (.fork (.tip (readGen [0x124e82] 18 148
  [0x9205a1d033010000c4001])) (.tip (readGen [] 14 141 [0x920661d02d010003bc001]))))))
  (.fork (.fork (.fork (.fork (.tip (readGen [0x124e82] 3 126
  [0x1d033008000e248168040001f240cc3a06602000069d03300800024004])) (.tip (readGen [0x124e82]
  14 142 [0x2d01000286481f8740e40400067920541d03601000138e81820649d04050283a07c01927410100a000d,
  0x4000d73a060819274101433ce81f00649d04040cf920619d0320100433a481e0740d004000ce920661d,
  0x490330e819808001f5240c102010d89206a1d03901000362481b0740d8]))) (.fork (.tip (readGen
  [0x124e82] 11 136
  [0x324e820283100c00649d04040623a05f819274101417ce81700649d040405f3a06c0192741010148010,
  0x2d010002ba48168740b404000ac927413d00f4100424249d044001004000909206c1d03c01000228041,
  0x4000e492741100040100038248150740a804000df9274144010410042e249d052007804000b8920661d,
  0x92741460110100439249d05c0060])) (.tip (readGen [] 12 139 [0x260192741010330001]))))
  (.fork (.fork (.tip (readGen [0x124e82] 16 144
  [0xf810041a649d04c00300400069920631d031810000b4e817e0649d04050273a04a019274101009c007,
  0x920691d02b810003ca48150740a80400079927413e])) (.tip (readGen [] 11 137
  [0x92741010240042020106201400800188e817e04020be740b8020005f3a06c01000291d0240080013c00e,
  0x820649d04050b83a06401927410102e00340324e82020561d02400800274e817e0649d04050903a05c01,
  0x740a80324e82020701d02a008002f4e81]))) (.fork (.tip (readGen [] 20 151
  [0x3a04801927410101f0001])) (.tip (readGen [0x124e82] 15 142
  [0x92060810087849038008003c248178740c404000c0920681d02c010000ac004]))))) (.fork (.fork (.fork
  (.tip (readGen [0x124e82] 15 144
  [0x324e82020344903c0e81e0080008d240b43a05a020001480b00649d0404026920621d0310100009000a,
  0x3a08081e9240bf3a05f8200868490250e812808001a1240903a04802000469d02f00c93a080a0d074088, 0xf00c9]))
  (.tip (readGen [0x124e82] 11 138
  [0x920661d02d0100038248198740b4040006f9206c1d02a01000184003]))) (.fork (.tip (readGen [] 10
  137 [0x260192741010170001])) (.tip (readGen [0x124e82] 15 144
  [0x3a05c02000234902fce81820802053240943a06a020001480500649d04040269205e1d02f0100009000e,
  0x3a080a0d0740f80324e8202034490330e816808000af240c43a05e0200023c902fce817e080208d240b8,
  0x1100c93a08081e9240c23a0610200868490310e818808001a1240f03a07802000469d03100c9])))) (.fork (.fork
  (.tip (readGen [] 5 131 [0x1a01927410100f0001])) (.tip (readGen [] 13 141
  [0x1a01927410102f0001]))) (.fork (.tip (readGen [0x124e82] 20 152
  [0x3a05f010083e1d02c008001f0002])) (.tip (readGen [] 12 137
  [0x4902e8e818c08001f9240b43a07202000761d02d008003a4003]))))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x124e82] 3 126
  [0x4902d008000e0e8198040001f240b43a05a0200006c902d00800024004])) (.tip (readGen [] 10 135
  [0xe819804001120260192741010220002]))) (.fork (.tip (readGen [0x124e82] 16 146
  [0xa2740d104010699206e1d037010001a40440324e820281380c00649d04040279205a1d02d01000094007,
  0x24817e740bf04010d19205c1d02e01000346481])) (.tip (readGen [] 11 137
  [0xe81e0040019601a0192741010320002])))) (.fork (.fork (.tip (readGen [] 17 147 [])) (.tip
  (readGen [] 13 141
  [0x2a0e818404020cc740e8020006601900c93a08080b0740a8020004d3a06081008171d032008000b800e,
  0x398e819804001b40320192741010364e812004001ac740b702010cd00a00c93a080815e01a019274101,
  0xe81700649d04050e63a058019274101]))) (.fork (.tip (readGen [0x124e82] 15 144
  [0x248168740b404000d09205a1d02d010000a4002])) (.tip (readGen [] 13 141
  [0x1a01927410103a0001]))))) (.fork (.fork (.fork (.tip (readGen [] 10 135
  [0x1201f0100830493a088006008000c0740be0324e820282e1d02c00c93a08080b802c019274101012c00f,
  0x2aa49d04a005804000a43a078019274101026ce817c0649d040508f3a058019274101023e481e004001,
  0x210100871c93a0b800a008001c6740be0324e820286a9d02c00c93a08081aa02c019274101])) (.tip
  (readGen [0x124e82] 9 134 [0x4902a0e81b008001a6740a802000b69205a1d03301000168003])))
  (.fork (.tip (readGen [0x124e82] 16 146
  [0x3a06c0200068c90360e81b008000e1240bb3a05d8200834c90260e813008000d2008019274101009c005,
  0x1240d8])) (.tip (readGen [0x124e82] 15 144
  [0x9207e1d039010003424817c740c20400077920781d03c010000a4003])))) (.fork (.fork (.tip
  (readGen [] 3 127 [0x1d033008000e40340324e820201c1d036008000cc003])) (.tip (readGen
  [0x124e82] 13 142 [0x9204e1d02a01000398001]))) (.fork (.tip (readGen [0x124e82] 16 146
  [0x70740c804000d19205f1d02f010041a648160740a0040006900fc0c93a080a04e01c019274101009c006,
  0x9205f9d03041004346481])) (.tip (readGen [0x124e82] 20 152
  [0x920541d036010001f0001])))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x124e82] 4 128
  [0x1240cc02000823a05d010001d4902e80800044003])) (.tip (readGen [0x124e82] 11 138
  [0xe81e00649d04040629206c1d03601000184002]))) (.fork (.tip (readGen [] 12 139
  [0x920661d02d0100039ce81980649d04040e5920661d033010000f8003])) (.tip (readGen [] 15 145
  [0x340324e82020681d036008001a0002])))) (.fork (.fork (.tip (readGen [0x124e82] 15 144
  [0x308e817c08000ef240ba3a063020002bc9030808040a648188740b404000299205f1d03081000090007,
  0xe818204021a1240f03a064020006849])) (.tip (readGen [0x124e82] 14 142
  [0x3c00800138e81820649d04050453a07c0192741010114e81880649d04050283a07c01927410100a0011,
  0x3a04202000509d02fc0c93a080a118740ac0324e8202046490304e818208020cf240f83a06a02000339d,
  0x9808001ae740c10324e82028679d03200c93a080819f240c93a06a82008674903c0e81e0080019d240a8,
  0x248168740b404000fa92048010006c490330e81]))) (.fork (.tip (readGen [0x124e82] 12 140
  [0x9205d1d0318100038a48168740cc04000b79206c1d02a0100018c003])) (.tip (readGen [] 15 143
  [0x2c01927410103c0001]))))) (.fork (.fork (.fork (.tip (readGen [] 6 131
  [0xe81500649d04040c4920661d02d01000080002])) (.tip (readGen [0x124e82] 14 142
  [0x2d0100035e4817c740be04010ce9204c1d0260100033a481c87409c0400067920661d033010000bc006,
  0x248168740b404000fa9205a1d]))) (.fork (.tip (readGen [] 12 139
  [0x324e820205b80680649d04040919205a1d03301000190e81200649d0404063920661d027010000f800b,
  0x324e82020729d02d00c93a08081c4026019274101033248168740cc04000bb01300c93a0808174740d8,
  0x24815004001ce740a8])) (.tip (readGen [0x124e82] 12 138
  [0x2fc100424648190740b80400091920631d02e81000176481b0740a804000569204e1d03901000108009,
  0x9206c1d02a0100038648150740d804000cc9205d1d0318100032648108740fc04000ba920609d])))) (.fork (.fork
  (.tip (readGen [] 12 139
  [0x2dce818404020c8740d002000643a0480100021808c0649d04040403a059810081f1d028008000f800e,
  0x324e8202071008c0649d04040c93a061810085d9d036008002ece817e0649d04050b73a05c019274101,
  0x3a06c01000739d02d00c93a08081ca740f0])) (.tip (readGen [] 15 143
  [0x927410101dce818804000d802481008341d03c00c93a08080ae740b402000263a05c019274101009000a,
  0xe815004001e201e0192741010300e817e04020f0740b002000783a06c01]))) (.fork (.tip (readGen
  [0x124e82] 8 134 [0x9205a1d02d010002d0001])) (.tip (readGen [] 18 145
  [0x9205f1d02f81000400001]))))))))))

/-- The kept slots of step 37. -/
noncomputable def step37Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 3 1 [])) (.tip (readKept 1503 2
  [0xfc08008e0041020023700f0080084403f02001e90104080076404202001c1016008004bc007]))) (.tip (readKept
  651 2 [0x2011c50020080071403902001b801a8080067003e0200182016008044a00520200128005808003a8012,
  0x20123b015008008ec047020023600f0080481801a0200206011c08007b403f02011da00080800768039,
  0x16020027b00580800924041]))) (.fork (.tip (readKept 350 1
  [0x42020013500fc08003e804202000d300f80800248004])) (.tip (readKept 1076 1 [0xfc0800434001]))))
  (.fork (.fork (.tip (readKept 171 1
  [0x2011a000800800680064020019800fc080065003002001260104080044003a02000d001400800214018,
  0x20024b00fc080491c036020024700b008008e404202002260160080077004102011ca0190080072803f,
  0x200277010808009c8048020026b01200800998048020026500e00800970044020024f00f8080093403e, 0x42]))
  (.tip (readKept 879 1 [0xfc08000dc001]))) (.fork (.tip (readKept 501 1 [0xfc0800230001])) (.tip
  (readKept 1294 6 [0x3f02002380148080084403d02001e9010c080076405802001c1007008004bc006]))))) (.fork
  (.fork (.fork (.tip (readKept 90 1 [0x1040800588041020015b0104080051803f02000d200f8080022c005]))
  (.tip (readKept 753 1
  [0x2001db011008005d0042020016e010808005a403e020014d01080800364041020007500f80800164008, 0x41])))
  (.fork (.tip (readKept 415 1 [0x108080072803e02001a000fc0800498003])) (.tip (readKept 1162 1
  [])))) (.fork (.fork (.tip (readKept 256 3
  [0x3e02002380104080084804302001d901100800528010020012f00fc0800298006])) (.tip (readKept 968 1
  [0xe408008ec04402002060130080071403e020019c010408003a8005]))) (.fork (.tip (readKept 571 1
  [0x104080098403f020025500fc08008fc03f0200231010408006f4005])) (.tip (readKept 1387 1
  [0xfc0800380001])))))) (.fork (.fork (.fork (.fork (.tip (readKept 44 1
  [0x20017200fc08005a8044020016200fc0800584041020015b010c080051803e02000d200f0080022c008, 0x42]))
  (.tip (readKept 685 1 [0xfc0800264001]))) (.fork (.tip (readKept 376 2 [0x104080008c001])) (.tip
  (readKept 1124 1 [0xfc0800338001])))) (.fork (.fork (.tip (readKept 205 1 [0xfc0800304001])) (.tip
  (readKept 920 1 [0xf808005f803e020015800f80800270003]))) (.fork (.tip (readKept 537 1
  [0xfc08003c0001])) (.tip (readKept 1333 1 [0xfc08000e0001]))))) (.fork (.fork (.fork (.tip
  (readKept 137 1
  [0x2001e500f8080063403e020011700f808003d404c02000e8013008001c404c020006400f0080017400a,
  0x3c02002100104080083003e])) (.tip (readKept 824 1 [0xfc0800168001]))) (.fork (.tip (readKept 464
  1 [0x2001eb00bc080074c04402001be00f408006f00420200191011008005a0048020015a01c0080043c011,
  0x20027500fc08009d00410200270010408009b003f020026300fc080086005b020020e00fc08007fc044,
  0xf808009d8042])) (.tip (readKept 1210 2
  [0x2001c4011008006fc03802001b400d00800624038020016d0040080056403d020112400e00800490010,
  0x20027300fc08009b403c020026900f8080089404a02001fb00f008007c002202001d200e8080071c03c, 0x44]))))
  (.fork (.fork (.tip (readKept 304 1 [0x41020018f0104080055003f020015101080800288004])) (.tip
  (readKept 1021 1
  [0x20018b011008004e00430200123010808001ac03c020006a00300800150044020004900f408000c800c,
  0x3d020021400f8080079c04202001e300e8080072c03e]))) (.fork (.tip (readKept 615 1 [0xfc0800748001]))
  (.tip (readKept 1460 1 [0x41020010100f80800028002]))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 21 1 [0x3f02000c800fc08000f0002])) (.tip (readKept 1531 1
  [0xfc0800080001]))) (.tip (readKept 668 2
  [0xf80800930041020020700f0080077804402001a3011008003fc005]))) (.fork (.tip (readKept 368 1
  [0xfc08006c8001])) (.tip (readKept 1105 1 [0x3f020020a00fc080046c002])))) (.fork (.fork (.tip
  (readKept 190 1 [0x1040800078001])) (.tip (readKept 898 2
  [0x3f020013c0120080043404102000b800fc08002b8004]))) (.fork (.tip (readKept 519 4
  [0x2001f00120080074806002001bf012008006d0044020016d012008005640410201124012008000a8009,
  0xfc08009bc044])) (.tip (readKept 1318 3
  [0x20021100c408007a404302001d9007c0800704034020019a010c08044bc052020012f011808003c400c,
  0x41020024400e8080090c03e0200238011808008dc037]))))) (.fork (.fork (.fork (.tip (readKept 125 4
  [0x410200209010408004d004c02001130108080039c004])) (.tip (readKept 788 1
  [0xe0080052003f020005e00f808000cc003]))) (.fork (.tip (readKept 447 1
  [0x3b02002100114080063403b0200175011408003a0004])) (.tip (readKept 1178 1 [])))) (.fork (.fork
  (.tip (readKept 286 6
  [0xfc0800910041020023800f408008dc064020021100e8080070403f020112f00f808004bc007])) (.tip (readKept
  998 1 [0x4102001cb010408000c8002]))) (.fork (.tip (readKept 585 1 [0x41020020501080800410002]))
  (.tip (readKept 1425 1 [0xfc08002f4001])))))) (.fork (.fork (.fork (.fork (.tip (readKept 63 1
  [])) (.tip (readKept 711 1 [0x108080037c0340200062011808000f8003]))) (.fork (.tip (readKept 397 1
  [0xe0080086803e020013f010408003ec03a02000e600f8080038c005])) (.tip (readKept 1143 12
  [0x20015000fc08084a00210201128001808004a004202010ea018808003a803f020108600e00800218020,
  0x2011c50160080071405b02001b800f8080467001e020019c010408045c4048020017101040804540060,
  0x2002360150080481806e0200206011008007cc02502001ed0118080476807602001da0010080073805b,
  0x20127b018808009ec03b02012520060080094806a020024900c0080091401d020123b003008008ec01d, 0x42]))))
  (.fork (.fork (.tip (readKept 224 1 [0x37020017301180800084002])) (.tip (readKept 939 1
  [0x14008007a803f02001cd00c008004b0003]))) (.fork (.tip (readKept 555 1
  [0x3f020020a0104080078804202001bb00fc0800314004])) (.tip (readKept 1358 1
  [0x4302001bf00fc08000a8002]))))) (.fork (.fork (.fork (.tip (readKept 155 1 [])) (.tip (readKept
  859 1 [0x44020013a00fc0800460002]))) (.fork (.tip (readKept 484 1
  [0x200261010408008fc03f020023100f8080082804202001e200fc080075004102001bd00f8080046c008, 0x3f]))
  (.tip (readKept 1250 6 [0xfc0800960058020019b01180800034003])))) (.fork (.fork (.tip (readKept 343
  1 [0xfc080058803f02001460108080022c003])) (.tip (readKept 1044 1
  [0x128080099c0460200231010808006bc03a02001ab00f80800698041020016f00d80800144007]))) (.fork (.tip
  (readKept 628 1 [0x104080066c001])) (.tip (readKept 1484 3 [0x3a020006e010408000a0002]))))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 11 1 [0xfc0800378001])) (.tip
  (readKept 1515 1 [0x4202000fd00fc0800134002]))) (.tip (readKept 662 3
  [0x11008009f002802001e90160080076403c020018000f4080025c005]))) (.fork (.tip (readKept 360 1
  [0x1040800248001])) (.tip (readKept 1088 1 [0xfc0800278001])))) (.fork (.fork (.tip (readKept 184
  1 [0x41020017d00b00800488002])) (.tip (readKept 890 1
  [0x41020018100fc080035803f02000d500fc0800118004]))) (.fork (.tip (readKept 512 1
  [0x10408009e80410200261010808008fc03f020023100f808006f403f02001af00fc08006ac007])) (.tip (readKept
  1304 2 [0x20025c0108080093c036020024700f808008e4041020022600d0080077001002001c3010808006a800b,
  0x16008009ac04c02002660110080099403c]))))) (.fork (.fork (.fork (.tip (readKept 116 1
  [0xf808004b403e020012b0108080034403f02000cb01100800324005])) (.tip (readKept 764 1
  [0xfc0800434001]))) (.fork (.tip (readKept 428 1
  [0xe808007d8041020119b0174080066c03f020018601600800034005])) (.tip (readKept 1172 1
  [0xfc080030c001])))) (.fork (.fork (.tip (readKept 260 2
  [0xa00800654046020010e00f008003b004102000b900b80800000005])) (.tip (readKept 981 1
  [0x10408003bc001]))) (.fork (.tip (readKept 578 2 [0x108080072c03e0200138010408000c8003])) (.tip
  (readKept 1419 1 [0xfc08003ac001])))))) (.fork (.fork (.fork (.fork (.tip (readKept 51 1
  [0xfc080057c04102000e400fc0800284003])) (.tip (readKept 705 1 []))) (.fork (.tip (readKept 387 2
  [0x2001bf01b008006d0060020018900f008005b4041020115901700800564049020112401600800490014,
  0x2002600108080089402802001fb013008007c004102011d20120080074804e02001c70110080071004c,
  0x44020027300fc08009bc041020026d012008009a403e])) (.tip (readKept 1141 1
  [0x2001dc0130080072807002001c300f808006a801002001a000f00800660030020012601400800214017,
  0x20024d00f0080092c03f02012470020080091c018020023900f808008cc044020022600f808007f404c,
  0x10808009dc0440200272012008009ac048020026601400800994030020025c0130080093c03e])))) (.fork (.fork
  (.tip (readKept 211 3 [0x3f020014500f40800480002])) (.tip (readKept 933 1
  [0x3f0200215010808006ec03e02000d400fc0800314004]))) (.fork (.tip (readKept 543 1
  [0x1080800890038020013a010c080046003a02000f80140080030003e02000b600b008001d0007])) (.tip (readKept
  1346 1 [0x1040800930042020020700f0080080804202001de010408003fc005]))))) (.fork (.fork (.fork (.tip
  (readKept 147 1 [0xe008008ac04802001e40120080074403f020015e00e00800458005])) (.tip (readKept 841 1
  [0xfc0800214001]))) (.fork (.tip (readKept 470 1
  [0x3d020023b0108080081804202001c500fc0800670004])) (.tip (readKept 1238 2 [0x1040800714001]))))
  (.fork (.fork (.tip (readKept 315 1 [0x3e020012b01080800324002])) (.tip (readKept 1036 4
  [0x2000ff011808003ec04c02000f40170080038c04202000ba0130080015c03e02000360110080005c01b,
  0x2001c900a8080070003d020019300f0080050c020020013e00c8080042c044020010a00fc08043fc030,
  0x20021f00f40804868020020021a01a8080081c0140200202010808007bc00e02001de01080800730041,
  0x130080096803e020023c00f0080088c042]))) (.fork (.tip (readKept 622 1
  [0x3f020021100fc0800704002])) (.tip (readKept 1471 1 [0x108080074803c02001b400e00800490003])))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 34 1 [])) (.tip (readKept 1538 1
  [0xfc080018c001]))) (.tip (readKept 675 2 [0x1040800068001]))) (.fork (.tip (readKept 374 2
  [0xf8080088404102001ea00fc08004b0003])) (.tip (readKept 1108 1 [0x1080800798001])))) (.fork (.fork
  (.tip (readKept 200 1
  [0x2001a100f808005c0042020014c01040800504042020011100e008003cc042020008a0040080006800a,
  0x34020021300f808007e4041])) (.tip (readKept 915 1 [0x3e020018101080800354002]))) (.fork (.tip
  (readKept 525 1 [0x4202001f50098080065403e020011500f00800000004])) (.tip (readKept 1323 1
  [0xfc08006cc028020010101600800028003]))))) (.fork (.fork (.fork (.tip (readKept 135 2
  [0x200209010408004d0042020012500f8080039c04202000dd01080800278034020009601300800058008, 0x3f]))
  (.tip (readKept 801 1 [0xfc080007c001]))) (.fork (.tip (readKept 454 1
  [0x2001f40138080078403c02001c8010808006c405e020011c01100800370044020009a010808001e400e,
  0x41020025100fc080090403c02002320108080085803e020020d00d8080082c03a])) (.tip (readKept 1197 1
  [0xfc0800070001])))) (.fork (.fork (.tip (readKept 294 2 [0x3f020019900f00800100002])) (.tip
  (readKept 1005 1 [0x70020021a00fc080064c002]))) (.fork (.tip (readKept 596 2
  [0x3f02001bf00fc08000a8002])) (.tip (readKept 1451 1
  [0x3c02001f600e00800678048020011d00f8080046404402000bb00f80800034006])))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 74 1 [0x10408009e003f020016c00fc0800594003])) (.tip (readKept 734 1
  [0x3f02000ab010c080013c002]))) (.fork (.tip (readKept 404 1
  [0xe808007a803f02001c2011808004b0003])) (.tip (readKept 1150 3
  [0x2002370104080081004302001d900fc0800600054020014a00f808044bc030020012f011808004b800a,
  0x42020024400e808008e0034])))) (.fork (.fork (.tip (readKept 244 1 [0x3f020023b01040800818002]))
  (.tip (readKept 951 1 [0x5c020021a00fc0800428002]))) (.fork (.tip (readKept 560 2
  [0x2001b701180800644058020018500a008005a0074020015a00fc080443c020020010f0030080008c01b,
  0x20022701080800860038020020e010808007fc03c02001eb0050080074c04402001be00d008006f0038,
  0x200270010408009b0048020026a012008009a003d020026301040800978058020024800b008008d4038,
  0xf008009d8044020027500f408009d0044])) (.tip (readKept 1381 2 [0x104080008c001]))))) (.fork (.fork
  (.fork (.tip (readKept 164 3
  [0x20023b00a0080081804102001ed00e8080076804c020019c010408044a004e020012800d008003a8009,
  0xfc080091403d])) (.tip (readKept 873 2
  [0xfc08008c003f02002250120080074804202001c400f008006d0042020016d00700800490007]))) (.fork (.tip
  (readKept 494 1 [0x108080099c04a02002310108080085404102001d400f808006f403f020019601100800350007]))
  (.tip (readKept 1286 1 [0xf0080083803f02001eb0110080074c003])))) (.fork (.fork (.tip (readKept 348
  1 [0xf808005d003e020016e00f808005a4041020014d00f80800364005])) (.tip (readKept 1059 1
  [0xf80804868020020021a00fc0800724003]))) (.fork (.tip (readKept 638 1 [])) (.tip (readKept 1490 2
  [0x20021700fc0800688041020017600f8080051c03a020014000fc080045004602000e500f808001dc009,
  0x104080086c042]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept
  9 1 [])) (.tip (readKept 1509 1 []))) (.tip (readKept 657 1
  [0x2001d7010408045cc048020017300e008005140300200120013008003a403f020102100e00800084009,
  0xf808007f803e]))) (.fork (.tip (readKept 352 1 [0x10408004ac03e02000c900f8080029c003])) (.tip
  (readKept 1082 1 [])))) (.fork (.fork (.tip (readKept 178 2
  [0x200156011008004e4042020111d01d008004740700200119005008003b403e020100d00480800034011,
  0x2001f800d008007d803f020119e0020080067803a020119b00a0080066c03c020018600f808005f0041,
  0xf0080096004c])) (.tip (readKept 885 1 [0xfc08002c804102000a401040800128003]))) (.fork (.tip
  (readKept 505 1 [0x10808006c403e020013300f80800268003])) (.tip (readKept 1303 1
  [0x2001c700f008006fc03c02001b40104080064803c020018900c8080056403f02011240070080049000c,
  0x3e020026900fc080089404402001fb00d8080074803c]))))) (.fork (.fork (.fork (.tip (readKept 99 1
  [])) (.tip (readKept 755 1 [0xfc08004d4001]))) (.fork (.tip (readKept 424 3
  [0x124080065403f020018800f40800454003])) (.tip (readKept 1167 1 [0xfc08002d0001])))) (.fork (.fork
  (.tip (readKept 259 4
  [0x2001c500f408006e0052020019c00d008005c404b020112801e808004a002e02000ea01600800218012,
  0x20123b015008008ec043020023600f808048180120200206010c08007b400a02001da00f80804714018,
  0x2e020027b00b80800924041])) (.tip (readKept 975 1 [0xfc08006b0001]))) (.fork (.tip (readKept 573
  1 [0xfc0800950001])) (.tip (readKept 1418 2
  [0x108080050c03a02000f400fc08002e8041020003600f8080005c005])))))) (.fork (.fork (.fork (.fork
  (.tip (readKept 45 1 [0x4102001b900fc0800580043020015400fc080054403f02000d701100800288006])) (.tip
  (readKept 698 1
  [0x2001f90104080068404202001700104080053003f020014100d008003cc041020008a004c0800068009,
  0xe0080084c03f]))) (.fork (.tip (readKept 384 1
  [0x20021c0110080080003402001ea015008004b004e020012700f0080040003402000e000d0080033800c,
  0x3e020025701200800928041020024201040804884042])) (.tip (readKept 1131 2
  [0x108080075803e02001c6010408006a0003])))) (.fork (.fork (.tip (readKept 207 1 [0xfc0800224001]))
  (.tip (readKept 925 1 [0xfc0800174001]))) (.fork (.tip (readKept 542 1
  [0x42020022d00fc080048c04202000bc00e8080026c004])) (.tip (readKept 1335 1 [0xfc0800124001])))))
  (.fork (.fork (.fork (.tip (readKept 145 1 [0xa00800840058020018d00fc080059c003])) (.tip (readKept
  837 1 [0x2002640108080097403e0200250010808008d003602001d600b0080071804402001a40110080065c008,
  0x3f]))) (.fork (.tip (readKept 465 1 [0xfc080071c001])) (.tip (readKept 1220 1
  [0xfc0800144001])))) (.fork (.fork (.tip (readKept 310 2 [0x104080076c03f020014d01080800164003]))
  (.tip (readKept 1022 1
  [0x2001d4011808006f404802001bb00f808004dc01c020011b00c0080035003a02000930110080020c010,
  0x20026100fc080096c0420200240011808008fc03a020023100e0080085405a020020a0090080078803e, 0x3a])))
  (.fork (.tip (readKept 617 1 [0xf80800758001])) (.tip (readKept 1468 1
  [0x3402001f500a0080065403e020018800d00800000004]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 31 1 [0x104080027403f020003501040800014003])) (.tip (readKept 1533 1
  [0xfc0800098001]))) (.tip (readKept 674 1 [0x3f020017301040800084002]))) (.fork (.tip (readKept
  369 1 [0x20023f015008008c40460200215010c080075004602001bd00fc08006b403502001ab0130080035000b,
  0x12c08009e8046020026701280800984034])) (.tip (readKept 1106 2
  [0x10808008b803e020020201140800778003])))) (.fork (.fork (.tip (readKept 199 1
  [0x20119e0180080067801c020019b00fc08004e403f020111d0080080047404802000ed01300800034009,
  0xf408007e0041])) (.tip (readKept 909 1 [0x41020017f00f80800570028020007601200800184004]))) (.fork
  (.tip (readKept 524 1 [0x4202001f601080800678022020019b00f00800034004])) (.tip (readKept 1322 1
  [0x2001d3011008046f803e02011bc00fc08006d80420201191011008045a0048020115a01c0080443c013,
  0x201270010408049b003f020126300f80804860060020120e01e0080083804402011eb00a8080474c008,
  0xf808049d8042020127500fc08049d0041]))))) (.fork (.fork (.fork (.tip (readKept 128 1
  [0x10408006b0042020016b01040800468046020010d010408003c004402000c2010408002dc007])) (.tip (readKept
  796 1 [0x4202000be010808002b0002]))) (.fork (.tip (readKept 450 1
  [0x2001ec010808007a004102001df00f80800774030020013a015008001d0046020005a00f008000e0009,
  0x110080089003a])) (.tip (readKept 1192 1 [0x104080044c001])))) (.fork (.fork (.tip (readKept 291
  1 [0x20022600d0080077003202001ca0130080068002e020019800fc0800508048020012600e00800214013,
  0x20026600f00800994044020025c00f8080093c041020024d0104080092c0650200247012808008e403f,
  0xfc08009dc03f020027200f008009ac03c])) (.tip (readKept 1004 1
  [0xe008009f4041020022c00f008007a803f02001d000fc0800674044020012c0120080040c007]))) (.fork (.tip
  (readKept 590 1 [0xfc0800370001])) (.tip (readKept 1436 1 [0xfc0800160001])))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 64 1 [0x10408005b004202001650104080055c04102000d800fc08002cc005]))
  (.tip (readKept 722 2 [0x10c08007a403d02001d900f80800528003]))) (.fork (.tip (readKept 398 4
  [0x200274010408009c003f020026300f0080061403c020016800d00800568070020010f00e8080008c008, 0x3f]))
  (.tip (readKept 1149 1 [0x5802001ca00a00800680002])))) (.fork (.fork (.tip (readKept 243 1
  [0xfc080065c001])) (.tip (readKept 945 1 [0xfc08008c8001]))) (.fork (.tip (readKept 559 1
  [0x20013f00c008004f8036020010b004008003fc04602000fb0130080039800802000e30130080015c00f,
  0x110080096803c020022300f8080087c030020021a0170080081c0280200202010808007bc060])) (.tip (readKept
  1364 1 [0xfc0800150001]))))) (.fork (.fork (.fork (.tip (readKept 158 1
  [0x10408004d803f020007e01040800024003])) (.tip (readKept 860 1 [0x10808006d4001]))) (.fork (.tip
  (readKept 489 1 [0x3e02001cb00fc08000c8002])) (.tip (readKept 1273 1 [0xfc08001c4001])))) (.fork
  (.fork (.tip (readKept 345 1 [0x3f020015400f80800288002])) (.tip (readKept 1052 2
  [0x200266011c080099403c020025c00cc080091c04802001dc00fc080470c00802001c3010808006a800a,
  0x3f0200277017008009ac048]))) (.fork (.tip (readKept 636 1 [0x3f020017301040800084002])) (.tip
  (readKept 1486 6 [0x1040800090001])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 14 1 [0xfc080059803f020007f01040800010003])) (.tip (readKept 1526 1
  [0x1240800664041020017b00d0080048404102000a500d00800100005]))) (.tip (readKept 663 1
  [0x2011c501c0080071404602001b80070080067002c0201128003008004a006402000ea00fc08002a8012,
  0x20123b00e008008ec03a0200236010c080481807c020020600e808007b404102011da01b00800768046,
  0x64020027b0190080092403f]))) (.fork (.tip (readKept 362 1 [0x3f02000c300fc0800044002])) (.tip
  (readKept 1100 2 [0x4402001bf00fc08000a8002])))) (.fork (.fork (.tip (readKept 188 1
  [0x41020012d010808004ac03e02000d100f00800324004])) (.tip (readKept 892 1
  [0x3f02000cc01040800104002]))) (.fork (.tip (readKept 514 2
  [0x2001ea00e8080079803e02001c200f408004b003c02001270108080040004402000e00130080033800d,
  0x108080095c03e020024a0050080088403c020020501100800800047])) (.tip (readKept 1310 1
  [0x2001d3012008006f803c02001bc010c0800644048020016801400800568041020110f0180080043c012,
  0x200274010808009c0042020026c00f8080098c03e020021801c0080083803e02001ff012008007ac024,
  0x3c0200276011008009d403e]))))) (.fork (.fork (.fork (.tip (readKept 123 2
  [0x440200148010408000cc002])) (.tip (readKept 772 1 [0x1040800198001]))) (.fork (.tip (readKept
  438 2 [0x10408008ac042020018c01080800524041020011600e808003e403a020006c00f80800154007])) (.tip
  (readKept 1177 2 [0x1040800078001])))) (.fork (.fork (.tip (readKept 278 1
  [0xf0080083804402001d300fc08006f8003])) (.tip (readKept 993 1 [0xfc0800630001]))) (.fork (.tip
  (readKept 579 1 [0xfc08004e8001])) (.tip (readKept 1424 1
  [0x104080040403f02000b500fc0800028003])))))) (.fork (.fork (.fork (.fork (.tip (readKept 56 1
  [0x4102001db010808005d0041020016e010808005a403f020014d01040800364006])) (.tip (readKept 706 1
  [0xe8080066404102000a500d00800100003]))) (.fork (.tip (readKept 393 1 [0xfc08006c0001])) (.tip
  (readKept 1142 3
  [0x2001e90148080076400a02001c100f408005e004c02001630160080052807c020012f014808001f000f,
  0xf0080091003e02002380118080084800a020021100fc080081004102001f2010808007c4022])))) (.fork (.fork
  (.tip (readKept 218 1 [0x3a02001f6019c080066c03f020018601180800034004])) (.tip (readKept 937 1
  [0xfc080486803f02001cc0108080050c03c02000f400fc08002e8041020003600f8080005c007]))) (.fork (.tip
  (readKept 547 1 [0xfc0800190001])) (.tip (readKept 1348 1
  [0xf40800814042020020001040800410003]))))) (.fork (.fork (.fork (.tip (readKept 153 1 [])) (.tip
  (readKept 855 1 [0xfc08003e4001]))) (.fork (.tip (readKept 483 1
  [0x3f02001e700f8080072c041020017900fc08000c8004])) (.tip (readKept 1244 1
  [0xfc080072804102001a000fc0800660003])))) (.fork (.fork (.tip (readKept 333 1 [])) (.tip (readKept
  1041 1 []))) (.fork (.tip (readKept 626 1 [0xfc08004a0001])) (.tip (readKept 1472 1
  [0x104080091c04102002330108080072803c02001c301080800660005]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 43 1 [0x3f020015f0104080039003f02000a1010408000ec004])) (.tip
  (readKept 1539 3 [0x3f020017d01400800488042020010900f40800158004]))) (.tip (readKept 680 2
  [0xf40800664001]))) (.fork (.tip (readKept 375 1 [0x1040800868001])) (.tip (readKept 1120 2
  [0x41020023000f808007c003802001d2010808006d0036020016d01200800490006])))) (.fork (.fork (.tip
  (readKept 201 1
  [0x201173018008005cc03d020014500f80800510030020012000e008003a403f02010210080080008400a,
  0x3e02001fe0104080075c041])) (.tip (readKept 916 1
  [0x10408004a803c02001130110080037403c020009e01100800234005]))) (.fork (.tip (readKept 530 1
  [0xfc080093c03c02002470120080077004402001c300fc08006a8005])) (.tip (readKept 1328 1
  [0x20025900fc0800858044020020b00f408007d003b02001e100f808006d403b020011c00f80800370008, 0x45])))))
  (.fork (.fork (.fork (.tip (readKept 136 1
  [0x104080064003e020018c00fc08005fc0440200149010408002f804c020007600f00800184007])) (.tip (readKept
  806 2 [0x3f020012300f808003b8002]))) (.fork (.tip (readKept 458 2
  [0x2001b700f008006440500200185012008005a005c020015a0104080443c048020010f01c0080008c01d,
  0x20022700fc080086004b020020e00fc08007fc05002001eb014c080074c03402001be012008006f0044,
  0x20026a00f008009a004402002630108080097c041020025e00d0080092004c020023500e808008bc042,
  0x11008009d803a0200275011808009d003a020027000fc08009b0030])) (.tip (readKept 1207 1
  [0x160080086804202001ef011008004f803802000e600f0080038c005])))) (.fork (.fork (.tip (readKept 296
  1 [0xfc080014c001])) (.tip (readKept 1012 1
  [0x2011c60190080071803a02001a80148080069004202001970104080051c03802001300120080021c011,
  0x200264010c080097403f02002560110080094003e020023a010408008a003f020021700a00800758042,
  0x10408009f803a]))) (.fork (.tip (readKept 609 4
  [0x104080099003f020025d00e0080075803c02001c600f808006a0005])) (.tip (readKept 1454 1
  [0x3e02000f300f00800068002])))))) (.fork (.fork (.fork (.fork (.tip (readKept 81 2
  [0x4202001a900fc0800554002])) (.tip (readKept 746 1 []))) (.fork (.tip (readKept 410 1
  [0xf8080093c03b020024700e0080077000c02001c3010408006a8005])) (.tip (readKept 1154 2
  [0x2001d500cc080465401402001950104080054c004020011500b008003b003e020100000180800000009,
  0x19008007d403a])))) (.fork (.fork (.tip (readKept 255 1 [0x4802001ca00e00800680002])) (.tip
  (readKept 956 1 [0x41020024f00fc08008e403a02001dc0138080070c004]))) (.fork (.tip (readKept 567 1
  [0xfc08006b8001])) (.tip (readKept 1382 1 []))))) (.fork (.fork (.fork (.tip (readKept 166 3
  [0x200211010408007c403a02001e900f4080070404c020019a010408044bc04e020012f00d008003c4009,
  0xfc0800910025])) (.tip (readKept 878 1
  [0x42020015500f8080036c04202000cd00f808002b403e020006700fc0800114006]))) (.fork (.tip (readKept
  495 1 [0xfc0800694001])) (.tip (readKept 1287 1 [0xfc08007c0001])))) (.fork (.fork (.tip (readKept
  349 1 [0x10808006a403e02001a700fc0800554003])) (.tip (readKept 1071 1 []))) (.fork (.tip (readKept
  644 1 [0xfc08000f8001])) (.tip (readKept 1491 1 [0x1c0080072801002001a000fc08001f4003]))))))))))

/-- The pivots of step 37. -/
noncomputable def step37Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 235 239 1 (-12) [] [])) (.tip (readPivot 1357 1361 1 (-12) []
  [0xd00801538001]))) (.tip (readPivot 830 400 1 (-12) [] [0x130080063c001]))) (.fork (.tip
  (readPivot 156 160 1 (-12) [] [])) (.tip (readPivot 649 653 1 12 [] [])))) (.fork (.fork (.fork
  (.tip (readPivot 1477 1483 1 (-12) [] [])) (.tip (readPivot 1030 1035 1 (-12)
  [0x10c08008fc03a020023100e8080082804602001e200fc080075004302001bd00e8080046c007]
  [0x1080805568050020055a01080805148050020045200d00801030005]))) (.tip (readPivot 254 257 1 (-12) []
  [0x1100800420001]))) (.fork (.tip (readPivot 553 557 1 (-12) [] [0xd008008a8001])) (.tip
  (readPivot 402 406 1 (-12) [] []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 1532 1535 1 12
  [] [])) (.tip (readPivot 1326 1329 2 (-24) [0x4602001cb00e008004e002c0200054010c08000c8004]
  [0xa008014c8041020124c01800800930003]))) (.tip (readPivot 730 215 1 12 [] [0xd00800350001])))
  (.fork (.tip (readPivot 894 897 1 12 [] [0x1300800e08001])) (.tip (readPivot 242 247 1 (-12) []
  [])))) (.fork (.fork (.fork (.tip (readPivot 1410 1413 1 (-12) [] [0xd00801618001])) (.tip
  (readPivot 1051 1055 1 12 [0x4702001fb00f808007c002f02001d200f0080071c03e020112400600800490006]
  [0x2004dc0104080536c04802004db01300801070041020134a01500800d2803f020134900b00800d24008, 0x10])))
  (.tip (readPivot 53 59 1 (-12) [0xf8080055004102000d700f80800288003] [0xd008000e0001]))) (.fork
  (.tip (readPivot 1388 1393 1 (-12) [] [])) (.tip (readPivot 302 82 1 12
  [0xfc08005c8041020016a00f80800588041020016100f8080051804102000d20108080022c007]
  [0x4c020015400d00800174002])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 756 760 1 12
  [] [])) (.tip (readPivot 992 1365 1 48 [0xfc0800634041020017500fc08003a0003] [0x400801548001])))
  (.tip (readPivot 1146 1448 1 (-24) [] []))) (.fork (.tip (readPivot 1493 1499 1 (-12) []
  [0xd00801760001])) (.tip (readPivot 130 143 1 12
  [0x44020018c00fc08005fc044020014900d008003e404102000be00d008001b0006] [0x10c0804f98001])))) (.fork
  (.fork (.fork (.tip (readPivot 1476 1482 1 (-12) [] [])) (.tip (readPivot 1289 1295 1 12
  [0x10808006a0001] [0x130080143004102010f4018008003d0003]))) (.tip (readPivot 720 724 1 12 [] [])))
  (.fork (.tip (readPivot 252 266 1 4 [] [])) (.tip (readPivot 1058 1061 1 (-12) [] []))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 732 739 1 24 [] [])) (.tip (readPivot 529 533 1 12
  [0xf808007c003802001d201200800490003] [0x1300800848001]))) (.tip (readPivot 414 420 1 (-12) []
  []))) (.fork (.tip (readPivot 810 814 1 12 [] [0x1300800cc0001])) (.tip (readPivot 390 394 1 12 []
  [])))) (.fork (.fork (.fork (.tip (readPivot 1434 1438 1 (-12) [] [])) (.tip (readPivot 834 838 1
  12 [0x35020020e00f008007ac04302001d300fc080443c004] [0x7002004da01300800d14002]))) (.tip
  (readPivot 678 682 2 48 [0x3f020014c00fc080050403e020011101040800228004]
  [0x4402015c401800801710002]))) (.fork (.tip (readPivot 534 538 1 (-12) [] [0x400800e78001])) (.tip
  (readPivot 1284 1290 1 12 [] []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot
  1 33 1 12 [] [])) (.tip (readPivot 176 699 2 (-48)
  [0x2001770104080054c042020011e00100800454064020010e013008003b003a02000b90058080000000e,
  0x2e02001f7013008007d403a02001d500cc0804654038020019500f00800620042]
  [0x2012a201800800a8803e020227c006808049f0020020027c011008049e006002002780040080032400c,
  0x4402014e8018008013a004102012da01800800b68056]))) (.tip (readPivot 36 40 1 12 [0x10408001e0001]
  []))) (.fork (.tip (readPivot 792 795 1 (-12) [] [0xd00800c70001])) (.tip (readPivot 223 227 1
  (-12) [] [0xd00800380001])))) (.fork (.fork (.fork (.tip (readPivot 1182 1186 1 (-12) []
  [0xd00801284001])) (.tip (readPivot 872 957 2 (-24)
  [0xf808008d403f020022700f808007ac04202001be00f808006dc03c02001680090080043c007]
  [0x420201573014008015cc002]))) (.tip (readPivot 1165 1089 4 (-12) [0x10408000cc001]
  [0x13008010f8001]))) (.fork (.tip (readPivot 30 37 1 12 [] [0x34020002600d00800088002])) (.tip
  (readPivot 474 478 1 12 [] []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 740 747 1 (-144)
  [] [])) (.tip (readPivot 1313 1319 1 12 [0xe808006a0001] [0x1300801490001]))) (.tip (readPivot 625
  631 1 12 [] []))) (.fork (.tip (readPivot 1492 1498 1 (-12) [] [0xd00801764001])) (.tip (readPivot
  1297 1301 1 (-12) [] [0xd00801448001])))) (.fork (.fork (.fork (.tip (readPivot 985 989 1 (-12) []
  [])) (.tip (readPivot 1352 1306 1 6
  [0x104080092003f0200235010408006dc042020018500f808005a0047020015a00fc080008c007]
  [0x201573012008015cc028020056600e8080146403e020146b00c008011ac03f020126100e00800984008, 0x41])))
  (.tip (readPivot 1390 1396 1 (-12) [] [0xd008015cc001]))) (.fork (.tip (readPivot 854 857 1 12 []
  [])) (.tip (readPivot 487 1137 1 (-24) [0xfc0800760001]
  [0x16008011b8070020024e00400800934003])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot
  120 127 1 6 [] [0x16008006c8001])) (.tip (readPivot 961 843 1 24
  [0xf8080083803f02001ff0108080074c003] [0xa00800d20001]))) (.tip (readPivot 1096 863 1 (-12) []
  [0x1300800d70001]))) (.fork (.tip (readPivot 895 899 1 12 [] [0x1300800e00001])) (.tip (readPivot
  1243 1249 1 (-12) [] [])))) (.fork (.fork (.fork (.tip (readPivot 1435 1439 1 (-12) [] [])) (.tip
  (readPivot 716 633 1 (-144) [0x11808007d8046020019e00d0080066c03a020011d00e80800034005]
  [0x3e02014ea00c008013a803e02012a300c00800a8c004]))) (.tip (readPivot 1266 1269 1 12 []
  [0x13008013d8001]))) (.fork (.tip (readPivot 331 309 1 24 [] [])) (.tip (readPivot 488 491 1 (-12)
  [] [0x400800938001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 1334 1337 1 (-12) [] []))
  (.tip (readPivot 715 719 1 12 [0x10c08007a403d02001d9019008004bc003]
  [0x1300800b30046020127401c008009d003e02010ea00c008003a8005]))) (.tip (readPivot 577 583 1 (-12) []
  []))) (.fork (.tip (readPivot 907 911 1 (-12) [0xf808002dc001] [0xd00800e30001])) (.tip (readPivot
  426 430 1 12 [0x3e0201128001808004a0002] [0x13008006b4001])))) (.fork (.fork (.fork (.tip
  (readPivot 60 332 1 12 [] [])) (.tip (readPivot 50 337 1 (-12)
  [0x3f020016c010408003c804102000d800fc08002cc004] [0x16008004c8001]))) (.tip (readPivot 1412 1155 1
  4 [0xf0080058c001] [0xf00801210001]))) (.fork (.tip (readPivot 1279 1283 1 (-12) []
  [0xd00801400001])) (.tip (readPivot 1497 203 3 (-12)
  [0x64020019b010408004e403802000ed00d00800034004] [0x1c00800b60058020011001300800320003]))))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 10 329 1 12 [] [])) (.tip
  (readPivot 1152 1156 2 48
  [0x2001e900fc080476401702001d900e808005e00580200163017408044bc068020012f013008004b8009,
  0x10408047a4069]
  [0x2005ab0110080539806002004e601580804a8006002002a000fc08083a803602010ea00c008003a8009,
  0x10808056ac050]))) (.tip (readPivot 593 599 1 12 [] [0x1300800950001]))) (.fork (.tip (readPivot
  61 87 1 (-12) [] [0x1300800534001])) (.tip (readPivot 378 382 1 12 [] [])))) (.fork (.fork (.fork
  (.tip (readPivot 27 71 1 12 [] [0x13008000b0001])) (.tip (readPivot 217 221 1 12
  [0x3d02001e9010c080076403f020112f00c808004bc004]
  [0xf8080539803002004e600c808049d00180200274010808043a805002000ea01300800368007]))) (.tip
  (readPivot 274 683 1 24 [0x1080800480001] [0xa00800aa0001]))) (.fork (.tip (readPivot 666 669 1 12
  [] [0x1300800a78001])) (.tip (readPivot 276 282 1 12 [] []))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 742 749 1 (-144) [] [])) (.tip (readPivot 1327 1331 1 (-12) [0x3c020013a00d808001d0002]
  [0x34020053001040804938048020024e00a00800934004]))) (.tip (readPivot 1230 1236 1 12 [] [])))
  (.fork (.tip (readPivot 769 773 1 (-12) [] [0x58020043200d00800c08002])) (.tip (readPivot 1242
  1248 1 (-12) [] [])))) (.fork (.fork (.fork (.tip (readPivot 548 551 1 12 [] [])) (.tip (readPivot
  965 971 1 12 [0x410200234010408006a004202001a40108080065c004]
  [0x1300800f2003e02010f4006008003d0003]))) (.tip (readPivot 72 76 1 (-12)
  [0x4102000e400fc0800284002] [0x1300800160001]))) (.fork (.tip (readPivot 330 308 1 24 [] []))
  (.tip (readPivot 1016 1019 1 12 [] [0x160080100803f02013e600800800f98003])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readPivot 121 435 1 24 [] [])) (.tip (readPivot 858 862 1 (-24)
  [0x3e02001cb011008004e003f020012300fc08000c8004] []))) (.tip (readPivot 1147 1449 1 (-24) [] [])))
  (.fork (.tip (readPivot 1260 1264 1 (-12) [] [0xd008013c8001])) (.tip (readPivot 168 172 1 (-12)
  [0x3f020011001180800340002] [0x13008011f803f020110000e00800400003])))) (.fork (.fork (.fork (.tip
  (readPivot 1363 1369 1 (-12) [] [])) (.tip (readPivot 570 574 1 12 [0x1100800370001]
  [0xa008015ac001]))) (.tip (readPivot 342 346 1 12 [0x1080800288001] [0x16008004d8001]))) (.fork
  (.tip (readPivot 588 594 1 12 [] [])) (.tip (readPivot 490 1139 1 (-24) [0xf808006f4001] [])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 912 1262 1 48 [] [])) (.tip (readPivot 1501 1505 1
  (-12) [0x4202001a40108080065c002] [0xd00801778001]))) (.tip (readPivot 973 977 1 (-12) [] [])))
  (.fork (.tip (readPivot 1164 1168 1 12 [] [])) (.tip (readPivot 1227 1475 1 3 []
  [0xf40801700001])))) (.fork (.fork (.fork (.tip (readPivot 1362 1368 1 (-12) [] [])) (.tip
  (readPivot 1470 1473 1 24 [0x108080083803c02001b700e0080043c003] [0x1c00801368001]))) (.tip
  (readPivot 338 105 2 (-12) [0x41020016e010408005a404102000d900f80800164004]
  [0x160080059c03a020016000e808001a8003]))) (.fork (.tip (readPivot 1417 1421 1 (-12) [] [])) (.tip
  (readPivot 1280 1371 1 24 [0xfc0800470001] []))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 0 32 1 12 [] [])) (.tip (readPivot 138 142 1 12
  [0xf8080063403e02000f500fc0800208003] []))) (.tip (readPivot 62 65 1 12 []
  [0x4c020014a00d00800150002]))) (.fork (.tip (readPivot 498 504 1 (-12) [] [])) (.tip (readPivot
  990 994 1 12 [] [0xa00800f98001])))) (.fork (.fork (.fork (.tip (readPivot 301 305 1 (-12) []
  [0xd008004b8001])) (.tip (readPivot 866 1360 2 (-24) [0x3e020022e01140800778002]
  [0xa00801584001]))) (.tip (readPivot 703 1479 1 144 [0xfc0800228001]
  [0x3e02015c400c00801710002]))) (.fork (.tip (readPivot 763 767 1 12 [] [0x1300800bf0001])) (.tip
  (readPivot 938 941 1 (-12) [] [0xd008016c8001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot
  883 887 1 12 [] [0x1300800dd0001])) (.tip (readPivot 1057 1311 1 12
  [0x1a008007a803f02001d0006008004b0003] [0xd00801470001]))) (.tip (readPivot 602 607 1 (-12) []
  []))) (.fork (.tip (readPivot 805 809 1 12 [] [0x1300800c98001])) (.tip (readPivot 972 980 1 (-12)
  [] [0x3402003d300d00800f40002])))) (.fork (.fork (.fork (.tip (readPivot 1272 1276 1 12 [] []))
  (.tip (readPivot 1062 417 1 (-72)
  [0x200218017c080083803b02001ff00fc080074c04802001be011808006f0042020110f0140080043c008, 0x3b]
  [0x41020119e01200800678002]))) (.tip (readPivot 49 55 1 (-12)
  [0xfc08003c803f02000d8010408002cc003] [0xd00800c18001]))) (.fork (.tip (readPivot 726 729 1 (-12)
  [] [0xd00800b68001])) (.tip (readPivot 565 477 1 24 [0xfc08006e8001] [0xa00800768001])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 1194 1200 1 (-12) [] [])) (.tip (readPivot 1046 388 1
  6 [0x43020020000fc08007b8043020012701080800400004]
  [0x4c02004ba0104080463c048020018f0118080060c004]))) (.tip (readPivot 1366 1372 1 (-12) []
  [0xd0080156c001]))) (.fork (.tip (readPivot 1090 1095 1 (-12) [] [0xd00801120001])) (.tip
  (readPivot 418 423 1 (-12) [] [0xd008006a0001])))) (.fork (.fork (.fork (.tip (readPivot 984 988 1
  (-12) [] [])) (.tip (readPivot 466 472 1 12
  [0x3d0200247010408008cc03a02001dc0108080072803f02001aa01080800660006]
  [0xfc08049b8038020026e0130080075c003]))) (.tip (readPivot 1265 1271 1 (-12)
  [0x4c020007600f00800184002] [0xd008013d0001]))) (.fork (.tip (readPivot 589 595 1 12 [] [])) (.tip
  (readPivot 1394 621 1 (-6) [] [0x11808009b8001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot
  18 22 1 (-12) [] [0xd00800060001])) (.tip (readPivot 370 461 2 (-24)
  [0x2000ff011808003ec03402000f40150080038c03e02000ba0130080015c042020003600f0080005c018,
  0x2001de00f8080073003f02001c90158080070004302001930110080050c036020010b00f00800428010,
  0x20022300f8080087c043020121a01800800868046020020700f0080080804602001ef0104080477804a, 0x3c]
  [0x20145e01c0080117803c020136800800800da0028020023000a0080072807a0201178018008005e000f,
  0xfc080552002002005480160080147806d02014cf0104080532806002004ca004008012e0043]))) (.tip (readPivot
  919 923 1 (-12) [0xf008002dc001] [0x7002004f200d00800e60002]))) (.fork (.tip (readPivot 930 934 1
  (-12) [] [0xd00800e94001])) (.tip (readPivot 463 469 1 12 [] [])))) (.fork (.fork (.fork (.tip
  (readPivot 1440 1443 1 12 [] [0x1300801690001])) (.tip (readPivot 650 687 1 (-288)
  [0x15408007a402b02001d900fc0800600003] [0x4402012ac01800800ab0002]))) (.tip (readPivot 697 701 1
  (-12) [] [0x3402002ba00400800a98002]))) (.fork (.tip (readPivot 1116 1119 1 (-12) [0xf80800380001]
  [0xd00801180001])) (.tip (readPivot 1520 1144 1 6 [0x50080075803c02001c6011008001c8003]
  [0x40080165c034020058600fc080535802002004d600e808011dc005]))))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 1506 1400 1 (-12) [] [])) (.tip (readPivot 1098 1102
  1 (-12) [] [0xd00801134001]))) (.tip (readPivot 884 771 1 (-12)
  [0x104080027c041020004801080800048003] [0xa00800df004c020030400a00800314003]))) (.fork (.tip
  (readPivot 976 983 1 (-24) [] [])) (.tip (readPivot 648 652 1 12 [] [])))) (.fork (.fork (.fork
  (.tip (readPivot 1069 1073 1 (-12) [] [])) (.tip (readPivot 1206 963 1 (-12)
  [0x20022c010808007b801e02001ea01040800740062020012c0110080049c03c02000e000e00800338008, 0x3f]
  [0x58020051c0124080533802802004ba00d00800f00004]))) (.tip (readPivot 288 292 1 (-12) [] [])))
  (.fork (.tip (readPivot 433 813 1 12 [] [0x19008013e4001])) (.tip (readPivot 403 407 1 (-12) []
  []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 913 1263 1 48 [] [])) (.tip (readPivot 496
  1354 2 24 [0x90080088404c020020500d0080080004702001ea00e408004b0044020012701600800410007]
  [0x1600801524001]))) (.tip (readPivot 694 299 1 12 [] [0xd008004a0001]))) (.fork (.tip (readPivot
  306 356 1 12 [] [])) (.tip (readPivot 170 173 1 (-12) [] [0x2802005a600a00800420002])))) (.fork
  (.fork (.fork (.tip (readPivot 298 1487 1 (-12) [] [0xd00801730001])) (.tip (readPivot 284 220 6
  (-24) [0x200245013c08008ec0190200206010408007b404102011c5012c08007140410201128013808004a000a,
  0x34020025200e8080092403f]
  [0x13008016f003202010fa006008003e803d02010ec00a008003b003f02010eb00e008003ac007]))) (.tip
  (readPivot 336 313 1 12 [] [0x4c02001540130080054c002]))) (.fork (.tip (readPivot 794 807 1 (-48)
  [0x3e02000af01080800270002] [0xa00801120001])) (.tip (readPivot 865 869 1 12 []
  [0x1300800d88001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 194 1189 1 (-12) []
  [])) (.tip (readPivot 258 261 2 48 [0x13c08007a403102001d900e8080058c070020012f00f80800298005]
  [0xf8080569003002005a4012408049d0028020010d00dc08043a8005]))) (.tip (readPivot 1190 1083 1 24
  [0xfc0800434001] []))) (.fork (.tip (readPivot 782 364 1 (-12) [] [0xd008005ac001])) (.tip
  (readPivot 1308 1314 1 12 [] [])))) (.fork (.fork (.fork (.tip (readPivot 816 820 1 (-12) []
  [0xd00800ccc001])) (.tip (readPivot 1292 717 6 24
  [0x1c008008ec041020023600b8080081805802001c5019008004a0005]
  [0xf8080538c03002004e300dc08043e803f02010ec00e008003b003f02010eb00e008003ac007]))) (.tip
  (readPivot 42 46 1 (-12) [] [0xd008000b4001]))) (.fork (.tip (readPivot 775 779 1 12
  [0x108080022c001] [])) (.tip (readPivot 612 618 1 12 [] []))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 982 1001 1 24 [] [])) (.tip (readPivot 942 946 1 12 [] []))) (.tip (readPivot 1158 902
  1 12 [0xf8080047c001] [0x1040805234060020048d00d00801228058020043000d00800e14005]))) (.fork (.tip
  (readPivot 889 893 1 (-12) [] [0x5802004a400d00800de8002])) (.tip (readPivot 367 371 1 12 []
  [0xd00800720001])))) (.fork (.fork (.fork (.tip (readPivot 1428 1432 1 (-12) [] [0xd0080165c001]))
  (.tip (readPivot 1010 165 1 (-12)
  [0x20023900f808008cc04102002260178080077003c02001ca0160080070c04202001aa00f0080066000e,
  0x44020026b0110080099403b020025c0110080093c03f020024b008c080091c036]
  [0x40080144c041020126e012008009b802802001d701300800298005]))) (.tip (readPivot 78 781 1 12
  [0x1040800588001] [0x4c02001540130080054c002]))) (.fork (.tip (readPivot 86 89 1 (-12) []
  [0x1300800c18001])) (.tip (readPivot 174 177 2 24
  [0x7302001e900340800764053020112f018008004bc04c020012e01300800298006]
  [0x2004e601580804a8006002002a001080804434050020010d004408043a803002000ea016008002c800b,
  0x10808056ac05002005ab00f00805398020]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 1402 1463 1 12 [] [])) (.tip (readPivot 1282 1109 1 12 [0x104080046c001]
  [0x28020055a00d00801148002]))) (.tip (readPivot 948 952 1 (-12) [] []))) (.fork (.tip (readPivot
  704 709 1 12 [] [])) (.tip (readPivot 502 515 1 (-24) [0x42020013701100800144002]
  [0x58020034000a008007ec002])))) (.fork (.fork (.fork (.tip (readPivot 1183 1187 1 (-12) []
  [0xd00801280001])) (.tip (readPivot 396 409 1 6
  [0xf008007a8042020012c00fc080040003e02000e000e80800338005]
  [0xf0080533802002004ce00a0080063c003]))) (.tip (readPivot 721 725 1 12 [] []))) (.fork (.tip
  (readPivot 1458 1462 1 12 [] [])) (.tip (readPivot 241 627 1 (-24) [0xfc0800680001]
  [0x16008009c0001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 1376 1384 1 (-24) [] []))
  (.tip (readPivot 1213 1217 2 (-24)
  [0x3f02002170140080069003402001970104080051c03c02001300110080021c006]
  [0x4802005b800a008012f80580201272010c08049c4070020027100e008006a8006]))) (.tip (readPivot 918 922
  1 (-12) [0x3c02000e70110080037403c020009e01100800234004] [0x4008013c4043020139c00d00800e64003])))
  (.fork (.tip (readPivot 660 664 1 12 [] [])) (.tip (readPivot 1296 1300 1 (-12) []
  [0xd0080144c001])))) (.fork (.fork (.fork (.tip (readPivot 822 828 1 (-12) [] [])) (.tip
  (readPivot 518 411 1 (-6) [0x4202001b7010408005a0042020015a00f8080008c004]
  [0x3a02005c101c008015cc03f020156600800801598004]))) (.tip (readPivot 52 58 1 (-12)
  [0x3e02001620104080058403f020015b00f4080051804202000d20110080022c006]
  [0x1300800550058020015301300800174003]))) (.fork (.tip (readPivot 844 849 1 (-12) []
  [0xd00800d48001])) (.tip (readPivot 601 1233 1 (-48) [0xfc08004b0001] [0x1c00801338001]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 1258 641 1 (-24) [] [])) (.tip (readPivot 372
  1232 1 (-12) [] [0x130080133c001]))) (.tip (readPivot 133 1017 1 24 []
  [0x3e02014f900c008013e4070020039d00d00800228004]))) (.fork (.tip (readPivot 827 833 1 (-12) []
  [0xd00800cf8001])) (.tip (readPivot 419 425 1 (-12) [] [0xd00800698001])))) (.fork (.fork (.fork
  (.tip (readPivot 823 829 1 (-12) [] [])) (.tip (readPivot 507 521 1 (-12)
  [0x41020020700f808004f8002] [0x34020020600a0080063803f0201178002008005e0004]))) (.tip (readPivot
  1126 1132 1 (-12) [] [0xd008011ac001]))) (.fork (.tip (readPivot 93 785 1 12 [] [])) (.tip
  (readPivot 228 232 1 12 [] []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 300 303 1 (-12) []
  [0xd008004c0001])) (.tip (readPivot 281 287 1 12 [0x3f0200234010808006a003e02001a400f8080065c004]
  [0x1300800470001]))) (.tip (readPivot 576 582 1 (-12) [] []))) (.fork (.tip (readPivot 1513 1407 1
  (-12) [0xfc08000d8001] [0x13008015f0001])) (.tip (readPivot 566 569 1 (-12) [] [])))) (.fork
  (.fork (.fork (.tip (readPivot 914 917 1 12 [] [0x1c008013b0001])) (.tip (readPivot 392 405 1
  (-12) [0x20026100fc08008fc04902002310110080085404202001d400f408006f403f02001ab01200800350009,
  0x110080099c04b] [0x1300800648001]))) (.tip (readPivot 481 1113 4 48 [0x41020010500fc0800094002]
  [0x400801158001]))) (.fork (.tip (readPivot 104 1173 1 24 [] [])) (.tip (readPivot 932 670 1 24
  [0x4202001b501040800310002] [0x400800924001])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 6 326 1 12 [] [])) (.tip (readPivot 1246 629 1 24 [] []))) (.tip
  (readPivot 38 41 1 12 [] [0x34020014a01300800150002]))) (.fork (.tip (readPivot 1441 1445 1 12 []
  [0x1300801688001])) (.tip (readPivot 222 225 1 (-12) [] [0xd00800388001])))) (.fork (.fork (.fork
  (.tip (readPivot 1188 1191 1 12 [] [0x13008012a0001])) (.tip (readPivot 1316 429 3 (-24)
  [0x2001da0104080471404502001c500fc08006e002e020019c010408044a006c0200128013008003a800c,
  0x410200245010408048ec05a020023b001c0800818046]
  [0x20020e0070080083401e02010fa002008003e803a02010ec004008003b003c02010eb008008003ac009,
  0x13008016f0064]))) (.tip (readPivot 334 311 1 24 [] []))) (.fork (.tip (readPivot 1040 1043 1
  (-12) [] [0x16008005e8001])) (.tip (readPivot 1235 1241 1 12 [] [0x1300801358001]))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 1530 1534 1 12 [] [])) (.tip (readPivot 1312 1317 1 12
  [0xe808006a8001] [0x1300801498001]))) (.tip (readPivot 416 421 1 (-12) [] []))) (.fork (.tip
  (readPivot 265 271 1 12 [] [0x1300800434001])) (.tip (readPivot 379 385 2 12
  [0x41020018a00fc08005bc042020013701380800144004] [0x58020034000a008007ec002])))) (.fork (.fork
  (.fork (.tip (readPivot 1185 1079 1 (-12) [] [0x13008010d0001])) (.tip (readPivot 608 970 4 (-24)
  [0x20025c0128080091c03e02002330130080077003c02001ca0150080070c03c02001aa00f00800660009,
  0xfc080099403f]
  [0x104080544c06002005130110080536006002004d8010c08049b8070020026e00a0080075c007]))) (.tip
  (readPivot 325 75 1 (-12) [0xfc0800010001] [0x1300800120001]))) (.fork (.tip (readPivot 1122 1128
  1 (-12) [] [])) (.tip (readPivot 1375 1379 1 (-12) [] [0xd00801580001])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 800 803 1 (-12) [] [])) (.tip (readPivot 1344 1347 1 12
  [0x1080800370001] [0x1300801510001]))) (.tip (readPivot 445 1029 1 (-24) [] []))) (.fork (.tip
  (readPivot 799 1275 1 (-24) [0xfc0800058001] [0x16008013e0001])) (.tip (readPivot 493 1351 1 12
  [0x1300800350001] [])))) (.fork (.fork (.fork (.tip (readPivot 1536 1540 1 (-12) [] [])) (.tip
  (readPivot 163 167 1 (-12) [0x41020021700b8080069003e020019700fc080051c048020013000e0080021c006]
  [0xe008016e0035020127200c008009c80410201271018008009c405802000f400d00800290007]))) (.tip
  (readPivot 655 659 1 (-12) [] [0xd00800a40001]))) (.fork (.tip (readPivot 762 765 1 12 []
  [0x1300800bf8001])) (.tip (readPivot 1395 623 1 6 [] [0xe808009b0001]))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 1514 1517 1 (-12) [] [])) (.tip (readPivot 714 718 1 12
  [0x2e0200206019008004a0002]
  [0x2004e4010c080538c05802004e301300800b3403f02010ec00e008003b003f02010eb00e008003ac009,
  0x10c0805390058]))) (.tip (readPivot 1159 903 1 12 [0x1040800024001]
  [0xfc080523c020020048f01040805230060020048c00d00800e10005]))) (.fork (.tip (readPivot 931 935 1
  (-12) [] [0xd00800e90001])) (.tip (readPivot 1321 1325 1 12 []
  [0x41020159c0120080167003d020159b00a0080166c004])))) (.fork (.fork (.fork (.tip (readPivot 546 550
  1 12 [] [])) (.tip (readPivot 1208 1066 6 12
  [0x2001ff00d008007ac07202001d300f008006f804c02001bc00e80800644034020016800a0080056800f,
  0xe808009d4043020027400f408009c003e020026c010c080098c03e02002180038080083803e]
  [0x13008010a4001]))) (.tip (readPivot 1148 1151 1 (-12) [] [0xa00801698001]))) (.fork (.tip
  (readPivot 132 139 1 (-12) [] [0xf808053e003002004f801c00800e70003])) (.tip (readPivot 1254 1257 1
  (-12) [0x41020019e00fc0800474002] [0x3402004ea00a00800a8c002]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 96 110 1 (-12) [] [])) (.tip (readPivot 613 1245 1 (-24)
  [0xfc080074c001] [0x1600801368001]))) (.tip (readPivot 1442 1456 1 (-6) [] [0x11808016bc001])))
  (.fork (.tip (readPivot 901 905 1 12 [] [])) (.tip (readPivot 440 1023 1 (-6) []
  [0x1900801400064020035c01300800ccc003])))) (.fork (.fork (.fork (.tip (readPivot 1519 1523 1 12 []
  [0x13008017c0001])) (.tip (readPivot 558 1009 1 (-12)
  [0x20112c00a808004b007002001040150080040003602000fc00d0080038004202010ce00d008001b4014,
  0x20022100f80800878058020020500a0080080003a02001ee011008047a805202001ea00ec080074003d,
  0x32020024a00f00800908045020022c01100800888008]
  [0x2004ba010c0805180070020046001100804da4060020036900a008008c8045020118f0140080063c010,
  0x2015490180080152403f020151c0020080147006d02014ce00fc080532c02002004cb010408052e8060, 0x41])))
  (.tip (readPivot 1070 789 1 12 [0xfc0800108001] [0x1c0080123c010020048c00d00800c48003]))) (.fork
  (.tip (readPivot 1123 1129 1 (-12) [] [])) (.tip (readPivot 522 673 1 48 [0x1f008004a0001] [])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 1212 427 1 (-4) [] [])) (.tip (readPivot 1370 1101 2
  (-48) [0x42020020200fc0800778002] [0x1600801584001]))) (.tip (readPivot 1447 1453 1 12 [] [])))
  (.fork (.tip (readPivot 793 797 1 (-12) [] [0x58020044400d00800c68002])) (.tip (readPivot 564 568
  1 (-12) [] [])))) (.fork (.fork (.fork (.tip (readPivot 744 748 12 (-144) [0xfc08000a0001] []))
  (.tip (readPivot 562 1013 2 (-12)
  [0x2001b401a0080062403e020116d00b008005b4044020015900d408044900300200124014008000a8012,
  0x20023000b0080089404a02001fb007008007c003202001d200e8080071c06002001c401a008006fc028,
  0x3f020026d00e008009a403e]
  [0x2003490040080084803e02011a000600800680042020119f01a0080067c07c020019d01300800668015,
  0x2014db0120080136c03402003f200f00804ef002002003bc01040804d28078020034a00fc0804d24008,
  0x104080570004802005c0016c08055c803c02014dc00e00801370044]))) (.tip (readPivot 80 783 1 24
  [0xfc08005a403f02000d901080800164003] [0xa0080059c03a0200160011808001a8003]))) (.fork (.tip
  (readPivot 1278 1281 1 (-12) [] [0xd00801408001])) (.tip (readPivot 1202 1209 1 6
  [0x108080049c001] [0xe808012e8001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 321
  1181 1 24 [] [])) (.tip (readPivot 1340 561 1 (-6)
  [0x3f02001ee00f0080049c03d0200100011408003f003602000e0011808001b4006]
  [0x7002004cb00fc0805180008020046000f80804da40300200369011808008c8006]))) (.tip (readPivot 198 679
  1 48 [] []))) (.fork (.tip (readPivot 1087 1093 1 (-12) [] [])) (.tip (readPivot 672 637 1 24
  [0xfc0800474001] [0xa00800a8c001])))) (.fork (.fork (.fork (.tip (readPivot 787 791 1 12 [] []))
  (.tip (readPivot 1008 1011 1 12
  [0x20020e00fc08007fc04802001eb00c8080074c03402001be00f808006f00420200191010c080443c009,
  0xfc080086002c] [0x1002004da01300800fd0002]))) (.tip (readPivot 144 148 1 12 [] []))) (.fork (.tip
  (readPivot 324 328 1 12 [] [])) (.tip (readPivot 1374 1378 1 (-12) [] [0xd00801584001]))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 643 647 1 12 [] [])) (.tip (readPivot 1034 460 1 6
  [0x2001ea0118080079803e020012c0110080049c0380200104010c080040003a02000fc0130080038000b,
  0xe0080088403d0200200010808007b8042]
  [0x160080152402802004cb01040805180048020046001040804da4048020036900e8080072c007]))) (.tip
  (readPivot 1225 1229 1 (-12) [] [0xd00801328001]))) (.fork (.tip (readPivot 1091 1097 1 (-12) []
  [0xd00801118001])) (.tip (readPivot 277 283 1 12 [] [])))) (.fork (.fork (.fork (.tip (readPivot
  157 161 1 (-12) [] [])) (.tip (readPivot 1065 231 2 (-48)
  [0x2001d60160080071804a02001a80160080069003c02001970104080051c03c02001300110080021c00d,
  0xf80800990048020023a011008008d0042020022a00fc080085c078]
  [0x20026c00f8080475803002001d600e008006a803f02010f4008008003d003f02010e400800800390011,
  0x2005b8004c080535801002004be010c0804f200580201272010c08049c4070020027100d408049b0030,
  0x400801778048]))) (.tip (readPivot 540 544 1 12 [] [0x130080087c001]))) (.fork (.tip (readPivot
  996 1000 1 (-12) [] [])) (.tip (readPivot 1525 1529 3 36 [0x11c0800514001]
  [0x19008017d803102015c50040080171404202012c401700800b1003a020112600400800498007])))))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 1507 1401 1 (-12) [] []))
  (.tip (readPivot 482 485 1 (-24) [0x10408007b003f02001e80104080076003f02001ba010408005e8005]
  [0x4008011b803f020124e00800800938003]))) (.tip (readPivot 1459 1437 1 (-12) [0xfc0800028001]
  [0x1300801668001]))) (.fork (.tip (readPivot 12 16 1 12 [] [])) (.tip (readPivot 1074 1081 1 (-24)
  [0xfc0800354001] [0x1600800bf8001])))) (.fork (.fork (.fork (.tip (readPivot 197 1193 1 (-12) []
  [0xd00801298001])) (.tip (readPivot 1031 1037 1 (-12)
  [0x11008008c804202002160108080083403a020020b0118080078404402001c801100800370007]
  [0xfc08055b0038020056c010408055ac048020056b00d00801028005]))) (.tip (readPivot 272 681 1 24
  [0x1080800444001] [0xa00800aa8001]))) (.fork (.tip (readPivot 206 209 1 (-12) [] [])) (.tip
  (readPivot 1299 251 1 (-12) [] [0x13008003e0001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot
  1256 639 1 (-24) [] [])) (.tip (readPivot 373 377 4 (-48) [0x3f02001ea010408004b0002] []))) (.tip
  (readPivot 692 297 1 12 [] [0xd008004a8001]))) (.fork (.tip (readPivot 84 776 1 12 [] [])) (.tip
  (readPivot 180 295 3 720 [0x45020014c00ec0800228002] [0x2a02015c400800801710002])))) (.fork (.fork
  (.fork (.tip (readPivot 924 928 1 12 [] [])) (.tip (readPivot 944 603 1 (-24) [0xfc08008c4001]
  [0x1600800960001]))) (.tip (readPivot 68 57 1 12 [0x3f020015b00fc080051804102000d20108080022c004]
  [0x1300800550058020015301300800174003]))) (.fork (.tip (readPivot 114 118 1 12 [] [])) (.tip
  (readPivot 864 868 1 12 [] [0x1300800d8c001])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 320 1180 1 24 [] [])) (.tip (readPivot 1247 1253 1 (-12) []
  [0x3402004e2016008009d0002]))) (.tip (readPivot 728 214 1 (-12) [] [0x1300800354001]))) (.fork
  (.tip (readPivot 499 503 1 (-12) [] [0xd008007e4001])) (.tip (readPivot 1309 1315 1 12 [] []))))
  (.fork (.fork (.fork (.tip (readPivot 1219 1223 1 12 [] [])) (.tip (readPivot 1045 1049 1 12
  [0x10808006c4001] [0x58020056c00fc08055ac008020056b01300801058058020020201300800600006]))) (.tip
  (readPivot 335 341 1 (-12) [] [0x340200152016008004d8002]))) (.fork (.tip (readPivot 754 191 1 12
  [] [])) (.tip (readPivot 446 449 1 12 [] [0xa00801008001]))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 1038 380 1 24 [] [])) (.tip (readPivot 943 947 1 12 [] []))) (.tip (readPivot 24 67 1
  12 [] [0x4c020001c0130080006c002]))) (.fork (.tip (readPivot 1406 1409 1 12 [] [])) (.tip
  (readPivot 510 516 1 12 [] [0x1300800808001])))) (.fork (.fork (.fork (.tip (readPivot 1274 1277 1
  12 [] [])) (.tip (readPivot 386 1054 6 144
  [0x20118501b00800614010020016801100804568048020015a00d4080443c018020010f01c0080008c017,
  0x2002180134080083804102001ff00a008007ac02702001d3018008006f804102011b7015008006dc041,
  0x11008009b0028020026a016008009a004302002630118080097c04c020024800d008008d4041]
  [0x20146b008008011ac04c020042a013008010a4041020134501200800d1402a020126100800800984011,
  0x2005c1011008055cc06002005730190080559803e020151900c0080146404202014da01400801368006,
  0xfc0805704038]))) (.tip (readPivot 1431 263 1 4 [0xf80800218001] [0x2802005a200f00800410002])))
  (.fork (.tip (readPivot 845 851 1 (-12) [] [0xd00800d40001])) (.tip (readPivot 1466 1469 1 12 []
  [0x3e02014e600c0080139803e02010ea00c008003a8004]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 154 1163 1 12 [] [])) (.tip (readPivot 974 549 1 48 [0xfc08004d0001]
  [0x400800888001]))) (.tip (readPivot 733 645 1 (-36) [] [0x5802002e200700800a08002]))) (.fork
  (.tip (readPivot 204 208 1 (-12) [] [])) (.tip (readPivot 605 611 1 (-12) [] [0xd00800980001]))))
  (.fork (.fork (.fork (.tip (readPivot 1332 1338 1 (-12) [] [0xd008014e0001])) (.tip (readPivot
  1502 526 2 (-12) [0xa808008ec03f02002360148080081802802001c5007008004a0005]
  [0x2004e300a00800b3404c020020d012408043e804102010ec012008003b004102010eb012008003ac009,
  0x108080538c050]))) (.tip (readPivot 436 441 1 (-12) [0x3d02000f900f408001b0002]
  [0x4c020032f00d008006e8002]))) (.fork (.tip (readPivot 1171 1175 1 12 [] [0x1300801250001])) (.tip
  (readPivot 1056 1060 1 (-12) [] []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 758 761 1 12
  [] [])) (.tip (readPivot 422 226 3 24 [0x46020019e010c080066c03f020018600dc0800474004]
  [0x3e02012a300c00800a8c0410201279012008009e4004]))) (.tip (readPivot 186 193 1 12 []
  [0x3402000c2013008002f8002]))) (.fork (.tip (readPivot 98 101 1 12 [] [0xd008001b0001])) (.tip
  (readPivot 340 353 2 12 [0x3e02001a700fc0800554002] [0xd00800578028020013e016008001a0003]))))
  (.fork (.fork (.fork (.tip (readPivot 1429 1433 1 (-12) [] [0xd00801658001])) (.tip (readPivot
  1353 1307 2 12
  [0x200225010808007c003e02001c4011008006fc04402001b40110080062404e020015901700800490008, 0x41]
  [0x34020051800f008051a8020020046a01600800ef003e020126000c00800980006]))) (.tip (readPivot 92 351 1
  (-6) [0x4102000d900f80800164002] [0xd00800c3c058020016700e808001a8003]))) (.fork (.tip (readPivot
  691 695 1 12 [] [0x1300800ad0001])) (.tip (readPivot 230 237 1 24 [0xfc0800764001]
  [0xa008003a8001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 882 886 1 12 []
  [0x1300800dd4001])) (.tip (readPivot 1020 1024 1 (-12)
  [0x2001e80108080077404202001d800e808006e803e020018e014008004e800c020007400f00800168009,
  0x11808007b003e]
  [0x20035c00a00800ccc03a020124e011c0804934060020024d00fc080476802002001da0130080071800d,
  0x1c008014ec03f020150000e00801400010020046e00fc0804d70038]))) (.tip (readPivot 1444 1457 1 6 []
  [0xe808016b8001]))) (.fork (.tip (readPivot 686 689 1 (-12) [] [])) (.tip (readPivot 212 1481 1 48
  [0x1080800484001] [0x4008004a8001])))) (.fork (.fork (.fork (.tip (readPivot 355 361 1 (-12) []
  [])) (.tip (readPivot 554 867 1 24 [0xfc080085803f02001fa010408007d004102001e100f80800370005]
  [0xa00801510001]))) (.tip (readPivot 1127 1133 1 (-12) [] [0xd008011a8001]))) (.fork (.tip
  (readPivot 780 784 1 (-12) [0xf80800164001] [0x34020030f0160080059c002])) (.tip (readPivot 229 233
  1 12 [] []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 2 5 1 12 [] [0x1300800078001])) (.tip
  (readPivot 280 285 1 12 [0x3f020023300f8080072804202001aa00f80800660004] [0x1300800478001])))
  (.tip (readPivot 269 275 1 12 [0x1180800034001] [0x1300800440001]))) (.fork (.tip (readPivot 270
  273 1 (-12) [] [0xd00800448001])) (.tip (readPivot 79 83 1 12 []
  [0x1300800c30034020013801300800140003])))) (.fork (.fork (.fork (.tip (readPivot 1339 1343 1 12 []
  [0x13008014f0001])) (.tip (readPivot 500 513 1 24
  [0xf808007b004202001ba00fc080041403f020009101040800094005] [0xa008007f8001]))) (.tip (readPivot
  480 1112 1 12 [] [0xd0080131004c02004c300d0080115c003]))) (.fork (.tip (readPivot 852 856 1 12 []
  [])) (.tip (readPivot 1524 1528 1 12 [0xf8080068403f020014c00fc0800228003]
  [0x13008017dc02802000b800a008002dc003])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 4 35 1 12 [] [])) (.tip (readPivot 1099 1103 1 (-12) [] [0xd00801130001]))) (.tip
  (readPivot 1195 1221 1 48 [0xfc0800094001] [0x400801308001]))) (.fork (.tip (readPivot 842 847 1
  (-12) [] [])) (.tip (readPivot 604 610 1 (-12) [] [0xd00800984001])))) (.fork (.fork (.fork (.tip
  (readPivot 877 881 1 (-12) [] [])) (.tip (readPivot 216 219 1 12
  [0x19020023b019c080081803f02001ed0064080071403f020112800c808004a0006]
  [0x2005bc013808043e806802000fa010c08043b005802000ec010408043ac04802000eb01300800370008, 0x34])))
  (.tip (readPivot 702 1478 1 144 [] [0x1300800b10001]))) (.fork (.tip (readPivot 667 671 1 12 []
  [0x1300800a70001])) (.tip (readPivot 1298 249 1 12 [] [0xd008003e8001]))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 1196 1199 1 (-12) [] [0xd008012c4001])) (.tip (readPivot 955 959 1 12
  [0x10808007c003e02001c401700800490003] [0x1300800ef0001]))) (.tip (readPivot 126 140 1 12
  [0x1040800278001] [0x400800cac001]))) (.fork (.tip (readPivot 708 712 1 (-12) [0xd00800100001]
  [0xd00800b1c001])) (.tip (readPivot 492 1350 1 12 [0x1300800370001] [])))) (.fork (.fork (.fork
  (.tip (readPivot 1411 1415 1 (-12) [] [0xd00801610001])) (.tip (readPivot 964 969 1 12
  [0x390200247010408008cc03202001dc0108080072804102001aa01080800660006]
  [0x1300800f2803e020126e006008009b8003]))) (.tip (readPivot 73 77 1 (-12)
  [0x10408003c804102000d800fc08002cc003] [0x1300800c18001]))) (.fork (.tip (readPivot 253 267 1 4 []
  [])) (.tip (readPivot 1014 1018 1 12 [0x104080045c001] [0xfc0804f9002002003e401300800700003]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 1198 1203 1 (-12) [] [0xd008012d0001])) (.tip
  (readPivot 1345 1349 1 12 [0x1080800350001] [0x1300801508001]))) (.tip (readPivot 850 677 1 12 []
  [0xd00800a88001]))) (.fork (.tip (readPivot 906 910 1 (-12) [] [0xd00800e34001])) (.tip (readPivot
  250 635 1 (-12) [] [0xd008009e0001])))) (.fork (.fork (.fork (.tip (readPivot 811 817 1 12 [] []))
  (.tip (readPivot 572 575 1 12 [0x10408008fc03f02001bd01100800350003] [0xa008015a8001]))) (.tip
  (readPivot 103 107 1 (-12) [] [0x58020013e00d008001a0002]))) (.fork (.tip (readPivot 770 1078 1 24
  [0xfc080016c001] [0xa00800bf8001])) (.tip (readPivot 1452 1455 1 (-24) [0xf80800438001]
  [0xf408049f0001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 20 25 1 (-12) [] [])) (.tip
  (readPivot 1118 532 2 24 [0x41020022f00e0080083803e02001eb00f808006dc04602001680120080043c006]
  [0xf408055cc001]))) (.tip (readPivot 318 322 1 12 [] [0x1300800504001]))) (.fork (.tip (readPivot
  1423 1427 1 12 [] [])) (.tip (readPivot 580 586 1 (-12) [] [0xd00800924001])))) (.fork (.fork
  (.fork (.tip (readPivot 750 757 1 (-12) [] [0x1300800bd8001])) (.tip (readPivot 1302 1305 3 72
  [0x2001b7010c08006440340200185013008005a0016020015a00fc080443c038020010f0118080008c013,
  0x20023501040800860059020020e010408007fc04602001eb009c080074c04202001be00e808006f003a,
  0x10408009b003a020026800e80800920046]
  [0x2015660140080159804d020146b018008011ac04c020042a013008010a4046020126101c0080098400a,
  0x3a0201573004008015cc042]))) (.tip (readPivot 853 999 1 (-24) [0xfc08003a0001]
  [0x1600800f90001]))) (.fork (.tip (readPivot 979 987 2 (-24) [0x1040800208001] [0x1600800f60001]))
  (.tip (readPivot 1251 1259 1 (-12) [0x1080800654001] [0x4c02004e800a008009e0002]))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 234 238 1 (-12) [] [])) (.tip (readPivot 1134
  1138 1 12 [] []))) (.tip (readPivot 1080 1084 1 (-12) [] [0xd008010ec001]))) (.fork (.tip
  (readPivot 1261 1267 1 (-12) [] [])) (.tip (readPivot 991 995 1 12 [0x3f0200175010408003a0002]
  [0xa00800f90001])))) (.fork (.fork (.fork (.tip (readPivot 1512 1518 1 (-12) [] [0xd008017b0001]))
  (.tip (readPivot 162 1465 1 (-4)
  [0x104080091c04202001dc0084080072805d02001a000b80800660048020012600e00800214007]
  [0x3c02005ba00dc08049c00100200270016008009b8004]))) (.tip (readPivot 102 319 1 24 [] []))) (.fork
  (.tip (readPivot 109 117 1 12 [0xfc08002b4001] [0xd008001c8001])) (.tip (readPivot 936 940 1 (-12)
  [] [0xd008016d0001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 768 1075 1 24 [] [])) (.tip
  (readPivot 1268 1330 2 (-48)
  [0x2001cb00e008004e0042020012300e808003b804402000bc00a8080026c02c0200054010c08000c8009,
  0x1080800880046] [0x42020150201400801408041020124c01800800930043020122b01c008008ac006]))) (.tip
  (readPivot 187 195 1 (-12) [0x10408004ac03f02000d100f80800324003] [0x28020049401300800300002])))
  (.fork (.tip (readPivot 100 113 1 (-12) [] [])) (.tip (readPivot 366 457 1 (-12) [] [])))) (.fork
  (.fork (.fork (.tip (readPivot 870 874 1 (-12) [] [0xd00800da4001])) (.tip (readPivot 1063 1067 1
  12 [0x3602001fb0178080074804602001c701200800710042020112401400800490006]
  [0x20134a00200800d28041020134901e00800d2404202011a001a0080068003e020119f0060080067c00d,
  0x110080537004802004dc00f0080536c03802004db013008010a003f]))) (.tip (readPivot 1391 1397 1 (-12)
  [] [0xd008015c8001]))) (.fork (.tip (readPivot 727 731 1 (-12) [] [0xd00800b60001])) (.tip
  (readPivot 1464 1255 1 (-144) [] [0x3e02010ec00c008003b0002])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 192 196 1 (-12) [] [0xd00801290001])) (.tip (readPivot 1048 389 1 6
  [0x43020020700fc08007bc043020013e00f008003ec004]
  [0x4c02004b801040804638048020018e01180800608004]))) (.tip (readPivot 848 676 1 (-12) []
  [0x1300800a8c001]))) (.fork (.tip (readPivot 19 39 1 12 [0xfc08000d4001] [0xd00800090001])) (.tip
  (readPivot 1003 1007 1 (-12) [] [])))) (.fork (.fork (.fork (.tip (readPivot 926 929 1 12 [] []))
  (.tip (readPivot 467 473 1 12 [0x41020023400fc08006a004202001a40108080065c004]
  [0x130080075803f02010f400e008003d0003]))) (.tip (readPivot 344 347 1 12 [] [0xa00800588001])))
  (.fork (.tip (readPivot 535 927 1 (-48) [] [])) (.tip (readPivot 1027 1033 1 (-12) []
  [0x42020124d01400800934002]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 1516 1521 1 (-12) []
  [0xd008017c8001])) (.tip (readPivot 656 1527 1 (-48)
  [0xf808007e404402001a1010808005300500200111007008003cc042020008a00700800068007]
  [0x3702012b600cc08049f8020020027e010408042e004802000b8016008002dc006]))) (.tip (readPivot 707 713
  1 12 [0x1300800488001] [0x1300800b1803c0201128008008004a0003]))) (.fork (.tip (readPivot 1422 1426
  1 12 [] [])) (.tip (readPivot 475 479 1 12 [] [])))) (.fork (.fork (.fork (.tip (readPivot 1488
  1494 1 (-12) [] [])) (.tip (readPivot 950 279 1 (-24) [0x11c08007a8039020012c00fc080040c003]
  [0x1600800450001]))) (.tip (readPivot 183 737 1 (-24) [0xc00800488001]
  [0x1600800b78043020112801c008004a0003]))) (.fork (.tip (readPivot 1398 1405 1 6 []
  [0x3a020057e00d008015e8002])) (.tip (readPivot 1522 1145 1 (-6) [0x6c02001dc00f0080070c002]
  [0x1c00801658034020058400fc080536002002004d8011808011d8005]))))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 150 1160 1 12 [] [])) (.tip (readPivot 1140 1153 1 8
  [0x10808007f003f02011d600a0080075803802001c60070080069001c0200197012008001c8007]
  [0x20059700a0080161803d02014d600a008011dc03d0201272004008009c803d0201271004008009c4009,
  0xfc080565c020]))) (.tip (readPivot 949 953 1 (-12) [] []))) (.fork (.tip (readPivot 1336 1341 1
  (-12) [] [0xd008014f8001])) (.tip (readPivot 1414 1157 1 4 [0x44020017100e00800218002]
  [0xf00801208001])))) (.fork (.fork (.fork (.tip (readPivot 23 29 1 (-12) [] [0xd00800068001]))
  (.tip (readPivot 1215 431 6 (-12)
  [0x2001f1016c08007a403702001d901d8080070403a020019a00fc08044bc014020012f011808003c400b,
  0x10808008e003d020023701a8080084403f]
  [0x20027400fc0804830038020020c00d008006b003a02010f8004008003e003502010ea00c008003a800f,
  0xe8080538801002004e201040804b3004802002cc00f80804a8003002002a0015408049d0058]))) (.tip (readPivot
  1399 1461 2 12 [0x3c02000f400fc08002e8041020003600f8080005c004] [0xd008016c8001]))) (.fork (.tip
  (readPivot 1176 1179 2 (-24) [0x1040800044001] [])) (.tip (readPivot 1234 1239 1 12 []
  [0x1300801360001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 1377 1385 1 (-24) [] []))
  (.tip (readPivot 497 1355 1 12 [0x3a020020701180800808042020013e013008003fc004]
  [0x130080152003e0201178006008005e0003]))) (.tip (readPivot 1094 861 1 (-12) []
  [0x1300800d78001]))) (.fork (.tip (readPivot 900 904 1 12 [] [])) (.tip (readPivot 584 598 1 (-24)
  [] [])))) (.fork (.fork (.fork (.tip (readPivot 1537 1541 1 (-12) [] [])) (.tip (readPivot 408 412
  1 12 [0xcc080083803c02001eb010c080074c03f020110f0060080043c005] [0x130080066c001]))) (.tip
  (readPivot 1430 262 1 4 [] [0x5802005a400f00800414002]))) (.fork (.tip (readPivot 1386 1392 1
  (-12) [] [])) (.tip (readPivot 1026 1032 1 (-12) [] [0x42020124c01400800930002])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 1201 1205 1 12 [] [0x13008012c8001])) (.tip
  (readPivot 210 213 5 120 [0x4102001a101140800444002] [0x4c02000b8013008002dc002]))) (.tip
  (readPivot 766 1085 1 (-12) [] [0xd008010e8001]))) (.fork (.tip (readPivot 826 831 1 (-12) []
  [0xd00800d00001])) (.tip (readPivot 1002 1006 1 (-12) [] [])))) (.fork (.fork (.fork (.tip
  (readPivot 1480 1485 1 (-12) [] [0xd00801738001])) (.tip (readPivot 456 459 1 (-24)
  [0x20012700fc0804410020020010000f808003f004102010e000f8080433800c02000ce013008001b4019,
  0x200200014008007b803a02011ea003408007a804c02001e601200800740045020112c017c08004b0054,
  0x20024a011c0800908042020023e00e008008b003c020022201a00800884042020021e00a00800814052,
  0xfc0800938060]
  [0x2014ba006008012e803f02014600080080118003e020136900c00800da4058020023200d0080463c00e,
  0x100200549010c080547003f02024ce0088080533802002004ce01c0080132c03e]))) (.tip (readPivot 654 658 1
  (-12) [] [0xd00800a44001]))) (.fork (.tip (readPivot 1170 1174 1 12 [] [0x1300801254001])) (.tip
  (readPivot 614 619 1 12 [] []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 1072 1169 1 (-48)
  [] [])) (.tip (readPivot 1500 1504 1 (-12) [0x4202001ca01080800660002] [0xd0080177c001]))) (.tip
  (readPivot 819 509 1 6 [0x1040800268001] [0x34020033e00e808007e8002]))) (.fork (.tip (readPivot 85
  777 1 12 [] [])) (.tip (readPivot 1320 1324 1 12 [0x46020010100e80800028002]
  [0x3e020159a00c00801668002])))) (.fork (.fork (.fork (.tip (readPivot 1218 1222 1 12 [] [])) (.tip
  (readPivot 399 413 4 12
  [0x2001f000e0080074804c02001bf00f008006d003c020018900f008005b4034020015900fc0804490009,
  0x10408009bc03c] [0x5802005c000fc080537003802004dc0104080536c07802004db01300800668006]))) (.tip
  (readPivot 632 640 2 24 [0xfc0800084001] []))) (.fork (.tip (readPivot 690 693 1 12 []
  [0x1300800ad8001])) (.tip (readPivot 175 179 1 12 [0x3c02001ed00c4080073803c020112800b008004a0004]
  [0x2005ac00fc0804438038020010e011808043b004c02000ec00f808043ac00c02000eb013008002c000a,
  0x1002005bc00fc08056b0038]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 7 327
  1 12 [] [])) (.tip (readPivot 1104 1107 1 12 [] [0x1300801150001]))) (.tip (readPivot 1117 1121 1
  (-12) [0xf8080038c001] [0xd00801178001]))) (.fork (.tip (readPivot 307 357 1 12 [] [])) (.tip
  (readPivot 442 1025 1 (-6) [0xfc08001ac001] [0x1900801408064020035e00d00800cc8003])))) (.fork
  (.fork (.fork (.tip (readPivot 26 70 1 12 [] [0x13008000b4001])) (.tip (readPivot 1064 1216 1 12
  [0x200239010c08008cc00802001dc0118080072804202011c30110080070c04602001aa01180800660009,
  0xd0080091c044] [0x2802005df0158080536006002004d800d008012fc036020126e00e008009b8006]))) (.tip
  (readPivot 434 437 1 (-12) [] [0x19008013e803a02003f601300800ca8003]))) (.fork (.tip (readPivot
  115 119 1 12 [] [])) (.tip (readPivot 997 591 2 (-48) [0x10408000c8001] [0x1c00800930001])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 122 129 1 6 [] [0x16008006c0001])) (.tip (readPivot
  1015 825 1 24 [0xfc080079003f02001d101040800458003]
  [0x2005540104080554c060020055301040804f9806002003e600fc0804f9402002003e500a00800cd8009,
  0xfc0805550020]))) (.tip (readPivot 106 323 1 12 [0xf80800324001] [0x28020049401300800500002])))
  (.fork (.tip (readPivot 738 745 1 (-144) [] [])) (.tip (readPivot 391 395 1 12 [] [])))) (.fork
  (.fork (.fork (.tip (readPivot 815 821 1 12 [] [0x1300800cc8001])) (.tip (readPivot 1130 1240 2 48
  [0x108080077004202001c3010408006a8003] [0xa0080144c001]))) (.tip (readPivot 124 131 2 12
  [0x110080052c046020010d010408003c0003]
  [0x4202014fa014008013e802802003f601300800f40010020039e01c00800ca8006]))) (.fork (.tip (readPivot
  1416 1420 1 (-12) [] [])) (.tip (readPivot 1285 1291 1 12 [] [])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 1039 381 1 24 [] [])) (.tip (readPivot 169 723 1 (-96)
  [0x108080085c03f02001a2010408005d803e020014700e8080050003f020011401180800394007]
  [0x4102012d001800800b4001c0201272019008049c4004]))) (.tip (readPivot 1367 1373 1 (-12) []
  [0xd00801568001]))) (.fork (.tip (readPivot 552 556 1 (-12) [] [0xd008008ac001])) (.tip (readPivot
  248 634 1 (-12) [] [0xd008009e4001])))) (.fork (.fork (.fork (.tip (readPivot 1184 1077 1 12 []
  [0xd008010d8001])) (.tip (readPivot 452 1047 1 (-12)
  [0x20020a0138080078804102001d400f408006f4054020011b01200800350044020009300f8080020c00c,
  0x3f020024000f408008fc046020023101100800854030]
  [0x43020155a01c00801568043020145201c0080114804c020041800a00800d00006]))) (.tip (readPivot 88 94 1
  (-12) [0x104080051803f02000d200f8080022c003] [0xd00800550034020015300d00800174003]))) (.fork (.tip
  (readPivot 751 189 1 12 [0x104080019c001] [0x13008002e8001])) (.tip (readPivot 312 316 1 (-6)
  [0x10808005d0041020016e010408005a403f020014d01040800364005]
  [0xe8080058003a020013b011808001a8003]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 28 47 1 12
  [] [])) (.tip (readPivot 620 1252 1 (-12) [0x1040800714001] [0x3402004e300a008003e8002]))) (.tip
  (readPivot 1446 1450 1 12 [] [0x13008016b0001]))) (.fork (.tip (readPivot 684 688 1 (-12) [] []))
  (.tip (readPivot 581 587 1 (-12) [] [0xd00800920001])))) (.fork (.fork (.fork (.tip (readPivot
  1508 1511 1 12 [] [0xd008015d8001])) (.tip (readPivot 1214 236 6 (-144)
  [0x2001da0104080471404802001c5010408006e003a020019c00f408044a00220200128011808003a800d,
  0x1180800924034020023b00fc08008d806a020020600fc08007b4052] [0x4202010eb014008003ac002]))) (.tip
  (readPivot 182 736 1 (-24) [0xf00800484001] [0x1600800b7c043020112a01c008004a8003]))) (.fork (.tip
  (readPivot 832 401 1 12 [] [0xd00800638001])) (.tip (readPivot 960 966 1 12 [] [])))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 97 111 1 (-12) [] [])) (.tip (readPivot
  1356 1359 1 (-12) [] [0xd00801540001]))) (.tip (readPivot 710 741 1 24 []
  [0xf8080573803002005ce00a00800b98003]))) (.fork (.tip (readPivot 840 846 1 (-12) [] [])) (.tip
  (readPivot 439 443 1 12 [] [0x4c0200330013008006e0002])))) (.fork (.fork (.fork (.tip (readPivot
  152 159 1 12 [] [0x4c020048600d00800270002])) (.tip (readPivot 616 245 1 (-24) [0x1080800770001]
  [0x16008009b8001]))) (.tip (readPivot 290 293 1 (-12) [] []))) (.fork (.tip (readPivot 432 812 1
  12 [] [0x19008013e0001])) (.tip (readPivot 462 468 1 12 [] []))))) (.fork (.fork (.fork (.fork
  (.tip (readPivot 1111 1115 1 12 [] [])) (.tip (readPivot 954 958 1 12
  [0x10808007ac03e02001be0170080043c003] [0x1300800ef4001]))) (.tip (readPivot 1224 1228 1 (-12) []
  [0xd0080132c001]))) (.fork (.tip (readPivot 359 365 1 (-12) [] [0xd008005a8001])) (.tip (readPivot
  339 317 1 6 [] [0x1180800578046020013a00e808001a0003])))) (.fork (.fork (.fork (.tip (readPivot
  752 759 1 (-12) [] [0x1300800bd0001])) (.tip (readPivot 1135 1125 2 (-24)
  [0x450200261011408008c404202002150104080075003e02001bd01100800350006] [0x1600801188001]))) (.tip
  (readPivot 146 149 1 12 [] []))) (.fork (.tip (readPivot 536 539 1 (-12) [] [0x400800e70001]))
  (.tip (readPivot 486 1136 1 (-24) [] [0x10020024c00d008007a8002])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 1510 1403 1 (-12) [] [])) (.tip (readPivot 289 1467 1 4 [0xfc080051c001]
  [0xf008016e003a020127200a008009c80460201271016008009c4005]))) (.tip (readPivot 444 1028 1 (-24) []
  []))) (.fork (.tip (readPivot 661 665 1 12 [] [])) (.tip (readPivot 240 246 1 (-12) [] []))))
  (.fork (.fork (.fork (.tip (readPivot 871 875 1 (-12) [] [0xd00800da0001])) (.tip (readPivot 506
  520 2 (-24) [0xb008008840420200200011408007a803b020012c00f0080049c005]
  [0x2802002070040080063c002]))) (.tip (readPivot 66 69 1 (-12) [0x104080012c001]
  [0x13008000b4001]))) (.fork (.tip (readPivot 774 778 1 12 [0x1080800288001] [])) (.tip (readPivot
  181 185 3 36 [0x1140800514001] [0x3502015c500c0080171407c02002c4019008002d8004]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 876 880 1 (-12) [] [])) (.tip (readPivot 523 527 1 12
  [0x10808007a403e02001d901f008004bc003]
  [0x1c0080139807002002a0012c08049d005002002740130080083003f02010ea008008003a8007]))) (.tip
  (readPivot 818 508 1 6 [] [0x4c020034000e808007ec002]))) (.fork (.tip (readPivot 1086 1092 1 (-12)
  [] [])) (.tip (readPivot 1226 1474 1 3 [] [0xf40801704001])))) (.fork (.fork (.fork (.tip
  (readPivot 1489 1495 1 (-12) [] [])) (.tip (readPivot 836 471 1 24
  [0x20024f00e4080091c042020023300c0080077004402001ca00a0080070c03e02001aa0110080066000a,
  0x4402002660104080097003e] [0x1c0080144c03f020126e00e008009b8003]))) (.tip (readPivot 696 700 1
  (-12) [0x1040800478001] [0xd00800aec001]))) (.fork (.tip (readPivot 134 141 1 (-12) []
  [0xf808053e803002004fa01c00800e78003])) (.tip (readPivot 1496 202 3 (-12)
  [0x64020019500f008003b004102000b900b80800000004] [0x400800b68028020011201300800324003])))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 151 1161 1 12 [] [])) (.tip (readPivot
  451 455 1 (-12) [0x108080079c03e02001e30110080072c046020006a01f0080015003c0200049010808000c8007]
  [0x70020053800f4080493002802001ea0108080477005002001dc00d00800710006]))) (.tip (readPivot 1231
  1237 1 12 [] []))) (.fork (.tip (readPivot 264 268 1 12 [] [])) (.tip (readPivot 91 95 1 12 []
  [0x4c020030c01300800170002])))) (.fork (.fork (.fork (.tip (readPivot 642 646 1 12 [] [])) (.tip
  (readPivot 1288 1293 1 12 [0x110080091c04802001dc010808006a8003]
  [0x1300801438041020126e018008009b8003]))) (.tip (readPivot 314 363 1 24
  [0xf408004d404102000fa00f8080034c003] [0xa00800504001]))) (.fork (.tip (readPivot 108 112 1 (-12)
  [] [0x4c020007400d008001cc002])) (.tip (readPivot 896 921 2 (-24)
  [0x20012a0120080044c03c02000e701100800374038020009e01040800254044020008d00fc0800220008, 0x41]
  [0x1002004f1010c0804e70002]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 1110 1114 1 12 []
  [])) (.tip (readPivot 528 531 1 12 [0xe0080083803e02001eb0120080043c003] [0x1300800850001])))
  (.tip (readPivot 624 630 1 12 [] []))) (.fork (.tip (readPivot 804 808 1 12 [] [0x1300800c9c001]))
  (.tip (readPivot 511 517 2 24 [0x4202001ab01040800628042020013701100800144004]
  [0x58020034000a008007ec002])))) (.fork (.fork (.fork (.tip (readPivot 786 790 1 12 [] [])) (.tip
  (readPivot 835 839 1 12 [0xf008007c003802001d200fc0804490003]
  [0xfc080537003802004dc0104080536c07802004db01300800d10005]))) (.tip (readPivot 1042 383 1 24
  [0xd80800144001] []))) (.fork (.tip (readPivot 978 986 1 (-12) [] [0x4c02003d901300800f58002]))
  (.tip (readPivot 1204 1211 1 6 [0x10808004f8001] [0xe808012e0001])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 798 802 1 (-12) [] [])) (.tip (readPivot 1342 563 1 (-6)
  [0xfc08007bc045020010b00f408003ec03602000e300e8080015c005]
  [0x1002004ca00fc0805178008020045e01080804da00500200368011808008c0006]))) (.tip (readPivot 1068
  1166 1 (-48) [] [0xd008010c0001]))) (.fork (.tip (readPivot 888 891 1 (-12) [0x1080800048001]
  [0x34020037c00a00800314002])) (.tip (readPivot 908 1270 1 (-48)
  [0x10408005f803e020015800f80800270003] [0x5802004480160080087c002])))) (.fork (.fork (.fork (.tip
  (readPivot 354 358 1 (-12) [] [0xd008005a0001])) (.tip (readPivot 1050 1053 2 24
  [0x20021800a0080083804702001ff00f008007ac03602001d300e008006f003b020110f00c0080043c008, 0x47]
  [0x7002004da01600801078002]))) (.tip (readPivot 48 54 1 (-12) [0x3f02000e401040800284002]
  [0xd00800160001]))) (.fork (.tip (readPivot 735 743 1 12 [0x10c08000f8001]
  [0xf80804ba003002002e801300800b90003])) (.tip (readPivot 448 453 1 12
  [0x108080076003a02001ba00f008000e0003] [0x70020053b00fc0804938020020024e01300800718004])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 8 15 1 (-12) [] [0x4c020014401300800030002])) (.tip
  (readPivot 476 1389 1 24 [0xfc08006f4001] [0xa008015a8001]))) (.tip (readPivot 600 606 1 (-12) []
  []))) (.fork (.tip (readPivot 1404 1408 1 12 [] [])) (.tip (readPivot 1380 1383 2 24
  [0x10408000a8001] [])))) (.fork (.fork (.tip (readPivot 13 17 1 12 [] [])) (.tip (readPivot 541
  545 1 12 [] [0x1300800878001]))) (.fork (.tip (readPivot 592 597 1 12 [] [0x1300800958001])) (.tip
  (readPivot 962 967 1 12 [] [])))))))))))

end KnightMoveScan

end Knot
