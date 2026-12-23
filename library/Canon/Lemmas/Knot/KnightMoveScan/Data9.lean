/-
Data of the scan of the diagram with 38 crossings, part 9.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data8

/-!
# Data of the scan of the counterexample, part 9

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 24 to 24 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 24. -/
noncomputable def step24 : Step where
  points := [21, 48]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x2860c0a84]))) (.tip ([0x1d60c0a84]))) (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84])))) (.fork (.fork (.fork (.tip ([0x3060c0a84]))
    (.tip ([0x2e60c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x2a60c0a84])))
    (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84])))) (.fork (.fork
    (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2a60c0a84]))) (.tip ([0x1d60c0a84]))) (.fork (.tip
    ([0x3060c0a84])) (.tip ([0x2e60c0a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3060c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x3060c0a84]))
    (.tip ([0x3060c0a84])))) (.fork (.fork (.fork (.tip ([0x2a60c0a84])) (.tip ([0x2e60c0a84])))
    (.tip ([0x3060c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x3060c0a84]))) (.tip ([0x3060c0a84]))) (.fork
    (.tip ([0x2a60c0a84])) (.tip ([0x2e60c0a84])))) (.fork (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x3060c0a84]))) (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2860c0a84]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x1b60c0a84])))
    (.fork (.tip ([0x1b60c0a84])) (.tip ([0x1b60c0a84])))) (.fork (.fork (.fork (.tip
    ([0x1b60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84]))
    (.tip ([0x2a60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2e60c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x3060c0a84]))))
    (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2860c0a84]))) (.tip ([0x1d60c0a84])))
    (.fork (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2860c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x1d60c0a84])))) (.fork (.fork (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x2e60c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x3060c0a84])))
    (.tip ([0x1b60c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip ([0x2860c0a84])))) (.fork (.fork
    (.tip ([0x2e60c0a84])) (.tip ([0x2860c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2e60c0a84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b60c0a84]))
    (.tip ([0x2a60c0a84]))) (.tip ([0x2a60c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2e60c0a84])))) (.fork (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.tip
    ([0x1d60c0a84]))) (.fork (.tip ([0x1b60c0a84])) (.tip ([0x2860c0a84]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x1d60c0a84])) (.tip ([0x3060c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x3060c0a84])))) (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip
    ([0x2a60c0a84]))) (.tip ([0x1d60c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2a60c0a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b60c0a84])) (.tip
    ([0x2860c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x3060c0a84]))))
    (.fork (.fork (.fork (.tip ([0x2a60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x3060c0a84])))
    (.fork (.tip ([0x1b60c0a84])) (.tip ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x3060c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x3060c0a84]))
    (.tip ([0x2a60c0a84])))) (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.fork
    (.tip ([0x1d60c0a84])) (.tip ([0x2e60c0a84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x3060c0a84])))) (.fork (.fork (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x2e60c0a84]))) (.tip ([0x1b60c0a84]))) (.fork (.tip ([0x1d60c0a84])) (.tip
    ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84])))
    (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2860c0a84])) (.tip ([0x1b60c0a84])))) (.fork (.fork
    (.tip ([0x2e60c0a84])) (.tip ([0x1d60c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2a60c0a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2e60c0a84]))) (.tip ([0x2a60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x1d60c0a84]))))
    (.fork (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x3060c0a84])))
    (.fork (.tip ([0x1b60c0a84])) (.tip ([0x2860c0a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x3060c0a84]))) (.tip ([0x1b60c0a84]))) (.fork (.tip ([0x3060c0a84]))
    (.tip ([0x2a60c0a84])))) (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2860c0a84]))) (.fork
    (.tip ([0x2e60c0a84])) (.tip ([0x2860c0a84]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1b60c0a84])) (.tip ([0x2860c0a84]))) (.tip ([0x1d60c0a84]))) (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84])))) (.fork (.fork (.fork (.tip ([0x2e60c0a84]))
    (.tip ([0x2e60c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x2a60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2a60c0a84])))
    (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x3060c0a84])))) (.fork (.fork
    (.fork (.tip ([0x2a60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip
    ([0x3060c0a84])) (.tip ([0x2e60c0a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3060c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2860c0a84]))) (.fork (.tip ([0x2860c0a84]))
    (.tip ([0x3060c0a84])))) (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2e60c0a84])))
    (.tip ([0x3060c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip ([0x2860c0a84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1d60c0a84])) (.tip ([0x3060c0a84]))) (.tip ([0x3060c0a84]))) (.fork
    (.tip ([0x2a60c0a84])) (.tip ([0x2e60c0a84])))) (.fork (.fork (.tip ([0x2a60c0a84])) (.tip
    ([0x2e60c0a84]))) (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2860c0a84]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2860c0a84])))
    (.fork (.tip ([0x2e60c0a84])) (.tip ([0x1b60c0a84])))) (.fork (.fork (.fork (.tip
    ([0x1b60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x1b60c0a84]))) (.fork (.tip ([0x1d60c0a84]))
    (.tip ([0x2860c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x3060c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2a60c0a84])) (.tip ([0x1b60c0a84]))))
    (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x1d60c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2e60c0a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2e60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2860c0a84])) (.tip ([0x2e60c0a84]))))
    (.fork (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84])))
    (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2a60c0a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3060c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x1b60c0a84]))) (.fork (.tip ([0x3060c0a84]))
    (.tip ([0x2860c0a84])))) (.fork (.fork (.tip ([0x2860c0a84])) (.tip ([0x2e60c0a84]))) (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip
    ([0x1b60c0a84])) (.tip ([0x1b60c0a84])))) (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip
    ([0x2e60c0a84]))) (.tip ([0x1b60c0a84]))) (.fork (.tip ([0x1b60c0a84])) (.tip
    ([0x2860c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x3060c0a84])))
    (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84])))) (.fork (.fork
    (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2a60c0a84]))) (.tip ([0x1d60c0a84]))) (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x2e60c0a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2860c0a84]))) (.fork (.tip ([0x2860c0a84]))
    (.tip ([0x3060c0a84])))) (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2e60c0a84])))
    (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x1b60c0a84])) (.tip ([0x2e60c0a84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x3060c0a84]))) (.tip ([0x1b60c0a84]))) (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2860c0a84])))) (.fork (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2a60c0a84]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84])))
    (.fork (.tip ([0x2e60c0a84])) (.tip ([0x3060c0a84])))) (.fork (.fork (.fork (.tip
    ([0x2a60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2860c0a84]))
    (.tip ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip
    ([0x3060c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x1b60c0a84]))))
    (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2a60c0a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b60c0a84])) (.tip
    ([0x2860c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x3060c0a84]))))
    (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2860c0a84]))) (.tip ([0x3060c0a84])))
    (.fork (.tip ([0x3060c0a84])) (.tip ([0x2860c0a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x3060c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x3060c0a84]))
    (.tip ([0x2860c0a84])))) (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2860c0a84])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x2860c0a84]))) (.tip ([0x1d60c0a84])))
    (.fork (.tip ([0x3060c0a84])) (.tip ([0x2860c0a84])))) (.fork (.fork (.fork (.tip
    ([0x3060c0a84])) (.tip ([0x2a60c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x3060c0a84]))
    (.tip ([0x2a60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2e60c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2860c0a84])) (.tip ([0x3060c0a84]))))
    (.fork (.fork (.fork (.tip ([0x2a60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x1d60c0a84])))
    (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x3060c0a84])))) (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip
    ([0x2860c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2e60c0a84])))
    (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2a60c0a84])) (.tip ([0x2860c0a84])))) (.fork (.fork
    (.tip ([0x2a60c0a84])) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x1d60c0a84])) (.tip
    ([0x2e60c0a84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2e60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x1b60c0a84])) (.tip ([0x1b60c0a84]))))
    (.fork (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x1b60c0a84])))
    (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2860c0a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x3060c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2e60c0a84]))
    (.tip ([0x2e60c0a84])))) (.fork (.fork (.fork (.tip ([0x2a60c0a84])) (.tip ([0x2e60c0a84])))
    (.tip ([0x1d60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x2860c0a84]))) (.tip ([0x2e60c0a84])))
    (.fork (.tip ([0x2e60c0a84])) (.tip ([0x1d60c0a84])))) (.fork (.fork (.fork (.tip
    ([0x1d60c0a84])) (.tip ([0x2860c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x1b60c0a84]))
    (.tip ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x3060c0a84]))) (.tip ([0x1b60c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84]))))
    (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x2860c0a84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b60c0a84]))
    (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x1b60c0a84])))) (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2a60c0a84]))) (.tip
    ([0x1d60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x3060c0a84])))) (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip
    ([0x2a60c0a84]))) (.tip ([0x1d60c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2e60c0a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x2e60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))))
    (.fork (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x3060c0a84])))
    (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3060c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x3060c0a84]))
    (.tip ([0x2e60c0a84])))) (.fork (.fork (.tip ([0x2a60c0a84])) (.tip ([0x2e60c0a84]))) (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2a60c0a84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x2e60c0a84])) (.tip ([0x2860c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x3060c0a84])))) (.fork (.fork (.fork (.tip ([0x1b60c0a84])) (.tip
    ([0x2e60c0a84]))) (.tip ([0x1b60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x3060c0a84])))
    (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x1b60c0a84])))) (.fork (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2a60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x2e60c0a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b60c0a84])) (.tip
    ([0x2860c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2a60c0a84])) (.tip ([0x2e60c0a84]))))
    (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84])))
    (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3060c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2e60c0a84]))
    (.tip ([0x2e60c0a84])))) (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x1d60c0a84]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1b60c0a84])) (.tip ([0x2860c0a84]))) (.tip ([0x2e60c0a84]))) (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84])))) (.fork (.fork (.fork (.tip ([0x3060c0a84]))
    (.tip ([0x2a60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x3060c0a84])))
    (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84])))) (.fork (.fork
    (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2860c0a84]))) (.tip ([0x1d60c0a84]))) (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x2e60c0a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3060c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84]))
    (.tip ([0x3060c0a84])))) (.fork (.fork (.fork (.tip ([0x2a60c0a84])) (.tip ([0x2860c0a84])))
    (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x3060c0a84]))) (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2a60c0a84])))) (.fork (.fork (.tip ([0x2a60c0a84])) (.tip
    ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84])))
    (.fork (.tip ([0x2e60c0a84])) (.tip ([0x1b60c0a84])))) (.fork (.fork (.fork (.tip
    ([0x1b60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84]))
    (.tip ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x3060c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))))
    (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x1d60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x2860c0a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2860c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x1d60c0a84]))))
    (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2a60c0a84]))) (.tip ([0x3060c0a84])))
    (.fork (.tip ([0x1b60c0a84])) (.tip ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3060c0a84])) (.tip ([0x3060c0a84]))) (.tip ([0x1b60c0a84]))) (.fork (.tip ([0x2e60c0a84]))
    (.tip ([0x2e60c0a84])))) (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3060c0a84])) (.tip ([0x2860c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip
    ([0x1b60c0a84])) (.tip ([0x1b60c0a84])))) (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip
    ([0x2860c0a84]))) (.tip ([0x1b60c0a84]))) (.fork (.tip ([0x1b60c0a84])) (.tip
    ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x3060c0a84])))
    (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x3060c0a84])))) (.fork (.fork
    (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip
    ([0x3060c0a84])) (.tip ([0x2860c0a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84]))) (.fork (.tip ([0x2e60c0a84]))
    (.tip ([0x3060c0a84])))) (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip ([0x2e60c0a84])))
    (.tip ([0x3060c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x3060c0a84]))) (.tip ([0x1b60c0a84]))) (.fork
    (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84])))) (.fork (.fork (.tip ([0x2e60c0a84])) (.tip
    ([0x2e60c0a84]))) (.fork (.tip ([0x3060c0a84])) (.tip ([0x2860c0a84]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x2e60c0a84])))
    (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84])))) (.fork (.fork (.fork (.tip
    ([0x2e60c0a84])) (.tip ([0x2a60c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2e60c0a84]))
    (.tip ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d60c0a84])) (.tip
    ([0x2e60c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2860c0a84]))))
    (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x1d60c0a84])) (.tip
    ([0x2860c0a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3060c0a84])) (.tip
    ([0x2860c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x2860c0a84])) (.tip ([0x3060c0a84]))))
    (.fork (.fork (.fork (.tip ([0x2a60c0a84])) (.tip ([0x2e60c0a84]))) (.tip ([0x3060c0a84])))
    (.fork (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3060c0a84])) (.tip ([0x3060c0a84]))) (.tip ([0x3060c0a84]))) (.fork (.tip ([0x3060c0a84]))
    (.tip ([0x2e60c0a84])))) (.fork (.fork (.tip ([0x3060c0a84])) (.tip ([0x2e60c0a84]))) (.fork
    (.tip ([0x2e60c0a84])) (.tip ([0x2e60c0a84]))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x2860c4a84]))) (.tip
    ([0x1d60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84])))) (.fork (.fork (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84]))
    (.tip ([0x2a60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip
    ([0x2e60c4a84])))) (.fork (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2a60c4a84]))) (.tip
    ([0x1d60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84]))) (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x3160c4a84])))) (.fork (.fork (.fork (.tip ([0x2a60c4a84]))
    (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x3160c4a84])))
    (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2a60c4a84])) (.tip ([0x2e60c4a84])))) (.fork (.fork
    (.tip ([0x2e60c4a84])) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x1d60c4a84])) (.tip
    ([0x2860c4a84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2e60c4a84]))) (.tip ([0x1b60c4a84]))) (.fork (.tip ([0x1b60c4a84])) (.tip ([0x1b60c4a84]))))
    (.fork (.fork (.fork (.tip ([0x1b60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84])))
    (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2a60c4a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2e60c4a84]))
    (.tip ([0x3160c4a84])))) (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2860c4a84])))
    (.tip ([0x1d60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x2860c4a84]))) (.tip ([0x2e60c4a84])))
    (.fork (.tip ([0x2e60c4a84])) (.tip ([0x1d60c4a84])))) (.fork (.fork (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2e60c4a84]))
    (.tip ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x3160c4a84]))) (.tip ([0x1b60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip ([0x2860c4a84]))))
    (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2860c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2e60c4a84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b60c4a84]))
    (.tip ([0x2a60c4a84]))) (.tip ([0x2a60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2e60c4a84])))) (.fork (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.tip
    ([0x1d60c4a84]))) (.fork (.tip ([0x1b60c4a84])) (.tip ([0x2860c4a84]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x1d60c4a84])) (.tip ([0x3160c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x3160c4a84])))) (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip
    ([0x2a60c4a84]))) (.tip ([0x1d60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2a60c4a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b60c4a84])) (.tip
    ([0x2860c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x3160c4a84]))))
    (.fork (.fork (.fork (.tip ([0x2a60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84])))
    (.fork (.tip ([0x1b60c4a84])) (.tip ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x3160c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x3160c4a84]))
    (.tip ([0x2a60c4a84])))) (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.fork
    (.tip ([0x1d60c4a84])) (.tip ([0x2e60c4a84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x3160c4a84])))) (.fork (.fork (.fork (.tip ([0x2e60c4a84])) (.tip
    ([0x2e60c4a84]))) (.tip ([0x1b60c4a84]))) (.fork (.tip ([0x1d60c4a84])) (.tip
    ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84])))
    (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2860c4a84])) (.tip ([0x1b60c4a84])))) (.fork (.fork
    (.tip ([0x2e60c4a84])) (.tip ([0x1d60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2a60c4a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2e60c4a84]))) (.tip ([0x2a60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x1d60c4a84]))))
    (.fork (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84])))
    (.fork (.tip ([0x1b60c4a84])) (.tip ([0x2860c4a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x3160c4a84]))) (.tip ([0x1b60c4a84]))) (.fork (.tip ([0x3160c4a84]))
    (.tip ([0x2a60c4a84])))) (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2860c4a84]))) (.fork
    (.tip ([0x2e60c4a84])) (.tip ([0x2860c4a84]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1b60c4a84])) (.tip ([0x2860c4a84]))) (.tip ([0x1d60c4a84]))) (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84])))) (.fork (.fork (.fork (.tip ([0x2e60c4a84]))
    (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip
    ([0x2a60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2a60c4a84])))
    (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x3160c4a84])))) (.fork (.fork
    (.fork (.tip ([0x2a60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip
    ([0x3160c4a84])) (.tip ([0x2e60c4a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2860c4a84]))) (.fork (.tip ([0x2860c4a84]))
    (.tip ([0x3160c4a84])))) (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2e60c4a84])))
    (.tip ([0x3160c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip ([0x2860c4a84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1d60c4a84])) (.tip ([0x3160c4a84]))) (.tip ([0x3160c4a84]))) (.fork
    (.tip ([0x2a60c4a84])) (.tip ([0x2e60c4a84])))) (.fork (.fork (.tip ([0x2a60c4a84])) (.tip
    ([0x2e60c4a84]))) (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2860c4a84]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2860c4a84])))
    (.fork (.tip ([0x2e60c4a84])) (.tip ([0x1b60c4a84])))) (.fork (.fork (.fork (.tip
    ([0x1b60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x1b60c4a84]))) (.fork (.tip ([0x1d60c4a84]))
    (.tip ([0x2860c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x3160c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2a60c4a84])) (.tip ([0x1b60c4a84]))))
    (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x1d60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2e60c4a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2e60c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2860c4a84])) (.tip ([0x2e60c4a84]))))
    (.fork (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84])))
    (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2a60c4a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x1b60c4a84]))) (.fork (.tip ([0x3160c4a84]))
    (.tip ([0x2860c4a84])))) (.fork (.fork (.tip ([0x2860c4a84])) (.tip ([0x2e60c4a84]))) (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip
    ([0x1b60c4a84])) (.tip ([0x1b60c4a84])))) (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip
    ([0x2e60c4a84]))) (.tip ([0x1b60c4a84]))) (.fork (.tip ([0x1b60c4a84])) (.tip
    ([0x2860c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x3160c4a84])))
    (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84])))) (.fork (.fork
    (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2a60c4a84]))) (.tip ([0x1d60c4a84]))) (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x2e60c4a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2860c4a84]))) (.fork (.tip ([0x2860c4a84]))
    (.tip ([0x3160c4a84])))) (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2e60c4a84])))
    (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x1b60c4a84])) (.tip ([0x2e60c4a84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x3160c4a84]))) (.tip ([0x1b60c4a84]))) (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x2860c4a84])))) (.fork (.fork (.tip ([0x2e60c4a84])) (.tip
    ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2a60c4a84]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84])))
    (.fork (.tip ([0x2e60c4a84])) (.tip ([0x3160c4a84])))) (.fork (.fork (.fork (.tip
    ([0x2a60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2860c4a84]))
    (.tip ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip
    ([0x3160c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x1b60c4a84]))))
    (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2a60c4a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b60c4a84])) (.tip
    ([0x2860c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x3160c4a84]))))
    (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2860c4a84]))) (.tip ([0x3160c4a84])))
    (.fork (.tip ([0x3160c4a84])) (.tip ([0x2860c4a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x3160c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x3160c4a84]))
    (.tip ([0x2860c4a84])))) (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x2860c4a84])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x2860c4a84]))) (.tip ([0x1d60c4a84])))
    (.fork (.tip ([0x3160c4a84])) (.tip ([0x2860c4a84])))) (.fork (.fork (.fork (.tip
    ([0x3160c4a84])) (.tip ([0x2a60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x3160c4a84]))
    (.tip ([0x2a60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2e60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2860c4a84])) (.tip ([0x3160c4a84]))))
    (.fork (.fork (.fork (.tip ([0x2a60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x1d60c4a84])))
    (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x3160c4a84])))) (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip
    ([0x2860c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2e60c4a84])))
    (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2a60c4a84])) (.tip ([0x2860c4a84])))) (.fork (.fork
    (.tip ([0x2a60c4a84])) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x1d60c4a84])) (.tip
    ([0x2e60c4a84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2e60c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x1b60c4a84])) (.tip ([0x1b60c4a84]))))
    (.fork (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x1b60c4a84])))
    (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2860c4a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x3160c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2e60c4a84]))
    (.tip ([0x2e60c4a84])))) (.fork (.fork (.fork (.tip ([0x2a60c4a84])) (.tip ([0x2e60c4a84])))
    (.tip ([0x1d60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x2860c4a84]))) (.tip ([0x2e60c4a84])))
    (.fork (.tip ([0x2e60c4a84])) (.tip ([0x1d60c4a84])))) (.fork (.fork (.fork (.tip
    ([0x1d60c4a84])) (.tip ([0x2860c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x1b60c4a84]))
    (.tip ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e60c4a84])) (.tip
    ([0x3160c4a84]))) (.tip ([0x1b60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84]))))
    (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip
    ([0x2860c4a84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b60c4a84]))
    (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x1b60c4a84])))) (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2a60c4a84]))) (.tip
    ([0x1d60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x3160c4a84])))) (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip
    ([0x2a60c4a84]))) (.tip ([0x1d60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2e60c4a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e60c4a84])) (.tip
    ([0x2e60c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))))
    (.fork (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84])))
    (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x3160c4a84]))
    (.tip ([0x2e60c4a84])))) (.fork (.fork (.tip ([0x2a60c4a84])) (.tip ([0x2e60c4a84]))) (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x2a60c4a84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x2e60c4a84])) (.tip ([0x2860c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x3160c4a84])))) (.fork (.fork (.fork (.tip ([0x1b60c4a84])) (.tip
    ([0x2e60c4a84]))) (.tip ([0x1b60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip
    ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x3160c4a84])))
    (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x1b60c4a84])))) (.fork (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x2a60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip
    ([0x2e60c4a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b60c4a84])) (.tip
    ([0x2860c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2a60c4a84])) (.tip ([0x2e60c4a84]))))
    (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84])))
    (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2e60c4a84]))
    (.tip ([0x2e60c4a84])))) (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x1d60c4a84]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1b60c4a84])) (.tip ([0x2860c4a84]))) (.tip ([0x2e60c4a84]))) (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84])))) (.fork (.fork (.fork (.tip ([0x3160c4a84]))
    (.tip ([0x2a60c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x3160c4a84])))
    (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84])))) (.fork (.fork
    (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2860c4a84]))) (.tip ([0x1d60c4a84]))) (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x2e60c4a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84]))
    (.tip ([0x3160c4a84])))) (.fork (.fork (.fork (.tip ([0x2a60c4a84])) (.tip ([0x2860c4a84])))
    (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84]))) (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x2a60c4a84])))) (.fork (.fork (.tip ([0x2a60c4a84])) (.tip
    ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84])))
    (.fork (.tip ([0x2e60c4a84])) (.tip ([0x1b60c4a84])))) (.fork (.fork (.fork (.tip
    ([0x1b60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84]))
    (.tip ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x3160c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))))
    (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x1d60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip
    ([0x2860c4a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2860c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x1d60c4a84]))))
    (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2a60c4a84]))) (.tip ([0x3160c4a84])))
    (.fork (.tip ([0x1b60c4a84])) (.tip ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3160c4a84])) (.tip ([0x3160c4a84]))) (.tip ([0x1b60c4a84]))) (.fork (.tip ([0x2e60c4a84]))
    (.tip ([0x2e60c4a84])))) (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3160c4a84])) (.tip ([0x2860c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip
    ([0x1b60c4a84])) (.tip ([0x1b60c4a84])))) (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip
    ([0x2860c4a84]))) (.tip ([0x1b60c4a84]))) (.fork (.tip ([0x1b60c4a84])) (.tip
    ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x3160c4a84])))
    (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x3160c4a84])))) (.fork (.fork
    (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip
    ([0x3160c4a84])) (.tip ([0x2860c4a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84]))) (.fork (.tip ([0x2e60c4a84]))
    (.tip ([0x3160c4a84])))) (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip ([0x2e60c4a84])))
    (.tip ([0x3160c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x3160c4a84]))) (.tip ([0x1b60c4a84]))) (.fork
    (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84])))) (.fork (.fork (.tip ([0x2e60c4a84])) (.tip
    ([0x2e60c4a84]))) (.fork (.tip ([0x3160c4a84])) (.tip ([0x2860c4a84]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x2e60c4a84])))
    (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84])))) (.fork (.fork (.fork (.tip
    ([0x2e60c4a84])) (.tip ([0x2a60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2e60c4a84]))
    (.tip ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d60c4a84])) (.tip
    ([0x2e60c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2860c4a84]))))
    (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x1d60c4a84])) (.tip
    ([0x2860c4a84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3160c4a84])) (.tip
    ([0x2860c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x2860c4a84])) (.tip ([0x3160c4a84]))))
    (.fork (.fork (.fork (.tip ([0x2a60c4a84])) (.tip ([0x2e60c4a84]))) (.tip ([0x3160c4a84])))
    (.fork (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3160c4a84])) (.tip ([0x3160c4a84]))) (.tip ([0x3160c4a84]))) (.fork (.tip ([0x3160c4a84]))
    (.tip ([0x2e60c4a84])))) (.fork (.fork (.tip ([0x3160c4a84])) (.tip ([0x2e60c4a84]))) (.fork
    (.tip ([0x2e60c4a84])) (.tip ([0x2e60c4a84])))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 0) (.tip 1170)) (.tip 597)) (.fork (.tip 300) (.tip 896))) (.fork (.fork (.fork (.tip 164)
    (.tip 1318)) (.tip 748)) (.fork (.tip 446) (.tip 1042)))) (.fork (.fork (.fork (.fork (.tip 82)
    (.tip 1234)) (.tip 663)) (.fork (.tip 371) (.tip 972))) (.fork (.fork (.fork (.tip 231) (.tip
    1382)) (.tip 828)) (.fork (.tip 517) (.tip 1106))))) (.fork (.fork (.fork (.fork (.fork (.tip
    40) (.tip 1202)) (.tip 629)) (.fork (.tip 338) (.tip 931))) (.fork (.fork (.fork (.tip 199)
    (.tip 1350)) (.tip 785)) (.fork (.tip 480) (.tip 1074)))) (.fork (.fork (.fork (.fork (.tip 125)
    (.tip 1275)) (.tip 707)) (.fork (.tip 403) (.tip 1010))) (.fork (.fork (.tip 267) (.tip 862))
    (.fork (.tip 558) (.tip 1138)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 19) (.tip
    1186)) (.tip 613)) (.fork (.tip 322) (.tip 912))) (.fork (.fork (.fork (.tip 183) (.tip 1334))
    (.tip 767)) (.fork (.tip 464) (.tip 1058)))) (.fork (.fork (.fork (.fork (.tip 104) (.tip 1254))
    (.tip 685)) (.fork (.tip 387) (.tip 993))) (.fork (.fork (.fork (.tip 247) (.tip 1398)) (.tip
    844)) (.fork (.tip 538) (.tip 1122))))) (.fork (.fork (.fork (.fork (.fork (.tip 60) (.tip
    1218)) (.tip 646)) (.fork (.tip 355) (.tip 954))) (.fork (.fork (.fork (.tip 215) (.tip 1366))
    (.tip 806)) (.fork (.tip 500) (.tip 1090)))) (.fork (.fork (.fork (.fork (.tip 143) (.tip 1296))
    (.tip 729)) (.fork (.tip 424) (.tip 1026))) (.fork (.fork (.tip 283) (.tip 880)) (.fork (.tip
    576) (.tip 1154))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip 1178))
    (.tip 605)) (.fork (.tip 312) (.tip 904))) (.fork (.fork (.fork (.tip 175) (.tip 1326)) (.tip
    759)) (.fork (.tip 456) (.tip 1050)))) (.fork (.fork (.fork (.fork (.tip 93) (.tip 1243)) (.tip
    674)) (.fork (.tip 379) (.tip 982))) (.fork (.fork (.fork (.tip 239) (.tip 1390)) (.tip 836))
    (.fork (.tip 527) (.tip 1114))))) (.fork (.fork (.fork (.fork (.fork (.tip 52) (.tip 1210))
    (.tip 638)) (.fork (.tip 347) (.tip 943))) (.fork (.fork (.fork (.tip 207) (.tip 1358)) (.tip
    795)) (.fork (.tip 491) (.tip 1082)))) (.fork (.fork (.fork (.fork (.tip 133) (.tip 1285)) (.tip
    719)) (.fork (.tip 412) (.tip 1018))) (.fork (.fork (.tip 275) (.tip 872)) (.fork (.tip 566)
    (.tip 1146)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 31) (.tip 1194)) (.tip 621))
    (.fork (.tip 330) (.tip 920))) (.fork (.fork (.fork (.tip 191) (.tip 1342)) (.tip 775)) (.fork
    (.tip 472) (.tip 1066)))) (.fork (.fork (.fork (.fork (.tip 115) (.tip 1265)) (.tip 696)) (.fork
    (.tip 395) (.tip 1002))) (.fork (.fork (.tip 257) (.tip 852)) (.fork (.tip 548) (.tip 1130)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 72) (.tip 1226)) (.tip 654)) (.fork (.tip 363) (.tip
    962))) (.fork (.fork (.fork (.tip 223) (.tip 1374)) (.tip 817)) (.fork (.tip 508) (.tip 1098))))
    (.fork (.fork (.fork (.fork (.tip 154) (.tip 1307)) (.tip 737)) (.fork (.tip 435) (.tip 1034)))
    (.fork (.fork (.tip 291) (.tip 888)) (.fork (.tip 587) (.tip 1162)))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 1174)) (.tip 601)) (.fork (.tip 306) (.tip
    900))) (.fork (.fork (.fork (.tip 170) (.tip 1322)) (.tip 754)) (.fork (.tip 451) (.tip 1046))))
    (.fork (.fork (.fork (.fork (.tip 88) (.tip 1238)) (.tip 669)) (.fork (.tip 375) (.tip 977)))
    (.fork (.fork (.fork (.tip 235) (.tip 1386)) (.tip 832)) (.fork (.tip 522) (.tip 1110)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 46) (.tip 1206)) (.tip 634)) (.fork (.tip 343) (.tip
    937))) (.fork (.fork (.fork (.tip 203) (.tip 1354)) (.tip 790)) (.fork (.tip 486) (.tip 1078))))
    (.fork (.fork (.fork (.fork (.tip 129) (.tip 1280)) (.tip 713)) (.fork (.tip 407) (.tip 1014)))
    (.fork (.fork (.tip 271) (.tip 868)) (.fork (.tip 562) (.tip 1142)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 25) (.tip 1190)) (.tip 617)) (.fork (.tip 326) (.tip 916))) (.fork
    (.fork (.fork (.tip 187) (.tip 1338)) (.tip 771)) (.fork (.tip 468) (.tip 1062)))) (.fork (.fork
    (.fork (.fork (.tip 109) (.tip 1259)) (.tip 691)) (.fork (.tip 391) (.tip 998))) (.fork (.fork
    (.tip 251) (.tip 848)) (.fork (.tip 543) (.tip 1126))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 66) (.tip 1222)) (.tip 650)) (.fork (.tip 359) (.tip 958))) (.fork (.fork (.fork (.tip
    219) (.tip 1370)) (.tip 812)) (.fork (.tip 504) (.tip 1094)))) (.fork (.fork (.fork (.fork (.tip
    148) (.tip 1302)) (.tip 733)) (.fork (.tip 430) (.tip 1030))) (.fork (.fork (.tip 287) (.tip
    884)) (.fork (.tip 581) (.tip 1158))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    14) (.tip 1182)) (.tip 609)) (.fork (.tip 318) (.tip 908))) (.fork (.fork (.fork (.tip 179)
    (.tip 1330)) (.tip 763)) (.fork (.tip 460) (.tip 1054)))) (.fork (.fork (.fork (.fork (.tip 98)
    (.tip 1248)) (.tip 680)) (.fork (.tip 383) (.tip 988))) (.fork (.fork (.fork (.tip 243) (.tip
    1394)) (.tip 840)) (.fork (.tip 533) (.tip 1118))))) (.fork (.fork (.fork (.fork (.fork (.tip
    56) (.tip 1214)) (.tip 642)) (.fork (.tip 351) (.tip 948))) (.fork (.fork (.fork (.tip 211)
    (.tip 1362)) (.tip 801)) (.fork (.tip 495) (.tip 1086)))) (.fork (.fork (.fork (.fork (.tip 138)
    (.tip 1290)) (.tip 725)) (.fork (.tip 418) (.tip 1022))) (.fork (.fork (.tip 279) (.tip 876))
    (.fork (.tip 571) (.tip 1150)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip
    1198)) (.tip 625)) (.fork (.tip 334) (.tip 926))) (.fork (.fork (.fork (.tip 195) (.tip 1346))
    (.tip 779)) (.fork (.tip 476) (.tip 1070)))) (.fork (.fork (.fork (.fork (.tip 121) (.tip 1270))
    (.tip 701)) (.fork (.tip 399) (.tip 1006))) (.fork (.fork (.tip 262) (.tip 856)) (.fork (.tip
    553) (.tip 1134))))) (.fork (.fork (.fork (.fork (.fork (.tip 77) (.tip 1230)) (.tip 658))
    (.fork (.tip 367) (.tip 966))) (.fork (.fork (.fork (.tip 227) (.tip 1378)) (.tip 822)) (.fork
    (.tip 512) (.tip 1102)))) (.fork (.fork (.fork (.fork (.tip 159) (.tip 1312)) (.tip 742)) (.fork
    (.tip 440) (.tip 1038))) (.fork (.fork (.tip 295) (.tip 892)) (.fork (.tip 592) (.tip
    1166))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip
    1172)) (.tip 599)) (.fork (.tip 303) (.tip 898))) (.fork (.fork (.fork (.tip 167) (.tip 1320))
    (.tip 751)) (.fork (.tip 448) (.tip 1044)))) (.fork (.fork (.fork (.fork (.tip 85) (.tip 1236))
    (.tip 666)) (.fork (.tip 373) (.tip 974))) (.fork (.fork (.fork (.tip 233) (.tip 1384)) (.tip
    830)) (.fork (.tip 520) (.tip 1108))))) (.fork (.fork (.fork (.fork (.fork (.tip 43) (.tip
    1204)) (.tip 631)) (.fork (.tip 341) (.tip 934))) (.fork (.fork (.fork (.tip 201) (.tip 1352))
    (.tip 788)) (.fork (.tip 483) (.tip 1076)))) (.fork (.fork (.fork (.fork (.tip 127) (.tip 1278))
    (.tip 710)) (.fork (.tip 405) (.tip 1012))) (.fork (.fork (.tip 269) (.tip 865)) (.fork (.tip
    560) (.tip 1140)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 22) (.tip 1188)) (.tip
    615)) (.fork (.tip 324) (.tip 914))) (.fork (.fork (.fork (.tip 185) (.tip 1336)) (.tip 769))
    (.fork (.tip 466) (.tip 1060)))) (.fork (.fork (.fork (.fork (.tip 107) (.tip 1256)) (.tip 688))
    (.fork (.tip 389) (.tip 996))) (.fork (.fork (.fork (.tip 249) (.tip 1400)) (.tip 846)) (.fork
    (.tip 541) (.tip 1124))))) (.fork (.fork (.fork (.fork (.fork (.tip 63) (.tip 1220)) (.tip 648))
    (.fork (.tip 357) (.tip 956))) (.fork (.fork (.fork (.tip 217) (.tip 1368)) (.tip 809)) (.fork
    (.tip 502) (.tip 1092)))) (.fork (.fork (.fork (.fork (.tip 146) (.tip 1299)) (.tip 731)) (.fork
    (.tip 427) (.tip 1028))) (.fork (.fork (.tip 285) (.tip 882)) (.fork (.tip 579) (.tip
    1156))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 1180)) (.tip 607))
    (.fork (.tip 315) (.tip 906))) (.fork (.fork (.fork (.tip 177) (.tip 1328)) (.tip 761)) (.fork
    (.tip 458) (.tip 1052)))) (.fork (.fork (.fork (.fork (.tip 95) (.tip 1246)) (.tip 677)) (.fork
    (.tip 381) (.tip 985))) (.fork (.fork (.fork (.tip 241) (.tip 1392)) (.tip 838)) (.fork (.tip
    530) (.tip 1116))))) (.fork (.fork (.fork (.fork (.fork (.tip 54) (.tip 1212)) (.tip 640))
    (.fork (.tip 349) (.tip 946))) (.fork (.fork (.fork (.tip 209) (.tip 1360)) (.tip 798)) (.fork
    (.tip 493) (.tip 1084)))) (.fork (.fork (.fork (.fork (.tip 135) (.tip 1288)) (.tip 722)) (.fork
    (.tip 415) (.tip 1020))) (.fork (.fork (.tip 277) (.tip 874)) (.fork (.tip 568) (.tip 1148))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 34) (.tip 1196)) (.tip 623)) (.fork (.tip 332)
    (.tip 923))) (.fork (.fork (.fork (.tip 193) (.tip 1344)) (.tip 777)) (.fork (.tip 474) (.tip
    1068)))) (.fork (.fork (.fork (.fork (.tip 118) (.tip 1267)) (.tip 699)) (.fork (.tip 397) (.tip
    1004))) (.fork (.fork (.tip 259) (.tip 854)) (.fork (.tip 551) (.tip 1132))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 75) (.tip 1228)) (.tip 656)) (.fork (.tip 365) (.tip 964))) (.fork
    (.fork (.fork (.tip 225) (.tip 1376)) (.tip 820)) (.fork (.tip 510) (.tip 1100)))) (.fork (.fork
    (.fork (.fork (.tip 156) (.tip 1310)) (.tip 739)) (.fork (.tip 438) (.tip 1036))) (.fork (.fork
    (.tip 293) (.tip 890)) (.fork (.tip 589) (.tip 1164)))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 8) (.tip 1176)) (.tip 603)) (.fork (.tip 309) (.tip 902))) (.fork
    (.fork (.fork (.tip 172) (.tip 1324)) (.tip 757)) (.fork (.tip 453) (.tip 1048)))) (.fork (.fork
    (.fork (.fork (.tip 90) (.tip 1240)) (.tip 671)) (.fork (.tip 377) (.tip 980))) (.fork (.fork
    (.fork (.tip 237) (.tip 1388)) (.tip 834)) (.fork (.tip 525) (.tip 1112))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 49) (.tip 1208)) (.tip 636)) (.fork (.tip 345) (.tip 940))) (.fork
    (.fork (.fork (.tip 205) (.tip 1356)) (.tip 793)) (.fork (.tip 489) (.tip 1080)))) (.fork (.fork
    (.fork (.fork (.tip 131) (.tip 1283)) (.tip 716)) (.fork (.tip 409) (.tip 1016))) (.fork (.fork
    (.tip 273) (.tip 870)) (.fork (.tip 564) (.tip 1144)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 28) (.tip 1192)) (.tip 619)) (.fork (.tip 328) (.tip 918))) (.fork (.fork (.fork
    (.tip 189) (.tip 1340)) (.tip 773)) (.fork (.tip 470) (.tip 1064)))) (.fork (.fork (.fork (.fork
    (.tip 112) (.tip 1262)) (.tip 693)) (.fork (.tip 393) (.tip 1000))) (.fork (.fork (.tip 254)
    (.tip 850)) (.fork (.tip 546) (.tip 1128))))) (.fork (.fork (.fork (.fork (.fork (.tip 69) (.tip
    1224)) (.tip 652)) (.fork (.tip 361) (.tip 960))) (.fork (.fork (.fork (.tip 221) (.tip 1372))
    (.tip 814)) (.fork (.tip 506) (.tip 1096)))) (.fork (.fork (.fork (.fork (.tip 151) (.tip 1304))
    (.tip 735)) (.fork (.tip 433) (.tip 1032))) (.fork (.fork (.tip 289) (.tip 886)) (.fork (.tip
    584) (.tip 1160))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 1184))
    (.tip 611)) (.fork (.tip 320) (.tip 910))) (.fork (.fork (.fork (.tip 181) (.tip 1332)) (.tip
    765)) (.fork (.tip 462) (.tip 1056)))) (.fork (.fork (.fork (.fork (.tip 101) (.tip 1251)) (.tip
    682)) (.fork (.tip 385) (.tip 990))) (.fork (.fork (.fork (.tip 245) (.tip 1396)) (.tip 842))
    (.fork (.tip 535) (.tip 1120))))) (.fork (.fork (.fork (.fork (.fork (.tip 58) (.tip 1216))
    (.tip 644)) (.fork (.tip 353) (.tip 951))) (.fork (.fork (.fork (.tip 213) (.tip 1364)) (.tip
    803)) (.fork (.tip 497) (.tip 1088)))) (.fork (.fork (.fork (.fork (.tip 140) (.tip 1293)) (.tip
    727)) (.fork (.tip 421) (.tip 1024))) (.fork (.fork (.tip 281) (.tip 878)) (.fork (.tip 573)
    (.tip 1152)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 38) (.tip 1200)) (.tip 627))
    (.fork (.tip 336) (.tip 929))) (.fork (.fork (.fork (.tip 197) (.tip 1348)) (.tip 782)) (.fork
    (.tip 478) (.tip 1072)))) (.fork (.fork (.fork (.fork (.tip 123) (.tip 1273)) (.tip 704)) (.fork
    (.tip 401) (.tip 1008))) (.fork (.fork (.tip 264) (.tip 859)) (.fork (.tip 556) (.tip 1136)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 79) (.tip 1232)) (.tip 660)) (.fork (.tip 369) (.tip
    969))) (.fork (.fork (.fork (.tip 229) (.tip 1380)) (.tip 825)) (.fork (.tip 515) (.tip 1104))))
    (.fork (.fork (.fork (.fork (.tip 161) (.tip 1315)) (.tip 745)) (.fork (.tip 443) (.tip 1040)))
    (.fork (.fork (.tip 297) (.tip 894)) (.fork (.tip 595) (.tip 1168)))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip 1171)) (.tip 598)) (.fork (.tip
    302) (.tip 897))) (.fork (.fork (.fork (.tip 166) (.tip 1319)) (.tip 750)) (.fork (.tip 447)
    (.tip 1043)))) (.fork (.fork (.fork (.fork (.tip 84) (.tip 1235)) (.tip 665)) (.fork (.tip 372)
    (.tip 973))) (.fork (.fork (.fork (.tip 232) (.tip 1383)) (.tip 829)) (.fork (.tip 519) (.tip
    1107))))) (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip 1203)) (.tip 630)) (.fork (.tip
    340) (.tip 933))) (.fork (.fork (.fork (.tip 200) (.tip 1351)) (.tip 787)) (.fork (.tip 482)
    (.tip 1075)))) (.fork (.fork (.fork (.fork (.tip 126) (.tip 1277)) (.tip 709)) (.fork (.tip 404)
    (.tip 1011))) (.fork (.fork (.tip 268) (.tip 864)) (.fork (.tip 559) (.tip 1139)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 1187)) (.tip 614)) (.fork (.tip 323) (.tip
    913))) (.fork (.fork (.fork (.tip 184) (.tip 1335)) (.tip 768)) (.fork (.tip 465) (.tip 1059))))
    (.fork (.fork (.fork (.fork (.tip 106) (.tip 1255)) (.tip 687)) (.fork (.tip 388) (.tip 995)))
    (.fork (.fork (.fork (.tip 248) (.tip 1399)) (.tip 845)) (.fork (.tip 540) (.tip 1123)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 62) (.tip 1219)) (.tip 647)) (.fork (.tip 356) (.tip
    955))) (.fork (.fork (.fork (.tip 216) (.tip 1367)) (.tip 808)) (.fork (.tip 501) (.tip 1091))))
    (.fork (.fork (.fork (.fork (.tip 145) (.tip 1298)) (.tip 730)) (.fork (.tip 426) (.tip 1027)))
    (.fork (.fork (.tip 284) (.tip 881)) (.fork (.tip 578) (.tip 1155))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 11) (.tip 1179)) (.tip 606)) (.fork (.tip 314) (.tip 905)))
    (.fork (.fork (.fork (.tip 176) (.tip 1327)) (.tip 760)) (.fork (.tip 457) (.tip 1051)))) (.fork
    (.fork (.fork (.fork (.tip 94) (.tip 1245)) (.tip 676)) (.fork (.tip 380) (.tip 984))) (.fork
    (.fork (.fork (.tip 240) (.tip 1391)) (.tip 837)) (.fork (.tip 529) (.tip 1115))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 53) (.tip 1211)) (.tip 639)) (.fork (.tip 348) (.tip 945)))
    (.fork (.fork (.fork (.tip 208) (.tip 1359)) (.tip 797)) (.fork (.tip 492) (.tip 1083)))) (.fork
    (.fork (.fork (.fork (.tip 134) (.tip 1287)) (.tip 721)) (.fork (.tip 414) (.tip 1019))) (.fork
    (.fork (.tip 276) (.tip 873)) (.fork (.tip 567) (.tip 1147)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 33) (.tip 1195)) (.tip 622)) (.fork (.tip 331) (.tip 922))) (.fork (.fork
    (.fork (.tip 192) (.tip 1343)) (.tip 776)) (.fork (.tip 473) (.tip 1067)))) (.fork (.fork (.fork
    (.fork (.tip 117) (.tip 1266)) (.tip 698)) (.fork (.tip 396) (.tip 1003))) (.fork (.fork (.tip
    258) (.tip 853)) (.fork (.tip 550) (.tip 1131))))) (.fork (.fork (.fork (.fork (.fork (.tip 74)
    (.tip 1227)) (.tip 655)) (.fork (.tip 364) (.tip 963))) (.fork (.fork (.fork (.tip 224) (.tip
    1375)) (.tip 819)) (.fork (.tip 509) (.tip 1099)))) (.fork (.fork (.fork (.fork (.tip 155) (.tip
    1309)) (.tip 738)) (.fork (.tip 437) (.tip 1035))) (.fork (.fork (.tip 292) (.tip 889)) (.fork
    (.tip 588) (.tip 1163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7)
    (.tip 1175)) (.tip 602)) (.fork (.tip 308) (.tip 901))) (.fork (.fork (.fork (.tip 171) (.tip
    1323)) (.tip 756)) (.fork (.tip 452) (.tip 1047)))) (.fork (.fork (.fork (.fork (.tip 89) (.tip
    1239)) (.tip 670)) (.fork (.tip 376) (.tip 979))) (.fork (.fork (.fork (.tip 236) (.tip 1387))
    (.tip 833)) (.fork (.tip 524) (.tip 1111))))) (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip
    1207)) (.tip 635)) (.fork (.tip 344) (.tip 939))) (.fork (.fork (.fork (.tip 204) (.tip 1355))
    (.tip 792)) (.fork (.tip 488) (.tip 1079)))) (.fork (.fork (.fork (.fork (.tip 130) (.tip 1282))
    (.tip 715)) (.fork (.tip 408) (.tip 1015))) (.fork (.fork (.tip 272) (.tip 869)) (.fork (.tip
    563) (.tip 1143)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 1191)) (.tip
    618)) (.fork (.tip 327) (.tip 917))) (.fork (.fork (.fork (.tip 188) (.tip 1339)) (.tip 772))
    (.fork (.tip 469) (.tip 1063)))) (.fork (.fork (.fork (.fork (.tip 111) (.tip 1261)) (.tip 692))
    (.fork (.tip 392) (.tip 999))) (.fork (.fork (.tip 253) (.tip 849)) (.fork (.tip 545) (.tip
    1127))))) (.fork (.fork (.fork (.fork (.fork (.tip 68) (.tip 1223)) (.tip 651)) (.fork (.tip
    360) (.tip 959))) (.fork (.fork (.fork (.tip 220) (.tip 1371)) (.tip 813)) (.fork (.tip 505)
    (.tip 1095)))) (.fork (.fork (.fork (.fork (.tip 150) (.tip 1303)) (.tip 734)) (.fork (.tip 432)
    (.tip 1031))) (.fork (.fork (.tip 288) (.tip 885)) (.fork (.tip 583) (.tip 1159))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 1183)) (.tip 610)) (.fork (.tip 319)
    (.tip 909))) (.fork (.fork (.fork (.tip 180) (.tip 1331)) (.tip 764)) (.fork (.tip 461) (.tip
    1055)))) (.fork (.fork (.fork (.fork (.tip 100) (.tip 1250)) (.tip 681)) (.fork (.tip 384) (.tip
    989))) (.fork (.fork (.fork (.tip 244) (.tip 1395)) (.tip 841)) (.fork (.tip 534) (.tip
    1119))))) (.fork (.fork (.fork (.fork (.fork (.tip 57) (.tip 1215)) (.tip 643)) (.fork (.tip
    352) (.tip 950))) (.fork (.fork (.fork (.tip 212) (.tip 1363)) (.tip 802)) (.fork (.tip 496)
    (.tip 1087)))) (.fork (.fork (.fork (.fork (.tip 139) (.tip 1292)) (.tip 726)) (.fork (.tip 420)
    (.tip 1023))) (.fork (.fork (.tip 280) (.tip 877)) (.fork (.tip 572) (.tip 1151)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 37) (.tip 1199)) (.tip 626)) (.fork (.tip 335) (.tip
    928))) (.fork (.fork (.fork (.tip 196) (.tip 1347)) (.tip 781)) (.fork (.tip 477) (.tip 1071))))
    (.fork (.fork (.fork (.fork (.tip 122) (.tip 1272)) (.tip 703)) (.fork (.tip 400) (.tip 1007)))
    (.fork (.fork (.tip 263) (.tip 858)) (.fork (.tip 555) (.tip 1135))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 78) (.tip 1231)) (.tip 659)) (.fork (.tip 368) (.tip 968))) (.fork (.fork
    (.fork (.tip 228) (.tip 1379)) (.tip 824)) (.fork (.tip 514) (.tip 1103)))) (.fork (.fork (.fork
    (.fork (.tip 160) (.tip 1314)) (.tip 744)) (.fork (.tip 442) (.tip 1039))) (.fork (.fork (.tip
    296) (.tip 893)) (.fork (.tip 594) (.tip 1167))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 5) (.tip 1173)) (.tip 600)) (.fork (.tip 305) (.tip 899))) (.fork
    (.fork (.fork (.tip 169) (.tip 1321)) (.tip 753)) (.fork (.tip 450) (.tip 1045)))) (.fork (.fork
    (.fork (.fork (.tip 87) (.tip 1237)) (.tip 668)) (.fork (.tip 374) (.tip 976))) (.fork (.fork
    (.fork (.tip 234) (.tip 1385)) (.tip 831)) (.fork (.tip 521) (.tip 1109))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 45) (.tip 1205)) (.tip 633)) (.fork (.tip 342) (.tip 936))) (.fork
    (.fork (.fork (.tip 202) (.tip 1353)) (.tip 789)) (.fork (.tip 485) (.tip 1077)))) (.fork (.fork
    (.fork (.fork (.tip 128) (.tip 1279)) (.tip 712)) (.fork (.tip 406) (.tip 1013))) (.fork (.fork
    (.tip 270) (.tip 867)) (.fork (.tip 561) (.tip 1141)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 24) (.tip 1189)) (.tip 616)) (.fork (.tip 325) (.tip 915))) (.fork (.fork (.fork
    (.tip 186) (.tip 1337)) (.tip 770)) (.fork (.tip 467) (.tip 1061)))) (.fork (.fork (.fork (.fork
    (.tip 108) (.tip 1258)) (.tip 690)) (.fork (.tip 390) (.tip 997))) (.fork (.fork (.fork (.tip
    250) (.tip 1401)) (.tip 847)) (.fork (.tip 542) (.tip 1125))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 65) (.tip 1221)) (.tip 649)) (.fork (.tip 358) (.tip 957))) (.fork (.fork (.fork
    (.tip 218) (.tip 1369)) (.tip 811)) (.fork (.tip 503) (.tip 1093)))) (.fork (.fork (.fork (.fork
    (.tip 147) (.tip 1301)) (.tip 732)) (.fork (.tip 429) (.tip 1029))) (.fork (.fork (.tip 286)
    (.tip 883)) (.fork (.tip 580) (.tip 1157))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 13) (.tip 1181)) (.tip 608)) (.fork (.tip 317) (.tip 907))) (.fork (.fork (.fork (.tip
    178) (.tip 1329)) (.tip 762)) (.fork (.tip 459) (.tip 1053)))) (.fork (.fork (.fork (.fork (.tip
    97) (.tip 1247)) (.tip 679)) (.fork (.tip 382) (.tip 987))) (.fork (.fork (.fork (.tip 242)
    (.tip 1393)) (.tip 839)) (.fork (.tip 532) (.tip 1117))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 55) (.tip 1213)) (.tip 641)) (.fork (.tip 350) (.tip 947))) (.fork (.fork (.fork (.tip
    210) (.tip 1361)) (.tip 800)) (.fork (.tip 494) (.tip 1085)))) (.fork (.fork (.fork (.fork (.tip
    137) (.tip 1289)) (.tip 724)) (.fork (.tip 417) (.tip 1021))) (.fork (.fork (.tip 278) (.tip
    875)) (.fork (.tip 570) (.tip 1149)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 35)
    (.tip 1197)) (.tip 624)) (.fork (.tip 333) (.tip 925))) (.fork (.fork (.fork (.tip 194) (.tip
    1345)) (.tip 778)) (.fork (.tip 475) (.tip 1069)))) (.fork (.fork (.fork (.fork (.tip 120) (.tip
    1269)) (.tip 700)) (.fork (.tip 398) (.tip 1005))) (.fork (.fork (.tip 261) (.tip 855)) (.fork
    (.tip 552) (.tip 1133))))) (.fork (.fork (.fork (.fork (.fork (.tip 76) (.tip 1229)) (.tip 657))
    (.fork (.tip 366) (.tip 965))) (.fork (.fork (.fork (.tip 226) (.tip 1377)) (.tip 821)) (.fork
    (.tip 511) (.tip 1101)))) (.fork (.fork (.fork (.fork (.tip 158) (.tip 1311)) (.tip 741)) (.fork
    (.tip 439) (.tip 1037))) (.fork (.fork (.tip 294) (.tip 891)) (.fork (.tip 591) (.tip
    1165)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 1177)) (.tip
    604)) (.fork (.tip 311) (.tip 903))) (.fork (.fork (.fork (.tip 174) (.tip 1325)) (.tip 758))
    (.fork (.tip 455) (.tip 1049)))) (.fork (.fork (.fork (.fork (.tip 92) (.tip 1242)) (.tip 673))
    (.fork (.tip 378) (.tip 981))) (.fork (.fork (.fork (.tip 238) (.tip 1389)) (.tip 835)) (.fork
    (.tip 526) (.tip 1113))))) (.fork (.fork (.fork (.fork (.fork (.tip 51) (.tip 1209)) (.tip 637))
    (.fork (.tip 346) (.tip 942))) (.fork (.fork (.fork (.tip 206) (.tip 1357)) (.tip 794)) (.fork
    (.tip 490) (.tip 1081)))) (.fork (.fork (.fork (.fork (.tip 132) (.tip 1284)) (.tip 718)) (.fork
    (.tip 411) (.tip 1017))) (.fork (.fork (.tip 274) (.tip 871)) (.fork (.tip 565) (.tip 1145))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip 1193)) (.tip 620)) (.fork (.tip 329)
    (.tip 919))) (.fork (.fork (.fork (.tip 190) (.tip 1341)) (.tip 774)) (.fork (.tip 471) (.tip
    1065)))) (.fork (.fork (.fork (.fork (.tip 114) (.tip 1264)) (.tip 695)) (.fork (.tip 394) (.tip
    1001))) (.fork (.fork (.tip 256) (.tip 851)) (.fork (.tip 547) (.tip 1129))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 71) (.tip 1225)) (.tip 653)) (.fork (.tip 362) (.tip 961))) (.fork
    (.fork (.fork (.tip 222) (.tip 1373)) (.tip 816)) (.fork (.tip 507) (.tip 1097)))) (.fork (.fork
    (.fork (.fork (.tip 153) (.tip 1306)) (.tip 736)) (.fork (.tip 434) (.tip 1033))) (.fork (.fork
    (.tip 290) (.tip 887)) (.fork (.tip 586) (.tip 1161))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 18) (.tip 1185)) (.tip 612)) (.fork (.tip 321) (.tip 911))) (.fork (.fork
    (.fork (.tip 182) (.tip 1333)) (.tip 766)) (.fork (.tip 463) (.tip 1057)))) (.fork (.fork (.fork
    (.fork (.tip 103) (.tip 1253)) (.tip 684)) (.fork (.tip 386) (.tip 992))) (.fork (.fork (.fork
    (.tip 246) (.tip 1397)) (.tip 843)) (.fork (.tip 537) (.tip 1121))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 59) (.tip 1217)) (.tip 645)) (.fork (.tip 354) (.tip 953))) (.fork (.fork
    (.fork (.tip 214) (.tip 1365)) (.tip 805)) (.fork (.tip 499) (.tip 1089)))) (.fork (.fork (.fork
    (.fork (.tip 142) (.tip 1295)) (.tip 728)) (.fork (.tip 423) (.tip 1025))) (.fork (.fork (.tip
    282) (.tip 879)) (.fork (.tip 575) (.tip 1153)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 39) (.tip 1201)) (.tip 628)) (.fork (.tip 337) (.tip 930))) (.fork (.fork (.fork (.tip
    198) (.tip 1349)) (.tip 784)) (.fork (.tip 479) (.tip 1073)))) (.fork (.fork (.fork (.fork (.tip
    124) (.tip 1274)) (.tip 706)) (.fork (.tip 402) (.tip 1009))) (.fork (.fork (.tip 266) (.tip
    861)) (.fork (.tip 557) (.tip 1137))))) (.fork (.fork (.fork (.fork (.fork (.tip 81) (.tip
    1233)) (.tip 662)) (.fork (.tip 370) (.tip 971))) (.fork (.fork (.fork (.tip 230) (.tip 1381))
    (.tip 827)) (.fork (.tip 516) (.tip 1105)))) (.fork (.fork (.fork (.fork (.tip 163) (.tip 1317))
    (.tip 747)) (.fork (.tip 445) (.tip 1041))) (.fork (.fork (.tip 299) (.tip 895)) (.fork (.tip
    596) (.tip 1169))))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 0) (.tip 14048)) (.tip 7104)) (.fork (.fork (.tip 3440) (.tip 17984)) (.tip
    10512))) (.fork (.fork (.fork (.tip 1584) (.tip 16096)) (.tip 8864)) (.fork (.tip 5328) (.tip
    12288)))) (.fork (.fork (.fork (.fork (.tip 801) (.tip 15072)) (.tip 7936)) (.fork (.fork (.tip
    4320) (.tip 18848)) (.tip 11328))) (.fork (.fork (.fork (.tip 2448) (.tip 17120)) (.tip 9696))
    (.fork (.tip 6176) (.tip 13152))))) (.fork (.fork (.fork (.fork (.fork (.tip 385) (.tip 14560))
    (.tip 7489)) (.fork (.fork (.tip 3920) (.tip 18368)) (.tip 10928))) (.fork (.fork (.fork (.tip
    2000) (.tip 16608)) (.tip 9313)) (.fork (.tip 5793) (.tip 12752)))) (.fork (.fork (.fork (.fork
    (.tip 1185) (.tip 15584)) (.tip 8368)) (.fork (.fork (.tip 4816) (.tip 19360)) (.tip 11792)))
    (.fork (.fork (.fork (.tip 2960) (.tip 17600)) (.tip 10096)) (.fork (.tip 6656) (.tip
    13552)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip 14304)) (.tip 7297))
    (.fork (.fork (.tip 3664) (.tip 18176)) (.tip 10736))) (.fork (.fork (.fork (.tip 1793) (.tip
    16352)) (.tip 9120)) (.fork (.tip 5584) (.tip 12544)))) (.fork (.fork (.fork (.fork (.tip 993)
    (.tip 15328)) (.tip 8128)) (.fork (.fork (.tip 4576) (.tip 19104)) (.tip 11584))) (.fork (.fork
    (.fork (.tip 2704) (.tip 17376)) (.tip 9857)) (.fork (.tip 6400) (.tip 13360))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 592) (.tip 14816)) (.tip 7712)) (.fork (.fork (.tip 4129) (.tip
    18592)) (.tip 11120))) (.fork (.fork (.fork (.tip 2192) (.tip 16864)) (.tip 9504)) (.fork (.tip
    5968) (.tip 12929)))) (.fork (.fork (.fork (.fork (.tip 1376) (.tip 15840)) (.tip 8624)) (.fork
    (.fork (.tip 5072) (.tip 19616)) (.tip 12032))) (.fork (.fork (.fork (.tip 3216) (.tip 17776))
    (.tip 10273)) (.fork (.tip 6864) (.tip 13792))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 96) (.tip 14176)) (.tip 7200)) (.fork (.fork (.tip 3552) (.tip 18080)) (.tip
    10640))) (.fork (.fork (.fork (.tip 1697) (.tip 16224)) (.tip 8992)) (.fork (.tip 5456) (.tip
    12416)))) (.fork (.fork (.fork (.fork (.tip 896) (.tip 15200)) (.tip 8032)) (.fork (.fork (.tip
    4448) (.tip 18976)) (.tip 11456))) (.fork (.fork (.fork (.tip 2576) (.tip 17248)) (.tip 9776))
    (.fork (.tip 6272) (.tip 13264))))) (.fork (.fork (.fork (.fork (.fork (.tip 512) (.tip 14688))
    (.tip 7600)) (.fork (.fork (.tip 4048) (.tip 18464)) (.tip 11024))) (.fork (.fork (.fork (.tip
    2081) (.tip 16736)) (.tip 9408)) (.fork (.tip 5888) (.tip 12848)))) (.fork (.fork (.fork (.fork
    (.tip 1280) (.tip 15712)) (.tip 8496)) (.fork (.fork (.tip 4944) (.tip 19488)) (.tip 11904)))
    (.fork (.fork (.fork (.tip 3088) (.tip 17696)) (.tip 10192)) (.fork (.tip 6736) (.tip
    13664)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 304) (.tip 14432)) (.tip 7393))
    (.fork (.fork (.tip 3792) (.tip 18272)) (.tip 10832))) (.fork (.fork (.fork (.tip 1889) (.tip
    16480)) (.tip 9217)) (.fork (.tip 5712) (.tip 12672)))) (.fork (.fork (.fork (.fork (.tip 1088)
    (.tip 15456)) (.tip 8240)) (.fork (.fork (.tip 4688) (.tip 19232)) (.tip 11712))) (.fork (.fork
    (.fork (.tip 2832) (.tip 17504)) (.tip 9968)) (.fork (.tip 6528) (.tip 13456))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 704) (.tip 14944)) (.tip 7840)) (.fork (.fork (.tip 4224) (.tip
    18720)) (.tip 11216))) (.fork (.fork (.fork (.tip 2320) (.tip 16992)) (.tip 9600)) (.fork (.tip
    6080) (.tip 13025)))) (.fork (.fork (.fork (.fork (.tip 1456) (.tip 15968)) (.tip 8737)) (.fork
    (.fork (.tip 5200) (.tip 19744)) (.tip 12160))) (.fork (.fork (.fork (.tip 3344) (.tip 17872))
    (.tip 10384)) (.fork (.tip 6976) (.tip 13920)))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 33) (.tip 14112)) (.tip 7152)) (.fork (.fork (.tip 3489) (.tip 18032)) (.tip
    10576))) (.fork (.fork (.fork (.tip 1648) (.tip 16160)) (.tip 8928)) (.fork (.tip 5392) (.tip
    12352)))) (.fork (.fork (.fork (.fork (.tip 848) (.tip 15136)) (.tip 7984)) (.fork (.fork (.tip
    4384) (.tip 18912)) (.tip 11392))) (.fork (.fork (.fork (.tip 2512) (.tip 17184)) (.tip 9729))
    (.fork (.tip 6224) (.tip 13216))))) (.fork (.fork (.fork (.fork (.fork (.tip 448) (.tip 14624))
    (.tip 7552)) (.fork (.fork (.tip 3984) (.tip 18401)) (.tip 10977))) (.fork (.fork (.fork (.tip
    2048) (.tip 16672)) (.tip 9360)) (.fork (.tip 5840) (.tip 12801)))) (.fork (.fork (.fork (.fork
    (.tip 1232) (.tip 15648)) (.tip 8432)) (.fork (.fork (.tip 4880) (.tip 19424)) (.tip 11840)))
    (.fork (.fork (.fork (.tip 3024) (.tip 17633)) (.tip 10145)) (.fork (.tip 6689) (.tip
    13600)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 257) (.tip 14368)) (.tip 7344))
    (.fork (.fork (.tip 3728) (.tip 18209)) (.tip 10784))) (.fork (.fork (.fork (.tip 1856) (.tip
    16416)) (.tip 9184)) (.fork (.tip 5648) (.tip 12608)))) (.fork (.fork (.fork (.fork (.tip 1040)
    (.tip 15392)) (.tip 8176)) (.fork (.fork (.tip 4624) (.tip 19168)) (.tip 11648))) (.fork (.fork
    (.fork (.tip 2768) (.tip 17440)) (.tip 9904)) (.fork (.tip 6464) (.tip 13408))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 640) (.tip 14880)) (.tip 7776)) (.fork (.fork (.tip 4176) (.tip
    18656)) (.tip 11168))) (.fork (.fork (.fork (.tip 2256) (.tip 16928)) (.tip 9552)) (.fork (.tip
    6017) (.tip 12992)))) (.fork (.fork (.fork (.fork (.tip 1409) (.tip 15904)) (.tip 8688)) (.fork
    (.fork (.tip 5136) (.tip 19680)) (.tip 12096))) (.fork (.fork (.fork (.tip 3280) (.tip 17825))
    (.tip 10320)) (.fork (.tip 6912) (.tip 13856))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 160) (.tip 14240)) (.tip 7248)) (.fork (.fork (.tip 3600) (.tip 18128)) (.tip
    10689))) (.fork (.fork (.fork (.tip 1760) (.tip 16288)) (.tip 9056)) (.fork (.tip 5520) (.tip
    12480)))) (.fork (.fork (.fork (.fork (.tip 944) (.tip 15264)) (.tip 8080)) (.fork (.fork (.tip
    4512) (.tip 19040)) (.tip 11520))) (.fork (.fork (.fork (.tip 2640) (.tip 17312)) (.tip 9824))
    (.fork (.tip 6336) (.tip 13312))))) (.fork (.fork (.fork (.fork (.fork (.tip 545) (.tip 14752))
    (.tip 7648)) (.fork (.fork (.tip 4096) (.tip 18528)) (.tip 11072))) (.fork (.fork (.fork (.tip
    2144) (.tip 16800)) (.tip 9456)) (.fork (.tip 5921) (.tip 12896)))) (.fork (.fork (.fork (.fork
    (.tip 1328) (.tip 15776)) (.tip 8560)) (.fork (.fork (.tip 5008) (.tip 19552)) (.tip 11968)))
    (.fork (.fork (.fork (.tip 3152) (.tip 17729)) (.tip 10240)) (.fork (.tip 6800) (.tip
    13728)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 352) (.tip 14496)) (.tip 7440))
    (.fork (.fork (.tip 3856) (.tip 18305)) (.tip 10881))) (.fork (.fork (.fork (.tip 1952) (.tip
    16544)) (.tip 9264)) (.fork (.tip 5760) (.tip 12705)))) (.fork (.fork (.fork (.fork (.tip 1136)
    (.tip 15520)) (.tip 8304)) (.fork (.fork (.tip 4752) (.tip 19296)) (.tip 11745))) (.fork (.fork
    (.fork (.tip 2896) (.tip 17537)) (.tip 10032)) (.fork (.tip 6592) (.tip 13504))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 768) (.tip 15008)) (.tip 7888)) (.fork (.fork (.tip 4257) (.tip
    18784)) (.tip 11264))) (.fork (.fork (.fork (.tip 2384) (.tip 17056)) (.tip 9648)) (.fork (.tip
    6113) (.tip 13088)))) (.fork (.fork (.fork (.fork (.tip 1520) (.tip 16032)) (.tip 8800)) (.fork
    (.tip 5264) (.tip 12224))) (.fork (.fork (.fork (.tip 3393) (.tip 17921)) (.tip 10448)) (.fork
    (.tip 7040) (.tip 13984))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 16) (.tip 14080)) (.tip 7120)) (.fork (.fork (.tip 3472) (.tip 18000)) (.tip 10544)))
    (.fork (.fork (.fork (.tip 1616) (.tip 16128)) (.tip 8896)) (.fork (.tip 5360) (.tip 12320))))
    (.fork (.fork (.fork (.fork (.tip 832) (.tip 15104)) (.tip 7952)) (.fork (.fork (.tip 4352)
    (.tip 18880)) (.tip 11360))) (.fork (.fork (.fork (.tip 2480) (.tip 17152)) (.tip 9712)) (.fork
    (.tip 6192) (.tip 13184))))) (.fork (.fork (.fork (.fork (.fork (.tip 416) (.tip 14592)) (.tip
    7520)) (.fork (.fork (.tip 3952) (.tip 18384)) (.tip 10960))) (.fork (.fork (.fork (.tip 2017)
    (.tip 16640)) (.tip 9344)) (.fork (.tip 5824) (.tip 12784)))) (.fork (.fork (.fork (.fork (.tip
    1216) (.tip 15616)) (.tip 8400)) (.fork (.fork (.tip 4848) (.tip 19392)) (.tip 11809))) (.fork
    (.fork (.fork (.tip 2992) (.tip 17616)) (.tip 10128)) (.fork (.tip 6672) (.tip 13569))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 240) (.tip 14336)) (.tip 7328)) (.fork (.fork
    (.tip 3696) (.tip 18192)) (.tip 10753))) (.fork (.fork (.fork (.tip 1824) (.tip 16384)) (.tip
    9152)) (.fork (.tip 5616) (.tip 12576)))) (.fork (.fork (.fork (.fork (.tip 1024) (.tip 15360))
    (.tip 8144)) (.fork (.fork (.tip 4608) (.tip 19136)) (.tip 11616))) (.fork (.fork (.fork (.tip
    2736) (.tip 17408)) (.tip 9888)) (.fork (.tip 6432) (.tip 13377))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 609) (.tip 14848)) (.tip 7744)) (.fork (.fork (.tip 4160) (.tip 18624)) (.tip
    11137))) (.fork (.fork (.fork (.tip 2224) (.tip 16896)) (.tip 9520)) (.fork (.tip 6000) (.tip
    12960)))) (.fork (.fork (.fork (.fork (.tip 1392) (.tip 15872)) (.tip 8656)) (.fork (.fork (.tip
    5104) (.tip 19648)) (.tip 12064))) (.fork (.fork (.fork (.tip 3248) (.tip 17808)) (.tip 10304))
    (.fork (.tip 6881) (.tip 13824))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    128) (.tip 14208)) (.tip 7232)) (.fork (.fork (.tip 3568) (.tip 18112)) (.tip 10672))) (.fork
    (.fork (.fork (.tip 1728) (.tip 16256)) (.tip 9024)) (.fork (.tip 5488) (.tip 12448)))) (.fork
    (.fork (.fork (.fork (.tip 912) (.tip 15232)) (.tip 8048)) (.fork (.fork (.tip 4480) (.tip
    19008)) (.tip 11488))) (.fork (.fork (.fork (.tip 2608) (.tip 17280)) (.tip 9793)) (.fork (.tip
    6304) (.tip 13281))))) (.fork (.fork (.fork (.fork (.fork (.tip 528) (.tip 14720)) (.tip 7617))
    (.fork (.fork (.tip 4065) (.tip 18496)) (.tip 11041))) (.fork (.fork (.fork (.tip 2112) (.tip
    16768)) (.tip 9440)) (.fork (.tip 5904) (.tip 12865)))) (.fork (.fork (.fork (.fork (.tip 1296)
    (.tip 15744)) (.tip 8528)) (.fork (.fork (.tip 4976) (.tip 19520)) (.tip 11936))) (.fork (.fork
    (.fork (.tip 3120) (.tip 17712)) (.tip 10209)) (.fork (.tip 6768) (.tip 13696)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 321) (.tip 14464)) (.tip 7424)) (.fork (.fork (.tip
    3824) (.tip 18288)) (.tip 10864))) (.fork (.fork (.fork (.tip 1920) (.tip 16512)) (.tip 9248))
    (.fork (.tip 5729) (.tip 12688)))) (.fork (.fork (.fork (.fork (.tip 1120) (.tip 15488)) (.tip
    8272)) (.fork (.fork (.tip 4720) (.tip 19264)) (.tip 11728))) (.fork (.fork (.fork (.tip 2864)
    (.tip 17520)) (.tip 10000)) (.fork (.tip 6560) (.tip 13473))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 736) (.tip 14976)) (.tip 7856)) (.fork (.fork (.tip 4240) (.tip 18752)) (.tip
    11233))) (.fork (.fork (.fork (.tip 2352) (.tip 17024)) (.tip 9616)) (.fork (.tip 6096) (.tip
    13056)))) (.fork (.fork (.fork (.fork (.tip 1488) (.tip 16000)) (.tip 8768)) (.fork (.tip 5232)
    (.tip 12192))) (.fork (.fork (.fork (.tip 3376) (.tip 17904)) (.tip 10416)) (.fork (.tip 7008)
    (.tip 13952)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip
    14144)) (.tip 7169)) (.fork (.fork (.tip 3520) (.tip 18049)) (.tip 10608))) (.fork (.fork (.fork
    (.tip 1680) (.tip 16192)) (.tip 8960)) (.fork (.tip 5424) (.tip 12384)))) (.fork (.fork (.fork
    (.fork (.tip 865) (.tip 15168)) (.tip 8001)) (.fork (.fork (.tip 4416) (.tip 18944)) (.tip
    11424))) (.fork (.fork (.fork (.tip 2544) (.tip 17216)) (.tip 9760)) (.fork (.tip 6241) (.tip
    13248))))) (.fork (.fork (.fork (.fork (.fork (.tip 480) (.tip 14656)) (.tip 7568)) (.fork
    (.fork (.tip 4016) (.tip 18432)) (.tip 11008))) (.fork (.fork (.fork (.tip 2064) (.tip 16704))
    (.tip 9377)) (.fork (.tip 5857) (.tip 12832)))) (.fork (.fork (.fork (.fork (.tip 1249) (.tip
    15680)) (.tip 8464)) (.fork (.fork (.tip 4912) (.tip 19456)) (.tip 11872))) (.fork (.fork (.fork
    (.tip 3056) (.tip 17664)) (.tip 10176)) (.fork (.tip 6720) (.tip 13632)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 288) (.tip 14400)) (.tip 7376)) (.fork (.fork (.tip 3760)
    (.tip 18240)) (.tip 10816))) (.fork (.fork (.fork (.tip 1872) (.tip 16448)) (.tip 9200)) (.fork
    (.tip 5680) (.tip 12640)))) (.fork (.fork (.fork (.fork (.tip 1057) (.tip 15424)) (.tip 8208))
    (.fork (.fork (.tip 4656) (.tip 19200)) (.tip 11680))) (.fork (.fork (.fork (.tip 2800) (.tip
    17472)) (.tip 9936)) (.fork (.tip 6496) (.tip 13440))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 672) (.tip 14912)) (.tip 7808)) (.fork (.fork (.tip 4193) (.tip 18688)) (.tip 11200)))
    (.fork (.fork (.fork (.tip 2288) (.tip 16960)) (.tip 9569)) (.fork (.tip 6048) (.tip 13008))))
    (.fork (.fork (.fork (.fork (.tip 1440) (.tip 15936)) (.tip 8720)) (.fork (.fork (.tip 5168)
    (.tip 19712)) (.tip 12128))) (.fork (.fork (.fork (.tip 3312) (.tip 17856)) (.tip 10352)) (.fork
    (.tip 6944) (.tip 13888))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 192) (.tip
    14272)) (.tip 7280)) (.fork (.fork (.tip 3632) (.tip 18145)) (.tip 10720))) (.fork (.fork (.fork
    (.tip 1776) (.tip 16320)) (.tip 9088)) (.fork (.tip 5552) (.tip 12512)))) (.fork (.fork (.fork
    (.fork (.tip 976) (.tip 15296)) (.tip 8097)) (.fork (.fork (.tip 4544) (.tip 19072)) (.tip
    11552))) (.fork (.fork (.fork (.tip 2672) (.tip 17344)) (.tip 9840)) (.fork (.tip 6368) (.tip
    13344))))) (.fork (.fork (.fork (.fork (.fork (.tip 576) (.tip 14784)) (.tip 7680)) (.fork
    (.fork (.tip 4112) (.tip 18560)) (.tip 11104))) (.fork (.fork (.fork (.tip 2160) (.tip 16832))
    (.tip 9473)) (.fork (.tip 5952) (.tip 12912)))) (.fork (.fork (.fork (.fork (.tip 1345) (.tip
    15808)) (.tip 8592)) (.fork (.fork (.tip 5040) (.tip 19584)) (.tip 12000))) (.fork (.fork (.fork
    (.tip 3184) (.tip 17760)) (.tip 10256)) (.fork (.tip 6832) (.tip 13760)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 368) (.tip 14528)) (.tip 7472)) (.fork (.fork (.tip 3888)
    (.tip 18336)) (.tip 10912))) (.fork (.fork (.fork (.tip 1968) (.tip 16576)) (.tip 9296)) (.fork
    (.tip 5776) (.tip 12736)))) (.fork (.fork (.fork (.fork (.tip 1168) (.tip 15552)) (.tip 8336))
    (.fork (.fork (.tip 4784) (.tip 19328)) (.tip 11776))) (.fork (.fork (.fork (.tip 2928) (.tip
    17568)) (.tip 10064)) (.fork (.tip 6624) (.tip 13536))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 784) (.tip 15040)) (.tip 7905)) (.fork (.fork (.tip 4288) (.tip 18816)) (.tip 11296)))
    (.fork (.fork (.fork (.tip 2416) (.tip 17088)) (.tip 9665)) (.fork (.tip 6144) (.tip 13120))))
    (.fork (.fork (.fork (.fork (.tip 1552) (.tip 16064)) (.tip 8832)) (.fork (.tip 5296) (.tip
    12256))) (.fork (.fork (.fork (.tip 3424) (.tip 17952)) (.tip 10480)) (.fork (.tip 7072) (.tip
    14016)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1)
    (.tip 14064)) (.tip 7105)) (.fork (.fork (.tip 3456) (.tip 17985)) (.tip 10528))) (.fork (.fork
    (.fork (.tip 1600) (.tip 16112)) (.tip 8880)) (.fork (.tip 5344) (.tip 12304)))) (.fork (.fork
    (.fork (.fork (.tip 816) (.tip 15088)) (.tip 7937)) (.fork (.fork (.tip 4336) (.tip 18864))
    (.tip 11344))) (.fork (.fork (.fork (.tip 2464) (.tip 17136)) (.tip 9697)) (.fork (.tip 6177)
    (.tip 13168))))) (.fork (.fork (.fork (.fork (.fork (.tip 400) (.tip 14576)) (.tip 7504)) (.fork
    (.fork (.tip 3936) (.tip 18369)) (.tip 10944))) (.fork (.fork (.fork (.tip 2016) (.tip 16624))
    (.tip 9328)) (.fork (.tip 5808) (.tip 12768)))) (.fork (.fork (.fork (.fork (.tip 1200) (.tip
    15600)) (.tip 8384)) (.fork (.fork (.tip 4832) (.tip 19376)) (.tip 11808))) (.fork (.fork (.fork
    (.tip 2976) (.tip 17601)) (.tip 10112)) (.fork (.tip 6657) (.tip 13568)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 225) (.tip 14320)) (.tip 7312)) (.fork (.fork (.tip 3680)
    (.tip 18177)) (.tip 10752))) (.fork (.fork (.fork (.tip 1808) (.tip 16368)) (.tip 9136)) (.fork
    (.tip 5600) (.tip 12560)))) (.fork (.fork (.fork (.fork (.tip 1008) (.tip 15344)) (.tip 8129))
    (.fork (.fork (.tip 4592) (.tip 19120)) (.tip 11600))) (.fork (.fork (.fork (.tip 2720) (.tip
    17392)) (.tip 9872)) (.fork (.tip 6416) (.tip 13376))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 608) (.tip 14832)) (.tip 7728)) (.fork (.fork (.tip 4144) (.tip 18608)) (.tip 11136)))
    (.fork (.fork (.fork (.tip 2208) (.tip 16880)) (.tip 9505)) (.fork (.tip 5984) (.tip 12944))))
    (.fork (.fork (.fork (.fork (.tip 1377) (.tip 15856)) (.tip 8640)) (.fork (.fork (.tip 5088)
    (.tip 19632)) (.tip 12048))) (.fork (.fork (.fork (.tip 3232) (.tip 17792)) (.tip 10288)) (.fork
    (.tip 6880) (.tip 13808))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112) (.tip
    14192)) (.tip 7216)) (.fork (.fork (.tip 3553) (.tip 18096)) (.tip 10656))) (.fork (.fork (.fork
    (.tip 1712) (.tip 16240)) (.tip 9008)) (.fork (.tip 5472) (.tip 12432)))) (.fork (.fork (.fork
    (.fork (.tip 897) (.tip 15216)) (.tip 8033)) (.fork (.fork (.tip 4464) (.tip 18992)) (.tip
    11472))) (.fork (.fork (.fork (.tip 2592) (.tip 17264)) (.tip 9792)) (.fork (.tip 6288) (.tip
    13280))))) (.fork (.fork (.fork (.fork (.fork (.tip 513) (.tip 14704)) (.tip 7616)) (.fork
    (.fork (.tip 4064) (.tip 18480)) (.tip 11040))) (.fork (.fork (.fork (.tip 2096) (.tip 16752))
    (.tip 9424)) (.fork (.tip 5889) (.tip 12864)))) (.fork (.fork (.fork (.fork (.tip 1281) (.tip
    15728)) (.tip 8512)) (.fork (.fork (.tip 4960) (.tip 19504)) (.tip 11920))) (.fork (.fork (.fork
    (.tip 3104) (.tip 17697)) (.tip 10208)) (.fork (.tip 6752) (.tip 13680)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 320) (.tip 14448)) (.tip 7408)) (.fork (.fork (.tip 3808)
    (.tip 18273)) (.tip 10848))) (.fork (.fork (.fork (.tip 1904) (.tip 16496)) (.tip 9232)) (.fork
    (.tip 5728) (.tip 12673)))) (.fork (.fork (.fork (.fork (.tip 1104) (.tip 15472)) (.tip 8256))
    (.fork (.fork (.tip 4704) (.tip 19248)) (.tip 11713))) (.fork (.fork (.fork (.tip 2848) (.tip
    17505)) (.tip 9984)) (.fork (.tip 6544) (.tip 13472))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 720) (.tip 14960)) (.tip 7841)) (.fork (.fork (.tip 4225) (.tip 18736)) (.tip 11232)))
    (.fork (.fork (.fork (.tip 2336) (.tip 17008)) (.tip 9601)) (.fork (.tip 6081) (.tip 13040))))
    (.fork (.fork (.fork (.fork (.tip 1472) (.tip 15984)) (.tip 8752)) (.fork (.fork (.tip 5216)
    (.tip 19760)) (.tip 12176))) (.fork (.fork (.fork (.tip 3360) (.tip 17888)) (.tip 10400)) (.fork
    (.tip 6992) (.tip 13936)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    48) (.tip 14128)) (.tip 7168)) (.fork (.fork (.tip 3504) (.tip 18048)) (.tip 10592))) (.fork
    (.fork (.fork (.tip 1664) (.tip 16176)) (.tip 8944)) (.fork (.tip 5408) (.tip 12368)))) (.fork
    (.fork (.fork (.fork (.tip 864) (.tip 15152)) (.tip 8000)) (.fork (.fork (.tip 4400) (.tip
    18928)) (.tip 11408))) (.fork (.fork (.fork (.tip 2528) (.tip 17200)) (.tip 9744)) (.fork (.tip
    6240) (.tip 13232))))) (.fork (.fork (.fork (.fork (.fork (.tip 464) (.tip 14640)) (.tip 7553))
    (.fork (.fork (.tip 4000) (.tip 18416)) (.tip 10992))) (.fork (.fork (.fork (.tip 2049) (.tip
    16688)) (.tip 9376)) (.fork (.tip 5856) (.tip 12816)))) (.fork (.fork (.fork (.fork (.tip 1248)
    (.tip 15664)) (.tip 8448)) (.fork (.fork (.tip 4896) (.tip 19440)) (.tip 11856))) (.fork (.fork
    (.fork (.tip 3040) (.tip 17648)) (.tip 10160)) (.fork (.tip 6704) (.tip 13616)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 272) (.tip 14384)) (.tip 7360)) (.fork (.fork (.tip
    3744) (.tip 18224)) (.tip 10800))) (.fork (.fork (.fork (.tip 1857) (.tip 16432)) (.tip 9185))
    (.fork (.tip 5664) (.tip 12624)))) (.fork (.fork (.fork (.fork (.tip 1056) (.tip 15408)) (.tip
    8192)) (.fork (.fork (.tip 4640) (.tip 19184)) (.tip 11664))) (.fork (.fork (.fork (.tip 2784)
    (.tip 17456)) (.tip 9920)) (.fork (.tip 6480) (.tip 13424))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 656) (.tip 14896)) (.tip 7792)) (.fork (.fork (.tip 4192) (.tip 18672)) (.tip
    11184))) (.fork (.fork (.fork (.tip 2272) (.tip 16944)) (.tip 9568)) (.fork (.tip 6032) (.tip
    12993)))) (.fork (.fork (.fork (.fork (.tip 1424) (.tip 15920)) (.tip 8704)) (.fork (.fork (.tip
    5152) (.tip 19696)) (.tip 12112))) (.fork (.fork (.fork (.tip 3296) (.tip 17840)) (.tip 10336))
    (.fork (.tip 6928) (.tip 13872))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    176) (.tip 14256)) (.tip 7264)) (.fork (.fork (.tip 3616) (.tip 18144)) (.tip 10704))) (.fork
    (.fork (.fork (.tip 1761) (.tip 16304)) (.tip 9072)) (.fork (.tip 5536) (.tip 12496)))) (.fork
    (.fork (.fork (.fork (.tip 960) (.tip 15280)) (.tip 8096)) (.fork (.fork (.tip 4528) (.tip
    19056)) (.tip 11536))) (.fork (.fork (.fork (.tip 2656) (.tip 17328)) (.tip 9825)) (.fork (.tip
    6352) (.tip 13328))))) (.fork (.fork (.fork (.fork (.fork (.tip 560) (.tip 14768)) (.tip 7664))
    (.fork (.fork (.tip 4097) (.tip 18544)) (.tip 11088))) (.fork (.fork (.fork (.tip 2145) (.tip
    16816)) (.tip 9472)) (.fork (.tip 5936) (.tip 12897)))) (.fork (.fork (.fork (.fork (.tip 1344)
    (.tip 15792)) (.tip 8576)) (.fork (.fork (.tip 5024) (.tip 19568)) (.tip 11984))) (.fork (.fork
    (.fork (.tip 3168) (.tip 17744)) (.tip 10241)) (.fork (.tip 6816) (.tip 13744)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 353) (.tip 14512)) (.tip 7456)) (.fork (.fork (.tip
    3872) (.tip 18320)) (.tip 10896))) (.fork (.fork (.fork (.tip 1953) (.tip 16560)) (.tip 9280))
    (.fork (.tip 5761) (.tip 12720)))) (.fork (.fork (.fork (.fork (.tip 1152) (.tip 15536)) (.tip
    8320)) (.fork (.fork (.tip 4768) (.tip 19312)) (.tip 11760))) (.fork (.fork (.fork (.tip 2912)
    (.tip 17552)) (.tip 10048)) (.fork (.tip 6608) (.tip 13520))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 769) (.tip 15024)) (.tip 7904)) (.fork (.fork (.tip 4272) (.tip 18800)) (.tip
    11280))) (.fork (.fork (.fork (.tip 2400) (.tip 17072)) (.tip 9664)) (.fork (.tip 6128) (.tip
    13104)))) (.fork (.fork (.fork (.fork (.tip 1536) (.tip 16048)) (.tip 8816)) (.fork (.tip 5280)
    (.tip 12240))) (.fork (.fork (.fork (.tip 3408) (.tip 17936)) (.tip 10464)) (.fork (.tip 7056)
    (.tip 14000))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 32)
    (.tip 14096)) (.tip 7136)) (.fork (.fork (.tip 3488) (.tip 18016)) (.tip 10560))) (.fork (.fork
    (.fork (.tip 1632) (.tip 16144)) (.tip 8912)) (.fork (.tip 5376) (.tip 12336)))) (.fork (.fork
    (.fork (.fork (.tip 833) (.tip 15120)) (.tip 7968)) (.fork (.fork (.tip 4368) (.tip 18896))
    (.tip 11376))) (.fork (.fork (.fork (.tip 2496) (.tip 17168)) (.tip 9728)) (.fork (.tip 6208)
    (.tip 13200))))) (.fork (.fork (.fork (.fork (.fork (.tip 432) (.tip 14608)) (.tip 7536)) (.fork
    (.fork (.tip 3968) (.tip 18400)) (.tip 10976))) (.fork (.fork (.fork (.tip 2032) (.tip 16656))
    (.tip 9345)) (.fork (.tip 5825) (.tip 12800)))) (.fork (.fork (.fork (.fork (.tip 1217) (.tip
    15632)) (.tip 8416)) (.fork (.fork (.tip 4864) (.tip 19408)) (.tip 11824))) (.fork (.fork (.fork
    (.tip 3008) (.tip 17632)) (.tip 10144)) (.fork (.tip 6688) (.tip 13584)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 256) (.tip 14352)) (.tip 7329)) (.fork (.fork (.tip 3712)
    (.tip 18208)) (.tip 10768))) (.fork (.fork (.fork (.tip 1840) (.tip 16400)) (.tip 9168)) (.fork
    (.tip 5632) (.tip 12592)))) (.fork (.fork (.fork (.fork (.tip 1025) (.tip 15376)) (.tip 8160))
    (.fork (.fork (.tip 4609) (.tip 19152)) (.tip 11632))) (.fork (.fork (.fork (.tip 2752) (.tip
    17424)) (.tip 9889)) (.fork (.tip 6448) (.tip 13392))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 624) (.tip 14864)) (.tip 7760)) (.fork (.fork (.tip 4161) (.tip 18640)) (.tip 11152)))
    (.fork (.fork (.fork (.tip 2240) (.tip 16912)) (.tip 9536)) (.fork (.tip 6016) (.tip 12976))))
    (.fork (.fork (.fork (.fork (.tip 1408) (.tip 15888)) (.tip 8672)) (.fork (.fork (.tip 5120)
    (.tip 19664)) (.tip 12080))) (.fork (.fork (.fork (.tip 3264) (.tip 17824)) (.tip 10305)) (.fork
    (.tip 6896) (.tip 13840))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 144) (.tip
    14224)) (.tip 7233)) (.fork (.fork (.tip 3584) (.tip 18113)) (.tip 10688))) (.fork (.fork (.fork
    (.tip 1744) (.tip 16272)) (.tip 9040)) (.fork (.tip 5504) (.tip 12464)))) (.fork (.fork (.fork
    (.fork (.tip 928) (.tip 15248)) (.tip 8064)) (.fork (.fork (.tip 4496) (.tip 19024)) (.tip
    11504))) (.fork (.fork (.fork (.tip 2624) (.tip 17296)) (.tip 9808)) (.fork (.tip 6320) (.tip
    13296))))) (.fork (.fork (.fork (.fork (.fork (.tip 544) (.tip 14736)) (.tip 7632)) (.fork
    (.fork (.tip 4080) (.tip 18512)) (.tip 11056))) (.fork (.fork (.fork (.tip 2128) (.tip 16784))
    (.tip 9441)) (.fork (.tip 5920) (.tip 12880)))) (.fork (.fork (.fork (.fork (.tip 1312) (.tip
    15760)) (.tip 8544)) (.fork (.fork (.tip 4992) (.tip 19536)) (.tip 11952))) (.fork (.fork (.fork
    (.tip 3136) (.tip 17728)) (.tip 10224)) (.fork (.tip 6784) (.tip 13712)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 336) (.tip 14480)) (.tip 7425)) (.fork (.fork (.tip 3840)
    (.tip 18304)) (.tip 10880))) (.fork (.fork (.fork (.tip 1936) (.tip 16528)) (.tip 9249)) (.fork
    (.tip 5744) (.tip 12704)))) (.fork (.fork (.fork (.fork (.tip 1121) (.tip 15504)) (.tip 8288))
    (.fork (.fork (.tip 4736) (.tip 19280)) (.tip 11744))) (.fork (.fork (.fork (.tip 2880) (.tip
    17536)) (.tip 10016)) (.fork (.tip 6576) (.tip 13488))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 752) (.tip 14992)) (.tip 7872)) (.fork (.fork (.tip 4256) (.tip 18768)) (.tip 11248)))
    (.fork (.fork (.fork (.tip 2368) (.tip 17040)) (.tip 9632)) (.fork (.tip 6112) (.tip 13072))))
    (.fork (.fork (.fork (.fork (.tip 1504) (.tip 16016)) (.tip 8784)) (.fork (.tip 5248) (.tip
    12208))) (.fork (.fork (.fork (.tip 3392) (.tip 17920)) (.tip 10432)) (.fork (.tip 7024) (.tip
    13968)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 14160))
    (.tip 7184)) (.fork (.fork (.tip 3536) (.tip 18064)) (.tip 10624))) (.fork (.fork (.fork (.tip
    1696) (.tip 16208)) (.tip 8976)) (.fork (.tip 5440) (.tip 12400)))) (.fork (.fork (.fork (.fork
    (.tip 880) (.tip 15184)) (.tip 8016)) (.fork (.fork (.tip 4432) (.tip 18960)) (.tip 11440)))
    (.fork (.fork (.fork (.tip 2560) (.tip 17232)) (.tip 9761)) (.fork (.tip 6256) (.tip 13249)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 496) (.tip 14672)) (.tip 7584)) (.fork (.fork (.tip
    4032) (.tip 18448)) (.tip 11009))) (.fork (.fork (.fork (.tip 2080) (.tip 16720)) (.tip 9392))
    (.fork (.tip 5872) (.tip 12833)))) (.fork (.fork (.fork (.fork (.tip 1264) (.tip 15696)) (.tip
    8480)) (.fork (.fork (.tip 4928) (.tip 19472)) (.tip 11888))) (.fork (.fork (.fork (.tip 3072)
    (.tip 17680)) (.tip 10177)) (.fork (.tip 6721) (.tip 13648)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 289) (.tip 14416)) (.tip 7392)) (.fork (.fork (.tip 3776) (.tip 18256))
    (.tip 10817))) (.fork (.fork (.fork (.tip 1888) (.tip 16464)) (.tip 9216)) (.fork (.tip 5696)
    (.tip 12656)))) (.fork (.fork (.fork (.fork (.tip 1072) (.tip 15440)) (.tip 8224)) (.fork (.fork
    (.tip 4672) (.tip 19216)) (.tip 11696))) (.fork (.fork (.fork (.tip 2816) (.tip 17488)) (.tip
    9952)) (.fork (.tip 6512) (.tip 13441))))) (.fork (.fork (.fork (.fork (.fork (.tip 688) (.tip
    14928)) (.tip 7824)) (.fork (.fork (.tip 4208) (.tip 18704)) (.tip 11201))) (.fork (.fork (.fork
    (.tip 2304) (.tip 16976)) (.tip 9584)) (.fork (.tip 6064) (.tip 13024)))) (.fork (.fork (.fork
    (.fork (.tip 1441) (.tip 15952)) (.tip 8736)) (.fork (.fork (.tip 5184) (.tip 19728)) (.tip
    12144))) (.fork (.fork (.fork (.tip 3328) (.tip 17857)) (.tip 10368)) (.fork (.tip 6960) (.tip
    13904))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 208) (.tip 14288)) (.tip
    7296)) (.fork (.fork (.tip 3648) (.tip 18160)) (.tip 10721))) (.fork (.fork (.fork (.tip 1792)
    (.tip 16336)) (.tip 9104)) (.fork (.tip 5568) (.tip 12528)))) (.fork (.fork (.fork (.fork (.tip
    992) (.tip 15312)) (.tip 8112)) (.fork (.fork (.tip 4560) (.tip 19088)) (.tip 11568))) (.fork
    (.fork (.fork (.tip 2688) (.tip 17360)) (.tip 9856)) (.fork (.tip 6384) (.tip 13345))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 577) (.tip 14800)) (.tip 7696)) (.fork (.fork (.tip 4128)
    (.tip 18576)) (.tip 11105))) (.fork (.fork (.fork (.tip 2176) (.tip 16848)) (.tip 9488)) (.fork
    (.tip 5953) (.tip 12928)))) (.fork (.fork (.fork (.fork (.tip 1360) (.tip 15824)) (.tip 8608))
    (.fork (.fork (.tip 5056) (.tip 19600)) (.tip 12016))) (.fork (.fork (.fork (.tip 3200) (.tip
    17761)) (.tip 10272)) (.fork (.tip 6848) (.tip 13776)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 384) (.tip 14544)) (.tip 7488)) (.fork (.fork (.tip 3904) (.tip 18352)) (.tip
    10913))) (.fork (.fork (.fork (.tip 1984) (.tip 16592)) (.tip 9312)) (.fork (.tip 5792) (.tip
    12737)))) (.fork (.fork (.fork (.fork (.tip 1184) (.tip 15568)) (.tip 8352)) (.fork (.fork (.tip
    4800) (.tip 19344)) (.tip 11777))) (.fork (.fork (.fork (.tip 2944) (.tip 17584)) (.tip 10080))
    (.fork (.tip 6640) (.tip 13537))))) (.fork (.fork (.fork (.fork (.fork (.tip 800) (.tip 15056))
    (.tip 7920)) (.fork (.fork (.tip 4304) (.tip 18832)) (.tip 11312))) (.fork (.fork (.fork (.tip
    2432) (.tip 17104)) (.tip 9680)) (.fork (.tip 6160) (.tip 13136)))) (.fork (.fork (.fork (.fork
    (.tip 1568) (.tip 16080)) (.tip 8848)) (.fork (.tip 5312) (.tip 12272))) (.fork (.fork (.fork
    (.tip 3425) (.tip 17968)) (.tip 10496)) (.fork (.tip 7088) (.tip 14032))))))))))) σ)
  numSlots := 1402
  kept := Store.get step24Kept
  numPivots := 228
  pivot := Store.get step24Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 1) (.tip 1938)) (.tip 454)) (.fork (.fork (.tip 441) (.tip 472)) (.tip
    1458))) (.fork (.fork (.fork (.tip 189) (.tip 2262)) (.tip 1239)) (.fork (.tip 735) (.tip
    1686)))) (.fork (.fork (.fork (.fork (.tip 81) (.tip 305)) (.tip 259)) (.fork (.fork (.tip 570)
    (.tip 2682)) (.tip 1557))) (.fork (.fork (.fork (.tip 297) (.tip 2412)) (.tip 121)) (.fork (.tip
    322) (.tip 1797))))) (.fork (.fork (.fork (.fork (.fork (.tip 39) (.tip 2028)) (.tip 1023))
    (.fork (.fork (.tip 516) (.tip 136)) (.tip 1506))) (.fork (.fork (.fork (.tip 240) (.tip 122))
    (.tip 65)) (.fork (.tip 801) (.tip 1743)))) (.fork (.fork (.fork (.fork (.tip 126) (.tip 2184))
    (.tip 1155)) (.fork (.fork (.tip 654) (.tip 2772)) (.tip 1611))) (.fork (.fork (.fork (.tip 372)
    (.tip 529)) (.tip 1401)) (.fork (.tip 40) (.tip 1851)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 7) (.tip 1983)) (.tip 999)) (.fork (.fork (.tip 474) (.tip 205)) (.tip 1485)))
    (.fork (.fork (.fork (.tip 222) (.tip 2304)) (.tip 1287)) (.fork (.tip 774) (.tip 668)))) (.fork
    (.fork (.fork (.fork (.tip 461) (.tip 2139)) (.tip 58)) (.fork (.fork (.tip 615) (.tip 2724))
    (.tip 440))) (.fork (.fork (.fork (.tip 333) (.tip 406)) (.tip 1374)) (.fork (.tip 867) (.tip
    1827))))) (.fork (.fork (.fork (.fork (.fork (.tip 101) (.tip 2070)) (.tip 647)) (.fork (.fork
    (.tip 590) (.tip 2637)) (.tip 1533))) (.fork (.fork (.fork (.tip 261) (.tip 613)) (.tip 394))
    (.fork (.tip 56) (.tip 1758)))) (.fork (.fork (.fork (.fork (.tip 208) (.tip 443)) (.tip 1203))
    (.fork (.fork (.tip 690) (.tip 347)) (.tip 1641))) (.fork (.fork (.fork (.tip 414) (.tip 2517))
    (.tip 536)) (.fork (.tip 939) (.tip 1890))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 595) (.tip 1962)) (.tip 987)) (.fork (.fork (.tip 478) (.tip 2568)) (.tip 1476))) (.fork
    (.fork (.fork (.tip 210) (.tip 2286)) (.tip 1263)) (.fork (.tip 750) (.tip 173)))) (.fork (.fork
    (.fork (.fork (.tip 475) (.tip 386)) (.tip 262)) (.fork (.fork (.tip 594) (.tip 2706)) (.tip
    200))) (.fork (.fork (.fork (.tip 318) (.tip 2436)) (.tip 1362)) (.fork (.tip 661) (.tip
    1815))))) (.fork (.fork (.fork (.fork (.fork (.tip 67) (.tip 2046)) (.tip 1041)) (.fork (.fork
    (.tip 540) (.tip 473)) (.tip 1521))) (.fork (.fork (.fork (.tip 249) (.tip 2358)) (.tip 1323))
    (.fork (.tip 73) (.tip 170)))) (.fork (.fork (.fork (.fork (.tip 427) (.tip 2205)) (.tip 1179))
    (.fork (.fork (.tip 672) (.tip 2796)) (.tip 374))) (.fork (.fork (.fork (.tip 390) (.tip 646))
    (.tip 1413)) (.fork (.tip 377) (.tip 1866)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    20) (.tip 2004)) (.tip 575)) (.fork (.fork (.tip 492) (.tip 346)) (.tip 1497))) (.fork (.fork
    (.fork (.tip 231) (.tip 269)) (.tip 29)) (.fork (.tip 792) (.tip 367)))) (.fork (.fork (.fork
    (.fork (.tip 114) (.tip 2160)) (.tip 1134)) (.fork (.fork (.tip 630) (.tip 2748)) (.tip 229)))
    (.fork (.fork (.fork (.tip 354) (.tip 637)) (.tip 1383)) (.fork (.tip 891) (.tip 1839)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 69) (.tip 2091)) (.tip 160)) (.fork (.fork (.tip 625)
    (.tip 2658)) (.tip 1545))) (.fork (.fork (.fork (.tip 276) (.tip 2394)) (.tip 397)) (.fork (.tip
    220) (.tip 560)))) (.fork (.fork (.fork (.fork (.tip 171) (.tip 643)) (.tip 515)) (.fork (.fork
    (.tip 711) (.tip 2832)) (.tip 1665))) (.fork (.fork (.fork (.tip 429) (.tip 2532)) (.tip 1440))
    (.fork (.tip 954) (.tip 1914)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 3) (.tip 1950)) (.tip 978)) (.fork (.fork (.tip 533) (.tip 2559)) (.tip 1467))) (.fork
    (.fork (.fork (.tip 201) (.tip 2274)) (.tip 1251)) (.fork (.tip 741) (.tip 1695)))) (.fork
    (.fork (.fork (.fork (.tip 92) (.tip 641)) (.tip 1095)) (.fork (.fork (.tip 582) (.tip 2694))
    (.tip 127))) (.fork (.fork (.fork (.tip 306) (.tip 2424)) (.tip 1359)) (.fork (.tip 840) (.tip
    1809))))) (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip 566)) (.tip 298)) (.fork (.fork
    (.tip 528) (.tip 2607)) (.tip 1515))) (.fork (.fork (.fork (.tip 598) (.tip 2346)) (.tip 1317))
    (.fork (.tip 53) (.tip 1749)))) (.fork (.fork (.fork (.fork (.tip 132) (.tip 2193)) (.tip 1167))
    (.fork (.fork (.tip 663) (.tip 2784)) (.tip 1617))) (.fork (.fork (.fork (.tip 378) (.tip 581))
    (.tip 188)) (.fork (.tip 918) (.tip 389)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    27) (.tip 1995)) (.tip 1005)) (.fork (.fork (.tip 483) (.tip 194)) (.tip 653))) (.fork (.fork
    (.fork (.tip 244) (.tip 44)) (.tip 61)) (.fork (.tip 786) (.tip 1728)))) (.fork (.fork (.fork
    (.fork (.tip 105) (.tip 2151)) (.tip 1125)) (.fork (.fork (.tip 621) (.tip 2736)) (.tip 281)))
    (.fork (.fork (.fork (.tip 342) (.tip 2466)) (.tip 332)) (.fork (.tip 879) (.tip 404))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 445) (.tip 2082)) (.tip 1062)) (.fork (.fork (.tip 552) (.tip
    80)) (.tip 1539))) (.fork (.fork (.fork (.tip 270) (.tip 496)) (.tip 1338)) (.fork (.tip 822)
    (.tip 343)))) (.fork (.fork (.fork (.fork (.tip 162) (.tip 313)) (.tip 1215)) (.fork (.fork
    (.tip 699) (.tip 2820)) (.tip 1653))) (.fork (.fork (.fork (.tip 423) (.tip 2526)) (.tip 1428))
    (.fork (.tip 945) (.tip 1902))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 428)
    (.tip 1971)) (.tip 993)) (.fork (.fork (.tip 468) (.tip 2577)) (.tip 362))) (.fork (.fork (.fork
    (.tip 178) (.tip 2295)) (.tip 1275)) (.fork (.tip 762) (.tip 1710)))) (.fork (.fork (.fork
    (.fork (.tip 93) (.tip 658)) (.tip 1110)) (.fork (.fork (.tip 606) (.tip 203)) (.tip 89)))
    (.fork (.fork (.fork (.tip 327) (.tip 152)) (.tip 166)) (.fork (.tip 855) (.tip 545))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 54) (.tip 2058)) (.tip 1047)) (.fork (.fork (.tip 151) (.tip
    2625)) (.tip 1527))) (.fork (.fork (.fork (.tip 391) (.tip 2370)) (.tip 227)) (.fork (.tip 813)
    (.tip 673)))) (.fork (.fork (.fork (.fork (.tip 150) (.tip 2214)) (.tip 1191)) (.fork (.fork
    (.tip 681) (.tip 137)) (.tip 176))) (.fork (.fork (.fork (.tip 402) (.tip 2508)) (.tip 640))
    (.fork (.tip 930) (.tip 1878)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 25) (.tip
    2016)) (.tip 1017)) (.fork (.fork (.tip 504) (.tip 2595)) (.tip 422))) (.fork (.fork (.fork
    (.tip 505) (.tip 2325)) (.tip 224)) (.fork (.tip 49) (.tip 1737)))) (.fork (.fork (.fork (.fork
    (.tip 120) (.tip 2172)) (.tip 1146)) (.fork (.fork (.tip 642) (.tip 2760)) (.tip 1605))) (.fork
    (.fork (.fork (.tip 363) (.tip 2481)) (.tip 1395)) (.fork (.tip 903) (.tip 578))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 46) (.tip 2103)) (.tip 1080)) (.fork (.fork (.tip 503) (.tip
    2670)) (.tip 493))) (.fork (.fork (.fork (.tip 285) (.tip 2403)) (.tip 1350)) (.fork (.tip 831)
    (.tip 1785)))) (.fork (.fork (.fork (.fork (.tip 180) (.tip 2250)) (.tip 1230)) (.fork (.tip
    723) (.tip 542))) (.fork (.fork (.fork (.tip 449) (.tip 497)) (.tip 1449)) (.fork (.tip 532)
    (.tip 1926))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2)
    (.tip 1944)) (.tip 975)) (.fork (.fork (.tip 447) (.tip 2553)) (.tip 1461))) (.fork (.fork
    (.fork (.tip 195) (.tip 2268)) (.tip 1245)) (.fork (.tip 738) (.tip 401)))) (.fork (.fork (.fork
    (.fork (.tip 91) (.tip 488)) (.tip 1089)) (.fork (.fork (.tip 576) (.tip 2688)) (.tip 530)))
    (.fork (.fork (.fork (.tip 300) (.tip 2418)) (.tip 1356)) (.fork (.tip 323) (.tip 1803)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 28) (.tip 2034)) (.tip 514)) (.fork (.fork (.tip 522)
    (.tip 2604)) (.tip 1512))) (.fork (.fork (.fork (.tip 243) (.tip 2340)) (.tip 265)) (.fork (.tip
    52) (.tip 1746)))) (.fork (.fork (.fork (.fork (.tip 175) (.tip 559)) (.tip 1161)) (.fork (.fork
    (.tip 660) (.tip 2778)) (.tip 1614))) (.fork (.fork (.fork (.tip 375) (.tip 2496)) (.tip 1407))
    (.fork (.tip 41) (.tip 1854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 8) (.tip
    1989)) (.tip 352)) (.fork (.fork (.tip 477) (.tip 2583)) (.tip 1488))) (.fork (.fork (.fork
    (.tip 502) (.tip 23)) (.tip 1293)) (.fork (.tip 780) (.tip 538)))) (.fork (.fork (.fork (.fork
    (.tip 499) (.tip 2145)) (.tip 1119)) (.fork (.fork (.tip 253) (.tip 2730)) (.tip 617))) (.fork
    (.fork (.fork (.tip 339) (.tip 2460)) (.tip 331)) (.fork (.tip 873) (.tip 1830))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 60) (.tip 2076)) (.tip 619)) (.fork (.fork (.tip 436) (.tip
    2643)) (.tip 365))) (.fork (.fork (.fork (.tip 267) (.tip 568)) (.tip 395)) (.fork (.tip 819)
    (.tip 1764)))) (.fork (.fork (.fork (.fork (.tip 159) (.tip 2226)) (.tip 1209)) (.fork (.fork
    (.tip 693) (.tip 2814)) (.tip 1647))) (.fork (.fork (.fork (.tip 417) (.tip 2523)) (.tip 124))
    (.fork (.tip 942) (.tip 1896))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 548)
    (.tip 107)) (.tip 418)) (.fork (.fork (.tip 462) (.tip 133)) (.tip 1479))) (.fork (.fork (.fork
    (.tip 94) (.tip 467)) (.tip 1269)) (.fork (.tip 756) (.tip 500)))) (.fork (.fork (.fork (.fork
    (.tip 476) (.tip 125)) (.tip 1104)) (.fork (.fork (.tip 600) (.tip 2712)) (.tip 1575))) (.fork
    (.fork (.fork (.tip 324) (.tip 2442)) (.tip 1365)) (.fork (.tip 849) (.tip 1818))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 68) (.tip 2052)) (.tip 482)) (.fork (.fork (.tip 446) (.tip
    2619)) (.tip 539))) (.fork (.fork (.fork (.tip 448) (.tip 2364)) (.tip 226)) (.fork (.tip 74)
    (.tip 644)))) (.fork (.fork (.fork (.fork (.tip 144) (.tip 683)) (.tip 1185)) (.fork (.fork
    (.tip 678) (.tip 233)) (.tip 671))) (.fork (.fork (.fork (.tip 396) (.tip 2505)) (.tip 485))
    (.fork (.tip 927) (.tip 1872)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip
    2010)) (.tip 634)) (.fork (.fork (.tip 498) (.tip 2592)) (.tip 1500))) (.fork (.fork (.fork
    (.tip 550) (.tip 254)) (.tip 223)) (.fork (.tip 795) (.tip 368)))) (.fork (.fork (.fork (.fork
    (.tip 316) (.tip 2166)) (.tip 1140)) (.fork (.fork (.tip 636) (.tip 2754)) (.tip 230))) (.fork
    (.fork (.fork (.tip 357) (.tip 638)) (.tip 1389)) (.fork (.tip 897) (.tip 1842))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 179) (.tip 2097)) (.tip 1077)) (.fork (.fork (.tip 558) (.tip
    2664)) (.tip 680))) (.fork (.fork (.fork (.tip 282) (.tip 193)) (.tip 1347)) (.fork (.tip 221)
    (.tip 1779)))) (.fork (.fork (.fork (.fork (.tip 177) (.tip 2244)) (.tip 182)) (.fork (.tip 717)
    (.tip 1671))) (.fork (.fork (.fork (.tip 432) (.tip 2538)) (.tip 1446)) (.fork (.tip 587) (.tip
    1920)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 592) (.tip 1956))
    (.tip 981)) (.fork (.fork (.tip 453) (.tip 2562)) (.tip 1473))) (.fork (.fork (.fork (.tip 207)
    (.tip 2280)) (.tip 1257)) (.fork (.tip 747) (.tip 344)))) (.fork (.fork (.fork (.fork (.tip 87)
    (.tip 554)) (.tip 257)) (.fork (.fork (.tip 588) (.tip 2700)) (.tip 470))) (.fork (.fork (.fork
    (.tip 312) (.tip 2430)) (.tip 382)) (.fork (.tip 843) (.tip 370))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 238) (.tip 215)) (.tip 1035)) (.fork (.fork (.tip 534) (.tip 98)) (.tip 490)))
    (.fork (.fork (.fork (.tip 599) (.tip 2352)) (.tip 1320)) (.fork (.tip 807) (.tip 169)))) (.fork
    (.fork (.fork (.fork (.tip 135) (.tip 2199)) (.tip 1173)) (.fork (.fork (.tip 669) (.tip 2790))
    (.tip 86))) (.fork (.fork (.fork (.tip 384) (.tip 131)) (.tip 304)) (.fork (.tip 376) (.tip
    610)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 19) (.tip 629)) (.tip 1011)) (.fork
    (.fork (.tip 486) (.tip 236)) (.tip 277))) (.fork (.fork (.fork (.tip 245) (.tip 164)) (.tip
    62)) (.fork (.tip 789) (.tip 574)))) (.fork (.fork (.fork (.fork (.tip 108) (.tip 310)) (.tip
    1128)) (.fork (.fork (.tip 627) (.tip 2742)) (.tip 338))) (.fork (.fork (.fork (.tip 348) (.tip
    2472)) (.tip 1380)) (.fork (.tip 885) (.tip 586))))) (.fork (.fork (.fork (.fork (.fork (.tip
    145) (.tip 371)) (.tip 1068)) (.fork (.fork (.tip 614) (.tip 2652)) (.tip 628))) (.fork (.fork
    (.fork (.tip 273) (.tip 2388)) (.tip 239)) (.fork (.tip 289) (.tip 1773)))) (.fork (.fork (.fork
    (.fork (.tip 34) (.tip 2235)) (.tip 1221)) (.fork (.fork (.tip 705) (.tip 2826)) (.tip 1659)))
    (.fork (.fork (.fork (.tip 426) (.tip 232)) (.tip 1434)) (.fork (.tip 157) (.tip 1908)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 1977)) (.tip 996)) (.fork
    (.fork (.tip 471) (.tip 407)) (.tip 664))) (.fork (.fork (.fork (.tip 219) (.tip 383)) (.tip
    1281)) (.fork (.tip 768) (.tip 1716)))) (.fork (.fork (.fork (.fork (.tip 96) (.tip 437)) (.tip
    326)) (.fork (.fork (.tip 266) (.tip 134)) (.tip 1584))) (.fork (.fork (.fork (.tip 330) (.tip
    2451)) (.tip 1371)) (.fork (.tip 861) (.tip 466))))) (.fork (.fork (.fork (.fork (.fork (.tip
    100) (.tip 2064)) (.tip 580)) (.fork (.fork (.tip 546) (.tip 2631)) (.tip 442))) (.fork (.fork
    (.fork (.tip 392) (.tip 589)) (.tip 146)) (.fork (.tip 55) (.tip 674)))) (.fork (.fork (.fork
    (.fork (.tip 596) (.tip 491)) (.tip 1197)) (.fork (.fork (.tip 687) (.tip 206)) (.tip 1635)))
    (.fork (.fork (.fork (.tip 408) (.tip 199)) (.tip 1422)) (.fork (.tip 936) (.tip 1884))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 26) (.tip 2022)) (.tip 1020)) (.fork (.fork
    (.tip 510) (.tip 410)) (.tip 616))) (.fork (.fork (.fork (.tip 506) (.tip 2331)) (.tip 1308))
    (.fork (.tip 50) (.tip 340)))) (.fork (.fork (.fork (.fork (.tip 123) (.tip 2178)) (.tip 1149))
    (.fork (.fork (.tip 648) (.tip 2766)) (.tip 463))) (.fork (.fork (.fork (.tip 366) (.tip 2487))
    (.tip 1398)) (.fork (.tip 909) (.tip 667))))) (.fork (.fork (.fork (.fork (.fork (.tip 47) (.tip
    2109)) (.tip 1083)) (.fork (.fork (.tip 564) (.tip 2676)) (.tip 563))) (.fork (.fork (.fork
    (.tip 291) (.tip 196)) (.tip 1353)) (.fork (.tip 292) (.tip 1791)))) (.fork (.fork (.fork (.fork
    (.tip 186) (.tip 2256)) (.tip 302)) (.fork (.tip 729) (.tip 1680))) (.fork (.fork (.fork (.tip
    214) (.tip 2544)) (.tip 1452)) (.fork (.tip 966) (.tip 1932)))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 1941)) (.tip 972)) (.fork (.fork
    (.tip 444) (.tip 2550)) (.tip 464))) (.fork (.fork (.fork (.tip 192) (.tip 2265)) (.tip 1242))
    (.fork (.tip 209) (.tip 1689)))) (.fork (.fork (.fork (.fork (.tip 32) (.tip 2115)) (.tip 521))
    (.fork (.fork (.tip 573) (.tip 2685)) (.tip 1560))) (.fork (.fork (.fork (.tip 508) (.tip 2415))
    (.tip 113)) (.fork (.tip 837) (.tip 1800))))) (.fork (.fork (.fork (.fork (.fork (.tip 140)
    (.tip 2031)) (.tip 1026)) (.fork (.fork (.tip 519) (.tip 128)) (.tip 1509))) (.fork (.fork
    (.fork (.tip 415) (.tip 2337)) (.tip 1311)) (.fork (.tip 71) (.tip 341)))) (.fork (.fork (.fork
    (.fork (.tip 129) (.tip 2187)) (.tip 1158)) (.fork (.fork (.tip 657) (.tip 2775)) (.tip 283)))
    (.fork (.fork (.fork (.tip 419) (.tip 2493)) (.tip 1404)) (.fork (.tip 915) (.tip 388))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 1986)) (.tip 1002)) (.fork (.fork
    (.tip 263) (.tip 494)) (.tip 652))) (.fork (.fork (.fork (.tip 320) (.tip 2307)) (.tip 1290))
    (.fork (.tip 777) (.tip 1722)))) (.fork (.fork (.fork (.fork (.tip 99) (.tip 2142)) (.tip 1116))
    (.fork (.fork (.tip 618) (.tip 2727)) (.tip 1590))) (.fork (.fork (.fork (.tip 336) (.tip 2457))
    (.tip 329)) (.fork (.tip 870) (.tip 403))))) (.fork (.fork (.fork (.fork (.fork (.tip 412) (.tip
    2073)) (.tip 1056)) (.fork (.fork (.tip 549) (.tip 2640)) (.tip 337))) (.fork (.fork (.fork
    (.tip 264) (.tip 2379)) (.tip 1335)) (.fork (.tip 112) (.tip 1761)))) (.fork (.fork (.fork
    (.fork (.tip 156) (.tip 2223)) (.tip 1206)) (.fork (.fork (.tip 350) (.tip 2811)) (.tip 1644)))
    (.fork (.fork (.fork (.tip 275) (.tip 2520)) (.tip 1425)) (.fork (.tip 571) (.tip 1893)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 1965)) (.tip 990)) (.fork (.fork
    (.tip 459) (.tip 2571)) (.tip 556))) (.fork (.fork (.fork (.tip 149) (.tip 2289)) (.tip 1266))
    (.fork (.tip 753) (.tip 1704)))) (.fork (.fork (.fork (.fork (.tip 90) (.tip 2127)) (.tip 1101))
    (.fork (.fork (.tip 597) (.tip 2709)) (.tip 1572))) (.fork (.fork (.fork (.tip 321) (.tip 2439))
    (.tip 184)) (.fork (.tip 846) (.tip 544))))) (.fork (.fork (.fork (.fork (.fork (.tip 51) (.tip
    2049)) (.tip 301)) (.fork (.fork (.tip 250) (.tip 2616)) (.tip 334))) (.fork (.fork (.fork (.tip
    434) (.tip 2361)) (.tip 1326)) (.fork (.tip 810) (.tip 583)))) (.fork (.fork (.fork (.fork (.tip
    141) (.tip 2208)) (.tip 1182)) (.fork (.fork (.tip 675) (.tip 2799)) (.tip 1626))) (.fork (.fork
    (.fork (.tip 393) (.tip 659)) (.tip 487)) (.fork (.tip 924) (.tip 1869)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 10) (.tip 2007)) (.tip 1014)) (.fork (.fork (.tip 495) (.tip
    197)) (.tip 424))) (.fork (.fork (.fork (.tip 524) (.tip 2319)) (.tip 1302)) (.fork (.tip 13)
    (.tip 314)))) (.fork (.fork (.fork (.fork (.tip 117) (.tip 2163)) (.tip 1137)) (.fork (.fork
    (.tip 633) (.tip 2751)) (.tip 1602))) (.fork (.fork (.fork (.tip 458) (.tip 2478)) (.tip 1386))
    (.fork (.tip 894) (.tip 577))))) (.fork (.fork (.fork (.fork (.fork (.tip 72) (.tip 2094)) (.tip
    1074)) (.fork (.fork (.tip 569) (.tip 2661)) (.tip 682))) (.fork (.fork (.fork (.tip 279) (.tip
    2397)) (.tip 1344)) (.fork (.tip 828) (.tip 1776)))) (.fork (.fork (.fork (.fork (.tip 174)
    (.tip 2241)) (.tip 1224)) (.fork (.fork (.tip 714) (.tip 2835)) (.tip 1668))) (.fork (.fork
    (.fork (.tip 251) (.tip 2535)) (.tip 1443)) (.fork (.tip 957) (.tip 1917)))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip 1953)) (.tip 349)) (.fork (.fork (.tip
    450) (.tip 202)) (.tip 1470))) (.fork (.fork (.fork (.tip 204) (.tip 2277)) (.tip 1254)) (.fork
    (.tip 744) (.tip 1698)))) (.fork (.fork (.fork (.fork (.tip 103) (.tip 2121)) (.tip 517)) (.fork
    (.fork (.tip 585) (.tip 2697)) (.tip 1566))) (.fork (.fork (.fork (.tip 309) (.tip 2427)) (.tip
    359)) (.fork (.tip 115) (.tip 1812))))) (.fork (.fork (.fork (.fork (.fork (.tip 45) (.tip
    2040)) (.tip 1032)) (.fork (.fork (.tip 531) (.tip 2610)) (.tip 1518))) (.fork (.fork (.fork
    (.tip 246) (.tip 2349)) (.tip 379)) (.fork (.tip 109) (.tip 1752)))) (.fork (.fork (.fork (.fork
    (.tip 547) (.tip 2196)) (.tip 1170)) (.fork (.fork (.tip 666) (.tip 2787)) (.tip 1620))) (.fork
    (.fork (.fork (.tip 381) (.tip 2499)) (.tip 1410)) (.fork (.tip 83) (.tip 1860)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 17) (.tip 1998)) (.tip 1008)) (.fork (.fork (.tip 59)
    (.tip 2586)) (.tip 1494))) (.fork (.fork (.fork (.tip 228) (.tip 2313)) (.tip 1299)) (.fork
    (.tip 656) (.tip 1731)))) (.fork (.fork (.fork (.fork (.tip 241) (.tip 2154)) (.tip 325)) (.fork
    (.fork (.tip 624) (.tip 2739)) (.tip 1596))) (.fork (.fork (.fork (.tip 345) (.tip 2469)) (.tip
    187)) (.fork (.tip 882) (.tip 1836))))) (.fork (.fork (.fork (.fork (.fork (.tip 63) (.tip
    2085)) (.tip 1065)) (.fork (.fork (.tip 655) (.tip 2649)) (.tip 1542))) (.fork (.fork (.fork
    (.tip 167) (.tip 2385)) (.tip 268)) (.fork (.tip 218) (.tip 1770)))) (.fork (.fork (.fork (.fork
    (.tip 165) (.tip 2232)) (.tip 1218)) (.fork (.fork (.tip 702) (.tip 2823)) (.tip 1656))) (.fork
    (.fork (.fork (.tip 676) (.tip 2529)) (.tip 1431)) (.fork (.tip 948) (.tip 1905))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 1974)) (.tip 256)) (.fork (.fork (.tip
    260) (.tip 79)) (.tip 1482))) (.fork (.fork (.fork (.tip 216) (.tip 2298)) (.tip 1278)) (.fork
    (.tip 765) (.tip 1713)))) (.fork (.fork (.fork (.fork (.tip 398) (.tip 2133)) (.tip 118)) (.fork
    (.fork (.tip 609) (.tip 2718)) (.tip 1581))) (.fork (.fork (.fork (.tip 605) (.tip 2448)) (.tip
    1368)) (.fork (.tip 858) (.tip 1824))))) (.fork (.fork (.fork (.fork (.fork (.tip 143) (.tip
    2061)) (.tip 1050)) (.fork (.fork (.tip 95) (.tip 2628)) (.tip 1530))) (.fork (.fork (.fork
    (.tip 255) (.tip 2373)) (.tip 163)) (.fork (.tip 38) (.tip 1755)))) (.fork (.fork (.fork (.fork
    (.tip 430) (.tip 2217)) (.tip 1194)) (.fork (.fork (.tip 684) (.tip 2805)) (.tip 1632))) (.fork
    (.fork (.fork (.tip 405) (.tip 2511)) (.tip 1419)) (.fork (.tip 933) (.tip 1881)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip 2019)) (.tip 635)) (.fork (.fork (.tip 507)
    (.tip 2598)) (.tip 1503))) (.fork (.fork (.fork (.tip 237) (.tip 2328)) (.tip 355)) (.fork (.tip
    798) (.tip 608)))) (.fork (.fork (.fork (.fork (.tip 335) (.tip 2175)) (.tip 77)) (.fork (.fork
    (.tip 645) (.tip 2763)) (.tip 191))) (.fork (.fork (.fork (.tip 353) (.tip 2484)) (.tip 484))
    (.fork (.tip 906) (.tip 1848))))) (.fork (.fork (.fork (.fork (.fork (.tip 78) (.tip 2106))
    (.tip 76)) (.fork (.fork (.tip 561) (.tip 2673)) (.tip 1551))) (.fork (.fork (.fork (.tip 288)
    (.tip 2406)) (.tip 271)) (.fork (.tip 155) (.tip 1788)))) (.fork (.fork (.fork (.fork (.tip 183)
    (.tip 2253)) (.tip 1233)) (.fork (.tip 726) (.tip 1677))) (.fork (.fork (.fork (.tip 435) (.tip
    2541)) (.tip 307)) (.fork (.tip 963) (.tip 1929))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 4) (.tip 1947)) (.tip 455)) (.fork (.fork (.tip 106) (.tip
    2556)) (.tip 1464))) (.fork (.fork (.fork (.tip 198) (.tip 2271)) (.tip 1248)) (.fork (.tip 212)
    (.tip 1692)))) (.fork (.fork (.fork (.fork (.tip 84) (.tip 2118)) (.tip 1092)) (.fork (.fork
    (.tip 579) (.tip 2691)) (.tip 1563))) (.fork (.fork (.fork (.tip 303) (.tip 2421)) (.tip 358))
    (.fork (.tip 511) (.tip 1806))))) (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip 2037))
    (.tip 1029)) (.fork (.fork (.tip 525) (.tip 97)) (.tip 280))) (.fork (.fork (.fork (.tip 416)
    (.tip 2343)) (.tip 1314)) (.fork (.tip 804) (.tip 541)))) (.fork (.fork (.fork (.fork (.tip 593)
    (.tip 2190)) (.tip 1164)) (.fork (.fork (.tip 431) (.tip 2781)) (.tip 284))) (.fork (.fork
    (.fork (.tip 296) (.tip 130)) (.tip 85)) (.fork (.tip 82) (.tip 1857)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 16) (.tip 1992)) (.tip 611)) (.fork (.fork (.tip 480) (.tip 235))
    (.tip 1491))) (.fork (.fork (.fork (.tip 225) (.tip 2310)) (.tip 1296)) (.fork (.tip 783) (.tip
    1725)))) (.fork (.fork (.fork (.fork (.tip 102) (.tip 2148)) (.tip 1122)) (.fork (.fork (.tip
    602) (.tip 2733)) (.tip 1593))) (.fork (.fork (.fork (.tip 520) (.tip 2463)) (.tip 1377)) (.fork
    (.tip 876) (.tip 1833))))) (.fork (.fork (.fork (.fork (.fork (.tip 413) (.tip 2079)) (.tip
    1059)) (.fork (.fork (.tip 248) (.tip 2646)) (.tip 1536))) (.fork (.fork (.fork (.tip 247) (.tip
    2382)) (.tip 421)) (.fork (.tip 217) (.tip 1767)))) (.fork (.fork (.fork (.fork (.tip 211) (.tip
    2229)) (.tip 1212)) (.fork (.fork (.tip 696) (.tip 2817)) (.tip 1650))) (.fork (.fork (.fork
    (.tip 420) (.tip 88)) (.tip 158)) (.fork (.tip 572) (.tip 1899))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 12) (.tip 1968)) (.tip 662)) (.fork (.fork (.tip 465) (.tip
    2574)) (.tip 274))) (.fork (.fork (.fork (.tip 213) (.tip 2292)) (.tip 1272)) (.fork (.tip 759)
    (.tip 1707)))) (.fork (.fork (.fork (.fork (.tip 622) (.tip 2130)) (.tip 1107)) (.fork (.fork
    (.tip 603) (.tip 2715)) (.tip 1578))) (.fork (.fork (.fork (.tip 452) (.tip 2445)) (.tip 185))
    (.fork (.tip 852) (.tip 1821))))) (.fork (.fork (.fork (.fork (.fork (.tip 142) (.tip 2055))
    (.tip 1044)) (.fork (.fork (.tip 543) (.tip 2622)) (.tip 1524))) (.fork (.fork (.fork (.tip 252)
    (.tip 2367)) (.tip 1329)) (.fork (.tip 37) (.tip 584)))) (.fork (.fork (.fork (.fork (.tip 147)
    (.tip 2211)) (.tip 1188)) (.fork (.fork (.tip 317) (.tip 2802)) (.tip 1629))) (.fork (.fork
    (.fork (.tip 399) (.tip 469)) (.tip 1416)) (.fork (.tip 481) (.tip 1875)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 11) (.tip 2013)) (.tip 308)) (.fork (.fork (.tip 501) (.tip
    409)) (.tip 439))) (.fork (.fork (.fork (.tip 234) (.tip 2322)) (.tip 1305)) (.fork (.tip 14)
    (.tip 607)))) (.fork (.fork (.fork (.fork (.tip 557) (.tip 2169)) (.tip 1143)) (.fork (.fork
    (.tip 639) (.tip 2757)) (.tip 190))) (.fork (.fork (.fork (.tip 360) (.tip 562)) (.tip 1392))
    (.fork (.tip 900) (.tip 1845))))) (.fork (.fork (.fork (.fork (.fork (.tip 75) (.tip 2100))
    (.tip 161)) (.fork (.fork (.tip 604) (.tip 2667)) (.tip 1548))) (.fork (.fork (.fork (.tip 631)
    (.tip 2400)) (.tip 526)) (.fork (.tip 154) (.tip 1782)))) (.fork (.fork (.fork (.fork (.tip 479)
    (.tip 2247)) (.tip 1227)) (.fork (.tip 720) (.tip 1674))) (.fork (.fork (.fork (.tip 565) (.tip
    649)) (.tip 364)) (.fork (.tip 960) (.tip 1923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 6) (.tip 1959)) (.tip 984)) (.fork (.fork (.tip 456) (.tip 2565)) (.tip
    535))) (.fork (.fork (.fork (.tip 148) (.tip 2283)) (.tip 1260)) (.fork (.tip 119) (.tip
    1701)))) (.fork (.fork (.fork (.fork (.tip 104) (.tip 2124)) (.tip 1098)) (.fork (.fork (.tip
    591) (.tip 2703)) (.tip 1569))) (.fork (.fork (.fork (.tip 315) (.tip 2433)) (.tip 290)) (.fork
    (.tip 116) (.tip 293))))) (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip 2043)) (.tip 1038))
    (.fork (.fork (.tip 537) (.tip 2613)) (.tip 677))) (.fork (.fork (.fork (.tip 433) (.tip 2355))
    (.tip 380)) (.fork (.tip 110) (.tip 311)))) (.fork (.fork (.fork (.fork (.tip 138) (.tip 2202))
    (.tip 1176)) (.fork (.fork (.tip 242) (.tip 2793)) (.tip 1623))) (.fork (.fork (.fork (.tip 387)
    (.tip 2502)) (.tip 356)) (.fork (.tip 921) (.tip 1863)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 30) (.tip 2001)) (.tip 295)) (.fork (.fork (.tip 489) (.tip 2589)) (.tip 509)))
    (.fork (.fork (.fork (.tip 523) (.tip 2316)) (.tip 22)) (.fork (.tip 626) (.tip 1734)))) (.fork
    (.fork (.fork (.fork (.tip 111) (.tip 2157)) (.tip 1131)) (.fork (.fork (.tip 679) (.tip 2745))
    (.tip 1599))) (.fork (.fork (.fork (.tip 351) (.tip 2475)) (.tip 460)) (.fork (.tip 888) (.tip
    551))))) (.fork (.fork (.fork (.fork (.fork (.tip 66) (.tip 2088)) (.tip 1071)) (.fork (.fork
    (.tip 555) (.tip 2655)) (.tip 632))) (.fork (.fork (.fork (.tip 601) (.tip 2391)) (.tip 1341))
    (.fork (.tip 825) (.tip 172)))) (.fork (.fork (.fork (.fork (.tip 168) (.tip 2238)) (.tip 181))
    (.fork (.fork (.tip 708) (.tip 2829)) (.tip 1662))) (.fork (.fork (.fork (.tip 278) (.tip 620))
    (.tip 1437)) (.fork (.tip 951) (.tip 1911))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 21) (.tip 1980)) (.tip 457)) (.fork (.fork (.tip 518) (.tip 2580)) (.tip 623)))
    (.fork (.fork (.fork (.tip 319) (.tip 2301)) (.tip 1284)) (.fork (.tip 771) (.tip 1719))))
    (.fork (.fork (.fork (.fork (.tip 373) (.tip 2136)) (.tip 1113)) (.fork (.fork (.tip 612) (.tip
    2721)) (.tip 1587))) (.fork (.fork (.fork (.tip 650) (.tip 2454)) (.tip 328)) (.fork (.tip 864)
    (.tip 512))))) (.fork (.fork (.fork (.fork (.fork (.tip 57) (.tip 2067)) (.tip 1053)) (.fork
    (.fork (.tip 451) (.tip 2634)) (.tip 425))) (.fork (.fork (.fork (.tip 258) (.tip 2376)) (.tip
    1332)) (.fork (.tip 816) (.tip 400)))) (.fork (.fork (.fork (.fork (.tip 153) (.tip 2220)) (.tip
    1200)) (.fork (.fork (.tip 665) (.tip 2808)) (.tip 1638))) (.fork (.fork (.fork (.tip 411) (.tip
    2514)) (.tip 385)) (.fork (.tip 299) (.tip 1887)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 139) (.tip 2025)) (.tip 553)) (.fork (.fork (.tip 513) (.tip 2601)) (.tip 527))) (.fork
    (.fork (.fork (.tip 286) (.tip 2334)) (.tip 43)) (.fork (.tip 70) (.tip 1740)))) (.fork (.fork
    (.fork (.fork (.tip 670) (.tip 2181)) (.tip 1152)) (.fork (.fork (.tip 651) (.tip 2769)) (.tip
    1608))) (.fork (.fork (.fork (.tip 369) (.tip 2490)) (.tip 361)) (.fork (.tip 912) (.tip
    287))))) (.fork (.fork (.fork (.fork (.fork (.tip 31) (.tip 2112)) (.tip 1086)) (.fork (.fork
    (.tip 567) (.tip 2679)) (.tip 1554))) (.fork (.fork (.fork (.tip 294) (.tip 2409)) (.tip 272))
    (.fork (.tip 834) (.tip 1794)))) (.fork (.fork (.fork (.fork (.tip 35) (.tip 2259)) (.tip 1236))
    (.fork (.tip 732) (.tip 1683))) (.fork (.fork (.fork (.tip 438) (.tip 2547)) (.tip 1455)) (.fork
    (.tip 969) (.tip 1935))))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3262558335d2154650e4eb536c0a90])) (.tip
    ([0x3262558355d2153050e4eb33718a90]))) (.tip ([0x3262558355d2153950c0eb33718a90]))) (.fork (.tip
    ([0x3262558355d2153950ccec636c0a90])) (.tip ([0x3262558305ce55355120ec636cca90])))) (.fork
    (.fork (.fork (.tip ([0x3262558485ce55355118eb336c0a90])) (.tip
    ([0x3262558305ce554850ccec636d4a90]))) (.tip ([0x3262558465cd55395120eb336c0a90]))) (.fork (.tip
    ([0x3262558305d215335118eb936d4a90])) (.tip ([0x3262558305ce55355118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558465ce55355120eb336c0a90])) (.tip
    ([0x3262558355cc15395120ec636cca90]))) (.tip ([0x3262558355d2154650e4eb336c0a90]))) (.fork (.tip
    ([0x3262558305ce55355118eb33720a90])) (.tip ([0x3262558305d215335118eb936d4a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558305cd55395120eb33718a90])) (.tip
    ([0x3262558355cc153950ccec63720a90]))) (.tip ([0x3262558395d2153550c0ec636cca90]))) (.fork (.tip
    ([0x3262558355d215395118eb336c0a90])) (.tip ([0x3262558305d2153950d4ec636cca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3262558355d215395118eb336c0a90])) (.tip
    ([0x3262558305d2153550ccec636e4a90]))) (.tip ([0x3262558305d195395120eb336d4a90]))) (.fork (.tip
    ([0x3262558355d215395118eb336c0a90])) (.tip ([0x3262558335d2153950d4ec636c0a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558395cc15355118ec836cca90])) (.tip
    ([0x3262558305ce55355120ec636cca90]))) (.tip ([0x3262558355d215395118eb336c0a90]))) (.fork (.tip
    ([0x3262558335d195355120eb936c0a90])) (.tip ([0x3262558305d215395118eb536cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558305ce554850d4eb33718a90])) (.tip
    ([0x3262558395ccd5355120ec636c0a90]))) (.tip ([0x3262558335ce55355120ec636c0a90]))) (.fork (.tip
    ([0x3262558355cc15395120eb33718a90])) (.tip ([0x3262558305d215355118eb936cca90])))) (.fork
    (.fork (.tip ([0x3262558305ce55485118eb336d4a90])) (.tip ([0x3262558465ce55355120eb336c0a90])))
    (.fork (.tip ([0x3262558355ce554850c0ec636cca90])) (.tip
    ([0x3262558355d2153050e4ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262558335ce55485118eb536c0a90])) (.tip ([0x3262558305d2153950d4ec636cca90]))) (.tip
    ([0x3262558355d195395120eb036cca90]))) (.fork (.tip ([0x3262558355d215395118eb036cca90])) (.tip
    ([0x3262558355ce55485118eb036cca90])))) (.fork (.fork (.fork (.tip
    ([0x3262558355d215395118eb036cca90])) (.tip ([0x3262558305d195355120eb936cca90]))) (.tip
    ([0x3262558305d195395120eb536cca90]))) (.fork (.tip ([0x3262558305d215395118eb536cca90])) (.tip
    ([0x3262558355cc15395118ec836cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558355d2154650e4eb336c0a90])) (.tip ([0x3262558305ce554850ccec636d4a90]))) (.tip
    ([0x3262558355d215395118eb336c0a90]))) (.fork (.tip ([0x3262558305cd55395120eb33718a90])) (.tip
    ([0x3262558355ce55485118eb336c0a90])))) (.fork (.fork (.fork (.tip
    ([0x3262558355ce554850c0eb33718a90])) (.tip ([0x3262558355ce553050ccec63720a90]))) (.tip
    ([0x3262558485cd553950c0ec636cca90]))) (.fork (.tip ([0x3262558355d195395120eb336c0a90])) (.tip
    ([0x3262558305ce55355120ec636cca90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262558335d2153950d4ec636c0a90])) (.tip ([0x3262558355ce55305120ec636cca90]))) (.tip
    ([0x3262558305cd55395120eb33718a90]))) (.fork (.tip ([0x3262558305d2153950d4eb33718a90])) (.tip
    ([0x3262558485cd553950c0ec636cca90])))) (.fork (.fork (.fork (.tip
    ([0x3262558305d2153950d4eb33718a90])) (.tip ([0x3262558305ce55355120ec636cca90]))) (.tip
    ([0x3262558355d215395118eb336c0a90]))) (.fork (.tip ([0x3262558305ccd5395120ec636d4a90])) (.tip
    ([0x3262558305cd55395120eb33718a90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558355ccd5395120ec636c0a90])) (.tip ([0x3262558395d2153550ccec636c0a90]))) (.tip
    ([0x3262558465ce554850d4eb036cca90]))) (.fork (.tip ([0x3262558335ce55355118ec836c0a90])) (.tip
    ([0x3262558355d215305118eb336e4a90])))) (.fork (.fork (.tip
    ([0x3262558305ce55465120eb536cca90])) (.tip ([0x3262558355ce55305120eb33718a90]))) (.fork (.tip
    ([0x3262558395d215355118eb336c0a90])) (.tip ([0x3262558305d215355118eb936cca90])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3262558465d2153550e4eb036cca90])) (.tip
    ([0x3262558355cc15395118eb33720a90]))) (.tip ([0x3262558355cc15395120eb33718a90]))) (.fork (.tip
    ([0x3262558395d2153550ccec636c0a90])) (.tip ([0x3262558305ce55355120ec636cca90])))) (.fork
    (.fork (.fork (.tip ([0x3262558305ccd5355118ec836e4a90])) (.tip
    ([0x3262558305cd55395120ec636cca90]))) (.tip ([0x3262558485ce553550c0ec636cca90]))) (.fork (.tip
    ([0x3262558355d215395118eb036cca90])) (.tip ([0x3262558355ce55305118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558485ce553550c0eb33718a90])) (.tip
    ([0x3262558355d2153950ccec636c0a90]))) (.tip ([0x3262558465cd55395120eb336c0a90]))) (.fork (.tip
    ([0x3262558305cd55395120ec636cca90])) (.tip ([0x3262558355d215395118eb336c0a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558355ce554850c0eb33718a90])) (.tip
    ([0x3262558395cc153550ccec63720a90]))) (.tip ([0x3262558355ce554850c0ec636cca90]))) (.fork (.tip
    ([0x3262558485ce55355118eb336c0a90])) (.tip ([0x3262558355cc15395120ec636cca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3262558355d195395120eb036cca90])) (.tip
    ([0x3262558355d2153050ccec636e4a90]))) (.tip ([0x3262558305d195395120eb336d4a90]))) (.fork (.tip
    ([0x3262558305ce55485118eb536cca90])) (.tip ([0x3262558355ce55335120ec636c0a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558395cc15355120ec636cca90])) (.tip
    ([0x3262558305ccd5395120ec636d4a90]))) (.tip ([0x3262558485ce55355118eb336c0a90]))) (.fork (.tip
    ([0x3262558355d195395120eb036cca90])) (.tip ([0x3262558305cd55395118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558305d2153950d4eb33718a90])) (.tip
    ([0x3262558355ccd5395120ec636c0a90]))) (.tip ([0x3262558485ce553550ccec636c0a90]))) (.fork (.tip
    ([0x3262558335ce55355120ec636c0a90])) (.tip ([0x3262558355cc15395118ec836cca90])))) (.fork
    (.fork (.tip ([0x3262558305cd55395118eb33720a90])) (.tip ([0x3262558305d2153950d4eb33718a90])))
    (.fork (.tip ([0x3262558355d2153950c0ec636cca90])) (.tip
    ([0x3262558305ce55355120ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262558355ce55485118eb336c0a90])) (.tip ([0x3262558305d195355120eb336e4a90]))) (.tip
    ([0x3262558305ce55355120ec636cca90]))) (.fork (.tip ([0x3262558305d2153950d4eb33718a90])) (.tip
    ([0x3262558335d2153550e4ec636c0a90])))) (.fork (.fork (.fork (.tip
    ([0x3262558305ce55485118eb536cca90])) (.tip ([0x3262558305cd55395120eb33718a90]))) (.tip
    ([0x3262558465ce55355120eb036cca90]))) (.fork (.tip ([0x3262558485ce553550c0ec636cca90])) (.tip
    ([0x3262558305d2153550e4ec636cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558465cd55395120eb336c0a90])) (.tip ([0x3262558305ce554850ccec636d4a90]))) (.tip
    ([0x3262558485cd55395118eb336c0a90]))) (.fork (.tip ([0x3262558355ce55305120eb33718a90])) (.tip
    ([0x3262558485ce55355118eb036cca90])))) (.fork (.fork (.tip
    ([0x3262558305ccd5395118ec836d4a90])) (.tip ([0x3262558485cd553950c0eb33718a90]))) (.fork (.tip
    ([0x3262558395d195355120eb336c0a90])) (.tip ([0x3262558355cc15395118eb33720a90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3262558355d215395118eb336c0a90])) (.tip
    ([0x3262558305ce55355120ec636cca90]))) (.tip ([0x3262558355cc15395120eb33718a90]))) (.fork (.tip
    ([0x3262558305cd55395120eb33718a90])) (.tip ([0x3262558355ce554850c0ec636cca90])))) (.fork
    (.fork (.fork (.tip ([0x3262558305ce554850d4eb33718a90])) (.tip
    ([0x3262558305ce553550ccec63720a90]))) (.tip ([0x3262558395d195355120eb336c0a90]))) (.fork (.tip
    ([0x3262558355d215395118eb036cca90])) (.tip ([0x3262558355ce55305120eb33718a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558305d215395118eb336d4a90])) (.tip
    ([0x3262558355d2153950ccec636c0a90]))) (.tip ([0x3262558485ce55355118eb036cca90]))) (.fork (.tip
    ([0x3262558355ce55335120ec636c0a90])) (.tip ([0x3262558355cc15395118eb33720a90])))) (.fork
    (.fork (.tip ([0x3262558305d215395118eb536cca90])) (.tip ([0x3262558355d2153050e4ec636cca90])))
    (.fork (.tip ([0x3262558305d215395118eb336d4a90])) (.tip
    ([0x3262558355ce55305118ec836cca90]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3262558465ce554850d4eb036cca90])) (.tip ([0x3262558355d215305118eb336e4a90])))
    (.tip ([0x3262558355d2153950c0eb33718a90]))) (.fork (.tip ([0x3262558355ce554850ccec636c0a90]))
    (.tip ([0x3262558305ce55355120ec636cca90])))) (.fork (.fork (.fork (.tip
    ([0x3262558305ccd5395118ec836d4a90])) (.tip ([0x3262558305ce55355120ec636cca90]))) (.tip
    ([0x3262558355ce55465120eb336c0a90]))) (.fork (.tip ([0x3262558305ce55335118ec836d4a90])) (.tip
    ([0x3262558395cc15355118eb33720a90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558305ce55465120eb336d4a90])) (.tip ([0x3262558395cc15355120ec636cca90]))) (.tip
    ([0x3262558305ce55355120eb33718a90]))) (.fork (.tip ([0x3262558305ce55355118eb33720a90])) (.tip
    ([0x3262558355ce55335118ec836c0a90])))) (.fork (.fork (.fork (.tip
    ([0x3262558355cc15395120eb33718a90])) (.tip ([0x3262558305ce553550ccec63720a90]))) (.tip
    ([0x3262558305d2153950d4ec636cca90]))) (.fork (.tip ([0x3262558355d215395118eb336c0a90])) (.tip
    ([0x3262558305ce554850d4ec636cca90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262558395d195355120eb336c0a90])) (.tip ([0x3262558305cd55395120ec636cca90]))) (.tip
    ([0x3262558355d195305120eb336e4a90]))) (.fork (.tip ([0x3262558355d215305118eb336e4a90])) (.tip
    ([0x3262558335ce55355120ec636c0a90])))) (.fork (.fork (.fork (.tip
    ([0x3262558395d2153550c0ec636cca90])) (.tip ([0x3262558305ccd5355120ec636e4a90]))) (.tip
    ([0x3262558355ce55485118eb336c0a90]))) (.fork (.tip ([0x3262558355ce55335120ec636c0a90])) (.tip
    ([0x3262558355d215305118eb936cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558485cd553950c0eb33718a90])) (.tip ([0x3262558395ccd5355120ec636c0a90]))) (.tip
    ([0x3262558335d2153950d4ec636c0a90]))) (.fork (.tip ([0x3262558395cc153550ccec63720a90])) (.tip
    ([0x3262558305ce55355118ec836cca90])))) (.fork (.fork (.tip
    ([0x3262558355cc15395118eb33720a90])) (.tip ([0x3262558305ce55465120eb336d4a90]))) (.fork (.tip
    ([0x3262558485ce553550c0ec636cca90])) (.tip ([0x3262558355ce55305120ec636cca90]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3262558355d2154650e4eb336c0a90])) (.tip
    ([0x3262558305cd55395120ec636cca90]))) (.tip ([0x3262558355d195305120eb936cca90]))) (.fork (.tip
    ([0x3262558305d2153950d4ec636cca90])) (.tip ([0x3262558355ce55485118eb036cca90])))) (.fork
    (.fork (.fork (.tip ([0x3262558395d215355118eb036cca90])) (.tip
    ([0x3262558305ce55355120eb33718a90]))) (.tip ([0x3262558355ce55465120eb036cca90]))) (.fork (.tip
    ([0x3262558355d2153950c0ec636cca90])) (.tip ([0x3262558355ccd5305118ec836e4a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558465d2153950d4eb336c0a90])) (.tip
    ([0x3262558485ce553550ccec636c0a90]))) (.tip ([0x3262558305ce55355118eb33720a90]))) (.fork (.tip
    ([0x3262558355cc15395118eb33720a90])) (.tip ([0x3262558355ce55485118eb036cca90])))) (.fork
    (.fork (.tip ([0x3262558355ccd5395118ec836c0a90])) (.tip ([0x3262558485ce553550c0eb33718a90])))
    (.fork (.tip ([0x3262558355d195395120eb336c0a90])) (.tip
    ([0x3262558305ce55355118eb33720a90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262558465d2153950d4eb336c0a90])) (.tip ([0x3262558305d195355120eb936cca90]))) (.tip
    ([0x3262558305d195395120eb336d4a90]))) (.fork (.tip ([0x3262558355ce55305120eb33718a90])) (.tip
    ([0x3262558305d2153950d4ec636cca90])))) (.fork (.fork (.fork (.tip
    ([0x3262558305ce55355120eb33718a90])) (.tip ([0x3262558305cd55395120ec636cca90]))) (.tip
    ([0x3262558305ce55355118eb33720a90]))) (.fork (.tip ([0x3262558305ce55465120eb536cca90])) (.tip
    ([0x3262558355cc15395120eb33718a90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558395ccd5355120ec636c0a90])) (.tip ([0x3262558305d2153950ccec636d4a90]))) (.tip
    ([0x3262558465cd55395120eb036cca90]))) (.fork (.tip ([0x3262558355d2153350e4ec636c0a90])) (.tip
    ([0x3262558355ce55305118eb33720a90])))) (.fork (.fork (.tip
    ([0x3262558355d2153050e4ec636cca90])) (.tip ([0x3262558305ce55355118eb33720a90]))) (.fork (.tip
    ([0x3262558355d215395118eb336c0a90])) (.tip ([0x3262558305ce55355118ec836cca90])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3262558305d2154650e4eb536cca90])) (.tip
    ([0x3262558305d2153550e4ec636cca90]))) (.tip ([0x3262558305d195335120eb936d4a90]))) (.fork (.tip
    ([0x3262558355d2154650e4eb036cca90])) (.tip ([0x3262558355ce55465120eb036cca90])))) (.fork
    (.fork (.fork (.tip ([0x3262558355ce554850c0ec636cca90])) (.tip
    ([0x3262558305cd55395120ec636cca90]))) (.tip ([0x3262558395d195355120eb036cca90]))) (.fork (.tip
    ([0x3262558395d215355118eb036cca90])) (.tip ([0x3262558355ce55305118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558465ce554850d4eb336c0a90])) (.tip
    ([0x3262558355d2153950ccec636c0a90]))) (.tip ([0x3262558305d195395120eb336d4a90]))) (.fork (.tip
    ([0x3262558305ce55355120eb33718a90])) (.tip ([0x3262558305d215395118eb336d4a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558355d2153950c0eb33718a90])) (.tip
    ([0x3262558355cc153950ccec63720a90]))) (.tip ([0x3262558355ce554850c0ec636cca90]))) (.fork (.tip
    ([0x3262558305ce55485118eb336d4a90])) (.tip ([0x3262558305ce55355120ec636cca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3262558305d195395120eb336d4a90])) (.tip
    ([0x3262558305d2153950ccec636d4a90]))) (.tip ([0x3262558355ce55305120eb33718a90]))) (.fork (.tip
    ([0x3262558355d2153050e4eb33718a90])) (.tip ([0x3262558335cd55395120ec636c0a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558395d2153550c0eb33718a90])) (.tip
    ([0x3262558305ce55335120ec636d4a90]))) (.tip ([0x3262558305cd55395118eb33720a90]))) (.fork (.tip
    ([0x3262558395d195355120eb036cca90])) (.tip ([0x3262558305d215355118eb336e4a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558305d2153950ccec636d4a90])) (.tip
    ([0x3262558355ccd5395120ec636c0a90]))) (.tip ([0x3262558465d2153550e4eb036cca90]))) (.fork (.tip
    ([0x3262558335d215355118eb936c0a90])) (.tip ([0x3262558355ce55305118ec836cca90])))) (.fork
    (.fork (.tip ([0x3262558305cd55395118eb33720a90])) (.tip ([0x3262558305ce554850d4eb33718a90])))
    (.fork (.tip ([0x3262558305d215395118eb336d4a90])) (.tip
    ([0x3262558395cc15355120ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262558305ce55465120eb336d4a90])) (.tip ([0x3262558305d2153550ccec636e4a90]))) (.tip
    ([0x3262558305ce55465120eb336d4a90]))) (.fork (.tip ([0x3262558305cd55395120eb33718a90])) (.tip
    ([0x3262558355d2153350e4ec636c0a90])))) (.fork (.fork (.fork (.tip
    ([0x3262558355cc15395118ec836cca90])) (.tip ([0x3262558305cd55395120ec636cca90]))) (.tip
    ([0x3262558395d215355118eb336c0a90]))) (.fork (.tip ([0x3262558355d215305118eb936cca90])) (.tip
    ([0x3262558305cd55395120ec636cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558485ce553550c0eb33718a90])) (.tip ([0x3262558485ce553550ccec636c0a90]))) (.tip
    ([0x3262558335d2153550e4ec636c0a90]))) (.fork (.tip ([0x3262558305cd55395120eb33718a90])) (.tip
    ([0x3262558395d215355118eb036cca90])))) (.fork (.fork (.tip
    ([0x3262558305d215395118eb336d4a90])) (.tip ([0x3262558335ce55355120ec636c0a90]))) (.fork (.tip
    ([0x3262558355d195395120eb336c0a90])) (.tip ([0x3262558355cc15395118eb33720a90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3262558485cd55395118eb036cca90])) (.tip
    ([0x3262558355ccd5305120ec636e4a90]))) (.tip ([0x3262558305ce55465120eb536cca90]))) (.fork (.tip
    ([0x3262558305d215395118eb336d4a90])) (.tip ([0x3262558355d215335118eb936c0a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558485cd553950c0eb33718a90])) (.tip
    ([0x3262558355ce553050ccec63720a90]))) (.tip ([0x3262558395d215355118eb336c0a90]))) (.fork (.tip
    ([0x3262558395d215355118eb336c0a90])) (.tip ([0x3262558355ce553050ccec63720a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558305ce55485118eb336d4a90])) (.tip
    ([0x3262558355ce554850ccec636c0a90]))) (.tip ([0x3262558465ce55355120eb336c0a90]))) (.fork (.tip
    ([0x3262558335cd55395120ec636c0a90])) (.tip ([0x3262558355ce55305118eb33720a90])))) (.fork
    (.fork (.tip ([0x3262558305d195395120eb536cca90])) (.tip ([0x3262558305d2153950d4ec636cca90])))
    (.fork (.tip ([0x3262558355d215395118eb336c0a90])) (.tip
    ([0x3262558355ce55305120ec636cca90])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3262558335ce55465120eb536c0a90])) (.tip
    ([0x3262558355ce55305120eb33718a90]))) (.tip ([0x3262558485cd553950c0eb33718a90]))) (.fork (.tip
    ([0x3262558395d2153550ccec636c0a90])) (.tip ([0x3262558355ce55305120ec636cca90])))) (.fork
    (.fork (.fork (.tip ([0x3262558355ccd5395118ec836c0a90])) (.tip
    ([0x3262558395cc15355120ec636cca90]))) (.tip ([0x3262558465ce55355120eb336c0a90]))) (.fork (.tip
    ([0x3262558355ce55335118ec836c0a90])) (.tip ([0x3262558395cc15355118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558355ce55465120eb336c0a90])) (.tip
    ([0x3262558305cd55395120ec636cca90]))) (.tip ([0x3262558465ce55355120eb336c0a90]))) (.fork (.tip
    ([0x3262558355ce55305118eb33720a90])) (.tip ([0x3262558355ce55335118ec836c0a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558395cc15355120eb33718a90])) (.tip
    ([0x3262558305cd553950ccec63720a90]))) (.tip ([0x3262558355d2153950c0ec636cca90]))) (.fork (.tip
    ([0x3262558305d215395118eb336d4a90])) (.tip ([0x3262558305ce554850d4ec636cca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3262558355d195395120eb336c0a90])) (.tip
    ([0x3262558305ccd5355120ec636e4a90]))) (.tip ([0x3262558355d195395120eb336c0a90]))) (.fork (.tip
    ([0x3262558305d215355118eb336e4a90])) (.tip ([0x3262558335ce554850d4ec636c0a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558355d2153950c0ec636cca90])) (.tip
    ([0x3262558355ce55305120ec636cca90]))) (.tip ([0x3262558305d215395118eb336d4a90]))) (.fork (.tip
    ([0x3262558355d195335120eb936c0a90])) (.tip ([0x3262558305d215355118eb936cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558485cd553950c0eb33718a90])) (.tip
    ([0x3262558305ccd5355120ec636e4a90]))) (.tip ([0x3262558355ce55335120ec636c0a90]))) (.fork (.tip
    ([0x3262558355cc153950ccec63720a90])) (.tip ([0x3262558355ce55305118ec836cca90])))) (.fork
    (.fork (.tip ([0x3262558395cc15355118eb33720a90])) (.tip ([0x3262558355ce55465120eb336c0a90])))
    (.fork (.tip ([0x3262558485ce553550c0ec636cca90])) (.tip
    ([0x3262558305d2153550e4ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262558335d195395120eb536c0a90])) (.tip ([0x3262558305d2153550e4ec636cca90]))) (.tip
    ([0x3262558305d195355120eb936cca90]))) (.fork (.tip ([0x3262558355ce55485118eb036cca90])) (.tip
    ([0x3262558485ce55355118eb036cca90])))) (.fork (.fork (.fork (.tip
    ([0x3262558305d215395118eb536cca90])) (.tip ([0x3262558305ce55355120ec636cca90]))) (.tip
    ([0x3262558465ce55355120eb036cca90]))) (.fork (.tip ([0x3262558395d2153550c0ec636cca90])) (.tip
    ([0x3262558355ccd5305118ec836e4a90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558305d2154650e4eb336d4a90])) (.tip ([0x3262558485ce553550ccec636c0a90]))) (.tip
    ([0x3262558485ce55355118eb336c0a90]))) (.fork (.tip ([0x3262558305cd55395118eb33720a90])) (.tip
    ([0x3262558305ce55485118eb336d4a90])))) (.fork (.fork (.fork (.tip
    ([0x3262558355cc15395120eb33718a90])) (.tip ([0x3262558305ce553550ccec63720a90]))) (.tip
    ([0x3262558485cd553950c0ec636cca90]))) (.fork (.tip ([0x3262558305d195395120eb336d4a90])) (.tip
    ([0x3262558305d215355118eb336e4a90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262558335ce554850d4ec636c0a90])) (.tip ([0x3262558355d195305120eb936cca90]))) (.tip
    ([0x3262558305d195395120eb336d4a90]))) (.fork (.tip ([0x3262558305ce55355120eb33718a90])) (.tip
    ([0x3262558355d2153950c0ec636cca90])))) (.fork (.fork (.fork (.tip
    ([0x3262558485ce553550c0eb33718a90])) (.tip ([0x3262558355ce55305120ec636cca90]))) (.tip
    ([0x3262558485ce55355118eb336c0a90]))) (.fork (.tip ([0x3262558355ce55465120eb036cca90])) (.tip
    ([0x3262558305cd55395120eb33718a90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558305ccd5395120ec636d4a90])) (.tip ([0x3262558355d2153950ccec636c0a90]))) (.tip
    ([0x3262558465ce55355120eb036cca90]))) (.fork (.tip ([0x3262558335cd55395118ec836c0a90])) (.tip
    ([0x3262558305d215355118eb336e4a90])))) (.fork (.fork (.tip
    ([0x3262558305d2153550e4ec636cca90])) (.tip ([0x3262558305ce55355120eb33718a90]))) (.fork (.tip
    ([0x3262558305d215355118eb336e4a90])) (.tip ([0x3262558355ce55305118ec836cca90])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3262558355d2154650e4eb036cca90])) (.tip
    ([0x3262558305d195355120eb936cca90]))) (.tip ([0x3262558305d195335120eb936d4a90]))) (.fork (.tip
    ([0x3262558355ccd5395120ec636c0a90])) (.tip ([0x3262558465ce55355120eb036cca90])))) (.fork
    (.fork (.fork (.tip ([0x3262558355d2153950c0ec636cca90])) (.tip
    ([0x3262558355cc15395120ec636cca90]))) (.tip ([0x3262558485cd553950c0ec636cca90]))) (.fork (.tip
    ([0x3262558305d215395118eb536cca90])) (.tip ([0x3262558305ce55355118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558465d2153950d4eb336c0a90])) (.tip
    ([0x3262558305d2153950ccec636d4a90]))) (.tip ([0x3262558355d195395120eb336c0a90]))) (.fork (.tip
    ([0x3262558305ce55355120eb33718a90])) (.tip ([0x3262558355d215395118eb336c0a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558395d2153550c0eb33718a90])) (.tip
    ([0x3262558355cc153950ccec63720a90]))) (.tip ([0x3262558485ce553550c0ec636cca90]))) (.fork (.tip
    ([0x3262558355ce55485118eb336c0a90])) (.tip ([0x3262558305cd55395120ec636cca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3262558305d215395118eb336d4a90])) (.tip
    ([0x3262558305d2153550ccec636e4a90]))) (.tip ([0x3262558305d195395120eb336d4a90]))) (.fork (.tip
    ([0x3262558305d2153550e4eb33718a90])) (.tip ([0x3262558305ce55335120ec636d4a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558305ce55355120ec636cca90])) (.tip
    ([0x3262558305ccd5395120ec636d4a90]))) (.tip ([0x3262558485cd55395118eb336c0a90]))) (.fork (.tip
    ([0x3262558305d195395120eb536cca90])) (.tip ([0x3262558305d2153550e4eb33718a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558355d2153950ccec636c0a90])) (.tip
    ([0x3262558305ccd5395120ec636d4a90]))) (.tip ([0x3262558485cd553950ccec636c0a90]))) (.fork (.tip
    ([0x3262558335cd55395120ec636c0a90])) (.tip ([0x3262558305cd55395118ec836cca90])))) (.fork
    (.fork (.tip ([0x3262558355cc15395118eb33720a90])) (.tip ([0x3262558305d2153950d4eb33718a90])))
    (.fork (.tip ([0x3262558355d215395118eb336c0a90])) (.tip
    ([0x3262558355cc15395120ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262558305d2154650e4eb336d4a90])) (.tip ([0x3262558355d195305120eb336e4a90]))) (.tip
    ([0x3262558305d195395120eb336d4a90]))) (.fork (.tip ([0x3262558305ce554850d4eb33718a90])) (.tip
    ([0x3262558335d2153550e4ec636c0a90])))) (.fork (.fork (.fork (.tip
    ([0x3262558355ce55485118eb036cca90])) (.tip ([0x3262558305d195355120eb336e4a90]))) (.tip
    ([0x3262558465cd55395120eb036cca90]))) (.fork (.tip ([0x3262558305d215355118eb936cca90])) (.tip
    ([0x3262558305ce55355120ec636cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558485cd55395118eb336c0a90])) (.tip ([0x3262558485cd553950ccec636c0a90]))) (.tip
    ([0x3262558305cd55395118eb33720a90]))) (.fork (.tip ([0x3262558305cd55395120eb33718a90])) (.tip
    ([0x3262558355d215395118eb036cca90])))) (.fork (.fork (.tip
    ([0x3262558355d215395118eb336c0a90])) (.tip ([0x3262558395cc15355120eb33718a90]))) (.fork (.tip
    ([0x3262558305d195355120eb336e4a90])) (.tip ([0x3262558305cd55395118eb33720a90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3262558355d215395118eb036cca90])) (.tip
    ([0x3262558355d2153050ccec636e4a90]))) (.tip ([0x3262558305d195395120eb536cca90]))) (.fork (.tip
    ([0x3262558355cc15395120eb33718a90])) (.tip ([0x3262558305ce554850d4ec636cca90])))) (.fork
    (.fork (.fork (.tip ([0x3262558355d2153950c0eb33718a90])) (.tip
    ([0x3262558305ce553550ccec63720a90]))) (.tip ([0x3262558305d195355120eb336e4a90]))) (.fork (.tip
    ([0x3262558305d215395118eb536cca90])) (.tip ([0x3262558305ce553550ccec63720a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558355ce55485118eb336c0a90])) (.tip
    ([0x3262558305d2153950ccec636d4a90]))) (.tip ([0x3262558465d2153550e4eb336c0a90]))) (.fork (.tip
    ([0x3262558305ce55335120ec636d4a90])) (.tip ([0x3262558305cd55395118eb33720a90])))) (.fork
    (.fork (.tip ([0x3262558305ce55485118eb536cca90])) (.tip ([0x3262558305d2153550e4ec636cca90])))
    (.fork (.tip ([0x3262558355d215395118eb336c0a90])) (.tip
    ([0x3262558355d2153950c0ec636cca90]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3262558465d2153950d4eb036cca90])) (.tip ([0x3262558355ce55305118eb33720a90])))
    (.tip ([0x3262558305d2153950d4eb33718a90]))) (.fork (.tip ([0x3262558355d2153950ccec636c0a90]))
    (.tip ([0x3262558305cd55395120ec636cca90])))) (.fork (.fork (.fork (.tip
    ([0x3262558395ccd5355118ec836c0a90])) (.tip ([0x3262558355cc15395120ec636cca90]))) (.tip
    ([0x3262558305ce55465120eb336d4a90]))) (.fork (.tip ([0x3262558335ce55355118ec836c0a90])) (.tip
    ([0x3262558305ce55355118ec836cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558465cd55395120eb336c0a90])) (.tip ([0x3262558395d2153550ccec636c0a90]))) (.tip
    ([0x3262558355ce55465120eb336c0a90]))) (.fork (.tip ([0x3262558305cd55395118eb33720a90])) (.tip
    ([0x3262558305ce55335118ec836d4a90])))) (.fork (.fork (.fork (.tip
    ([0x3262558355d2153950c0eb33718a90])) (.tip ([0x3262558355ce553050ccec63720a90]))) (.tip
    ([0x3262558355d2153950c0ec636cca90]))) (.fork (.tip ([0x3262558305d215395118eb336d4a90])) (.tip
    ([0x3262558305cd55395120ec636cca90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262558355d2153950ccec636c0a90])) (.tip ([0x3262558305d2153550ccec636e4a90]))) (.tip
    ([0x3262558305ce55465120eb336d4a90]))) (.fork (.tip ([0x3262558305d2153950d4ec636cca90])) (.tip
    ([0x3262558335ce55355120ec636c0a90])))) (.fork (.fork (.fork (.tip
    ([0x3262558355cc15395120ec636cca90])) (.tip ([0x3262558355ccd5305120ec636e4a90]))) (.tip
    ([0x3262558305ce55485118eb336d4a90]))) (.fork (.tip ([0x3262558305ce55335120ec636d4a90])) (.tip
    ([0x3262558305ce55355118ec836cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558355d2153950c0eb33718a90])) (.tip ([0x3262558305ccd5355120ec636e4a90]))) (.tip
    ([0x3262558395d2153550ccec636c0a90]))) (.fork (.tip ([0x3262558335d2153550e4ec636c0a90])) (.tip
    ([0x3262558355cc15395118ec836cca90])))) (.fork (.fork (.tip
    ([0x3262558355cc15395118eb33720a90])) (.tip ([0x3262558305d2153550e4eb33718a90]))) (.fork (.tip
    ([0x3262558305ce55355120ec636cca90])) (.tip ([0x3262558305ce55355120ec636cca90]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3262558355ce55465120eb336c0a90])) (.tip
    ([0x3262558305ce55355120ec636cca90]))) (.tip ([0x3262558305ce55355120ec636cca90]))) (.fork (.tip
    ([0x3262558305ce554850d4ec636cca90])) (.tip ([0x3262558485cd55395118eb036cca90])))) (.fork
    (.fork (.fork (.tip ([0x3262558355ce55485118eb036cca90])) (.tip
    ([0x3262558305cd55395120eb33718a90]))) (.tip ([0x3262558305ce55465120eb536cca90]))) (.fork (.tip
    ([0x3262558305d2153950d4ec636cca90])) (.tip ([0x3262558305ccd5355118ec836e4a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558465d2153950d4eb336c0a90])) (.tip
    ([0x3262558355ce554850ccec636c0a90]))) (.tip ([0x3262558355ce55485118eb336c0a90]))) (.fork (.tip
    ([0x3262558305ce55355120eb33718a90])) (.tip ([0x3262558305ce55485118eb536cca90])))) (.fork
    (.fork (.tip ([0x3262558355ccd5395118ec836c0a90])) (.tip ([0x3262558485cd553950c0eb33718a90])))
    (.fork (.tip ([0x3262558305d195395120eb336d4a90])) (.tip
    ([0x3262558355ce55305118eb33720a90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262558465ce554850d4eb336c0a90])) (.tip ([0x3262558355ce55305120ec636cca90]))) (.tip
    ([0x3262558305cd55395120eb33718a90]))) (.fork (.tip ([0x3262558305ce55355120eb33718a90])) (.tip
    ([0x3262558485ce553550c0ec636cca90])))) (.fork (.fork (.fork (.tip
    ([0x3262558355ce554850c0eb33718a90])) (.tip ([0x3262558355cc15395120ec636cca90]))) (.tip
    ([0x3262558355ce55485118eb336c0a90]))) (.fork (.tip ([0x3262558355d215395118eb036cca90])) (.tip
    ([0x3262558305ce55355120eb33718a90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558355d215395118eb336c0a90])) (.tip ([0x3262558355d2153950ccec636c0a90]))) (.tip
    ([0x3262558395d215355118eb036cca90]))) (.fork (.tip ([0x3262558305d2153350e4ec636d4a90])) (.tip
    ([0x3262558305ce55355118eb33720a90])))) (.fork (.fork (.tip
    ([0x3262558305d2153550e4ec636cca90])) (.tip ([0x3262558305d2153550e4ec636cca90]))) (.fork (.tip
    ([0x3262558355d215395118eb336c0a90])) (.tip ([0x3262558305ce55355118ec836cca90])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3262558335d215395118eb536c0a90])) (.tip
    ([0x3262558355d2153050e4ec636cca90]))) (.tip ([0x3262558305ce55335120ec636d4a90]))) (.fork (.tip
    ([0x3262558355ce55465120eb036cca90])) (.tip ([0x3262558485ce55355118eb036cca90])))) (.fork
    (.fork (.fork (.tip ([0x3262558395d2153550c0ec636cca90])) (.tip
    ([0x3262558355ce55305120ec636cca90]))) (.tip ([0x3262558355d195395120eb036cca90]))) (.fork (.tip
    ([0x3262558355d215395118eb036cca90])) (.tip ([0x3262558305cd55395118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558465d2153550e4eb336c0a90])) (.tip
    ([0x3262558355ce554850ccec636c0a90]))) (.tip ([0x3262558395d215355118eb336c0a90]))) (.fork (.tip
    ([0x3262558305d2153950d4eb33718a90])) (.tip ([0x3262558355ce55485118eb336c0a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558355d2153950c0eb33718a90])) (.tip
    ([0x3262558305cd553950ccec63720a90]))) (.tip ([0x3262558305ce554850d4ec636cca90]))) (.fork (.tip
    ([0x3262558485cd55395118eb336c0a90])) (.tip ([0x3262558355ce55305120ec636cca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3262558305ce554850ccec636d4a90])) (.tip
    ([0x3262558305ce55355120ec636cca90]))) (.tip ([0x3262558305cd55395120eb33718a90]))) (.fork (.tip
    ([0x3262558305d2153550e4eb33718a90])) (.tip ([0x3262558335ce55355120ec636c0a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558355d2153950c0eb33718a90])) (.tip
    ([0x3262558305ce55335120ec636d4a90]))) (.tip ([0x3262558485cd55395118eb336c0a90]))) (.fork (.tip
    ([0x3262558355ccd5395120ec636c0a90])) (.tip ([0x3262558305ce55355120eb33718a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558355ce554850ccec636c0a90])) (.tip
    ([0x3262558355ce55335120ec636c0a90]))) (.tip ([0x3262558465d2153950d4eb036cca90]))) (.fork (.tip
    ([0x3262558335d215395118eb536c0a90])) (.tip ([0x3262558305ce55355118ec836cca90])))) (.fork
    (.fork (.tip ([0x3262558305d2154650e4eb536cca90])) (.tip ([0x3262558305ce55355120eb33718a90])))
    (.fork (.tip ([0x3262558355d195395120eb336c0a90])) (.tip
    ([0x3262558355d215305118eb936cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262558305ce55485118eb336d4a90])) (.tip ([0x3262558305d2153950ccec636d4a90]))) (.tip
    ([0x3262558305ccd5395120ec636d4a90]))) (.fork (.tip ([0x3262558305d215395118eb336d4a90])) (.tip
    ([0x3262558305d2153350e4ec636d4a90])))) (.fork (.fork (.fork (.tip
    ([0x3262558305cd55395118ec836cca90])) (.tip ([0x3262558355cc15395120ec636cca90]))) (.tip
    ([0x3262558355d215395118eb336c0a90]))) (.fork (.tip ([0x3262558305d215355118eb936cca90])) (.tip
    ([0x3262558305d215355118eb936cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262558355ce554850c0eb33718a90])) (.tip ([0x3262558305ce553550ccec63720a90]))) (.tip
    ([0x3262558355d2153350e4ec636c0a90]))) (.fork (.tip ([0x3262558305cd55395120eb33718a90])) (.tip
    ([0x3262558355d215305118eb936cca90])))) (.fork (.fork (.tip
    ([0x3262558355ce55485118eb336c0a90])) (.tip ([0x3262558335d215355118eb936c0a90]))) (.fork (.tip
    ([0x3262558355ce554850c0ec636cca90])) (.tip ([0x3262558355ce55305118eb33720a90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3262558465d2153950d4eb336c0a90])) (.tip
    ([0x3262558355ce55305120ec636cca90]))) (.tip ([0x3262558465d2153550e4eb336c0a90]))) (.fork (.tip
    ([0x3262558355d215305118eb336e4a90])) (.tip ([0x3262558355d215335118eb936c0a90])))) (.fork
    (.fork (.fork (.tip ([0x3262558355cc15395120eb33718a90])) (.tip
    ([0x3262558305cd553950ccec63720a90]))) (.tip ([0x3262558355d215395118eb336c0a90]))) (.fork (.tip
    ([0x3262558305d215355118eb336e4a90])) (.tip ([0x3262558305cd553950ccec63720a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3262558395d215355118eb336c0a90])) (.tip
    ([0x3262558355ce554850ccec636c0a90]))) (.tip ([0x3262558465cd55395120eb336c0a90]))) (.fork (.tip
    ([0x3262558355d215335118eb936c0a90])) (.tip ([0x3262558305ce55355118eb33720a90])))) (.fork
    (.fork (.tip ([0x3262558355d195395120eb336c0a90])) (.tip ([0x3262558305ce554850d4ec636cca90])))
    (.fork (.tip ([0x3262558305d215395118eb336d4a90])) (.tip
    ([0x3262558305ce55355120ec636cca90]))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98335d2154650e4eb536c0a90])) (.tip
    ([0x1562c98355d2153050e4eb33718a90]))) (.tip ([0x1562c98355d2153950c0eb33718a90]))) (.fork (.tip
    ([0x1562c98355d2153950ccec636c0a90])) (.tip ([0x1562c98305ce55355120ec636cca90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98485ce55355118eb336c0a90])) (.tip
    ([0x1562c98305ce554850ccec636d4a90]))) (.tip ([0x1562c98465cd55395120eb336c0a90]))) (.fork (.tip
    ([0x1562c98305d215335118eb936d4a90])) (.tip ([0x1562c98305ce55355118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98465ce55355120eb336c0a90])) (.tip
    ([0x1562c98355cc15395120ec636cca90]))) (.tip ([0x1562c98355d2154650e4eb336c0a90]))) (.fork (.tip
    ([0x1562c98305ce55355118eb33720a90])) (.tip ([0x1562c98305d215335118eb936d4a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98305cd55395120eb33718a90])) (.tip
    ([0x1562c98355cc153950ccec63720a90]))) (.tip ([0x1562c98395d2153550c0ec636cca90]))) (.fork (.tip
    ([0x1562c98355d215395118eb336c0a90])) (.tip ([0x1562c98305d2153950d4ec636cca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1562c98355d215395118eb336c0a90])) (.tip
    ([0x1562c98305d2153550ccec636e4a90]))) (.tip ([0x1562c98305d195395120eb336d4a90]))) (.fork (.tip
    ([0x1562c98355d215395118eb336c0a90])) (.tip ([0x1562c98335d2153950d4ec636c0a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98395cc15355118ec836cca90])) (.tip
    ([0x1562c98305ce55355120ec636cca90]))) (.tip ([0x1562c98355d215395118eb336c0a90]))) (.fork (.tip
    ([0x1562c98335d195355120eb936c0a90])) (.tip ([0x1562c98305d215395118eb536cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98305ce554850d4eb33718a90])) (.tip
    ([0x1562c98395ccd5355120ec636c0a90]))) (.tip ([0x1562c98335ce55355120ec636c0a90]))) (.fork (.tip
    ([0x1562c98355cc15395120eb33718a90])) (.tip ([0x1562c98305d215355118eb936cca90])))) (.fork
    (.fork (.tip ([0x1562c98305ce55485118eb336d4a90])) (.tip ([0x1562c98465ce55355120eb336c0a90])))
    (.fork (.tip ([0x1562c98355ce554850c0ec636cca90])) (.tip
    ([0x1562c98355d2153050e4ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98335ce55485118eb536c0a90])) (.tip ([0x1562c98305d2153950d4ec636cca90]))) (.tip
    ([0x1562c98355d195395120eb036cca90]))) (.fork (.tip ([0x1562c98355d215395118eb036cca90])) (.tip
    ([0x1562c98355ce55485118eb036cca90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98355d215395118eb036cca90])) (.tip ([0x1562c98305d195355120eb936cca90]))) (.tip
    ([0x1562c98305d195395120eb536cca90]))) (.fork (.tip ([0x1562c98305d215395118eb536cca90])) (.tip
    ([0x1562c98355cc15395118ec836cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98355d2154650e4eb336c0a90])) (.tip ([0x1562c98305ce554850ccec636d4a90]))) (.tip
    ([0x1562c98355d215395118eb336c0a90]))) (.fork (.tip ([0x1562c98305cd55395120eb33718a90])) (.tip
    ([0x1562c98355ce55485118eb336c0a90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98355ce554850c0eb33718a90])) (.tip ([0x1562c98355ce553050ccec63720a90]))) (.tip
    ([0x1562c98485cd553950c0ec636cca90]))) (.fork (.tip ([0x1562c98355d195395120eb336c0a90])) (.tip
    ([0x1562c98305ce55355120ec636cca90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98335d2153950d4ec636c0a90])) (.tip ([0x1562c98355ce55305120ec636cca90]))) (.tip
    ([0x1562c98305cd55395120eb33718a90]))) (.fork (.tip ([0x1562c98305d2153950d4eb33718a90])) (.tip
    ([0x1562c98485cd553950c0ec636cca90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98305d2153950d4eb33718a90])) (.tip ([0x1562c98305ce55355120ec636cca90]))) (.tip
    ([0x1562c98355d215395118eb336c0a90]))) (.fork (.tip ([0x1562c98305ccd5395120ec636d4a90])) (.tip
    ([0x1562c98305cd55395120eb33718a90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98355ccd5395120ec636c0a90])) (.tip ([0x1562c98395d2153550ccec636c0a90]))) (.tip
    ([0x1562c98465ce554850d4eb036cca90]))) (.fork (.tip ([0x1562c98335ce55355118ec836c0a90])) (.tip
    ([0x1562c98355d215305118eb336e4a90])))) (.fork (.fork (.tip
    ([0x1562c98305ce55465120eb536cca90])) (.tip ([0x1562c98355ce55305120eb33718a90]))) (.fork (.tip
    ([0x1562c98395d215355118eb336c0a90])) (.tip ([0x1562c98305d215355118eb936cca90])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1562c98465d2153550e4eb036cca90])) (.tip
    ([0x1562c98355cc15395118eb33720a90]))) (.tip ([0x1562c98355cc15395120eb33718a90]))) (.fork (.tip
    ([0x1562c98395d2153550ccec636c0a90])) (.tip ([0x1562c98305ce55355120ec636cca90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98305ccd5355118ec836e4a90])) (.tip
    ([0x1562c98305cd55395120ec636cca90]))) (.tip ([0x1562c98485ce553550c0ec636cca90]))) (.fork (.tip
    ([0x1562c98355d215395118eb036cca90])) (.tip ([0x1562c98355ce55305118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98485ce553550c0eb33718a90])) (.tip
    ([0x1562c98355d2153950ccec636c0a90]))) (.tip ([0x1562c98465cd55395120eb336c0a90]))) (.fork (.tip
    ([0x1562c98305cd55395120ec636cca90])) (.tip ([0x1562c98355d215395118eb336c0a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98355ce554850c0eb33718a90])) (.tip
    ([0x1562c98395cc153550ccec63720a90]))) (.tip ([0x1562c98355ce554850c0ec636cca90]))) (.fork (.tip
    ([0x1562c98485ce55355118eb336c0a90])) (.tip ([0x1562c98355cc15395120ec636cca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1562c98355d195395120eb036cca90])) (.tip
    ([0x1562c98355d2153050ccec636e4a90]))) (.tip ([0x1562c98305d195395120eb336d4a90]))) (.fork (.tip
    ([0x1562c98305ce55485118eb536cca90])) (.tip ([0x1562c98355ce55335120ec636c0a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98395cc15355120ec636cca90])) (.tip
    ([0x1562c98305ccd5395120ec636d4a90]))) (.tip ([0x1562c98485ce55355118eb336c0a90]))) (.fork (.tip
    ([0x1562c98355d195395120eb036cca90])) (.tip ([0x1562c98305cd55395118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98305d2153950d4eb33718a90])) (.tip
    ([0x1562c98355ccd5395120ec636c0a90]))) (.tip ([0x1562c98485ce553550ccec636c0a90]))) (.fork (.tip
    ([0x1562c98335ce55355120ec636c0a90])) (.tip ([0x1562c98355cc15395118ec836cca90])))) (.fork
    (.fork (.tip ([0x1562c98305cd55395118eb33720a90])) (.tip ([0x1562c98305d2153950d4eb33718a90])))
    (.fork (.tip ([0x1562c98355d2153950c0ec636cca90])) (.tip
    ([0x1562c98305ce55355120ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98355ce55485118eb336c0a90])) (.tip ([0x1562c98305d195355120eb336e4a90]))) (.tip
    ([0x1562c98305ce55355120ec636cca90]))) (.fork (.tip ([0x1562c98305d2153950d4eb33718a90])) (.tip
    ([0x1562c98335d2153550e4ec636c0a90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98305ce55485118eb536cca90])) (.tip ([0x1562c98305cd55395120eb33718a90]))) (.tip
    ([0x1562c98465ce55355120eb036cca90]))) (.fork (.tip ([0x1562c98485ce553550c0ec636cca90])) (.tip
    ([0x1562c98305d2153550e4ec636cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98465cd55395120eb336c0a90])) (.tip ([0x1562c98305ce554850ccec636d4a90]))) (.tip
    ([0x1562c98485cd55395118eb336c0a90]))) (.fork (.tip ([0x1562c98355ce55305120eb33718a90])) (.tip
    ([0x1562c98485ce55355118eb036cca90])))) (.fork (.fork (.tip
    ([0x1562c98305ccd5395118ec836d4a90])) (.tip ([0x1562c98485cd553950c0eb33718a90]))) (.fork (.tip
    ([0x1562c98395d195355120eb336c0a90])) (.tip ([0x1562c98355cc15395118eb33720a90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1562c98355d215395118eb336c0a90])) (.tip
    ([0x1562c98305ce55355120ec636cca90]))) (.tip ([0x1562c98355cc15395120eb33718a90]))) (.fork (.tip
    ([0x1562c98305cd55395120eb33718a90])) (.tip ([0x1562c98355ce554850c0ec636cca90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98305ce554850d4eb33718a90])) (.tip
    ([0x1562c98305ce553550ccec63720a90]))) (.tip ([0x1562c98395d195355120eb336c0a90]))) (.fork (.tip
    ([0x1562c98355d215395118eb036cca90])) (.tip ([0x1562c98355ce55305120eb33718a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98305d215395118eb336d4a90])) (.tip
    ([0x1562c98355d2153950ccec636c0a90]))) (.tip ([0x1562c98485ce55355118eb036cca90]))) (.fork (.tip
    ([0x1562c98355ce55335120ec636c0a90])) (.tip ([0x1562c98355cc15395118eb33720a90])))) (.fork
    (.fork (.tip ([0x1562c98305d215395118eb536cca90])) (.tip ([0x1562c98355d2153050e4ec636cca90])))
    (.fork (.tip ([0x1562c98305d215395118eb336d4a90])) (.tip
    ([0x1562c98355ce55305118ec836cca90]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1562c98465ce554850d4eb036cca90])) (.tip ([0x1562c98355d215305118eb336e4a90])))
    (.tip ([0x1562c98355d2153950c0eb33718a90]))) (.fork (.tip ([0x1562c98355ce554850ccec636c0a90]))
    (.tip ([0x1562c98305ce55355120ec636cca90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98305ccd5395118ec836d4a90])) (.tip ([0x1562c98305ce55355120ec636cca90]))) (.tip
    ([0x1562c98355ce55465120eb336c0a90]))) (.fork (.tip ([0x1562c98305ce55335118ec836d4a90])) (.tip
    ([0x1562c98395cc15355118eb33720a90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98305ce55465120eb336d4a90])) (.tip ([0x1562c98395cc15355120ec636cca90]))) (.tip
    ([0x1562c98305ce55355120eb33718a90]))) (.fork (.tip ([0x1562c98305ce55355118eb33720a90])) (.tip
    ([0x1562c98355ce55335118ec836c0a90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98355cc15395120eb33718a90])) (.tip ([0x1562c98305ce553550ccec63720a90]))) (.tip
    ([0x1562c98305d2153950d4ec636cca90]))) (.fork (.tip ([0x1562c98355d215395118eb336c0a90])) (.tip
    ([0x1562c98305ce554850d4ec636cca90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98395d195355120eb336c0a90])) (.tip ([0x1562c98305cd55395120ec636cca90]))) (.tip
    ([0x1562c98355d195305120eb336e4a90]))) (.fork (.tip ([0x1562c98355d215305118eb336e4a90])) (.tip
    ([0x1562c98335ce55355120ec636c0a90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98395d2153550c0ec636cca90])) (.tip ([0x1562c98305ccd5355120ec636e4a90]))) (.tip
    ([0x1562c98355ce55485118eb336c0a90]))) (.fork (.tip ([0x1562c98355ce55335120ec636c0a90])) (.tip
    ([0x1562c98355d215305118eb936cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98485cd553950c0eb33718a90])) (.tip ([0x1562c98395ccd5355120ec636c0a90]))) (.tip
    ([0x1562c98335d2153950d4ec636c0a90]))) (.fork (.tip ([0x1562c98395cc153550ccec63720a90])) (.tip
    ([0x1562c98305ce55355118ec836cca90])))) (.fork (.fork (.tip
    ([0x1562c98355cc15395118eb33720a90])) (.tip ([0x1562c98305ce55465120eb336d4a90]))) (.fork (.tip
    ([0x1562c98485ce553550c0ec636cca90])) (.tip ([0x1562c98355ce55305120ec636cca90]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x1562c98355d2154650e4eb336c0a90])) (.tip
    ([0x1562c98305cd55395120ec636cca90]))) (.tip ([0x1562c98355d195305120eb936cca90]))) (.fork (.tip
    ([0x1562c98305d2153950d4ec636cca90])) (.tip ([0x1562c98355ce55485118eb036cca90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98395d215355118eb036cca90])) (.tip
    ([0x1562c98305ce55355120eb33718a90]))) (.tip ([0x1562c98355ce55465120eb036cca90]))) (.fork (.tip
    ([0x1562c98355d2153950c0ec636cca90])) (.tip ([0x1562c98355ccd5305118ec836e4a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98465d2153950d4eb336c0a90])) (.tip
    ([0x1562c98485ce553550ccec636c0a90]))) (.tip ([0x1562c98305ce55355118eb33720a90]))) (.fork (.tip
    ([0x1562c98355cc15395118eb33720a90])) (.tip ([0x1562c98355ce55485118eb036cca90])))) (.fork
    (.fork (.tip ([0x1562c98355ccd5395118ec836c0a90])) (.tip ([0x1562c98485ce553550c0eb33718a90])))
    (.fork (.tip ([0x1562c98355d195395120eb336c0a90])) (.tip
    ([0x1562c98305ce55355118eb33720a90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98465d2153950d4eb336c0a90])) (.tip ([0x1562c98305d195355120eb936cca90]))) (.tip
    ([0x1562c98305d195395120eb336d4a90]))) (.fork (.tip ([0x1562c98355ce55305120eb33718a90])) (.tip
    ([0x1562c98305d2153950d4ec636cca90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98305ce55355120eb33718a90])) (.tip ([0x1562c98305cd55395120ec636cca90]))) (.tip
    ([0x1562c98305ce55355118eb33720a90]))) (.fork (.tip ([0x1562c98305ce55465120eb536cca90])) (.tip
    ([0x1562c98355cc15395120eb33718a90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98395ccd5355120ec636c0a90])) (.tip ([0x1562c98305d2153950ccec636d4a90]))) (.tip
    ([0x1562c98465cd55395120eb036cca90]))) (.fork (.tip ([0x1562c98355d2153350e4ec636c0a90])) (.tip
    ([0x1562c98355ce55305118eb33720a90])))) (.fork (.fork (.tip
    ([0x1562c98355d2153050e4ec636cca90])) (.tip ([0x1562c98305ce55355118eb33720a90]))) (.fork (.tip
    ([0x1562c98355d215395118eb336c0a90])) (.tip ([0x1562c98305ce55355118ec836cca90])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1562c98305d2154650e4eb536cca90])) (.tip
    ([0x1562c98305d2153550e4ec636cca90]))) (.tip ([0x1562c98305d195335120eb936d4a90]))) (.fork (.tip
    ([0x1562c98355d2154650e4eb036cca90])) (.tip ([0x1562c98355ce55465120eb036cca90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98355ce554850c0ec636cca90])) (.tip
    ([0x1562c98305cd55395120ec636cca90]))) (.tip ([0x1562c98395d195355120eb036cca90]))) (.fork (.tip
    ([0x1562c98395d215355118eb036cca90])) (.tip ([0x1562c98355ce55305118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98465ce554850d4eb336c0a90])) (.tip
    ([0x1562c98355d2153950ccec636c0a90]))) (.tip ([0x1562c98305d195395120eb336d4a90]))) (.fork (.tip
    ([0x1562c98305ce55355120eb33718a90])) (.tip ([0x1562c98305d215395118eb336d4a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98355d2153950c0eb33718a90])) (.tip
    ([0x1562c98355cc153950ccec63720a90]))) (.tip ([0x1562c98355ce554850c0ec636cca90]))) (.fork (.tip
    ([0x1562c98305ce55485118eb336d4a90])) (.tip ([0x1562c98305ce55355120ec636cca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1562c98305d195395120eb336d4a90])) (.tip
    ([0x1562c98305d2153950ccec636d4a90]))) (.tip ([0x1562c98355ce55305120eb33718a90]))) (.fork (.tip
    ([0x1562c98355d2153050e4eb33718a90])) (.tip ([0x1562c98335cd55395120ec636c0a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98395d2153550c0eb33718a90])) (.tip
    ([0x1562c98305ce55335120ec636d4a90]))) (.tip ([0x1562c98305cd55395118eb33720a90]))) (.fork (.tip
    ([0x1562c98395d195355120eb036cca90])) (.tip ([0x1562c98305d215355118eb336e4a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98305d2153950ccec636d4a90])) (.tip
    ([0x1562c98355ccd5395120ec636c0a90]))) (.tip ([0x1562c98465d2153550e4eb036cca90]))) (.fork (.tip
    ([0x1562c98335d215355118eb936c0a90])) (.tip ([0x1562c98355ce55305118ec836cca90])))) (.fork
    (.fork (.tip ([0x1562c98305cd55395118eb33720a90])) (.tip ([0x1562c98305ce554850d4eb33718a90])))
    (.fork (.tip ([0x1562c98305d215395118eb336d4a90])) (.tip
    ([0x1562c98395cc15355120ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98305ce55465120eb336d4a90])) (.tip ([0x1562c98305d2153550ccec636e4a90]))) (.tip
    ([0x1562c98305ce55465120eb336d4a90]))) (.fork (.tip ([0x1562c98305cd55395120eb33718a90])) (.tip
    ([0x1562c98355d2153350e4ec636c0a90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98355cc15395118ec836cca90])) (.tip ([0x1562c98305cd55395120ec636cca90]))) (.tip
    ([0x1562c98395d215355118eb336c0a90]))) (.fork (.tip ([0x1562c98355d215305118eb936cca90])) (.tip
    ([0x1562c98305cd55395120ec636cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98485ce553550c0eb33718a90])) (.tip ([0x1562c98485ce553550ccec636c0a90]))) (.tip
    ([0x1562c98335d2153550e4ec636c0a90]))) (.fork (.tip ([0x1562c98305cd55395120eb33718a90])) (.tip
    ([0x1562c98395d215355118eb036cca90])))) (.fork (.fork (.tip
    ([0x1562c98305d215395118eb336d4a90])) (.tip ([0x1562c98335ce55355120ec636c0a90]))) (.fork (.tip
    ([0x1562c98355d195395120eb336c0a90])) (.tip ([0x1562c98355cc15395118eb33720a90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1562c98485cd55395118eb036cca90])) (.tip
    ([0x1562c98355ccd5305120ec636e4a90]))) (.tip ([0x1562c98305ce55465120eb536cca90]))) (.fork (.tip
    ([0x1562c98305d215395118eb336d4a90])) (.tip ([0x1562c98355d215335118eb936c0a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98485cd553950c0eb33718a90])) (.tip
    ([0x1562c98355ce553050ccec63720a90]))) (.tip ([0x1562c98395d215355118eb336c0a90]))) (.fork (.tip
    ([0x1562c98395d215355118eb336c0a90])) (.tip ([0x1562c98355ce553050ccec63720a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98305ce55485118eb336d4a90])) (.tip
    ([0x1562c98355ce554850ccec636c0a90]))) (.tip ([0x1562c98465ce55355120eb336c0a90]))) (.fork (.tip
    ([0x1562c98335cd55395120ec636c0a90])) (.tip ([0x1562c98355ce55305118eb33720a90])))) (.fork
    (.fork (.tip ([0x1562c98305d195395120eb536cca90])) (.tip ([0x1562c98305d2153950d4ec636cca90])))
    (.fork (.tip ([0x1562c98355d215395118eb336c0a90])) (.tip
    ([0x1562c98355ce55305120ec636cca90])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1562c98335ce55465120eb536c0a90])) (.tip
    ([0x1562c98355ce55305120eb33718a90]))) (.tip ([0x1562c98485cd553950c0eb33718a90]))) (.fork (.tip
    ([0x1562c98395d2153550ccec636c0a90])) (.tip ([0x1562c98355ce55305120ec636cca90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98355ccd5395118ec836c0a90])) (.tip
    ([0x1562c98395cc15355120ec636cca90]))) (.tip ([0x1562c98465ce55355120eb336c0a90]))) (.fork (.tip
    ([0x1562c98355ce55335118ec836c0a90])) (.tip ([0x1562c98395cc15355118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98355ce55465120eb336c0a90])) (.tip
    ([0x1562c98305cd55395120ec636cca90]))) (.tip ([0x1562c98465ce55355120eb336c0a90]))) (.fork (.tip
    ([0x1562c98355ce55305118eb33720a90])) (.tip ([0x1562c98355ce55335118ec836c0a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98395cc15355120eb33718a90])) (.tip
    ([0x1562c98305cd553950ccec63720a90]))) (.tip ([0x1562c98355d2153950c0ec636cca90]))) (.fork (.tip
    ([0x1562c98305d215395118eb336d4a90])) (.tip ([0x1562c98305ce554850d4ec636cca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1562c98355d195395120eb336c0a90])) (.tip
    ([0x1562c98305ccd5355120ec636e4a90]))) (.tip ([0x1562c98355d195395120eb336c0a90]))) (.fork (.tip
    ([0x1562c98305d215355118eb336e4a90])) (.tip ([0x1562c98335ce554850d4ec636c0a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98355d2153950c0ec636cca90])) (.tip
    ([0x1562c98355ce55305120ec636cca90]))) (.tip ([0x1562c98305d215395118eb336d4a90]))) (.fork (.tip
    ([0x1562c98355d195335120eb936c0a90])) (.tip ([0x1562c98305d215355118eb936cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98485cd553950c0eb33718a90])) (.tip
    ([0x1562c98305ccd5355120ec636e4a90]))) (.tip ([0x1562c98355ce55335120ec636c0a90]))) (.fork (.tip
    ([0x1562c98355cc153950ccec63720a90])) (.tip ([0x1562c98355ce55305118ec836cca90])))) (.fork
    (.fork (.tip ([0x1562c98395cc15355118eb33720a90])) (.tip ([0x1562c98355ce55465120eb336c0a90])))
    (.fork (.tip ([0x1562c98485ce553550c0ec636cca90])) (.tip
    ([0x1562c98305d2153550e4ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98335d195395120eb536c0a90])) (.tip ([0x1562c98305d2153550e4ec636cca90]))) (.tip
    ([0x1562c98305d195355120eb936cca90]))) (.fork (.tip ([0x1562c98355ce55485118eb036cca90])) (.tip
    ([0x1562c98485ce55355118eb036cca90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98305d215395118eb536cca90])) (.tip ([0x1562c98305ce55355120ec636cca90]))) (.tip
    ([0x1562c98465ce55355120eb036cca90]))) (.fork (.tip ([0x1562c98395d2153550c0ec636cca90])) (.tip
    ([0x1562c98355ccd5305118ec836e4a90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98305d2154650e4eb336d4a90])) (.tip ([0x1562c98485ce553550ccec636c0a90]))) (.tip
    ([0x1562c98485ce55355118eb336c0a90]))) (.fork (.tip ([0x1562c98305cd55395118eb33720a90])) (.tip
    ([0x1562c98305ce55485118eb336d4a90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98355cc15395120eb33718a90])) (.tip ([0x1562c98305ce553550ccec63720a90]))) (.tip
    ([0x1562c98485cd553950c0ec636cca90]))) (.fork (.tip ([0x1562c98305d195395120eb336d4a90])) (.tip
    ([0x1562c98305d215355118eb336e4a90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98335ce554850d4ec636c0a90])) (.tip ([0x1562c98355d195305120eb936cca90]))) (.tip
    ([0x1562c98305d195395120eb336d4a90]))) (.fork (.tip ([0x1562c98305ce55355120eb33718a90])) (.tip
    ([0x1562c98355d2153950c0ec636cca90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98485ce553550c0eb33718a90])) (.tip ([0x1562c98355ce55305120ec636cca90]))) (.tip
    ([0x1562c98485ce55355118eb336c0a90]))) (.fork (.tip ([0x1562c98355ce55465120eb036cca90])) (.tip
    ([0x1562c98305cd55395120eb33718a90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98305ccd5395120ec636d4a90])) (.tip ([0x1562c98355d2153950ccec636c0a90]))) (.tip
    ([0x1562c98465ce55355120eb036cca90]))) (.fork (.tip ([0x1562c98335cd55395118ec836c0a90])) (.tip
    ([0x1562c98305d215355118eb336e4a90])))) (.fork (.fork (.tip
    ([0x1562c98305d2153550e4ec636cca90])) (.tip ([0x1562c98305ce55355120eb33718a90]))) (.fork (.tip
    ([0x1562c98305d215355118eb336e4a90])) (.tip ([0x1562c98355ce55305118ec836cca90])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1562c98355d2154650e4eb036cca90])) (.tip
    ([0x1562c98305d195355120eb936cca90]))) (.tip ([0x1562c98305d195335120eb936d4a90]))) (.fork (.tip
    ([0x1562c98355ccd5395120ec636c0a90])) (.tip ([0x1562c98465ce55355120eb036cca90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98355d2153950c0ec636cca90])) (.tip
    ([0x1562c98355cc15395120ec636cca90]))) (.tip ([0x1562c98485cd553950c0ec636cca90]))) (.fork (.tip
    ([0x1562c98305d215395118eb536cca90])) (.tip ([0x1562c98305ce55355118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98465d2153950d4eb336c0a90])) (.tip
    ([0x1562c98305d2153950ccec636d4a90]))) (.tip ([0x1562c98355d195395120eb336c0a90]))) (.fork (.tip
    ([0x1562c98305ce55355120eb33718a90])) (.tip ([0x1562c98355d215395118eb336c0a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98395d2153550c0eb33718a90])) (.tip
    ([0x1562c98355cc153950ccec63720a90]))) (.tip ([0x1562c98485ce553550c0ec636cca90]))) (.fork (.tip
    ([0x1562c98355ce55485118eb336c0a90])) (.tip ([0x1562c98305cd55395120ec636cca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1562c98305d215395118eb336d4a90])) (.tip
    ([0x1562c98305d2153550ccec636e4a90]))) (.tip ([0x1562c98305d195395120eb336d4a90]))) (.fork (.tip
    ([0x1562c98305d2153550e4eb33718a90])) (.tip ([0x1562c98305ce55335120ec636d4a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98305ce55355120ec636cca90])) (.tip
    ([0x1562c98305ccd5395120ec636d4a90]))) (.tip ([0x1562c98485cd55395118eb336c0a90]))) (.fork (.tip
    ([0x1562c98305d195395120eb536cca90])) (.tip ([0x1562c98305d2153550e4eb33718a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98355d2153950ccec636c0a90])) (.tip
    ([0x1562c98305ccd5395120ec636d4a90]))) (.tip ([0x1562c98485cd553950ccec636c0a90]))) (.fork (.tip
    ([0x1562c98335cd55395120ec636c0a90])) (.tip ([0x1562c98305cd55395118ec836cca90])))) (.fork
    (.fork (.tip ([0x1562c98355cc15395118eb33720a90])) (.tip ([0x1562c98305d2153950d4eb33718a90])))
    (.fork (.tip ([0x1562c98355d215395118eb336c0a90])) (.tip
    ([0x1562c98355cc15395120ec636cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98305d2154650e4eb336d4a90])) (.tip ([0x1562c98355d195305120eb336e4a90]))) (.tip
    ([0x1562c98305d195395120eb336d4a90]))) (.fork (.tip ([0x1562c98305ce554850d4eb33718a90])) (.tip
    ([0x1562c98335d2153550e4ec636c0a90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98355ce55485118eb036cca90])) (.tip ([0x1562c98305d195355120eb336e4a90]))) (.tip
    ([0x1562c98465cd55395120eb036cca90]))) (.fork (.tip ([0x1562c98305d215355118eb936cca90])) (.tip
    ([0x1562c98305ce55355120ec636cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98485cd55395118eb336c0a90])) (.tip ([0x1562c98485cd553950ccec636c0a90]))) (.tip
    ([0x1562c98305cd55395118eb33720a90]))) (.fork (.tip ([0x1562c98305cd55395120eb33718a90])) (.tip
    ([0x1562c98355d215395118eb036cca90])))) (.fork (.fork (.tip
    ([0x1562c98355d215395118eb336c0a90])) (.tip ([0x1562c98395cc15355120eb33718a90]))) (.fork (.tip
    ([0x1562c98305d195355120eb336e4a90])) (.tip ([0x1562c98305cd55395118eb33720a90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1562c98355d215395118eb036cca90])) (.tip
    ([0x1562c98355d2153050ccec636e4a90]))) (.tip ([0x1562c98305d195395120eb536cca90]))) (.fork (.tip
    ([0x1562c98355cc15395120eb33718a90])) (.tip ([0x1562c98305ce554850d4ec636cca90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98355d2153950c0eb33718a90])) (.tip
    ([0x1562c98305ce553550ccec63720a90]))) (.tip ([0x1562c98305d195355120eb336e4a90]))) (.fork (.tip
    ([0x1562c98305d215395118eb536cca90])) (.tip ([0x1562c98305ce553550ccec63720a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98355ce55485118eb336c0a90])) (.tip
    ([0x1562c98305d2153950ccec636d4a90]))) (.tip ([0x1562c98465d2153550e4eb336c0a90]))) (.fork (.tip
    ([0x1562c98305ce55335120ec636d4a90])) (.tip ([0x1562c98305cd55395118eb33720a90])))) (.fork
    (.fork (.tip ([0x1562c98305ce55485118eb536cca90])) (.tip ([0x1562c98305d2153550e4ec636cca90])))
    (.fork (.tip ([0x1562c98355d215395118eb336c0a90])) (.tip
    ([0x1562c98355d2153950c0ec636cca90]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1562c98465d2153950d4eb036cca90])) (.tip ([0x1562c98355ce55305118eb33720a90])))
    (.tip ([0x1562c98305d2153950d4eb33718a90]))) (.fork (.tip ([0x1562c98355d2153950ccec636c0a90]))
    (.tip ([0x1562c98305cd55395120ec636cca90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98395ccd5355118ec836c0a90])) (.tip ([0x1562c98355cc15395120ec636cca90]))) (.tip
    ([0x1562c98305ce55465120eb336d4a90]))) (.fork (.tip ([0x1562c98335ce55355118ec836c0a90])) (.tip
    ([0x1562c98305ce55355118ec836cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98465cd55395120eb336c0a90])) (.tip ([0x1562c98395d2153550ccec636c0a90]))) (.tip
    ([0x1562c98355ce55465120eb336c0a90]))) (.fork (.tip ([0x1562c98305cd55395118eb33720a90])) (.tip
    ([0x1562c98305ce55335118ec836d4a90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98355d2153950c0eb33718a90])) (.tip ([0x1562c98355ce553050ccec63720a90]))) (.tip
    ([0x1562c98355d2153950c0ec636cca90]))) (.fork (.tip ([0x1562c98305d215395118eb336d4a90])) (.tip
    ([0x1562c98305cd55395120ec636cca90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98355d2153950ccec636c0a90])) (.tip ([0x1562c98305d2153550ccec636e4a90]))) (.tip
    ([0x1562c98305ce55465120eb336d4a90]))) (.fork (.tip ([0x1562c98305d2153950d4ec636cca90])) (.tip
    ([0x1562c98335ce55355120ec636c0a90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98355cc15395120ec636cca90])) (.tip ([0x1562c98355ccd5305120ec636e4a90]))) (.tip
    ([0x1562c98305ce55485118eb336d4a90]))) (.fork (.tip ([0x1562c98305ce55335120ec636d4a90])) (.tip
    ([0x1562c98305ce55355118ec836cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98355d2153950c0eb33718a90])) (.tip ([0x1562c98305ccd5355120ec636e4a90]))) (.tip
    ([0x1562c98395d2153550ccec636c0a90]))) (.fork (.tip ([0x1562c98335d2153550e4ec636c0a90])) (.tip
    ([0x1562c98355cc15395118ec836cca90])))) (.fork (.fork (.tip
    ([0x1562c98355cc15395118eb33720a90])) (.tip ([0x1562c98305d2153550e4eb33718a90]))) (.fork (.tip
    ([0x1562c98305ce55355120ec636cca90])) (.tip ([0x1562c98305ce55355120ec636cca90]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x1562c98355ce55465120eb336c0a90])) (.tip
    ([0x1562c98305ce55355120ec636cca90]))) (.tip ([0x1562c98305ce55355120ec636cca90]))) (.fork (.tip
    ([0x1562c98305ce554850d4ec636cca90])) (.tip ([0x1562c98485cd55395118eb036cca90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98355ce55485118eb036cca90])) (.tip
    ([0x1562c98305cd55395120eb33718a90]))) (.tip ([0x1562c98305ce55465120eb536cca90]))) (.fork (.tip
    ([0x1562c98305d2153950d4ec636cca90])) (.tip ([0x1562c98305ccd5355118ec836e4a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98465d2153950d4eb336c0a90])) (.tip
    ([0x1562c98355ce554850ccec636c0a90]))) (.tip ([0x1562c98355ce55485118eb336c0a90]))) (.fork (.tip
    ([0x1562c98305ce55355120eb33718a90])) (.tip ([0x1562c98305ce55485118eb536cca90])))) (.fork
    (.fork (.tip ([0x1562c98355ccd5395118ec836c0a90])) (.tip ([0x1562c98485cd553950c0eb33718a90])))
    (.fork (.tip ([0x1562c98305d195395120eb336d4a90])) (.tip
    ([0x1562c98355ce55305118eb33720a90])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98465ce554850d4eb336c0a90])) (.tip ([0x1562c98355ce55305120ec636cca90]))) (.tip
    ([0x1562c98305cd55395120eb33718a90]))) (.fork (.tip ([0x1562c98305ce55355120eb33718a90])) (.tip
    ([0x1562c98485ce553550c0ec636cca90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98355ce554850c0eb33718a90])) (.tip ([0x1562c98355cc15395120ec636cca90]))) (.tip
    ([0x1562c98355ce55485118eb336c0a90]))) (.fork (.tip ([0x1562c98355d215395118eb036cca90])) (.tip
    ([0x1562c98305ce55355120eb33718a90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98355d215395118eb336c0a90])) (.tip ([0x1562c98355d2153950ccec636c0a90]))) (.tip
    ([0x1562c98395d215355118eb036cca90]))) (.fork (.tip ([0x1562c98305d2153350e4ec636d4a90])) (.tip
    ([0x1562c98305ce55355118eb33720a90])))) (.fork (.fork (.tip
    ([0x1562c98305d2153550e4ec636cca90])) (.tip ([0x1562c98305d2153550e4ec636cca90]))) (.fork (.tip
    ([0x1562c98355d215395118eb336c0a90])) (.tip ([0x1562c98305ce55355118ec836cca90])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1562c98335d215395118eb536c0a90])) (.tip
    ([0x1562c98355d2153050e4ec636cca90]))) (.tip ([0x1562c98305ce55335120ec636d4a90]))) (.fork (.tip
    ([0x1562c98355ce55465120eb036cca90])) (.tip ([0x1562c98485ce55355118eb036cca90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98395d2153550c0ec636cca90])) (.tip
    ([0x1562c98355ce55305120ec636cca90]))) (.tip ([0x1562c98355d195395120eb036cca90]))) (.fork (.tip
    ([0x1562c98355d215395118eb036cca90])) (.tip ([0x1562c98305cd55395118ec836cca90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98465d2153550e4eb336c0a90])) (.tip
    ([0x1562c98355ce554850ccec636c0a90]))) (.tip ([0x1562c98395d215355118eb336c0a90]))) (.fork (.tip
    ([0x1562c98305d2153950d4eb33718a90])) (.tip ([0x1562c98355ce55485118eb336c0a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98355d2153950c0eb33718a90])) (.tip
    ([0x1562c98305cd553950ccec63720a90]))) (.tip ([0x1562c98305ce554850d4ec636cca90]))) (.fork (.tip
    ([0x1562c98485cd55395118eb336c0a90])) (.tip ([0x1562c98355ce55305120ec636cca90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1562c98305ce554850ccec636d4a90])) (.tip
    ([0x1562c98305ce55355120ec636cca90]))) (.tip ([0x1562c98305cd55395120eb33718a90]))) (.fork (.tip
    ([0x1562c98305d2153550e4eb33718a90])) (.tip ([0x1562c98335ce55355120ec636c0a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98355d2153950c0eb33718a90])) (.tip
    ([0x1562c98305ce55335120ec636d4a90]))) (.tip ([0x1562c98485cd55395118eb336c0a90]))) (.fork (.tip
    ([0x1562c98355ccd5395120ec636c0a90])) (.tip ([0x1562c98305ce55355120eb33718a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98355ce554850ccec636c0a90])) (.tip
    ([0x1562c98355ce55335120ec636c0a90]))) (.tip ([0x1562c98465d2153950d4eb036cca90]))) (.fork (.tip
    ([0x1562c98335d215395118eb536c0a90])) (.tip ([0x1562c98305ce55355118ec836cca90])))) (.fork
    (.fork (.tip ([0x1562c98305d2154650e4eb536cca90])) (.tip ([0x1562c98305ce55355120eb33718a90])))
    (.fork (.tip ([0x1562c98355d195395120eb336c0a90])) (.tip
    ([0x1562c98355d215305118eb936cca90]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98305ce55485118eb336d4a90])) (.tip ([0x1562c98305d2153950ccec636d4a90]))) (.tip
    ([0x1562c98305ccd5395120ec636d4a90]))) (.fork (.tip ([0x1562c98305d215395118eb336d4a90])) (.tip
    ([0x1562c98305d2153350e4ec636d4a90])))) (.fork (.fork (.fork (.tip
    ([0x1562c98305cd55395118ec836cca90])) (.tip ([0x1562c98355cc15395120ec636cca90]))) (.tip
    ([0x1562c98355d215395118eb336c0a90]))) (.fork (.tip ([0x1562c98305d215355118eb936cca90])) (.tip
    ([0x1562c98305d215355118eb936cca90]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1562c98355ce554850c0eb33718a90])) (.tip ([0x1562c98305ce553550ccec63720a90]))) (.tip
    ([0x1562c98355d2153350e4ec636c0a90]))) (.fork (.tip ([0x1562c98305cd55395120eb33718a90])) (.tip
    ([0x1562c98355d215305118eb936cca90])))) (.fork (.fork (.tip
    ([0x1562c98355ce55485118eb336c0a90])) (.tip ([0x1562c98335d215355118eb936c0a90]))) (.fork (.tip
    ([0x1562c98355ce554850c0ec636cca90])) (.tip ([0x1562c98355ce55305118eb33720a90])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1562c98465d2153950d4eb336c0a90])) (.tip
    ([0x1562c98355ce55305120ec636cca90]))) (.tip ([0x1562c98465d2153550e4eb336c0a90]))) (.fork (.tip
    ([0x1562c98355d215305118eb336e4a90])) (.tip ([0x1562c98355d215335118eb936c0a90])))) (.fork
    (.fork (.fork (.tip ([0x1562c98355cc15395120eb33718a90])) (.tip
    ([0x1562c98305cd553950ccec63720a90]))) (.tip ([0x1562c98355d215395118eb336c0a90]))) (.fork (.tip
    ([0x1562c98305d215355118eb336e4a90])) (.tip ([0x1562c98305cd553950ccec63720a90]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x1562c98395d215355118eb336c0a90])) (.tip
    ([0x1562c98355ce554850ccec636c0a90]))) (.tip ([0x1562c98465cd55395120eb336c0a90]))) (.fork (.tip
    ([0x1562c98355d215335118eb936c0a90])) (.tip ([0x1562c98305ce55355118eb33720a90])))) (.fork
    (.fork (.tip ([0x1562c98355d195395120eb336c0a90])) (.tip ([0x1562c98305ce554850d4ec636cca90])))
    (.fork (.tip ([0x1562c98305d215395118eb336d4a90])) (.tip
    ([0x1562c98305ce55355120ec636cca90])))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3262cd74855194393ad4d8c])) (.tip ([0x3262e574654d54483accd8c]))) (.fork (.tip
    ([0x4662c973554e54483accd8c])) (.tip ([0x3262cd73954d54483b18d8c])))) (.fork (.fork (.tip
    ([0x4662d573254e54483accd8c])) (.tip ([0x3262d573354e54463b20d8c]))) (.fork (.tip
    ([0x3262d574654cd4483ae4d8c])) (.tip ([0x3262cd73554e54483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x32632173554e54463accd8c])) (.tip ([0x3262d573955214463accd8c]))) (.fork (.tip
    ([0x3362d574854e54463ac8d8c])) (.tip ([0x3262d574854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3962c974854d54463accd8c]))) (.tip
    ([0x32632173554e54463accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x33632173554e54463ac8d8c])) (.tip ([0x4662c973955214353accd8c]))) (.fork (.tip
    ([0x3362d574854e54463ac8d8c])) (.tip ([0x3962d574854c94333b18d8c])))) (.fork (.fork (.tip
    ([0x32632173554e54463accd8c])) (.tip ([0x3262cd73954d54463b20d8c]))) (.fork (.tip
    ([0x4662d573954c94483accd8c])) (.tip ([0x32632173554e54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262d573955214463accd8c])) (.tip ([0x3562c974854cd4463ae4d8c]))) (.fork (.tip
    ([0x33632173954d54323b18d8c])) (.tip ([0x3262d574854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x4662d573954c94483accd8c])) (.tip ([0x4862d573954c94463accd8c]))) (.tip
    ([0x33632173954d54323b18d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3562c973955214463accd8c])) (.tip ([0x32632173554e54333b18d8c]))) (.fork (.tip
    ([0x3262d574854cd4393b18d8c])) (.tip ([0x3262cd73554e54483b18d8c])))) (.fork (.fork (.tip
    ([0x4662d573254e54483accd8c])) (.tip ([0x4862d573254e54463accd8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x3262d573954cd4483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3562c973955214463accd8c])) (.tip ([0x3262cd73954d54483b18d8c]))) (.fork (.tip
    ([0x3262d573955214463accd8c])) (.tip ([0x3262e573354d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262e574854d54463accd8c])) (.tip ([0x3262cd73554e54483b18d8c]))) (.tip
    ([0x32631973954d54483accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262d574855194393accd8c])) (.tip ([0x3262cd73955214353b18d8c]))) (.fork (.tip
    ([0x3362c974854d54463ae4d8c])) (.tip ([0x3962d574854c94333b18d8c])))) (.fork (.fork (.tip
    ([0x3362c974854e54463ad4d8c])) (.tip ([0x3262cd73554e54483b18d8c]))) (.fork (.tip
    ([0x3362c973955194483ad4d8c])) (.tip ([0x32632173954d54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262cd73954d54483b18d8c])) (.tip ([0x32632173954d54463accd8c]))) (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3362d573254e54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262cd73554e54483b18d8c])) (.tip ([0x3262e573354d54483b18d8c]))) (.tip
    ([0x3262d574854e54463accd8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262cd74854e54463ad4d8c])) (.tip ([0x3362c974854e54353b18d8c]))) (.fork (.tip
    ([0x4862e573254d54333b18d8c])) (.tip ([0x3362c974654d54483ae4d8c])))) (.fork (.fork (.tip
    ([0x4662d574854e54323accd8c])) (.tip ([0x3262d574854e54463accd8c]))) (.fork (.tip
    ([0x3262cd74654d54483ae4d8c])) (.tip ([0x3262e573354d54483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262d573955214333b18d8c])) (.tip ([0x3262cd74854e54353b18d8c]))) (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3262d573955214333b18d8c])))) (.fork (.fork (.tip
    ([0x32631974854e54353accd8c])) (.tip ([0x4862d573954c94333b18d8c]))) (.tip
    ([0x3262e574854d54333b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32631973554e54483accd8c])) (.tip ([0x4862c973954d54463accd8c]))) (.fork (.tip
    ([0x3362c974854e54353b18d8c])) (.tip ([0x3262d574654cd4483ae4d8c])))) (.fork (.fork (.tip
    ([0x3362c973955194483ad4d8c])) (.tip ([0x3962d573354c94463b20d8c]))) (.fork (.tip
    ([0x3562c974654e54483accd8c])) (.tip ([0x4862e573254d54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362c973554e54463b20d8c])) (.tip ([0x3562c974854e54463accd8c]))) (.fork (.tip
    ([0x3562c974854e54463accd8c])) (.tip ([0x3362e573254d54483b18d8c])))) (.fork (.fork (.tip
    ([0x32632173954d54463accd8c])) (.tip ([0x3362c974854d54393b18d8c]))) (.tip
    ([0x3262d573955194483accd8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3562c974654e54483accd8c])) (.tip ([0x32631973954d54483accd8c]))) (.fork (.tip
    ([0x3562c973954cd4463b20d8c])) (.tip ([0x3962c974854d54333b18d8c])))) (.fork (.fork (.tip
    ([0x3562c974854e54463accd8c])) (.tip ([0x3362c973954d54463b20d8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x3262d573354e54483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262d574854e54333b18d8c])) (.tip ([0x33632173954d54323b18d8c]))) (.fork (.tip
    ([0x3262e574654d54483accd8c])) (.tip ([0x3262d573354e54483b18d8c])))) (.fork (.fork (.tip
    ([0x4662c974854d54393accd8c])) (.tip ([0x3262d573954cd4483b18d8c]))) (.tip
    ([0x32631973554e54483accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32632173554e54463accd8c])) (.tip ([0x3362c973954d54483b18d8c]))) (.fork (.tip
    ([0x3362c974654e54483ad4d8c])) (.tip ([0x3262e573354d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573955214333b18d8c])) (.tip ([0x3362d574854c94463ae4d8c]))) (.tip
    ([0x3262d574654e54483accd8c])))) (.fork (.fork (.fork (.tip ([0x32631973954d54483accd8c])) (.tip
    ([0x3262cd74854d54463ae4d8c]))) (.fork (.tip ([0x4662d574854e54323accd8c])) (.tip
    ([0x32631973954d54483accd8c])))) (.fork (.fork (.tip ([0x32632173554e54463accd8c])) (.tip
    ([0x3262cd73954d54463b20d8c]))) (.tip ([0x4862c973554e54463accd8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x33631974854d54393ac8d8c])) (.tip
    ([0x3262d574854e54463accd8c]))) (.fork (.tip ([0x4662c973554e54483accd8c])) (.tip
    ([0x3962d574854c94463accd8c])))) (.fork (.fork (.tip ([0x4662e573254d54483accd8c])) (.tip
    ([0x3262d573954cd4463b20d8c]))) (.fork (.tip ([0x3262d573954cd4483b18d8c])) (.tip
    ([0x3262cd73954d54483b18d8c]))))) (.fork (.fork (.fork (.tip ([0x32631974854e54353accd8c]))
    (.tip ([0x3262d574854cd4393b18d8c]))) (.fork (.tip ([0x3262e574854d54463accd8c])) (.tip
    ([0x32632173954d54333b18d8c])))) (.fork (.fork (.tip ([0x3262cd74854e54353b18d8c])) (.tip
    ([0x4662d573254e54483accd8c]))) (.tip ([0x3262d574854cd4393b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3262d573955194483accd8c])) (.tip ([0x4662d573954c94483accd8c]))) (.fork (.tip
    ([0x3362e574854d54323b18d8c])) (.tip ([0x3262cd73954d54483b18d8c])))) (.fork (.fork (.tip
    ([0x4862c973554e54463accd8c])) (.tip ([0x3262cd73554e54463b20d8c]))) (.fork (.tip
    ([0x4662c973554e54483accd8c])) (.tip ([0x32632173554e54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362d573955214463ac8d8c])) (.tip ([0x3562c973954cd4463b20d8c]))) (.fork (.tip
    ([0x3262d574854e54333b18d8c])) (.tip ([0x3262d573955214333b18d8c])))) (.fork (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x4862d573254e54463accd8c]))) (.tip
    ([0x3362d574654e54483ac8d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262d574854e54333b18d8c])) (.tip ([0x46632173554e54323accd8c]))) (.fork (.tip
    ([0x3262cd73554e54483b18d8c])) (.tip ([0x3262e574654d54483accd8c])))) (.fork (.fork (.tip
    ([0x3262d573354e54463b20d8c])) (.tip ([0x4862d573954c94463accd8c]))) (.fork (.tip
    ([0x3262d573354e54483b18d8c])) (.tip ([0x3262d573954cd4483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3562c973354e54463b20d8c])) (.tip ([0x3362d574854e54323b18d8c]))) (.fork (.tip
    ([0x3562c974654e54483accd8c])) (.tip ([0x3262e573354d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3362c974854e54353b18d8c])) (.tip ([0x3262cd73554e54483b18d8c]))) (.tip
    ([0x32632173954d54463accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32631974854e54353accd8c])) (.tip ([0x3362d573954c94483b18d8c]))) (.fork (.tip
    ([0x3262d573954cd4483b18d8c])) (.tip ([0x3262d573354e54483b18d8c])))) (.fork (.fork (.tip
    ([0x3362c974654e54483ad4d8c])) (.tip ([0x3262cd74854e54463ad4d8c]))) (.tip
    ([0x4662c973954d54483accd8c])))) (.fork (.fork (.fork (.tip ([0x4662d574854e54323accd8c])) (.tip
    ([0x3262e574854d54463accd8c]))) (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x3262cd74654d54483ae4d8c])))) (.fork (.fork (.tip ([0x32631973954d54483accd8c])) (.tip
    ([0x3262cd74854d54463ae4d8c]))) (.tip ([0x3562c973955214463accd8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3262d573955194483accd8c])) (.tip ([0x3362d573955214323b18d8c])))
    (.fork (.tip ([0x3262cd74854d54463ae4d8c])) (.tip ([0x3262cd74854e54353b18d8c])))) (.fork (.fork
    (.tip ([0x3262d574854e54463accd8c])) (.tip ([0x3262d573955214463accd8c]))) (.fork (.tip
    ([0x3262cd73954d54483b18d8c])) (.tip ([0x3262d573354e54483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262e573354d54483b18d8c])) (.tip ([0x3262d573954cd4483b18d8c]))) (.fork (.tip
    ([0x3562c974854e54463accd8c])) (.tip ([0x32632173954d54333b18d8c])))) (.fork (.fork (.tip
    ([0x4662c973554e54483accd8c])) (.tip ([0x3362c974854e54353b18d8c]))) (.tip
    ([0x33631974854d54393ac8d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32631973955214353accd8c])) (.tip ([0x3362d574854c94393b18d8c]))) (.fork (.tip
    ([0x3362c974854d54463ae4d8c])) (.tip ([0x3262d573954cd4483b18d8c])))) (.fork (.fork (.tip
    ([0x3362d574854c94393b18d8c])) (.tip ([0x3262cd74854d54393b18d8c]))) (.fork (.tip
    ([0x4662d573254e54483accd8c])) (.tip ([0x32632173554e54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362d574854e54323b18d8c])) (.tip ([0x3562c973955214463accd8c]))) (.fork (.tip
    ([0x3262e574854d54463accd8c])) (.tip ([0x3362d573254e54483b18d8c])))) (.fork (.fork (.tip
    ([0x32632173954d54463accd8c])) (.tip ([0x3262cd73954d54483b18d8c]))) (.tip
    ([0x33631973954d54483ac8d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x32631974854e54353accd8c])) (.tip ([0x3562c973955194483accd8c]))) (.fork (.tip
    ([0x3362c974854e54463ad4d8c])) (.tip ([0x3262cd73554e54483b18d8c])))) (.fork (.fork (.tip
    ([0x3562c973955214463accd8c])) (.tip ([0x3262cd73954d54463b20d8c]))) (.fork (.tip
    ([0x3562c974654e54483accd8c])) (.tip ([0x32632173954d54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362d574854e54463ac8d8c])) (.tip ([0x3362c973955214353b18d8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x3262d573954cd4483b18d8c])))) (.fork (.fork (.tip
    ([0x4662c974854d54393accd8c])) (.tip ([0x3962c974854d54463accd8c]))) (.tip
    ([0x3262d573955194483accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4662d573955214323accd8c])) (.tip ([0x32632173954d54463accd8c]))) (.fork (.tip
    ([0x3562c973354e54483b18d8c])) (.tip ([0x3262d574854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x3262d574855194393accd8c])) (.tip ([0x3362c973554e54463b20d8c]))) (.tip
    ([0x3262d574854e54463accd8c])))) (.fork (.fork (.fork (.tip ([0x4662c973955214353accd8c])) (.tip
    ([0x3262cd73954d54463b20d8c]))) (.fork (.tip ([0x4662d574854e54323accd8c])) (.tip
    ([0x32631973554e54483accd8c])))) (.fork (.fork (.tip ([0x4662c973954d54483accd8c])) (.tip
    ([0x3362d573954c94463b20d8c]))) (.tip ([0x32632173954d54463accd8c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x33631973955214353ac8d8c])) (.tip
    ([0x3962c974654d54483accd8c]))) (.fork (.tip ([0x4662c973554e54483accd8c])) (.tip
    ([0x4662d574854c94393accd8c])))) (.fork (.fork (.tip ([0x4662c973554e54483accd8c])) (.tip
    ([0x3262cd73554e54463b20d8c]))) (.fork (.tip ([0x3262d574654cd4483ae4d8c])) (.tip
    ([0x3262d573354e54483b18d8c]))))) (.fork (.fork (.fork (.tip ([0x3262d574854e54463accd8c]))
    (.tip ([0x33632173554e54463ac8d8c]))) (.fork (.tip ([0x3262cd74854e54463ad4d8c])) (.tip
    ([0x3562c973955214333b18d8c])))) (.fork (.fork (.tip ([0x3262d573955214463accd8c])) (.tip
    ([0x4662c973554e54483accd8c]))) (.tip ([0x4862c973554e54463accd8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x32631973954d54483accd8c])) (.tip ([0x4662c973954d54483accd8c]))) (.fork (.tip
    ([0x3362c974854e54463ad4d8c])) (.tip ([0x3962c974854d54333b18d8c])))) (.fork (.fork (.tip
    ([0x4862d573254e54463accd8c])) (.tip ([0x3262d573954cd4463b20d8c]))) (.fork (.tip
    ([0x4662c973554e54483accd8c])) (.tip ([0x3262d574854e54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262cd73955214463ad4d8c])) (.tip ([0x3262d573954cd4463b20d8c]))) (.fork (.tip
    ([0x3262cd73954d54483b18d8c])) (.tip ([0x3262d574854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x4662c973954d54483accd8c])) (.tip ([0x32632173554e54463accd8c]))) (.tip
    ([0x33632173554e54323b18d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x46632173954d54323accd8c]))) (.fork (.tip
    ([0x3262d573954cd4483b18d8c])) (.tip ([0x3262cd73954d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573354e54463b20d8c])) (.tip ([0x4862c973554e54463accd8c]))) (.fork (.tip
    ([0x3262d573955194483accd8c])) (.tip ([0x3262cd73954d54483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x32632173954d54463accd8c])) (.tip ([0x33632173554e54323b18d8c]))) (.fork (.tip
    ([0x32632173554e54463accd8c])) (.tip ([0x3262e573354d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3962d574854c94463accd8c])) (.tip ([0x3262d573354e54483b18d8c]))) (.tip
    ([0x33631973554e54483ac8d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3562c974855194393accd8c])) (.tip ([0x3262cd73954d54483b18d8c]))) (.fork (.tip
    ([0x3262d574654cd4483ae4d8c])) (.tip ([0x3962d573354c94483b18d8c])))) (.fork (.fork (.tip
    ([0x3362c973955214463ad4d8c])) (.tip ([0x3262cd74854d54463ae4d8c]))) (.tip
    ([0x3262d574855194393accd8c])))) (.fork (.fork (.fork (.tip ([0x4662e574854d54323accd8c])) (.tip
    ([0x3262d574854e54463accd8c]))) (.fork (.tip ([0x3562c974854e54463accd8c])) (.tip
    ([0x3362c973554e54483b18d8c])))) (.fork (.fork (.tip ([0x32631973954d54483accd8c])) (.tip
    ([0x3262d574854cd4463ae4d8c]))) (.tip ([0x3562c974854e54463accd8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3262cd74654e54483ad4d8c])) (.tip ([0x3362d573955214323b18d8c])))
    (.fork (.tip ([0x3262cd73954d54483b18d8c])) (.tip ([0x3362c974854d54393b18d8c])))) (.fork (.fork
    (.tip ([0x4662d573955214323accd8c])) (.tip ([0x3262e574854d54463accd8c]))) (.fork (.tip
    ([0x3262d574654cd4483ae4d8c])) (.tip ([0x3962d573354c94483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262d573354e54483b18d8c])) (.tip ([0x3262d573954cd4483b18d8c]))) (.fork (.tip
    ([0x3562c974854e54463accd8c])) (.tip ([0x32632173554e54333b18d8c])))) (.fork (.fork (.tip
    ([0x32631973955214353accd8c])) (.tip ([0x4862c973554e54333b18d8c]))) (.tip
    ([0x32632173954d54333b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32631974854e54353accd8c])) (.tip ([0x3362c974854d54393b18d8c]))) (.fork (.tip
    ([0x33632173954d54323b18d8c])) (.tip ([0x3262cd74654d54483ae4d8c])))) (.fork (.fork (.tip
    ([0x3362c974854d54393b18d8c])) (.tip ([0x3262e573354d54463b20d8c]))) (.fork (.tip
    ([0x4662c973554e54483accd8c])) (.tip ([0x3262d574854e54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362e573254d54463b20d8c])) (.tip ([0x3262d573955214463accd8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x3362c973954d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573955214463accd8c])) (.tip ([0x3362d573954c94483b18d8c]))) (.tip
    ([0x3262cd73955194483ad4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262cd74854e54353b18d8c])) (.tip ([0x3262d573955194483accd8c]))) (.fork (.tip
    ([0x3362d574854e54463ac8d8c])) (.tip ([0x3962c974854d54333b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573955214463accd8c])) (.tip ([0x3362e573254d54463b20d8c]))) (.fork (.tip
    ([0x3262d573955194483accd8c])) (.tip ([0x32632173954d54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362d573955214323b18d8c])) (.tip ([0x3362d573955214323b18d8c]))) (.fork (.tip
    ([0x3262e574654d54483accd8c])) (.tip ([0x3262d573354e54483b18d8c])))) (.fork (.fork (.tip
    ([0x4662d574854c94393accd8c])) (.tip ([0x3362c973954d54483b18d8c]))) (.tip
    ([0x32631973554e54483accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32632173954d54463accd8c])) (.tip ([0x3262d573955194483accd8c]))) (.fork (.tip
    ([0x3262d573354e54483b18d8c])) (.tip ([0x3262e574854d54333b18d8c])))) (.fork (.fork (.tip
    ([0x3262e574854d54333b18d8c])) (.tip ([0x3362c973954d54463b20d8c]))) (.tip
    ([0x3562c974654e54483accd8c])))) (.fork (.fork (.fork (.tip ([0x4662d573955214323accd8c])) (.tip
    ([0x3262d573954cd4463b20d8c]))) (.fork (.tip ([0x46632173554e54323accd8c])) (.tip
    ([0x32631973554e54483accd8c])))) (.fork (.fork (.tip ([0x4862d573254e54463accd8c])) (.tip
    ([0x3262cd73954d54463b20d8c]))) (.tip ([0x32632173554e54463accd8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3262cd74855194393ad4d8c])) (.tip
    ([0x3362d574854e54323b18d8c]))) (.fork (.tip ([0x4662d573254e54483accd8c])) (.tip
    ([0x4862d573254e54463accd8c])))) (.fork (.fork (.tip ([0x4662d573254e54483accd8c])) (.tip
    ([0x3262cd73954d54463b20d8c]))) (.fork (.tip ([0x3262d574654e54483accd8c])) (.tip
    ([0x3262d573954cd4483b18d8c]))))) (.fork (.fork (.fork (.tip ([0x3262d574854e54333b18d8c]))
    (.tip ([0x3562c974854cd4393b18d8c]))) (.fork (.tip ([0x3962c974854d54463accd8c])) (.tip
    ([0x3262d573955214333b18d8c])))) (.fork (.fork (.tip ([0x3262cd73955214353b18d8c])) (.tip
    ([0x4662d573954c94483accd8c]))) (.tip ([0x3262d573954cd4483b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3262d573955194483accd8c])) (.tip ([0x4662c973954d54483accd8c]))) (.fork (.tip
    ([0x3362d574854e54323b18d8c])) (.tip ([0x3262d573954cd4483b18d8c])))) (.fork (.fork (.tip
    ([0x3362c974855194393ad4d8c])) (.tip ([0x3262d573354e54463b20d8c]))) (.fork (.tip
    ([0x3562c974654e54483accd8c])) (.tip ([0x4862c973954d54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362d573254e54463b20d8c])) (.tip ([0x3262d574854e54463accd8c]))) (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3262d573955214333b18d8c])))) (.fork (.fork (.tip
    ([0x3562c974854e54463accd8c])) (.tip ([0x3262d574854cd4393b18d8c]))) (.tip
    ([0x3362c974654e54483ad4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3562c974854e54463accd8c])) (.tip ([0x3262cd73954d54483b18d8c]))) (.fork (.tip
    ([0x3562c974854cd4463ae4d8c])) (.tip ([0x3262d574654e54483accd8c])))) (.fork (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x4862c973954d54463accd8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x3262cd73554e54483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262e573354d54463b20d8c])) (.tip ([0x3362c974854e54353b18d8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x3262d573354e54483b18d8c])))) (.fork (.fork (.tip
    ([0x3362c973955214463ad4d8c])) (.tip ([0x3262cd73954d54483b18d8c]))) (.tip
    ([0x32631974854d54393accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32631973554e54483accd8c])) (.tip ([0x3362c973954d54483b18d8c]))) (.fork (.tip
    ([0x3362d574654e54483ac8d8c])) (.tip ([0x3262cd73554e54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262d574854e54333b18d8c])) (.tip ([0x3262cd74854d54463ae4d8c]))) (.tip
    ([0x32631973554e54483accd8c])))) (.fork (.fork (.fork (.tip ([0x4662c974854e54353accd8c])) (.tip
    ([0x3262d574854cd4463ae4d8c]))) (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x3262cd73954d54483b18d8c])))) (.fork (.fork (.tip ([0x4662c974854e54353accd8c])) (.tip
    ([0x3262d573954cd4463b20d8c]))) (.tip ([0x32632173554e54463accd8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3562c974855194393accd8c])) (.tip ([0x3362c973955214353b18d8c])))
    (.fork (.tip ([0x3262cd73954d54463b20d8c])) (.tip ([0x3262cd74854d54393b18d8c])))) (.fork (.fork
    (.tip ([0x4662d574854e54323accd8c])) (.tip ([0x32632173954d54463accd8c]))) (.fork (.tip
    ([0x3262cd73954d54483b18d8c])) (.tip ([0x3262d573954cd4483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3562c974854e54463accd8c])) (.tip ([0x3262cd73554e54483b18d8c]))) (.fork (.tip
    ([0x32632173954d54463accd8c])) (.tip ([0x4862c973954d54333b18d8c])))) (.fork (.fork (.tip
    ([0x3562c974854e54463accd8c])) (.tip ([0x3362c973955214353b18d8c]))) (.tip
    ([0x32631973955214353accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32631974854d54393accd8c])) (.tip ([0x3362c974854d54393b18d8c]))) (.fork (.tip
    ([0x3362d574854c94463ae4d8c])) (.tip ([0x3262cd73954d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3362c974854d54393b18d8c])) (.tip ([0x3262cd73954d54483b18d8c]))) (.fork (.tip
    ([0x3362c974654e54483ad4d8c])) (.tip ([0x3262d573955214333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362d573254e54483b18d8c])) (.tip ([0x3262cd73955214463ad4d8c]))) (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3362c973554e54483b18d8c])))) (.fork (.fork (.tip
    ([0x32632173554e54463accd8c])) (.tip ([0x3262d573354e54483b18d8c]))) (.tip
    ([0x3262e574854d54463accd8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x4662c974854e54353accd8c]))) (.fork (.tip
    ([0x3362e574854d54463ac8d8c])) (.tip ([0x3262e574854d54333b18d8c])))) (.fork (.fork (.tip
    ([0x4862d573254e54463accd8c])) (.tip ([0x3262d573954cd4463b20d8c]))) (.fork (.tip
    ([0x3562c974654e54483accd8c])) (.tip ([0x3262d573955214333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362c974854e54463ad4d8c])) (.tip ([0x3262d574854cd4463ae4d8c]))) (.fork (.tip
    ([0x3362d573955214323b18d8c])) (.tip ([0x3262d574854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x32631973954d54483accd8c])) (.tip ([0x4862c973954d54463accd8c]))) (.tip
    ([0x3562c973955194483accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4662c973955214353accd8c])) (.tip ([0x3362d573955214463ac8d8c]))) (.fork (.tip
    ([0x3262cd73955194483ad4d8c])) (.tip ([0x3562c974854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573955194483accd8c])) (.tip ([0x4662c974854d54393accd8c]))) (.tip
    ([0x4862c973954d54463accd8c])))) (.fork (.fork (.fork (.tip ([0x46632173554e54323accd8c])) (.tip
    ([0x3262d573354e54463b20d8c]))) (.fork (.tip ([0x4662c974854e54353accd8c])) (.tip
    ([0x3262e574654d54483accd8c])))) (.fork (.fork (.tip ([0x4662d573954c94483accd8c])) (.tip
    ([0x3362d574854e54323b18d8c]))) (.tip ([0x4862c973954d54463accd8c])))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3262cd73955194483ad4d8c])) (.tip
    ([0x3262e574654d54483accd8c]))) (.fork (.tip ([0x32631973554e54483accd8c])) (.tip
    ([0x3362c973954d54483b18d8c])))) (.fork (.fork (.tip ([0x32631973554e54483accd8c])) (.tip
    ([0x3362d573254e54463b20d8c]))) (.fork (.tip ([0x3562c974654cd4483ae4d8c])) (.tip
    ([0x3362c973554e54483b18d8c]))))) (.fork (.fork (.fork (.tip ([0x46632173554e54323accd8c]))
    (.tip ([0x3362d573955214463ac8d8c]))) (.fork (.tip ([0x3362d574854e54463ac8d8c])) (.tip
    ([0x3262d573955214333b18d8c])))) (.fork (.fork (.tip ([0x3362d574854e54463ac8d8c])) (.tip
    ([0x4662c973954d54483accd8c]))) (.tip ([0x32632173554e54463accd8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x32631974854e54353accd8c])) (.tip ([0x32631973954d54483accd8c]))) (.fork (.tip
    ([0x3262cd74854e54463ad4d8c])) (.tip ([0x3262e574854d54333b18d8c])))) (.fork (.fork (.tip
    ([0x4862c973554e54463accd8c])) (.tip ([0x3362c973954d54463b20d8c]))) (.fork (.tip
    ([0x32631973554e54483accd8c])) (.tip ([0x4862c973554e54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362d573955214463ac8d8c])) (.tip ([0x3262d573954cd4463b20d8c]))) (.fork (.tip
    ([0x33632173954d54323b18d8c])) (.tip ([0x3262d574854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x32631973954d54483accd8c])) (.tip ([0x4862d573254e54463accd8c]))) (.tip
    ([0x32632173554e54333b18d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x33632173554e54323b18d8c]))) (.fork (.tip
    ([0x3562c974854cd4393b18d8c])) (.tip ([0x3362c973554e54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573354e54463b20d8c])) (.tip ([0x32632173554e54463accd8c]))) (.fork (.tip
    ([0x3562c974654e54483accd8c])) (.tip ([0x3562c973954cd4483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262e574854d54463accd8c])) (.tip ([0x32632173554e54333b18d8c]))) (.fork (.tip
    ([0x3562c973955214463accd8c])) (.tip ([0x3962c973354d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3962c974854d54463accd8c])) (.tip ([0x3362c973554e54483b18d8c]))) (.tip
    ([0x33631973954d54483ac8d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262d574855194393accd8c])) (.tip ([0x3362c973955214353b18d8c]))) (.fork (.tip
    ([0x3262cd74654d54483ae4d8c])) (.tip ([0x3262d573354e54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262cd73955214463ad4d8c])) (.tip ([0x3362c973554e54483b18d8c]))) (.fork (.tip
    ([0x32631974854d54393accd8c])) (.tip ([0x4862c973954d54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362c973954d54483b18d8c])) (.tip ([0x33632173954d54463ac8d8c]))) (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3262cd73554e54483b18d8c])))) (.fork (.fork (.tip
    ([0x3362c973554e54483b18d8c])) (.tip ([0x3362e573254d54483b18d8c]))) (.tip
    ([0x3262d574854e54463accd8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262cd73955214463ad4d8c])) (.tip ([0x3362d574854e54323b18d8c]))) (.fork (.tip
    ([0x3262cd74854d54393b18d8c])) (.tip ([0x3262cd74854d54393b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573955214463accd8c])) (.tip ([0x3962d574854c94463accd8c]))) (.fork (.tip
    ([0x3362c974654d54483ae4d8c])) (.tip ([0x3962c973354d54483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262d573955214333b18d8c])) (.tip ([0x3262cd73954d54483b18d8c]))) (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3562c973955214333b18d8c])))) (.fork (.fork (.tip
    ([0x4662c974854e54353accd8c])) (.tip ([0x32632173554e54333b18d8c]))) (.tip
    ([0x3262e574854d54333b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x46632173954d54323accd8c])) (.tip ([0x3262cd74854d54393b18d8c]))) (.fork (.tip
    ([0x32632173954d54333b18d8c])) (.tip ([0x3362d574654c94483ae4d8c])))) (.fork (.fork (.tip
    ([0x3262cd74854d54393b18d8c])) (.tip ([0x3962d573354c94463b20d8c]))) (.fork (.tip
    ([0x32631973554e54483accd8c])) (.tip ([0x4862d573254e54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262e573354d54463b20d8c])) (.tip ([0x3262d573955214463accd8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x3262cd73954d54483b18d8c])))) (.fork (.fork (.tip
    ([0x4862c973954d54463accd8c])) (.tip ([0x3262d573954cd4483b18d8c]))) (.tip
    ([0x3362d573955194483ac8d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3562c973955214333b18d8c])) (.tip ([0x32631973954d54483accd8c]))) (.fork (.tip
    ([0x3262cd73954d54463b20d8c])) (.tip ([0x3562c974854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573955214463accd8c])) (.tip ([0x3262e573354d54463b20d8c]))) (.fork (.tip
    ([0x3962d574654c94483accd8c])) (.tip ([0x3362d573254e54483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362d574854e54323b18d8c])) (.tip ([0x3262d573955214333b18d8c]))) (.fork (.tip
    ([0x3262e574654d54483accd8c])) (.tip ([0x3562c973354e54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262d574855194393accd8c])) (.tip ([0x3362d573954c94483b18d8c]))) (.tip
    ([0x32631973554e54483accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32632173554e54463accd8c])) (.tip ([0x33631973954d54483ac8d8c]))) (.fork (.tip
    ([0x3362e574654d54483ac8d8c])) (.tip ([0x3362e573254d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262d574854e54333b18d8c])) (.tip ([0x3262cd73954d54463b20d8c]))) (.tip
    ([0x3262d574654e54483accd8c])))) (.fork (.fork (.fork (.tip ([0x4662c973954d54483accd8c])) (.tip
    ([0x3362c974854d54463ae4d8c]))) (.fork (.tip ([0x32632173554e54463accd8c])) (.tip
    ([0x4662c973954d54483accd8c])))) (.fork (.fork (.tip ([0x4862c973554e54463accd8c])) (.tip
    ([0x3362c973954d54463b20d8c]))) (.tip ([0x32632173554e54463accd8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3362d574855194393ac8d8c])) (.tip
    ([0x3362e574854d54323b18d8c]))) (.fork (.tip ([0x3262d574654e54483accd8c])) (.tip
    ([0x4862d573954c94463accd8c])))) (.fork (.fork (.tip ([0x3262d574654e54483accd8c])) (.tip
    ([0x3362d573954c94463b20d8c]))) (.fork (.tip ([0x3562c973954cd4483b18d8c])) (.tip
    ([0x3362c973954d54483b18d8c]))))) (.fork (.fork (.fork (.tip ([0x4662c974854e54353accd8c]))
    (.tip ([0x3262d574854cd4393b18d8c]))) (.fork (.tip ([0x3262e574854d54463accd8c])) (.tip
    ([0x32632173954d54333b18d8c])))) (.fork (.fork (.tip ([0x3362c974854e54353b18d8c])) (.tip
    ([0x4662c973954d54483accd8c]))) (.tip ([0x3262cd73954d54483b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3262d573955194483accd8c])) (.tip ([0x32631973954d54483accd8c]))) (.fork (.tip
    ([0x3262d574854e54333b18d8c])) (.tip ([0x3362c973954d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262cd74855194393ad4d8c])) (.tip ([0x3362c973554e54463b20d8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x4862c973554e54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262d573354e54463b20d8c])) (.tip ([0x3262d574854e54463accd8c]))) (.fork (.tip
    ([0x3362d574854e54323b18d8c])) (.tip ([0x3262d573955214333b18d8c])))) (.fork (.fork (.tip
    ([0x4662d573254e54483accd8c])) (.tip ([0x4862d573954c94463accd8c]))) (.tip
    ([0x3262cd74654e54483ad4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3362d574654e54483ac8d8c])) (.tip ([0x4662e573254d54483accd8c]))) (.fork (.tip
    ([0x3262d574854cd4463ae4d8c])) (.tip ([0x3962c974654d54483accd8c])))) (.fork (.fork (.tip
    ([0x3562c973354e54463b20d8c])) (.tip ([0x32632173954d54463accd8c]))) (.fork (.tip
    ([0x3562c973354e54483b18d8c])) (.tip ([0x3362d573954c94483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262e573354d54463b20d8c])) (.tip ([0x3262cd74854e54353b18d8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x3962c973354d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262cd73955214463ad4d8c])) (.tip ([0x3362c973554e54483b18d8c]))) (.tip
    ([0x33632173954d54463ac8d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32631974854e54353accd8c])) (.tip ([0x3262cd73954d54483b18d8c]))) (.fork (.tip
    ([0x3562c973954cd4483b18d8c])) (.tip ([0x3362d573254e54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x3362c974854e54463ad4d8c]))) (.tip
    ([0x3262d573955194483accd8c])))) (.fork (.fork (.fork (.tip ([0x32631974854e54353accd8c])) (.tip
    ([0x3362e574854d54463ac8d8c]))) (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x3362c974654d54483ae4d8c])))) (.fork (.fork (.tip ([0x4662c973954d54483accd8c])) (.tip
    ([0x3362c974854d54463ae4d8c]))) (.tip ([0x32632173954d54463accd8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3262d573955214463accd8c])) (.tip ([0x3262cd73955214353b18d8c])))
    (.fork (.tip ([0x3262cd74854e54463ad4d8c])) (.tip ([0x3362c974854e54353b18d8c])))) (.fork (.fork
    (.tip ([0x4662d574854e54323accd8c])) (.tip ([0x4862d573954c94463accd8c]))) (.fork (.tip
    ([0x3362c973954d54483b18d8c])) (.tip ([0x3562c973354e54483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262d574854e54463accd8c])) (.tip ([0x3562c973954cd4483b18d8c]))) (.fork (.tip
    ([0x32632173954d54463accd8c])) (.tip ([0x32632173954d54333b18d8c])))) (.fork (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3262cd73955214353b18d8c]))) (.tip
    ([0x33631974854e54353ac8d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32631974854d54393accd8c])) (.tip ([0x3262cd74854d54393b18d8c]))) (.fork (.tip
    ([0x3262d574854cd4463ae4d8c])) (.tip ([0x3362d573954c94483b18d8c])))) (.fork (.fork (.tip
    ([0x3262cd74854d54393b18d8c])) (.tip ([0x3362c974854d54393b18d8c]))) (.fork (.tip
    ([0x3262cd74654e54483ad4d8c])) (.tip ([0x4862c973554e54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362e574854d54323b18d8c])) (.tip ([0x3362d573955214463ac8d8c]))) (.fork (.tip
    ([0x3962c974854d54463accd8c])) (.tip ([0x3262cd73554e54483b18d8c])))) (.fork (.fork (.tip
    ([0x4862c973954d54463accd8c])) (.tip ([0x3362c973954d54483b18d8c]))) (.tip
    ([0x33631973554e54483ac8d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x32631973955214353accd8c])) (.tip ([0x4662c974854d54393accd8c]))) (.fork (.tip
    ([0x3262e574854d54463accd8c])) (.tip ([0x3362c973554e54483b18d8c])))) (.fork (.fork (.tip
    ([0x4862e573254d54463accd8c])) (.tip ([0x3362c973954d54463b20d8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x4862c973954d54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262cd74854e54463ad4d8c])) (.tip ([0x3262d574854cd4463ae4d8c]))) (.fork (.tip
    ([0x3262d573955214333b18d8c])) (.tip ([0x3262e574854d54333b18d8c])))) (.fork (.fork (.tip
    ([0x4662c974854e54353accd8c])) (.tip ([0x32632173954d54463accd8c]))) (.tip
    ([0x3262d573955194483accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32631973955214353accd8c])) (.tip ([0x33632173954d54463ac8d8c]))) (.fork (.tip
    ([0x3362d573955194483ac8d8c])) (.tip ([0x3262d574854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x3362d574855194393ac8d8c])) (.tip ([0x32631974854d54393accd8c]))) (.tip
    ([0x32632173954d54463accd8c])))) (.fork (.fork (.fork (.tip ([0x4662d574854e54323accd8c])) (.tip
    ([0x3362c973954d54463b20d8c]))) (.fork (.tip ([0x32631974854e54353accd8c])) (.tip
    ([0x4662c973554e54483accd8c])))) (.fork (.fork (.tip ([0x3262d573955194483accd8c])) (.tip
    ([0x3262d574854e54333b18d8c]))) (.tip ([0x32632173954d54463accd8c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x33631974854e54353ac8d8c])) (.tip
    ([0x3262e574854d54463accd8c]))) (.fork (.tip ([0x32631973554e54483accd8c])) (.tip
    ([0x4662d573954c94483accd8c])))) (.fork (.fork (.tip ([0x3262e574654d54483accd8c])) (.tip
    ([0x3362c973554e54463b20d8c]))) (.fork (.tip ([0x3562c974654cd4483ae4d8c])) (.tip
    ([0x3362d573254e54483b18d8c]))))) (.fork (.fork (.fork (.tip ([0x4662d574854e54323accd8c]))
    (.tip ([0x3262cd74854d54393b18d8c]))) (.fork (.tip ([0x3362c974854e54463ad4d8c])) (.tip
    ([0x32632173954d54333b18d8c])))) (.fork (.fork (.tip ([0x3362d573955214463ac8d8c])) (.tip
    ([0x4662c973554e54483accd8c]))) (.tip ([0x3262cd74854d54393b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x32631973954d54483accd8c])) (.tip ([0x3262d573955194483accd8c]))) (.fork (.tip
    ([0x3262e574854d54333b18d8c])) (.tip ([0x3562c974854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x32632173554e54463accd8c])) (.tip ([0x3362d573954c94463b20d8c]))) (.fork (.tip
    ([0x32631973554e54483accd8c])) (.tip ([0x4862d573254e54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362c973955214463ad4d8c])) (.tip ([0x3262d573954cd4463b20d8c]))) (.fork (.tip
    ([0x3362c973954d54483b18d8c])) (.tip ([0x3562c974854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x4662c973554e54483accd8c])) (.tip ([0x4862c973554e54463accd8c]))) (.tip
    ([0x3362e574654d54483ac8d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262e574654d54483accd8c])) (.tip ([0x46632173554e54323accd8c]))) (.fork (.tip
    ([0x3562c973954cd4483b18d8c])) (.tip ([0x3362c973954d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573354e54463b20d8c])) (.tip ([0x3262d573955214463accd8c]))) (.fork (.tip
    ([0x3562c973955194483accd8c])) (.tip ([0x3362c973954d54483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262d573354e54463b20d8c])) (.tip ([0x3262d574854e54333b18d8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x3262e573354d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262cd74854e54353b18d8c])) (.tip ([0x3362d573254e54483b18d8c]))) (.tip
    ([0x3362e574854d54463ac8d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32631974854e54353accd8c])) (.tip ([0x3362c973954d54483b18d8c]))) (.fork (.tip
    ([0x3262d573954cd4483b18d8c])) (.tip ([0x3362d573954c94483b18d8c])))) (.fork (.fork (.tip
    ([0x3262cd74654e54483ad4d8c])) (.tip ([0x3362c974854d54463ae4d8c]))) (.tip
    ([0x32631973954d54483accd8c])))) (.fork (.fork (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x3362d574854e54463ac8d8c]))) (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x3362d573954c94483b18d8c])))) (.fork (.fork (.tip ([0x4662c973954d54483accd8c])) (.tip
    ([0x3362d574854c94463ae4d8c]))) (.tip ([0x3262d573955214463accd8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3262d574855194393accd8c])) (.tip ([0x33632173954d54323b18d8c])))
    (.fork (.tip ([0x3262cd73554e54483b18d8c])) (.tip ([0x3362d574854c94393b18d8c])))) (.fork (.fork
    (.tip ([0x4662e574854d54323accd8c])) (.tip ([0x3962c974854d54463accd8c]))) (.fork (.tip
    ([0x3362d574654c94483ae4d8c])) (.tip ([0x3562c973354e54483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3562c973354e54483b18d8c])) (.tip ([0x3262d573954cd4483b18d8c]))) (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x32632173554e54333b18d8c])))) (.fork (.fork (.tip
    ([0x4662c973955214353accd8c])) (.tip ([0x3262cd74854e54353b18d8c]))) (.tip
    ([0x32632173554e54333b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32631974854e54353accd8c])) (.tip ([0x3262d574854cd4393b18d8c]))) (.fork (.tip
    ([0x3262cd74854d54463ae4d8c])) (.tip ([0x3362c974654d54483ae4d8c])))) (.fork (.fork (.tip
    ([0x3262d574854cd4393b18d8c])) (.tip ([0x3962c973354d54463b20d8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x4862d573254e54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262d574854e54333b18d8c])) (.tip ([0x3262d573955214463accd8c]))) (.fork (.tip
    ([0x3262e574854d54463accd8c])) (.tip ([0x3262d573354e54483b18d8c])))) (.fork (.fork (.tip
    ([0x4862d573954c94463accd8c])) (.tip ([0x3362c973954d54483b18d8c]))) (.tip
    ([0x3362c973955194483ad4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262cd73955214353b18d8c])) (.tip ([0x3262d573955194483accd8c]))) (.fork (.tip
    ([0x3262cd74854e54463ad4d8c])) (.tip ([0x3962c973354d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573955214463accd8c])) (.tip ([0x4862e573254d54463accd8c]))) (.fork (.tip
    ([0x3562c973955194483accd8c])) (.tip ([0x4862c973954d54333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362e574854d54323b18d8c])) (.tip ([0x3262cd73955214353b18d8c]))) (.fork (.tip
    ([0x3962c974654d54483accd8c])) (.tip ([0x3262d573354e54483b18d8c])))) (.fork (.fork (.tip
    ([0x32631974854d54393accd8c])) (.tip ([0x3262e574854d54463accd8c]))) (.tip
    ([0x32631973954d54483accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x46632173954d54323accd8c])) (.tip ([0x3362d573955194483ac8d8c]))) (.fork (.tip
    ([0x3262d573354e54483b18d8c])) (.tip ([0x3262d574854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573354e54483b18d8c])) (.tip ([0x3262cd73554e54463b20d8c]))) (.tip
    ([0x3262e574854d54463accd8c])))) (.fork (.fork (.fork (.tip ([0x32631973955214353accd8c])) (.tip
    ([0x3362d573954c94463b20d8c]))) (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x4662c973554e54483accd8c])))) (.fork (.fork (.tip ([0x32631973954d54483accd8c])) (.tip
    ([0x3362c973954d54463b20d8c]))) (.tip ([0x3262d574854e54463accd8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3362c974855194393ad4d8c])) (.tip
    ([0x3262cd74854e54353b18d8c]))) (.fork (.tip ([0x4862d573254e54333b18d8c])) (.tip
    ([0x3262cd74654d54483ae4d8c])))) (.fork (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x3362c973954d54463b20d8c]))) (.fork (.tip ([0x3362d574654e54483ac8d8c])) (.tip
    ([0x3362d573954c94483b18d8c]))))) (.fork (.fork (.fork (.tip ([0x3562c974854e54333b18d8c]))
    (.tip ([0x3262cd74854e54353b18d8c]))) (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x3262d573955214333b18d8c])))) (.fork (.fork (.tip ([0x3362c973955214353b18d8c])) (.tip
    ([0x4862c973954d54333b18d8c]))) (.tip ([0x3262cd74854e54353b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3562c973955194483accd8c])) (.tip ([0x32632173954d54463accd8c]))) (.fork (.tip
    ([0x3262cd74854e54353b18d8c])) (.tip ([0x3362d573954c94483b18d8c])))) (.fork (.fork (.tip
    ([0x3262cd73955194483ad4d8c])) (.tip ([0x3362d573254e54463b20d8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x4862d573954c94333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262cd73554e54463b20d8c])) (.tip ([0x3262d574854e54463accd8c]))) (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3562c973955214333b18d8c])))) (.fork (.fork (.tip
    ([0x3962d574854c94463accd8c])) (.tip ([0x3362d574854c94393b18d8c]))) (.tip
    ([0x33631973954d54483ac8d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x3262cd74854d54463ae4d8c]))) (.fork (.tip
    ([0x3262d573954cd4463b20d8c])) (.tip ([0x3962d574654c94483accd8c])))) (.fork (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3262cd73954d54463b20d8c]))) (.fork (.tip
    ([0x3562c974654e54483accd8c])) (.tip ([0x3362c973554e54483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3962c973354d54463b20d8c])) (.tip ([0x32632173954d54333b18d8c]))) (.fork (.tip
    ([0x3562c974654e54483accd8c])) (.tip ([0x3262d573354e54483b18d8c])))) (.fork (.fork (.tip
    ([0x32631974854d54393accd8c])) (.tip ([0x3362c973954d54483b18d8c]))) (.tip
    ([0x32631973954d54483accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32631973554e54483accd8c])) (.tip ([0x3362c973554e54483b18d8c]))) (.fork (.tip
    ([0x3262cd74654e54483ad4d8c])) (.tip ([0x3362c973554e54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262e574854d54333b18d8c])) (.tip ([0x3362c974854d54463ae4d8c]))) (.tip
    ([0x32631973554e54483accd8c])))) (.fork (.fork (.fork (.tip ([0x46632173954d54323accd8c])) (.tip
    ([0x3362d574854c94463ae4d8c]))) (.fork (.tip ([0x3562c974854e54463accd8c])) (.tip
    ([0x3362c973954d54483b18d8c])))) (.fork (.fork (.tip ([0x4662c973554e54483accd8c])) (.tip
    ([0x3362d573954c94463b20d8c]))) (.tip ([0x32632173554e54463accd8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3562c973955194483accd8c])) (.tip ([0x33632173554e54323b18d8c])))
    (.fork (.tip ([0x3262cd73554e54463b20d8c])) (.tip ([0x3362c974854d54393b18d8c])))) (.fork (.fork
    (.tip ([0x4662d573955214323accd8c])) (.tip ([0x4862c973954d54463accd8c]))) (.fork (.tip
    ([0x3362c973954d54483b18d8c])) (.tip ([0x3562c973954cd4483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262d573955214463accd8c])) (.tip ([0x3262cd73554e54483b18d8c]))) (.fork (.tip
    ([0x3262d573955214463accd8c])) (.tip ([0x3262e573354d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3362c973955214353b18d8c]))) (.tip
    ([0x33631973955214353ac8d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262d574855194393accd8c])) (.tip ([0x3362c974854e54353b18d8c]))) (.fork (.tip
    ([0x3262cd74854d54463ae4d8c])) (.tip ([0x3362c973954d54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262cd74854e54463ad4d8c])) (.tip ([0x3362c973954d54483b18d8c]))) (.fork (.tip
    ([0x3262cd73955194483ad4d8c])) (.tip ([0x4862d573954c94333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362e573254d54483b18d8c])) (.tip ([0x3362c973955214463ad4d8c]))) (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3262d573354e54483b18d8c])))) (.fork (.fork (.tip
    ([0x4862c973554e54463accd8c])) (.tip ([0x3362d573254e54483b18d8c]))) (.tip
    ([0x3262d574854e54463accd8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3362d574854e54463ac8d8c])) (.tip ([0x4662c974854e54353accd8c]))) (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3962c974854d54333b18d8c])))) (.fork (.fork (.tip
    ([0x4862d573254e54463accd8c])) (.tip ([0x3362d573954c94463b20d8c]))) (.fork (.tip
    ([0x3262d573955194483accd8c])) (.tip ([0x4862d573954c94333b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3362e574854d54463ac8d8c])) (.tip ([0x3262d574854cd4463ae4d8c]))) (.fork (.tip
    ([0x3362d573955214323b18d8c])) (.tip ([0x3562c974854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x4662c973954d54483accd8c])) (.tip ([0x3262d573955214463accd8c]))) (.tip
    ([0x32632173954d54333b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x46632173554e54323accd8c])) (.tip ([0x33632173954d54463ac8d8c]))) (.fork (.tip
    ([0x3362c973955194483ad4d8c])) (.tip ([0x3262d574854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x3362d573955194483ac8d8c])) (.tip ([0x3262e574854d54463accd8c]))) (.tip
    ([0x3262d573955214463accd8c])))) (.fork (.fork (.fork (.tip ([0x3262d574654e54483accd8c])) (.tip
    ([0x3362d573254e54463b20d8c]))) (.fork (.tip ([0x4662d573254e54483accd8c])) (.tip
    ([0x3962c974654d54483accd8c])))) (.fork (.fork (.tip ([0x32631973554e54483accd8c])) (.tip
    ([0x3362d573954c94483b18d8c]))) (.tip ([0x3262d573955214463accd8c]))))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3262cd74855194393ad4d8c])) (.tip ([0x32631973954d54483accd8c]))) (.fork (.tip
    ([0x3262d574854e54333b18d8c])) (.tip ([0x3262d574854e54463accd8c])))) (.fork (.fork (.tip
    ([0x3262d573955214333b18d8c])) (.tip ([0x3262d574654e54483accd8c]))) (.fork (.tip
    ([0x3262d573954cd4483b18d8c])) (.tip ([0x3262cd73954d54483b18d8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262cd73954d54483b18d8c])) (.tip ([0x3262d573354e54463b20d8c]))) (.fork (.tip
    ([0x3262d573955194483accd8c])) (.tip ([0x3262e574854d54333b18d8c])))) (.fork (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3262d574854e54333b18d8c]))) (.tip
    ([0x3262e574654d54483accd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262d573955194483accd8c])) (.tip ([0x3262d574854e54333b18d8c]))) (.fork (.tip
    ([0x3262d573954cd4483b18d8c])) (.tip ([0x3262d574854e54463accd8c])))) (.fork (.fork (.tip
    ([0x3262d574854cd4393b18d8c])) (.tip ([0x3262d573955214463accd8c]))) (.tip
    ([0x3262cd74854d54393b18d8c])))) (.fork (.fork (.fork (.tip ([0x3262cd73954d54463b20d8c])) (.tip
    ([0x32632173954d54463accd8c]))) (.fork (.tip ([0x32631973554e54483accd8c])) (.tip
    ([0x3262e573354d54483b18d8c])))) (.fork (.fork (.tip ([0x3262cd73955214353b18d8c])) (.tip
    ([0x3262d574654e54483accd8c]))) (.tip ([0x3262e574854d54463accd8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3262cd74854d54393b18d8c])) (.tip ([0x32632173554e54463accd8c]))) (.fork
    (.tip ([0x3262e574854d54333b18d8c])) (.tip ([0x3262e574854d54333b18d8c])))) (.fork (.fork (.tip
    ([0x3262cd74854e54463ad4d8c])) (.tip ([0x3262e574854d54333b18d8c]))) (.tip
    ([0x3262d574654e54483accd8c])))) (.fork (.fork (.fork (.tip ([0x32631974854d54393accd8c])) (.tip
    ([0x3262d574654e54483accd8c]))) (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x3262e574854d54333b18d8c])))) (.fork (.fork (.tip ([0x3262d573955194483accd8c])) (.tip
    ([0x3262cd74854e54353b18d8c]))) (.tip ([0x3262d574854e54463accd8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3262cd73554e54463b20d8c])) (.tip ([0x32632173954d54463accd8c]))) (.fork (.tip
    ([0x3262cd73954d54483b18d8c])) (.tip ([0x3262d574854e54333b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573354e54483b18d8c])) (.tip ([0x3262d574854e54463accd8c]))) (.tip
    ([0x3262d574854e54463accd8c])))) (.fork (.fork (.fork (.tip ([0x32631974854d54393accd8c])) (.tip
    ([0x32632173954d54333b18d8c]))) (.fork (.tip ([0x3262d573955214463accd8c])) (.tip
    ([0x3262d574854e54463accd8c])))) (.fork (.fork (.tip ([0x3262d574654e54483accd8c])) (.tip
    ([0x3262d573354e54463b20d8c]))) (.tip ([0x32631974854e54353accd8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3262cd74854e54463ad4d8c])) (.tip ([0x3262e573354d54463b20d8c])))
    (.fork (.tip ([0x3262d573955214333b18d8c])) (.tip ([0x3262cd73954d54483b18d8c])))) (.fork (.fork
    (.tip ([0x32631973955214353accd8c])) (.tip ([0x32631973554e54483accd8c]))) (.fork (.tip
    ([0x32632173554e54463accd8c])) (.tip ([0x3262d574854e54463accd8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262d574854cd4393b18d8c])) (.tip ([0x32632173954d54463accd8c]))) (.fork (.tip
    ([0x3262d573955214333b18d8c])) (.tip ([0x3262e574854d54463accd8c])))) (.fork (.fork (.tip
    ([0x3262d574854e54333b18d8c])) (.tip ([0x32631973954d54483accd8c]))) (.tip
    ([0x3262cd73554e54483b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3262cd73955214353b18d8c])) (.tip ([0x3262e574854d54463accd8c]))) (.fork (.tip
    ([0x32631973954d54483accd8c])) (.tip ([0x3262cd74854d54393b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573955214333b18d8c])) (.tip ([0x3262d573954cd4463b20d8c]))) (.tip
    ([0x3262d573354e54483b18d8c])))) (.fork (.fork (.fork (.tip ([0x3262d573954cd4483b18d8c])) (.tip
    ([0x32631973954d54483accd8c]))) (.fork (.tip ([0x3262cd74854d54393b18d8c])) (.tip
    ([0x3262d574854e54333b18d8c])))) (.fork (.fork (.tip ([0x32631973955214353accd8c])) (.tip
    ([0x3262cd73954d54483b18d8c]))) (.tip ([0x3262cd74854d54393b18d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3262cd74654e54483ad4d8c])) (.tip ([0x3262d573954cd4463b20d8c]))) (.fork
    (.tip ([0x32631973554e54483accd8c])) (.tip ([0x32631974854e54353accd8c])))) (.fork (.fork (.tip
    ([0x3262cd73954d54463b20d8c])) (.tip ([0x32631973954d54483accd8c]))) (.tip
    ([0x3262d574654e54483accd8c])))) (.fork (.fork (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x3262e574854d54333b18d8c]))) (.fork (.tip ([0x3262e574854d54463accd8c])) (.tip
    ([0x3262cd73954d54483b18d8c])))) (.fork (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x32631974854d54393accd8c]))) (.tip ([0x32631973954d54483accd8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3262d573955194483accd8c])) (.tip ([0x3262d574855194393accd8c]))) (.fork (.tip
    ([0x3262d574854e54333b18d8c])) (.tip ([0x32632173954d54333b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573955214463accd8c])) (.tip ([0x3262d574854e54463accd8c]))) (.tip
    ([0x32632173554e54333b18d8c])))) (.fork (.fork (.fork (.tip ([0x32631974854e54353accd8c])) (.tip
    ([0x3262d574854e54463accd8c]))) (.fork (.tip ([0x3262d573955194483accd8c])) (.tip
    ([0x3262d573955214463accd8c])))) (.fork (.fork (.tip ([0x32631974854d54393accd8c])) (.tip
    ([0x3262d573354e54483b18d8c]))) (.tip ([0x3262d574654e54483accd8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3262cd73955194483ad4d8c])) (.tip
    ([0x3262d573955214463accd8c]))) (.fork (.tip ([0x3262d574854e54333b18d8c])) (.tip
    ([0x3262d573955214333b18d8c])))) (.fork (.fork (.tip ([0x3262e574654d54483accd8c])) (.tip
    ([0x32631973554e54483accd8c]))) (.fork (.tip ([0x3262d574854cd4463ae4d8c])) (.tip
    ([0x3262d574854e54463accd8c]))))) (.fork (.fork (.fork (.tip ([0x3262cd74854d54463ae4d8c]))
    (.tip ([0x3262d573955214333b18d8c]))) (.fork (.tip ([0x3262e573354d54483b18d8c])) (.tip
    ([0x3262e574854d54463accd8c])))) (.fork (.fork (.tip ([0x3262d574854e54333b18d8c])) (.tip
    ([0x3262d574854e54463accd8c]))) (.tip ([0x3262d574854cd4393b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3262d574855194393accd8c])) (.tip ([0x3262d574854e54333b18d8c]))) (.fork (.tip
    ([0x3262cd73554e54483b18d8c])) (.tip ([0x3262d573354e54483b18d8c])))) (.fork (.fork (.tip
    ([0x3262d573955194483accd8c])) (.tip ([0x3262d573955214463accd8c]))) (.tip
    ([0x32631973554e54483accd8c])))) (.fork (.fork (.fork (.tip ([0x3262d574654e54483accd8c])) (.tip
    ([0x32631974854e54353accd8c]))) (.fork (.tip ([0x3262d573955214463accd8c])) (.tip
    ([0x3262d574854e54463accd8c])))) (.fork (.fork (.tip ([0x3262cd73954d54483b18d8c])) (.tip
    ([0x32631973554e54483accd8c]))) (.tip ([0x3262e574654d54483accd8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3262cd73955214463ad4d8c])) (.tip ([0x3262d573954cd4483b18d8c]))) (.fork
    (.tip ([0x32631974854e54353accd8c])) (.tip ([0x32631973955214353accd8c])))) (.fork (.fork (.tip
    ([0x3262d574854cd4393b18d8c])) (.tip ([0x3262e573354d54483b18d8c]))) (.tip
    ([0x32631973954d54483accd8c])))) (.fork (.fork (.fork (.tip ([0x3262d573955194483accd8c])) (.tip
    ([0x3262d573354e54463b20d8c]))) (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x32631973554e54483accd8c])))) (.fork (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x3262d574854cd4463ae4d8c]))) (.tip ([0x3262d573955214463accd8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3262cd74654d54483ae4d8c])) (.tip ([0x3262d573955214463accd8c]))) (.fork (.tip
    ([0x32632173954d54333b18d8c])) (.tip ([0x32632173554e54463accd8c])))) (.fork (.fork (.tip
    ([0x3262d573955214333b18d8c])) (.tip ([0x3262e574854d54463accd8c]))) (.tip
    ([0x32632173954d54333b18d8c])))) (.fork (.fork (.fork (.tip ([0x32632173554e54333b18d8c])) (.tip
    ([0x3262e573354d54483b18d8c]))) (.fork (.tip ([0x32632173554e54463accd8c])) (.tip
    ([0x3262d574854e54463accd8c])))) (.fork (.fork (.tip ([0x3262cd74854e54353b18d8c])) (.tip
    ([0x3262e574854d54333b18d8c]))) (.tip ([0x3262d573954cd4483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3262d574855194393accd8c])) (.tip ([0x32632173954d54463accd8c])))
    (.fork (.tip ([0x3262d573354e54483b18d8c])) (.tip ([0x3262d574854e54463accd8c])))) (.fork (.fork
    (.tip ([0x3262d574854e54463accd8c])) (.tip ([0x3262d574854e54463accd8c]))) (.fork (.tip
    ([0x3262e574654d54483accd8c])) (.tip ([0x3262d574854e54463accd8c]))))) (.fork (.fork (.fork
    (.tip ([0x3262d574854e54463accd8c])) (.tip ([0x3262d573955214463accd8c]))) (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x3262d574654e54483accd8c])))) (.fork (.fork (.tip
    ([0x3262d574854cd4463ae4d8c])) (.tip ([0x32632173954d54463accd8c]))) (.tip
    ([0x3262d574854e54333b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x32632173554e54463accd8c])) (.tip ([0x3262d574854e54463accd8c]))) (.fork (.tip
    ([0x3262e574854d54463accd8c])) (.tip ([0x3262d573955214463accd8c])))) (.fork (.fork (.tip
    ([0x3262d573955214333b18d8c])) (.tip ([0x3262d574654e54483accd8c]))) (.tip
    ([0x3262d573954cd4463b20d8c])))) (.fork (.fork (.fork (.tip ([0x3262d574654cd4483ae4d8c])) (.tip
    ([0x3262d573954cd4463b20d8c]))) (.fork (.tip ([0x3262e574854d54463accd8c])) (.tip
    ([0x32632173954d54333b18d8c])))) (.fork (.fork (.tip ([0x3262d573955214333b18d8c])) (.tip
    ([0x3262d574854e54333b18d8c]))) (.tip ([0x3262d574854cd4463ae4d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3262d574855194393accd8c])) (.tip ([0x3262d573954cd4483b18d8c]))) (.fork
    (.tip ([0x3262d573354e54463b20d8c])) (.tip ([0x32632173954d54463accd8c])))) (.fork (.fork (.tip
    ([0x3262d574854e54463accd8c])) (.tip ([0x3262d573354e54483b18d8c]))) (.tip
    ([0x3262cd73955214353b18d8c])))) (.fork (.fork (.fork (.tip ([0x3262cd73554e54483b18d8c])) (.tip
    ([0x3262e574854d54463accd8c]))) (.fork (.tip ([0x3262d574854e54463accd8c])) (.tip
    ([0x32632173954d54333b18d8c])))) (.fork (.fork (.tip ([0x3262e574854d54333b18d8c])) (.tip
    ([0x3262d574854e54463accd8c]))) (.tip ([0x3262cd73954d54483b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3262cd74854e54353b18d8c])) (.tip ([0x32631974854e54353accd8c]))) (.fork (.tip
    ([0x3262d573955214463accd8c])) (.tip ([0x3262d574854e54463accd8c])))) (.fork (.fork (.tip
    ([0x3262d574654e54483accd8c])) (.tip ([0x32632173554e54463accd8c]))) (.tip
    ([0x32632173954d54463accd8c])))) (.fork (.fork (.fork (.tip ([0x3262d574854e54333b18d8c])) (.tip
    ([0x3262d573955214463accd8c]))) (.fork (.tip ([0x3262d573955214463accd8c])) (.tip
    ([0x32631974854e54353accd8c])))) (.fork (.fork (.tip ([0x3262cd74854d54463ae4d8c])) (.tip
    ([0x32632173554e54463accd8c]))) (.tip ([0x3262d573954cd4483b18d8c]))))))))) i)

end KnightMoveScan

end Knot
