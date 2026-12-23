/-
Data of the scan of the diagram with 38 crossings, part 17.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data16

/-!
# Data of the scan of the counterexample, part 17

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 29 to 30 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 29. -/
noncomputable def step29 : Step where
  points := [42, 59]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1d76e9504])) (.tip ([0x3a76e9504]))) (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3a76e9504])))) (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3876e9504])))) (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3876e9504]))) (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip
    ([0x1b76e9504]))))) (.fork (.fork (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x1d76e9504])))
    (.fork (.tip ([0x1b76e9504])) (.tip ([0x3a76e9504])))) (.fork (.fork (.tip ([0x3a76e9504]))
    (.tip ([0x1d76e9504]))) (.tip ([0x3876e9504])))) (.fork (.fork (.fork (.tip ([0x3876e9504]))
    (.tip ([0x3a76e9504]))) (.tip ([0x1b76e9504]))) (.fork (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3876e9504]))) (.tip ([0x3a76e9504])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.fork (.tip ([0x1b76e9504])) (.tip ([0x3876e9504]))))
    (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x3a76e9504])))) (.fork
    (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x3a76e9504]))) (.fork
    (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x1b76e9504]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1d76e9504])) (.tip ([0x3a76e9504]))) (.fork (.tip ([0x3a76e9504])) (.tip
    ([0x3a76e9504])))) (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3a76e9504])))) (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3876e9504]))) (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3a76e9504]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3876e9504])) (.tip
    ([0x1d76e9504]))) (.fork (.tip ([0x1d76e9504])) (.tip ([0x3a76e9504])))) (.fork (.fork (.tip
    ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x1d76e9504])))) (.fork (.fork (.fork (.tip
    ([0x1d76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3a76e9504]))) (.fork (.fork (.tip
    ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x3876e9504]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d76e9504])) (.tip ([0x3a76e9504]))) (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3a76e9504])))) (.fork (.fork (.tip ([0x1d76e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x1b76e9504])))) (.fork (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x1b76e9504]))) (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3876e9504])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3876e9504]))) (.fork (.tip ([0x1b76e9504])) (.tip ([0x1d76e9504])))) (.fork (.fork (.tip
    ([0x3876e9504])) (.tip ([0x1b76e9504]))) (.tip ([0x3876e9504])))) (.fork (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x1b76e9504]))) (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x1b76e9504]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3876e9504])) (.tip ([0x1b76e9504]))) (.tip ([0x1b76e9504]))) (.fork (.fork (.tip
    ([0x1b76e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x3a76e9504])))) (.fork (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x1d76e9504]))) (.tip ([0x1b76e9504]))) (.fork (.fork (.tip
    ([0x1d76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3a76e9504])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3876e9504]))) (.fork (.tip
    ([0x3876e9504])) (.tip ([0x3876e9504])))) (.fork (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3876e9504]))) (.tip ([0x1b76e9504])))) (.fork (.fork (.fork (.tip ([0x1b76e9504])) (.tip
    ([0x3876e9504]))) (.tip ([0x3876e9504]))) (.fork (.fork (.tip ([0x3a76e9504])) (.tip
    ([0x1d76e9504]))) (.tip ([0x1b76e9504]))))) (.fork (.fork (.fork (.fork (.tip ([0x3a76e9504]))
    (.tip ([0x3a76e9504]))) (.fork (.tip ([0x1b76e9504])) (.tip ([0x3a76e9504])))) (.fork (.fork
    (.tip ([0x3a76e9504])) (.tip ([0x1d76e9504]))) (.tip ([0x3a76e9504])))) (.fork (.fork (.fork
    (.tip ([0x3876e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3876e9504]))) (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x1d76e9504]))) (.tip ([0x3a76e9504])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1b76e9504])) (.tip ([0x3a76e9504]))) (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3a76e9504])))) (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3876e9504]))) (.tip
    ([0x1b76e9504])))) (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip
    ([0x3a76e9504]))) (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip
    ([0x3876e9504]))))) (.fork (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504])))
    (.tip ([0x1b76e9504]))) (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip
    ([0x3876e9504])))) (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3876e9504]))) (.fork (.fork (.tip ([0x1b76e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3a76e9504]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip
    ([0x3a76e9504]))) (.fork (.tip ([0x3876e9504])) (.tip ([0x3a76e9504])))) (.fork (.fork (.tip
    ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x1b76e9504])))) (.fork (.fork (.fork (.tip
    ([0x1d76e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x3a76e9504]))) (.fork (.fork (.tip
    ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x3a76e9504]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d76e9504])) (.tip ([0x1b76e9504]))) (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3a76e9504])))) (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3a76e9504])))) (.fork (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3876e9504]))) (.tip
    ([0x3876e9504]))) (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3876e9504])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3a76e9504]))) (.fork (.tip ([0x1b76e9504])) (.tip ([0x1d76e9504])))) (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x3a76e9504])))) (.fork (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3876e9504]))) (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3a76e9504]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3876e9504]))) (.fork (.fork (.tip
    ([0x3876e9504])) (.tip ([0x3876e9504]))) (.tip ([0x1b76e9504])))) (.fork (.fork (.fork (.tip
    ([0x1b76e9504])) (.tip ([0x1d76e9504]))) (.tip ([0x3876e9504]))) (.fork (.fork (.tip
    ([0x3876e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3a76e9504]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3a76e9504])))) (.fork (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3876e9504]))) (.tip ([0x1b76e9504])))) (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip
    ([0x3876e9504]))) (.tip ([0x3876e9504]))) (.fork (.fork (.tip ([0x3a76e9504])) (.tip
    ([0x3a76e9504]))) (.tip ([0x3876e9504]))))) (.fork (.fork (.fork (.fork (.tip ([0x3a76e9504]))
    (.tip ([0x1d76e9504]))) (.fork (.tip ([0x1b76e9504])) (.tip ([0x3a76e9504])))) (.fork (.fork
    (.tip ([0x1d76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3a76e9504])))) (.fork (.fork (.fork
    (.tip ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x1d76e9504]))) (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3a76e9504])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.fork (.tip ([0x1b76e9504])) (.tip
    ([0x3876e9504])))) (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x1b76e9504])))) (.fork (.fork (.fork (.tip ([0x1d76e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3a76e9504]))) (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3876e9504]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d76e9504])) (.tip ([0x3a76e9504])))
    (.fork (.tip ([0x3876e9504])) (.tip ([0x3876e9504])))) (.fork (.fork (.tip ([0x1d76e9504]))
    (.tip ([0x3a76e9504]))) (.tip ([0x3876e9504])))) (.fork (.fork (.fork (.tip ([0x3a76e9504]))
    (.tip ([0x3a76e9504]))) (.tip ([0x3876e9504]))) (.fork (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3876e9504]))) (.tip ([0x3a76e9504]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d76e9504])) (.tip ([0x3876e9504]))) (.fork (.tip ([0x3a76e9504])) (.tip ([0x3876e9504]))))
    (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3876e9504]))) (.tip ([0x1b76e9504])))) (.fork
    (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3876e9504]))) (.fork
    (.fork (.tip ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x3a76e9504]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1d76e9504])) (.tip ([0x3876e9504]))) (.fork (.tip ([0x1b76e9504])) (.tip
    ([0x3876e9504])))) (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3876e9504])))) (.fork (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3876e9504]))) (.tip
    ([0x3876e9504]))) (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip
    ([0x1b76e9504])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip
    ([0x3a76e9504]))) (.fork (.tip ([0x1b76e9504])) (.tip ([0x3876e9504])))) (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x1b76e9504]))) (.tip ([0x3a76e9504])))) (.fork (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x1b76e9504]))) (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3876e9504]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3876e9504]))) (.fork (.fork (.tip
    ([0x1b76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3a76e9504])))) (.fork (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x1b76e9504]))) (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3a76e9504])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.fork (.tip
    ([0x3876e9504])) (.tip ([0x3a76e9504])))) (.fork (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3a76e9504]))) (.tip ([0x1d76e9504])))) (.fork (.fork (.fork (.tip ([0x1b76e9504])) (.tip
    ([0x3876e9504]))) (.tip ([0x3876e9504]))) (.fork (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3a76e9504]))) (.tip ([0x1b76e9504]))))) (.fork (.fork (.fork (.fork (.tip ([0x3876e9504]))
    (.tip ([0x3876e9504]))) (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504])))) (.fork (.fork
    (.tip ([0x1d76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3876e9504])))) (.fork (.fork (.fork
    (.tip ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x1b76e9504]))) (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x1d76e9504]))) (.tip ([0x3a76e9504])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1b76e9504])) (.tip ([0x1d76e9504]))) (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3a76e9504])))) (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3876e9504]))) (.tip
    ([0x1b76e9504])))) (.fork (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3876e9504]))) (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3876e9504]))))) (.fork (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3876e9504])))
    (.tip ([0x1b76e9504]))) (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3a76e9504])))) (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip
    ([0x1b76e9504]))) (.fork (.fork (.tip ([0x1b76e9504])) (.tip ([0x3876e9504]))) (.tip
    ([0x3a76e9504]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip
    ([0x3a76e9504]))) (.fork (.tip ([0x3876e9504])) (.tip ([0x3876e9504])))) (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3a76e9504])))) (.fork (.fork (.fork (.tip
    ([0x1d76e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x3876e9504]))) (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x1b76e9504]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d76e9504])) (.tip ([0x3a76e9504]))) (.fork (.tip ([0x3876e9504])) (.tip
    ([0x3876e9504])))) (.fork (.fork (.tip ([0x1d76e9504])) (.tip ([0x1d76e9504]))) (.tip
    ([0x3a76e9504])))) (.fork (.fork (.fork (.tip ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip
    ([0x3876e9504]))) (.fork (.fork (.tip ([0x3a76e9504])) (.tip ([0x3876e9504]))) (.tip
    ([0x3876e9504])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3a76e9504])) (.tip
    ([0x3a76e9504]))) (.fork (.tip ([0x3876e9504])) (.tip ([0x3876e9504])))) (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x3876e9504])))) (.fork (.fork (.fork (.tip
    ([0x3876e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x1b76e9504]))) (.fork (.fork (.tip
    ([0x3876e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3876e9504]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3a76e9504])) (.tip ([0x1b76e9504]))) (.tip ([0x3876e9504]))) (.fork (.fork (.tip
    ([0x3a76e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x3876e9504])))) (.fork (.fork (.fork (.tip
    ([0x1b76e9504])) (.tip ([0x3a76e9504]))) (.tip ([0x1b76e9504]))) (.fork (.fork (.tip
    ([0x1b76e9504])) (.tip ([0x3876e9504]))) (.tip ([0x3876e9504])))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d76ed504])) (.tip ([0x3b76ed504]))) (.fork
    (.tip ([0x3876ed504])) (.tip ([0x3b76ed504])))) (.fork (.fork (.tip ([0x3876ed504])) (.tip
    ([0x3b76ed504]))) (.tip ([0x3876ed504])))) (.fork (.fork (.fork (.tip ([0x3b76ed504])) (.tip
    ([0x3b76ed504]))) (.tip ([0x3876ed504]))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip
    ([0x3876ed504]))) (.tip ([0x1b76ed504]))))) (.fork (.fork (.fork (.fork (.tip ([0x3876ed504]))
    (.tip ([0x1d76ed504]))) (.fork (.tip ([0x1b76ed504])) (.tip ([0x3b76ed504])))) (.fork (.fork
    (.tip ([0x3b76ed504])) (.tip ([0x1d76ed504]))) (.tip ([0x3876ed504])))) (.fork (.fork (.fork
    (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x1b76ed504]))) (.fork (.fork (.tip
    ([0x3876ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3b76ed504])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.fork (.tip ([0x1b76ed504])) (.tip
    ([0x3876ed504])))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3b76ed504])))) (.fork (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3b76ed504]))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x1b76ed504]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d76ed504])) (.tip ([0x3b76ed504])))
    (.fork (.tip ([0x3b76ed504])) (.tip ([0x3b76ed504])))) (.fork (.fork (.tip ([0x3876ed504]))
    (.tip ([0x3b76ed504]))) (.tip ([0x3b76ed504])))) (.fork (.fork (.fork (.tip ([0x3b76ed504]))
    (.tip ([0x3b76ed504]))) (.tip ([0x3876ed504]))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip
    ([0x3b76ed504]))) (.tip ([0x3b76ed504]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3876ed504])) (.tip ([0x1d76ed504]))) (.fork (.tip ([0x1d76ed504])) (.tip ([0x3b76ed504]))))
    (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x1d76ed504])))) (.fork
    (.fork (.fork (.tip ([0x1d76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3b76ed504]))) (.fork
    (.fork (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x3876ed504]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1d76ed504])) (.tip ([0x3b76ed504]))) (.fork (.tip ([0x3876ed504])) (.tip
    ([0x3b76ed504])))) (.fork (.fork (.tip ([0x1d76ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x1b76ed504])))) (.fork (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x1b76ed504]))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3876ed504])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3876ed504])) (.tip
    ([0x3876ed504]))) (.fork (.tip ([0x1b76ed504])) (.tip ([0x1d76ed504])))) (.fork (.fork (.tip
    ([0x3876ed504])) (.tip ([0x1b76ed504]))) (.tip ([0x3876ed504])))) (.fork (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x1b76ed504]))) (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x1b76ed504]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3876ed504])) (.tip ([0x1b76ed504]))) (.tip ([0x1b76ed504]))) (.fork (.fork (.tip
    ([0x1b76ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x3b76ed504])))) (.fork (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x1d76ed504]))) (.tip ([0x1b76ed504]))) (.fork (.fork (.tip
    ([0x1d76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3b76ed504])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3876ed504]))) (.fork (.tip
    ([0x3876ed504])) (.tip ([0x3876ed504])))) (.fork (.fork (.tip ([0x3876ed504])) (.tip
    ([0x3876ed504]))) (.tip ([0x1b76ed504])))) (.fork (.fork (.fork (.tip ([0x1b76ed504])) (.tip
    ([0x3876ed504]))) (.tip ([0x3876ed504]))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip
    ([0x1d76ed504]))) (.tip ([0x1b76ed504]))))) (.fork (.fork (.fork (.fork (.tip ([0x3b76ed504]))
    (.tip ([0x3b76ed504]))) (.fork (.tip ([0x1b76ed504])) (.tip ([0x3b76ed504])))) (.fork (.fork
    (.tip ([0x3b76ed504])) (.tip ([0x1d76ed504]))) (.tip ([0x3b76ed504])))) (.fork (.fork (.fork
    (.tip ([0x3876ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3876ed504]))) (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x1d76ed504]))) (.tip ([0x3b76ed504])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1b76ed504])) (.tip ([0x3b76ed504]))) (.fork (.tip ([0x3876ed504])) (.tip
    ([0x3b76ed504])))) (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3876ed504]))) (.tip
    ([0x1b76ed504])))) (.fork (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip
    ([0x3b76ed504]))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip
    ([0x3876ed504]))))) (.fork (.fork (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3b76ed504])))
    (.tip ([0x1b76ed504]))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip
    ([0x3876ed504])))) (.fork (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3876ed504]))) (.fork (.fork (.tip ([0x1b76ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3b76ed504]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3b76ed504])) (.tip
    ([0x3b76ed504]))) (.fork (.tip ([0x3876ed504])) (.tip ([0x3b76ed504])))) (.fork (.fork (.tip
    ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x1b76ed504])))) (.fork (.fork (.fork (.tip
    ([0x1d76ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x3b76ed504]))) (.fork (.fork (.tip
    ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x3b76ed504]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d76ed504])) (.tip ([0x1b76ed504]))) (.fork (.tip ([0x3876ed504])) (.tip
    ([0x3b76ed504])))) (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3b76ed504])))) (.fork (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3876ed504]))) (.tip
    ([0x3876ed504]))) (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3876ed504])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3876ed504])) (.tip
    ([0x3b76ed504]))) (.fork (.tip ([0x1b76ed504])) (.tip ([0x1d76ed504])))) (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x3b76ed504])))) (.fork (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3876ed504]))) (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3b76ed504]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3876ed504]))) (.fork (.fork (.tip
    ([0x3876ed504])) (.tip ([0x3876ed504]))) (.tip ([0x1b76ed504])))) (.fork (.fork (.fork (.tip
    ([0x1b76ed504])) (.tip ([0x1d76ed504]))) (.tip ([0x3876ed504]))) (.fork (.fork (.tip
    ([0x3876ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3b76ed504]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3b76ed504])))) (.fork (.fork (.tip ([0x3876ed504])) (.tip
    ([0x3876ed504]))) (.tip ([0x1b76ed504])))) (.fork (.fork (.fork (.tip ([0x3b76ed504])) (.tip
    ([0x3876ed504]))) (.tip ([0x3876ed504]))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip
    ([0x3b76ed504]))) (.tip ([0x3876ed504]))))) (.fork (.fork (.fork (.fork (.tip ([0x3b76ed504]))
    (.tip ([0x1d76ed504]))) (.fork (.tip ([0x1b76ed504])) (.tip ([0x3b76ed504])))) (.fork (.fork
    (.tip ([0x1d76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3b76ed504])))) (.fork (.fork (.fork
    (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x1d76ed504]))) (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3b76ed504])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.fork (.tip ([0x1b76ed504])) (.tip
    ([0x3876ed504])))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x1b76ed504])))) (.fork (.fork (.fork (.tip ([0x1d76ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3b76ed504]))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3876ed504]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d76ed504])) (.tip ([0x3b76ed504])))
    (.fork (.tip ([0x3876ed504])) (.tip ([0x3876ed504])))) (.fork (.fork (.tip ([0x1d76ed504]))
    (.tip ([0x3b76ed504]))) (.tip ([0x3876ed504])))) (.fork (.fork (.fork (.tip ([0x3b76ed504]))
    (.tip ([0x3b76ed504]))) (.tip ([0x3876ed504]))) (.fork (.fork (.tip ([0x3876ed504])) (.tip
    ([0x3876ed504]))) (.tip ([0x3b76ed504]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d76ed504])) (.tip ([0x3876ed504]))) (.fork (.tip ([0x3b76ed504])) (.tip ([0x3876ed504]))))
    (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3876ed504]))) (.tip ([0x1b76ed504])))) (.fork
    (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3876ed504]))) (.fork
    (.fork (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x3b76ed504]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1d76ed504])) (.tip ([0x3876ed504]))) (.fork (.tip ([0x1b76ed504])) (.tip
    ([0x3876ed504])))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3876ed504])))) (.fork (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3876ed504]))) (.tip
    ([0x3876ed504]))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip
    ([0x1b76ed504])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3b76ed504])) (.tip
    ([0x3b76ed504]))) (.fork (.tip ([0x1b76ed504])) (.tip ([0x3876ed504])))) (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x1b76ed504]))) (.tip ([0x3b76ed504])))) (.fork (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x1b76ed504]))) (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3876ed504]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3876ed504]))) (.fork (.fork (.tip
    ([0x1b76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3b76ed504])))) (.fork (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x1b76ed504]))) (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3b76ed504])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.fork (.tip
    ([0x3876ed504])) (.tip ([0x3b76ed504])))) (.fork (.fork (.tip ([0x3876ed504])) (.tip
    ([0x3b76ed504]))) (.tip ([0x1d76ed504])))) (.fork (.fork (.fork (.tip ([0x1b76ed504])) (.tip
    ([0x3876ed504]))) (.tip ([0x3876ed504]))) (.fork (.fork (.tip ([0x3876ed504])) (.tip
    ([0x3b76ed504]))) (.tip ([0x1b76ed504]))))) (.fork (.fork (.fork (.fork (.tip ([0x3876ed504]))
    (.tip ([0x3876ed504]))) (.fork (.tip ([0x3b76ed504])) (.tip ([0x3b76ed504])))) (.fork (.fork
    (.tip ([0x1d76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3876ed504])))) (.fork (.fork (.fork
    (.tip ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x1b76ed504]))) (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x1d76ed504]))) (.tip ([0x3b76ed504])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1b76ed504])) (.tip ([0x1d76ed504]))) (.fork (.tip ([0x3876ed504])) (.tip
    ([0x3b76ed504])))) (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3876ed504]))) (.tip
    ([0x1b76ed504])))) (.fork (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3876ed504]))) (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3876ed504]))))) (.fork (.fork (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3876ed504])))
    (.tip ([0x1b76ed504]))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3b76ed504])))) (.fork (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip
    ([0x1b76ed504]))) (.fork (.fork (.tip ([0x1b76ed504])) (.tip ([0x3876ed504]))) (.tip
    ([0x3b76ed504]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3b76ed504])) (.tip
    ([0x3b76ed504]))) (.fork (.tip ([0x3876ed504])) (.tip ([0x3876ed504])))) (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3b76ed504])))) (.fork (.fork (.fork (.tip
    ([0x1d76ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x3876ed504]))) (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x1b76ed504]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d76ed504])) (.tip ([0x3b76ed504]))) (.fork (.tip ([0x3876ed504])) (.tip
    ([0x3876ed504])))) (.fork (.fork (.tip ([0x1d76ed504])) (.tip ([0x1d76ed504]))) (.tip
    ([0x3b76ed504])))) (.fork (.fork (.fork (.tip ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip
    ([0x3876ed504]))) (.fork (.fork (.tip ([0x3b76ed504])) (.tip ([0x3876ed504]))) (.tip
    ([0x3876ed504])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3b76ed504])) (.tip
    ([0x3b76ed504]))) (.fork (.tip ([0x3876ed504])) (.tip ([0x3876ed504])))) (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x3876ed504])))) (.fork (.fork (.fork (.tip
    ([0x3876ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x1b76ed504]))) (.fork (.fork (.tip
    ([0x3876ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3876ed504]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3b76ed504])) (.tip ([0x1b76ed504]))) (.tip ([0x3876ed504]))) (.fork (.fork (.tip
    ([0x3b76ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x3876ed504])))) (.fork (.fork (.fork (.tip
    ([0x1b76ed504])) (.tip ([0x3b76ed504]))) (.tip ([0x1b76ed504]))) (.fork (.fork (.tip
    ([0x1b76ed504])) (.tip ([0x3876ed504]))) (.tip ([0x3876ed504]))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 603)) (.fork (.tip 312) (.tip 922))) (.fork (.fork (.tip 154) (.tip 765)) (.tip 449)))
    (.fork (.fork (.fork (.tip 77) (.tip 684)) (.tip 380)) (.fork (.fork (.tip 230) (.tip 845))
    (.tip 525)))) (.fork (.fork (.fork (.fork (.tip 38) (.tip 646)) (.fork (.tip 346) (.tip 961)))
    (.fork (.fork (.tip 192) (.tip 805)) (.tip 485))) (.fork (.fork (.fork (.tip 115) (.tip 725))
    (.tip 417)) (.fork (.fork (.tip 272) (.tip 886)) (.tip 560))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 20) (.tip 624)) (.fork (.tip 330) (.tip 943))) (.fork (.fork (.tip 171) (.tip 785))
    (.tip 466))) (.fork (.fork (.fork (.tip 95) (.tip 703)) (.tip 398)) (.fork (.fork (.tip 250)
    (.tip 866)) (.tip 543)))) (.fork (.fork (.fork (.fork (.tip 56) (.tip 665)) (.fork (.tip 363)
    (.tip 983))) (.fork (.fork (.tip 211) (.tip 824)) (.tip 505))) (.fork (.fork (.fork (.tip 132)
    (.tip 745)) (.tip 433)) (.fork (.fork (.tip 294) (.tip 904)) (.tip 580)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 10) (.tip 614)) (.fork (.tip 321) (.tip 933))) (.fork (.fork
    (.tip 162) (.tip 775)) (.tip 457))) (.fork (.fork (.fork (.tip 87) (.tip 693)) (.tip 388))
    (.fork (.fork (.tip 241) (.tip 855)) (.tip 533)))) (.fork (.fork (.fork (.fork (.tip 48) (.tip
    655)) (.fork (.tip 355) (.tip 973))) (.fork (.fork (.tip 202) (.tip 813)) (.tip 495))) (.fork
    (.fork (.fork (.tip 124) (.tip 735)) (.tip 425)) (.fork (.fork (.tip 283) (.tip 894)) (.tip
    572))))) (.fork (.fork (.fork (.fork (.fork (.tip 28) (.tip 635)) (.fork (.tip 338) (.tip 953)))
    (.fork (.fork (.tip 181) (.tip 795)) (.tip 475))) (.fork (.fork (.fork (.tip 104) (.tip 714))
    (.tip 409)) (.fork (.fork (.tip 261) (.tip 877)) (.tip 551)))) (.fork (.fork (.fork (.fork (.tip
    66) (.tip 676)) (.tip 372)) (.fork (.fork (.tip 221) (.tip 835)) (.tip 515))) (.fork (.fork
    (.fork (.tip 144) (.tip 756)) (.tip 441)) (.fork (.fork (.tip 303) (.tip 914)) (.tip 592)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip 609)) (.fork (.tip 317) (.tip
    928))) (.fork (.fork (.tip 158) (.tip 770)) (.tip 453))) (.fork (.fork (.fork (.tip 83) (.tip
    689)) (.tip 384)) (.fork (.fork (.tip 236) (.tip 850)) (.tip 529)))) (.fork (.fork (.fork (.fork
    (.tip 43) (.tip 650)) (.fork (.tip 350) (.tip 967))) (.fork (.fork (.tip 197) (.tip 809)) (.tip
    490))) (.fork (.fork (.fork (.tip 119) (.tip 731)) (.tip 421)) (.fork (.fork (.tip 277) (.tip
    890)) (.tip 566))))) (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 630)) (.fork (.tip 334)
    (.tip 947))) (.fork (.fork (.tip 177) (.tip 791)) (.tip 471))) (.fork (.fork (.fork (.tip 99)
    (.tip 709)) (.tip 404)) (.fork (.fork (.tip 256) (.tip 872)) (.tip 547)))) (.fork (.fork (.fork
    (.fork (.tip 60) (.tip 671)) (.tip 368)) (.fork (.fork (.tip 215) (.tip 830)) (.tip 510)))
    (.fork (.fork (.fork (.tip 138) (.tip 751)) (.tip 437)) (.fork (.fork (.tip 299) (.tip 909))
    (.tip 586)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip 618)) (.fork (.tip
    326) (.tip 938))) (.fork (.fork (.tip 166) (.tip 780)) (.tip 461))) (.fork (.fork (.fork (.tip
    91) (.tip 697)) (.tip 393)) (.fork (.fork (.tip 245) (.tip 861)) (.tip 538)))) (.fork (.fork
    (.fork (.fork (.tip 52) (.tip 660)) (.fork (.tip 359) (.tip 978))) (.fork (.fork (.tip 207)
    (.tip 819)) (.tip 499))) (.fork (.fork (.fork (.tip 128) (.tip 740)) (.tip 429)) (.fork (.fork
    (.tip 289) (.tip 899)) (.tip 576))))) (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 640))
    (.fork (.tip 342) (.tip 957))) (.fork (.fork (.tip 186) (.tip 799)) (.tip 480))) (.fork (.fork
    (.fork (.tip 110) (.tip 720)) (.tip 413)) (.fork (.fork (.tip 267) (.tip 882)) (.tip 555))))
    (.fork (.fork (.fork (.fork (.tip 71) (.tip 680)) (.tip 376)) (.fork (.fork (.tip 225) (.tip
    840)) (.tip 521))) (.fork (.fork (.fork (.tip 150) (.tip 760)) (.tip 445)) (.fork (.fork (.tip
    308) (.tip 918)) (.tip 598)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    2) (.tip 606)) (.fork (.tip 314) (.tip 925))) (.fork (.fork (.tip 156) (.tip 768)) (.tip 451)))
    (.fork (.fork (.fork (.tip 80) (.tip 687)) (.tip 382)) (.fork (.fork (.tip 233) (.tip 847))
    (.tip 527)))) (.fork (.fork (.fork (.fork (.tip 40) (.tip 648)) (.fork (.tip 348) (.tip 964)))
    (.fork (.fork (.tip 195) (.tip 807)) (.tip 487))) (.fork (.fork (.fork (.tip 117) (.tip 728))
    (.tip 419)) (.fork (.fork (.tip 274) (.tip 888)) (.tip 563))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 22) (.tip 627)) (.fork (.tip 332) (.tip 945))) (.fork (.fork (.tip 174) (.tip 788))
    (.tip 469))) (.fork (.fork (.fork (.tip 97) (.tip 706)) (.tip 401)) (.fork (.fork (.tip 253)
    (.tip 869)) (.tip 545)))) (.fork (.fork (.fork (.fork (.tip 58) (.tip 668)) (.fork (.tip 366)
    (.tip 986))) (.fork (.fork (.tip 213) (.tip 827)) (.tip 508))) (.fork (.fork (.fork (.tip 135)
    (.tip 748)) (.tip 435)) (.fork (.fork (.tip 297) (.tip 907)) (.tip 583)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 12) (.tip 616)) (.fork (.tip 323) (.tip 936))) (.fork (.fork
    (.tip 164) (.tip 778)) (.tip 459))) (.fork (.fork (.fork (.tip 89) (.tip 695)) (.tip 391))
    (.fork (.fork (.tip 243) (.tip 858)) (.tip 535)))) (.fork (.fork (.fork (.fork (.tip 50) (.tip
    658)) (.fork (.tip 357) (.tip 976))) (.fork (.fork (.tip 204) (.tip 816)) (.tip 497))) (.fork
    (.fork (.fork (.tip 126) (.tip 738)) (.tip 427)) (.fork (.fork (.tip 286) (.tip 897)) (.tip
    574))))) (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip 637)) (.fork (.tip 340) (.tip 955)))
    (.fork (.fork (.tip 183) (.tip 797)) (.tip 477))) (.fork (.fork (.fork (.tip 107) (.tip 717))
    (.tip 411)) (.fork (.fork (.tip 264) (.tip 880)) (.tip 553)))) (.fork (.fork (.fork (.fork (.tip
    68) (.tip 678)) (.tip 374)) (.fork (.fork (.tip 223) (.tip 838)) (.tip 518))) (.fork (.fork
    (.fork (.tip 147) (.tip 758)) (.tip 443)) (.fork (.fork (.tip 305) (.tip 916)) (.tip 595)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7) (.tip 611)) (.fork (.tip 319) (.tip
    930))) (.fork (.fork (.tip 160) (.tip 772)) (.tip 455))) (.fork (.fork (.fork (.tip 85) (.tip
    691)) (.tip 386)) (.fork (.fork (.tip 239) (.tip 852)) (.tip 531)))) (.fork (.fork (.fork (.fork
    (.tip 46) (.tip 653)) (.fork (.tip 352) (.tip 970))) (.fork (.fork (.tip 200) (.tip 811)) (.tip
    493))) (.fork (.fork (.fork (.tip 121) (.tip 733)) (.tip 423)) (.fork (.fork (.tip 280) (.tip
    892)) (.tip 569))))) (.fork (.fork (.fork (.fork (.fork (.tip 26) (.tip 633)) (.fork (.tip 336)
    (.tip 950))) (.fork (.fork (.tip 179) (.tip 793)) (.tip 473))) (.fork (.fork (.fork (.tip 102)
    (.tip 711)) (.tip 407)) (.fork (.fork (.tip 259) (.tip 874)) (.tip 549)))) (.fork (.fork (.fork
    (.fork (.tip 63) (.tip 674)) (.tip 370)) (.fork (.fork (.tip 218) (.tip 832)) (.tip 512)))
    (.fork (.fork (.fork (.tip 141) (.tip 754)) (.tip 439)) (.fork (.fork (.tip 301) (.tip 912))
    (.tip 589)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 17) (.tip 621)) (.fork (.tip
    328) (.tip 941))) (.fork (.fork (.tip 168) (.tip 783)) (.tip 463))) (.fork (.fork (.fork (.tip
    93) (.tip 700)) (.tip 396)) (.fork (.fork (.tip 247) (.tip 864)) (.tip 541)))) (.fork (.fork
    (.fork (.fork (.tip 54) (.tip 662)) (.fork (.tip 361) (.tip 981))) (.fork (.fork (.tip 209)
    (.tip 822)) (.tip 502))) (.fork (.fork (.fork (.tip 130) (.tip 742)) (.tip 431)) (.fork (.fork
    (.tip 291) (.tip 902)) (.tip 578))))) (.fork (.fork (.fork (.fork (.fork (.tip 35) (.tip 643))
    (.fork (.tip 344) (.tip 959))) (.fork (.fork (.tip 189) (.tip 802)) (.tip 483))) (.fork (.fork
    (.fork (.tip 113) (.tip 722)) (.tip 415)) (.fork (.fork (.tip 270) (.tip 884)) (.tip 558))))
    (.fork (.fork (.fork (.fork (.tip 74) (.tip 682)) (.tip 378)) (.fork (.fork (.tip 227) (.tip
    842)) (.tip 523))) (.fork (.fork (.fork (.tip 152) (.tip 762)) (.tip 447)) (.fork (.fork (.tip
    310) (.tip 920)) (.tip 601))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 1) (.tip 604)) (.fork (.tip 313) (.tip 923))) (.fork (.fork (.tip 155) (.tip 766))
    (.tip 450))) (.fork (.fork (.fork (.tip 78) (.tip 685)) (.tip 381)) (.fork (.fork (.tip 231)
    (.tip 846)) (.tip 526)))) (.fork (.fork (.fork (.fork (.tip 39) (.tip 647)) (.fork (.tip 347)
    (.tip 962))) (.fork (.fork (.tip 193) (.tip 806)) (.tip 486))) (.fork (.fork (.fork (.tip 116)
    (.tip 726)) (.tip 418)) (.fork (.fork (.tip 273) (.tip 887)) (.tip 561))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 21) (.tip 625)) (.fork (.tip 331) (.tip 944))) (.fork (.fork (.tip 172)
    (.tip 786)) (.tip 467))) (.fork (.fork (.fork (.tip 96) (.tip 704)) (.tip 399)) (.fork (.fork
    (.tip 251) (.tip 867)) (.tip 544)))) (.fork (.fork (.fork (.fork (.tip 57) (.tip 666)) (.fork
    (.tip 364) (.tip 984))) (.fork (.fork (.tip 212) (.tip 825)) (.tip 506))) (.fork (.fork (.fork
    (.tip 133) (.tip 746)) (.tip 434)) (.fork (.fork (.tip 295) (.tip 905)) (.tip 581)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 11) (.tip 615)) (.fork (.tip 322) (.tip 934))) (.fork
    (.fork (.tip 163) (.tip 776)) (.tip 458))) (.fork (.fork (.fork (.tip 88) (.tip 694)) (.tip
    389)) (.fork (.fork (.tip 242) (.tip 856)) (.tip 534)))) (.fork (.fork (.fork (.fork (.tip 49)
    (.tip 656)) (.fork (.tip 356) (.tip 974))) (.fork (.fork (.tip 203) (.tip 814)) (.tip 496)))
    (.fork (.fork (.fork (.tip 125) (.tip 736)) (.tip 426)) (.fork (.fork (.tip 284) (.tip 895))
    (.tip 573))))) (.fork (.fork (.fork (.fork (.fork (.tip 29) (.tip 636)) (.fork (.tip 339) (.tip
    954))) (.fork (.fork (.tip 182) (.tip 796)) (.tip 476))) (.fork (.fork (.fork (.tip 105) (.tip
    715)) (.tip 410)) (.fork (.fork (.tip 262) (.tip 878)) (.tip 552)))) (.fork (.fork (.fork (.fork
    (.tip 67) (.tip 677)) (.tip 373)) (.fork (.fork (.tip 222) (.tip 836)) (.tip 516))) (.fork
    (.fork (.fork (.tip 145) (.tip 757)) (.tip 442)) (.fork (.fork (.tip 304) (.tip 915)) (.tip
    593))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 610)) (.fork (.tip
    318) (.tip 929))) (.fork (.fork (.tip 159) (.tip 771)) (.tip 454))) (.fork (.fork (.fork (.tip
    84) (.tip 690)) (.tip 385)) (.fork (.fork (.tip 237) (.tip 851)) (.tip 530)))) (.fork (.fork
    (.fork (.fork (.tip 44) (.tip 651)) (.fork (.tip 351) (.tip 968))) (.fork (.fork (.tip 198)
    (.tip 810)) (.tip 491))) (.fork (.fork (.fork (.tip 120) (.tip 732)) (.tip 422)) (.fork (.fork
    (.tip 278) (.tip 891)) (.tip 567))))) (.fork (.fork (.fork (.fork (.fork (.tip 25) (.tip 631))
    (.fork (.tip 335) (.tip 948))) (.fork (.fork (.tip 178) (.tip 792)) (.tip 472))) (.fork (.fork
    (.fork (.tip 100) (.tip 710)) (.tip 405)) (.fork (.fork (.tip 257) (.tip 873)) (.tip 548))))
    (.fork (.fork (.fork (.fork (.tip 61) (.tip 672)) (.tip 369)) (.fork (.fork (.tip 216) (.tip
    831)) (.tip 511))) (.fork (.fork (.fork (.tip 139) (.tip 752)) (.tip 438)) (.fork (.fork (.tip
    300) (.tip 910)) (.tip 587)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 619))
    (.fork (.tip 327) (.tip 939))) (.fork (.fork (.tip 167) (.tip 781)) (.tip 462))) (.fork (.fork
    (.fork (.tip 92) (.tip 698)) (.tip 394)) (.fork (.fork (.tip 246) (.tip 862)) (.tip 539))))
    (.fork (.fork (.fork (.fork (.tip 53) (.tip 661)) (.fork (.tip 360) (.tip 979))) (.fork (.fork
    (.tip 208) (.tip 820)) (.tip 500))) (.fork (.fork (.fork (.tip 129) (.tip 741)) (.tip 430))
    (.fork (.fork (.tip 290) (.tip 900)) (.tip 577))))) (.fork (.fork (.fork (.fork (.fork (.tip 34)
    (.tip 641)) (.fork (.tip 343) (.tip 958))) (.fork (.fork (.tip 187) (.tip 800)) (.tip 481)))
    (.fork (.fork (.fork (.tip 111) (.tip 721)) (.tip 414)) (.fork (.fork (.tip 268) (.tip 883))
    (.tip 556)))) (.fork (.fork (.fork (.fork (.tip 72) (.tip 681)) (.tip 377)) (.fork (.fork (.tip
    226) (.tip 841)) (.tip 522))) (.fork (.fork (.fork (.tip 151) (.tip 761)) (.tip 446)) (.fork
    (.fork (.tip 309) (.tip 919)) (.tip 599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 3) (.tip 607)) (.fork (.tip 315) (.tip 926))) (.fork (.fork (.tip 157) (.tip 769))
    (.tip 452))) (.fork (.fork (.fork (.tip 81) (.tip 688)) (.tip 383)) (.fork (.fork (.tip 234)
    (.tip 848)) (.tip 528)))) (.fork (.fork (.fork (.fork (.tip 41) (.tip 649)) (.fork (.tip 349)
    (.tip 965))) (.fork (.fork (.tip 196) (.tip 808)) (.tip 488))) (.fork (.fork (.fork (.tip 118)
    (.tip 729)) (.tip 420)) (.fork (.fork (.tip 275) (.tip 889)) (.tip 564))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 23) (.tip 628)) (.fork (.tip 333) (.tip 946))) (.fork (.fork (.tip 175)
    (.tip 789)) (.tip 470))) (.fork (.fork (.fork (.tip 98) (.tip 707)) (.tip 402)) (.fork (.fork
    (.tip 254) (.tip 870)) (.tip 546)))) (.fork (.fork (.fork (.fork (.tip 59) (.tip 669)) (.fork
    (.tip 367) (.tip 987))) (.fork (.fork (.tip 214) (.tip 828)) (.tip 509))) (.fork (.fork (.fork
    (.tip 136) (.tip 749)) (.tip 436)) (.fork (.fork (.tip 298) (.tip 908)) (.tip 584)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 13) (.tip 617)) (.fork (.tip 324) (.tip 937))) (.fork
    (.fork (.tip 165) (.tip 779)) (.tip 460))) (.fork (.fork (.fork (.tip 90) (.tip 696)) (.tip
    392)) (.fork (.fork (.tip 244) (.tip 859)) (.tip 536)))) (.fork (.fork (.fork (.fork (.tip 51)
    (.tip 659)) (.fork (.tip 358) (.tip 977))) (.fork (.fork (.tip 205) (.tip 817)) (.tip 498)))
    (.fork (.fork (.fork (.tip 127) (.tip 739)) (.tip 428)) (.fork (.fork (.tip 287) (.tip 898))
    (.tip 575))))) (.fork (.fork (.fork (.fork (.fork (.tip 31) (.tip 638)) (.fork (.tip 341) (.tip
    956))) (.fork (.fork (.tip 184) (.tip 798)) (.tip 478))) (.fork (.fork (.fork (.tip 108) (.tip
    718)) (.tip 412)) (.fork (.fork (.tip 265) (.tip 881)) (.tip 554)))) (.fork (.fork (.fork (.fork
    (.tip 69) (.tip 679)) (.tip 375)) (.fork (.fork (.tip 224) (.tip 839)) (.tip 519))) (.fork
    (.fork (.fork (.tip 148) (.tip 759)) (.tip 444)) (.fork (.fork (.tip 306) (.tip 917)) (.tip
    596))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 8) (.tip 612)) (.fork (.tip
    320) (.tip 931))) (.fork (.fork (.tip 161) (.tip 773)) (.tip 456))) (.fork (.fork (.fork (.tip
    86) (.tip 692)) (.tip 387)) (.fork (.fork (.tip 240) (.tip 853)) (.tip 532)))) (.fork (.fork
    (.fork (.fork (.tip 47) (.tip 654)) (.fork (.tip 353) (.tip 971))) (.fork (.fork (.tip 201)
    (.tip 812)) (.tip 494))) (.fork (.fork (.fork (.tip 122) (.tip 734)) (.tip 424)) (.fork (.fork
    (.tip 281) (.tip 893)) (.tip 570))))) (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 634))
    (.fork (.tip 337) (.tip 951))) (.fork (.fork (.tip 180) (.tip 794)) (.tip 474))) (.fork (.fork
    (.fork (.tip 103) (.tip 712)) (.tip 408)) (.fork (.fork (.tip 260) (.tip 875)) (.tip 550))))
    (.fork (.fork (.fork (.fork (.tip 64) (.tip 675)) (.tip 371)) (.fork (.fork (.tip 219) (.tip
    833)) (.tip 513))) (.fork (.fork (.fork (.tip 142) (.tip 755)) (.tip 440)) (.fork (.fork (.tip
    302) (.tip 913)) (.tip 590)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 622))
    (.fork (.tip 329) (.tip 942))) (.fork (.fork (.tip 169) (.tip 784)) (.tip 464))) (.fork (.fork
    (.fork (.tip 94) (.tip 701)) (.tip 397)) (.fork (.fork (.tip 248) (.tip 865)) (.tip 542))))
    (.fork (.fork (.fork (.fork (.tip 55) (.tip 663)) (.fork (.tip 362) (.tip 982))) (.fork (.fork
    (.tip 210) (.tip 823)) (.tip 503))) (.fork (.fork (.fork (.tip 131) (.tip 743)) (.tip 432))
    (.fork (.fork (.tip 292) (.tip 903)) (.tip 579))))) (.fork (.fork (.fork (.fork (.fork (.tip 36)
    (.tip 644)) (.fork (.tip 345) (.tip 960))) (.fork (.fork (.tip 190) (.tip 803)) (.tip 484)))
    (.fork (.fork (.fork (.tip 114) (.tip 723)) (.tip 416)) (.fork (.fork (.tip 271) (.tip 885))
    (.tip 559)))) (.fork (.fork (.fork (.fork (.tip 75) (.tip 683)) (.tip 379)) (.fork (.fork (.tip
    228) (.tip 843)) (.tip 524))) (.fork (.fork (.fork (.tip 153) (.tip 763)) (.tip 448)) (.fork
    (.fork (.tip 311) (.tip 921)) (.tip 602)))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 7008)) (.fork (.tip 3392) (.tip 10272))) (.fork (.fork (.tip 1728) (.tip
    8640)) (.fork (.tip 5184) (.tip 11921)))) (.fork (.fork (.fork (.tip 880) (.tip 7872)) (.fork
    (.tip 4208) (.tip 11104))) (.fork (.fork (.tip 2560) (.tip 9488)) (.fork (.tip 6128) (.tip
    12784))))) (.fork (.fork (.fork (.fork (.tip 433) (.tip 7440)) (.fork (.tip 3761) (.tip 10704)))
    (.fork (.fork (.tip 2144) (.tip 9040)) (.fork (.tip 5616) (.tip 12352)))) (.fork (.fork (.fork
    (.tip 1296) (.tip 8241)) (.fork (.tip 4704) (.tip 11488))) (.fork (.fork (.tip 2992) (.tip
    9872)) (.tip 6592))))) (.fork (.fork (.fork (.fork (.fork (.tip 209) (.tip 7216)) (.fork (.tip
    3584) (.tip 10480))) (.fork (.fork (.tip 1920) (.tip 8848)) (.fork (.tip 5393) (.tip 12128))))
    (.fork (.fork (.fork (.tip 1056) (.tip 8064)) (.fork (.tip 4448) (.tip 11312))) (.fork (.fork
    (.tip 2768) (.tip 9664)) (.fork (.tip 6384) (.tip 12960))))) (.fork (.fork (.fork (.fork (.tip
    640) (.tip 7680)) (.fork (.tip 3984) (.tip 10912))) (.fork (.fork (.tip 2353) (.tip 9264))
    (.fork (.tip 5872) (.tip 12560)))) (.fork (.fork (.fork (.tip 1489) (.tip 8448)) (.fork (.tip
    4928) (.tip 11680))) (.fork (.fork (.tip 3184) (.tip 10064)) (.tip 6800)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 112) (.tip 7089)) (.fork (.tip 3488) (.tip 10384))) (.fork
    (.fork (.tip 1840) (.tip 8736)) (.fork (.tip 5296) (.tip 12032)))) (.fork (.fork (.fork (.tip
    976) (.tip 7984)) (.fork (.tip 4320) (.tip 11200))) (.fork (.fork (.tip 2656) (.tip 9584))
    (.fork (.tip 6256) (.tip 12880))))) (.fork (.fork (.fork (.fork (.tip 544) (.tip 7568)) (.fork
    (.tip 3857) (.tip 10800))) (.fork (.fork (.tip 2272) (.tip 9152)) (.fork (.tip 5744) (.tip
    12448)))) (.fork (.fork (.fork (.tip 1408) (.tip 8352)) (.fork (.tip 4816) (.tip 11584))) (.fork
    (.fork (.tip 3089) (.tip 9969)) (.tip 6704))))) (.fork (.fork (.fork (.fork (.fork (.tip 320)
    (.tip 7344)) (.fork (.tip 3680) (.tip 10576))) (.fork (.fork (.tip 2016) (.tip 8945)) (.fork
    (.tip 5488) (.tip 12256)))) (.fork (.fork (.fork (.tip 1168) (.tip 8145)) (.fork (.tip 4576)
    (.tip 11408))) (.fork (.fork (.tip 2896) (.tip 9760)) (.fork (.tip 6480) (.tip 13072))))) (.fork
    (.fork (.fork (.fork (.tip 768) (.tip 7761)) (.fork (.tip 4096) (.tip 11008))) (.fork (.fork
    (.tip 2480) (.tip 9392)) (.fork (.tip 6000) (.tip 12657)))) (.fork (.fork (.fork (.tip 1616)
    (.tip 8529)) (.fork (.tip 5056) (.tip 11808))) (.fork (.fork (.tip 3312) (.tip 10176)) (.tip
    6897))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 49) (.tip 7056)) (.fork (.tip
    3440) (.tip 10336))) (.fork (.fork (.tip 1792) (.tip 8688)) (.fork (.tip 5248) (.tip 11984))))
    (.fork (.fork (.fork (.tip 928) (.tip 7936)) (.fork (.tip 4272) (.tip 11152))) (.fork (.fork
    (.tip 2608) (.tip 9521)) (.fork (.tip 6192) (.tip 12832))))) (.fork (.fork (.fork (.fork (.tip
    496) (.tip 7504)) (.fork (.tip 3824) (.tip 10737))) (.fork (.fork (.tip 2208) (.tip 9088))
    (.fork (.tip 5680) (.tip 12401)))) (.fork (.fork (.fork (.tip 1360) (.tip 8304)) (.fork (.tip
    4752) (.tip 11537))) (.fork (.fork (.tip 3056) (.tip 9920)) (.tip 6640))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 256) (.tip 7280)) (.fork (.tip 3633) (.tip 10528))) (.fork (.fork (.tip
    1968) (.tip 8896)) (.fork (.tip 5440) (.tip 12192)))) (.fork (.fork (.fork (.tip 1104) (.tip
    8112)) (.fork (.tip 4512) (.tip 11360))) (.fork (.fork (.tip 2832) (.tip 9713)) (.fork (.tip
    6417) (.tip 13009))))) (.fork (.fork (.fork (.fork (.tip 704) (.tip 7728)) (.fork (.tip 4032)
    (.tip 10960))) (.fork (.fork (.tip 2416) (.tip 9328)) (.fork (.tip 5936) (.tip 12624)))) (.fork
    (.fork (.fork (.tip 1552) (.tip 8496)) (.fork (.tip 4992) (.tip 11744))) (.fork (.fork (.tip
    3248) (.tip 10112)) (.tip 6864)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip
    7152)) (.fork (.tip 3536) (.tip 10432))) (.fork (.fork (.tip 1873) (.tip 8785)) (.fork (.tip
    5344) (.tip 12080)))) (.fork (.fork (.fork (.tip 1009) (.tip 8017)) (.fork (.tip 4384) (.tip
    11249))) (.fork (.fork (.tip 2720) (.tip 9617)) (.fork (.tip 6320) (.tip 12913))))) (.fork
    (.fork (.fork (.fork (.tip 592) (.tip 7632)) (.fork (.tip 3920) (.tip 10864))) (.fork (.fork
    (.tip 2320) (.tip 9216)) (.fork (.tip 5808) (.tip 12497)))) (.fork (.fork (.fork (.tip 1456)
    (.tip 8401)) (.fork (.tip 4880) (.tip 11633))) (.fork (.fork (.tip 3136) (.tip 10016)) (.tip
    6737))))) (.fork (.fork (.fork (.fork (.fork (.tip 384) (.tip 7377)) (.fork (.tip 3728) (.tip
    10640))) (.fork (.fork (.tip 2080) (.tip 8992)) (.fork (.tip 5552) (.tip 12305)))) (.fork (.fork
    (.fork (.tip 1232) (.tip 8208)) (.fork (.tip 4640) (.tip 11441))) (.fork (.fork (.tip 2929)
    (.tip 9808)) (.tip 6544)))) (.fork (.fork (.fork (.fork (.tip 832) (.tip 7808)) (.fork (.tip
    4145) (.tip 11056))) (.fork (.fork (.tip 2513) (.tip 9440)) (.fork (.tip 6064) (.tip 12720))))
    (.fork (.fork (.fork (.tip 1664) (.tip 8592)) (.fork (.tip 5120) (.tip 11872))) (.fork (.fork
    (.tip 3345) (.tip 10225)) (.tip 6944)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 32) (.tip 7025)) (.fork (.tip 3409) (.tip 10304))) (.fork (.fork (.tip 1760) (.tip
    8657)) (.fork (.tip 5216) (.tip 11952)))) (.fork (.fork (.fork (.tip 896) (.tip 7904)) (.fork
    (.tip 4240) (.tip 11121))) (.fork (.fork (.tip 2577) (.tip 9504)) (.fork (.tip 6160) (.tip
    12816))))) (.fork (.fork (.fork (.fork (.tip 464) (.tip 7472)) (.fork (.tip 3792) (.tip 10720)))
    (.fork (.fork (.tip 2176) (.tip 9056)) (.fork (.tip 5648) (.tip 12384)))) (.fork (.fork (.fork
    (.tip 1328) (.tip 8272)) (.fork (.tip 4721) (.tip 11520))) (.fork (.fork (.tip 3024) (.tip
    9888)) (.tip 6609))))) (.fork (.fork (.fork (.fork (.fork (.tip 240) (.tip 7248)) (.fork (.tip
    3616) (.tip 10512))) (.fork (.fork (.tip 1937) (.tip 8864)) (.fork (.tip 5424) (.tip 12160))))
    (.fork (.fork (.fork (.tip 1073) (.tip 8081)) (.fork (.tip 4480) (.tip 11328))) (.fork (.fork
    (.tip 2800) (.tip 9696)) (.fork (.tip 6400) (.tip 12992))))) (.fork (.fork (.fork (.fork (.tip
    672) (.tip 7697)) (.fork (.tip 4016) (.tip 10929))) (.fork (.fork (.tip 2384) (.tip 9296))
    (.fork (.tip 5904) (.tip 12592)))) (.fork (.fork (.fork (.tip 1520) (.tip 8465)) (.fork (.tip
    4960) (.tip 11712))) (.fork (.fork (.tip 3216) (.tip 10080)) (.tip 6832)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 128) (.tip 7120)) (.fork (.tip 3505) (.tip 10400))) (.fork
    (.fork (.tip 1856) (.tip 8768)) (.fork (.tip 5328) (.tip 12049)))) (.fork (.fork (.fork (.tip
    992) (.tip 8000)) (.fork (.tip 4352) (.tip 11232))) (.fork (.fork (.tip 2688) (.tip 9600))
    (.fork (.tip 6288) (.tip 12896))))) (.fork (.fork (.fork (.fork (.tip 561) (.tip 7600)) (.fork
    (.tip 3888) (.tip 10832))) (.fork (.fork (.tip 2289) (.tip 9184)) (.fork (.tip 5776) (.tip
    12480)))) (.fork (.fork (.fork (.tip 1425) (.tip 8384)) (.fork (.tip 4848) (.tip 11616))) (.fork
    (.fork (.tip 3120) (.tip 10000)) (.tip 6720))))) (.fork (.fork (.fork (.fork (.fork (.tip 352)
    (.tip 7360)) (.fork (.tip 3697) (.tip 10608))) (.fork (.fork (.tip 2048) (.tip 8976)) (.fork
    (.tip 5520) (.tip 12288)))) (.fork (.fork (.fork (.tip 1200) (.tip 8176)) (.fork (.tip 4608)
    (.tip 11424))) (.fork (.fork (.tip 2912) (.tip 9777)) (.fork (.tip 6512) (.tip 13088))))) (.fork
    (.fork (.fork (.fork (.tip 800) (.tip 7792)) (.fork (.tip 4128) (.tip 11025))) (.fork (.fork
    (.tip 2496) (.tip 9424)) (.fork (.tip 6032) (.tip 12688)))) (.fork (.fork (.fork (.tip 1648)
    (.tip 8560)) (.fork (.tip 5088) (.tip 11840))) (.fork (.fork (.tip 3328) (.tip 10208)) (.tip
    6928))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 7072)) (.fork (.tip
    3472) (.tip 10353))) (.fork (.fork (.tip 1809) (.tip 8704)) (.fork (.tip 5265) (.tip 12000))))
    (.fork (.fork (.fork (.tip 945) (.tip 7953)) (.fork (.tip 4288) (.tip 11168))) (.fork (.fork
    (.tip 2640) (.tip 9552)) (.fork (.tip 6224) (.tip 12849))))) (.fork (.fork (.fork (.fork (.tip
    512) (.tip 7536)) (.fork (.tip 3840) (.tip 10768))) (.fork (.fork (.tip 2240) (.tip 9120))
    (.fork (.tip 5712) (.tip 12432)))) (.fork (.fork (.fork (.tip 1376) (.tip 8320)) (.fork (.tip
    4784) (.tip 11568))) (.fork (.fork (.tip 3072) (.tip 9952)) (.tip 6672))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 288) (.tip 7312)) (.fork (.tip 3664) (.tip 10545))) (.fork (.fork (.tip
    1984) (.tip 8928)) (.fork (.tip 5457) (.tip 12224)))) (.fork (.fork (.fork (.tip 1136) (.tip
    8128)) (.fork (.tip 4544) (.tip 11377))) (.fork (.fork (.tip 2864) (.tip 9744)) (.fork (.tip
    6448) (.tip 13040))))) (.fork (.fork (.fork (.fork (.tip 736) (.tip 7744)) (.fork (.tip 4064)
    (.tip 10976))) (.fork (.fork (.tip 2448) (.tip 9360)) (.fork (.tip 5968) (.tip 12640)))) (.fork
    (.fork (.fork (.tip 1584) (.tip 8512)) (.fork (.tip 5024) (.tip 11776))) (.fork (.fork (.tip
    3280) (.tip 10144)) (.tip 6880)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 192) (.tip
    7184)) (.fork (.tip 3552) (.tip 10449))) (.fork (.fork (.tip 1904) (.tip 8816)) (.fork (.tip
    5376) (.tip 12112)))) (.fork (.fork (.fork (.tip 1040) (.tip 8048)) (.fork (.tip 4416) (.tip
    11280))) (.fork (.fork (.tip 2737) (.tip 9648)) (.fork (.tip 6352) (.tip 12944))))) (.fork
    (.fork (.fork (.fork (.tip 608) (.tip 7648)) (.fork (.tip 3952) (.tip 10896))) (.fork (.fork
    (.tip 2336) (.tip 9233)) (.fork (.tip 5840) (.tip 12528)))) (.fork (.fork (.fork (.tip 1472)
    (.tip 8432)) (.fork (.tip 4896) (.tip 11664))) (.fork (.fork (.tip 3153) (.tip 10033)) (.tip
    6768))))) (.fork (.fork (.fork (.fork (.fork (.tip 416) (.tip 7408)) (.fork (.tip 3744) (.tip
    10672))) (.fork (.fork (.tip 2112) (.tip 9009)) (.fork (.tip 5584) (.tip 12336)))) (.fork (.fork
    (.fork (.tip 1264) (.tip 8224)) (.fork (.tip 4672) (.tip 11472))) (.fork (.fork (.tip 2960)
    (.tip 9840)) (.tip 6576)))) (.fork (.fork (.fork (.fork (.tip 849) (.tip 7840)) (.fork (.tip
    4176) (.tip 11072))) (.fork (.fork (.tip 2544) (.tip 9457)) (.fork (.tip 6096) (.tip 12752))))
    (.fork (.fork (.fork (.tip 1696) (.tip 8624)) (.fork (.tip 5152) (.tip 11904))) (.fork (.fork
    (.tip 3376) (.tip 10256)) (.tip 6976))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 16) (.tip 7024)) (.fork (.tip 3408) (.tip 10288))) (.fork (.fork (.tip 1744)
    (.tip 8656)) (.fork (.tip 5200) (.tip 11936)))) (.fork (.fork (.fork (.tip 881) (.tip 7888))
    (.fork (.tip 4224) (.tip 11120))) (.fork (.fork (.tip 2576) (.tip 9489)) (.fork (.tip 6144)
    (.tip 12800))))) (.fork (.fork (.fork (.fork (.tip 448) (.tip 7456)) (.fork (.tip 3776) (.tip
    10705))) (.fork (.fork (.tip 2160) (.tip 9041)) (.fork (.tip 5632) (.tip 12368)))) (.fork (.fork
    (.fork (.tip 1312) (.tip 8256)) (.fork (.tip 4720) (.tip 11504))) (.fork (.fork (.tip 3008)
    (.tip 9873)) (.tip 6608))))) (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip 7232)) (.fork
    (.tip 3600) (.tip 10496))) (.fork (.fork (.tip 1936) (.tip 8849)) (.fork (.tip 5408) (.tip
    12144)))) (.fork (.fork (.fork (.tip 1072) (.tip 8080)) (.fork (.tip 4464) (.tip 11313))) (.fork
    (.fork (.tip 2784) (.tip 9680)) (.fork (.tip 6385) (.tip 12976))))) (.fork (.fork (.fork (.fork
    (.tip 656) (.tip 7696)) (.fork (.tip 4000) (.tip 10928))) (.fork (.fork (.tip 2368) (.tip 9280))
    (.fork (.tip 5888) (.tip 12576)))) (.fork (.fork (.fork (.tip 1504) (.tip 8464)) (.fork (.tip
    4944) (.tip 11696))) (.fork (.fork (.tip 3200) (.tip 10065)) (.tip 6816)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 113) (.tip 7104)) (.fork (.tip 3504) (.tip 10385))) (.fork
    (.fork (.tip 1841) (.tip 8752)) (.fork (.tip 5312) (.tip 12048)))) (.fork (.fork (.fork (.tip
    977) (.tip 7985)) (.fork (.tip 4336) (.tip 11216))) (.fork (.fork (.tip 2672) (.tip 9585))
    (.fork (.tip 6272) (.tip 12881))))) (.fork (.fork (.fork (.fork (.tip 560) (.tip 7584)) (.fork
    (.tip 3872) (.tip 10816))) (.fork (.fork (.tip 2288) (.tip 9168)) (.fork (.tip 5760) (.tip
    12464)))) (.fork (.fork (.fork (.tip 1424) (.tip 8368)) (.fork (.tip 4832) (.tip 11600))) (.fork
    (.fork (.tip 3104) (.tip 9984)) (.tip 6705))))) (.fork (.fork (.fork (.fork (.fork (.tip 336)
    (.tip 7345)) (.fork (.tip 3696) (.tip 10592))) (.fork (.fork (.tip 2032) (.tip 8960)) (.fork
    (.tip 5504) (.tip 12272)))) (.fork (.fork (.fork (.tip 1184) (.tip 8160)) (.fork (.tip 4592)
    (.tip 11409))) (.fork (.fork (.tip 2897) (.tip 9776)) (.fork (.tip 6496) (.tip 13073))))) (.fork
    (.fork (.fork (.fork (.tip 784) (.tip 7776)) (.fork (.tip 4112) (.tip 11024))) (.fork (.fork
    (.tip 2481) (.tip 9408)) (.fork (.tip 6016) (.tip 12672)))) (.fork (.fork (.fork (.tip 1632)
    (.tip 8544)) (.fork (.tip 5072) (.tip 11824))) (.fork (.fork (.tip 3313) (.tip 10192)) (.tip
    6912))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip 7057)) (.fork (.tip
    3456) (.tip 10352))) (.fork (.fork (.tip 1808) (.tip 8689)) (.fork (.tip 5264) (.tip 11985))))
    (.fork (.fork (.fork (.tip 944) (.tip 7952)) (.fork (.tip 4273) (.tip 11153))) (.fork (.fork
    (.tip 2624) (.tip 9536)) (.fork (.tip 6208) (.tip 12848))))) (.fork (.fork (.fork (.fork (.tip
    497) (.tip 7520)) (.fork (.tip 3825) (.tip 10752))) (.fork (.fork (.tip 2224) (.tip 9104))
    (.fork (.tip 5696) (.tip 12416)))) (.fork (.fork (.fork (.tip 1361) (.tip 8305)) (.fork (.tip
    4768) (.tip 11552))) (.fork (.fork (.tip 3057) (.tip 9936)) (.tip 6656))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 272) (.tip 7296)) (.fork (.tip 3648) (.tip 10544))) (.fork (.fork (.tip
    1969) (.tip 8912)) (.fork (.tip 5456) (.tip 12208)))) (.fork (.fork (.fork (.tip 1120) (.tip
    8113)) (.fork (.tip 4528) (.tip 11376))) (.fork (.fork (.tip 2848) (.tip 9728)) (.fork (.tip
    6432) (.tip 13024))))) (.fork (.fork (.fork (.fork (.tip 720) (.tip 7729)) (.fork (.tip 4048)
    (.tip 10961))) (.fork (.fork (.tip 2432) (.tip 9344)) (.fork (.tip 5952) (.tip 12625)))) (.fork
    (.fork (.fork (.tip 1568) (.tip 8497)) (.fork (.tip 5008) (.tip 11760))) (.fork (.fork (.tip
    3264) (.tip 10128)) (.tip 6865)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 176) (.tip
    7168)) (.fork (.tip 3537) (.tip 10448))) (.fork (.fork (.tip 1888) (.tip 8800)) (.fork (.tip
    5360) (.tip 12096)))) (.fork (.fork (.fork (.tip 1024) (.tip 8032)) (.fork (.tip 4400) (.tip
    11264))) (.fork (.fork (.tip 2736) (.tip 9632)) (.fork (.tip 6336) (.tip 12928))))) (.fork
    (.fork (.fork (.fork (.tip 593) (.tip 7633)) (.fork (.tip 3936) (.tip 10880))) (.fork (.fork
    (.tip 2321) (.tip 9232)) (.fork (.tip 5824) (.tip 12512)))) (.fork (.fork (.fork (.tip 1457)
    (.tip 8416)) (.fork (.tip 4881) (.tip 11648))) (.fork (.fork (.tip 3152) (.tip 10032)) (.tip
    6752))))) (.fork (.fork (.fork (.fork (.fork (.tip 400) (.tip 7392)) (.fork (.tip 3729) (.tip
    10656))) (.fork (.fork (.tip 2096) (.tip 9008)) (.fork (.tip 5568) (.tip 12320)))) (.fork (.fork
    (.fork (.tip 1248) (.tip 8209)) (.fork (.tip 4656) (.tip 11456))) (.fork (.fork (.tip 2944)
    (.tip 9824)) (.tip 6560)))) (.fork (.fork (.fork (.fork (.tip 848) (.tip 7824)) (.fork (.tip
    4160) (.tip 11057))) (.fork (.fork (.tip 2528) (.tip 9456)) (.fork (.tip 6080) (.tip 12736))))
    (.fork (.fork (.fork (.tip 1680) (.tip 8608)) (.fork (.tip 5136) (.tip 11888))) (.fork (.fork
    (.tip 3360) (.tip 10240)) (.tip 6960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 48) (.tip 7040)) (.fork (.tip 3424) (.tip 10320))) (.fork (.fork (.tip 1776) (.tip
    8672)) (.fork (.tip 5232) (.tip 11968)))) (.fork (.fork (.fork (.tip 912) (.tip 7920)) (.fork
    (.tip 4256) (.tip 11136))) (.fork (.fork (.tip 2592) (.tip 9520)) (.fork (.tip 6176) (.tip
    12817))))) (.fork (.fork (.fork (.fork (.tip 480) (.tip 7488)) (.fork (.tip 3808) (.tip 10736)))
    (.fork (.fork (.tip 2192) (.tip 9072)) (.fork (.tip 5664) (.tip 12400)))) (.fork (.fork (.fork
    (.tip 1344) (.tip 8288)) (.fork (.tip 4736) (.tip 11536))) (.fork (.fork (.tip 3040) (.tip
    9904)) (.tip 6624))))) (.fork (.fork (.fork (.fork (.fork (.tip 241) (.tip 7264)) (.fork (.tip
    3632) (.tip 10513))) (.fork (.fork (.tip 1952) (.tip 8880)) (.fork (.tip 5425) (.tip 12176))))
    (.fork (.fork (.fork (.tip 1088) (.tip 8096)) (.fork (.tip 4496) (.tip 11344))) (.fork (.fork
    (.tip 2816) (.tip 9712)) (.fork (.tip 6416) (.tip 13008))))) (.fork (.fork (.fork (.fork (.tip
    688) (.tip 7712)) (.fork (.tip 4017) (.tip 10944))) (.fork (.fork (.tip 2400) (.tip 9312))
    (.fork (.tip 5920) (.tip 12608)))) (.fork (.fork (.fork (.tip 1536) (.tip 8480)) (.fork (.tip
    4976) (.tip 11728))) (.fork (.fork (.tip 3232) (.tip 10096)) (.tip 6848)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 144) (.tip 7136)) (.fork (.tip 3520) (.tip 10416))) (.fork
    (.fork (.tip 1872) (.tip 8784)) (.fork (.tip 5329) (.tip 12064)))) (.fork (.fork (.fork (.tip
    1008) (.tip 8016)) (.fork (.tip 4368) (.tip 11248))) (.fork (.fork (.tip 2704) (.tip 9616))
    (.fork (.tip 6304) (.tip 12912))))) (.fork (.fork (.fork (.fork (.tip 576) (.tip 7616)) (.fork
    (.tip 3904) (.tip 10848))) (.fork (.fork (.tip 2304) (.tip 9200)) (.fork (.tip 5792) (.tip
    12496)))) (.fork (.fork (.fork (.tip 1440) (.tip 8400)) (.fork (.tip 4864) (.tip 11632))) (.fork
    (.fork (.tip 3121) (.tip 10001)) (.tip 6736))))) (.fork (.fork (.fork (.fork (.fork (.tip 368)
    (.tip 7376)) (.fork (.tip 3712) (.tip 10624))) (.fork (.fork (.tip 2064) (.tip 8977)) (.fork
    (.tip 5536) (.tip 12304)))) (.fork (.fork (.fork (.tip 1216) (.tip 8192)) (.fork (.tip 4624)
    (.tip 11440))) (.fork (.fork (.tip 2928) (.tip 9792)) (.fork (.tip 6528) (.tip 13104))))) (.fork
    (.fork (.fork (.fork (.tip 816) (.tip 7793)) (.fork (.tip 4144) (.tip 11040))) (.fork (.fork
    (.tip 2512) (.tip 9425)) (.fork (.tip 6048) (.tip 12704)))) (.fork (.fork (.fork (.tip 1649)
    (.tip 8576)) (.fork (.tip 5104) (.tip 11856))) (.fork (.fork (.tip 3344) (.tip 10224)) (.tip
    6929))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 96) (.tip 7088)) (.fork (.tip
    3473) (.tip 10368))) (.fork (.fork (.tip 1824) (.tip 8720)) (.fork (.tip 5280) (.tip 12016))))
    (.fork (.fork (.fork (.tip 960) (.tip 7968)) (.fork (.tip 4304) (.tip 11184))) (.fork (.fork
    (.tip 2641) (.tip 9568)) (.fork (.tip 6240) (.tip 12864))))) (.fork (.fork (.fork (.fork (.tip
    528) (.tip 7552)) (.fork (.tip 3856) (.tip 10784))) (.fork (.fork (.tip 2256) (.tip 9136))
    (.fork (.tip 5728) (.tip 12433)))) (.fork (.fork (.fork (.tip 1392) (.tip 8336)) (.fork (.tip
    4800) (.tip 11569))) (.fork (.fork (.tip 3088) (.tip 9968)) (.tip 6688))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 304) (.tip 7328)) (.fork (.tip 3665) (.tip 10560))) (.fork (.fork (.tip
    2000) (.tip 8944)) (.fork (.tip 5472) (.tip 12240)))) (.fork (.fork (.fork (.tip 1152) (.tip
    8144)) (.fork (.tip 4560) (.tip 11392))) (.fork (.fork (.tip 2880) (.tip 9745)) (.fork (.tip
    6464) (.tip 13056))))) (.fork (.fork (.fork (.fork (.tip 752) (.tip 7760)) (.fork (.tip 4080)
    (.tip 10992))) (.fork (.fork (.tip 2464) (.tip 9376)) (.fork (.tip 5984) (.tip 12656)))) (.fork
    (.fork (.fork (.tip 1600) (.tip 8528)) (.fork (.tip 5040) (.tip 11792))) (.fork (.fork (.tip
    3296) (.tip 10160)) (.tip 6896)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 208) (.tip
    7200)) (.fork (.tip 3568) (.tip 10464))) (.fork (.fork (.tip 1905) (.tip 8832)) (.fork (.tip
    5392) (.tip 12113)))) (.fork (.fork (.fork (.tip 1041) (.tip 8049)) (.fork (.tip 4432) (.tip
    11296))) (.fork (.fork (.tip 2752) (.tip 9649)) (.fork (.tip 6368) (.tip 12945))))) (.fork
    (.fork (.fork (.fork (.tip 624) (.tip 7664)) (.fork (.tip 3968) (.tip 10897))) (.fork (.fork
    (.tip 2352) (.tip 9248)) (.fork (.tip 5856) (.tip 12544)))) (.fork (.fork (.fork (.tip 1488)
    (.tip 8433)) (.fork (.tip 4912) (.tip 11665))) (.fork (.fork (.tip 3168) (.tip 10048)) (.tip
    6784))))) (.fork (.fork (.fork (.fork (.fork (.tip 432) (.tip 7424)) (.fork (.tip 3760) (.tip
    10688))) (.fork (.fork (.tip 2128) (.tip 9024)) (.fork (.tip 5600) (.tip 12337)))) (.fork (.fork
    (.fork (.tip 1280) (.tip 8240)) (.fork (.tip 4688) (.tip 11473))) (.fork (.fork (.tip 2976)
    (.tip 9856)) (.tip 6577)))) (.fork (.fork (.fork (.fork (.tip 864) (.tip 7856)) (.fork (.tip
    4192) (.tip 11088))) (.fork (.fork (.tip 2545) (.tip 9472)) (.fork (.tip 6112) (.tip 12768))))
    (.fork (.fork (.fork (.tip 1712) (.tip 8625)) (.fork (.tip 5168) (.tip 11920))) (.fork (.fork
    (.tip 3377) (.tip 10257)) (.tip 6992)))))))))) σ)
  numSlots := 988
  kept := Store.get step29Kept
  numPivots := 288
  pivot := Store.get step29Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 654)) (.fork (.tip 754) (.tip 960))) (.fork (.fork (.tip 153) (.tip 813))
    (.fork (.tip 462) (.tip 785)))) (.fork (.fork (.fork (.tip 688) (.tip 744)) (.fork (.tip 172)
    (.tip 1038))) (.fork (.fork (.tip 7) (.tip 894)) (.fork (.tip 573) (.tip 1209))))) (.fork (.fork
    (.fork (.fork (.tip 77) (.tip 299)) (.fork (.tip 149) (.tip 223))) (.fork (.fork (.tip 198)
    (.tip 748)) (.fork (.tip 781) (.tip 1155)))) (.fork (.fork (.fork (.tip 53) (.tip 515)) (.fork
    (.tip 408) (.tip 1077))) (.fork (.fork (.tip 779) (.tip 226)) (.tip 475))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 11) (.tip 678)) (.fork (.tip 315) (.tip 728))) (.fork (.fork (.tip
    168) (.tip 457)) (.fork (.tip 443) (.tip 1134)))) (.fork (.fork (.fork (.tip 286) (.tip 274))
    (.fork (.tip 384) (.tip 1059))) (.fork (.fork (.tip 68) (.tip 903)) (.fork (.tip 586) (.tip
    1227))))) (.fork (.fork (.fork (.fork (.tip 57) (.tip 769)) (.fork (.tip 22) (.tip 1023)))
    (.fork (.fork (.tip 554) (.tip 356)) (.fork (.tip 534) (.tip 488)))) (.fork (.fork (.fork (.tip
    173) (.tip 804)) (.fork (.tip 429) (.tip 1092))) (.fork (.fork (.tip 445) (.tip 676)) (.tip
    397)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 70) (.tip 428)) (.fork (.tip 703)
    (.tip 577))) (.fork (.fork (.tip 159) (.tip 828)) (.fork (.tip 809) (.tip 1122)))) (.fork (.fork
    (.fork (.tip 106) (.tip 756)) (.fork (.tip 369) (.tip 1047))) (.fork (.fork (.tip 243) (.tip
    643)) (.fork (.tip 359) (.tip 1221))))) (.fork (.fork (.fork (.fork (.tip 724) (.tip 136))
    (.fork (.tip 110) (.tip 454))) (.fork (.fork (.tip 631) (.tip 858)) (.fork (.tip 767) (.tip
    1164)))) (.fork (.fork (.fork (.tip 280) (.tip 798)) (.fork (.tip 80) (.tip 1083))) (.fork
    (.fork (.tip 416) (.tip 350)) (.tip 595))))) (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip
    358)) (.fork (.tip 321) (.tip 605))) (.fork (.fork (.tip 180) (.tip 392)) (.fork (.tip 431)
    (.tip 1149)))) (.fork (.fork (.fork (.tip 212) (.tip 485)) (.fork (.tip 396) (.tip 670))) (.fork
    (.fork (.tip 439) (.tip 667)) (.fork (.tip 583) (.tip 4))))) (.fork (.fork (.fork (.fork (.tip
    69) (.tip 188)) (.fork (.tip 348) (.tip 1032))) (.fork (.fork (.tip 228) (.tip 682)) (.fork
    (.tip 590) (.tip 302)))) (.fork (.fork (.fork (.tip 128) (.tip 815)) (.fork (.tip 441) (.tip
    1107))) (.fork (.fork (.tip 589) (.tip 951)) (.tip 386))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 2) (.tip 660)) (.fork (.tip 716) (.tip 966))) (.fork (.fork (.tip 493) (.tip
    822)) (.fork (.tip 474) (.tip 241)))) (.fork (.fork (.fork (.tip 87) (.tip 753)) (.fork (.tip
    283) (.tip 139))) (.fork (.fork (.tip 382) (.tip 437)) (.fork (.tip 680) (.tip 145))))) (.fork
    (.fork (.fork (.fork (.tip 304) (.tip 121)) (.fork (.tip 118) (.tip 182))) (.fork (.fork (.tip
    204) (.tip 852)) (.fork (.tip 510) (.tip 569)))) (.fork (.fork (.fork (.tip 120) (.tip 792))
    (.fork (.tip 629) (.tip 155))) (.fork (.fork (.tip 276) (.tip 924)) (.tip 362))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 24) (.tip 687)) (.fork (.tip 329) (.tip 694))) (.fork (.fork (.tip
    736) (.tip 837)) (.fork (.tip 472) (.tip 1140)))) (.fork (.fork (.fork (.tip 107) (.tip 484))
    (.fork (.tip 390) (.tip 1065))) (.fork (.fork (.tip 442) (.tip 638)) (.fork (.tip 296) (.tip
    158))))) (.fork (.fork (.fork (.fork (.tip 63) (.tip 820)) (.fork (.tip 342) (.tip 853))) (.fork
    (.fork (.tip 338) (.tip 613)) (.fork (.tip 332) (.tip 778)))) (.fork (.fork (.fork (.tip 239)
    (.tip 448)) (.fork (.tip 435) (.tip 1101))) (.fork (.fork (.tip 433) (.tip 945)) (.tip 394))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 669)) (.fork (.tip 309) (.tip 975)))
    (.fork (.fork (.tip 656) (.tip 551)) (.fork (.tip 480) (.tip 1131)))) (.fork (.fork (.fork (.tip
    323) (.tip 83)) (.fork (.tip 378) (.tip 389))) (.fork (.fork (.tip 61) (.tip 800)) (.fork (.tip
    133) (.tip 368))))) (.fork (.fork (.fork (.fork (.tip 634) (.tip 130)) (.fork (.tip 17) (.tip
    523))) (.fork (.fork (.tip 337) (.tip 867)) (.fork (.tip 509) (.tip 536)))) (.fork (.fork (.fork
    (.tip 127) (.tip 797)) (.fork (.tip 370) (.tip 572))) (.fork (.fork (.tip 460) (.tip 936)) (.tip
    293))))) (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip 221)) (.fork (.tip 16) (.tip 91)))
    (.fork (.fork (.tip 189) (.tip 826)) (.fork (.tip 721) (.tip 254)))) (.fork (.fork (.fork (.tip
    86) (.tip 430)) (.fork (.tip 402) (.tip 524))) (.fork (.fork (.tip 752) (.tip 200)) (.tip
    618)))) (.fork (.fork (.fork (.fork (.tip 75) (.tip 738)) (.fork (.tip 65) (.tip 811))) (.fork
    (.fork (.tip 44) (.tip 505)) (.fork (.tip 561) (.tip 1197)))) (.fork (.fork (.fork (.tip 147)
    (.tip 571)) (.fork (.tip 450) (.tip 1113))) (.fork (.fork (.tip 566) (.tip 194)) (.tip
    648)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 398)) (.fork
    (.tip 755) (.tip 963))) (.fork (.fork (.tip 156) (.tip 617)) (.fork (.tip 468) (.tip 518))))
    (.fork (.fork (.fork (.tip 81) (.tip 750)) (.fork (.tip 34) (.tip 383))) (.fork (.fork (.tip 8)
    (.tip 436)) (.fork (.tip 579) (.tip 1212))))) (.fork (.fork (.fork (.fork (.tip 151) (.tip 190))
    (.fork (.tip 56) (.tip 1002))) (.fork (.fork (.tip 201) (.tip 849)) (.fork (.tip 835) (.tip
    1158)))) (.fork (.fork (.fork (.tip 38) (.tip 587)) (.fork (.tip 116) (.tip 154))) (.fork (.fork
    (.tip 689) (.tip 921)) (.tip 476))))) (.fork (.fork (.fork (.fork (.fork (.tip 97) (.tip 367))
    (.fork (.tip 328) (.tip 862))) (.fork (.fork (.tip 782) (.tip 834)) (.fork (.tip 787) (.tip
    1137)))) (.fork (.fork (.fork (.tip 287) (.tip 275)) (.fork (.tip 387) (.tip 1062))) (.fork
    (.fork (.tip 255) (.tip 906)) (.fork (.tip 603) (.tip 157))))) (.fork (.fork (.fork (.fork (.tip
    60) (.tip 770)) (.fork (.tip 94) (.tip 257))) (.fork (.fork (.tip 719) (.tip 404)) (.fork (.tip
    540) (.tip 1179)))) (.fork (.fork (.fork (.tip 196) (.tip 245)) (.fork (.tip 432) (.tip 1098)))
    (.fork (.fork (.tip 788) (.tip 939)) (.tip 642)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 12) (.tip 737)) (.fork (.tip 704) (.tip 972))) (.fork (.fork (.tip 162) (.tip 550)) (.fork
    (.tip 646) (.tip 584)))) (.fork (.fork (.fork (.tip 322) (.tip 759)) (.fork (.tip 375) (.tip
    1050))) (.fork (.fork (.tip 246) (.tip 799)) (.fork (.tip 260) (.tip 1224))))) (.fork (.fork
    (.fork (.fork (.tip 725) (.tip 717)) (.fork (.tip 20) (.tip 463))) (.fork (.fork (.tip 632)
    (.tip 864)) (.fork (.tip 344) (.tip 1167)))) (.fork (.fork (.fork (.tip 281) (.tip 796)) (.fork
    (.tip 514) (.tip 1086))) (.fork (.fork (.tip 664) (.tip 598)) (.tip 630))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 33) (.tip 220)) (.fork (.tip 59) (.tip 990))) (.fork (.fork (.tip
    183) (.tip 846)) (.fork (.tip 407) (.tip 253)))) (.fork (.fork (.fork (.tip 104) (.tip 774))
    (.fork (.tip 399) (.tip 1071))) (.fork (.fork (.tip 751) (.tip 668)) (.fork (.tip 760) (.tip
    1233))))) (.fork (.fork (.fork (.fork (.tip 72) (.tip 544)) (.fork (.tip 351) (.tip 806)))
    (.fork (.fork (.tip 43) (.tip 888)) (.fork (.tip 377) (.tip 1191)))) (.fork (.fork (.fork (.tip
    169) (.tip 580)) (.fork (.tip 444) (.tip 1110))) (.fork (.fork (.tip 565) (.tip 954)) (.tip
    496))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 40) (.tip 427)) (.fork (.tip
    268) (.tip 365))) (.fork (.fork (.tip 494) (.tip 825)) (.fork (.tip 419) (.tip 1119)))) (.fork
    (.fork (.fork (.tip 347) (.tip 722)) (.fork (.tip 366) (.tip 1044))) (.fork (.fork (.tip 100)
    (.tip 424)) (.fork (.tip 227) (.tip 146))))) (.fork (.fork (.fork (.fork (.tip 48) (.tip 187))
    (.fork (.tip 109) (.tip 379))) (.fork (.fork (.tip 207) (.tip 855)) (.fork (.tip 671) (.tip
    622)))) (.fork (.fork (.fork (.tip 123) (.tip 795)) (.fork (.tip 662) (.tip 658))) (.fork (.fork
    (.tip 415) (.tip 930)) (.tip 292))))) (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 58))
    (.fork (.tip 88) (.tip 695))) (.fork (.fork (.tip 177) (.tip 840)) (.fork (.tip 473) (.tip
    1146)))) (.fork (.fork (.fork (.tip 278) (.tip 768)) (.fork (.tip 393) (.tip 455))) (.fork
    (.fork (.tip 352) (.tip 199)) (.fork (.tip 791) (.tip 47))))) (.fork (.fork (.fork (.fork (.tip
    66) (.tip 732)) (.fork (.tip 345) (.tip 1029))) (.fork (.fork (.tip 225) (.tip 326)) (.fork
    (.tip 549) (.tip 1182)))) (.fork (.fork (.fork (.tip 244) (.tip 814)) (.fork (.tip 438) (.tip
    1104))) (.fork (.fork (.tip 291) (.tip 948)) (.tip 385)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 18) (.tip 542)) (.fork (.tip 312) (.tip 686))) (.fork (.fork (.tip 709) (.tip 236))
    (.fork (.tip 483) (.tip 175)))) (.fork (.fork (.fork (.tip 277) (.tip 160)) (.fork (.tip 381)
    (.tip 308))) (.fork (.fork (.tip 62) (.tip 265)) (.fork (.tip 295) (.tip 25))))) (.fork (.fork
    (.fork (.fork (.tip 54) (.tip 723)) (.fork (.tip 119) (.tip 1020))) (.fork (.fork (.tip 553)
    (.tip 74)) (.fork (.tip 528) (.tip 503)))) (.fork (.fork (.fork (.tip 129) (.tip 403)) (.fork
    (.tip 426) (.tip 619))) (.fork (.fork (.tip 461) (.tip 683)) (.tip 311))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 39) (.tip 269)) (.fork (.tip 148) (.tip 181))) (.fork (.fork (.tip 195)
    (.tip 827)) (.fork (.tip 498) (.tip 316)))) (.fork (.fork (.fork (.tip 89) (.tip 780)) (.fork
    (.tip 405) (.tip 841))) (.fork (.fork (.tip 854) (.tip 918)) (.tip 621)))) (.fork (.fork (.fork
    (.fork (.tip 500) (.tip 741)) (.fork (.tip 164) (.tip 1035))) (.fork (.fork (.tip 234) (.tip
    506)) (.fork (.tip 567) (.tip 1203)))) (.fork (.fork (.fork (.tip 150) (.tip 487)) (.fork (.tip
    456) (.tip 784))) (.fork (.fork (.tip 376) (.tip 406)) (.tip 651))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip 657)) (.fork (.tip 715) (.tip 161)))
    (.fork (.fork (.tip 401) (.tip 816)) (.fork (.tip 465) (.tip 1116)))) (.fork (.fork (.fork (.tip
    353) (.tip 747)) (.fork (.tip 360) (.tip 538))) (.fork (.fork (.tip 237) (.tip 422)) (.fork
    (.tip 576) (.tip 178))))) (.fork (.fork (.fork (.fork (.tip 42) (.tip 702)) (.fork (.tip 324)
    (.tip 92))) (.fork (.fork (.tip 449) (.tip 707)) (.fork (.tip 504) (.tip 539)))) (.fork (.fork
    (.fork (.tip 114) (.tip 786)) (.fork (.tip 79) (.tip 301))) (.fork (.fork (.tip 270) (.tip 512))
    (.tip 541))))) (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 681)) (.fork (.tip 318) (.tip
    981))) (.fork (.fork (.tip 171) (.tip 560)) (.fork (.tip 757) (.tip 176)))) (.fork (.fork (.fork
    (.tip 52) (.tip 217)) (.fork (.tip 346) (.tip 857))) (.fork (.fork (.tip 252) (.tip 266)) (.fork
    (.tip 134) (.tip 26))))) (.fork (.fork (.fork (.fork (.tip 313) (.tip 726)) (.fork (.tip 339)
    (.tip 661))) (.fork (.fork (.tip 216) (.tip 873)) (.fork (.tip 537) (.tip 1176)))) (.fork (.fork
    (.fork (.tip 135) (.tip 562)) (.fork (.tip 685) (.tip 1095))) (.fork (.fork (.tip 282) (.tip
    548)) (.tip 639)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 41) (.tip 663)) (.fork
    (.tip 298) (.tip 464))) (.fork (.fork (.tip 776) (.tip 317)) (.fork (.tip 733) (.tip 1125))))
    (.fork (.fork (.fork (.tip 290) (.tip 740)) (.fork (.tip 372) (.tip 568))) (.fork (.fork (.tip
    256) (.tip 425)) (.fork (.tip 591) (.tip 272))))) (.fork (.fork (.fork (.fork (.tip 628) (.tip
    714)) (.fork (.tip 327) (.tip 1011))) (.fork (.fork (.tip 210) (.tip 861)) (.fork (.tip 519)
    (.tip 623)))) (.fork (.fork (.fork (.tip 238) (.tip 801)) (.fork (.tip 420) (.tip 659))) (.fork
    (.fork (.tip 412) (.tip 700)) (.tip 491))))) (.fork (.fork (.fork (.fork (.fork (.tip 284) (.tip
    206)) (.fork (.tip 37) (.tip 987))) (.fork (.fork (.tip 794) (.tip 843)) (.fork (.tip 489) (.tip
    1152)))) (.fork (.fork (.fork (.tip 102) (.tip 771)) (.fork (.tip 665) (.tip 773))) (.fork
    (.fork (.tip 731) (.tip 679)) (.fork (.tip 612) (.tip 185))))) (.fork (.fork (.fork (.fork (.tip
    499) (.tip 735)) (.fork (.tip 71) (.tip 790))) (.fork (.fork (.tip 113) (.tip 885)) (.fork (.tip
    555) (.tip 1188)))) (.fork (.fork (.fork (.tip 250) (.tip 807)) (.fork (.tip 563) (.tip 710)))
    (.fork (.fork (.tip 446) (.tip 364)) (.tip 645))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 6) (.tip 593)) (.fork (.tip 229) (.tip 388))) (.fork (.fork (.tip 325) (.tip 581))
    (.fork (.tip 808) (.tip 650)))) (.fork (.fork (.fork (.tip 90) (.tip 829)) (.fork (.tip 35)
    (.tip 143))) (.fork (.fork (.tip 262) (.tip 897)) (.fork (.tip 585) (.tip 1215))))) (.fork
    (.fork (.fork (.fork (.tip 152) (.tip 708)) (.fork (.tip 452) (.tip 1005))) (.fork (.fork (.tip
    421) (.tip 637)) (.fork (.tip 513) (.tip 844)))) (.fork (.fork (.fork (.tip 341) (.tip 197))
    (.fork (.tip 414) (.tip 1080))) (.fork (.fork (.tip 575) (.tip 927)) (.tip 627))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 49) (.tip 690)) (.fork (.tip 166) (.tip 604))) (.fork (.fork
    (.tip 839) (.tip 391)) (.fork (.tip 373) (.tip 1143)))) (.fork (.fork (.fork (.tip 96) (.tip
    122)) (.fork (.tip 529) (.tip 1068))) (.fork (.fork (.tip 261) (.tip 520)) (.fork (.tip 606)
    (.tip 1230))))) (.fork (.fork (.fork (.fork (.tip 742) (.tip 836)) (.fork (.tip 95) (.tip 764)))
    (.fork (.fork (.tip 222) (.tip 879)) (.fork (.tip 546) (.tip 860)))) (.fork (.fork (.fork (.tip
    141) (.tip 746)) (.fork (.tip 833) (.tip 655))) (.fork (.fork (.tip 288) (.tip 193)) (.tip
    557)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip 672)) (.fork (.tip 761)
    (.tip 727))) (.fork (.fork (.tip 697) (.tip 831)) (.fork (.tip 647) (.tip 409)))) (.fork (.fork
    (.fork (.tip 640) (.tip 247)) (.fork (.tip 574) (.tip 1053))) (.fork (.fork (.tip 67) (.tip
    469)) (.fork (.tip 597) (.tip 202))))) (.fork (.fork (.fork (.fork (.tip 743) (.tip 137)) (.fork
    (.tip 333) (.tip 1017))) (.fork (.fork (.tip 530) (.tip 355)) (.fork (.tip 525) (.tip 1170))))
    (.fork (.fork (.fork (.tip 215) (.tip 478)) (.fork (.tip 314) (.tip 1089))) (.fork (.fork (.tip
    331) (.tip 832)) (.tip 633))))) (.fork (.fork (.fork (.fork (.fork (.tip 76) (.tip 696)) (.fork
    (.tip 233) (.tip 996))) (.fork (.fork (.tip 192) (.tip 817)) (.fork (.tip 495) (.tip 610))))
    (.fork (.fork (.fork (.tip 108) (.tip 482)) (.fork (.tip 82) (.tip 850))) (.fork (.fork (.tip
    264) (.tip 915)) (.tip 823)))) (.fork (.fork (.fork (.fork (.tip 343) (.tip 545)) (.fork (.tip
    354) (.tip 848))) (.fork (.fork (.tip 13) (.tip 673)) (.fork (.tip 564) (.tip 1200)))) (.fork
    (.fork (.fork (.tip 224) (.tip 466)) (.fork (.tip 453) (.tip 821))) (.fork (.fork (.tip 300)
    (.tip 957)) (.tip 497)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 31)
    (.tip 592)) (.fork (.tip 303) (.tip 218))) (.fork (.fork (.tip 349) (.tip 819)) (.fork (.tip
    471) (.tip 649)))) (.fork (.fork (.fork (.tip 84) (.tip 170)) (.fork (.tip 363) (.tip 1041)))
    (.fork (.fork (.tip 240) (.tip 208)) (.fork (.tip 582) (.tip 179))))) (.fork (.fork (.fork
    (.fork (.tip 45) (.tip 705)) (.fork (.tip 451) (.tip 400))) (.fork (.fork (.tip 125) (.tip 749))
    (.fork (.tip 507) (.tip 1161)))) (.fork (.fork (.fork (.tip 117) (.tip 789)) (.fork (.tip 411)
    (.tip 625))) (.fork (.fork (.tip 273) (.tip 713)) (.tip 624))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 50) (.tip 684)) (.fork (.tip 85) (.tip 614))) (.fork (.fork (.tip 174) (.tip 458))
    (.fork (.tip 758) (.tip 533)))) (.fork (.fork (.fork (.tip 93) (.tip 765)) (.fork (.tip 677)
    (.tip 805))) (.fork (.fork (.tip 258) (.tip 909)) (.fork (.tip 310) (.tip 46))))) (.fork (.fork
    (.fork (.fork (.tip 652) (.tip 729)) (.fork (.tip 23) (.tip 1026))) (.fork (.fork (.tip 219)
    (.tip 876)) (.fork (.tip 543) (.tip 859)))) (.fork (.fork (.fork (.tip 138) (.tip 745)) (.fork
    (.tip 818) (.tip 620))) (.fork (.fork (.tip 285) (.tip 942)) (.tip 556)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 32) (.tip 666)) (.fork (.tip 306) (.tip 578))) (.fork (.fork
    (.tip 165) (.tip 235)) (.fork (.tip 734) (.tip 1128)))) (.fork (.fork (.fork (.tip 103) (.tip
    762)) (.fork (.tip 863) (.tip 307))) (.fork (.fork (.tip 763) (.tip 712)) (.fork (.tip 594)
    (.tip 211))))) (.fork (.fork (.fork (.fork (.tip 51) (.tip 720)) (.fork (.tip 330) (.tip 1014)))
    (.fork (.fork (.tip 213) (.tip 73)) (.fork (.tip 522) (.tip 502)))) (.fork (.fork (.fork (.tip
    126) (.tip 766)) (.fork (.tip 423) (.tip 535))) (.fork (.fork (.tip 413) (.tip 701)) (.tip
    319))))) (.fork (.fork (.fork (.fork (.fork (.tip 142) (.tip 693)) (.fork (.tip 232) (.tip
    993))) (.fork (.fork (.tip 186) (.tip 602)) (.fork (.tip 492) (.tip 334)))) (.fork (.fork (.fork
    (.tip 105) (.tip 777)) (.fork (.tip 209) (.tip 1074))) (.fork (.fork (.tip 532) (.tip 912))
    (.fork (.tip 615) (.tip 5))))) (.fork (.fork (.fork (.fork (.tip 596) (.tip 653)) (.fork (.tip
    163) (.tip 847))) (.fork (.fork (.tip 231) (.tip 692)) (.fork (.tip 558) (.tip 1194)))) (.fork
    (.fork (.fork (.tip 251) (.tip 810)) (.fork (.tip 447) (.tip 830))) (.fork (.fork (.tip 297)
    (.tip 526)) (.tip 608))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip
    259)) (.fork (.tip 230) (.tip 969))) (.fork (.fork (.tip 775) (.tip 335)) (.fork (.tip 477)
    (.tip 242)))) (.fork (.fork (.fork (.tip 289) (.tip 739)) (.fork (.tip 644) (.tip 140))) (.fork
    (.fork (.tip 263) (.tip 900)) (.fork (.tip 588) (.tip 1218))))) (.fork (.fork (.fork (.fork
    (.tip 98) (.tip 711)) (.fork (.tip 19) (.tip 1008))) (.fork (.fork (.tip 691) (.tip 803)) (.fork
    (.tip 516) (.tip 845)))) (.fork (.fork (.fork (.tip 305) (.tip 616)) (.fork (.tip 417) (.tip
    626))) (.fork (.fork (.tip 508) (.tip 933)) (.tip 490))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 29) (.tip 205)) (.fork (.tip 167) (.tip 984))) (.fork (.fork (.tip 599) (.tip 124)) (.fork
    (.tip 486) (.tip 440)))) (.fork (.fork (.fork (.tip 99) (.tip 361)) (.fork (.tip 674) (.tip
    772))) (.fork (.fork (.tip 730) (.tip 521)) (.fork (.tip 609) (.tip 184))))) (.fork (.fork
    (.fork (.fork (.tip 320) (.tip 481)) (.fork (.tip 64) (.tip 856))) (.fork (.fork (.tip 112)
    (.tip 882)) (.fork (.tip 552) (.tip 1185)))) (.fork (.fork (.fork (.tip 144) (.tip 793)) (.fork
    (.tip 374) (.tip 838))) (.fork (.fork (.tip 294) (.tip 101)) (.tip 607)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 28) (.tip 675)) (.fork (.tip 271) (.tip 978))) (.fork (.fork
    (.tip 698) (.tip 559)) (.fork (.tip 802) (.tip 410)))) (.fork (.fork (.fork (.tip 641) (.tip
    248)) (.fork (.tip 842) (.tip 1056))) (.fork (.fork (.tip 249) (.tip 470)) (.fork (.tip 600)
    (.tip 203))))) (.fork (.fork (.fork (.fork (.tip 635) (.tip 131)) (.fork (.tip 336) (.tip 191)))
    (.fork (.fork (.tip 718) (.tip 870)) (.fork (.tip 531) (.tip 1173)))) (.fork (.fork (.fork (.tip
    132) (.tip 479)) (.fork (.tip 371) (.tip 527))) (.fork (.fork (.tip 279) (.tip 547)) (.tip
    636))))) (.fork (.fork (.fork (.fork (.fork (.tip 340) (.tip 699)) (.fork (.tip 55) (.tip 999)))
    (.fork (.fork (.tip 214) (.tip 706)) (.fork (.tip 501) (.tip 611)))) (.fork (.fork (.fork (.tip
    111) (.tip 783)) (.fork (.tip 115) (.tip 851))) (.fork (.fork (.tip 267) (.tip 511)) (.tip
    824)))) (.fork (.fork (.fork (.fork (.tip 78) (.tip 418)) (.fork (.tip 357) (.tip 812))) (.fork
    (.fork (.tip 14) (.tip 891)) (.fork (.tip 570) (.tip 1206)))) (.fork (.fork (.fork (.tip 601)
    (.tip 467)) (.fork (.tip 459) (.tip 517))) (.fork (.fork (.tip 434) (.tip 380)) (.tip
    395)))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3f76a9d46712153b3af4d8c])) (.tip ([0x3f76a9d4670ed5483af4d8c]))) (.fork (.tip
    ([0x3f76a9d3b71215463af4d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3b71215463af4d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.tip
    ([0x3f76a9d3b71215463af4d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3d70ed5463b20d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.tip ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d4870ed5463af4d8c])) (.tip ([0x3f76a9d3b70f55483b18d8c]))) (.tip
    ([0x3f76a9d3d71195483aecd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d3b71215463af4d8c])) (.tip ([0x3f76a9d3d712153b3b18d8c]))) (.fork (.tip
    ([0x3f76a9d3d71215463aecd8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d4870ed5463af4d8c])) (.tip ([0x3f76a9d3d712153b3b18d8c]))) (.tip
    ([0x3f76a9d3b71195483af4d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3b71215463af4d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.tip ([0x3f76a9d3d71195483aecd8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3b71195483af4d8c])) (.tip ([0x3f76a9d3b70f55483b18d8c]))) (.tip
    ([0x3f76a9d4670ed5483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d3b71215463af4d8c])) (.tip ([0x3f76a9d4870ed5463af4d8c]))) (.fork (.tip
    ([0x3f76a9d3d71215463aecd8c])) (.tip ([0x3f76a9d3b70f55483b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3d70ed5463b20d8c])) (.tip ([0x3f76a9d3d70ed5463b20d8c]))) (.tip
    ([0x3f76a9d3d70ed5483b18d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3b71215463af4d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.tip ([0x3f76a9d4870ed5463af4d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d4870ed5463af4d8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c]))) (.tip
    ([0x3f76a9d3d71195483aecd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d3d712153b3b18d8c])) (.tip ([0x3f76a9d3d70ed5463b20d8c]))) (.fork (.tip
    ([0x3f76a9d4670ed5483af4d8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3b71215463af4d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.tip
    ([0x3f76a9d4670ed5483af4d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3d70ed5463b20d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.tip ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d4670ed5483af4d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.tip
    ([0x3f76a9d3d70ed5483b18d8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d3b71195483af4d8c])) (.tip ([0x3f76a9d3d712153b3b18d8c]))) (.fork (.tip
    ([0x3f76a9d3d712153b3b18d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3b70f55463b20d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.tip
    ([0x3f76a9d46712153b3af4d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3d712153b3b18d8c])) (.tip
    ([0x3f76a9d3b70f55463b20d8c]))) (.tip ([0x3f76a9d3d70ed5463b20d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3b70f55463b20d8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c]))) (.tip
    ([0x3f76a9d3b71195483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d46712153b3af4d8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c]))) (.fork (.tip
    ([0x3f76a9d3b71195483af4d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3d712153b3b18d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.tip
    ([0x3f76a9d3d71195483aecd8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3b70f55463b20d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.tip ([0x3f76a9d3d71195483aecd8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3d70ed5483b18d8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c]))) (.tip
    ([0x3f76a9d3b71195483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d3b712153d3b18d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c]))) (.fork (.tip
    ([0x3f76a9d3d71215463aecd8c])) (.tip ([0x3f76a9d3d712153b3b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3b70f55463b20d8c])) (.tip ([0x3f76a9d3d71215463aecd8c]))) (.tip
    ([0x3f76a9d3b71195483af4d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d4870ed5463af4d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.tip ([0x3f76a9d3d71195483aecd8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3d70ed5483b18d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.tip
    ([0x3f76a9d3d71215463aecd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d3b71215463af4d8c])) (.tip ([0x3f76a9d3d71215463aecd8c]))) (.tip
    ([0x3f76a9d3d71215463aecd8c]))) (.fork (.fork (.tip ([0x3f76a9d3d71195483aecd8c])) (.tip
    ([0x3f76a9d3d70ed5483b18d8c]))) (.tip ([0x3f76a9d4670ed5483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x3f76a9d3d70ed5483b18d8c])) (.tip ([0x3f76a9d3d712153b3b18d8c]))) (.tip
    ([0x3f76a9d3d71215463aecd8c]))) (.fork (.fork (.tip ([0x3f76a9d3d712153b3b18d8c])) (.tip
    ([0x3f76a9d3b70f55483b18d8c]))) (.tip ([0x3f76a9d3d70ed5483b18d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3f76a9d3b71215463af4d8c])) (.tip
    ([0x3f76a9d3b70f55483b18d8c]))) (.fork (.tip ([0x3f76a9d3b70f55463b20d8c])) (.tip
    ([0x3f76a9d3b70f55483b18d8c])))) (.fork (.fork (.tip ([0x3f76a9d3b71215463af4d8c])) (.tip
    ([0x3f76a9d3b70f55483b18d8c]))) (.tip ([0x3f76a9d3d71215463aecd8c])))) (.fork (.fork (.fork
    (.tip ([0x3f76a9d3d71215463aecd8c])) (.tip ([0x3f76a9d3b70f55463b20d8c]))) (.tip
    ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip ([0x3f76a9d4870ed5463af4d8c])) (.tip
    ([0x3f76a9d3d712153b3b18d8c]))) (.tip ([0x3f76a9d3d71195483aecd8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3f76a9d4670ed5483af4d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.fork (.tip
    ([0x3f76a9d3d71195483aecd8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d4870ed53d3b18d8c])) (.tip ([0x3f76a9d3d712153b3b18d8c]))) (.tip
    ([0x3f76a9d4670ed5483af4d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3b71215463af4d8c])) (.tip
    ([0x3f76a9d3b70f55463b20d8c]))) (.tip ([0x3f76a9d3b712153d3b18d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d4670ed5483af4d8c])) (.tip ([0x3f76a9d3d712153b3b18d8c]))) (.tip
    ([0x3f76a9d4670ed5483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d3d71195483aecd8c])) (.tip ([0x3f76a9d3d70ed5463b20d8c]))) (.fork (.tip
    ([0x3f76a9d3b712153d3b18d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3b71215463af4d8c])) (.tip ([0x3f76a9d3b71215463af4d8c]))) (.tip
    ([0x3f76a9d3d71195483aecd8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d4870ed53d3b18d8c])) (.tip
    ([0x3f76a9d3b71215463af4d8c]))) (.tip ([0x3f76a9d4870ed5463af4d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d4870ed5463af4d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c]))) (.tip
    ([0x3f76a9d3b71195483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d3d70ed5483b18d8c])) (.tip ([0x3f76a9d4870ed5463af4d8c]))) (.tip
    ([0x3f76a9d3d71215463aecd8c]))) (.fork (.fork (.tip ([0x3f76a9d3d70ed5483b18d8c])) (.tip
    ([0x3f76a9d3b70f55483b18d8c]))) (.tip ([0x3f76a9d3b71195483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x3f76a9d3d70ed5483b18d8c])) (.tip ([0x3f76a9d3d70ed5463b20d8c]))) (.tip
    ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip ([0x3f76a9d3d71195483aecd8c])) (.tip
    ([0x3f76a9d3d70ed5483b18d8c]))) (.tip ([0x3f76a9d3d70ed5483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3f76a9d4670ed5483af4d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c])))
    (.fork (.tip ([0x3f76a9d3b71215463af4d8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c])))) (.fork (.fork
    (.tip ([0x3f76a9d3b70f55463b20d8c])) (.tip ([0x3f76a9d3d70ed5463b20d8c]))) (.tip
    ([0x3f76a9d3d71195483aecd8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3d712153b3b18d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.tip ([0x3f76a9d3d70ed5463b20d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3b71215463af4d8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c]))) (.tip
    ([0x3f76a9d4670ed5483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d46712153b3af4d8c])) (.tip ([0x3f76a9d3d71215463aecd8c]))) (.fork (.tip
    ([0x3f76a9d3b70f55483b18d8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3b71215463af4d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.tip
    ([0x3f76a9d4670ed5483af4d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3b70f55463b20d8c])) (.tip
    ([0x3f76a9d3b70f55463b20d8c]))) (.tip ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3b71195483af4d8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c]))) (.tip
    ([0x3f76a9d3b71215463af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d3b712153d3b18d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.fork (.tip
    ([0x3f76a9d3d71215463aecd8c])) (.tip ([0x3f76a9d3d712153b3b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3d70ed5463b20d8c])) (.tip ([0x3f76a9d3d70ed5463b20d8c]))) (.tip
    ([0x3f76a9d3d70ed5483b18d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3d70ed5463b20d8c])) (.tip
    ([0x3f76a9d3b71215463af4d8c]))) (.tip ([0x3f76a9d3b71195483af4d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3d70ed5483b18d8c])) (.tip ([0x3f76a9d3b70f55483b18d8c]))) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d3d70ed5463b20d8c])) (.tip ([0x3f76a9d3b71215463af4d8c]))) (.tip
    ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip ([0x3f76a9d3b71195483af4d8c])) (.tip
    ([0x3f76a9d3b70f55483b18d8c]))) (.tip ([0x3f76a9d3d71195483aecd8c])))) (.fork (.fork (.fork
    (.tip ([0x3f76a9d3d71215463aecd8c])) (.tip ([0x3f76a9d3d712153b3b18d8c]))) (.tip
    ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip ([0x3f76a9d3b70f55483b18d8c])) (.tip
    ([0x3f76a9d3b70f55483b18d8c]))) (.tip ([0x3f76a9d4670ed5483af4d8c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3f76a9d4670ed5483af4d8c])) (.tip
    ([0x3f76a9d3d70ed5483b18d8c]))) (.fork (.tip ([0x3f76a9d3d70ed5463b20d8c])) (.tip
    ([0x3f76a9d3d70ed5483b18d8c])))) (.fork (.fork (.tip ([0x3f76a9d3b71195483af4d8c])) (.tip
    ([0x3f76a9d3b70f55483b18d8c]))) (.tip ([0x3f76a9d3d71215463aecd8c])))) (.fork (.fork (.fork
    (.tip ([0x3f76a9d4870ed5463af4d8c])) (.tip ([0x3f76a9d3b70f55463b20d8c]))) (.tip
    ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip ([0x3f76a9d4870ed5463af4d8c])) (.tip
    ([0x3f76a9d3d70ed5483b18d8c]))) (.tip ([0x3f76a9d3b71195483af4d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3f76a9d4670ed5483af4d8c])) (.tip ([0x3f76a9d3d712153b3b18d8c]))) (.fork (.tip
    ([0x3f76a9d3d71195483aecd8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3d712153b3b18d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c]))) (.tip
    ([0x3f76a9d4670ed5483af4d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3b71215463af4d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.tip ([0x3f76a9d3d712153b3b18d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3d70ed5483b18d8c])) (.tip ([0x3f76a9d3b70f55483b18d8c]))) (.tip
    ([0x3f76a9d3d70ed5483b18d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d3b71195483af4d8c])) (.tip ([0x3f76a9d4870ed5463af4d8c]))) (.fork (.tip
    ([0x3f76a9d3d71215463aecd8c])) (.tip ([0x3f76a9d3b712153d3b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d4870ed5463af4d8c])) (.tip ([0x3f76a9d4870ed5463af4d8c]))) (.tip
    ([0x3f76a9d3d71195483aecd8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d46712153b3af4d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.tip ([0x3f76a9d3d70ed5463b20d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3d70ed5463b20d8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c]))) (.tip
    ([0x3f76a9d3b70f55483b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d46712153b3af4d8c])) (.tip ([0x3f76a9d3d70ed5463b20d8c]))) (.fork (.tip
    ([0x3f76a9d3b71195483af4d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d46712153b3af4d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.tip
    ([0x3f76a9d3b71195483af4d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3d70ed5483b18d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.tip ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3b71195483af4d8c])) (.tip ([0x3f76a9d3b70f55483b18d8c]))) (.tip
    ([0x3f76a9d4870ed53d3b18d8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d46712153b3af4d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c]))) (.fork (.tip
    ([0x3f76a9d3d70ed5483b18d8c])) (.tip ([0x3f76a9d3b70f55483b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3b70f55463b20d8c])) (.tip ([0x3f76a9d3b70f55483b18d8c]))) (.tip
    ([0x3f76a9d3d71195483aecd8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3b71215463af4d8c])) (.tip
    ([0x3f76a9d3b70f55463b20d8c]))) (.tip ([0x3f76a9d3b70f55463b20d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3b70f55463b20d8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c]))) (.tip
    ([0x3f76a9d4670ed5483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d46712153b3af4d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c]))) (.fork (.tip
    ([0x3f76a9d3d71195483aecd8c])) (.tip ([0x3f76a9d3b70f55483b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d4870ed5463af4d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.tip
    ([0x3f76a9d3b71195483af4d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3b70f55463b20d8c])) (.tip
    ([0x3f76a9d3b70f55463b20d8c]))) (.tip ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d4670ed5483af4d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c]))) (.tip
    ([0x3f76a9d3d71215463aecd8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d4870ed53d3b18d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.fork (.tip
    ([0x3f76a9d3d71215463aecd8c])) (.tip ([0x3f76a9d3b712153d3b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3d70ed5463b20d8c])) (.tip ([0x3f76a9d3d71215463aecd8c]))) (.tip
    ([0x3f76a9d3d70ed5483b18d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d4870ed5463af4d8c])) (.tip
    ([0x3f76a9d4870ed5463af4d8c]))) (.tip ([0x3f76a9d3d71195483aecd8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3d70ed5483b18d8c])) (.tip ([0x3f76a9d3b70f55483b18d8c]))) (.tip
    ([0x3f76a9d3b71215463af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d4870ed53d3b18d8c])) (.tip ([0x3f76a9d3b71215463af4d8c]))) (.tip
    ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip ([0x3f76a9d3d71195483aecd8c])) (.tip
    ([0x3f76a9d3b70f55483b18d8c]))) (.tip ([0x3f76a9d4670ed5483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x3f76a9d3d70ed5483b18d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c]))) (.tip
    ([0x3f76a9d3d71215463aecd8c]))) (.fork (.fork (.tip ([0x3f76a9d3d70ed5483b18d8c])) (.tip
    ([0x3f76a9d3b70f55483b18d8c]))) (.tip ([0x3f76a9d4670ed5483af4d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3f76a9d4870ed5463af4d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.fork (.tip ([0x3f76a9d3b70f55463b20d8c])) (.tip
    ([0x3f76a9d3d70ed5483b18d8c])))) (.fork (.fork (.tip ([0x3f76a9d3b71215463af4d8c])) (.tip
    ([0x3f76a9d3d70ed5483b18d8c]))) (.tip ([0x3f76a9d46712153b3af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x3f76a9d3d71215463aecd8c])) (.tip ([0x3f76a9d3b70f55463b20d8c]))) (.tip
    ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip ([0x3f76a9d3b70f55463b20d8c])) (.tip
    ([0x3f76a9d4870ed53d3b18d8c]))) (.tip ([0x3f76a9d3d71195483aecd8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3f76a9d3b71195483af4d8c])) (.tip ([0x3f76a9d3b70f55483b18d8c]))) (.fork (.tip
    ([0x3f76a9d3d70ed5483b18d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3d712153b3b18d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c]))) (.tip
    ([0x3f76a9d3b70f55483b18d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d4870ed5463af4d8c])) (.tip
    ([0x3f76a9d3b70f55463b20d8c]))) (.tip ([0x3f76a9d3d71195483aecd8c]))) (.fork (.fork (.tip
    ([0x3f76a9d4670ed5483af4d8c])) (.tip ([0x3f76a9d3d712153b3b18d8c]))) (.tip
    ([0x3f76a9d4670ed5483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d3d71195483aecd8c])) (.tip ([0x3f76a9d3d712153b3b18d8c]))) (.fork (.tip
    ([0x3f76a9d3b712153d3b18d8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d3b70f55463b20d8c])) (.tip ([0x3f76a9d3b70f55463b20d8c]))) (.tip
    ([0x3f76a9d3d71195483aecd8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3b712153d3b18d8c])) (.tip
    ([0x3f76a9d4870ed5463af4d8c]))) (.tip ([0x3f76a9d3b71195483af4d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3b71215463af4d8c])) (.tip ([0x3f76a9d4870ed53d3b18d8c]))) (.tip
    ([0x3f76a9d3b71195483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d4670ed5483af4d8c])) (.tip ([0x3f76a9d3b71215463af4d8c]))) (.tip
    ([0x3f76a9d3d71215463aecd8c]))) (.fork (.fork (.tip ([0x3f76a9d3d70ed5483b18d8c])) (.tip
    ([0x3f76a9d3d70ed5483b18d8c]))) (.tip ([0x3f76a9d3d70ed5483b18d8c])))) (.fork (.fork (.fork
    (.tip ([0x3f76a9d3d70ed5483b18d8c])) (.tip ([0x3f76a9d3b70f55463b20d8c]))) (.tip
    ([0x3f76a9d3d71215463aecd8c]))) (.fork (.fork (.tip ([0x3f76a9d3d71195483aecd8c])) (.tip
    ([0x3f76a9d3b70f55483b18d8c]))) (.tip ([0x3f76a9d3d70ed5483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3f76a9d4870ed5463af4d8c])) (.tip ([0x3f76a9d3d70ed5463b20d8c])))
    (.fork (.tip ([0x3f76a9d3b71215463af4d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c])))) (.fork (.fork
    (.tip ([0x3f76a9d4870ed5463af4d8c])) (.tip ([0x3f76a9d3b70f55463b20d8c]))) (.tip
    ([0x3f76a9d3d70ed5483b18d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d46712153b3af4d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.tip ([0x3f76a9d3b70f55463b20d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3d70ed5463b20d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c]))) (.tip
    ([0x3f76a9d3d71195483aecd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d46712153b3af4d8c])) (.tip ([0x3f76a9d3d70ed5463b20d8c]))) (.fork (.tip
    ([0x3f76a9d3b70f55483b18d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d46712153b3af4d8c])) (.tip ([0x3f76a9d3d712153b3b18d8c]))) (.tip
    ([0x3f76a9d4670ed5483af4d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3b70f55463b20d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.tip ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3d70ed5483b18d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c]))) (.tip
    ([0x3f76a9d3b71215463af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d4870ed53d3b18d8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.fork (.tip
    ([0x3f76a9d3b71215463af4d8c])) (.tip ([0x3f76a9d3b712153d3b18d8c])))) (.fork (.fork (.tip
    ([0x3f76a9d4870ed5463af4d8c])) (.tip ([0x3f76a9d3d70ed5463b20d8c]))) (.tip
    ([0x3f76a9d3b71195483af4d8c])))) (.fork (.fork (.fork (.tip ([0x3f76a9d3b70f55463b20d8c])) (.tip
    ([0x3f76a9d3d70ed5463b20d8c]))) (.tip ([0x3f76a9d3d71195483aecd8c]))) (.fork (.fork (.tip
    ([0x3f76a9d3b70f55483b18d8c])) (.tip ([0x3f76a9d3b70f55483b18d8c]))) (.tip
    ([0x3f76a9d3b70f55463b20d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f76a9d4870ed5463af4d8c])) (.tip ([0x3f76a9d3d71215463aecd8c]))) (.tip
    ([0x3f76a9d3b71215463af4d8c]))) (.fork (.fork (.tip ([0x3f76a9d3d70ed5463b20d8c])) (.tip
    ([0x3f76a9d3d70ed5483b18d8c]))) (.tip ([0x3f76a9d3b71195483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x3f76a9d3d71215463aecd8c])) (.tip ([0x3f76a9d3d70ed5483b18d8c]))) (.tip
    ([0x3f76a9d3d71215463aecd8c]))) (.fork (.fork (.tip ([0x3f76a9d3d71215463aecd8c])) (.tip
    ([0x3f76a9d3b70f55483b18d8c]))) (.tip ([0x3f76a9d3b71195483af4d8c])))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2a76fdd46712153b3af4d8c])) (.tip
    ([0x2a76fdd4670ed5483af4d8c]))) (.fork (.tip ([0x2a76fdd3b71215463af4d8c])) (.tip
    ([0x2a76fdd3d70ed5483b18d8c])))) (.fork (.fork (.tip ([0x2a76fdd3b71215463af4d8c])) (.tip
    ([0x2a76fdd3d70ed5483b18d8c]))) (.tip ([0x2a76fdd3b71215463af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x2a76fdd3d70ed5463b20d8c])) (.tip ([0x2a76fdd3d70ed5463b20d8c]))) (.tip
    ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip ([0x2a76fdd4870ed5463af4d8c])) (.tip
    ([0x2a76fdd3b70f55483b18d8c]))) (.tip ([0x2a76fdd3d71195483aecd8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2a76fdd3b71215463af4d8c])) (.tip ([0x2a76fdd3d712153b3b18d8c]))) (.fork (.tip
    ([0x2a76fdd3d71215463aecd8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd4870ed5463af4d8c])) (.tip ([0x2a76fdd3d712153b3b18d8c]))) (.tip
    ([0x2a76fdd3b71195483af4d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3b71215463af4d8c])) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))) (.tip ([0x2a76fdd3d71195483aecd8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3b71195483af4d8c])) (.tip ([0x2a76fdd3b70f55483b18d8c]))) (.tip
    ([0x2a76fdd4670ed5483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd3b71215463af4d8c])) (.tip ([0x2a76fdd4870ed5463af4d8c]))) (.fork (.tip
    ([0x2a76fdd3d71215463aecd8c])) (.tip ([0x2a76fdd3b70f55483b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd3d70ed5463b20d8c])) (.tip ([0x2a76fdd3d70ed5463b20d8c]))) (.tip
    ([0x2a76fdd3d70ed5483b18d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3b71215463af4d8c])) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))) (.tip ([0x2a76fdd4870ed5463af4d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd4870ed5463af4d8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c]))) (.tip
    ([0x2a76fdd3d71195483aecd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd3d712153b3b18d8c])) (.tip ([0x2a76fdd3d70ed5463b20d8c]))) (.fork (.tip
    ([0x2a76fdd4670ed5483af4d8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd3b71215463af4d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c]))) (.tip
    ([0x2a76fdd4670ed5483af4d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3d70ed5463b20d8c])) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))) (.tip ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd4670ed5483af4d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c]))) (.tip
    ([0x2a76fdd3d70ed5483b18d8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd3b71195483af4d8c])) (.tip ([0x2a76fdd3d712153b3b18d8c]))) (.fork (.tip
    ([0x2a76fdd3d712153b3b18d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd3b70f55463b20d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c]))) (.tip
    ([0x2a76fdd46712153b3af4d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3d712153b3b18d8c])) (.tip
    ([0x2a76fdd3b70f55463b20d8c]))) (.tip ([0x2a76fdd3d70ed5463b20d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3b70f55463b20d8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c]))) (.tip
    ([0x2a76fdd3b71195483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd46712153b3af4d8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c]))) (.fork (.tip
    ([0x2a76fdd3b71195483af4d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd3d712153b3b18d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c]))) (.tip
    ([0x2a76fdd3d71195483aecd8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3b70f55463b20d8c])) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))) (.tip ([0x2a76fdd3d71195483aecd8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3d70ed5483b18d8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c]))) (.tip
    ([0x2a76fdd3b71195483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd3b712153d3b18d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c]))) (.fork (.tip
    ([0x2a76fdd3d71215463aecd8c])) (.tip ([0x2a76fdd3d712153b3b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd3b70f55463b20d8c])) (.tip ([0x2a76fdd3d71215463aecd8c]))) (.tip
    ([0x2a76fdd3b71195483af4d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd4870ed5463af4d8c])) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))) (.tip ([0x2a76fdd3d71195483aecd8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3d70ed5483b18d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c]))) (.tip
    ([0x2a76fdd3d71215463aecd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd3b71215463af4d8c])) (.tip ([0x2a76fdd3d71215463aecd8c]))) (.tip
    ([0x2a76fdd3d71215463aecd8c]))) (.fork (.fork (.tip ([0x2a76fdd3d71195483aecd8c])) (.tip
    ([0x2a76fdd3d70ed5483b18d8c]))) (.tip ([0x2a76fdd4670ed5483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x2a76fdd3d70ed5483b18d8c])) (.tip ([0x2a76fdd3d712153b3b18d8c]))) (.tip
    ([0x2a76fdd3d71215463aecd8c]))) (.fork (.fork (.tip ([0x2a76fdd3d712153b3b18d8c])) (.tip
    ([0x2a76fdd3b70f55483b18d8c]))) (.tip ([0x2a76fdd3d70ed5483b18d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2a76fdd3b71215463af4d8c])) (.tip
    ([0x2a76fdd3b70f55483b18d8c]))) (.fork (.tip ([0x2a76fdd3b70f55463b20d8c])) (.tip
    ([0x2a76fdd3b70f55483b18d8c])))) (.fork (.fork (.tip ([0x2a76fdd3b71215463af4d8c])) (.tip
    ([0x2a76fdd3b70f55483b18d8c]))) (.tip ([0x2a76fdd3d71215463aecd8c])))) (.fork (.fork (.fork
    (.tip ([0x2a76fdd3d71215463aecd8c])) (.tip ([0x2a76fdd3b70f55463b20d8c]))) (.tip
    ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip ([0x2a76fdd4870ed5463af4d8c])) (.tip
    ([0x2a76fdd3d712153b3b18d8c]))) (.tip ([0x2a76fdd3d71195483aecd8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2a76fdd4670ed5483af4d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c]))) (.fork (.tip
    ([0x2a76fdd3d71195483aecd8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd4870ed53d3b18d8c])) (.tip ([0x2a76fdd3d712153b3b18d8c]))) (.tip
    ([0x2a76fdd4670ed5483af4d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3b71215463af4d8c])) (.tip
    ([0x2a76fdd3b70f55463b20d8c]))) (.tip ([0x2a76fdd3b712153d3b18d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd4670ed5483af4d8c])) (.tip ([0x2a76fdd3d712153b3b18d8c]))) (.tip
    ([0x2a76fdd4670ed5483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd3d71195483aecd8c])) (.tip ([0x2a76fdd3d70ed5463b20d8c]))) (.fork (.tip
    ([0x2a76fdd3b712153d3b18d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd3b71215463af4d8c])) (.tip ([0x2a76fdd3b71215463af4d8c]))) (.tip
    ([0x2a76fdd3d71195483aecd8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd4870ed53d3b18d8c])) (.tip
    ([0x2a76fdd3b71215463af4d8c]))) (.tip ([0x2a76fdd4870ed5463af4d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd4870ed5463af4d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c]))) (.tip
    ([0x2a76fdd3b71195483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd3d70ed5483b18d8c])) (.tip ([0x2a76fdd4870ed5463af4d8c]))) (.tip
    ([0x2a76fdd3d71215463aecd8c]))) (.fork (.fork (.tip ([0x2a76fdd3d70ed5483b18d8c])) (.tip
    ([0x2a76fdd3b70f55483b18d8c]))) (.tip ([0x2a76fdd3b71195483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x2a76fdd3d70ed5483b18d8c])) (.tip ([0x2a76fdd3d70ed5463b20d8c]))) (.tip
    ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip ([0x2a76fdd3d71195483aecd8c])) (.tip
    ([0x2a76fdd3d70ed5483b18d8c]))) (.tip ([0x2a76fdd3d70ed5483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2a76fdd4670ed5483af4d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c])))
    (.fork (.tip ([0x2a76fdd3b71215463af4d8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c])))) (.fork (.fork
    (.tip ([0x2a76fdd3b70f55463b20d8c])) (.tip ([0x2a76fdd3d70ed5463b20d8c]))) (.tip
    ([0x2a76fdd3d71195483aecd8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3d712153b3b18d8c])) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))) (.tip ([0x2a76fdd3d70ed5463b20d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3b71215463af4d8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c]))) (.tip
    ([0x2a76fdd4670ed5483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd46712153b3af4d8c])) (.tip ([0x2a76fdd3d71215463aecd8c]))) (.fork (.tip
    ([0x2a76fdd3b70f55483b18d8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd3b71215463af4d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c]))) (.tip
    ([0x2a76fdd4670ed5483af4d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3b70f55463b20d8c])) (.tip
    ([0x2a76fdd3b70f55463b20d8c]))) (.tip ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3b71195483af4d8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c]))) (.tip
    ([0x2a76fdd3b71215463af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd3b712153d3b18d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c]))) (.fork (.tip
    ([0x2a76fdd3d71215463aecd8c])) (.tip ([0x2a76fdd3d712153b3b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd3d70ed5463b20d8c])) (.tip ([0x2a76fdd3d70ed5463b20d8c]))) (.tip
    ([0x2a76fdd3d70ed5483b18d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3d70ed5463b20d8c])) (.tip
    ([0x2a76fdd3b71215463af4d8c]))) (.tip ([0x2a76fdd3b71195483af4d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3d70ed5483b18d8c])) (.tip ([0x2a76fdd3b70f55483b18d8c]))) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd3d70ed5463b20d8c])) (.tip ([0x2a76fdd3b71215463af4d8c]))) (.tip
    ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip ([0x2a76fdd3b71195483af4d8c])) (.tip
    ([0x2a76fdd3b70f55483b18d8c]))) (.tip ([0x2a76fdd3d71195483aecd8c])))) (.fork (.fork (.fork
    (.tip ([0x2a76fdd3d71215463aecd8c])) (.tip ([0x2a76fdd3d712153b3b18d8c]))) (.tip
    ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip ([0x2a76fdd3b70f55483b18d8c])) (.tip
    ([0x2a76fdd3b70f55483b18d8c]))) (.tip ([0x2a76fdd4670ed5483af4d8c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2a76fdd4670ed5483af4d8c])) (.tip
    ([0x2a76fdd3d70ed5483b18d8c]))) (.fork (.tip ([0x2a76fdd3d70ed5463b20d8c])) (.tip
    ([0x2a76fdd3d70ed5483b18d8c])))) (.fork (.fork (.tip ([0x2a76fdd3b71195483af4d8c])) (.tip
    ([0x2a76fdd3b70f55483b18d8c]))) (.tip ([0x2a76fdd3d71215463aecd8c])))) (.fork (.fork (.fork
    (.tip ([0x2a76fdd4870ed5463af4d8c])) (.tip ([0x2a76fdd3b70f55463b20d8c]))) (.tip
    ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip ([0x2a76fdd4870ed5463af4d8c])) (.tip
    ([0x2a76fdd3d70ed5483b18d8c]))) (.tip ([0x2a76fdd3b71195483af4d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2a76fdd4670ed5483af4d8c])) (.tip ([0x2a76fdd3d712153b3b18d8c]))) (.fork (.tip
    ([0x2a76fdd3d71195483aecd8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd3d712153b3b18d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c]))) (.tip
    ([0x2a76fdd4670ed5483af4d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3b71215463af4d8c])) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))) (.tip ([0x2a76fdd3d712153b3b18d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3d70ed5483b18d8c])) (.tip ([0x2a76fdd3b70f55483b18d8c]))) (.tip
    ([0x2a76fdd3d70ed5483b18d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd3b71195483af4d8c])) (.tip ([0x2a76fdd4870ed5463af4d8c]))) (.fork (.tip
    ([0x2a76fdd3d71215463aecd8c])) (.tip ([0x2a76fdd3b712153d3b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd4870ed5463af4d8c])) (.tip ([0x2a76fdd4870ed5463af4d8c]))) (.tip
    ([0x2a76fdd3d71195483aecd8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd46712153b3af4d8c])) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))) (.tip ([0x2a76fdd3d70ed5463b20d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3d70ed5463b20d8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c]))) (.tip
    ([0x2a76fdd3b70f55483b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd46712153b3af4d8c])) (.tip ([0x2a76fdd3d70ed5463b20d8c]))) (.fork (.tip
    ([0x2a76fdd3b71195483af4d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd46712153b3af4d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c]))) (.tip
    ([0x2a76fdd3b71195483af4d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3d70ed5483b18d8c])) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))) (.tip ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3b71195483af4d8c])) (.tip ([0x2a76fdd3b70f55483b18d8c]))) (.tip
    ([0x2a76fdd4870ed53d3b18d8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd46712153b3af4d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c]))) (.fork (.tip
    ([0x2a76fdd3d70ed5483b18d8c])) (.tip ([0x2a76fdd3b70f55483b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd3b70f55463b20d8c])) (.tip ([0x2a76fdd3b70f55483b18d8c]))) (.tip
    ([0x2a76fdd3d71195483aecd8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3b71215463af4d8c])) (.tip
    ([0x2a76fdd3b70f55463b20d8c]))) (.tip ([0x2a76fdd3b70f55463b20d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3b70f55463b20d8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c]))) (.tip
    ([0x2a76fdd4670ed5483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd46712153b3af4d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c]))) (.fork (.tip
    ([0x2a76fdd3d71195483aecd8c])) (.tip ([0x2a76fdd3b70f55483b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd4870ed5463af4d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c]))) (.tip
    ([0x2a76fdd3b71195483af4d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3b70f55463b20d8c])) (.tip
    ([0x2a76fdd3b70f55463b20d8c]))) (.tip ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd4670ed5483af4d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c]))) (.tip
    ([0x2a76fdd3d71215463aecd8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd4870ed53d3b18d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c]))) (.fork (.tip
    ([0x2a76fdd3d71215463aecd8c])) (.tip ([0x2a76fdd3b712153d3b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd3d70ed5463b20d8c])) (.tip ([0x2a76fdd3d71215463aecd8c]))) (.tip
    ([0x2a76fdd3d70ed5483b18d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd4870ed5463af4d8c])) (.tip
    ([0x2a76fdd4870ed5463af4d8c]))) (.tip ([0x2a76fdd3d71195483aecd8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3d70ed5483b18d8c])) (.tip ([0x2a76fdd3b70f55483b18d8c]))) (.tip
    ([0x2a76fdd3b71215463af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd4870ed53d3b18d8c])) (.tip ([0x2a76fdd3b71215463af4d8c]))) (.tip
    ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip ([0x2a76fdd3d71195483aecd8c])) (.tip
    ([0x2a76fdd3b70f55483b18d8c]))) (.tip ([0x2a76fdd4670ed5483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x2a76fdd3d70ed5483b18d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c]))) (.tip
    ([0x2a76fdd3d71215463aecd8c]))) (.fork (.fork (.tip ([0x2a76fdd3d70ed5483b18d8c])) (.tip
    ([0x2a76fdd3b70f55483b18d8c]))) (.tip ([0x2a76fdd4670ed5483af4d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2a76fdd4870ed5463af4d8c])) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))) (.fork (.tip ([0x2a76fdd3b70f55463b20d8c])) (.tip
    ([0x2a76fdd3d70ed5483b18d8c])))) (.fork (.fork (.tip ([0x2a76fdd3b71215463af4d8c])) (.tip
    ([0x2a76fdd3d70ed5483b18d8c]))) (.tip ([0x2a76fdd46712153b3af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x2a76fdd3d71215463aecd8c])) (.tip ([0x2a76fdd3b70f55463b20d8c]))) (.tip
    ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip ([0x2a76fdd3b70f55463b20d8c])) (.tip
    ([0x2a76fdd4870ed53d3b18d8c]))) (.tip ([0x2a76fdd3d71195483aecd8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2a76fdd3b71195483af4d8c])) (.tip ([0x2a76fdd3b70f55483b18d8c]))) (.fork (.tip
    ([0x2a76fdd3d70ed5483b18d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd3d712153b3b18d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c]))) (.tip
    ([0x2a76fdd3b70f55483b18d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd4870ed5463af4d8c])) (.tip
    ([0x2a76fdd3b70f55463b20d8c]))) (.tip ([0x2a76fdd3d71195483aecd8c]))) (.fork (.fork (.tip
    ([0x2a76fdd4670ed5483af4d8c])) (.tip ([0x2a76fdd3d712153b3b18d8c]))) (.tip
    ([0x2a76fdd4670ed5483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd3d71195483aecd8c])) (.tip ([0x2a76fdd3d712153b3b18d8c]))) (.fork (.tip
    ([0x2a76fdd3b712153d3b18d8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd3b70f55463b20d8c])) (.tip ([0x2a76fdd3b70f55463b20d8c]))) (.tip
    ([0x2a76fdd3d71195483aecd8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3b712153d3b18d8c])) (.tip
    ([0x2a76fdd4870ed5463af4d8c]))) (.tip ([0x2a76fdd3b71195483af4d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3b71215463af4d8c])) (.tip ([0x2a76fdd4870ed53d3b18d8c]))) (.tip
    ([0x2a76fdd3b71195483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd4670ed5483af4d8c])) (.tip ([0x2a76fdd3b71215463af4d8c]))) (.tip
    ([0x2a76fdd3d71215463aecd8c]))) (.fork (.fork (.tip ([0x2a76fdd3d70ed5483b18d8c])) (.tip
    ([0x2a76fdd3d70ed5483b18d8c]))) (.tip ([0x2a76fdd3d70ed5483b18d8c])))) (.fork (.fork (.fork
    (.tip ([0x2a76fdd3d70ed5483b18d8c])) (.tip ([0x2a76fdd3b70f55463b20d8c]))) (.tip
    ([0x2a76fdd3d71215463aecd8c]))) (.fork (.fork (.tip ([0x2a76fdd3d71195483aecd8c])) (.tip
    ([0x2a76fdd3b70f55483b18d8c]))) (.tip ([0x2a76fdd3d70ed5483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2a76fdd4870ed5463af4d8c])) (.tip ([0x2a76fdd3d70ed5463b20d8c])))
    (.fork (.tip ([0x2a76fdd3b71215463af4d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c])))) (.fork (.fork
    (.tip ([0x2a76fdd4870ed5463af4d8c])) (.tip ([0x2a76fdd3b70f55463b20d8c]))) (.tip
    ([0x2a76fdd3d70ed5483b18d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd46712153b3af4d8c])) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))) (.tip ([0x2a76fdd3b70f55463b20d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3d70ed5463b20d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c]))) (.tip
    ([0x2a76fdd3d71195483aecd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd46712153b3af4d8c])) (.tip ([0x2a76fdd3d70ed5463b20d8c]))) (.fork (.tip
    ([0x2a76fdd3b70f55483b18d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd46712153b3af4d8c])) (.tip ([0x2a76fdd3d712153b3b18d8c]))) (.tip
    ([0x2a76fdd4670ed5483af4d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3b70f55463b20d8c])) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))) (.tip ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3d70ed5483b18d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c]))) (.tip
    ([0x2a76fdd3b71215463af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd4870ed53d3b18d8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c]))) (.fork (.tip
    ([0x2a76fdd3b71215463af4d8c])) (.tip ([0x2a76fdd3b712153d3b18d8c])))) (.fork (.fork (.tip
    ([0x2a76fdd4870ed5463af4d8c])) (.tip ([0x2a76fdd3d70ed5463b20d8c]))) (.tip
    ([0x2a76fdd3b71195483af4d8c])))) (.fork (.fork (.fork (.tip ([0x2a76fdd3b70f55463b20d8c])) (.tip
    ([0x2a76fdd3d70ed5463b20d8c]))) (.tip ([0x2a76fdd3d71195483aecd8c]))) (.fork (.fork (.tip
    ([0x2a76fdd3b70f55483b18d8c])) (.tip ([0x2a76fdd3b70f55483b18d8c]))) (.tip
    ([0x2a76fdd3b70f55463b20d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2a76fdd4870ed5463af4d8c])) (.tip ([0x2a76fdd3d71215463aecd8c]))) (.tip
    ([0x2a76fdd3b71215463af4d8c]))) (.fork (.fork (.tip ([0x2a76fdd3d70ed5463b20d8c])) (.tip
    ([0x2a76fdd3d70ed5483b18d8c]))) (.tip ([0x2a76fdd3b71195483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x2a76fdd3d71215463aecd8c])) (.tip ([0x2a76fdd3d70ed5483b18d8c]))) (.tip
    ([0x2a76fdd3d71215463aecd8c]))) (.fork (.fork (.tip ([0x2a76fdd3d71215463aecd8c])) (.tip
    ([0x2a76fdd3b70f55483b18d8c]))) (.tip ([0x2a76fdd3b71195483af4d8c]))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x487519c3f3af4d88])) (.tip ([0x3f7519c483af4d88]))) (.fork (.tip
    ([0x4874fdc3d3b18d88])) (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip
    ([0x3f7519c483af4d88])) (.tip ([0x3d74fdc483b18d88]))) (.tip ([0x4874fdc463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x4874f5c463afcd88])) (.tip ([0x4874f5c463afcd88]))) (.tip
    ([0x3d74fdc463b20d88]))) (.fork (.fork (.tip ([0x4874fdc463af4d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.tip ([0x4674f5c483afcd88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4874fdc463af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x4874f5c463afcd88]))
    (.tip ([0x4874f5c3f3b18d88])))) (.fork (.fork (.tip ([0x4874f5c3f3b18d88])) (.tip
    ([0x4874fdc3d3b18d88]))) (.tip ([0x4674fdc483af4d88])))) (.fork (.fork (.fork (.tip
    ([0x4874fdc463af4d88])) (.tip ([0x3d74fdc463b20d88]))) (.tip ([0x3f7521c463af4d88]))) (.fork
    (.fork (.tip ([0x4874f5c3f3b18d88])) (.tip ([0x3d74fdc483b18d88]))) (.tip
    ([0x3f74f5c463b20d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x4874fdc463af4d88]))
    (.tip ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f74f5c483b18d88])) (.tip
    ([0x4874fdc3d3b18d88])))) (.fork (.fork (.tip ([0x4874fdc463af4d88])) (.tip
    ([0x4874fdc463af4d88]))) (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.fork (.tip
    ([0x3f7521c3d3b18d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x4674f5c483afcd88]))) (.fork
    (.fork (.tip ([0x3d74fdc483b18d88])) (.tip ([0x3f7521c3d3b18d88]))) (.tip
    ([0x4674f5c483afcd88]))))) (.fork (.fork (.fork (.fork (.tip ([0x487519c3f3af4d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x4874fdc463af4d88])) (.tip ([0x3f74f5c483b18d88]))))
    (.fork (.fork (.tip ([0x4674f5c483afcd88])) (.tip ([0x3f74f5c483b18d88]))) (.tip
    ([0x4674fdc483af4d88])))) (.fork (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.tip ([0x4874f5c463afcd88]))) (.fork (.fork (.tip
    ([0x4874f5c3f3b18d88])) (.tip ([0x3d74fdc483b18d88]))) (.tip ([0x4874fdc463af4d88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x4674fdc483af4d88])) (.tip ([0x3f74f5c483b18d88])))
    (.fork (.tip ([0x4874fdc463af4d88])) (.tip ([0x3d74fdc483b18d88])))) (.fork (.fork (.tip
    ([0x3d74fdc463b20d88])) (.tip ([0x3d74fdc483b18d88]))) (.tip ([0x487519c3f3af4d88])))) (.fork
    (.fork (.fork (.tip ([0x487519c3f3af4d88])) (.tip ([0x3d74fdc463b20d88]))) (.tip
    ([0x4674f5c483afcd88]))) (.fork (.fork (.tip ([0x3f74f5c463b20d88])) (.tip
    ([0x3f7521c3d3b18d88]))) (.tip ([0x4674f5c483afcd88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x487519c3f3af4d88])) (.tip ([0x4874f5c3f3b18d88]))) (.fork (.tip ([0x4874fdc463af4d88]))
    (.tip ([0x3f7521c3d3b18d88])))) (.fork (.fork (.tip ([0x487519c3f3af4d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.tip ([0x4674f5c483afcd88])))) (.fork (.fork (.fork (.tip
    ([0x3d74fdc463b20d88])) (.tip ([0x3d74fdc463b20d88]))) (.tip ([0x3f7521c463af4d88]))) (.fork
    (.fork (.tip ([0x4874fdc463af4d88])) (.tip ([0x4874fdc3d3b18d88]))) (.tip
    ([0x3f7519c483af4d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x4874fdc3d3b18d88]))
    (.tip ([0x3f7521c463af4d88]))) (.fork (.tip ([0x3d74fdc483b18d88])) (.tip
    ([0x4874f5c3f3b18d88])))) (.fork (.fork (.tip ([0x3f74f5c463b20d88])) (.tip
    ([0x4874f5c463afcd88]))) (.tip ([0x4674f5c483afcd88])))) (.fork (.fork (.fork (.tip
    ([0x3f74f5c463b20d88])) (.tip ([0x3f7521c463af4d88]))) (.tip ([0x4674f5c483afcd88]))) (.fork
    (.fork (.tip ([0x4674fdc483af4d88])) (.tip ([0x3d74fdc483b18d88]))) (.tip
    ([0x4674fdc483af4d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7521c463af4d88])) (.tip
    ([0x4874f5c463afcd88]))) (.tip ([0x4874fdc463af4d88]))) (.fork (.fork (.tip
    ([0x3f74f5c463b20d88])) (.tip ([0x3d74fdc483b18d88]))) (.tip ([0x3f7519c483af4d88])))) (.fork
    (.fork (.fork (.tip ([0x4874f5c463afcd88])) (.tip ([0x4874fdc3d3b18d88]))) (.tip
    ([0x4874fdc463af4d88]))) (.fork (.fork (.tip ([0x3f7521c463af4d88])) (.tip
    ([0x3d74fdc483b18d88]))) (.tip ([0x3f7521c3d3b18d88])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4874fdc463af4d88])) (.tip ([0x3f7519c483af4d88]))) (.fork (.tip
    ([0x4874f5c463afcd88])) (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip
    ([0x4874fdc463af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip ([0x4874f5c463afcd88])))) (.fork
    (.fork (.fork (.tip ([0x4874fdc463af4d88])) (.tip ([0x3d74fdc463b20d88]))) (.tip
    ([0x4674fdc483af4d88]))) (.fork (.fork (.tip ([0x3f74f5c463b20d88])) (.tip
    ([0x4874f5c3f3b18d88]))) (.tip ([0x3f7519c483af4d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4674fdc483af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x4874fdc463af4d88]))
    (.tip ([0x4874fdc3d3b18d88])))) (.fork (.fork (.tip ([0x4874f5c3f3b18d88])) (.tip
    ([0x4874fdc3d3b18d88]))) (.tip ([0x3f7519c483af4d88])))) (.fork (.fork (.fork (.tip
    ([0x3d74fdc463b20d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x3f7521c463af4d88]))) (.fork
    (.fork (.tip ([0x3d74fdc483b18d88])) (.tip ([0x4874f5c3f3b18d88]))) (.tip
    ([0x3f7519c483af4d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x4674f5c483afcd88]))
    (.tip ([0x4874fdc3d3b18d88]))) (.fork (.tip ([0x4674f5c483afcd88])) (.tip
    ([0x3f7521c3d3b18d88])))) (.fork (.fork (.tip ([0x3d74fdc463b20d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.tip ([0x4674f5c483afcd88])))) (.fork (.fork (.fork (.tip
    ([0x3f7521c463af4d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x3f74f5c483b18d88]))) (.fork
    (.fork (.tip ([0x3f7519c483af4d88])) (.tip ([0x3f7521c3d3b18d88]))) (.tip
    ([0x3d74fdc483b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7519c483af4d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x4874fdc463af4d88])) (.tip ([0x4874fdc3d3b18d88]))))
    (.fork (.fork (.tip ([0x4674fdc483af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip
    ([0x3f74f5c483b18d88])))) (.fork (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.tip ([0x4874f5c463afcd88]))) (.fork (.fork (.tip
    ([0x4874fdc463af4d88])) (.tip ([0x3d74fdc483b18d88]))) (.tip ([0x4874fdc463af4d88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3f7519c483af4d88])) (.tip ([0x3d74fdc483b18d88])))
    (.fork (.tip ([0x4674f5c483afcd88])) (.tip ([0x4874fdc3d3b18d88])))) (.fork (.fork (.tip
    ([0x3f7521c463af4d88])) (.tip ([0x3d74fdc463b20d88]))) (.tip ([0x4674f5c483afcd88])))) (.fork
    (.fork (.fork (.tip ([0x487519c3f3af4d88])) (.tip ([0x3d74fdc463b20d88]))) (.tip
    ([0x3f7519c483af4d88]))) (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip
    ([0x3f7521c3d3b18d88]))) (.tip ([0x4674fdc483af4d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x487519c3f3af4d88])) (.tip ([0x4874fdc3d3b18d88]))) (.fork (.tip ([0x4874fdc463af4d88]))
    (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip ([0x4874fdc463af4d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.tip ([0x3f7519c483af4d88])))) (.fork (.fork (.fork (.tip
    ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x4874fdc463af4d88]))) (.fork
    (.fork (.tip ([0x3d74fdc463b20d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip
    ([0x4674fdc483af4d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x4874fdc3d3b18d88]))
    (.tip ([0x4874fdc3d3b18d88]))) (.fork (.tip ([0x4674fdc483af4d88])) (.tip
    ([0x4874fdc3d3b18d88])))) (.fork (.fork (.tip ([0x3f7521c463af4d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.tip ([0x3f7519c483af4d88])))) (.fork (.fork (.fork (.tip
    ([0x4874fdc463af4d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x4874fdc463af4d88]))) (.fork
    (.fork (.tip ([0x4674f5c483afcd88])) (.tip ([0x3d74fdc483b18d88]))) (.tip
    ([0x4874fdc463af4d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7521c3d3b18d88])) (.tip
    ([0x4874fdc463af4d88]))) (.tip ([0x3f74f5c463b20d88]))) (.fork (.fork (.tip
    ([0x3d74fdc463b20d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip ([0x4674fdc483af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3f7521c463af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip
    ([0x4874f5c463afcd88]))) (.fork (.fork (.tip ([0x4874f5c463afcd88])) (.tip
    ([0x3d74fdc483b18d88]))) (.tip ([0x3f74f5c483b18d88]))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3f7519c483af4d88])) (.tip ([0x4674fdc483af4d88]))) (.fork (.tip
    ([0x4874f5c463afcd88])) (.tip ([0x3d74fdc483b18d88])))) (.fork (.fork (.tip
    ([0x4874fdc463af4d88])) (.tip ([0x3d74fdc483b18d88]))) (.tip ([0x3f7521c463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x4874f5c3f3b18d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip
    ([0x3f7521c463af4d88]))) (.fork (.fork (.tip ([0x3f7521c463af4d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.tip ([0x4674fdc483af4d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f7519c483af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x4874f5c463afcd88]))
    (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip ([0x4874f5c3f3b18d88])) (.tip
    ([0x4874f5c3f3b18d88]))) (.tip ([0x4674fdc483af4d88])))) (.fork (.fork (.fork (.tip
    ([0x3d74fdc463b20d88])) (.tip ([0x3d74fdc463b20d88]))) (.tip ([0x4874fdc463af4d88]))) (.fork
    (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3d74fdc483b18d88]))) (.tip
    ([0x3d74fdc463b20d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x4674fdc483af4d88]))
    (.tip ([0x4874f5c3f3b18d88]))) (.fork (.tip ([0x4674fdc483af4d88])) (.tip
    ([0x3f7521c3d3b18d88])))) (.fork (.fork (.tip ([0x3d74fdc463b20d88])) (.tip
    ([0x3d74fdc463b20d88]))) (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.fork (.tip
    ([0x4874fdc3d3b18d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x4874f5c3f3b18d88]))) (.fork
    (.fork (.tip ([0x4674fdc483af4d88])) (.tip ([0x4874fdc3d3b18d88]))) (.tip
    ([0x4674f5c483afcd88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f7521c463af4d88])) (.tip ([0x3d74fdc483b18d88]))))
    (.fork (.fork (.tip ([0x4674f5c483afcd88])) (.tip ([0x3d74fdc483b18d88]))) (.tip
    ([0x4674fdc483af4d88])))) (.fork (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip
    ([0x3d74fdc463b20d88]))) (.tip ([0x4874f5c463afcd88]))) (.fork (.fork (.tip
    ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip ([0x3f7521c463af4d88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x487519c3f3af4d88])) (.tip ([0x3f74f5c483b18d88])))
    (.fork (.tip ([0x4874f5c463afcd88])) (.tip ([0x3f7521c3d3b18d88])))) (.fork (.fork (.tip
    ([0x3d74fdc463b20d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x487519c3f3af4d88])))) (.fork
    (.fork (.fork (.tip ([0x4874fdc463af4d88])) (.tip ([0x3d74fdc463b20d88]))) (.tip
    ([0x4674fdc483af4d88]))) (.fork (.fork (.tip ([0x4874fdc463af4d88])) (.tip
    ([0x3f7521c3d3b18d88]))) (.tip ([0x3f74f5c483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x487519c3f3af4d88])) (.tip ([0x3d74fdc483b18d88]))) (.fork (.tip ([0x3f7521c463af4d88]))
    (.tip ([0x3f7521c3d3b18d88])))) (.fork (.fork (.tip ([0x3f7519c483af4d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.tip ([0x4674fdc483af4d88])))) (.fork (.fork (.fork (.tip
    ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x4874fdc463af4d88]))) (.fork
    (.fork (.tip ([0x3f74f5c463b20d88])) (.tip ([0x4874fdc3d3b18d88]))) (.tip
    ([0x3f7519c483af4d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3f7521c3d3b18d88]))
    (.tip ([0x4874f5c3f3b18d88]))) (.fork (.tip ([0x3f7519c483af4d88])) (.tip
    ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip ([0x3f74f5c463b20d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.tip ([0x4674fdc483af4d88])))) (.fork (.fork (.fork (.tip
    ([0x3d74fdc463b20d88])) (.tip ([0x4874fdc463af4d88]))) (.tip ([0x4674f5c483afcd88]))) (.fork
    (.fork (.tip ([0x4674fdc483af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip
    ([0x4874f5c463afcd88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7521c3d3b18d88])) (.tip
    ([0x4874fdc463af4d88]))) (.tip ([0x3f7521c463af4d88]))) (.fork (.fork (.tip
    ([0x3d74fdc463b20d88])) (.tip ([0x3d74fdc483b18d88]))) (.tip ([0x4674f5c483afcd88])))) (.fork
    (.fork (.fork (.tip ([0x4874fdc463af4d88])) (.tip ([0x4874f5c3f3b18d88]))) (.tip
    ([0x3f7521c463af4d88]))) (.fork (.fork (.tip ([0x4874f5c463afcd88])) (.tip
    ([0x3f74f5c483b18d88]))) (.tip ([0x3f74f5c483b18d88])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3f7521c463af4d88])) (.tip ([0x3f7519c483af4d88]))) (.fork (.tip
    ([0x4874f5c463afcd88])) (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip
    ([0x3d74fdc463b20d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip ([0x4874f5c463afcd88])))) (.fork
    (.fork (.fork (.tip ([0x4874f5c3f3b18d88])) (.tip ([0x3d74fdc463b20d88]))) (.tip
    ([0x4674f5c483afcd88]))) (.fork (.fork (.tip ([0x3f7521c463af4d88])) (.tip
    ([0x3f7521c3d3b18d88]))) (.tip ([0x4674f5c483afcd88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x487519c3f3af4d88])) (.tip ([0x4874f5c3f3b18d88]))) (.fork (.tip ([0x4874fdc463af4d88]))
    (.tip ([0x3f7521c3d3b18d88])))) (.fork (.fork (.tip ([0x4874fdc463af4d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.tip ([0x3d74fdc483b18d88])))) (.fork (.fork (.fork (.tip
    ([0x3d74fdc463b20d88])) (.tip ([0x3d74fdc463b20d88]))) (.tip ([0x4874fdc463af4d88]))) (.fork
    (.fork (.tip ([0x4874f5c463afcd88])) (.tip ([0x4874f5c3f3b18d88]))) (.tip
    ([0x3f74f5c483b18d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x4674f5c483afcd88]))
    (.tip ([0x3f7521c3d3b18d88]))) (.fork (.tip ([0x3d74fdc483b18d88])) (.tip
    ([0x3f7521c3d3b18d88])))) (.fork (.fork (.tip ([0x3f74f5c463b20d88])) (.tip
    ([0x4874f5c463afcd88]))) (.tip ([0x4674f5c483afcd88])))) (.fork (.fork (.fork (.tip
    ([0x3f74f5c463b20d88])) (.tip ([0x4874fdc463af4d88]))) (.tip ([0x4874fdc3d3b18d88]))) (.fork
    (.fork (.tip ([0x3f7519c483af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip
    ([0x4674fdc483af4d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x4874fdc463af4d88])) (.tip
    ([0x4874fdc463af4d88]))) (.fork (.tip ([0x3f7521c463af4d88])) (.tip ([0x4874fdc3d3b18d88]))))
    (.fork (.fork (.tip ([0x3f74f5c463b20d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip
    ([0x3f74f5c483b18d88])))) (.fork (.fork (.fork (.tip ([0x4874f5c463afcd88])) (.tip
    ([0x4874f5c3f3b18d88]))) (.tip ([0x3f74f5c463b20d88]))) (.fork (.fork (.tip
    ([0x4874fdc463af4d88])) (.tip ([0x3d74fdc483b18d88]))) (.tip ([0x3f74f5c483b18d88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3f7521c463af4d88])) (.tip ([0x3f74f5c463b20d88])))
    (.fork (.tip ([0x4674f5c483afcd88])) (.tip ([0x3d74fdc483b18d88])))) (.fork (.fork (.tip
    ([0x3f74f5c463b20d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x4674f5c483afcd88])))) (.fork
    (.fork (.fork (.tip ([0x3f7521c3d3b18d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip
    ([0x4674f5c483afcd88]))) (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip
    ([0x4874fdc3d3b18d88]))) (.tip ([0x3f7519c483af4d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4874f5c3f3b18d88])) (.tip ([0x4874f5c463afcd88]))) (.fork (.tip ([0x3f7521c463af4d88]))
    (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip ([0x487519c3f3af4d88])) (.tip
    ([0x4874f5c3f3b18d88]))) (.tip ([0x3f7519c483af4d88])))) (.fork (.fork (.fork (.tip
    ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x3f7521c463af4d88]))) (.fork
    (.fork (.tip ([0x3d74fdc463b20d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip
    ([0x4874f5c463afcd88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3f7521c3d3b18d88]))
    (.tip ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x4874f5c463afcd88])) (.tip
    ([0x3f7521c3d3b18d88])))) (.fork (.fork (.tip ([0x3f7521c463af4d88])) (.tip
    ([0x4874f5c3f3b18d88]))) (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.fork (.tip
    ([0x4874fdc463af4d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x4874fdc463af4d88]))) (.fork
    (.fork (.tip ([0x4674f5c483afcd88])) (.tip ([0x3d74fdc483b18d88]))) (.tip
    ([0x3f7521c463af4d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x4874f5c463afcd88])) (.tip
    ([0x3f7521c463af4d88]))) (.tip ([0x3d74fdc463b20d88]))) (.fork (.fork (.tip
    ([0x3d74fdc463b20d88])) (.tip ([0x3d74fdc483b18d88]))) (.tip ([0x3f7519c483af4d88])))) (.fork
    (.fork (.fork (.tip ([0x4674fdc483af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip
    ([0x3f74f5c463b20d88]))) (.fork (.fork (.tip ([0x4874fdc3d3b18d88])) (.tip
    ([0x3d74fdc483b18d88]))) (.tip ([0x3f7519c483af4d88])))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3f7519c483af4d88])) (.tip ([0x3f7519c483af4d88]))) (.tip ([0x3f7519c483af4d88])))
    (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip
    ([0x3f7521c463af4d88])) (.tip ([0x3f7519c483af4d88]))) (.fork (.tip ([0x3f74f5c463b20d88]))
    (.tip ([0x3f74f5c463b20d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7521c463af4d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.tip ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f7521c3d3b18d88]))
    (.tip ([0x3f7521c3d3b18d88])))) (.fork (.fork (.tip ([0x3f7521c3d3b18d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f74f5c463b20d88])) (.tip ([0x3f74f5c483b18d88]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c463b20d88])))
    (.tip ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f74f5c483b18d88])) (.tip
    ([0x3f74f5c463b20d88])))) (.fork (.fork (.tip ([0x3f7519c483af4d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f7519c483af4d88])) (.tip ([0x3f74f5c483b18d88])))))
    (.fork (.fork (.fork (.fork (.tip ([0x3f74f5c463b20d88])) (.tip ([0x3f7521c3d3b18d88]))) (.tip
    ([0x3f7521c3d3b18d88]))) (.fork (.tip ([0x3f7521c463af4d88])) (.tip ([0x3f7521c3d3b18d88]))))
    (.fork (.fork (.tip ([0x3f7521c463af4d88])) (.tip ([0x3f7521c463af4d88]))) (.fork (.tip
    ([0x3f7519c483af4d88])) (.tip ([0x3f7521c463af4d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3f7521c463af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip
    ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f7519c483af4d88])) (.tip ([0x3f74f5c463b20d88]))))
    (.fork (.fork (.tip ([0x3f7519c483af4d88])) (.tip ([0x3f74f5c463b20d88]))) (.fork (.tip
    ([0x3f7521c3d3b18d88])) (.tip ([0x3f74f5c463b20d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f7521c463af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip ([0x3f74f5c463b20d88]))) (.fork
    (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c463b20d88])))) (.fork (.fork (.tip
    ([0x3f7521c3d3b18d88])) (.tip ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f74f5c463b20d88]))
    (.tip ([0x3f74f5c463b20d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f7519c483af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip ([0x3f74f5c463b20d88]))) (.fork
    (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c463b20d88])))) (.fork (.fork (.tip
    ([0x3f74f5c483b18d88])) (.tip ([0x3f7521c3d3b18d88]))) (.fork (.tip ([0x3f74f5c463b20d88]))
    (.tip ([0x3f74f5c483b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.tip ([0x3f7521c463af4d88]))) (.fork (.tip ([0x3f74f5c463b20d88]))
    (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip ([0x3f74f5c463b20d88])) (.tip
    ([0x3f7521c463af4d88]))) (.fork (.tip ([0x3f7521c463af4d88])) (.tip
    ([0x3f74f5c463b20d88])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f7521c463af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip ([0x3f74f5c463b20d88]))) (.fork
    (.tip ([0x3f74f5c463b20d88])) (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip
    ([0x3f7521c463af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f74f5c483b18d88]))
    (.tip ([0x3f74f5c463b20d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7519c483af4d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.tip ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f74f5c483b18d88]))
    (.tip ([0x3f7521c463af4d88])))) (.fork (.fork (.tip ([0x3f7521c3d3b18d88])) (.tip
    ([0x3f7521c3d3b18d88]))) (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c463b20d88]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3f7519c483af4d88])) (.tip ([0x3f74f5c463b20d88])))
    (.tip ([0x3f7521c463af4d88]))) (.fork (.tip ([0x3f74f5c463b20d88])) (.tip
    ([0x3f7519c483af4d88])))) (.fork (.fork (.tip ([0x3f7521c463af4d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f7519c483af4d88])) (.tip ([0x3f74f5c483b18d88])))))
    (.fork (.fork (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip
    ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c483b18d88]))))
    (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f7521c3d3b18d88]))) (.fork (.tip
    ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c483b18d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3f7519c483af4d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip
    ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f7519c483af4d88]))))
    (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c483b18d88]))) (.fork (.tip
    ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c463b20d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f7521c463af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip ([0x3f74f5c483b18d88]))) (.fork
    (.tip ([0x3f7519c483af4d88])) (.tip ([0x3f7521c463af4d88])))) (.fork (.fork (.tip
    ([0x3f74f5c463b20d88])) (.tip ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f74f5c463b20d88]))
    (.tip ([0x3f7521c3d3b18d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f74f5c463b20d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip ([0x3f7519c483af4d88]))) (.fork
    (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip
    ([0x3f74f5c483b18d88])) (.tip ([0x3f7521c3d3b18d88]))) (.fork (.tip ([0x3f7521c463af4d88]))
    (.tip ([0x3f7521c463af4d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f74f5c463b20d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.tip ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f74f5c483b18d88]))
    (.tip ([0x3f74f5c463b20d88])))) (.fork (.fork (.tip ([0x3f7519c483af4d88])) (.tip
    ([0x3f7521c3d3b18d88]))) (.fork (.tip ([0x3f74f5c483b18d88])) (.tip
    ([0x3f74f5c483b18d88]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f7521c3d3b18d88])) (.tip ([0x3f7521c3d3b18d88]))) (.tip ([0x3f74f5c483b18d88]))) (.fork
    (.tip ([0x3f74f5c463b20d88])) (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip
    ([0x3f7521c3d3b18d88])) (.tip ([0x3f7519c483af4d88]))) (.fork (.tip ([0x3f7519c483af4d88]))
    (.tip ([0x3f74f5c463b20d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7521c463af4d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.tip ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f7521c463af4d88]))
    (.tip ([0x3f7519c483af4d88])))) (.fork (.fork (.tip ([0x3f7519c483af4d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f7521c3d3b18d88])) (.tip ([0x3f7519c483af4d88]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3f7519c483af4d88])) (.tip ([0x3f74f5c483b18d88])))
    (.tip ([0x3f7521c463af4d88]))) (.fork (.tip ([0x3f7519c483af4d88])) (.tip
    ([0x3f7521c463af4d88])))) (.fork (.fork (.tip ([0x3f74f5c463b20d88])) (.tip
    ([0x3f7521c463af4d88]))) (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c463b20d88])))))
    (.fork (.fork (.fork (.fork (.tip ([0x3f7521c3d3b18d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip
    ([0x3f7521c463af4d88]))) (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f7519c483af4d88]))))
    (.fork (.fork (.tip ([0x3f74f5c463b20d88])) (.tip ([0x3f7519c483af4d88]))) (.fork (.tip
    ([0x3f74f5c483b18d88])) (.tip ([0x3f7521c463af4d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f7521c3d3b18d88]))) (.tip
    ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f74f5c463b20d88])) (.tip ([0x3f7519c483af4d88]))))
    (.fork (.fork (.tip ([0x3f74f5c463b20d88])) (.tip ([0x3f7519c483af4d88]))) (.fork (.tip
    ([0x3f7521c3d3b18d88])) (.tip ([0x3f7519c483af4d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f74f5c463b20d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x3f7521c463af4d88]))) (.fork
    (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c463b20d88])))) (.fork (.fork (.tip
    ([0x3f74f5c483b18d88])) (.tip ([0x3f7519c483af4d88]))) (.fork (.tip ([0x3f7519c483af4d88]))
    (.tip ([0x3f74f5c483b18d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f7521c463af4d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x3f7521c463af4d88]))) (.fork
    (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip
    ([0x3f74f5c463b20d88])) (.tip ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f74f5c483b18d88]))
    (.tip ([0x3f74f5c463b20d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7519c483af4d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.tip ([0x3f7521c463af4d88]))) (.fork (.tip ([0x3f7521c463af4d88]))
    (.tip ([0x3f7521c463af4d88])))) (.fork (.fork (.tip ([0x3f7521c3d3b18d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f74f5c463b20d88])) (.tip
    ([0x3f74f5c483b18d88])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f7519c483af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip ([0x3f7519c483af4d88]))) (.fork
    (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip
    ([0x3f74f5c463b20d88])) (.tip ([0x3f7519c483af4d88]))) (.fork (.tip ([0x3f74f5c483b18d88]))
    (.tip ([0x3f74f5c463b20d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7519c483af4d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.tip ([0x3f7521c463af4d88]))) (.fork (.tip ([0x3f7521c463af4d88]))
    (.tip ([0x3f7519c483af4d88])))) (.fork (.fork (.tip ([0x3f7521c3d3b18d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f7521c3d3b18d88])) (.tip ([0x3f74f5c483b18d88]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f7521c463af4d88])))
    (.tip ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f74f5c463b20d88])) (.tip
    ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip ([0x3f74f5c463b20d88])) (.tip
    ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f7521c463af4d88])) (.tip ([0x3f7521c463af4d88])))))
    (.fork (.fork (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f7521c3d3b18d88]))) (.tip
    ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f7521c3d3b18d88]))))
    (.fork (.fork (.tip ([0x3f7521c3d3b18d88])) (.tip ([0x3f7521c463af4d88]))) (.fork (.tip
    ([0x3f7519c483af4d88])) (.tip ([0x3f7521c463af4d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip
    ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f7521c463af4d88])) (.tip ([0x3f74f5c463b20d88]))))
    (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip ([0x3f7521c3d3b18d88]))) (.fork (.tip
    ([0x3f74f5c483b18d88])) (.tip ([0x3f7521c463af4d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f7521c463af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.tip ([0x3f7521c3d3b18d88]))) (.fork
    (.tip ([0x3f7521c3d3b18d88])) (.tip ([0x3f74f5c463b20d88])))) (.fork (.fork (.tip
    ([0x3f7519c483af4d88])) (.tip ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f7519c483af4d88]))
    (.tip ([0x3f7519c483af4d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f7521c3d3b18d88])) (.tip ([0x3f74f5c463b20d88]))) (.tip ([0x3f7519c483af4d88]))) (.fork
    (.tip ([0x3f7521c463af4d88])) (.tip ([0x3f74f5c483b18d88])))) (.fork (.fork (.tip
    ([0x3f74f5c483b18d88])) (.tip ([0x3f74f5c483b18d88]))) (.fork (.tip ([0x3f74f5c483b18d88]))
    (.tip ([0x3f7521c463af4d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.tip ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f7521c463af4d88]))
    (.tip ([0x3f7521c3d3b18d88])))) (.fork (.fork (.tip ([0x3f74f5c483b18d88])) (.tip
    ([0x3f74f5c463b20d88]))) (.fork (.tip ([0x3f74f5c483b18d88])) (.tip
    ([0x3f74f5c483b18d88])))))))))) i)

/-- The stage with 30 crossings scanned. -/
noncomputable def stage30 : Stage :=
  readStage 30 412 4 [42, 59, 52, 57, 46, 54, 55, 40, 53, 49, 50, 51, 21, 48,
  44, 47, 14, 45, 36, 43, 38, 41, 34, 39, 32, 37, 0, 35, 30, 33, 9, 31, 24, 28, 23, 26, 17, 25, 20,
  22, 19, 3, 18, 5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1, 2, 7] [(1, 7), (2, 6), (7, 5), (4, 8), (8,
  0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15, 3), (5, 17), (16, 14), (3, 19), (18, 14),
  (19, 21), (20, 22), (22, 14), (17, 25), (25, 23), (23, 27), (26, 14), (24, 28), (28, 0), (9, 31),
  (31, 29), (30, 32), (33, 29), (0, 34), (35, 29), (32, 36), (37, 29), (34, 38), (39, 27), (38, 40),
  (41, 29), (36, 42), (43, 29), (14, 44), (45, 27), (44, 46), (47, 21), (21, 48), (49, 50), (51,
  46), (40, 52), (53, 27), (46, 54), (55, 27), (52, 56), (57, 29), (42, 58), (59, 29)] (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 0 125
  [0x1100b83608080e06c0c4020000501100b83a08080040220174741010004004])) (.tip (readGen
  [0xe8e82] 7 134
  [0x88740c4040010300f00ba70080820201c0174e0e830207c008805d3804040d000f00b8746c181031c00c,
  0x1200b836080828402401706c10104fc04402e0e8202086008805c1d360c0821001e01706c1010411d01,
  0x7805c1b040416b01200ba3a09c1b0408151]))) (.fork (.tip (readGen [0x1d70e0d84] 12 141
  [0x7c05d1d0404181010809d3608081620210174e01010074003])) (.tip (readGen [0x3a3ae0d84] 14 143
  [0x706c18102c00480275d1b060408500c00ba706c18101a40480275c1b060406300e009d706c1810184012,
  0x2e0d817009d1b04040e3700641d0320100036c04402e0d820206b380310e81786c0c806000cf00e009d,
  0x8808002ee01c0174e0e83020ba809005d383a0c0822c01c017474101044dc01a0740d83605c0300072b8,
  0x7005c1d02e01000659c0178740bc040019101100b83a080831e740c43606202000beb80310d81])))) (.fork (.fork
  (.tip (readGen [0xe8e82] 13 142
  [0x3a062020006b807805d383a0c0815e01c0174e0d8302034006805c1d360c080c80220174e01010168008,
  0x2401747413836081032001a013ae0d83020c5809005c3a360c081c0e80c4])) (.tip (readGen
  [0xe8e9d70e0d86] 6 132
  [0x360c082000220174e0d83020633a02f0d8178080011801e013a6c10100c403e02e9c023a6c10200b000b,
  0x539d0188740bc040014100f00ba70080827c0220174e0e830209e808405d380474d8204083807805c3a,
  0x7405e1d0310100057004402e9c023a6c102]))) (.tip (readGen [0xe0e82] 17 148
  [0xf00ba7008081820220170741010098002])))) (.fork (.fork (.fork (.tip (readGen [0x383a74d84]
  16 147 [0x8805d1d040406f01100b836080804a01e013a6c1010084003])) (.tip (readGen
  [0x383a74d84] 8 135 [0x7805c1b040412b01100ba36080824201e013a6c1010424003]))) (.tip
  (readGen [0x383ae8d84] 11 139
  [0x1180ba7008e9b040803a01080ba7008e9b040803700f00ba7008e9b0408019010809d746c1810048013,
  0x179d0184e00be3a0611b03082000175d01786c0bc0400044011009d746c18100fc03c02e9c1b060403c,
  0xf80b8746c181026404402e9c1b060408200f80ba3a6c18101fc04402e9c1b060407e740611b0308100,
  0x7008e9b0408160740621b0310100052404202e8d820208e808405d1b040411b00f00ba7008e9b04080f3,
  0x3e02e8e9b060416700f00ba]))) (.fork (.fork (.tip (readGen [0xe0e82] 14 144
  [0x2e8e82706c102038c03c02e8e820206c007805c1b04040c301100b836080810a0210174e01010184007,
  0xf009d360808324022013a6c10105d4044])) (.tip (readGen [0x3a3ae0d84] 12 141
  [0x74062380310e81786c0bc080016100f00ba36080815a01c0174e011d3608100be02201746c1010164005,
  0x8805c1d040418a]))) (.tip (readGen [0xe1d3a3a74d86] 14 144
  [0x1e01746c1010659d0178740bc04000e301100b83608081c202201747410102e4004]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0xe0e82] 4 130
  [0x7805d1b04040f17005e1d0310100010403c02e9c023a6c10200a003802e8e82706c102002c004])) (.tip
  (readGen [0x3a3ae0d84] 11 139
  [0x7c05c1d040416800f809d36080824ee00bc020011201100ba7074181020003e02e8e82706c102015c007,
  0x210174e010105f803e02e0e82020b500]))) (.fork (.tip (readGen [0x383a74d84] 11 139
  [0x746c1810111d01846c0c2040003c00f80ba3a6c18100e804202e8e9b060403901100ba3a6c181006400e,
  0x360c08224021017474d8302079808405d1d04040ca01080ba706c1810265d017ce00be040009101100b8,
  0x1080b83a6c181059c04202e8e9b060416000f00b8746c181052403e02e0d820208d808405d1d])) (.tip
  (readGen [0xe0d82] 14 144
  [0xe00ba3a6c181038c0440274d8202061808804e9b04040b900f009d36080810a0220174741010198007,
  0x4402e0e82020c9008405d1d0404191])))) (.fork (.fork (.tip (readGen [0xe0d82] 11 140
  [0x4402e8e82020ad007804e9b040408201100b83a080810001e01706c101015c004])) (.tip (readGen
  [0x1d70e0d84] 8 135
  [0x70e8e8302064808804e9b040409300f009d706c181023c04402e0e9b060405400d00b83a6c181005000c,
  0x2f0180054803402e1d1d0604143011009d36080825601e013ae0d830208b808805d1d360c081a201e01,
  0x8805d1d040416c01100ba7008082c6e00c83a0621b]))) (.tip (readGen [0x3874e8e84] 8 135
  [0x1100b8747418103e5d0178e00c43a05e1b0310200034404402e1d1b06040c900e00ba3a6c18100d000e,
  0x2e8e9b060412400e00ba3a09c1b040811701100ba36080820c0220170e8d8302082808805d380404102,
  0x70e8d83020c1008804eba360c082a40220170e8d83020a1807805d1d040412b01100ba3a6c181049403c,
  0x1e01])))) (.fork (.fork (.fork (.tip (readGen [0xe0e82] 7 134
  [0xa201e0170e8d8302084007805c3a3a0c08206e80c4700621d0310d818810001f001e01746c10100cc005,
  0x7805c1d360c082])) (.tip (readGen [0x383ae8d84] 14 143
  [0x36080810801e0174e011d3608100cc0240170e8d8302031ba0310d8188080009401e01746c1010120010,
  0x4580480275d1b06040e101100ba7008e9b04080cf011009d746c181033405002e9c1b060408501100ba,
  0x2e9c023a6c10205dc03c02e8e9b06041757405e1d031010004cdc0188740bc040013101200ba3a6c181,
  0x3c02e9c023a6c102065804402e9c023a6c10205f4044]))) (.tip (readGen [0x3a70e0e84] 15 145
  [0x2e9c0202096807005d383a0c081cc0240170e8d830205f007805d3804040b501200b83a6c181019c008,
  0x28017074d83020cc00a005c1d360c0832e022013a6c101064c044]))) (.fork (.fork (.tip (readGen
  [0xe0d82] 1 126 [0x7005e010003c007804e9b040407300f00ba3a08080e201e0170741010030004])) (.tip
  (readGen [0xe8e9d70e0d86] 11 140
  [0x4202e9c02020b0008405d1d040407f010809d3608080bc01f0174e010100e8004]))) (.tip (readGen
  [0xe0e9d74e8d86] 4 130
  [0x274d82020a9808805d3804040f101100ba706c181010404802e0e9b0604028014009d746c181002c005,
  0x3c])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xe0e82] 2 128
  [0x4402e0d8202076807804e9b040400e01100ba3a08080120220174e0101001c004])) (.tip (readGen
  [0xe0e9d74e8d86] 8 136
  [0x22013a6c10106080480274d82020af007804e9b040414301100ba70080824a022013a6c1010324005]))) (.fork
  (.tip (readGen [0x3a3ae0d84] 5 131
  [0x3802e0080056c03e0274d82020a6808805d1d040413b00f80b83608081fe01e0174e0101022c005])) (.tip
  (readGen [0x1d70e0d84] 11 139
  [0x746c181011003c02e8e9b060403f00f809d706c18100f004402e1d1d060403a00f00b874741810064018,
  0x60007f011009d706c18101f80360275d1b060405e011009d746c181017403c02e0e9b060405700f009d,
  0x9001f013a6c10104740420274d820208d807004eb8360c08104740c43606202000403a02e0e81746c0c2,
  0xce01c0170e8e83020b0008805c3a3a0c082b401f01747410105640440275d1b060414900f809d3608082,
  0x7c05d38040418900f80b83a08082e40210174e010105a804202e9c02020b43a0308d817c08002])))) (.fork (.fork
  (.tip (readGen [0xe0e82] 15 144
  [0x360620200032807005c1d360c08046e80c87005c1d02e0d81701000044740c43606202706c1010080011,
  0x36080817ce80c836064020005e009005c3a360c08176e80bc3a05e0200059806005c3a3a0c080d4e00c4,
  0x686c0bc06e8e8202073008805c3a3a0c081c40220170e8e830206e008805c1d04040c47405e1b02f0138,
  0x7805c3a3a6c201065c03802e8e9b060417a3a0621b031013a360808268740c43605e0200096b802e0e81, 0x0]))
  (.tip (readGen [0xe0e82] 12 140
  [0x7c6c0c4060003d01100ba7008e9b040801d74062380308e81846c0b8080001b01080b874741810068018,
  0x681000138e00bc3a05c1b02f01800248e81906c0c804e8d820202f808805d1d04e0d820402cba02f9c01,
  0x8805d1d04e0d8204065ba0310e81906c0c406000b17005f1d02f8d81880c0015ce80c4700621d02f0d81,
  0x3c01c0174e011d3608101f80220170e8e8302079008805d1d04e0d820406e808805d1d04e0d820406a00,
  0x3a6c181060403c02e8e9b060417b01100ba3a6c18105e004802e0e9b06041737405f1d0308d81880c002,
  0xf00b83a6c181063004402e9c023a6c102062803c02e9c023a6c102061403c02e8e9b060418400e00ba]))) (.tip
  (readGen [0x3a3ae0d84] 8 135
  [0x7805c1b040410200f009d706c18103e5d0178e00c43a05e1b02f0200032404802e9c023a6c10200d000e,
  0x11009d360808242024013ae8d830208b807805d1d040410900f00ba70080820ce00bc3605e020008280,
  0x40018200f00ba70741810549c01786c0bc040014300f00ba7008e9b040812501100ba7008e9b0408124,
  0x1d0188e00c4])))) (.fork (.fork (.fork (.tip (readGen [0x75d3a70e0d86] 5 132
  [0x8805c1d040415401200ba70080827801e013a6c10100a8003])) (.tip (readGen [0xe0e9d74e8d86] 13
  142 [0x8804eba360c0819801e01706c10102c804202e0d820201f008805c1d360c0803c01d01706c101007000b,
  0x274d82020c0008805d380474d82040be008804e9b040417600f00ba700808260740b83605c020009500,
  0xf00b83a6c181062c03c]))) (.tip (readGen [0xe1d3a3a74d86] 11 140
  [0xc002101746c10103cc03e02e8e8202048807805c1b040403f01080ba3a080807802201746c1010064006,
  0xf80ba3608082]))) (.fork (.fork (.tip (readGen [0xe8e9d70e0d86] 14 144
  [0x7805d38040419600f00ba3a08082ea02201746c1010384003])) (.tip (readGen [0x75d3a70e0d86] 12
  140 [0x604062012009d706c181011ce81786c0bc040001d01100ba7008e9b040801b01100b83a6c181006800f,
  0x5cc04402e9c02020b4809004eb8360c082500220174e011d360810162022013a6c10101f003c0275c1b,
  0x3a05e1b02f01000629d01886c0bc040018500f00ba7074181060403802e9c1d060417800f00b87474181,
  0x4402e1d1d060418c]))) (.tip (readGen [0xe1d3a3a74d86] 15 144
  [0xca01e017474d8302025809004eba360c08046024017474138360810044740c836064027474101008000c,
  0x3a403802e8e9b06040bb00f00ba3a09c1b04080b3740643802e0d81a00c000dc0220174741383608100,
  0xe81706c0b804e8d82020cb807005c3a360c082f40220170e8e9b0804134740621b02f0100]))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [] 10 137
  [0x60409701100b83a6c18101f404402e0e820203d380310d8188080002ce00bc3605e0274741010044009,
  0x74e0d84020b3007805c1d360c0823801e017474138360810220740bc3605e027074101026803c02e9c1d,
  0x11009d])) (.tip (readGen [0xe0e9d74e8d86] 10 138
  [0x22017074d83020b3007804e9b040411100f00b836080812e01e0174e0101010c004]))) (.fork (.tip
  (readGen [0xe0e82] 11 140
  [0xfe02201706c10101f804402e0e820202b807805d1b040404400f80b836080807801f0174741010048009,
  0x21013a6c101059c04402e8d82020a4807c05d380404099010809d3608080])) (.tip (readGen
  [0x3a3ae0d84] 16 147 [0x7804e9b04040bf01100b83608080d60220174741010084003])))) (.fork (.fork
  (.tip (readGen [0xe1d3a3a74d86] 12 140
  [0x1080ba3a09c1b040803d00f00b83a09d1b040801d00e00ba3a09c1b040801b01280ba706c181006801a,
  0x1100ba3a6c181018803802e1d1d3610080be024017474d830202d9b0320080016404402e8e9b0604047,
  0xa8e80bc7005e1b02e0180032c03c02e8e82706c10202c5c01786c0bc04000ad00e00ba3a09c1b040809c,
  0x4a004202e8e82706c102047804402e0e82746c10203f1d0188e00bc04000dd7405e3802f0d81700c001,
  0x3605e03746c101058404802e8e9b060414a00f00ba3a6c18104bc04402e8e9b060412901100ba3a6c181,
  0xf00b83a09d1b040818a01200b8746c181060403e02e1d1b060417b00e009d746c18105cdc0188740b8])) (.tip
  (readGen [0x3a3ae0d84] 11 139
  [0x402b807c04eba360c08078740c236061020001d1d02f8d817c0800072e00c43a05e1b02e0180006400d,
  0xf80ba36080819401f013ae0d830204d807c04eb8360c08132021013ae8d8302048808405d1d04e0d82,
  0x740613802f8e817c6c0be080016001100ba7008e9b0408149700611d02f81000448e817c6c0be04000f3]))) (.tip
  (readGen [0x3874e8e84] 15 145
  [0x74e0101038804402e8e82706c10202f804202e8e820205a807805c3a360c080ce0220174741010194009,
  0xf00ba3a6c18104d003e02e8e8202096807c05c1b04040e97405c3802f0d81780c001cc02201])))) (.fork (.fork
  (.fork (.tip (readGen [0x3a3ae0d84] 11 139
  [0x2e9c023a6c10201100420275d1b060403c7405f3802f8e81846c0c2080003a7405f1d02f810000e400e,
  0x26c04202e9c1d060407f00f009d746c18101f804602e9c023a6c102017803e02e8e82706c102015c044,
  0x84740be3605f04000b0380308e817c0800224e00be360610200079807c05d1b04040ca00f809d706c181,
  0x1f0174e0e83020b3ba0309c01])) (.tip (readGen [0xe0e9d74e8d86] 11 140
  [0x1f013a6c101058003e02e0d820204d808405d1b040409100f00ba3608080fc022013a6c10100e8005]))) (.tip
  (readGen [0x383a74d84] 14 143
  [0x706c18102c004802e9c1b060406300f00ba706c181018404402e1d1b060404a3a0641b0320100007c00b,
  0x60413101200b83a6c181045803c02e8e9b06040cf7406438032010002e9d01906c0c804000b900f00ba,
  0x1100ba3a6c181064404402e1d1b]))) (.fork (.fork (.tip (readGen [0xe0d82] 2 128
  [0x8804e9b04040ed01100ba3a08080f201e0170741010038003])) (.tip (readGen [0xe8e9d70e0d86] 13
  142 [0x2bdd01a0e00c8360640300034008805d380474d8204032006004eba360c080c001e01746c101016800e,
  0xc80180174e0d8302070007805d1b04040de00f00b8746c181035c04402e9c1b06040cc00e009d746c181,
  0x4802e9c1d060419001200ba3a080830c01e0174e010105e403c02e8e82020ba009005d38360c081]))) (.tip
  (readGen [0xe0e82] 8 136
  [0x2e0220174e010103e403c02e8e8202068808805d1d04040a200f00b836080811e02201746c10100d0007,
  0x8804e9b040415200f00b83608082]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x3874e8e84] 2 127
  [0x1100b836080810c01e01747410101d003c02e8d82020391b03100800024004])) (.tip (readGen
  [0x3a3ae0d84] 8 135
  [0x6000c900f00ba360808146026013a6c101027803c02e8e82706c102015004802e8e82706c1020050013,
  0x120220174e01010419d0188740bc040010501100b8360808204022013ae0d830207cb802e0e81706c0b8,
  0x2c0d815810002860220174e011d36081024a01c013a6c10104640440275d1b060411701100ba3a08082,
  0xc1008805d38040416c01100b83a08082c6740c83606402000af008805d383a0c082a4e80bc7005c1d,
  0xe80bc3606202]))) (.fork (.tip (readGen [0xe0e82] 15 144
  [0x2f1d0188e00c83605e030005ab802f0d8188080016601c0170e8e8302035007805c3a3a6c201019c00e,
  0x70740b804e8e8202073008805c3a3a0c081b801e0170e8e8302067008805c1d04040c47405c1b0320100,
  0x3001a0170e8e9b080419701100ba7008e9b040819400f00ba7008e9b040819301200ba3a6c18105e9c01,
  0x3802e1d1d3610083])) (.tip (readGen [0xe8e9d70e0d86] 13 142
  [0x220174e011d36081025401e0174e011d3608100b802201746c1010168003])))) (.fork (.fork (.tip
  (readGen [0x383ae8d84] 12 141
  [0x3f0274d82020bd808405d38040412901040ba36080815c01f01746c1010270004])) (.tip (readGen
  [0xe8e9d70e0d86] 10 138
  [0x2e8e8202087007804eba360c0813001e0174e010100e004402e9c1d060401700e00b8746c181004400d,
  0x74e0101056004402e9c1d0604157011009d36080828c0220174e011d36081027001e0174e0101044403c,
  0x3a0311c018808002e2e80c43606202000b8008805c3a3a0c082cc02201]))) (.tip (readGen [] 16 145
  [0x31404402e0eba36100817e0220174e0e830205a3a0310e818809c1d0404025740641b02e01000090007,
  0x1e017075d1b0804135700621d02f0d81700dd1d04040e7700641b02e0100])))) (.fork (.fork (.fork (.tip
  (readGen [] 17 147 [0x3c02e9c1d060404e7005e1b03101000098002])) (.tip (readGen
  [0x383ae8d84] 9 137
  [0x2e9c020208c008804e9b04040d300f00ba36080812c01e01746c101015803802e0e82746c102005400a,
  0xf009d36080830e01c013a6c10105bc03c02e9c02020a3809004e9b04041447405e1b02f0100049803c]))) (.tip
  (readGen [0xe1d3a3a74d86] 10 138
  [0x1100b836080814a022017474101024003c02e0d8202044808805d1d040403b00f009d746c181005c00a,
  0x2401746c101056003c02e8d82020ab007805d1d040411c01100ba3608081f66c0c802000a8]))) (.fork (.fork
  (.tip (readGen [0xe0e9d74e8d86] 14 144
  [0xe009d36080832c01c013ae8d8302071809005d1b04040b900f00b836080816001e01706c1010184005])) (.tip
  (readGen [0x75d3a70e0d86] 10 138
  [0x8804e9b040409500e00b83a080807002201707410100d404402e1d1d060401701100b83a6c181004400d,
  0x275c1b060413701100ba70080815602201707410102a804402e0e82746c10202a00480274d820205080,
  0x3c02e9c02020c43802f0e81786c0b8060016601100b87474181055c048]))) (.tip (readGen
  [0xe1d3a3a74d86] 14 144
  [0x2201746c1010395c01786c0bc04000e300f00ba3a080817401e01706c10101a4004]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [] 9 137
  [0x20b1008805d1d04040f500f00ba3a08081a40220170741010259d0188e00c43a0621b02f02000054005,
  0x3c02e0d82])) (.tip (readGen [0xe0d82] 16 146
  [0x70e8e830208a807005c1b04040c500e009d706c181030003c0275c1b0604025700621d03101000084006,
  0x9005d383a0c0832a02201]))) (.fork (.tip (readGen [0xe0e82] 10 138
  [0x9005c1b040407d01100ba36080808a01e01706c10100ec04802e0e9b060401700d00b874741810044013,
  0xf00ba360808140e80b87005c020004d3a0310e817808001300220174e0101025404402e8e820204480,
  0xf00b836080823801e01747410103d804402e8e82706c10202a004402e8e8202052808805d3804040a1,
  0x440274d82020c4008805d1d360c082e202201746c10104e404402e1d1b0604138])) (.tip (readGen
  [0x75d3a70e0d86] 16 146
  [0x3a6c181039c03c0275c1b06040bf00e009d36080817a01e013a6c10102d004402e9c023a6c1020094008,
  0x9005d38040419a7005c1d032010006540440275c1b060413500f00b8])))) (.fork (.fork (.tip (readGen
  [] 9 137
  [0x2054808805c1d040409600f00b83a08080ac01e0174741010155d0188e00c43a0621b02f02000054009,
  0x3802e0d82020b1007805c1b040410d01100ba3a08081ea01e017474101034803c02e0d82])) (.tip (readGen
  [0x3a3ae0d84] 6 133
  [0x1c013a6c101053803802e9c02020a0807005d1d040413d00f009d36080820e01c01706c10103d0005]))) (.tip
  (readGen [0xe1d3a3a74d86] 13 142
  [0x8805c1b04040d900f00b83608081aae00c4360620200066008805d1d040408301100b8746c18101a0008,
  0x740683802e0e81906c0d008000e47005e1b02f0100038004402e8d820206d00])))) (.fork (.fork (.fork (.tip
  (readGen [0x383ae8d84] 9 137
  [0x22013a6c101057c03c02e9c02020a2807805d380404136740621d03101000498004])) (.tip (readGen
  [0x383ae8d84] 16 147
  [0x220174e010104d40440274d820208a808805d1b04040c000e00ba36080816c01e01746c1010094005]))) (.tip
  (readGen [0x3a70e0e84] 17 147 [0x6c0b002000b7700641b02e01000138002]))) (.fork (.fork
  (.tip (readGen [0xe0e82] 3 128
  [0x31010003b803c02e8e82706c102021c04402e8d820203b008805d380474d82040139b02f00800040005,
  0x7005e1d])) (.tip (readGen [0x1d70e0d84] 14 143
  [0x19804802e9c023a6c102018c0440275d1b060404a01200ba7008e9b0408046012009d706c181007c00f,
  0x1200ba3a6c181038404802e8e9b06040d800f00b87474181033c03802e8e9b060406900e00b87474181,
  0x3ae8d8302099808804eba360c08262740c836064020008b009005c3a3a0c081ca01c017475c1b08040e3,
  0x3a02e0e8170080032402401]))) (.tip (readGen [0xe8e82] 7 134
  [0xf00b83a6c1810421d0178e00bc3a05e1b02f0200040c04402e9c1d06040f800f00b8746c181031c007,
  0x1e0174e0d83020ae807805d1d04e0d82040a8808805c1b0404142])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x1d70e0d84] 2 127
  [0x706c18103b403c0274d820203a007805d1d0404072700621d0310d81880c0001c0220174e01010034005,
  0xf009d])) (.tip (readGen [0x3a70e0e84] 8 135
  [0x74e0e8302068808805c1d360c081920220174e0101024c03802e1d1d060405401300b87474181005000e,
  0x706c101048403c02e0d820208c809005c3a360c0822e01e017074d8302082b802f0e818808001f202401,
  0x1e013a6c101058c03802e9c023a6c102054803c02e0e9b060414301100ba70080825601e01]))) (.fork (.tip
  (readGen [0xe8e9d70e0d86] 7 134
  [0x2e1d1b060410300f009d746c18103e004402e9c0202064009005d38360c0818e01c013a6c10100c800a,
  0x740621b0310100057403802e9c02020a1007805d38040413f00f009d3608082460220174e01010410048])) (.tip
  (readGen [0xe0d82] 13 142
  [0x7804e9b04040c200f009d36080817001e013a6c101020c05802e1d1d0604068012009d746c181019000d,
  0x3a08082ec018017474d8302072006005d1d360c081c001a0174741383608101ae022017474d830206600,
  0xe80d03a06c1b02e0180064003c02e0e82020c7007805d1d040418d00f00ba])))) (.fork (.fork (.tip
  (readGen [0xe0e9d74e8d86] 18 150 [0x2201706c101013c001])) (.tip (readGen
  [0x383a74d84] 6 133 [0x7805d1b040414e011009d36080827a02201706c10100c0003]))) (.tip
  (readGen [0xe1d3a3a74d86] 14 144
  [0x7005e1d0310100038c04402e0d8202070808805c1b04040cd01200ba3a080810a01e01746c1010198006,
  0x7805d1b0404196])))) (.fork (.fork (.fork (.tip (readGen [0xe0e9d74e8d86] 7 134
  [0x9004e9b040410401600ba706c18103e00380274d8202064006004eba360c0818e0180174e010100cc00a,
  0x28013a6c10105ac0200274d82020a1007004e9b040413f01200ba700808246e00b83605c020008400])) (.tip
  (readGen [0x3a70e0e84] 10 137
  [0x2e01e0170e8d830203e807805d38040407a01100ba706c1810115d0188740c436064037074101004400d,
  0x44004802e9c023a6c10204380440274d8202085b80310e817809d38040409a700621d0320d81880c001,
  0x474d82020b31d0310d818809c1b040413701100b8746c181047004802e0e9b060411101200b83a6c181,
  0x1c01786c0b4]))) (.tip (readGen [0xe1d3a3a74d86] 12 140
  [0x4000cb00f00ba3a09c1b04080b13a05e1b031010002b403c02e8e9b060406200f00ba3a6c181016c00c,
  0x4bc04402e8e9b060412901100ba3a6c18104a0e81786c0bc04000dd7005e1b02f01000351c01786c0bc,
  0x220170e8d83020c09d0310d818809d1b040416100f00ba3a6c181]))) (.fork (.fork (.tip (readGen
  [0x3874e8e84] 17 147 [0x1d01886c0bc040006d01100b874741810138002])) (.tip (readGen
  [0xe8e9d70e0d86] 9 136
  [0x74e0e8302054807005d38360c0814e022013a6c101027c0380275d1b0604094011009d746c1810158011,
  0x4340440275d1b06040fa01100b8746c18103d5d0170e00bc3a0620300069807805c3a360c081a401e01,
  0xf00ba7008082aa0240174e011d36081028ae80bc3a06202000a2008804e9b040412201100ba7074181,
  0x3a0310d818808002de01e0174e010105b404402e9c1d0604162]))) (.tip (readGen [0x3874e8e84] 6 133
  [0x8805d1b040415c00f00ba7008081e802201747410100c0003]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x3a70e0e84] 14 143 [0x3802e9c1d06040e1740641d03201000118002])) (.tip
  (readGen [0x383a74d84] 11 139
  [0x3605e0200041007805c1d360c0810001f017474101016003e02e8e9b060403a00f00ba3a6c181006400b,
  0x7c05d1b040412e01080ba36080824e01f01706c101047403e02e8e9b06040f301080ba3a0808194e80bc,
  0x22017474d83020ad00]))) (.tip (readGen [0xe0e82] 13 142
  [0x2e9c020204e807005d1d360c080d00220170e8d83020321d0340d81a008000c00220174741010168008,
  0x380274d82020c3007005d1d360c082f8e80c43a0641b033018002bc03c]))) (.fork (.fork (.tip
  (readGen [0xe0e9d74e8d86] 14 144
  [0xf00ba700808266022013ae8d8302071807804e9b040406600f00b83608080c201e01706c1010118007,
  0x3c0274d82020cb007804e9b040417d])) (.tip (readGen [0xe8e9d70e0d86] 7 134
  [0x2e9c02020a1007805c3a360c0820601e013ae8d830207c007805d38360c0818e022013a6c10100cc006,
  0x7005e1b02f01000574044]))) (.tip (readGen [0xe8e82] 16 146
  [0xa005c1d04040bd00e00ba7008080d8e00b0360680200035807005d383a0c0804a0240174741010090006,
  0x740c836064020007380])))) (.fork (.fork (.fork (.tip (readGen [0x383a74d84] 12 141
  [0xf009d3608082e601e017474d83020b0807c05c1b04040ae00f00ba3a08080b202101706c101006c005])) (.tip
  (readGen [0x1d70e0d84] 6 133 [0x8805d1d040414101100b83a080827a022013a6c10100c0003])))
  (.tip (readGen [0xe0e82] 16 146
  [0x1c01886c0bc04000c001100ba70080817a0220170741010090003]))) (.fork (.fork (.tip (readGen
  [0x3a70e0e84] 13 141
  [0x3605c03706c1010191c017c740be040003e7005e1b02d011d36080803ce00c43a0611b03081800070017,
  0x310d81880800164e00bc3605e0274e010102bdc0188740c4040009d01100b8746c181020dd0178740bc,
  0x206d007805d383a0c081b2740cc36062027074101035c03402e0eba3610081980220170e8d83020611d,
  0x320138360808254e00c236061020008f807005c1d746c201039004802e0eba3610081c001e017074d83,
  0x62c04802e0e9b060418001100b83a6c18105e403c02e0e9b060417601100ba7008e9b04081743a0641b,
  0x3802e1d1d361008320e00c436062023a6c101])) (.tip (readGen [0xe8e9d70e0d86] 14 144
  [0xe00ba3a08082ea01e013a6c10104cc04402e9c1b06040e300f00ba3608081c20220174e01010198008,
  0x220174e0101065804802e8e82020c9008805d38040417d]))) (.tip (readGen [0x75d3a70e0d86] 13 142
  [0x8804e9b040409d01200ba707418101a00440275c1b060406400f809d36080807c022013a6c101007000d,
  0x4a803e0274d820208f809005c1d04e8d8204072007005c1d04e8d8204070008805c1d04e8d820406600,
  0x7005e1d02f0100062c03c02e0e82020bc807805d38040417400e009d706c181])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0xe0e82] 1 126
  [0x8805c1b0404073011009d3608080186c0c4020000800f00ba3a080800801e0174e0101000c005])) (.tip
  (readGen [0xe8e82] 9 136
  [0x4080a900f00ba70741810259c01886c0c4040005500f00ba3a0808030e00b83a05c0274741010054010,
  0x3401e01706c101043c03c02e9c1d06040fa700621b031010003d4e81886c0bc04000d200f00ba3a09c1b,
  0x11009d706c181059404402e0e9b060414700d00b83a6c18104d803c02e0e8202096009005c1d360c082,
  0x1e0174e0d83020c39d02f0d816809c1b0404183]))) (.fork (.tip (readGen [0x383a74d84] 12 141
  [0x1f017474101035003e02e8e8202065808405c1b04040b101080ba36080808e02101706c101006c005])) (.tip
  (readGen [0x3a3ae0d84] 9 137
  [0x474d8204093007805d1d040410d00f00b83608081a401e01746c101029c04402e8e82706c102005400a,
  0x3606204000c1808805c1d0404165013009d36080828a01e0174e010105100480274d820209b007805d38,
  0x3a02f1c0188740c4])))) (.fork (.fork (.tip (readGen [0xe0e82] 10 138
  [0x11009d36080821c740bc3605e020004d007805d38040409700f00ba3608080860220170741010058006,
  0x1100ba7008e9b0408166])) (.tip (readGen [0x3a3ae0d84] 8 135
  [0x604117011009d706c18103e4e81886c0c404000c901100ba706c181028804402e9c023a6c10200d0007,
  0x1d0178740c4040015e700621b0310100050c03c0275d1b]))) (.tip (readGen [0x383a74d84] 14 143
  [0x74e0d8302031807805d38360c080c20220170e8d8302025007805c1b0404048700641b02e0100007c015,
  0x360c081b601e017474d83020679d02e0d81900800186740c836064020005d007805d1d360c080cc02401,
  0x4580380274d8202089808805d1d04040e801200ba3a6c1810394e81886c0c404e8e8202071809005d1d,
  0xf00ba3a6c18105f403c02e0e9b060417500f00b8746c18104cc04402e1d1b060413101400b83a6c181,
  0xf00ba3a6c181065804402e8e9b0604191])))) (.fork (.fork (.fork (.tip (readGen [0xe0e82] 16
  146 [0x3c02e8e82020361d02f0d8188080004a01e0170741010090003])) (.tip (readGen
  [0x383ae8d84] 10 137
  [0x115d0178e00bc040004300f00ba7008e9b040803801100ba7074d840200b807004eb8746c2010044015,
  0x786c0bc04e8d820204c007805c3a360c0812e0220174e0d830203e808805d1b040407a7005e1d0310100,
  0x7805d380474d8204088807805d380474d8204088007805d1d360c0821ce00bc3605e02746c1010268e81,
  0x40ac008805d383a6c201055ce81886c0c404001463a0621b031013a70080827001e0174e0d830208e00,
  0x1d0188e00c40474d82020b8ba0310d818808e9b040417001200b87474d84020b3008805d380474d82]))) (.tip
  (readGen [0x3874e8e84] 9 137
  [0xf00ba3a08081f40220174e0101034804402e0d8202053807805d1d040409600e00ba70741810054009,
  0x3c02e1d1b060418300f00ba3608082be02201746c101051003c02e8e9b0604126]))) (.fork (.fork (.tip
  (readGen [0xe0e9d74e8d86] 13 142
  [0x2066008805d1b04040b800e00ba7008e9b04080687405e1d02f0d81700c000c802101706c10100f800a,
  0x20c8008804e9b040417901080b836080823e028013ae8d8302070008804eb8360c081ae01e013ae8d83,
  0x1c017474d83])) (.tip (readGen [0xe0d82] 10 138
  [0x7805d1d040411100f00b83a080821c022013ae0d830204d008804e9b0404090700621d0310100005c007,
  0x1100ba3a08082b0740c43606202000ab80]))) (.tip (readGen [0xe8e82] 16 146
  [0x2e0e9b06040bf7405c3802e0e81786c0bc080006b01100ba7074181009403c02e8e82706c1020084006,
  0x1d0178740bc04000e700e00ba70741810300044]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x3874e8e84] 12 141
  [0x1100ba3a6c181017c04402e0d820202c808805d38040404000f80ba3a08080360220174e01010068008,
  0x1100b8746c181058403e02e8e8202057007805c1b04040ad])) (.tip (readGen [0x3a3ae0d84] 12 141
  [0x3c02e0e82020c2807c05d38040417b00f009d36080825202101706c1010068004]))) (.fork (.tip
  (readGen [0xe0e82] 13 142
  [0xc001e0170e8e830206bba0310d8178080015ee80c87005c1d02e0d817010000c001e0174741010168007,
  0x7005c1d360c083200220174e011d3608103160240174741383608101])) (.tip (readGen [0x1d70e0d84]
  15 145 [0x2e8e9b06040e600f009d706c18102f803e0274d820205a807004e9b040406500f009d706c1810080009,
  0x1100b87474181066003e02e9c02020c9808804eba360c08268021013a6c10104b4048])))) (.fork (.fork (.tip
  (readGen [0xe0d82] 10 138
  [0x4040ab00f009d706c1810269c01786c0bc04000507005e1b02f0100005c03c02e8e82706c1020044007,
  0x1e017474101055803c0274d820208e007805c1d])) (.tip (readGen [0x1d70e0d84] 9 137
  [0x11009d3608081f401e017474101034c0440274d820204b008804e9b040404200f00b83a6c1810054007,
  0x4402e9c02020b2807805d1d0404144]))) (.tip (readGen [0xe8e82] 10 138
  [0x7804eb8360c082cc02201706c101044404402e0e820204b807805d1d0404016740621b03101000044005, 0x0]))))
  (.fork (.fork (.fork (.tip (readGen [0x383ae8d84] 8 135
  [0x34403c02e9c023a6c102032403c0275d1b06040a201100ba70080813ce80c43a0581b02d018000d000f,
  0x495d01886c0bc040012400f00ba7008082320220174e0d830208b808804e9b040410600f009d746c181,
  0x11009d3608082dc022013a6c10105b004402e8e9b060415200e00ba7008e9b04081433a0621b0310100,
  0xf00ba7008e9b0408182])) (.tip (readGen [0xe0e9d74e8d86] 16 146
  [0x3605e020009a807804eb8360c081cee00c436062020005f808805c1b04040b401100ba706c1810094005,
  0xe00bc]))) (.tip (readGen [0x3a70e0e84] 14 143
  [0x746c18102e805002e9c1d06040697405c1b02e0100018c03c02e9c1b060404a7405c1d02e0100011800c,
  0x6040e501200b83ae8d8402071808805c1d04040df01200b83a6c181036c03c02e0e9b06040cf00e00b8,
  0x3c02e0e9b060417700f00ba706c18104c405002e0e9b]))) (.fork (.fork (.tip (readGen
  [0xe8e9d70e0d86] 3 128
  [0x220174e010103f403c0275d1b06040ee3605e0100075007804e9b040407600f00b87474181009c005])) (.tip
  (readGen [0xe0d82] 12 140
  [0x11c04402e8e82706c102010003e0275c1b060403d011009d706c181006c03602e8e82706c102006801b,
  0x7004eba360c080c4024013ae1d1b080405f00e009d746c181016c03402e8e9b060405900f009d746c181,
  0x7474d8302065807804eb8360c08162024017474d8302056809004eb8360c08138022013ae0d830204900,
  0x2094007804eb8360c0823c01e0174741383608101e401c017474d830206e808805d1d360c081a802201,
  0x986c0c806e8e82020b0806804eba360c08294022013ae8d8302097807004eba360c0825201e013ae8d83,
  0x3606202000c6009005d383a0c0831401e0170e8e83020c23a0321c0178740c83605e04000b9b802f0e81,
  0xe00c4]))) (.tip (readGen [0xe8e82] 13 142
  [0x7805c1d360c080b80220174e0101016803c02e0e820201f007804eb8360c0803c0230170741010070014,
  0x8805c1d04040b200f00ba707418102bc04802e0e820204e80b005d38360c080d0022017074d830203200,
  0x47c04802e1d1b06040e400a00b8746c181038003c02e9c020206cba0311c0188740c43605e040006b80,
  0x40c8007805c1b040418d00d009d706c181062c03c02e0d82020bb006805c1d360c0825401f017074101,
  0x9005d1d04e0d82])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xe1d3a3a74d86] 4
  130 [0x1100ba36080811002201747413836081008202201707413a360810050e80c83a0641b0320180002c007,
  0x1e01746c101054c04402e8e82020a5807805c1b04040eb])) (.tip (readGen [0x1d70e0d84] 10 137
  [0x40409a011009d706c18101f40440274d820203d008804eba360c0808a740c43605e027074101005c00e,
  0xf009d706c1810471d0188740bc040010e01100ba700808216022017474d830207b3a02f0d817808e9b,
  0x4041713a0621b031013a3a08082e00220170e8e83020ac008804eba360c0828c022013ae1d1b0804138,
  0x1d02f0d817809d1d]))) (.fork (.tip (readGen [0xe1d3a3a74d86] 11 138
  [0x3606302746c10100e8e817c6c0be04e8d820201c9d02f8d817c09d1b04040373605c01746c101006401a,
  0xe80b87474d840202f008805c3a3a6c2010175d0184e00c204000583a05e1b02f013a3a0808078e00c6,
  0x36022017075d1b080408000f00b83ae8d840203fb802f0e818809d1d040407e00f80ba3a09c1b040807b,
  0x3608081e6e80c27005f1b03101800329d017c6c0be04000ac01080ba706c181029804202e8eb83610081,
  0x92021017474d830209d007c05d1d360c0825ce00be3a05f1b02f01ba360808224e00c23a05f1b02e01ba,
  0xe4021017075d1b08041677005e1b02f013a3608082c0e00c43606202746c101056804402e1d1d3610082,
  0x1f0170e8d83020bf008404eba360c082])) (.tip (readGen [0x75d3a70e0d86] 13 142
  [0x62c04402e9c023a6c10202bc03802e9c1d0604068011009d706c181019004802e9c023a6c1020180005,
  0x7405e1b0310100])))) (.fork (.fork (.tip (readGen [0x383ae8d84] 15 145
  [0x7c02401746c10102f003c02e8d8202059807805d1b040406500f00ba70080809602401746c1010088008,
  0xe009d360808332e80c436062020009a007005d38360c081])) (.tip (readGen [0xe0e9d74e8d86] 13 142
  [0x1c01786c0c4040012a700621b02f01000170002]))) (.tip (readGen [0xe1d3a3a74d86] 12 140
  [0x404e007805c3a3a6c201017dc01786c0c4040005900f80ba3a09c1b040801b01080ba706c181006800a,
  0x70e8d83020bd808805d1d360c08294022017474d8302094808405d1d04e0d8204057007805d1d04e0d82,
  0x2201707413a36081031401f01])))) (.fork (.fork (.fork (.tip (readGen [0x3a70e0e84] 6 133
  [0x3802e0d82020a7007805c1b040410700e00b83a08081e80240174e010100c0004])) (.tip (readGen
  [0xe0e9d74e8d86] 14 144
  [0xf00ba700808266022013ae8d8302071808805c1b04040b000f009d3608080cc02201706c1010118007,
  0x3c0274d82020cb007804e9b040417d]))) (.tip (readGen [0x3a3ae0d84] 11 139
  [0x201e1d0308d81840800074740c236061020001c9d0310d8188080006ee80bc3a0621b02e01800064012,
  0x7804eba360c08104022013ae8d830203f008405d380474d820402f008805d38360c0807e01e013ae8d83,
  0x886c0c404001127405f1b02f810003cc03e02e8d8202056007c04eb8360c08136021013ae8d830204880,
  0x740611d02f81000581c01886c0c4040015a00f809d36080825c021013a6c101049ce81]))) (.fork (.fork (.tip
  (readGen [0xe8e82] 16 146 [0x4402e0e820205eb802f0d818808000d60220174741010090003])) (.tip
  (readGen [0x75d3a70e0d86] 12 140
  [0x1100ba7008e9b04080ae00f00ba7008e9b040809c01100ba7008e9b040809200f00b83a6c1810068008,
  0x2f0d81780800314e80bc700621d0310d8188100030a740c43606202707410105840480275c1b0604129, 0x1d])))
  (.tip (readGen [0xe8e9d70e0d86] 4 130
  [0x4402e9c02020a9808804e9b04040f100f009d746c1810104003]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0xe8e82] 13 142
  [0x2e9c1d06040af01200ba706c18101a003802e9c1d060406000f00ba7008080b401e0170741010070006,
  0xe00b8746c181038003c])) (.tip (readGen [0xe0e9d74e8d86] 10 138
  [0x2e9c1b060409800f00b836080812e022013a6c10100d803c02e8e9b0604017012009d706c181004400f,
  0x8804e9b04040fb012009d746c18102a004402e0d8202050808805d3804040a001100ba706c181026803c,
  0x7008e9b0408171011009d3608082b001e017474d83020abba02f1c01780800270740bc3605e020009b80,
  0x1100ba]))) (.fork (.tip (readGen [0xe0e82] 11 140
  [0x3602101706c10102440420274d820203f807805c1b040407e00f00ba3a080807e0210174741010048006,
  0xf80ba7008081])) (.tip (readGen [0x1d70e0d84] 17 147
  [0x740621d02f0100066c04402e9c023a6c1020138002])))) (.fork (.fork (.tip (readGen
  [0x3874e8e84] 14 143 [0xf00b8747418102c003c02e1d1d060406100e00b874741810118003])) (.tip
  (readGen [0x3a3ae0d84] 12 141
  [0x201f01746c101035003e02e8d8202065808404e9b040404700f80b83a080803a02101706c1010068006,
  0x1080ba7008083]))) (.tip (readGen [0x3a3ae0d84] 14 143
  [0x4000cf016009d746c18102e80380275d1b060408500e00ba706c18101a404402e9c023a6c102012800c,
  0x60411600e00ba3a0808226740b83604c0200072ba0320d817008001b602201706c1010359c01906c0c8,
  0xe81786c0bc040017d700621b031010005dc04802e9c1d])))) (.fork (.fork (.fork (.tip (readGen
  [0x3a3ae0d84] 12 141
  [0x1c0188740bc040016100f00ba36080815a01e0174e011d3608100be02201746c1010164004])) (.tip
  (readGen [0xe0e9d74e8d86] 12 140
  [0x311d0310d818809d38040405f00e009d746c181016404202e9c1b060401b00f009d706c1810068014,
  0xf801e013ae8d830206e807c05d38360c0815c024013ae8d8302056807805d38360c08124740bc3605e02,
  0x2f0d81780800294e00c43605e02000979d02e0d81700800252e00bc360620200094007805c1d360c081,
  0x2e9c023a6c102061003c02e9c023a6c10205ec04402e9c023a6c10205e1c01686c0c40474d82020b09d,
  0x4802e0e9b060418a00f00b83a6c181061403c]))) (.tip (readGen [0x383a74d84] 15 145
  [0x7805c1b04040bc00f00ba360808176022013a6c101008c003]))) (.fork (.fork (.tip (readGen
  [0xe0e82] 11 138
  [0xf003c02e1d1d36100807401f0170e8e9b080403900f00b87474d840201b807805c3a3a6c201006401d,
  0x7809c1d04040573a0621b031013a360808088e00bc3605e02747410100fdd0188740c23606103706c101,
  0x780dc1b040407e7005f1d030810001edc017c6c0be04e8d820202f007c05d1d04e0d820402c3a02f0e81,
  0x226c0b802e0d82020413a0311c01906c0bc0674d82020403a0309c018408e9b040407f7405c1d0310d81,
  0x3a09c1b04080ca01080ba3a09c1b04080ac700611d0310d81840dd38040409b3a05f1b03081383608081,
  0x70e8d8302093b802f8d817c080023ae80c2700611d02f8d817c100023601c0170e8e9b080411201080ba,
  0x474d82040b43a02f9c017c6c0c40674d82020b3808405c3a3a6c201058004402e1d1d3610082b401f01,
  0x21017474d83020bf007805d380474d82040b5007c05d38])) (.tip (readGen [0xe8e9d70e0d86] 16 146
  [0xf00ba3a080833402201746c10101b0002]))) (.tip (readGen [0xe0e82] 10 138
  [0x3d9d0178e00c43a0621b02f0200026803c02e0d8202048007805c1d040401601100b87474181004400a,
  0x5c404402e8e9b060417001100ba36080828c0220170e8d830209c007805c3a360c0826e022017474101,
  0xf00ba3a6c181]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xe8e82] 2
  128 [0x8805c1b040407900f00ba70080801201e017074101001c003])) (.tip (readGen
  [0xe8e9d70e0d86] 9 136
  [0x311c0188740c4360620400069807804eba360c0812c01e013ae8d830202b007805c1d746c2010054010,
  0x74e011d3608102300220174e0101043c03c02e9c1d060410d01100ba3a080821401e013ae8d830207d3a,
  0xc401e0174e011d36081028e740cc3606602000a23a02f0d817808e9b040412600f009d36080824401e01,
  0x1d02f0d8178080030e740b83605c02000b7807805d383a0c082]))) (.fork (.tip (readGen
  [0xe1d3a3a74d86] 3 128
  [0x2201746c10103f403c02e8e82706c10203b9d0178e00c43a05e03000439b03100800028004])) (.tip
  (readGen [0x1d70e0d84] 14 143
  [0x6040e101100ba3a6c18103600380275c1b06040b900f00b87474181019803c02e9c023a6c102011800b,
  0x2e1d1d06041917005e1d02e0d81780c002ea022013ae8d8302099808805d1d706c201038c04c02e8e9b,
  0x3c02e1d1d06041967405e1d02f0100064803e])))) (.fork (.fork (.tip (readGen [0x3a70e0e84] 15
  145 [0x2e0e9b060419801200ba7074181039803c02e0e8202071007805c3a360c0817c01e0174e01010194005,
  0x3c])) (.tip (readGen [0x383ae8d84] 11 139
  [0xf80ba7008e9b040803a01080ba7008e9b040803901200ba7008e9b040801900f809d746c1810048011,
  0x706c1810245c0184740be040005e01080b83a09d1b0408057740621b0310100011004202e9c1b060403c,
  0x1080ba7008e9b040811201100ba7008e9b04080f300f80b8746c181026c04202e1d1b060409900f80ba,
  0x8805d1d360c082ce0210174e011d3608102c0e00bc3a06202000a4807c05d1b040411b]))) (.tip (readGen
  [0xe1d3a3a74d86] 7 134
  [0x3c02e8e8202090008805c1b04040d001100ba360808190e80c47005c1d0310180031c004])))) (.fork (.fork
  (.fork (.tip (readGen [] 18 149 [0x1100ba7074181013c001])) (.tip (readGen
  [0x383ae8d84] 10 139 [0x440274d82020b8807004e9b040417000f00ba70080827002201746c1010268004])))
  (.tip (readGen [0xe8e82] 12 140
  [0x310100010003c02e9c1d060403d011009d706c181007404c02e9c1d060401b7005c1b02e0100006801c,
  0x203100a005d383a6c201017c03402e0e9b060405b00f00b8746c181016403c02e0e9b0604047700621b,
  0x6201d0174e0e8302057009005c3a360c0815a0240174e0e830204e007005d383a0c0812401a017074d83,
  0x6804eb8360c081f8e80c43a0620200079009005c3a360c081a80240170e8d8302065808805d383a0c081,
  0x4081733a0661b03101383608082c201c017074d83020a5007805c1d360c0825201f0174e0e830208f00,
  0x2e8e82706c10206300500275c1b060418a00f009d706c181061403802e9c1b060418101300ba3a09c1b, 0x3c])))
  (.fork (.fork (.tip (readGen [0x3a3ae0d84] 15 145
  [0x74e0d8302073007805c1b04040ce012009d746c18102f9d01786c0c4040006700f009d746c1810080009,
  0x78e00bc3a0641b03202000660e81886c0c4040019700f00ba7008e9b040813401100ba3a080822801601, 0x1d01]))
  (.tip (readGen [0x75d3a70e0d86] 11 140
  [0x3601f013a6c101026404202e9c020203f807c05c1d040403a00f80b83a080807201e0170741010064009,
  0x1f0174e0101059c04202e0e82020b0007c05c1d04040f3011009d3608081]))) (.tip (readGen
  [0x3874e8e84] 16 147 [0xf00ba3a080818001e0174e010101ac002]))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [] 11 139
  [0x275c1b060407f00f00b83a6c18101f9d017ce00be3a05f1b0308200015c03c02e0e82746c102011000a,
  0x3608102c0021017074101046c03e02e8e82706c102044804202e9c1d060409b01080b83a6c1810244042,
  0x7c04eb8360c082ce021017474138])) (.tip (readGen [0x1d70e0d84] 15 145
  [0x4402e8e82020cc807805d1d040417a00f00b83a080804601e013a6c1010088004]))) (.fork (.tip
  (readGen [0xe0e82] 10 138
  [0x88740bc040009801100ba70080812e02201706c101024004402e0e9b060401700d00b87474181004400c,
  0x209c007804e9b040410e00f00ba3a08081ec01e017474138360810150e80b87005c1b03201800269c01,
  0x22017474d83020b8808805c1d360c082ae0220170e8d83])) (.tip (readGen [0x3a3ae0d84] 15 145
  [0x3a05e02000cb808805d38360c081cc01e01706c101038803c0275d1b06040be011009d746c1810080006,
  0xe80bc7005e1d02f0d81781000330e80bc])))) (.fork (.fork (.tip (readGen [0xe0e82] 10 138
  [0x285d0178e00bc3a05e1b02f0200026804402e8e8202044808805c1b040407d00f00b874741810044007,
  0x7805c1b040411c00f009d3608081560220174e0101])) (.tip (readGen [0x3a3ae0d84] 11 139
  [0x3a0621b030820000e9c0188740c4040003974062380320e81886c0c8080001900f80ba706c1810048016,
  0x7805d380474d820402e808405d1b040405800f00ba7008e9b040804400f00ba706c18100fdd0174e00bc,
  0x30820003cc03e02e8d8202065008804eba360c081040210174e0e830203f808405d380474d820402f00,
  0x786c0b8080015a00f00ba7008e9b0408149010809d36080825c01f013a6c101049dd0188e00c43a0611b,
  0x7c05c1d040416a00f80b83a08082d00210174e0e83020b3ba0310e817c6c0be06001607405e3802e0e81,
  0x4202e0e82020c480]))) (.tip (readGen [0xe8e82] 15 144
  [0x1a8e81786c0cc04e0d8202033808805d383a0c080ca022017074d8302025806005c1d746c2010080015,
  0x74e0e830205e007805d383a0c0816a0220174e0e8302059807005c3a360c080dce00b03a0641b02e0180,
  0x399d0178740bc04000dc7005c1d0310d81780c0019c01e017474101031004802e0eba36100817c02801,
  0x4d004402e0e9b060413201200ba3a09c1b040811401100b8746c18103a5c0140740c83604c0374e0101,
  0x3a02e0e819009c1b04041983a0661b033013836080832e0240174e0d83020bd007805d383a6c201])))) (.fork
  (.fork (.fork (.tip (readGen [0x3a3ae0d84] 11 139
  [0x80003a3a0611b030810000e5d017ce00c23a0621b031020000ddd0178e00c43a0621b02f02000064017,
  0x40405800f00ba3a09c1b040805701100ba706c18100fc03e0275d1b060403c7405c3802e8e81886c0c6,
  0x7805d383a0c081000220174e0e830203f808c05d380474d820402f007805d380474d820402e807c05d1b,
  0x846c0c40600112700611b02f810003cc03e02e0d8202053007c04eb8360c08132021013ae8d830204880,
  0x3a0c082cee80c6700621d02f0d817c10002c0e00bc3a05e02000ad007805d380474d82040a4b80308e81,
  0x1f01747410105c803e02e0e82020b5007c05d38])) (.tip (readGen [0xe0e9d74e8d86] 10 138
  [0x2e9c1b060409800f00b836080812e01e013a6c10100e003c02e8e9b0604017011009d706c181004400f,
  0x7005c020009c3a0310e8178080026e01e013a6c10104440480275d1b06040a801200ba706c181026803c,
  0x3608102e201e0174e011d3608102e0022013a6c101056003c02e8e9b060415700f00ba70080828ce80b8,
  0x240174e011d]))) (.tip (readGen [0xe0e82] 17 148
  [0x7804e9b040419b00f00ba70080816e02201747410101b4003]))) (.fork (.fork (.tip (readGen
  [0x383ae8d84] 4 129
  [0xee740c23606102746c101010403c02e8e9b060402900f00b87474d8402014007804eba706c201002c00c,
  0x3605e0100078808405c3a360c081de022013ae8d8302075807805d380474d8204044380308e817c08000,
  0x3c02e9c023a6c102054c03c02e9c1b060414b00f00ba7008e9b04080fe])) (.tip (readGen [0x3a3ae0d84]
  14 143 [0x206b3a0311c01906c0c406000cf01100ba706c181033403802e9c1b06040697405e1b02f0100019800e,
  0x3605c0200072b802d0e81886c0b806e8d8202071808805d38360c081c202201706c101037c04402e0d82,
  0x4001963a05e1b02f010005f5d0188e00c4040017700f00ba7008e9b040813100e00ba3a0808226e00b8,
  0x1d01786c0bc]))) (.tip (readGen [0x3874e8e84] 11 139
  [0x3a6c181017803c02e9c1d060405700f00ba3a6c181011003c02e1d1b0604019740611b0308100004800d,
  0x360c0822401f0170e8d8302079808405c1b04040ca01080b87474181026c0420275d1b060407f01100ba,
  0x3c0275d1b060416700f00ba3a6c181052404202e8e820208d807c05c3a])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0x1d70e0d84] 3 129
  [0x3c02e8e8202075008805d38040402700f009d36080802001e0174e0101003c004])) (.tip (readGen
  [0x1d70e0d84] 11 139
  [0xf80ba7008082d4740c23606102000b3807c04e9b040411b012009d746c1810110004]))) (.fork (.tip
  (readGen [0x3874e8e84] 10 137
  [0x22404402e8e82706c10201f404402e8e820203d007005c3a360c08070e00bc3605e0274e0101004401a,
  0x2e8e9b06040a03a05e1b02f013a3a080813001e0170e8e830204b807805c1b040408a7405e1b02f0100,
  0x746c181044003c0275d1b060410e740621b031010003d803c02e1d1b06040aa7405e1b02f01000294044,
  0x8c01e017474d830209c808805c3a3a6c20104e003c02e8e82706c102047003c02e1d1b060411100f00b8,
  0x3ae1d1b080416601100b8746c181056004402e0eba3610082ae01e0170e8d83020ab008805d1d360c082,
  0x1e013ae8d83020c4380310e817809d1b0404171700621b033013a3608082e002201])) (.tip (readGen
  [0x1d70e0d84] 14 143
  [0x7474d830203480a005c3a3a0c080cc01a013ae8d8302025008804e9b040404800e009d706c181007c011,
  0x3a6c181038403002e8e9b06040d800f00ba3a6c18103340380275c1b06040ba00f009d36080810802801,
  0xba806804eba360c0826601e013ae8d83020989d02a0d8150080022c02a017475c1b08040e300d00ba,
  0x3a0320e81a06c0b8060019201100ba70080831e740c43606202])))) (.fork (.fork (.tip (readGen
  [0x3a70e0e84] 18 149 [0x7005e1b0310100013c001])) (.tip (readGen [0xe0e9d74e8d86] 7 134
  [0x3605e0200084007804eb8360c082060220174e0d830207c007804eba360c0818e01e0174e010100cc006,
  0x11009d360808284e00bc]))) (.tip (readGen [0xe8e82] 16 146
  [0x1100b83a6c18102fc04802e9c1d06040b674068380340e81906c0c8080006b00f00ba70741810094009,
  0x9004eb8360c0832a01e017074d830209ab80310e818808001ce01c017474101031405002e9c1d06040c0, 0x0]))))
  (.fork (.fork (.fork (.tip (readGen [0xe0e82] 6 132
  [0x70e8e830207a007005d1d360c0811801c01746c10100c5c0190740c8040002f00f00b8746c18100b0009,
  0x24017074d83020a7809005c3a360c0829c018017074d830209e807005c3a3a0c0820001c01])) (.tip
  (readGen [0xe0e9d74e8d86] 12 140
  [0x2f0100016c0380275d1b06040593a05e1b02f0100011c04202e9c1b060403d00e809d706c181006801a,
  0x706c181024803c02e0d820203e3a0311c0188740bc3605e04000311d0320d819009d38040405f3a05e1b,
  0x6040dd011009d746c18103500440275d1b06040cb00f80ba706c18102b80480275d1b06040ad00f00ba,
  0x310e8188080025e740b83605c0200094b802f0e81706c0bc060012800e00b83a6c18103f003c0275d1b,
  0x5ec04802e9c023a6c10205e004402e8e9b06041737005a1b031011d3608082c2740bc3605e02000a53a,
  0x1400b83a6c181062803c02e9c023a6c102061003c02e9c023a6c10205fc03e02e9c023a6c102]))) (.tip
  (readGen [0xe0e82] 13 142
  [0xa0100015e014017474d83020343a02e0e81b06c0e0060006001100ba3a08080b401e0174e01010070009,
  0x20c8006005d380474d82040c5807005d1d04e0d8204070009005c3a3a0c081aee80bc7005c1d0310d81,
  0x28017074d83]))) (.fork (.fork (.tip (readGen [0xe1d3a3a74d86] 16 146
  [0xe80bc360620200037808805c1b040406c00f00ba3a6c1810134003])) (.tip (readGen [0xe8e9d70e0d86]
  9 136 [0x36080813e01e013ae8d830204b009004eba360c081280220170e8d830202a807805c1d746c2010054019,
  0x6040fa3a05e1b02f0100034c04802e1d1b06040d201100ba707418102a404802e9c1b06040a700f009d,
  0x1100ba7008e9b040811a01100ba7008e9b040811800f00ba70080821e01e01747410104280380275d1b,
  0x2e9c023a6c1020515d0188740b83605e03000a2006805d380474d820409b3a0310d818808e9b0404126,
  0xb7808805d38040416d7405c1d0310d81880c002be0220174e0101055404402e9c023a6c102051c034,
  0x1c0178740c404001877005c1b02e013a700808306e00bc3a06202]))) (.tip (readGen [0xe0e82] 4 130
  [0x747410103ac04202e8d820203bb80308d81840800082022013a6c10100a404802e8e82706c102002c007,
  0x7805c1b040414b01080ba7008081de01e01]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x75d3a70e0d86] 14 144
  [0x2c028017074101039404802e0e820206d807805c1d04040cf00e009d3608080c601c013a6c1010118007,
  0x7805c1d040417701200ba7008082])) (.tip (readGen [0xe0e82] 13 142
  [0x2bc03802e0d8202041805005d1d360c080d0e80c8700581d03e0d81c010000c00220174741010168010,
  0x7474101036403802e1d1d06040d701200ba3a09c1b04080cc00e00b8360808184e80c43a06a1b0340180,
  0x20ba007805d38040411f00800ba3a09c1b04080e401600ba3a09c1b04080e001200ba3a08081bc02401,
  0xe009d36080831c018013a6c10106180380274d82]))) (.tip (readGen [0xe0e9d74e8d86] 9 136
  [0x70080813e01e0174e0d830204b006804eb8360c080aa01c0174e0d8302021007005d1d706c2010054016,
  0x6040fa00e009d706c18103d404402e8e9b06040a9012009d746c181029c0480275d1b06040a400f00ba,
  0x20963802f0d81780800234e00c43a05e020008c008804e9b040410f01100ba3a6c181043403c02e9c1b,
  0x20b2008805d1d360c082c401e013a6c1010555d0188740c40400147740621b0310100051404402e0d82,
  0x3c0274d82020b6809005c1d360c082ca01c017074d83]))) (.fork (.fork (.tip (readGen
  [0x383ae8d84] 12 141
  [0x40b0808405d1b04040ae01100ba360808124e80bc700621d02f0d817810000be01f01746c101006c005,
  0x8805d380474d82])) (.tip (readGen [0x3a3ae0d84] 9 137
  [0x274d820208c008805d1d040410d00f00ba7008081a602201706c101034803c02e8e82706c1020054009,
  0xe00bc3605e02000c1807805d38040415f00f009d36080828a01e013a6c10104d8044]))) (.tip (readGen
  [0x3874e8e84] 14 143
  [0x38404402e9c020206f807005d1d04e0d820405d3a0341c0190740c8060006900f00ba3a6c1810128008,
  0x7805d1d360c0826201c013ae8d830208b3a0320e819009c1b04040e37005c1b0320100])))) (.fork (.fork (.fork
  (.tip (readGen [0x3a70e0e84] 14 143
  [0x6040663a0701b0380100018ce81706c0b8040006100e00ba700808090e80c83a0741b03801800118017,
  0x205d380320e819008001600300170e8d8302042809005d38040408401400ba707418101a403002e0e9b,
  0x1600b83ae8d8402071806005d383a0c081c2028017074d830206d807005d383a0c0819a0180170e8d83,
  0x60417701200ba7008e9b040817500e00ba706c18104cc05002e9c023a6c102045807002e0e9b06040e5,
  0x18017074d83020cb006005d380474d82040c9007005c1d360c08322024013a6c101063c04802e0e9b])) (.tip
  (readGen [0x3a3ae0d84] 7 133
  [0x180220174e0d83020809d0310d81880800190740c43606202746c101031c04402e9c023a6c10200c800a,
  0x31013a7008082bae80bc3a06602000a13802f0d8178080027e01e013ae8d8302090007804eb8360c082,
  0x1d0188740bc040016b700621b]))) (.tip (readGen [0x383a74d84] 16 147
  [0x8805c1b04040c001100ba36080817e01e013a6c1010084003]))) (.fork (.fork (.tip (readGen
  [0x383a74d84] 12 141 [0x4202e8d8202094807c05d1d04040ad00f80ba3608080b602101706c101006c004]))
  (.tip (readGen [0xe8e9d70e0d86] 12 140
  [0x3a6c102011c0420275d1b060403d00f00b8747418100740440275d1b060401b01080b8746c181006800d,
  0xf001e0174e0e83020b9808805d1d040416901100ba7008e9b040812800f009d746c181027004402e9c02,
  0x74e0e83020c63a02f1c0188740bc3605e04000bfba02f9c017c740c23606104000bdba02e0e817008002, 0x2201])))
  (.tip (readGen [0x3a3ae0d84] 5 131
  [0x7805d383a0c0827802201747410104ec03e02e0d820207f807c04e9b040402b010809d706c18100a8009,
  0x1d01786c0bc040015b7005e1d02f0d81780c002a8021013a6c101053403c02e9c02020a000]))))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xe8e82] 1 126
  [0x1100b83608080e26c0c4020000601100ba700808008022017074101000c004])) (.tip (readGen
  [0x3874e8e84] 8 135
  [0x360620200051008805d1d040409300e00ba7074181015003802e8e9b060403401300ba7074181005000e,
  0x360c0824802401747413836081022e0220174e01010409d0190740c804000d100f00b8360808146740bc,
  0xf00b8746c181060803c02e8d82020b7007004eba360c082a4022017474d8302092807805d1d]))) (.fork (.tip
  (readGen [0x383a74d84] 10 137
  [0x1d807805d1d360c0806c01e017474d830201aba02f0d817808e9b040401700f009d706c1810058016,
  0xf00ba3a0808114e80bc7005e1b02e018001f403c02e0d820203d008805c3a360c08086e80c43606202,
  0x2a003c02e9c1b06040a1740621d0310d81900dc1b040409a01200ba706c181025c03c02e9c1b0604095,
  0x3606202746c10104dcd81900400238022017474d8302088008805d1d360c08154740b83605c027474101,
  0x220174e0e9b0804166740621b031011d3608082ae022017474d83020ab007805c3a360c08272740c4])) (.tip
  (readGen [0xe8e9d70e0d86] 13 142
  [0x706c0b80400068012009d746c181018004402e8d820202d007804e9b040404900f00b87474181007800d,
  0x2e9c1b06040e001100ba3608081bc0220174e0101036804402e9c1b06040cc011009d746c18102bdd01,
  0x3c02e9c02020bb007804e9b040413001200ba706c1810390048])))) (.fork (.fork (.tip (readGen
  [0xe0e82] 5 132
  [0x2401706c10105300380274d820209e009005d1d04040ec01100ba36080805a01e0174e010100a8005])) (.tip
  (readGen [0xe8e9d70e0d86] 7 134
  [0x474d8204084008805c3a360c0820601e013ae8d830207c008805d38360c0818e022013a6c10100cc007,
  0x740621d02f0100057403c02e9c02020a1008805d38]))) (.tip (readGen [0x3a70e0e84] 18 149
  [0x740621d0310100013c001])))) (.fork (.fork (.fork (.tip (readGen [0xe0d82] 17 148
  [0x7804eba360c0809802201706c1010098002])) (.tip (readGen [0xe0e9d74e8d86] 9 136
  [0x7805c1b040412c00f00ba700808244e80c470062020008c007804e9b040410f00f009d746c181029c007,
  0x8805c1d360c082ca740c43606202000a280]))) (.tip (readGen [0x3a70e0e84] 11 139
  [0x746c18100f003a02e0e9b060403a00e80b83a6c18100e403c02e0e9b060403700e00b83a6c1810064014,
  0x20804402e9c023a6c10201fc03c02e1d1b060407e00f80ba706c181017803c02e9c1d060403f01080b8,
  0xb401f0174e0101047403c02e0e9b060411200f80b83a6c18103cc04202e1d1b060409100f00b8746c181,
  0x8404e9b040416a010809d3608082d001f0174e011d3608102ce022017074d83020b0008805c1d360c082,
  0x3e0274d82020c480]))) (.fork (.fork (.tip (readGen [0x3a70e0e84] 15 145
  [0x7005d383a0c081cc024017074101038804402e9c020205a807005c1d360c080ce0240174e01010194009,
  0x1c017074d83020cc006005c1d360c0832e01e013a6c101064c03c02e9c020209680])) (.tip (readGen
  [0x3a3ae0d84] 13 143 [0x4402e0e82020c5807005d1b04040e001200ba7008080d0022013a6c1010190004])))
  (.tip (readGen [0x3874e8e84] 15 145
  [0x20cc3a0321c0188740c406000e600f00ba7008081c401e01747413836081017c01e0174741010194005,
  0x1e0170e8d83]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0xe8e82] 11 140
  [0x4202e0d82020b0008405c1d040409b01100ba70080807e01f0174e01010048004])) (.tip (readGen
  [0x3a3ae0d84] 11 139
  [0x26c04202e8e82706c102015c03c02e9c023a6c102011003c02e9c1b060403f01080ba706c1810048008,
  0x2101707410105a9c017c6c0be04001607405f380308e81846c0c2080011200f009d706c181]))) (.fork (.tip
  (readGen [0x383a74d84] 12 141
  [0x5202101706c10102b804402e0d8202049007805d1b040405b00f00ba3a08080b202101706c101006c007,
  0x4402e8e9b060416101100ba3608082])) (.tip (readGen [0x3a3ae0d84] 15 145
  [0x74e0d8302073009005c1b04040ce00e009d746c18102f8e81906c0b80400067012009d746c1810080009,
  0x3a0641b0320100065c04402e0e82020c9807005d1d040411400f00ba3608081d203001])))) (.fork (.fork (.tip
  (readGen [0xe0d82] 9 136
  [0x7805d1d04041553a05e1b031010002a40440274d8202040b802f0d818808000a402201706c1010060005, 0x0]))
  (.tip (readGen [0xe0d82] 8 136
  [0x4402e0e82020a9007805d1d040414300f009d36080822e01e013a6c101023c004]))) (.tip (readGen
  [0x3874e8e84] 9 137 [0x7805d1b04040d301100ba7008081a40220174741010108003])))) (.fork (.fork
  (.fork (.tip (readGen [0x383ae8d84] 7 133
  [0x8041037005e1d0320d81780dd1b04040f87406238031010000cdd0188e00bc3a0621b031020000c800b,
  0x474d82040a1008805d380474d820409fb802f0e8188080024601e0174e011d36081020801c013ae1d1b,
  0x7805d380474d82040b5ba02f0d817808e9b040415d00f00ba7074d84020a8809805d38])) (.tip (readGen
  [0x383ae8d84] 15 145
  [0x12009d3608082f4e80bc3605e020009a007805d38040413201100ba36080816601e01746c1010194005]))) (.tip
  (readGen [0xe0e82] 13 142
  [0x88740c404000af00e00ba3a6c18101a1d0190740c8040006001100ba3a08080b401e01746c101012400a,
  0x40413000e00ba3a09c1b04080e401200ba3a09c1b04080e001100ba3a08081bc01e0174e010102c9d01,
  0x7805d1b]))) (.fork (.fork (.tip (readGen [0x3a3ae0d84] 2 127
  [0x7805d1b04040867005e010003c807804e9b040407501100ba7008080e401e0170741010034005])) (.tip
  (readGen [0xe8e9d70e0d86] 11 140
  [0x210174e0101058004202e8e820203f808804e9b040405e01100ba36080807e01f01746c1010048005]))) (.tip
  (readGen [0x383ae8d84] 5 131
  [0x706c181053003802e8e9b060413c012009d746c18103b1c0178740c4040002d01100b8746c18100a8007,
  0xe00ba7008e9b040815b00f00ba7008e9b040815400e00ba])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x3874e8e84] 3 129
  [0x3c02e8d8202075007805c1b040408700f00ba3a080802001e01706c1010028004])) (.tip (readGen
  [0xe0d82] 9 136
  [0x786c0bc040010d00f00b83a080821401e017474d8302053807804eb8360c0812c02201706c1010060008,
  0xe00c43a06202000b1008804eba360c0828a01e017474101043dc01]))) (.fork (.tip (readGen
  [0x3874e8e84] 11 139
  [0x88e80c43605e020001f808405d1d04e0d820401e008c05c3a360c08074e80c23a0611b03101800048013,
  0x2e8e82706c10201f803e02e8e9b060405e01100ba3a6c181017403e02e0d820202c008805d1d360c080,
  0x2065008405c1b04040ac00f80ba3a09c1b040809101100ba3a09c1b040808200f009d746c18101fc03c,
  0x20b0008805c3a360c082b4022017474d83020a4808405d1d040411d00f80b8746c18103cc04202e0d82,
  0x1e0170e8d83])) (.tip (readGen [0x75d3a70e0d86] 12 140
  [0x8405d380474d820401eb802f0e81706c0bc060001d01080ba7008e9b040801b01300b83a6c1810068020,
  0x3610080be022013ae0d830202d809005c1d04e8d820402c809804eb8360c0808e01e017074d830202000,
  0x7005d380474d820404e007805d380474d8204049008804e9b040407c011009d706c181018803c0275d38,
  0x7805c1d04e8d8204065808805d380474d8204058808405d380474d8204057007005c1d04e8d820405680,
  0x474d820408f3a02f1c0188740c436062040007e008805c1d04e8d820406e807805c1d04e8d820406a00,
  0x3a05a1b02d01383a08082c2026013ae0d83020a5009804eb8360c08252024013ae0d8302094008405d38,
  0x310e8188080030a0220174e0e83020c2007005d383a0c082f001c0170e8e83020b9808805d380404169,
  0x1100b874741810631c0178740b43605c03000c538])))) (.fork (.fork (.tip (readGen [0x383ae8d84]
  14 143 [0x9004eba360c080d20220174e011d3608100cce80bc700621d02f0d8178100009402201746c1010120010,
  0x7008e9b04080db00f009d746c181033404802e9c1b06040ba00c00ba706c181021403c02e8d820204200,
  0xeae80c43a05e0200099806005d1d360c0822c0140174e011d3608101ca024013ae9c1b08040e300e00ba,
  0x8805d380474d82040cb007805d380474d82040be808805d1d360c082])) (.tip (readGen [0x383ae8d84]
  12 141 [0x1040ba36080815c01f01746c1010271d017c740be040005f01080ba7008080b601f01746c101006c008,
  0x1f013a6c101061003f0274d82020bd808405d38040414a]))) (.tip (readGen [0x3a3ae0d84] 9 137
  [0x3c0274d820208c007805d1d040410d01100ba7008081a601e01706c1010348004])))) (.fork (.fork (.fork
  (.tip (readGen [0x1d70e0d84] 5 131
  [0x74741010501d0178740c4040013c00f00b83a080827601f013a6c10100b804202e9c023a6c10200a8006,
  0x7804eb8360c0829802201])) (.tip (readGen [0xe0e9d74e8d86] 13 142
  [0x275c1b06040d701100ba706c18102bc03c02e0d820204eb80310d818808000c802101706c1010070008,
  0x1200b83a6c181062c03c02e9c023a6c10205f1d0178e00c43a0621b031020004a803c]))) (.tip (readGen
  [0xe0d82] 10 138
  [0x3a6c101024003c0274d820203e9d02f0d8178080002e01e01706c101005804402e8e82706c102004400c,
  0x8805d1d0404156011009d36080823802201707410102ac04402e8e8202055008804eb8360c0813401e01,
  0xf00ba3a08082b0740bc3605e02000ab80]))) (.fork (.fork (.tip (readGen [0x3874e8e84] 15 145
  [0x7805c3a360c083306c0b802000e600f00ba3a09c1b04080be01100ba3a080817801e0174e010101a8005, 0x0]))
  (.tip (readGen [0x1d70e0d84] 13 141
  [0x3ae1d1b080405c00e009d746c1810125c0178740b83605e0374e0101007804802e9c023a6c102007001a,
  0x5e01e0174e011d36081013ae00b83a0581b02e01ba3a08080d0e80a87005c1b02c019d3608080c001e01,
  0x3a6c201035c04402e8eb8361008198024013ae0d830205c008805d380474d82040593a02e009d3608081,
  0x39005002e8eb83610081c001c017474d830206f008805c3a3a0c081b4022017474d830206c807805c3a,
  0x5f003802e1d1d06041797405e3802f0e81686c0bc0800174013009d70e8d840209500b005d1d706c201,
  0x2e1d1d060418d700621d0320d81880dd38040418b7406c1d0340d81700c0030c740b83605c027474101,
  0x1d02e0d817009c1d0404190740621d03101000638044]))) (.tip (readGen [0xe1d3a3a74d86] 16 146
  [0x9005d1d04e0d820405b3a0321c01706c0d0060006f01200ba3a09c1b040802500e009d746c1810084007,
  0x7005c1d04e8d82040ca807005c3a360c0822a01c017474d830205f80]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x3a3ae0d84] 12 141
  [0x420274d8202094807c05d1b04040ad00f809d3608080b602101706c1010068004])) (.tip (readGen
  [0xe0e9d74e8d86] 9 136
  [0x70080813e01e0174e0d830204b007004eb8360c080aa01e0174e0d8302021006805d1d706c201005401c,
  0x4080d3011009d706c181034804402e8e9b06040a9014009d746c181029c0480275d1b06040a400f00ba,
  0x30022013a6c101043c04802e8e9b060410d00f00ba706c18103e803c0275c1b06040f501100ba7008e9b,
  0x4081447005e1d02f0d81700c0026c02201706c10104b1d0178740c4040011a7405e1d02e0d81780c002,
  0xc8022017474d83020b1007804e9b04041553a0621b0310100051ce81706c0b8040014501300ba7008e9b,
  0x36081030ee00bc3605e023a6c101060c03c02e9c023a6c10205bc03c0274d82020b6807005c1d360c082,
  0x1e0174e011d]))) (.fork (.tip (readGen [0x3a70e0e84] 12 141
  [0xf00b83a6c181058404402e0d82020a5008405d3804040ae00f00b83a080808001f0174e0101006c006,
  0x7004e9b040418a])) (.tip (readGen [0xe8e9d70e0d86] 16 146
  [0x1e017474101066804402e9c023a6c1020134002])))) (.fork (.fork (.tip (readGen
  [0xe1d3a3a74d86] 13 142 [0x1e017474d8302095008805d1d360c080b801e01706c1010168003])) (.tip
  (readGen [0xe8e9d70e0d86] 12 140
  [0x40405f01200ba7008e9b040805b011809d746c18100f40380275d1b060401b00f00b8746c1810068019,
  0x74e0d8302056807004eba360c08138024013ae8d8302049009005d380474d82040313a0310d818808e9b,
  0x360c081ba01e0174e0d830206a007805d38360c0819601e013ae8d8302058808804eba360c0815c02201,
  0x74e011d36081029401e0174e011d36081025e0220174e011d360810250023013ae8d830208f007805d38,
  0x2f0d817808002f6e80c43a0641b033018005e003802e9c1d06041733a0621b031013a7008082c202201,
  0x1c0170e8e83020c53a0310d81780800308e80c43606202000c09d]))) (.tip (readGen [0x3874e8e84] 14
  143 [0x3a09c1b040808500f00ba3a0808108e00b83a05c0200034807805d1d360c080940220174741010120014,
  0x70e8d8302067ba02f0e81886c0b806000cd00e00ba3a09c1b04080ba00e00ba3a09c1b04080b900c00ba,
  0x3a004802e1d1b06040e5740621d02d01383608081c6e80cc3a0621b02e01800385d01a004001b001c01,
  0xee01e013ae8d83020ba808805d1d360c08266022017474d8302098807004eba360c0822c02201706c101,
  0x240170e8d83020cb007805c3a360c082])))) (.fork (.fork (.fork (.tip (readGen [0x3a3ae0d84] 12
  141 [0x9401e013a6c10104a404402e8d8202056808804e9b040405b00f00ba3608080b201e01706c1010068007,
  0x7805d38040418400f009d3608082])) (.tip (readGen [0x383ae8d84] 11 139
  [0x17404202e0e82746c102015c0440275d1b060403f00f00ba7008e9b040803a010809d746c1810048013,
  0x360c080fe0220174e0d830203f008405d1b040407b7005f1d0318d81900c000bce00be3a05e1b02f8180,
  0x209d008405d38040412e01080ba36080823a01f0174e011d3608101e60220174e0d8302041008805d1d,
  0xfc01e017474d83020b3808c05d380474d82040b0008404e9b04041593a05e1b02f0100052403e02e9c02,
  0x10809d3608082]))) (.tip (readGen [0x383a74d84] 15 145
  [0x7805d1d360c0832ee80c470062020005f008805c1b04040653a0621b03101000080004]))) (.fork (.fork (.tip
  (readGen [0x3a3ae0d84] 3 129
  [0xe001e0174e010103a803c02e8d8202043808805c1d040402700f00b83a080801e01e01746c1010028006,
  0x11009d3608081])) (.tip (readGen [0x3a3ae0d84] 14 143
  [0x31020001980380275c1b060406300d009d706c18101840300275c1b060404600e009d746c181007c013,
  0x2e9c1b06040cd012009d746c181030c0300275c1b06040b000c00ba706c18101a5d0188e00c83a0641b,
  0x6e8d8202071807805d38360c081c201e01706c101037c03802e9c1b06040d8740621d0310100033c044,
  0x9005d383a0c08324e00c43606202000c8806005d383a0c082ea740b8360640200072b802d0e81686c0a8,
  0x3a02f1c0160740b03605e04000cb00]))) (.tip (readGen [0x3a70e0e84] 9 137
  [0xf00b83608082300220174e010103e804402e9c020204b008805d38040404201200b874741810054008,
  0x1100b83a6c181060c03c0274d82020b2808805c1b0404136]))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [] 1 127 [0x8805c1b040407800f00b83a080801001e0174741010018003]))
  (.tip (readGen [0x3a3ae0d84] 9 137
  [0x8e024013a6c10104d80380274d820208d007805c1b04040f501100ba3a080815201e01706c1010154008,
  0x220174e0101061dc01886c0c4040018300f009d3608082]))) (.fork (.tip (readGen [0x383a74d84] 15
  145 [0x10809d36080822801e0174741383608101cc01f01706c10102d4003])) (.tip (readGen
  [0x75d3a70e0d86] 13 142
  [0x2e0e9b06040d7011009d36080813a0240174e0e8302034007804eb8360c080c801e013a6c1010070009,
  0x7005c3a3a0c08320740b83605c02000c5807005d38040418600e009d706c18104a8044])))) (.fork (.fork (.tip
  (readGen [0x383ae8d84] 11 139
  [0x360c0810001e0174e0d830203f007c05d1b040407b00e80b83a09d1b04080573a05e1b02f01000110009,
  0x3e0274d82020bf007c05d1d360c082ce01f0174e0101049c04202e8d820208d808805d1d])) (.tip (readGen
  [0xe0e9d74e8d86] 10 138
  [0x2e9c1b060409801100b836080812e022013a6c10100e004402e8e9b060401700e009d706c181004400e,
  0x36062030009c3802f0d8178080026e022013a6c10104440380275d1b06040a800e00ba706c1810268044,
  0x3c02e9c023a6c10205c403c0274d82020ac008805d1d360c082ae0220174e01010519d0188e00c8]))) (.tip
  (readGen [] 17 147 [0xf00ba707418102dc04402e1d1d060406d3a05e1b02f01000098003])))) (.fork
  (.fork (.fork (.tip (readGen [0xe0e82] 17 148 [0xf00ba3a08080da0220170741010098002]))
  (.tip (readGen [0x383ae8d84] 9 137
  [0x74e011d360810306024013a6c101057dd0188e00bc3a0621b0310200049804402e0e82746c1020054004,
  0x2201]))) (.tip (readGen [0x3874e8e84] 11 139
  [0x6040447406238031010000fc04202e8e82706c10200f003a02e1d1b060403a7405f1b03081000048014,
  0x403f008c05d1d360c080bc01f017474d830202e807c05c1b040405800f80ba7074181015c03c02e8e9b,
  0x2e9c0202053008805d1d04e0d8204041007004eba360c08100022013ae8d830203f807805d1d04e0d82,
  0x7805c3a360c082b401e017474d83020a4808405d1d040414801080b836080819402101706c10102b003e,
  0x230170e8d83020b000]))) (.fork (.fork (.tip (readGen [0xe0e82] 16 146
  [0x7474181039dd01786c0bc04000c000f00b8746c18102fdc0178740bc040002501100b83a6c1810084005,
  0x1100b8])) (.tip (readGen [0x75d3a70e0d86] 10 138
  [0x36081013401e0174e011d36081013001e01707410100e004402e1d1d060401701200b83a6c181004400c,
  0x8805c3a3a0c082ae01e013ae0d830209c008804eb8360c0826e02201707413a3608101500240174e011d,
  0x4402e9c1d0604171740621b02f0100059804402e0e82020ac00]))) (.tip (readGen [0x3a3ae0d84] 15
  145 [0x7804e9b04040bb00f00b83608080d4022017474101008c003]))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [] 10 139
  [0x4402e0d82020ab808805c1d040409a01100b836080802e0220174741010044004])) (.tip (readGen
  [0xe8e9d70e0d86] 17 148 [0xe00ba3a080833602201746c10101b404402e9c023a6c1020130003]))) (.fork
  (.tip (readGen [0x3a70e0e84] 11 139
  [0x7474181015c03e02e1d1b060403c01100b83a6c18100e804402e0e9b060403901100b83a6c1810064014,
  0x318e81906c0c6060009b3a05f1b02f8100026404402e9c023a6c102020004202e9c1b060405e00f80b8,
  0xb401f0174e0101052004202e0d820209d008405d38040411b00f00b83a6c181044804202e0e820205338,
  0x7804e9b040416a00f009d3608082d001f0174e011d3608102ce01f017074d83020b0007805c1d360c082,
  0x440274d82020c480])) (.tip (readGen [0x75d3a70e0d86] 17 148
  [0x8805d38040419b00f009d36080818201e013a6c10102dc003])))) (.fork (.fork (.tip (readGen
  [0xe8e82] 10 138
  [0x7805c1b04040aa00f00b83a08081420220174e0e830204d007805d380404089740621b02f01000044006,
  0x3c02e0d82020ab00])) (.tip (readGen [0x3a3ae0d84] 10 137
  [0x3a05e1b02f010000d8e81786c0bc04000353a05e1b02f013a3a080802e740bc3605e02706c1010044016,
  0x3ae0d830204a807805d1b040408a00f009d746c18101f404402e9c023a6c102010c0440275d1b060403b,
  0x54740b83605c02746c10102a003c0275c1b06040a1011009d74e0d840204d008804eb8360c0812e01e01,
  0xf00ba7008e9b040813936064013a6c10104ddc0178740c40400110740621d02f010003ecd819004001,
  0x3201383a08082cce80c43605e02000ac1d0310d818809d1d04041577405e380310e81886c0c40800156,
  0x3a0641b]))) (.tip (readGen [0x3874e8e84] 14 143
  [0x7005d1d04e0d8204042ba02c1c0160740b83605c0400034807805c3a360c080cc022017474101012000f,
  0x310d81780c001c2e80d002000d801100ba7008081ace80bc3a0620200066806805d1d04e0d820405c80,
  0x5d404402e8e9b060413301100ba3a6c18104c404402e0d82020741d02f0d816809c1b04040e3740681d,
  0x4402e1d1b060419600e009d746c181])))) (.fork (.fork (.fork (.tip (readGen [0x3a3ae0d84] 11
  139 [0x201e3a02f1c017c6c0c2060003a3a0611b030810000e5c0184740c236062030001b9b03200800064016,
  0x7c04eb8360c0813201e013ae8d830203f007405d1d04e0d820402b807805d38360c0807e021013ae8d83,
  0x740621b031010003cc03c02e8d8202065008405d1b04040ac00f80b836080814c01f013ae0d830204d80,
  0x7c05d38040415900f809d360808274021013a6c10104b803e0274d8202093b80310e81886c0c80600112,
  0x3e02e8e82020b93802f8d817c08002c0e00b83605c02000ad00])) (.tip (readGen [0xe0e9d74e8d86] 17
  148 [0x1100b836080818201c01706c10102ddd0178e00c43a05e1b02f02000130003]))) (.tip (readGen
  [0xe0e82] 16 146
  [0x2e01000301c01906c0b804000b601200b8747418101ace81786c0bc040002501100b83a6c1810084008,
  0x240174e011d36081032a022017474d830208a807005c1d04040c5740641b]))) (.fork (.fork (.tip
  (readGen [0xe0e9d74e8d86] 3 128
  [0x474d8204075008804eba360c0810e01e0174e010101d803c02e0e9b060400f00f009d746c1810028008,
  0x1e013a6c10103f4e818804001e00220174e0d8302077007805d38])) (.tip (readGen [0x1d70e0d84] 15
  145 [0x70e8e83020cc008805c3a3a0c0832e022017474d8302073007804e9b040406500f009d706c1810080005,
  0x2201]))) (.tip (readGen [0xe8e82] 10 138
  [0x8805d383a0c0813401e01747413836081002e01e0174741010059d0188e00c83a0621b0320200004400b,
  0x706c101056003c02e8e82706c102055c03c02e0e9b060413801100ba7008081ec0220170e8d830205400,
  0x1e0174e0d83020b8807804eb8360c082cc02201])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x75d3a70e0d86] 3 128
  [0x2e9c1d06040ea7405e3802f0e81780c0004ee00c43a0621b0310180003c04402e0e82746c1020028007,
  0x8805c1d04040fd00f009d706c18103c003c02e9c023a6c10203b8044])) (.tip (readGen [0xe0d82] 10
  138 [0x22017474101044404402e0e8202087007804eb8360c0813402201706c1010058004]))) (.fork (.tip
  (readGen [0xe8e82] 9 136
  [0x2c01e0174e01010239c01906c0c8040005501200ba70741810109c0198740c8360620374741010054014,
  0x3605c0300069007805d1d04e0d8204054807005c3a360c0814e01e0170e8d8302052008805d383a0c081,
  0x2e0e9b060411800f00b836080821e01c01747413836081021ae00c83a0621b031018003d5c0178740c4,
  0x3a09c1b040816201100b83608082aa022017074d83020a2807805c1d040412c01100b83a6c181046803c,
  0xf009d706c18105940440275c1b060416400f00ba])) (.tip (readGen [0x3a3ae0d84] 14 143
  [0x80006600c009d706c181018c0340275c1b060406101100ba7008e9b040804a00a009d706c181011801d,
  0x746c18102e80480275d1b06040b9009009d706c18102c00300275d1b060408574062380320e81b06c0d4,
  0x36003c02e0d820206b3a0311c01706c0c406000cf01100ba706c18103340500275d1b06040c3012009d,
  0x386c09806e8d8202071807805d38360c081c201e01706c101037ce81706c0b804000db00e00ba706c181,
  0x1400ba7008e9b040813301200ba3a080822601e01746c10103a1c0190740a8360580300072b802f0e81,
  0x330e8198080032201e017074101063ce81886c0c4040017d7005e1d02f010005dc02802e9c1d0604175,
  0xe80bc700541d02c0d8188100032c0240174e0e83020c938])))) (.fork (.fork (.tip (readGen
  [0xe0e9d74e8d86] 17 148 [0x2201706c1010138001])) (.tip (readGen [0xe0e9d74e8d86] 6 132
  [0x360c081e8024013ae8d8302063007005d380474d8204046007005d3804040317005e1b02f010000b0008,
  0x6c0d0020014e00e009d36080827c01c013ae0d8302080007004eb8]))) (.tip (readGen [0x3874e8e84] 15
  145 [0x3605c0300073007805d3804040ce01200ba3a09c1b04080be01100ba3a080816a0220174741010194006,
  0xf00ba3a6c18104d1d0160e00b8])))) (.fork (.fork (.fork (.tip (readGen [0x383ae8d84] 6 133
  [0x7004e9b040415c012009d36080828201e0174e0101041c003])) (.tip (readGen [0xe0e82] 16 146
  [0xe00b8746c18102fdd0190740c804000b6740643802e0e81786c0bc080002501100b83a6c1810084007,
  0x7805d1d360c0822a01c0170741010315d01706c0b804000c0]))) (.tip (readGen [0xe1d3a3a74d86] 13
  142 [0x360c080d001e017474d8302032007005d1d04e0d8204030008805d1d360c080b801e01706c1010168008,
  0x7805d1d360c08254e00b83a0640200070007805d1d04e0d8204057809005c3a]))) (.fork (.fork (.tip
  (readGen [0x3874e8e84] 18 149 [0x1100b87474181013c001])) (.tip (readGen
  [0x3a3ae0d84] 10 137
  [0x78080006a740c43605e027474101005c04402e8e82706c1020059d0168740b83605e03706c101004401f,
  0x2e9c023a6c10201140440275d1b060403b7405e1d0320d81880c00070e00c43a05e020001b3a0311c01,
  0x3ae0d830204b807804eb8360c0812a022013ae8d8302048008805d1b040408a00f009d746c18101f403c,
  0x56e00bc3a06202000551d02d0d817809d1b04040a800f009d706c18102840340275d3836100813402201,
  0x310d81881000222e00c43a05e0200088007805d383a0c0821c0220174e0d830207b007805d383a0c081,
  0xab009005d380474d82040a33a0321c019008e9b04041387005a1b02f011d36080826ee80bc7005e1d,
  0x310d818809c1d040416674064380320e81786c0c408001583a0621b031013a3a08082aee80bc3606202,
  0x1c0188740b83605e0374e010105c5c01886c0c404e9c02020b81d]))) (.tip (readGen [0x383a74d84] 3
  129 [0x3c02e8d8202078008805d1d040408700f00b83608080200220174741010028004]))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [0x75d3a70e0d86] 13 142
  [0x746c102039004402e0e820206d008805c1d04e8d8204066008804e9b04040b27405e1d02f01000078006,
  0x1e01707410105d805002e0e82])) (.tip (readGen [0xe0e82] 12 140
  [0x6040407405f380308e817c6c0be080003d740623802e8e818c6c0c4080001b00f00b874741810068016,
  0x3605e02000491d02f0d817809d1b040405f00f00ba3a09c1b040805900f00b8746c181011c03c02e1d1d,
  0x4000b1700611d0308d81780c0015c02201747413836081015ae80c47005e1d0310d81881000138e00c4,
  0x3a6c10203f004402e8e82706c102037404402e8e82706c102035004402e8e82706c102032dc01786c0bc,
  0x360c082f601c017474d83020bc007805c3a3a6c2010585d017ce00c23a05f1b02f8200047804402e9c02,
  0x1e0174e011d360810314022017474d83020c2008805d1d]))) (.tip (readGen [0x3a70e0e84] 14 143
  [0x7005e1d0310d81900c0016001c0170e8d8302042b802e0e81886c0c406000617005c1b03201000118009,
  0x360c0832201c017074d83020be809005d380474d82040ba807005c1d746c201038c04802e1d1b06040c3,
  0x8805c1d]))) (.fork (.fork (.tip (readGen [0x383ae8d84] 12 141
  [0x11009d3608082f002101746c101047804402e9c02020313a0310d818808000be02101746c10100f4005])) (.tip
  (readGen [0xe8e9d70e0d86] 8 136
  [0x220174e0101060803c02e9c02020a1807804e9b040412500f00ba700808192024013a6c10100d0005]))) (.tip
  (readGen [0xe1d3a3a74d86] 13 142
  [0x360620200066007805d1d04040b801200b8746c18101a004402e8e9b060406401100ba3a6c181017000d,
  0x3a6c18104a8e81706c0c804000e47405c1b02e0100038003c02e0d820206f007805d38360c081aee80c4,
  0x24013ae8d83020c8007805c1d04e8d82040c5807805d1b040417900f00ba])))) (.fork (.fork (.fork (.tip
  (readGen [0xe0e82] 13 142
  [0x20c05802e8e9b060406874054380340e81506c0b0080006001100ba3a08080b401e0174e010100f800f,
  0x2e8e82706c102033004802e0d8202061007005c1b04040b87405a1d02f0d81700c0015e02401706c101,
  0x20ba00a005d1d04e0d8204072005005d1d04e0d8204070007005d1d04040d901200b87474181035c038,
  0x24013a6c10106380500274d82])) (.tip (readGen [0xe0d82] 7 134
  [0x380310d818808002a2022017474101050803c0275c1b06040f800f00ba3a6c181031c004]))) (.tip
  (readGen [0x3a70e0e84] 17 147 [0x1c01886c0bc04000c1740621d03101000138002]))) (.fork
  (.fork (.tip (readGen [0x383a74d84] 11 139
  [0x401fba02f0e817c6c0be060003c01080ba3a6c18100e804202e8e9b060403901100ba3a6c18100dc010,
  0x2f1c0188080010401e017074d83020403a0310d817808000fc0210170e8d830202f008805d1d04e0d82,
  0x2e8e9b060411200f80ba3a6c18103cc03e02e8e8202056007c05d38360c08136e80c23a0610200048ba,
  0xf80ba36080825c02101746c101049c044])) (.tip (readGen [0x3a3ae0d84] 15 145
  [0x8805c1d040419300f00ba3a08082280280174e0d8302073008805c1b04040ce700621d0310100019c007,
  0x380320e81900800330e00cc3a06602000cb80]))) (.tip (readGen [0x3a3ae0d84] 4 129
  [0x78e00c43a05e1b02f0200022004202e9c023a6c10201dc04402e9c1d06040293605e01707410100a0008,
  0xe80c4020015300e009d746c181052dd01886c0bc04000fe010809d706c18103bdd01])))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x3a70e0e84] 2 127
  [0x1100b83608080ea0220174e010101d00440274d82020069b0310080001c004])) (.tip (readGen
  [0xe8e82] 8 136
  [0x401e01706c101057804802e0d82020a1808805c1d04040f900f00ba7008081a20220174e01010288006,
  0xf00b83608083]))) (.fork (.tip (readGen [0x383a74d84] 14 143
  [0x44dc01906c0c804e8e8202071ba0320d8190080010a02201706c101021004802e8e82706c10201a4006,
  0x8805d1d360c082fa024013a6c101])) (.tip (readGen [0x3a3ae0d84] 10 139
  [0xe201e017474101055c03c0274d820209c009004e9b040413700f00ba3a080802e02201706c1010044006,
  0xf00ba7008082])))) (.fork (.fork (.tip (readGen [0x383ae8d84] 11 139
  [0x2e0e82746c102015dd0188e00bc3a0621b031020001100440275d1b060403f00f809d746c181004800a,
  0x40411b01080ba7008e9b040811200f80ba706c181024403e02e8e9b060407f01100ba706c18101f8042,
  0x21017474d83020b3807c05d1b])) (.tip (readGen [0x3a3ae0d84] 9 137
  [0xca022013a6c101051403c02e9c02020a2008804e9b040411800f00ba7008081a601e01746c101029c006,
  0x1100b83a08082]))) (.tip (readGen [0x383a74d84] 15 145
  [0x8404e9b040411401080ba3a08081d2740c436062020005f008805c1b0404065700621b02f01000080007,
  0xf00ba3a6c181065c03e02e0d820209680])))) (.fork (.fork (.fork (.tip (readGen [0xe0d82] 16
  146 [0x8804eba360c0809a02201706c1010090002])) (.tip (readGen [0x383ae8d84] 8 135
  [0x8805d38360c0811e01e01707413a3608100a8e80bc3a0701b037018000d004802e0e82746c1020050011,
  0x36081020a01e0170e8d830207c809804eba360c081a201e0174e011d360810192022013ae8d830205100,
  0x2d01800495d0178e00c43a0621b0310200049004402e9c1b060411700e009d36080820c01e0174e011d,
  0x240174e011d36081030401c013a6c10105b80380274d82020b6006805d1d360c082a4e80bc3a05c1b]))) (.tip
  (readGen [0xe1d3a3a74d86] 9 136
  [0x78740c4360620400052007805d1d04e0d820404a009005d1d04e0d820402b009004eba706c2010054013,
  0x407d008805d38360c081ea01e0174e0d8302069008804eba360c08152e00bc360620200053ba0311c01,
  0x9005d1d360c0828a0220170e8d83020a2007805d1d360c08230022013ae8d8302086807805d1d04e0d82,
  0x746c10105b403c02e0e82746c10205900440275d1b060416200f00ba3608082aa022017474d83020a380,
  0x8805c3a360c082de01e01]))) (.fork (.fork (.tip (readGen [0x3a70e0e84] 15 145
  [0x7c02201706c10102ec03802e0e8202035008805d38040406501080b836080809601e0174e0101008800b,
  0x66004202e0d8202099007005d383a0c081cc022017074101038804202e0e820206e008805c3a360c081,
  0x1100b83a6c181])) (.tip (readGen [0x75d3a70e0d86] 9 136
  [0x280220174e011d3608100ac026017074d830202a808805d380474d820402100a005c3a3a6c2010054016,
  0x5201e01707413a36081014e01e01707413a3608101480220174e011d36081012c0220174e011d3608101,
  0x74e011d3608101f4024017074d830207a808805d383a0c081a601c017074d8302069008805c3a3a0c081,
  0x3a08082aa01e0174e0e83020a2008804eb8360c0823401e013ae0d830208c007005c3a3a0c0821a01e01,
  0x3a08082dae80c43a05e1b02e01800595d0178e00c43a0621b0310200059003c02e1d1d060416201100b8,
  0x1100b8]))) (.tip (readGen [0xe1d3a3a74d86] 15 146
  [0x8805d1b040419801100b83608081cc02201747410102f8003]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [] 8 135
  [0x2f0e81786c0c8060005400f00b83a08080a602201706c1010145d0188e00bc3a0621b02d0200005000a,
  0x2e0d8202084807805d1d04e0d8204064808805c1d040409300f00b83a6c181023c04402e8e8202046ba,
  0x3c02e8e82706c102050c03c])) (.tip (readGen [0xe0d82] 15 144
  [0x20bd007c05d1d04e0d820406e007c05c1b04040c400f009d706c18102f004802e8e82706c10201a8006,
  0x7c05d383a0c0832801e0170e8e83]))) (.fork (.tip (readGen [0xe0e82] 9 136
  [0x60005600e00b874741810155d0170e00b8040004201100b83a0808030e80b83a05c0270741010054015,
  0x4080a400f00ba36080813ee80bc36062020004b3a0311c0178740c436062040004a3a02e0e81786c0c4,
  0x2e1d1d06040f500f00b87474181034804402e0e9b06040a901100ba3a09c1b04080a701100ba3a09c1b,
  0x2e8e9b060414401100ba70080825801e0170e8d830208d008805c3a360c0823001e013a6c101042803c,
  0xf00ba3a6c18105bc04802e9c023a6c102059403c02e9c023a6c102059003c])) (.tip (readGen
  [0x75d3a70e0d86] 16 146
  [0x2fc03802e9c023a6c10202d803802e0e82746c10201bc03002e0e9b060406b01200b874741810084009,
  0x706c0b80800195012009d706c18104d403002e0e9b06040e700e00ba7008e9b04080c000e009d706c181,
  0x740643802e0e81])))) (.fork (.fork (.tip (readGen [0xe0e82] 9 136
  [0x3a080811c02201706c1010205d01786c0bc040005601100b83a0808030740c436062027074101005400b,
  0x360c082c401e017074d83020869d02f0d817808001f401e01746c101027dd01886c0c4040009400f00ba,
  0x1e017474d83020b7807805c1d])) (.tip (readGen [0x3a3ae0d84] 5 131
  [0x78e00c43a0621b031020005500500275d1b060414c01100ba7008e9b040802d00e009d706c18100a8005,
  0x1d0190e00b83a0641b0320200056dd01]))) (.tip (readGen [0xe8e9d70e0d86] 10 138
  [0x8805d38040411101100ba3a080821c01e013ae8d830204d007804e9b040404301100b8746c1810044005, 0x0]))))
  (.fork (.fork (.fork (.tip (readGen [0x383ae8d84] 8 135
  [0xa201e0174e011d360810192022013ae8d8302051007805d38360c0811ee00c43a0621b032018000d000a,
  0x8805d1d360c082a4e00bc3605e0200092807805d38360c0822e0220170e8d830207c807804eba360c081,
  0x7805d380474d82040af00])) (.tip (readGen [0x383ae8d84] 15 145
  [0x746c181039804402e9c1b06040be00f00ba36080816a0220174e011d3608100ce01e01746c1010194009,
  0x474d82040cc008805d380474d82040cbba0311c0178740c436062040009a008805d1b040412d011009d,
  0x9805d38]))) (.tip (readGen [0xe0e82] 16 146
  [0x2a6c0b002000b601100ba70080816801c01747410101b0e81786c0bc040002501100b83a6c1810084007,
  0x480274d82020cd008805d1d360c082]))) (.fork (.fork (.tip (readGen [0x383a74d84] 2 127
  [0xe818804001da022017474101021804402e8d820203a808805c1b040407400f00b83a6c1810038005])) (.tip
  (readGen [0xe0d82] 13 142
  [0x706c18102bc04802e1d1d060406800f009d746c18101900300275c1b060406000f009d746c181017000a,
  0x64004402e9c1d060418b011009d746c18104a804802e8e9b06040e000f00ba3a09c1b04080d700f009d,
  0x7005c1b02e0100]))) (.tip (readGen [0x3a3ae0d84] 12 141
  [0x20b9b80310e81886c0c8060016101100ba7008e9b040805f01100ba3608080b202201706c1010100006,
  0x22017074101062804402e8e82])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0xe1d3a3a74d86] 5 132 [0x8805d1b040415b01100ba3a080829801e01706c10103b0003])) (.tip
  (readGen [0x75d3a70e0d86] 11 138
  [0x8405d380474d820403d807c04eba706c201017804a02e1d1d3610080ae740be3605f02707410100e800f,
  0x7c04eb8746c2010244e81706c0b804e9c02020401d02f8d817c09d38040407f012009d70e8d840203f00,
  0x8804eb8360c0824e01f0174e011d360810236740c4360620270741010449c01846c0be0474d820204d80,
  0xe00c23a0611b031018005a9d017ce00c23a0611b030820005a0e81846c0c204e9c02020b380]))) (.fork (.tip
  (readGen [0xe8e9d70e0d86] 6 132
  [0x70e8d8302080007805c3a360c081e80220174e0d83020633802f0e81880800118022013a6c10100c4008,
  0x7405e3802f0100057003c02e9c020209f009005d383a0c0827a01e01])) (.tip (readGen
  [0x75d3a70e0d86] 14 144
  [0x4802e0e82020cb009005d380404175011009d360808160022013a6c1010184004])))) (.fork (.fork (.tip
  (readGen [0xe0e9d74e8d86] 16 146
  [0x2fc04802e0d820205e807805c1b04040b47405c380320e81706c0b8080004d01100ba706c1810094007,
  0x700621b031010004d403c0275c1b06040e77005e1b02f0100])) (.tip (readGen [0x383a74d84] 5 131
  [0x2101746c1010535c01786c0c4040014c00f009d36080827601f01706c10100b8004]))) (.tip (readGen
  [0xe1d3a3a74d86] 13 142
  [0x7805c1b04040d901100b83608081aae80c47005e0200066007805d1d040408300f00b8746c18101a0008,
  0x7805d1b0404176700621b0310100038004402e0d820206f00])))) (.fork (.fork (.fork (.tip (readGen
  [0xe0e9d74e8d86] 6 132
  [0x275c1b06040f4014009d746c181031803802e9c023a6c1020231d0188e00bc3a05e1b02f020000b000b,
  0x40814100c009d36080827c02c017474d830209eba02f0e81886c0c8060010700c009d706c1810400038,
  0xe00ba7008e9b040815c74058380340e81b06c0d8080014e01400ba7008e9b])) (.tip (readGen [0xe0e82]
  9 136 [0x2e1d1b060411801100b83a6c18104340440274d82020851d0310d8188080012c01e0170741010060009,
  0x4402e9c023a6c102059403c02e0e9b060416200f00ba70080825801e01746c1010488044]))) (.tip
  (readGen [0x1d70e0d84] 11 139
  [0x3a6c18100fc04402e1d1d060403a00f00b8747418100e403c02e1d1d060401901080ba3a6c1810048014,
  0x7ce00c23a05d1b02f820001fc03e0275d1b060405e011009d746c18101740440275d1b060404401100ba,
  0x3ae8d83020a4808404e9b040411d00f00b8747418103cc03e0275c1b0604091011009d706c1810209d01,
  0x74e010105a804202e9c02020b43a02f9c017c08002ce01f0170e8e83020b0008805c3a3a0c082b402201,
  0xf80ba70080831202101]))) (.fork (.fork (.tip (readGen [0xe8e82] 17 148
  [0x1100b83a080818201e0174741010098002])) (.tip (readGen [0x3a3ae0d84] 8 135
  [0x64808805d38360c0814401e013a6c101027804402e8e82706c102015003802e8e82706c102005000f,
  0xe009d746c181045c03c02e8e8202084807805c1b0404102011009d706c18103e5c0188740c83606603,
  0x2e9c02020b63a02d0e818808002bce00c43a0641b0330180050c0440274d8202090808804e9b0404119,
  0x220174e010105b8044]))) (.tip (readGen [0x3874e8e84] 5 131
  [0x747413836081029801f0174e010103fdc01786c0bc04000ec00f00ba36080811601f01747410100b8005,
  0x2201]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0xe0e82] 13 142
  [0x78740bc04000af01200ba3a6c18101a1d0170740b8040006000f00ba3a08080b401e0174e01010070006,
  0x3802e8e82706c1020381d01])) (.tip (readGen [0xe0e82] 12 140
  [0x3a05e1b02f02000271d0178e00bc3a0621b03102000248e817c6c0c2040001b01100b87474181006800a,
  0x2e8e9b060417b00f00b83a6c18105cc03c02e1d1d3610082c2e00bc3a0611b030818002b9d0178e00c4,
  0xf00ba7008e9b040818501100ba3a6c181061003c]))) (.fork (.tip (readGen [0x3a70e0e84] 12 141
  [0xf009d360808314022017074d83020b0808405d3804040ae01100ba70080812401f0174e0101006c005])) (.tip
  (readGen [0x1d70e0d84] 18 149 [0x4402e9c023a6c102013c001])))) (.fork (.fork (.tip
  (readGen [0xe0e9d74e8d86] 13 142
  [0x2bc03c02e0d820204eba0311c0188740c43606204000323a02f0e817808000b801f01706c101007000a,
  0x474d82040be380310e81906c0c4060012a00e009d746c181038003c0275c1b06040d701100ba706c181,
  0x24017074d83020c5807805d38])) (.tip (readGen [0x3a3ae0d84] 6 133
  [0x4402e9c02020ae008804e9b040414e00f00ba3a080827a01e01706c10103d0004]))) (.tip (readGen
  [0x3a3ae0d84] 15 145
  [0x3201f017074101065004c0274d820205d808805c1b040406a010809d36080809601e017474101008c006,
  0xf00ba7008083])))) (.fork (.fork (.fork (.tip (readGen [0x383a74d84] 11 139
  [0x40003c01080ba3a6c18100e804202e8e9b060403901080ba3a6c18100dc04202e8e82706c102004800d,
  0x40414801080b8360808236021017474d8302089008405c3a360c080bc01f0174741010160e81846c0be,
  0x3e0274d82020b9007805c1d360c082ce01f017474d83020b0007c05c1b])) (.tip (readGen [0xe0d82] 6
  132 [0x40014f00f00ba3a080827ce00c43a0641b031018004f404402e8e9b06040c600f009d706c18100bc005,
  0x1c01786c0bc]))) (.tip (readGen [0xe0e9d74e8d86] 16 146
  [0x7805c1b04040bd740621d03101000134002]))) (.fork (.fork (.tip (readGen [0xe0e82] 12 140
  [0xb6e80be7005f1d02f8d817c100007a0220174e011d36081003a6c0b8020001b00f80b874741810068015,
  0x2e8e82706c10202b5c0188740c4040009c01100ba7008080f801e0170e8d8302031008805c3a360c080,
  0x7074d83020b9807804e9b040416900f00b8746c18104a4e81886c0c404000b1740611b030810002b8044,
  0x36081030a01e017474d83020c0809005d1d360c082fe01e017474d83020bd809005d1d360c082f002201,
  0x7805c1d360c0831801e0174e011d36081031401e0174e011d])) (.tip (readGen [0xe8e9d70e0d86] 13
  142 [0x6040e000d009d746c18102bdd0170740b0360640300034007004eba360c080c001e01746c1010168009,
  0x3a0c083200280174741010619d0190e00b83a0641b032020005f004802e9c023a6c10204a803802e9c1b,
  0xa005d38]))) (.tip (readGen [0x3a3ae0d84] 11 139
  [0x201fba0319c0190740be3605e040001d380310e81880800072740be3605f020001b9b03200800064019,
  0x7008e9b040805e01080ba7008e9b040805d01080ba3608080b00210174741383608100ae01e0174e0d83,
  0x60409900f809d746c181024404402e9c1d060408000e80ba707418101fc0440275d1b060407e00e00ba,
  0x400112700611d030810003cc04202e8d8202065008405c1b04040a6011009d706c181026c0420275c1b,
  0x2e0e82020b5007c05c1d040416801100ba7074181059dd0174e00ba3a0611b03082000581c01786c0bc,
  0x1080b83a080831202101747410105c803e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x3a70e0e84] 3 129
  [0x4402e0d8202078008804e9b040402701100ba70080802001e013a6c101003c004])) (.tip (readGen
  [0xe0e9d74e8d86] 7 134
  [0xba018013a6c1010509d0170e00c83a0641b032020004200500275c1b0604103014009d746c181031c005,
  0x240174e011d3608102]))) (.fork (.tip (readGen [0xe1d3a3a74d86] 4 130
  [0xf00ba3a080829602201706c10103ac03c02e8d82020443802e0080002c004])) (.tip (readGen
  [0xe8e9d70e0d86] 10 138
  [0x9004e9b04040a000f009d746c181026003c02e8d8202044808804e9b040404301100b8746c1810044010,
  0x2e9c023a6c10204dc04402e8d820207b007805d1d04040ab00f00ba7008081540220174e0d830205400,
  0x3606404000b8008805d38040415800f00ba7008082ac024013a6c101051804802e9c023a6c10204e0038,
  0x740b83605c02000b8ba02e1c0190740c8])))) (.fork (.fork (.tip (readGen [0xe0e9d74e8d86] 13
  142 [0x11009d3608081b4022013ae8d8302066008805c1b04040b201100ba70080809202201706c1010070008,
  0xf009d3608082ec0220174e010104c00580275d1b06040e4])) (.tip (readGen [0xe0e9d74e8d86] 10 138
  [0x8805d38040404300e009d36080807001c013a6c10100d803c02e8e9b060401700e009d706c1810044013,
  0xf00b83608081420220174e0d830204d007805d38360c0813001e01746c101024003c02e8d820203e80,
  0x558e81906c0c8040013701100ba36080823801c013a6c10104440380274d820207d808804e9b04040aa,
  0x1100b83a6c181059803c0274d82020ac007805d1d360c082ae022013a6c101]))) (.tip (readGen
  [0xe1d3a3a74d86] 8 136 [0x7805d1d040411701100b83608081a202201746c1010324003])))) (.fork (.fork
  (.fork (.tip (readGen [0x75d3a70e0d86] 4 130
  [0x3a6c10103bc03e02e9c023a6c102010404402e9c0202014ba031008000a003c02e0e82746c102002c007,
  0x8805c1d040415301100b83a08081fc01f01])) (.tip (readGen [0xe0e9d74e8d86] 12 140
  [0x2f0200011c04202e9c1b060403d01100b83a6c181007404202e9c1b060401b00f809d706c181006800f,
  0x7805d38360c0815c01e0174e0d8302049007805c1b040407c700621b03101000189d0188e00bc3a05e1b,
  0x7008e9b040817b7005e1b02f011d3608082c2740bc3605e0200094ba0311c0178740bc3605e040009400,
  0x4802e0e9b060418a00f00ba7008e9b040817f01080ba]))) (.tip (readGen [0xe1d3a3a74d86] 10 138
  [0x36081013402201747413836081013002201746c10100e00440275d1b060401701100ba706c181004400a,
  0x746c18105c003c02e8d82020ac008804eba360c082aee80bc700621d02f0d81781000150022017474138,
  0x3c02e1d1b060417100f00b8]))) (.fork (.fork (.tip (readGen [0x3a3ae0d84] 16 147
  [0x24017074101065403c0274d820209a808805d380404115013009d36080817e01e01746c10101bc005])) (.tip
  (readGen [0x1d70e0d84] 12 141
  [0x3c02e9c02020c5008805d1d040418400f00b83a08082e6022013a6c1010248004]))) (.tip (readGen
  [0xe8e82] 17 148 [0xf00ba7008080da0220174741010098002]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0xe0d82] 11 140 [0x8804e9b040407e01100b83608080ae01e0174741010064003])) (.tip
  (readGen [0x383a74d84] 9 137 [0x7805d1b040411800f009d36080821a02201706c1010108003])))
  (.fork (.tip (readGen [0x3a70e0e84] 11 139
  [0x746c18101f803c02e1d1d060405700f80b83a6c18100e803e02e0e9b060403900f00b83a6c181006400f,
  0x308e81906c0c6060009b3a05f1b02f8100026404202e1d1b060409101100ba7008e9b040807f00f00b8,
  0x7008e9b040816701100b83a6c181058004202e9c020208d807805c1d360c0822401f017074d8302079b8,
  0x7c04e9b040416a00f00ba])) (.tip (readGen [0x3a3ae0d84] 16 147
  [0x8805c1b04040e701100ba3608080de01e0174741010084003])))) (.fork (.fork (.tip (readGen [] 12
  141 [0xf80b83a08080360210174741010068002])) (.tip (readGen [0xe0d82] 11 140
  [0x1f017474101058003e0274d8202048807c05c1d040407f00f00b83608080ae0220174741010064005]))) (.tip
  (readGen [0xe8e82] 14 144
  [0xc20240174e0101036004802e0e8202058007005c1b040406601100b83a08080c20240170741010118007,
  0x7805c1b040419101200ba7008081])))) (.fork (.fork (.fork (.tip (readGen [0x3a3ae0d84] 12 141
  [0x274d8202031008805d380474d820402f807804e9b040405b00f00ba3608080b201e01706c101006800d,
  0x7005e1d031010005840440274d8202094807805c1d04040fc00f00ba3608081ba02201746c10102b403c,
  0x22017074101062804402e0e82020c2808805d380404178])) (.tip (readGen [0xe0e9d74e8d86] 11 140
  [0x3e0274d82020b0007c05c1b040409b01080ba7008080bc021013a6c10100e8004]))) (.tip (readGen
  [0x3a70e0e84] 18 149 [0x700621b02f0100013c001]))) (.fork (.fork (.tip (readGen
  [0x383ae8d84] 5 131
  [0x36080828001c013a6c101022dd0178e00b83605e0300016808805d38040402b01200b8746c18100a8007,
  0x3002e9c023a6c102056c03002e9c1b060414c00e009d])) (.tip (readGen [0x3a3ae0d84] 15 145
  [0x7005d1b040406e01600b83608080d4740b8360640200033807005d1d040402300c009d746c181008000f,
  0x1100ba3608081d20100174e0d8302073007005c1b04040dc00e00b836080819c024013ae8d830205f00,
  0x7805c1d040419400f00b83a080832601c0174e010105e803c0274d8202099009005d1d0404114]))) (.tip
  (readGen [0x383a74d84] 8 135
  [0x4601e01746c101027804402e0d82020499b02e0080023c0440275c1b060405400d009d706c181005000a,
  0x22017074d83020a9007805d1d360c08286740bc3605e020008b807804e9b040410901100ba3a08081])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x75d3a70e0d86] 4 130
  [0x1080ba7008e9b040804101100ba700808052e00c43a0621b031018000a004402e0e82746c102002c006,
  0x4402e0e820207f007c04e9b04040ef])) (.tip (readGen [0x3a3ae0d84] 10 137
  [0x3a0c0821c01e017074101042c03c0275c1b060409700f00ba7008e9b04080453605c01706c1010044009,
  0x4e0e82020b33802f0d817808e9b04041377005c0100088ba0311c0178740bc3605e0400088007805d38,
  0xe81886c0c4]))) (.fork (.tip (readGen [0x383a74d84] 9 137
  [0x11009d36080821a02201706c10103e804402e8e8202053808805c1b040409600f009d706c1810054006,
  0x7805d1b0404145])) (.tip (readGen [0x75d3a70e0d86] 15 144
  [0xce01e0174e011d3608100ca01a013ae0d830202580a005d380474d820401100b004eb8746c2010080016,
  0x2d403c02e9c023a6c10202cc04802e0e82746c10201b805802e0e9b060406a3a0641b02a01383a08080,
  0x360c0819c014013ae1d1b08040be00e00ba7008e9b04080bc00c009d706c18102ec04802e9c023a6c102,
  0xf009d706c18104c803002e1d1d060411400e00b83a09d1b04080e901c00ba7074d8402073009005c1d,
  0x6009c1d04041977405e380310e81886c0c40800194700621d0310d81700c00326022013ae9c1b0804134,
  0xe81606c0b004e0e82020cc1d02c0d81])))) (.fork (.fork (.tip (readGen [0x3a70e0e84] 19 151
  [])) (.tip (readGen [0xe0d82] 7 134
  [0x1100ba3a080828402201747410104fc03c0274d8202090007804eb8360c081f0022013a6c10103dc007,
  0x1c0190740c43605e03000a8807805c1d0404150]))) (.tip (readGen [0x3a3ae0d84] 15 145
  [0x9005d1b040406e00c00b83608080d4740c83605c0200033809005d1d0404023014009d746c181008000c,
  0xf00ba3608081d20300174e0d8302073008805c1b04040dc01200b836080819c01c013ae8d830205f00,
  0x4402e0e82020c9807005d1d0404114])))) (.fork (.fork (.fork (.tip (readGen [0xe0e82] 7 134
  [0x3a05c010007c007805c1b04040f701100ba3a08081a001a01747413836081018e01e01746c10100c800b,
  0x57404402e0e9b0604151011009d3608082a002201706c101048004402e9c0202086007805d1d0404101,
  0xf00ba3a6c181])) (.tip (readGen [0xe0e9d74e8d86] 13 142
  [0x360c081c0022013ae8d8302066009005d380474d82040341d0310d818808000c801f01706c101007000c,
  0x3a6c10205f00440274d82020bb007805d3804041303a05c1b02e010004a803e02e0d820208f807004eba,
  0x8805c1d360c0831601e013a6c101060004402e9c02]))) (.tip (readGen [0xe0e82] 14 144
  [0xc2024017474101036004802e0d8202061807005c1b04040b901100ba70080816001c01706c1010214008,
  0x480274d82020c9006004e9b040417501200ba3a08081]))) (.fork (.fork (.tip (readGen
  [0xe1d3a3a74d86] 17 148 [0x8805c1b040406d00f00ba3a6c1810130002])) (.tip (readGen
  [0xe8e9d70e0d86] 10 138
  [0x1100ba3a080815601e013a6c101028003c0275d1b060409a00f009d3608080860220174e010100d800a,
  0x8808002e2e80cc7005e1d0310d817810002e00220174e0101056004402e9c0202088808805d3804040fb,
  0x380310d81]))) (.tip (readGen [0x3a70e0e84] 5 131
  [0x3a08081fe01e0174e010100b804402e9c1b060402d00f00b8360808056e00bc3a05e1b02e018000a8008,
  0x2201706c101053404802e1d1b060414c01200ba7008e9b040813c00f00b8]))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [0x383a74d84] 15 145
  [0x2201747410101b80440274d8202011808805c1b04040223a0621b02f01000080004])) (.tip (readGen
  [0x3a70e0e84] 14 143
  [0xc6e00b83a0681b0360180018403802e9c1b060404a01200ba700808090e80b8700581d02a01800118018,
  0x70e8d8302042807005d38040408401400ba707418101a405002e0e9b0604066740581d02c0d81400c000,
  0x746c201038c04802e0e820206f806005c1d360c081b60240174e0e8302066b802c0d81a0080016001001,
  0xea0240174e0d8302099807005d38360c082620100174e011d36081022c008017074d8302072807005c1d,
  0x7008e9b040819201200b83a6c18106440380274d82020c7807005c1d360c082ee0240174e011d3608102,
  0x6002e0e9b060419601400ba]))) (.tip (readGen [0x383ae8d84] 10 137
  [0xe00ba7008e9b040803600f00ba7008e9b040803501100ba7074d840200b807004eb8746c2010044021,
  0xfa01e01746c10101e9d01886c0c4040004574062380310e81886c0c4080004301200ba7008e9b0408038,
  0x33013a3608081346c0c802e8d820204c009005c3a360c0812e022013ae8d8302044807805d38360c080,
  0x4055007804eba706c20102a00480275d1b06040a500f00b8746c1810285d01786c0bc04000a03a0661b,
  0x474d8204088008805d1d360c0821c01e0174e011d3608101f601a013ae8d830207b009005d380474d82,
  0x800139700621d02e0d81780dd3804041383a0641b032013a70080826e0220174e0d830208e008805d38,
  0x59803402e9c023a6c102056004802e9c023a6c1020558e81706c0b80400146740623802f0e81886c0c4,
  0x1200ba3a6c1810621d0188e00b836066033a6c10105c5d01606c0b00474d82020b8008805c3a3a6c201]))) (.fork
  (.fork (.tip (readGen [0x383ae8d84] 13 143
  [0x4402e8d8202057807004e9b040406801100ba7008080c802401746c1010180004])) (.tip (readGen
  [0xe8e9d70e0d86] 10 138
  [0x5c004402e9c023a6c10204e003c02e9c023a6c10204dc03c0275d1b060409a00f00b8746c1810044006,
  0x700621d02f010005c5d0188e00bc3a0621b0310200]))) (.tip (readGen [0xe8e82] 15 144
  [0x707418102f003802e0e9b06040bb7006c1d032010001a803802e9c1d060406500f00b83a6c181012c00a,
  0x3001e017074d8302099380320d819009d3804040e67005c1b03201000389d0188e00bc04000dc00c00ba,
  0x740641b03201383608083])))) (.fork (.fork (.fork (.tip (readGen [0x3874e8e84] 12 141
  [0xf80ba3a080815c01f017474101024804602e8e9b060405f01080ba7008080800210174e01010068005])) (.tip
  (readGen [0x3a3ae0d84] 8 135
  [0x360808242022013ae8d830208bb802f0e81706c0bc06000c900f00ba360808146022013a6c1010278008,
  0x220174e010105b004402e0e82020b1ba02f1c01706c0bc0600143011009d]))) (.tip (readGen
  [0xe0e9d74e8d86] 17 148 [0x8805c1b04040c17405e1d02f01000130002]))) (.fork (.fork (.tip
  (readGen [0x1d70e0d84] 12 141
  [0x7805c3a3a0c082c201f013a6c10102b803c0274d8202049009004eba360c080be021013a6c101006c006,
  0x3c02e9c02020c500])) (.tip (readGen [0xe8e9d70e0d86] 13 142
  [0x2e9c1b06040e401100ba7008081b401c013ae8d8302057806004eba360c080c001e013a6c101012400a,
  0x1100ba3a080831c024017474101061803c02e9c02020c01d0310d818808002f802201747410105d0048]))) (.tip
  (readGen [0xe8e82] 6 132
  [0x34020003d003802e1d1b06040c601200ba706c181023003802e9c1d060402f01100b83a6c18100b000a,
  0x9c02401706c10104f804802e8e82706c10204f5d0190e00c83a0641b03202000401d0190e00d03a0641b,
  0x7005d1d04e0d82040a7806005c1d360c082]))))))))))

/-- The kept slots of step 30. -/
noncomputable def step30Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 0 1 [])) (.tip (readKept 637 1 []))) (.fork (.tip (readKept 335 1 [])) (.tip (readKept
  973 1 [0x2081787410102e8001])))) (.fork (.fork (.tip (readKept 156 1 [])) (.tip (readKept 848 1
  []))) (.tip (readKept 490 1 [0x4102f0d8202078808205e1b04040af01140bc746c1810244003])))) (.fork
  (.fork (.fork (.tip (readKept 80 1 [0x2081786c101001c001])) (.tip (readKept 738 1 []))) (.tip
  (readKept 392 1 [0x7e05d1b04040f701040800384002]))) (.fork (.fork (.tip (readKept 245 1
  [0x2081786c1010130001])) (.tip (readKept 909 1
  [0x4001f8100080807e04e9b04040de010409d3608081a601f813a6c101028803e020009d00f00800264007,
  0x8204002]))) (.tip (readKept 573 1 [0x208178e810100a0001]))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 34 1 [0x2081786c101007c001])) (.tip (readKept 697 2
  [0x8205e3a040407701100bc7408080e201f8178e81010184003]))) (.tip (readKept 361 1
  [0x10409d36080820a01f813a6c10103d404102e8d8202073008204e9b04040820104080012c005]))) (.fork (.fork
  (.tip (readKept 209 1
  [0x2000f601040ba3608081cc01f013a6c101036804102e8d820206b007e04e9b04040c50104080012c006, 0x42]))
  (.tip (readKept 878 1
  [0x8404ebc360c0825401f017874101043803e02f0e8202084808205e1d04040ff01040bc74741810260005, 0x0])))
  (.tip (readKept 529 1
  [0x8205e1b040410800f80bc746c18103e003f02f0d8202075807e05e3a360c0818801f01786c1010264005, 0x0]))))
  (.fork (.fork (.fork (.tip (readKept 110 1 [])) (.tip (readKept 788 1
  [0x2e8d820206c007e04e9b04040c80104080030804102000bf010409d36080812601f813a6c10101a4006, 0x41])))
  (.tip (readKept 423 1
  [0x8205e1b040406a01040bc3608080c601f8178e8d8302030007e05e1b040405a01040bc3a6c18100dc005, 0x0])))
  (.fork (.fork (.tip (readKept 288 1
  [0x7c6c0be040009501080ba3a6c18102200410274d8202042807a05d1d360c080b001f81746c101012c014,
  0x4040df010c0ba3a6c1810369d0178740c436062030006b008405d1d360c0818a02101746c101028ce81,
  0x360c081eae80c13a05f8200079808205d1b04040f23a05f9b02fc100039803f0274d8202071807e05d1b,
  0x3a6c181045c04102e8e8202086807e05d1b040410b01080ba3a6c181041403e02e8d820207b007a05d1d, 0xf80ba]))
  (.tip (readKept 936 1 [0xfc080032003f02000a500fc08001a4003]))) (.tip (readKept 601 1
  [0x1040800118001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 16 1 [])) (.tip
  (readKept 673 1
  [0x2000c2010809d36080814a020813a6c101024c03f0274d820203d807e04000d001f81746c10100d000a,
  0x7e040023a01f810008c007e040020801f813a6c1010320041]))) (.fork (.tip (readKept 352 1 [])) (.tip
  (readKept 994 1 [])))) (.fork (.fork (.tip (readKept 180 1 [0x2081786c1010004001])) (.tip
  (readKept 868 1 [0xfc0bc3a080814a01f81787410101a4002]))) (.tip (readKept 510 1 [])))) (.fork
  (.fork (.fork (.tip (readKept 94 1
  [0xf00ba3608080b6021013a6c101014803f020003a010809d360808042021013a6c101006c005])) (.tip (readKept
  766 1 [0x1040800230001]))) (.tip (readKept 411 1 [0xf80bc3608081cc02101786c1010358002]))) (.fork
  (.fork (.tip (readKept 270 1 [0x8205e1b040402500fc0bc3a6c1810048002])) (.tip (readKept 921 1 [])))
  (.tip (readKept 589 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 46 1
  [0x8205e1b04040ed01040bc3608081a402081786c101015c003])) (.tip (readKept 720 1
  [0x7474d8302058ba0304d818208000be020813a6c101016403f02e8e9b060405701040ba3a6c181004400b,
  0x8205d1b040412300fc0ba36080822802081746c101035004102e8e9b06040d2010409d36080819c01f81,
  0xe80c236061020009280]))) (.tip (readKept 375 1
  [0x4102f1d0202092808205e3a04040d700fc0bc7408081800208178e8101017c004]))) (.fork (.fork (.tip
  (readKept 224 1
  [0x22022013a6c101023804202e8d8202043007c05d1b0404081010809d3608080d602101746c10100c400a,
  0x8404e9b04040f1010409d3608081aa023013a6c10102bc0420274d8202056008804eba360c081])) (.tip (readKept
  894 1 [0x1f8178e810103dc001]))) (.tip (readKept 559 1 [0xf80bc36080809202081786c1010080002]))))
  (.fork (.fork (.fork (.tip (readKept 142 1 [0x1f01786c1010290001])) (.tip (readKept 820 1
  [0x7e04e9b040402801040800088002]))) (.tip (readKept 453 1 [0x2081786c10100d4001]))) (.fork (.fork
  (.tip (readKept 318 1 [0xfc0800100001])) (.tip (readKept 951 1
  [0x2f0e820207d008805e1d04040f000f80bc747418103bc0420275e1b06040c100fc0bc7474181026000d,
  0x2f0e8202087008405e1d040410c00f80bc3a080821202081787410103fc04202f0e82746c10203f803c,
  0x7c05e1d040412101080bc3a080822c01f017874101044c03e]))) (.tip (readKept 614 1 []))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 8 1 [])) (.tip (readKept 663 1
  [0xfc09d36080802e01f81746c1010020002]))) (.fork (.tip (readKept 346 1
  [0x8205e1b04040f301040bc3608081cc01f01786c1010358003])) (.tip (readKept 981 1
  [0x7e040013602081746c101025c002])))) (.fork (.fork (.tip (readKept 167 1 [])) (.tip (readKept 858
  1 [0x10408003d4001]))) (.tip (readKept 501 1 [0x1f8178e810101a4001])))) (.fork (.fork (.fork (.tip
  (readKept 88 1 [])) (.tip (readKept 752 1 []))) (.tip (readKept 401 1
  [0x4102e8d820207f007e04001f401f813a6c1010304003]))) (.fork (.fork (.tip (readKept 259 1
  [0x1040800008001])) (.tip (readKept 917 1 []))) (.tip (readKept 582 1 []))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 40 1 [])) (.tip (readKept 705 1
  [0x3bc04402e8d820207400840400194020817474d830204c007805d1d360c08108021013a6c101019400d,
  0x2087008404e9b040410901080ba360808204020813a6c10103fc03e0275d1b06040fe01080ba3a6c181,
  0x7405f1d02f8d81780c0025402101746c10104880420274d82]))) (.tip (readKept 367 2
  [0xfc0ba36080825602101746c101041c03f02e8d8202061808805d1d360c081340210174741010144005]))) (.fork
  (.fork (.tip (readKept 219 1 [])) (.tip (readKept 888 1
  [0x7e05e3a04040fd01040bc7408081980208178e810102c8003]))) (.tip (readKept 549 1
  [0x2081786c10100dc001])))) (.fork (.fork (.fork (.tip (readKept 120 2
  [0x2e8d820207f007c04001f40210100078007805d1d04040ef011009d36080818201e017474101026000c,
  0x42020012800f8080048403d020011300fc0800444042020010e01100800424044])) (.tip (readKept 810 2
  [0x108080012804102e8e8202021007c040006401f013a6c1010040004]))) (.tip (readKept 429 2
  [0x8205e1b040402300fc0bc36080802e01f81786c1010018003]))) (.fork (.fork (.tip (readKept 299 1
  [0xfc0bc3a080813001f8178741010210002])) (.tip (readKept 946 2
  [0x84740c204000ba010409d746c181028803e02e8e820204d807c05d1d360c0812e01e013a6c101019c009,
  0x8405d1d360c081f001f81747410103880430275d1b06040de00fc09d746c181034dd01]))) (.tip (readKept 608 1
  [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 26 1
  [0x1040bc3a0808252020817874101000c002])) (.tip (readKept 685 1 []))) (.tip (readKept 357 2
  [0x275d1b06040fe010809d3608081e0022017474d8302077808405d1b04040e801140ba3a6c181026000d,
  0x2c020813a6c101044c0420274d8202087008204e9b040410c00f809d360808212020813a6c10103fc03c,
  0x740c2360610200095008405d1b0404122010409d3608082]))) (.fork (.fork (.tip (readKept 197 1 []))
  (.tip (readKept 874 1 []))) (.tip (readKept 515 1
  [0x404087010408001d804102e8e8202039007c05d1d040406c00f80ba3a08080ce021017474101011c012,
  0x3a6c181028803e02e8d820204e808405d1b040409b00f80ba360808132e80ba3605f020004b807805d1d,
  0x201f817474d830206f008205d1d360c081a6e80c13a05f9b03081800311d01846c0be04000b800fc0ba,
  0x3f02e8d8202090008205d1d040411a00fc0ba3608082])))) (.fork (.fork (.fork (.tip (readKept 104 1
  [])) (.tip (readKept 781 1 []))) (.tip (readKept 417 1 [0xf80bc3608081ac02101786c1010254002])))
  (.fork (.fork (.tip (readKept 279 1 [0xfc08004a4001])) (.tip (readKept 928 1 []))) (.tip (readKept
  593 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 60 1
  [0x1040bc36080825601f81786c101030c002])) (.tip (readKept 729 2
  [0x7e05e3a040412b01080bc74080823c0208178e8101030c03e02f1d023a6c1020268004]))) (.tip (readKept 382
  1 [0x82040020c020817474101036004102000a800fc0ba3608080f601f81746c10101a4005]))) (.fork (.fork
  (.tip (readKept 230 1 [0xfc08002b4001])) (.tip (readKept 902 1 []))) (.tip (readKept 567 1
  [0x7e040006c0208174741010080002])))) (.fork (.fork (.fork (.tip (readKept 149 1
  [0x7c04000b60210174741010030002])) (.tip (readKept 832 1 [0x4102000d201040800334002]))) (.tip
  (readKept 465 2
  [0x3a6c181018003f02f0d820202b008205d1d04f0d820402a807e05e1b040404800f80bc3a6c18100d4005,
  0xfc0bc]))) (.fork (.fork (.tip (readKept 329 1 [0x1080bc74080809e0208178e8101006c002])) (.tip
  (readKept 961 1
  [0x7401e01746c10102e003e0274d82020510084040013a01c010004d8088040013202301746c101025c010,
  0x1001f8100075808404001c4021813a6c10103780410274d8202069807c05d1b04040c400f80ba3a08081,
  0x1f8100090007c040023e0208100088008204002]))) (.tip (readKept 624 1
  [0x3f0274d8202021007c04e9b040403000fc0800064003])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 4 1 [])) (.tip (readKept 650 1
  [0x2081747410103b404102e8e82020690082040015c020817474101015c004]))) (.fork (.tip (readKept 340 1
  [0x4040ed00fc09d3608081a402081746c101032c04102e8d8202060007e040017801f813a6c101015c007,
  0x3f02e8d820208e007e04e9b])) (.tip (readKept 977 1
  [0x4202f0e8202077008205e1d04040e400fc0bc3a08081aa01f0178741010130004])))) (.fork (.fork (.tip
  (readKept 163 2
  [0x2f0d820208d008205e3a360c081bc0208178e8d8302069808205e3a360c0814401e01786c101011c005, 0x3e]))
  (.tip (readKept 853 1 [0x8205e3a04040c801040bc7408080f60208178e810101a4003]))) (.tip (readKept 497
  1 [0x2081786c10100ac001])))) (.fork (.fork (.fork (.tip (readKept 84 1 [0x1f81786c1010014001]))
  (.tip (readKept 743 1
  [0x82040023a020813a6c10103200410274d820203d808204e9b0404069010408001a0005]))) (.tip (readKept 398
  1 [0x4102000ed010408002c4041020005700fc0800044004]))) (.fork (.fork (.tip (readKept 249 1
  [0x2081786c1010054001])) (.tip (readKept 914 2
  [0x6e807e04e9b04040c300f00ba36080816601e013a6c10102b40420274d82020521b02f0080026800a,
  0x21813a6c10104ac0420274d8202083808805d1b040410000f80ba3608081e802101]))) (.tip (readKept 580 1
  []))))) (.fork (.fork (.fork (.fork (.tip (readKept 38 1 [])) (.tip (readKept 701 1
  [0x208178e810101bc001]))) (.tip (readKept 364 1 [0x2101786c10104a8001]))) (.fork (.fork (.tip
  (readKept 215 1 [])) (.tip (readKept 885 1
  [0x4040947405f1b02f810001edd0182740bc3605d8300034808204e9b040404e010809d746c18100d0010,
  0x3a08081f2020813ae8d830206c007c04e9b04040c200f80ba3a080817a740bd3605e8200052808605d1d,
  0x36080823a020810008c808204e9b040411801080ba36080820c020813a6c101041004102000fc00fc0ba,
  0xf809d]))) (.tip (readKept 536 1 [0x4102f0d8202057807e05e3a360c0812202081786c10101ac003]))))
  (.fork (.fork (.fork (.tip (readKept 114 1 [])) (.tip (readKept 793 1 []))) (.tip (readKept 427 1
  []))) (.fork (.fork (.tip (readKept 292 1
  [0x1040ba3a08081fc01f81746c101030403f02000b7010409d360808130020813a6c1010210005])) (.tip (readKept
  943 1 [0x1040bc3a08081b401f8178741010160002]))) (.tip (readKept 606 1 [])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 20 1 [0x2081000208082040008001f817474101007c003])) (.tip
  (readKept 680 1
  [0x20012300fc080035003f0274d8202069008204e9b04040b100fc0ba3608080be01f813a6c1010044007,
  0x1f81746c101049403f]))) (.tip (readKept 354 1 [0x1f81786c1010360001]))) (.fork (.fork (.tip
  (readKept 193 1 [])) (.tip (readKept 871 2
  [0x260208100086007c040021201f01746c10103f804202000f001080ba3a08081de0210174741010260009,
  0x10809d360808254020810008b008204002]))) (.tip (readKept 513 2
  [0x6000910104080023404202e8e8202043007c05d1d040408101080ba3608080d602101747410100c4009,
  0xf80ba3a080817c02101746c10102bc04202e8d82020563a0310e81846c0c2])))) (.fork (.fork (.fork (.tip
  (readKept 100 1 [])) (.tip (readKept 773 2 [0x1f8178e81010108001]))) (.tip (readKept 414 1
  [0x1f013a6c10102e804102e8d8202051007c05d1d040409700f8080021c042020007f00f8080019c006]))) (.fork
  (.fork (.tip (readKept 275 1 [0x208178e810100f4001])) (.tip (readKept 924 1
  [0x7e04001e201f810006a807a040015e01f8100056007e05d1b040409100f40800238006]))) (.tip (readKept 591
  1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 56 1 [0x2101786c1010368001])) (.tip
  (readKept 723 1
  [0x30403f02000bb01080ba36080816e020817474d830204c007c05d1d360c08108021013a6c1010194015,
  0x1100ba3a6c18103bc04202e8d8202074007c04e9b04040d900f80ba360808192e80be3a05e1b02f8180,
  0x44c0410274d8202088808404e9b040410e010409d3608081fe01f013ae8d830207f007804e9b04040f0,
  0x7c6c0bc060012a00f809d360808250021013a6c101048403e0274d820208b007c040022a021813a6c101,
  0x3a0308e81]))) (.tip (readKept 379 1 []))) (.fork (.fork (.tip (readKept 228 1 [])) (.tip
  (readKept 899 1
  [0x4040f3010409d3608081cc01f017474101036803e0274d820206b007e05d1d04040c500fc0800214008,
  0x1f817474101041404102e8e820207a808204e9b]))) (.tip (readKept 563 1
  [0x82040003c01f813a6c1010048002])))) (.fork (.fork (.fork (.tip (readKept 146 1
  [0xfc0bc36080820a02081786c1010208002])) (.tip (readKept 823 1 [0xfc0800084001]))) (.tip (readKept
  457 2 [0x5b009005d1d04040b300f809d360808142021017474d830204d008404000c80208174741010144009,
  0x3a02e8e8202080007c05d1d04040f401080ba3a08081b802081]))) (.fork (.fork (.tip (readKept 325 2
  [0x39404202e8e8202064807e040018c021017474d8302060807c05d1d04040b7010809d746c1810210010,
  0x740621d02f8d81840c001fc01f01746c10103e803e0275d1b06040ef01100ba3a08081d001f817474101,
  0x104080049004102e8d820208b007a05d1b040411301100ba36080821201f8100081808405d1d0404102])) (.tip
  (readKept 955 1 [0x1f8178741010268001]))) (.tip (readKept 617 1
  [0x8204001d80208100066007e040013c01f810003d007e04000f201f813a6c10101bc006]))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 12 1 [])) (.tip (readKept 665 2
  [0x4040e401040ba3a08081aa0220174741010130042020003c010809d3608080760210174741010098007,
  0x3e02e8e8202077007e05d1d]))) (.fork (.tip (readKept 350 1 [])) (.tip (readKept 992 1 []))))
  (.fork (.fork (.tip (readKept 170 1
  [0x41020006300f80ba3608080c0021013a6c10100dc042020001401080800028005])) (.tip (readKept 864 1
  [0x8405e1d04040fd00fc0bc3a080819802081787410101e8003]))) (.tip (readKept 506 1
  [0x1040bc36080820001f81786c10103d003f02f0d820206e007e05e3a360c0813401f81786c1010140005])))) (.fork
  (.fork (.fork (.tip (readKept 91 1
  [0x208174741010148041020002f00fc09d36080805a0208174741010084004])) (.tip (readKept 760 1 [])))
  (.tip (readKept 406 1
  [0x2000ea00fc08003a404202e8d820206d007c05d1d04040d601080ba3a080812a01f01746c1010220006, 0x3f])))
  (.fork (.fork (.tip (readKept 265 1 [])) (.tip (readKept 919 1 []))) (.tip (readKept 584 1 [])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 42 1 [])) (.tip (readKept 717 1
  [0x1f81786c101003c001]))) (.tip (readKept 370 1
  [0x1e804102e8d820203c007a05d1d360c080dc020810002e008604eba360c0805601f81746c101003c00d,
  0x3b004102000d100fc09d36080819801f813a6c10102c803f02000a700fc0ba36080811e01f813a6c101,
  0x10409d3608081fa020813a6c101]))) (.fork (.fork (.tip (readKept 222 1
  [0x1040ba3a08081f0020813a6c10102e8041020008700fc08001fc004])) (.tip (readKept 892 1 []))) (.tip
  (readKept 555 1 [0x3e02e8e8202030008205d1b040405500f808000a8003])))) (.fork (.fork (.fork (.tip
  (readKept 140 1 [])) (.tip (readKept 815 1 [0xfc0800150001]))) (.tip (readKept 443 1
  [0x2081786c10100b8001]))) (.fork (.fork (.tip (readKept 310 1
  [0x2101747413c36081017002081786c10101c8002])) (.tip (readKept 949 1 []))) (.tip (readKept 612 1
  [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 30 1 [0x1f8178741010048001])) (.tip
  (readKept 688 1
  [0xe009d36080813201f013ae8d830204b807005d1b040408701080ba3608080e402201746c101011c011,
  0x7474d830205d008804eba360c08170e80c13a05e9b02f0180028803c0274d820204e808804e9b040409b,
  0x274d8202088007c04e9b040410800f809d360808202e80c13a060820006f3a02fce817e08001a601e01,
  0x11009d36080823e02101746c1010468042]))) (.tip (readKept 359 2
  [0x21013a6c10103bc03e02000e801040800394003]))) (.fork (.fork (.tip (readKept 202 1
  [0x2000ea00fc08003a403f02e8d820206d008405d1d04040d601080ba3a080812a01e01746c101022000a,
  0xfc080043403f020010a01040ba36080820a01f01746c10103d403f])) (.tip (readKept 876 1 []))) (.tip
  (readKept 522 1 [0x7e05e1b04040ee01040bc3608081aa02201786c1010130003])))) (.fork (.fork (.fork
  (.tip (readKept 106 1 [0x2081786c1010040001])) (.tip (readKept 784 1
  [0x20810008e008204e9b04040f700fc080032c003]))) (.tip (readKept 421 1 []))) (.fork (.fork (.tip
  (readKept 285 1
  [0x2f0d8202091807e05e1b040411400fc0bc3a6c18103b403f02f0e9b06040d200fc0bc3a6c181015c006,
  0x1040bc746c1810494041])) (.tip (readKept 933 1 [0xf80bc7408081b40210178e81010220002]))) (.tip
  (readKept 598 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 64 1 [])) (.tip (readKept 733
  1 [0x3f02e8d820205f008205d1b04040b90104080010c003]))) (.tip (readKept 389 1
  [0x1200ba3a09e1b04080ef00d80bc3a6c181030404b02e8e82786c102026004202e8e82786c102021000d,
  0x44c03a02f0d8202084807c05e1b04040ff00e80bc746c18103f804402f0d820207d007805e1b04040f0,
  0x3e02f0d8202094008405e1b040412100fc0bc36080822c02301786c101]))) (.fork (.fork (.tip (readKept 241
  1 [])) (.tip (readKept 904 1 []))) (.tip (readKept 569 1
  [0x20005300f809d3608080a4020810001d007c05d1b040402d00f809d36080804201f013a6c101006c006, 0x3f]))))
  (.fork (.fork (.fork (.tip (readKept 152 1 [0x1f8178e8101017c001])) (.tip (readKept 838 1
  [0x3a0c081de0210178e8101036404a02f1d023a6c102030403802e9e1d060409800f80ba7874181021000d,
  0x78e8101044c03f02f1d0202088809005e3a040410901180ba786c18103f804402f1d0202078007005d3c,
  0x4202f1d0202094007c05e3a040412101040bc74080822c01d81]))) (.tip (readKept 480 1
  [0xfc0ba36080820a02081746c10103d404102e8e8202073007e05d1b04040da00fc080027c005]))) (.fork (.fork
  (.tip (readKept 333 1 [])) (.tip (readKept 965 1
  [0x3af0d8302051008405e1d040409d00f80bc3a0808136022017874101026404402f0e82746c102025c00d,
  0x4040eb00fc0bc3a08081c4020813af0d830206f007e04ebc360c081a601f01787413a36081017001e81,
  0xfc0bc3a0808240021017874101047c04102f0e8202088007e05e1d]))) (.tip (readKept 633 1
  [0x1f81787410104b004102f0e820205e808205e1d040409401040bc3a08080f801f8178741010038005])))))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 2 1 [])) (.tip (readKept
  642 1 [0xfc0bc3a08081da01f8178741010348002]))) (.fork (.tip (readKept 336 1
  [0x746c10102a9d01826c0c1040006600fc0ba3a6c181017c0420275d1b060405700fc09d746c1810044015,
  0x3ae8d8302069007e05d1b04040ce00fc09d746c18103340410275d1b06040b101040ba36080815c01f81,
  0x3606101746c10103dc0410275d1b06040ed00fc080036c03f02e8e9b06040d700fc0ba3a08081a801f81,
  0x4e01f017474d8302092807e05d1d040412301040ba3a6c181047004102e8e820208a007c05d1b040410f,
  0x1040ba3608082])) (.tip (readKept 975 1
  [0x7c05e1d04040f100fc0bc3a08081aa01f01787410102bc03e02f0e82746c1020244004])))) (.fork (.fork (.tip
  (readKept 158 2 [0x8205e1b04040de00fc0bc3608081a602081786c1010288003])) (.tip (readKept 850 1
  [0x10408003f404102000cc00fc080027803f0274d8202037807e04000da01f81746c10100ac006]))) (.tip
  (readKept 495 1 [0xf80bc3608080e801f81786c1010074002])))) (.fork (.fork (.fork (.tip (readKept 82
  1 [0x2081786c1010180001])) (.tip (readKept 739 1
  [0x4102e8d8202030008204000b401f81746c10100d4003]))) (.tip (readKept 397 1
  [0x8204001f2020813a6c101036004102000bd00f80800250004]))) (.fork (.fork (.tip (readKept 247 1
  [0x2081786c1010060001])) (.tip (readKept 912 1
  [0x208178e8101045c03f02f1d0202082808405e3a04040f501040bc7408081b40208178e81010160005]))) (.tip
  (readKept 575 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 36 1 [])) (.tip (readKept 699
  1 []))) (.tip (readKept 362 1 []))) (.fork (.fork (.tip (readKept 212 1
  [0x3f020010700fc0800114002])) (.tip (readKept 883 1 []))) (.tip (readKept 534 1
  [0x2081786c101025c001])))) (.fork (.fork (.fork (.tip (readKept 112 2
  [0x1040bc7408080ee0210178e810101c4002])) (.tip (readKept 791 1
  [0x2f0e9b06040ef01080bc3608081d001f0178e8d8302060808405e1d360c0813002101786c1010224008,
  0x1080bc36080824402101786c101040803e02e8e82786c10203f8042]))) (.tip (readKept 425 1
  [0x2101747413c36081012202101786c10100c4002]))) (.fork (.fork (.tip (readKept 289 1
  [0x2f0d820206f807c05e1d360c081b40208178e8d830206b008205e1b04040a600fc0bc3a6c181016000c,
  0x7874d8302082807605e1d360c081ea01f8178e8d8302079807e05e1b04040f201040bc746c1810398041,
  0x3f02f0e9b060411701040bc36080821602181])) (.tip (readKept 941 1
  [0xf80bc7408081b401f8178e81010314002]))) (.tip (readKept 603 1
  [0x8205d1b0404049010408000f8002])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 18 1
  [])) (.tip (readKept 678 1
  [0x36080820401f01747413c3608101fc021017874d8302077808405e1b04040e801080bc3a6c1810260007,
  0x1f0178e8d8302095008405e1b040412201080bc]))) (.fork (.tip (readKept 353 2
  [0x3bc04102e8d82020729d02e8d8174080018201f810005d808c05d1d360c0813001f01746c101022400e,
  0x404116010809d36080821801e013a6c101042403e0274d820207d008404e9b04040f001100ba3a6c181,
  0x1d0318d8194080025401f013a6c10104a003e0274d8202090808604e9b])) (.tip (readKept 995 1
  [0xfc09d746c1810004001])))) (.fork (.fork (.tip (readKept 191 1 [])) (.tip (readKept 870 1 [])))
  (.tip (readKept 512 1 [])))) (.fork (.fork (.fork (.tip (readKept 95 1
  [0x3f02000a9010808001d403e0274d8202018007c040003201e01746c1010040005])) (.tip (readKept 771 1
  [0x1040bc7408080a40208178e81010084002]))) (.tip (readKept 413 1 []))) (.fork (.fork (.tip
  (readKept 272 1
  [0x7e05d1b0404025010409d3608080380208100009808205d1d360c08024020813a6c101002c005])) (.tip
  (readKept 922 2
  [0x274d820206f007e04e9b04040d30108080033c03c02e8e820205d007e04e9b04040a20108080026c008,
  0x84040023e02101746c10103e003f]))) (.tip (readKept 590 1
  [0xfc080023c03f020007300fc09d3608080dc02081747410100ac004]))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 51 1 [0xfc0bc36080825801f81786c1010038002])) (.tip (readKept 721 1
  [0x4202f0d820205f007c05e1b04040b900f80bc36080810c02101786c1010204004]))) (.tip (readKept 377 1
  [0xfc0bc36080824a01f81786c101017c002]))) (.fork (.fork (.tip (readKept 225 1
  [0x404117010409d36080820a01f013a6c10103d403f0274d820206d0082040014c01f813a6c1010160006,
  0x7e04e9b])) (.tip (readKept 897 1
  [0x4040da00f009d3608081ac01f01747410103140420274d820204a807e040010a01f8174741010208009,
  0x7c05d1d040410501100ba3a08081ea0208100071808205d1d]))) (.tip (readKept 561 1
  [0x2081786c1010030001])))) (.fork (.fork (.fork (.tip (readKept 144 1 [0x2081786c10103f8001]))
  (.tip (readKept 821 1 [0x42020004f00fc0800084002]))) (.tip (readKept 455 1
  [0x1f81786c1010018001]))) (.fork (.fork (.tip (readKept 324 1 [])) (.tip (readKept 953 1
  [0x1040bc3a080820a01f81787410103d4002]))) (.tip (readKept 616 2
  [0x20009000f0080023003f0274d820203b807c05d1b040407400f00ba3a08080a801f01746c1010074008,
  0x3c02000d001080800280042]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 10 1
  [])) (.tip (readKept 664 1 []))) (.fork (.tip (readKept 348 1
  [0x8205e1b040407800fc0bc3a6c18101b8002])) (.tip (readKept 990 2
  [0x1f0178e810103b803f02f1d0202072008205e3a04040d501100bc7408080980210178e81010098005])))) (.fork
  (.fork (.tip (readKept 168 1
  [0x4040b90104080020003c0274d8202026007c05d1b040403b01080ba36080805c01f013a6c101009800a,
  0x8404e9b04040ee010409d3608081c801f813a6c101035404102e8d820205f008205d1b])) (.tip (readKept 861 1
  [0x7e04e9b04040d801040800250002]))) (.tip (readKept 504 1
  [0x8204001b80210100059808205d1b040409a01040800140004])))) (.fork (.fork (.fork (.tip (readKept 90
  1 [])) (.tip (readKept 755 1
  [0x4040f501040ba3608081e601f01746c101035804102000c700fc09d36080818a01f013a6c1010160009,
  0x7e04e9b040411700fc080042c03f0274d8202082808604e9b]))) (.tip (readKept 403 1
  [0x8205e1d04040d200fc0bc3a08081620208178741010044003]))) (.fork (.fork (.tip (readKept 262 1
  [0xfc0800024001])) (.tip (readKept 918 1 [0x1f81746c1010054001]))) (.tip (readKept 583 1
  [0xda02081746c101038404102e8e8202069008205d1d04040cd00fc09d360808180020817474101015c008,
  0x208100093ba02fce817e6c0be06000f701040ba3a08081]))))) (.fork (.fork (.fork (.fork (.tip (readKept
  41 1 [0x7474101033003f020007d00fc09d3608080f001f813a6c10101cce81826c0c1040006e01040800010007,
  0x1040ba3a08081fa01f81])) (.tip (readKept 711 1
  [0x4102e8d8202073007e05d1b04040d60108080028c003]))) (.tip (readKept 368 2
  [0x1040bc36080825601f01786c101041c04102f0d8202061807c05e1b04040ad00f00bc3a6c1810268005]))) (.fork
  (.fork (.tip (readKept 221 1 [])) (.tip (readKept 890 1 []))) (.tip (readKept 552 1
  [0x2081747410102f803f02e8e820205c8084040007e01f01747410100ec004])))) (.fork (.fork (.fork (.tip
  (readKept 126 2
  [0x20010900fc08003fc03e02e8d820207f008405d1d04040ef00e809d3608081820218174741010260009,
  0x21013a6c10104a804102001160104080044c03e])) (.tip (readKept 813 1
  [0xf80bc3a08080a802081787410100a4002]))) (.tip (readKept 432 1 [0x7e05d1b04040a2010808001b0002])))
  (.fork (.fork (.tip (readKept 301 1
  [0x2940410274d820204a007c05d1d360c080d201f810001c3a0308d81840800068020813a6c101003800c,
  0x208c008205d1b0404104740609d02fc100036003f02e8d8202061007e04e9b04040bd00f80ba3a6c181,
  0x20813a6c10104b004102e8d82])) (.tip (readKept 947 1 [0x1040bc74080819001f8178e8101024c002])))
  (.tip (readKept 610 1 [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 28 1
  [0xfc0bc3a080803801f817874101002c002])) (.tip (readKept 687 1 []))) (.tip (readKept 358 1 [])))
  (.fork (.fork (.tip (readKept 199 1 [0x1f81786c1010260001])) (.tip (readKept 875 1
  [0x4000c500f809d746c1810255d0184740c2040008800fc0ba3a080810ae80c33a0611b02fc180016000f,
  0x4040f201040ba3a08081c6020813a6c101037dd017a740bd04000da00f409d746c1810359d017e740bf,
  0x274d8202085ba02f4e81786c0bf0600105740629d031cd81840c001ea021013ae8d8302079808204e9b,
  0x740611d0308100045c041]))) (.tip (readKept 516 1
  [0x2061807e04e9b04040b401100ba360808166020813a6c1010290e817c6c0be040009a00fc080022800a,
  0x20813a6c10104ac0410274d820208f007e04001f602081746c10103d003f0274d82])))) (.fork (.fork (.fork
  (.tip (readKept 105 1
  [0x2e8e820203a007a04e9b0404054010408000b00410274d8202014807e05d1d040401d00fc0800068006, 0x41]))
  (.tip (readKept 782 1
  [0x740611d0304d81820c001ee01f817474101033403f0274d82020600082040015c020817474101015c008,
  0x82040024e020813a6c101047003f020010f]))) (.tip (readKept 419 1
  [0xfc0bc36080823c02081786c101030c04102f0d820205a007e05e1b04040a401080bc3a6c1810268006,
  0x7e05e1b040412b]))) (.fork (.fork (.tip (readKept 282 1 [0x104080002c001])) (.tip (readKept 930 2
  [0x746c10102cc04202e8e82020509d02f8d817c080013401f0100045008404000e0021013a6c101017400b,
  0x8204e9b040412b010809d36080823c01f010007d808405d1b04040f400fc09d36080818602201]))) (.tip
  (readKept 595 1
  [0x274d8202060008205d1d04040b100fc08002b804102000ab00fc0ba3a08080ae01f817474101004400d,
  0x209280820400236e80c136060820007b807e05d1d04040ed010409d3608081ae01f017474101034803f,
  0x104080049c0410274d82]))))) (.fork (.fork (.fork (.fork (.tip (readKept 62 1 [])) (.tip (readKept
  731 1 []))) (.tip (readKept 387 1 [0x2081786c1010198001]))) (.fork (.fork (.tip (readKept 233 1
  [0x1040bc36080817c01f81786c10102e4002])) (.tip (readKept 903 1
  [0x84740c204000ba00f80ba3a6c18102e004202e8e820204c807c05d1d360c0812e021013a6c101011c008,
  0x3f02e8e8202090007c05d1d040411f010809d746c181034dd01]))) (.tip (readKept 568 1 [])))) (.fork
  (.fork (.fork (.tip (readKept 150 1 [0x1f81786c10100d0001])) (.tip (readKept 836 2
  [0x42020010900fc08003fc04202e8d820207f007c04001e001f8174741010260005]))) (.tip (readKept 473 2
  [0xee02301746c10101d00440274d8202038807e04e9b040406101100ba3a08080a802101746c101007400a,
  0xf8080028003e02000900108080023003e020007e010809d3608080]))) (.fork (.fork (.tip (readKept 331 1
  [])) (.tip (readKept 963 1 [0x208178741010284001]))) (.tip (readKept 627 2
  [0xfc08001dc001])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 6 1 []))
  (.tip (readKept 662 1 []))) (.fork (.tip (readKept 343 1
  [0x2e8d8202095007c040020402101747410103f803e0274d8202077807c04001d001f013a6c1010260006, 0x42]))
  (.tip (readKept 979 2 [0x208178741010154001])))) (.fork (.fork (.tip (readKept 165 2
  [0x2f1d0202061807c05e3a04040b401080bc74080814801f0178e811d36081013401f0178e81010174006,
  0x208178e810104ac03f])) (.tip (readKept 855 1 [0x3e0274d8202095007c040021201f01746c10103f8003])))
  (.tip (readKept 499 1 [])))) (.fork (.fork (.fork (.tip (readKept 86 1 [0x1f8178741010134001]))
  (.tip (readKept 749 1 [0x7e04e9b04040f700fc0800300002]))) (.tip (readKept 400 1
  [0x10408004980410274d8202092807e0400154020813a6c101017c004]))) (.fork (.fork (.tip (readKept 251 1
  [0x1f81786c1010020001])) (.tip (readKept 915 1
  [0x2e8e820205d007805d1b04040b800fc09d36080814401e010004d807c040013202201746c101025c00c,
  0x208100084007e04001d60208100071008204e9b04040de00fc09d3608081a601f01746c101031003e]))) (.tip
  (readKept 581 2 [0x1f0100068008204e9b040407701080ba3608080e80210174741010150004]))))) (.fork
  (.fork (.fork (.fork (.tip (readKept 39 1
  [0x4040f500fc0ba3a08081cc01f01746c101036804202e8e820206b0082040013e01f81746c1010208008,
  0xfc080043404102e8d8202082807e05d1b])) (.tip (readKept 703 1 []))) (.tip (readKept 366 1 [])))
  (.fork (.fork (.tip (readKept 217 1 [0x1080bc74080825401f0178e81010304002])) (.tip (readKept 886 1
  [0x2000ce00fc0ba3a080819a01f813a6c101032c03e0274d82020600082040015c020813a6c101017c010,
  0x87ba0304d818208001ee01f81747410103b404102000e701040ba3608081c201f8174741010348041,
  0x84040024e020813a6c10104940420274d820208e0082040023601f01]))) (.tip (readKept 547 1
  [0x1f81786c1010244001])))) (.fork (.fork (.fork (.tip (readKept 116 1
  [0x4040cd010809d36080819602081747410102c404102000aa010409d3608080be01f817474101004400c,
  0x200126010409d36080824a01f0100087808204001ce02081746c101038403f02e8e8202069007e05d1d, 0x3f]))
  (.tip (readKept 807 2
  [0x7e04000ea020813a6c10101080420274d82020180082040003202101746c1010040005]))) (.tip (readKept 428
  2 [0x3f02e8d8202011808205d1b040401700f80ba3a080801002081746c1010018004]))) (.fork (.fork (.tip
  (readKept 297 1 [0x1080bc3a08081de0210178741010260002])) (.tip (readKept 945 1 []))) (.tip
  (readKept 607 1
  [0x846c0c2040004200f80ba3a0808064740c4360620200018008404e9b0404019011009d746c1810040009,
  0x20813a6c10102a4042020009600f809d3608080ea01f01746c1010110e81])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 21 1 [0x3e020004901040800080002])) (.tip (readKept 683 1
  [0x2101786c101032404202f0e9b060409801080bc3a6c1810210003]))) (.tip (readKept 356 1 []))) (.fork
  (.fork (.tip (readKept 195 1 [])) (.tip (readKept 872 1 []))) (.tip (readKept 514 1 [])))) (.fork
  (.fork (.fork (.tip (readKept 102 1 [0x1080bc3608080b602101786c10100b4002])) (.tip (readKept 778 1
  [0x10408003f4001]))) (.tip (readKept 415 1 [0x1f81786c1010288001]))) (.fork (.fork (.tip (readKept
  277 1 [])) (.tip (readKept 926 1
  [0x7c05e3a040410900fc0bc7408081fe0210174f0e830204c008405d3c3a0c0810801f0178e81010194007,
  0x4202f1d023a6c10204a803e02f1d020208700]))) (.tip (readKept 592 1
  [0x2000c2010409d36080814a020813a6c10101ec0420274d8202034808204000d001f81746c10100d0008,
  0x82040023a01f81746c1010360041]))))) (.fork (.fork (.fork (.fork (.tip (readKept 58 1
  [0x2101786c1010358001])) (.tip (readKept 724 1
  [0x2000f201040ba3608081cc020810006f807c04e9b04040da00fc09d36080818a01f013a6c1010160007,
  0x1f013a6c101045c03f]))) (.tip (readKept 381 1
  [0x27803f020009200f80ba3a080811e02081747410101e003d0275d1b060406e740611d030810000ac007,
  0xfc0ba36080816401f81746c101]))) (.fork (.fork (.tip (readKept 229 2
  [0x10809d746c181024403f0200080010809d3608080d60208100021808405d1b040403b00f808000cc00a,
  0xfc09d3608081dc020813a6c101035403f02e8d820205f007e05d1b04040b9])) (.tip (readKept 900 1
  [0x8404001c001f8174741010268002]))) (.tip (readKept 566 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 148 1 [])) (.tip (readKept 827 1 [0x208100093007e04e9b040412500fc0800338003]))) (.tip
  (readKept 463 1
  [0x4077007e05d1d04f0d8204072008405d1d04f0d8204026008405e1b040403900f80bc3a6c18100b8005,
  0x7e05d1d04f0d82]))) (.fork (.fork (.tip (readKept 327 2
  [0x2e8e8202074007805d1d360c08182021813ae8d830204c007c04eba360c0810802101746c1010194011,
  0x43804102001037405f1b02f810003f804202e8d820207d007805d1b04040f0011009d746c18103bc042,
  0x7c05d1b040412800fc080049004202e8d8202090807c05d1b0404116010c0ba36080822602101746c101,
  0x1f017474d830209500])) (.tip (readKept 960 2
  [0xe809d36080815a021013a6c1010290e81846c0c2040009a01080ba3608080a2021013a6c101011400f,
  0x10808003ec03c02e8e8202070008204e9b04040c3010808002d40420274d820205a007805d1b04040b3,
  0x10c09d36080825601f013a6c10104780440274d8202083809805d1b0404100]))) (.tip (readKept 622 1
  [0xfc0bc7408081d801f0178e8101033004102f1d020204f008205e3a040407900fc0ba787418101b8005])))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 14 1 [])) (.tip (readKept 672 1
  [0x1e404102e8d820203c007a05d1d360c080dc020810002e008404eba360c0805601f81746c101003c00a,
  0xf409d3608081fa01f8100053807c05d1b040408f00fc09d3608080f4020813a6c101]))) (.fork (.tip (readKept
  351 1 [0x4040d2010409d36080816201f810004e007e05d1d040406601040ba3608080be01f813a6c101004400c,
  0x209280820400246021017474d830207b808205d1d04040e101040ba3608081ae01f810006a008204e9b,
  0x4102e8d82])) (.tip (readKept 993 1 [0xfc09d746c1810000001])))) (.fork (.fork (.tip (readKept 178
  1 [0x1f81786c1010000001])) (.tip (readKept 866 1 []))) (.tip (readKept 508 1
  [0x2f0e9b06040d300f80bc746c18102e004102f0e9b06040a201080bc36080813a02201786c101026400a,
  0x8205e1b040412001040bc3608082020210178e8d830207c008205e1b04040eb01040bc3a6c181037803f, 0x0]))))
  (.fork (.fork (.fork (.tip (readKept 92 1 [])) (.tip (readKept 762 2
  [0x42020004a01040ba3a080808401f013a6c1010040003]))) (.tip (readKept 409 1
  [0x42020010000fc0800144002]))) (.fork (.fork (.tip (readKept 267 1
  [0x3f0274d8202094807e040001a01f813a6c101000c003])) (.tip (readKept 920 1
  [0x3e0274d8202083808405d1b040410000f00ba3a08081c001f81746c1010144004]))) (.tip (readKept 585 2
  [0x2e8d8202078008804eba360c081de02101747410103a003c02e8e9b06040c1011809d746c181026000c,
  0x2091008205d1b040411600fc080040c04202e8e8202081008205d1b04040ff7405f1d02f810003f8042,
  0x1100ba3a6c18104a804202e8e82]))))) (.fork (.fork (.fork (.fork (.tip (readKept 44 1 [])) (.tip
  (readKept 719 1 []))) (.tip (readKept 373 1
  [0x206c007e05e3a04040c200f80bc7408e9b04080a500f80bc7408e9b040806901080ba786c18100d0007,
  0x8205e3a040411801040bc7408082080208174f0d83]))) (.fork (.fork (.tip (readKept 223 1 [])) (.tip
  (readKept 893 2
  [0x20011300f8080042403e02e8d820207f008405d1d04040ef00f809d3608081820210174741010260006, 0x41])))
  (.tip (readKept 557 1 [])))) (.fork (.fork (.fork (.tip (readKept 141 1
  [0x5b008805d1d04040b301080ba360808148021017474d830204d008404001060210174741010144007,
  0x1080ba3a08081b802081])) (.tip (readKept 818 1 [0x2081787410101b8001]))) (.tip (readKept 445 1
  [0x1f81786c1010028001]))) (.fork (.fork (.tip (readKept 315 1
  [0x208174741010094041020001600fc09d746c1810048003])) (.tip (readKept 950 2
  [0x360808192022013a6c10102ddd0184740c2040009800f809d360808112e80c23a05f1b02f01800210014,
  0x4040f0740611d0310d81840c001de01f013a6c10103a00410274d8202072807c05d1d04040d900f809d,
  0x104080044804102e8e8202088807c05d1d040410c00f80ba3a6c18103f804202e8e820207d007405d1d,
  0x3e0275d1b060412a00f80ba3a0808250022017474101048403d02e8e820208b008a05d1d0404113]))) (.tip
  (readKept 613 1
  [0x826c0c206000933a05e9b02f410001ece81766c0bb040006900f409d3608080d00208174741010038011,
  0x10409d36080817e01f81747410102f404102000b03a05f9b02fc100029404202e8e820204a3a0304e81,
  0x274d8202082007e05d1d04040f9010409d746c1810361d017e740bd3605f0300064008204e9b04040c2,
  0x1040ba3a080825801e813a6c101047403e])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 32
  1 [])) (.tip (readKept 695 1
  [0xfc0bc74080818401f8178e811d36081014a01f8178e811d3608100d20208178e81010138004]))) (.tip (readKept
  360 1 []))) (.fork (.fork (.tip (readKept 207 1 [0x2081786c1010144001])) (.tip (readKept 877 1
  [0x2e8e8202045007c04e9b0404083010809d746c181017404102e8e9b0604051010809d746c1810114013,
  0x746c18102d00420275d1b06040ad00f409d746c1810291d0182740c104000a136063017474101026803f,
  0x3a6c18103d1d017c6c0c204000e000f80ba3a08081ba01f017474d830206e008205d1d04040b5010c09d,
  0xfc09d746c18104ac03f0275d1b060411e00fc09d746c181041c03e02e8e9b060410001080ba]))) (.tip (readKept
  527 1 [0x8205e1b04040dc01040bc746c1810268002])))) (.fork (.fork (.fork (.tip (readKept 108 2
  [0x1040bc74080815201f8178e81010188002])) (.tip (readKept 786 1
  [0xfc0bc7408082380210178e81010300002]))) (.tip (readKept 422 1
  [0x304d81840c000c002081746c10101680410274d820202b007e05d1d360c0806e0210174741010054007,
  0x3f02e8d8202035007e05d1b0404063740609d]))) (.fork (.fork (.tip (readKept 287 1 [])) (.tip
  (readKept 935 1 [0x8204001fa01f81000660082040013c020813a6c10101bc004]))) (.tip (readKept 600 1
  [0xe80bf3a05f8200026808204e9b040403d00fc080009c003]))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 75 1 [0x1f81786c10100ec001])) (.tip (readKept 736 2
  [0x7e05e3a04040de00fc0bc7408081a601f8178e81010288003]))) (.tip (readKept 391 1
  [0x1f8100083007e05d1d04040d801040ba3608080f602081746c10101a4004]))) (.fork (.fork (.tip (readKept
  243 1 [0x1040bc3608081f001f81786c10102e0002])) (.tip (readKept 905 1
  [0x10409d36080817201f81747410102bc03f02e8e9b060409100fc0ba3a080811c020813a6c1010218006,
  0x7e04e9b04040be]))) (.tip (readKept 570 1 [0x410274d8202026807e040004801f81746c101007c003]))))
  (.fork (.fork (.fork (.tip (readKept 154 1 [])) (.tip (readKept 846 1 [0x208178e810100c0001])))
  (.tip (readKept 488 1 [0x7e05e1b04040f801040bc36080818801f81786c101025c003]))) (.fork (.fork (.tip
  (readKept 334 1
  [0x4000a501040ba3a0808128e80be3605f020003dba02f8e81826c0bf060006900f809d746c18100d000f,
  0x8204eba360c081b0020813a6c101030804102e8e820205e8082040016002081746c10102a0e81826c0c1,
  0x1f813a6c101047403f020011901080ba36080820c01f813a6c101041003f02e8e820207c80])) (.tip (readKept
  970 1 [0x20011f00fc08003880410274d820206f007e04e9b04040d300fc09d36080814402101746c101025c006,
  0x42]))) (.tip (readKept 635 1
  [0x8205e1d04040ce010409d786c181032c03e02f0e8202057007e05e1d040405900f80bc7474181015c007,
  0x7e05e3a3a0c081da01f8178e8e830206900]))))))))))

/-- The pivots of step 30. -/
noncomputable def step30Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 176 179 1 4 [] [])) (.tip (readPivot 531 533 1 4 [] [0x3c03100800850001]))) (.tip
  (readPivot 169 171 1 4 [] [0x3c031008002a8001]))) (.fork (.tip (readPivot 316 320 1 4 []
  [0x8805d1b04042597405e1d02f010004fc002])) (.tip (readPivot 704 751 1 (-4) []
  [0x3a02f00800bb8001])))) (.fork (.fork (.fork (.tip (readPivot 319 560 1 4 [] [])) (.tip
  (readPivot 492 494 1 (-4) [] [0x3c02f008007b4001]))) (.tip (readPivot 609 618 2 (-8)
  [0x20009000f0080023003f0274d820203b807c05d1b040407400f00ba3a08080a801f01746c1010074006, 0x42]
  [0x740641b02e011d3608084e86c0b802002697405c1b02e01000769e0170740b83605803746c101075c007,
  0x1e01906c0b80400371780581b03401000c040480275d1b06042b2]))) (.fork (.tip (readPivot 70 83 1 4 []
  [0x1100ba3a080820201e013a6c1010124002])) (.tip (readPivot 967 969 1 4 [] [0x3c03100800f20001])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 802 107 1 4 [] [])) (.tip (readPivot 931 966 1 4
  [0xa601f01746c10102e003d0274d82020510084040013a01f010004d8088040013202201746c101025c00a,
  0x7e04001d601f8100071008204e9b04040de00fc09d3608081]
  [0x7805c3a02e0e81906c0c8080020800c009d746c18106d80380275d1b06041b3014009d746c18104e4009,
  0x2f0d81880800796740c83606402001ce3c02c1d0170740e03606c04001109d0320d819009d1b040421b,
  0x1d0170740d03606403001eb1d]))) (.tip (readPivot 880 882 1 4 [] [0x3c03100800dc4001]))) (.fork
  (.tip (readPivot 483 507 1 4 [] [])) (.tip (readPivot 775 777 1 4 [] [0x3c03100800c20001]))))
  (.fork (.fork (.tip (readPivot 844 847 1 4 [] [])) (.tip (readPivot 644 646 1 4 []
  [0x3c03100800a14001]))) (.fork (.tip (readPivot 929 932 1 (-4) [0x20813a6c1010174001]
  [0x3a02f00800e8c001])) (.tip (readPivot 53 55 1 4 [] [0x3c031008000d8001])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readPivot 257 252 1 4 [] [])) (.tip (readPivot 907 530 1 4
  [0xf80ba3608081f001f8100075807e05d1b04040c400f80800264004]
  [0x780641d0320d81c00c00442f00c83605c02746c101086dd01706c0c8040020800a009d746c18106d8005,
  0x1d01886c0bc040038e]))) (.tip (readPivot 841 934 1 2 [] []))) (.fork (.tip (readPivot 660 466 1
  (-8) [0x21013a6c10100d4001] [])) (.tip (readPivot 938 940 1 4 [] [0x3c03100800eac001])))) (.fork
  (.fork (.fork (.tip (readPivot 571 574 1 4 [] [0x1e013a6c1010cd4001])) (.tip (readPivot 596 390 2
  4 [0x2000fa011008003c003802e8e8202077809404e9b04040c100d40ba3a080813001f017474101021000c,
  0x7c0400242020810008b007404002260230100084808404001fe02301746c10103f803c]
  [0x60408a780543a0360e81906c0c808000843a05e1b02f010001ede01a0e80dc3a0621b036020000d800d,
  0x780641b02e01000a39e0188e80c4360640300121009005d1b04041e0007009d746c181049c04c0275d1b,
  0x2e8e82021c0ba02c0e81886c0b40600358780581b03401000d2403c0274d820216a008804e9b04042c2, 0x44])))
  (.tip (readPivot 384 386 1 4 [] [0x3c03100800604001]))) (.fork (.tip (readPivot 115 745 1 (-4) []
  [0x3a02f00800ba0001])) (.tip (readPivot 294 296 1 4 [] [0x3c0310080049c001]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 988 248 1 4 [] [])) (.tip (readPivot 371 374 1 (-4)
  [0x20010401040ba3608081b001f8100061007c04e9b04040a500f809d3608080d202101746c10100d0006, 0x41]
  [0x3a6c1010a1404802e8e9b060428001100ba3a6c18106380540275d1b0604188012009d746c181060400a,
  0x8805d1d360c086bce80c43a062020018abc0310d81780800548f00bc7405c1d02f0d8170100053c02201,
  0x3c0274d82021bb00]))) (.tip (readPivot 49 200 1 4 [] []))) (.fork (.tip (readPivot 654 944 1 (-4)
  [] [])) (.tip (readPivot 338 355 1 4 [] [0x22013a6c1010a00001])))) (.fork (.fork (.tip (readPivot
  192 303 1 4 [] [0x1b031008004b8001])) (.tip (readPivot 542 244 1 (-4) []
  [0x1100ba36080844201e01747410106d8002]))) (.fork (.tip (readPivot 587 349 1 4
  [0x1f813a6c10101b8001] [0x3a0621b02f01000548001])) (.tip (readPivot 538 540 1 (-4) []
  [0x3c02f0080086c001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 185 187 1
  (-4) [] [0x3c02f008002e8001])) (.tip (readPivot 675 677 1 4 [] [0x3c03100800a90001]))) (.tip
  (readPivot 183 300 1 4 [] []))) (.fork (.tip (readPivot 467 469 1 (-4) [] [0x3c02f00800750001]))
  (.tip (readPivot 486 489 1 4 [0xfc080025c001] [0xf00ba3a080836602401747410104e4002])))) (.fork
  (.fork (.fork (.tip (readPivot 15 572 1 4 [0x2081746c101007c001] [0x3a02f008008ec001])) (.tip
  (readPivot 201 203 1 4 [] [0x3c03100800328001]))) (.tip (readPivot 226 143 1 2 []
  [0x2201746c10106c0001]))) (.fork (.tip (readPivot 307 309 1 4 [] [0x3c031008004d0001])) (.tip
  (readPivot 910 978 1 (-4) [0x4102000d501180800130002]
  [0xf009d3608085bc014013a6c10106e403802e8d820207f00a005d1d040404e00e009d746c1810118006,
  0xe81906c0c804003d9]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 175 177 1 (-4) []
  [0x3c02f008002c0001])) (.tip (readPivot 302 286 1 (-4)
  [0x410274d8202076808204e9b04040d201040ba3608080be020813a6c101015c004]
  [0x40015500f00ba3a080828ee80c4360620200043807805d1d360c080eaf00bc7405e023a6c10100c400c,
  0x7805d1d360c08516022017474d8302144008805d1d360c08322740b83605c027474101062ce81886c0c4,
  0x1d01886c0cc0474d82021a09d0310d818809d1b04042eb36064010015480]))) (.tip (readPivot 43 863 1 (-4)
  [] [0x1b02f00800d78001]))) (.fork (.tip (readPivot 763 817 1 4 [] [0x1b03100800cc0001])) (.tip
  (readPivot 198 682 1 (-4) [0x8204e9b04040d200fc09d360808162020813a6c1010044003]
  [0x740c402002a97805e1b031011d36080816ef00bc36062023a6c10100c4003])))) (.fork (.fork (.tip
  (readPivot 667 151 1 4 [] [])) (.tip (readPivot 709 730 1 (-4) [0x7e0400148020813a6c1010268002]
  [0x7804e9b04043a300f00ba360808360e80c43a0641b0330180039c003]))) (.fork (.tip (readPivot 470 472 1
  4 [] [0x3c0310080075c001])) (.tip (readPivot 485 487 1 4 [] [0x3c03100800798001])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 24 562 1 (-4) [] [])) (.tip (readPivot 128 130 1 4 []
  [0x3c03100800204001]))) (.tip (readPivot 768 770 1 4 [] [0x3c03100800c04001]))) (.fork (.tip
  (readPivot 545 246 1 (-4) [] [0xf009d3608083720220174741010138002])) (.tip (readPivot 476 478 1
  (-4) [] [0x3c02f00800774001])))) (.fork (.fork (.fork (.tip (readPivot 586 588 1 4 []
  [0x3c0310080092c001])) (.tip (readPivot 188 52 1 4 [0x1040800038001]
  [0xf00ba3a0808676740bc3606202000c7008804e9b040412e780621b031010002f4004]))) (.tip (readPivot 238
  240 1 4 [] [0x3c031008003bc001]))) (.fork (.tip (readPivot 437 439 1 (-4) []
  [0x3c02f008006d8001])) (.tip (readPivot 474 623 1 (-4)
  [0x84040019801f810004f007e04000f202081747410101b8004]
  [0x60429b00f00ba3a08084eef00c43605e02001363c02e0e81786c0bc06001dd00f009d746c1810548006,
  0x22013a6c1010ad40440275d1b]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 263 29 1 (-4)
  [0x104080002c001] [0x1e01746c10104f0d8188040023601e013a6c1010444003])) (.tip (readPivot 744 787 1
  (-4) [0xf80800300001]
  [0x88740bc04002eb00f009d360808516024013ae8d83020c5807804e9b040407e00f00ba3a6c18100c4006,
  0xf00ba3a6c1810d05d01]))) (.tip (readPivot 134 136 1 (-4) [] [0x3c02f0080021c001]))) (.fork (.tip
  (readPivot 692 694 1 (-4) [] [0x3c02f00800ad4001])) (.tip (readPivot 525 528 1 (-4)
  [0x2081746c1010268001]
  [0x1d02e0d8190080043c01e01747410106c004802e8e9b06040e701100ba3a6c1810354004])))) (.fork (.fork
  (.tip (readPivot 77 79 1 4 [] [0x3c03100800138001])) (.tip (readPivot 594 342 1 (-4)
  [0x20813a6c101015c001] [0x22017474d83021459b02f00800554002]))) (.fork (.tip (readPivot 631 634 1
  (-4) [] [])) (.tip (readPivot 884 887 1 (-4)
  [0x3a080817a740bf3605f8200052808605d1d0404094740619d02f8d817e0c000d2020813a6c1010138008,
  0xfc0ba3a08081f201f013ae8d830206c007e04e9b04040c200f80ba]
  [0x36062033a6c1010a78e81786c0bc04002857805c1d02e013a3a0808500740bc360620274741010638006,
  0x1d017804006ec740c43605e0274741010d79e0178e80b8])))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 1 261 1 4 [] [0x1b03100800410001])) (.tip (readPivot 363 345 1 2
  [0xfc0ba3a08081fc020813a6c10103bc04102000e800fc0ba360808182020813a6c1010260005]
  [0xe80c20200158780621d0310100049dd017c740be040008a00f00ba3a6c18100d8004]))) (.tip (readPivot 578
  147 1 4 [] []))) (.fork (.tip (readPivot 824 774 1 (-8) [] [0x1e013a6c10109c4001])) (.tip
  (readPivot 669 671 1 4 [] [0x3c03100800a78001])))) (.fork (.fork (.fork (.tip (readPivot 558 822 1
  4 [] [0x3a03100800cd4001])) (.tip (readPivot 341 679 1 (-2)
  [0x20010200fc0ba3a08081fc020813a6c10103bc04102000e800fc0ba360808182020813a6c1010260006, 0x41]
  [0x74741010781e0188740c404001273a05f1b0308100022803c02e8e9b060408401080ba3a6c1810204007,
  0x22017474d83021ac008405d1d360c0851c02101]))) (.tip (readPivot 231 416 1 (-4) []
  [0xe009d3608087ac02401746c10106cc002]))) (.fork (.tip (readPivot 805 109 1 (-8) []
  [0x12009d746c1810750001])) (.tip (readPivot 511 972 1 (-4)
  [0x3f0274d820206f008204e9b04040d3010409d36080814401f01746c101025c004]
  [0xe80c83a05c02001eb1b02f00800f2c002]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 280 31 1
  (-4) [] [0x22017474101046c001])) (.tip (readPivot 896 898 1 4 [] [0x3c03100800e04001]))) (.tip
  (readPivot 611 383 1 (-4)
  [0x2e8e8202047807e05d1d040407800fc0ba3a6c18101bc0430275d1b060406e7405f1d02f810000ac005, 0x42]
  [0x3a0640274741010a6c0440275d1b06042777405e1d02f0d81780c002fc740b43605e0274741010548005,
  0x3a05c1b02e013a3608086a6f00b8]))) (.fork (.tip (readPivot 604 772 1 (-4) [0x1040800084001]
  [0x3a02f0d817808006986c0bc020033801100ba3a08085ec01f013a6c101017c004])) (.tip (readPivot 48 50 1
  (-4) [] [0x3c02f008000c4001])))) (.fork (.fork (.tip (readPivot 758 812 1 (-4) []
  [0x1b02f00800cac001])) (.tip (readPivot 881 889 1 4 []
  [0x2d0e818808006a6022013a6c1010ad40440274d8202150807004eba360c0853601e01747410109dc005, 0x3a])))
  (.fork (.tip (readPivot 308 311 1 4 [] [0x24013a6c1010a44001])) (.tip (readPivot 706 290 1 (-4)
  [0x7c05d1b04040e600fc080037c0410274d820206d008205d1b04040d600fc0800298005]
  [0x740611d02f81000b21d01786c0c404000e2012009d746c1810335e0188e80c43a05e1b02f02000284005,
  0x4802e8e9b0604384])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 441 446 1 (-4) []
  [])) (.tip (readPivot 524 526 1 (-4) [] [0x3c02f00800834001]))) (.tip (readPivot 63 518 1 4 []
  [0x1d03100800814001]))) (.fork (.tip (readPivot 761 764 2 8 [0x1040ba3a080808401f013a6c1010040002]
  [0x3a02e0e81706c0b806002fb00f009d746c18109c4002])) (.tip (readPivot 157 707 1 (-2)
  [0x7c05d1d360c08108020813a6c1010194002] [0x7405f1d02f8d817c0c00584740c83606402746c10104c4002]))))
  (.fork (.fork (.fork (.tip (readPivot 256 258 1 (-4) [] [0x3c02f00800404001])) (.tip (readPivot
  750 218 1 (-2) [0xfc0800304001] [0x8405d1b040415800f00ba36080824e021013a6c1010210003]))) (.tip
  (readPivot 196 402 1 (-4) [] [0x1b02f00800644001]))) (.fork (.tip (readPivot 450 452 1 (-4) []
  [0x3c02f0080070c001])) (.tip (readPivot 482 484 1 (-4) [] [0x3c02f0080078c001]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 689 691 1 4 [] [0x3c03100800ac8001])) (.tip (readPivot 458 164 2
  (-8) [0x1f81746c101037803f02e8d8202069807e05d1b04040a20110080011c004]
  [0x3a6c1810820e81606c0d004001cd3a0681b034010006d9d01706c0b804001b3780581b02c0100010c00b,
  0x21e5806004e9b040429101200ba3a0808450028017474d83021109d0320d819009d1d040421b01400ba,
  0x9005d1d360c087ac024017474d83]))) (.tip (readPivot 859 956 1 4 [] []))) (.fork (.tip (readPivot
  740 742 1 (-4) [] [0x3c02f00800b94001])) (.tip (readPivot 54 57 1 2 [] [0x21013a6c1010b20001]))))
  (.fork (.fork (.tip (readPivot 278 96 1 4 [0x1f013a6c101006c001]
  [0x1c017474d830217b3a0310080017c002])) (.tip (readPivot 968 974 1 4 []
  [0x8804e9b04041cd011009d36080836601e013a6c10104e4003]))) (.fork (.tip (readPivot 769 865 1 4 []
  [0x22013a6c1010ad4001])) (.tip (readPivot 840 842 1 4 [] [0x3c03100800d24001]))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 451 456 1 4 [] [])) (.tip (readPivot 380 393 1 4
  [0x8205d1d04040d800fc0ba3608080f601f81746c10101a4003]
  [0x22017474d8302174008804eba360c08500e80c43a0621b03101800620003]))) (.tip (readPivot 69 71 1 4 []
  [0x3c03100800118001]))) (.fork (.tip (readPivot 321 323 1 (-4) [] [0x3c02f00800508001])) (.tip
  (readPivot 405 407 1 4 [] [0x3c03100800658001])))) (.fork (.fork (.fork (.tip (readPivot 520 991 1
  (-4) [] [])) (.tip (readPivot 829 831 1 (-4) [] [0x3c02f00800cf8001]))) (.tip (readPivot 216 227 1
  4 [] [0x3a03100800388001]))) (.fork (.tip (readPivot 385 388 1 4 [] [])) (.tip (readPivot 138 412
  1 (-2) [0xfc0800358001] [0x7804e9b040438400f80ba36080859001e0174741010334003]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 9 317 1 4 [] [0x1b031008004f0001])) (.tip (readPivot 577 579 1 4 []
  [0x3c03100800908001]))) (.tip (readPivot 765 767 1 (-4) [] [0x3c02f00800bf8001]))) (.fork (.tip
  (readPivot 72 74 1 (-4) [] [0x3c02f00800124001])) (.tip (readPivot 295 59 1 2 []
  [0x2101746c1010b20001])))) (.fork (.fork (.tip (readPivot 798 800 1 (-4) [] [0x3c02f00800c7c001]))
  (.tip (readPivot 686 459 1 (-8) [0x2401747410102cc03e0274d8202050808404000c80208174741010144004]
  [0x3a0641b032010006c1e0190740c804001343a0581b02c013a3608081ce740c43606202746c1010354007,
  0x4802e8e9b06043c1780701d038013a3a080843c740c802001ca]))) (.fork (.tip (readPivot 551 553 1 (-4)
  [] [0x3c02f008008a0001])) (.tip (readPivot 794 211 2 4
  [0x1040ba3608081cc01f013a6c101036804102e8d820206b007e04e9b04040c50104080012c005]
  [0x3605e023a6c1010d6de0178e80c43a0621b03102000c71d01846c0c204002c8740611b02f81000348005,
  0x7805d1d360c08708e80bc])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 186 190 1 (-4)
  [] [0x1b031008002f4001])) (.tip (readPivot 651 879 2 4
  [0x108080042403f02000ff00f809d36080818201f8174741010260004]
  [0x3a0621b03101000d61e0178e80bc3a0621b03102000a3803c0275d1b0604127740621d031010000d8004]))) (.tip
  (readPivot 984 986 1 4 [] [0x3c03100800f64001]))) (.fork (.tip (readPivot 693 696 1 (-4) [] []))
  (.tip (readPivot 647 649 1 (-4) [] [0x3c02f00800a20001])))) (.fork (.fork (.tip (readPivot 438 444
  1 (-4) [] [])) (.tip (readPivot 500 652 1 4 [0x20817474101015c001]
  [0xe80c43a0621b03101800a2c001]))) (.fork (.tip (readPivot 816 819 1 4 [] [])) (.tip (readPivot 493
  523 1 4 [0x3f02000d500f00800130002]
  [0x2e0d817008007b2028013a6c10106e404802e8d820207f007005d1d040404e012009d746c1810118005, 0x1d])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 17 565 1 4 [0x1f813a6c1010048001]
  [0x740bc020023400f00ba3a6c181046c002])) (.tip (readPivot 727 61 1 4
  [0x1f810005a0082040014801f013a6c1010268003]
  [0x404393016009d746c181085003c0275d1b06041e601100ba360808360e80bc3a05c1b02d0180039c006,
  0x1c017474d83021e4008804e9b]))) (.tip (readPivot 849 937 1 4 [0x20813a6c10101bc001]
  [0x3a0310e81886c0c406003a83a0641b03201000d4c002]))) (.fork (.tip (readPivot 656 658 1 (-4) []
  [0x3c02f00800a44001])) (.tip (readPivot 715 737 1 (-8) [0x4102000d301040800288002]
  [0x6004e9b04043d600e009d36080873802401746c10106cc003])))) (.fork (.fork (.tip (readPivot 33 605 1
  4 [] [0x1d03100800970001])) (.tip (readPivot 447 449 1 4 [] [0x3c03100800700001]))) (.fork (.tip
  (readPivot 332 475 2 8 [0x3f0274d820203b807805d1b040407400f009d3608080e2020813a6c1010184004]
  [0x3a0320d817008e9b0404274740641d02e0d81700c003b4f00b03a05802746c101075c003])) (.tip (readPivot
  395 145 1 (-4) [] [0x1080ba3a080811402201746c10100d8002]))))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 173 181 1 4 [] [])) (.tip (readPivot 65 911 1 (-4)
  [0x8204e9b04040de00fc09d3608081a6020813a6c1010288042020009d01100800264005]
  [0x1c73c02c0e81a00800442740b83605c02746c101086de0170740c80400208012009d746c18106cc006,
  0xe81706c0b804003d63a05e01]))) (.tip (readPivot 461 722 1 (-2) [] []))) (.fork (.tip (readPivot 19
  22 1 (-4) [0x82040008001f817474101007c002]
  [0x1100ba3608084b2022017474d830211dba02e0e81706c0bc060013f7405e1d02f01000054004])) (.tip
  (readPivot 747 365 1 (-2) [] [])))) (.fork (.fork (.fork (.tip (readPivot 89 825 1 4 []
  [0x1d03100800ce0001])) (.tip (readPivot 830 952 2 4
  [0x2e8d820207f008804001f401e0100078008405d1d04040ef00f809d360808182020817474101026000c,
  0x3e02001160108080044c042020010e00f80800430042020010900fc08003fc03e]
  [0x3ae8d83020453c0321d0168740c406000847805c1d03201000205e0160e80c43a0661b032020000d800d,
  0x1473c02e1d0188740c4060024200f00ba3608083c0024013ae8d8302098808804eba360c0824e01e01,
  0xb0f00d07405c1d02e0d81601000692022013a6c1010b5003c0274d82021613c02f1d0178740c43606204,
  0x740641d02f0d81880c006]))) (.tip (readPivot 958 964 1 (-4) []
  [0xf009d36080836001e013a6c10104d0002]))) (.fork (.tip (readPivot 98 698 1 8 [] [])) (.tip
  (readPivot 394 396 1 (-4) [] [0x3c02f0080062c001]))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 182 184 1 (-4) [] [0x3c02f008002dc001])) (.tip (readPivot 122 124 1 4 []
  [0x3c031008001ec001]))) (.tip (readPivot 539 548 1 4 [] []))) (.fork (.tip (readPivot 205 208 1
  (-4) [] [0x1100ba3a6c1810354001])) (.tip (readPivot 111 372 1 4
  [0x1e404102e8d820203c007805d1d360c080dc020810002e008604eba360c0805601f81746c101003c00c,
  0x7e04e9b04040b200fc080029c0410274d820204f007e05d1b040408f00fc09d3608080f4020813a6c101,
  0x3d0274d820206600]
  [0x21363c0331d018808e9b04041dd012009d746c18105f8d817804002e6740d03606402746c101054800a,
  0x70100056ae80bc3a05e0200150bc0310e818809d1b040429b01100ba3a6c18109dde01786c0c40474d82,
  0x740661b02f011d3608086a6f00bc7405e1d02e0d81])))) (.fork (.fork (.tip (readPivot 313 426 1 (-2) []
  [])) (.tip (readPivot 189 404 1 (-4) [0xfc0800044001] [0x780621b02f010002dc001]))) (.fork (.tip
  (readPivot 808 113 1 (-4) [] [])) (.tip (readPivot 236 491 1 (-4) [0x82040015e02281746c1010244002]
  [0x3606202001ec808805d1d0404294017009d746c1810701d01786c0c404000ef00f009d746c1810118006,
  0xf00c4740681d0320d81b810007b8740c4])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 3
  264 1 4 [] [0x1b0310080041c001])) (.tip (readPivot 37 857 1 2
  [0x1040ba3608081fc020813a6c1010304002]
  [0x3a02f8e817c6c0be060035800f809d746c18105600420275d1b060408a740621b031010000d8004]))) (.tip
  (readPivot 135 792 1 (-2) [] []))) (.fork (.tip (readPivot 23 25 1 (-4) [] [0x3c02f00800060001]))
  (.tip (readPivot 681 684 1 (-2) [0x10409d360808130020813a6c1010210002]
  [0xe80bc3a05e1b02e018004c4001])))) (.fork (.fork (.fork (.tip (readPivot 811 814 1 (-4) []
  [0x1e013a6c1010ac8001])) (.tip (readPivot 11 27 1 (-4) [0x104080000c001]
  [0x6c0c4020011800f009d36080821801e017474101041c003]))) (.tip (readPivot 97 99 1 (-4) []
  [0x3c02f00800188001]))) (.fork (.tip (readPivot 477 502 1 4 [] [])) (.tip (readPivot 503 505 1
  (-4) [] [0x3c02f008007e0001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 101 626 1 (-4) []
  [0x3a02f008009c4001])) (.tip (readPivot 826 828 1 4 [] [0x3c03100800cec001]))) (.tip (readPivot
  544 546 1 (-4) [] [0x3c02f00800884001]))) (.fork (.tip (readPivot 645 636 1 (-4) [] [])) (.tip
  (readPivot 117 839 2 (-4) [0xf809d3608081820218174741010260002]
  [0x7804e9b04042f300f009d36080858402201746c1010658003])))) (.fork (.fork (.tip (readPivot 657 464 1
  (-2) [0x1f813a6c10100b8001] [0x11009d746c18106e4001])) (.tip (readPivot 435 234 1 4 []
  [0x3c02e8e9b06043d93a0621b03101000118002]))) (.fork (.tip (readPivot 619 621 1 (-4) []
  [0x3c02f008009b0001])) (.tip (readPivot 194 399 1 (-4) [0x20813a6c101036004102000bd00f80800250003]
  [0xf00c43a06202001401b02f00800638002]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 73 85 1 4 [] [])) (.tip (readPivot 856 954 1 4 [0xfc08003d4001]
  [0x740621b02f01000d6c001]))) (.tip (readPivot 873 901 1 (-4) [] [0x1d02f00800e10001]))) (.fork
  (.tip (readPivot 796 214 1 4 [] [0x1b02f00800354001])) (.tip (readPivot 129 942 1 (-4) []
  [0x7804e9b040431c00f009d36080859001e01746c1010334003])))) (.fork (.fork (.fork (.tip (readPivot
  268 271 1 4 [0x1f813a6c1010048001]
  [0x1b02f008008d004402e8e820209e007805d1d360c0823602201746c1010444004])) (.tip (readPivot 789 378 1
  (-4) [0x104080017c001]
  [0xf00ba3608082aa01e01746c10104900380274d820203f007004e9b040407800f00ba3a6c18100c400b,
  0xd04e81906c0c804002eb01100ba36080855201a013a6c1010a2c0380274d820212a008804e9b0404191,
  0xf00ba3a6c181]))) (.tip (readPivot 779 869 1 4 [0x10408001a4001] []))) (.fork (.tip (readPivot
  648 927 1 2 [] [])) (.tip (readPivot 137 139 1 4 [] [0x3c03100800228001]))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 254 250 1 4 [] [0xf00ba3a6c18102c0001])) (.tip (readPivot 753 725 2 4
  [0x30404102000bb00f80ba36080816e025017474d830204c008805d1d360c0810801f013a6c1010194011,
  0x207d008805d1d360c081de01f01746c10103a00420274d820206c808405d1b04040c93a05e1b02f0100,
  0x36080822201f013a6c101043803a0274d8202084807a04e9b04040ff00f009d746c18103f80440274d82,
  0x8604e9b040411300fc09d]
  [0x36058033a6c1010210d819004e9b04040817805e1b033011d3608080f6e809036050023a6c10100d8010,
  0x3a0581b02a01ba360808262f00b83a0701b03a01ba36080824e740bc3605e02746c1010229e0198e80ac,
  0x310d81880800584f00b4740621b034019d36080851c01e013ae8d83020f0008804eba360c0832cf00b8,
  0x8808e9b0404358780683a0360d81900ce9b0404349780623a02f0e81786c0bc08002f33a062010016a3a,
  0x1e017474d83021c0ba0330d81]))) (.tip (readPivot 305 418 1 2 [] []))) (.fork (.tip (readPivot 239
  980 1 8 [] [0x1e01746c1010404001])) (.tip (readPivot 971 976 1 4 [0x1c01746c1010244001]
  [0x2e8e820214a007805d1b040422b006009d746c1810700e81906c0b804000ef012009d746c1810118007,
  0x1d01406c0a004003dc3a0641b03201000f64038])))) (.fork (.fork (.tip (readPivot 448 454 1 4 [] []))
  (.tip (readPivot 576 962 1 (-4)
  [0xfc09d36080815a021013a6c1010290e81866c0c3040009a01040ba3608080a2020813a6c1010114006,
  0x7c05d1b04040b3]
  [0x3606402746c10108780480275d1b06041b07405a1b031011d3608081cee80c43605e023a6c1010354005,
  0xd81780400782f00b8]))) (.fork (.tip (readPivot 93 809 1 (-8)
  [0x1f813a6c101010803e0274d8202018007e040003201f01746c1010040004]
  [0x3a03200800ca004802e8e9b06042fb740621d031010009c4003])) (.tip (readPivot 132 860 1 4 []
  [0xe817804006b602201746c1010334002])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 5
  269 1 4 [] [0x1b03100800430001])) (.tip (readPivot 408 410 1 (-4) [] [0x3c02f00800664001]))) (.tip
  (readPivot 554 556 1 4 [] [0x3c031008008ac001]))) (.fork (.tip (readPivot 283 87 1 4 []
  [0x8804e9b040423b00f00ba36080827e01e01746c1010054003])) (.tip (readPivot 45 834 1 4 []
  [0x1b03100800d04001])))) (.fork (.fork (.tip (readPivot 799 103 1 (-2) [] [])) (.tip (readPivot
  220 232 1 4 [] [0x3a0310080039c001]))) (.fork (.tip (readPivot 615 852 1 (-4)
  [0x2081746c10100ac001] [0x1b02f00800d4c001])) (.tip (readPivot 862 643 1 (-4) [0x1040800348001]
  [0x3a0621b03101000d0403c02e8e8202145808804e9b04041557805e1d031010000c4004]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 468 496 1 4 [] [0x1e0174741010ac8001])) (.tip (readPivot 783 785 1
  4 [] [0x3c03100800c40001]))) (.tip (readPivot 519 521 1 (-4) [] [0x3c02f00800820001]))) (.fork
  (.tip (readPivot 161 166 1 4 [] [])) (.tip (readPivot 599 916 1 (-4)
  [0x8204e9b04040c300f80ba36080816601f013a6c10102b40410274d82020521b02f80800268005]
  [0x1b03100800e4de0170740c804e8d820210f008804eba360c08360e80b43605a023a6c101039c004])))) (.fork
  (.fork (.tip (readPivot 273 276 1 (-4) [] [0x3c0274d820212c9d031008008ec002])) (.tip (readPivot
  639 641 1 4 [] [0x3c03100800a00001]))) (.fork (.tip (readPivot 630 632 1 (-4) []
  [0x3c02f008009dc001])) (.tip (readPivot 776 780 1 4 []
  [0xe80bc3a06202001a99b03100800c2c03c0275d1b060429b3a0621b03101000774004])))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 260 281 1 (-4) [] [])) (.tip (readPivot 479
  481 1 4 [] [0x3c03100800780001]))) (.tip (readPivot 431 433 1 4 [] [0x3c031008006c0001]))) (.fork
  (.tip (readPivot 732 735 1 (-4) [] [0x3a02f00800b78001])) (.tip (readPivot 712 369 1 (-4)
  [0x7e040015a01f013a6c1010268002] [0xe80bc3a05c1b02f0180039c001])))) (.fork (.fork (.fork (.tip
  (readPivot 741 430 1 (-8) [0x3f020001700fc0800018002] [0x7805e1b02f010002b4001])) (.tip (readPivot
  291 293 1 (-4) [] [0x3c02f00800490001]))) (.tip (readPivot 155 713 1 2 [] [0x3a03080800b20001])))
  (.fork (.tip (readPivot 734 424 1 4 [0x3f02e8d8202030007e04000b4020813a6c10100dc003]
  [0x780621b02f01000b94001])) (.tip (readPivot 957 959 1 (-4) [] [0x3c02f00800ef8001]))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 7 274 1 4 [] [0x1b03100800444001])) (.tip (readPivot 131 133
  1 4 [] [0x3c03100800210001]))) (.tip (readPivot 620 948 1 4 [] [0x24013a6c1010ba0001]))) (.fork
  (.tip (readPivot 804 806 1 4 [] [0x3c03100800c94001])) (.tip (readPivot 213 159 1 (-4) []
  [0xf009d3608087ac01e013a6c1010e70002])))) (.fork (.fork (.tip (readPivot 440 442 1 4 []
  [0x3c031008006e4001])) (.tip (readPivot 541 543 1 4 [] [0x3c03100800878001]))) (.fork (.tip
  (readPivot 337 339 1 (-4) [] [0x3c02f00800548001])) (.tip (readPivot 344 347 1 4
  [0x4102000e600f80800358002] [0xf009d36080870801c0174741010334002])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 13 284 1 4 [] [0x1b0310080046c001])) (.tip (readPivot 708 710 1
  (-4) [] [0x3c02f00800b14001]))) (.tip (readPivot 659 661 1 4 [] [0x3c03100800a50001]))) (.fork
  (.tip (readPivot 795 797 1 (-4) [] [0x3c02f00800c70001])) (.tip (readPivot 746 748 1 (-4) []
  [0x3c02f00800bac001])))) (.fork (.fork (.fork (.tip (readPivot 471 498 1 4 [] [])) (.tip
  (readPivot 210 420 1 4 [0x20810008f007e040018601f810005a0082040014801f013a6c1010268005]
  [0x3ae8d830210a007804eba360c083cc02201746c10106c0e81786c0b404000e77405e1d02f01000354008,
  0xe00ba3a6c1810f200440274d82021c9ba0310e8188080059602801]))) (.tip (readPivot 891 597 1 4
  [0x1f813a6c101017c001] [0x3a03100800950001]))) (.fork (.tip (readPivot 982 537 1 (-4) [] []))
  (.tip (readPivot 517 509 1 4 [0x1f01746c10102e0001]
  [0x2148ba02e0e81706c0900600221740641b02e010008200600275d1b06041b600e009d746c18104e4006,
  0x3a05e1b02f01000e7003802e8e82]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 322 330 1 (-4)
  [] [])) (.tip (readPivot 119 121 1 (-4) [] [0x3c02f008001e0001]))) (.tip (readPivot 242 983 1 (-4)
  [0x1f81746c101025c001] [0x6c0c402003d600f009d746c18106cc002]))) (.fork (.tip (readPivot 801 803 1
  4 [] [0x3c03100800c88001])) (.tip (readPivot 326 328 1 (-4) [] [0x3c02f0080051c001])))) (.fork
  (.fork (.tip (readPivot 67 76 1 4 [] [])) (.tip (readPivot 754 756 1 4 [] [0x3c03100800bcc001])))
  (.fork (.tip (readPivot 851 854 1 (-4) [0x10408001a4001] [0x1e013a6c1010ba0001])) (.tip (readPivot
  906 908 1 4 [] [0x3c03100800e2c001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 78 81 1 4 [] [])) (.tip (readPivot 714 716 1 4 [] [0x3c03100800b2c001]))) (.tip
  (readPivot 312 314 1 (-4) [] [0x3c02f008004e4001]))) (.fork (.tip (readPivot 66 68 1 (-4) []
  [0x3c02f0080010c001])) (.tip (readPivot 726 728 1 (-4) [] [0x3c02f00800b5c001])))) (.fork (.fork
  (.fork (.tip (readPivot 266 602 1 4 [] [0x3a03100800964001])) (.tip (readPivot 835 837 1 (-4) []
  [0x3c02f00800d10001]))) (.tip (readPivot 638 674 1 (-4)
  [0x1e403f02e8d820203c008605d1d360c080dc01f810002e007c04eba360c0805602081746c101003c008,
  0x8405d1b040408f010409d3608080f401f813a6c101]
  [0x3606603746c1010a6de01886c0bc0474d8202136007004eba360c082fc740b43605e02746c1010548006,
  0x3c0311d0188740c436062040015a9b02f00800a85e0170740c4]))) (.fork (.tip (readPivot 434 436 1 (-4)
  [] [0x3c02f008006cc001])) (.tip (readPivot 867 118 1 4
  [0x4040d200fc0ba3a080819a021013a6c101032c04102e8e82020588082040015401f8174741010044007,
  0x4102e8d8202070807e05d1d]
  [0x3a06202746c101062de01886c0bc04e8e820205b9d031008001d5e0188740c43605c03747410100c4008,
  0x310d817809d1d04043417805c1b032011d3608085d601e013ae8d83021549d0310d81780800322f00bc, 0x1d])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 172 174 1 4 [] [0x3c031008002b4001])) (.tip
  (readPivot 123 913 1 4 [0x3f0200105010808003d404102000da01040800160004]
  [0xb6021013a6c1010b2003c02e8d8202106807c05d1b040419900f009d3608081c401d013a6c1010348006,
  0x3a02f0d818808006]))) (.tip (readPivot 532 535 1 4 [] [0x2201747410106cc001]))) (.fork (.tip
  (readPivot 640 47 1 4 [] [])) (.tip (readPivot 676 376 1 4 [0xfc0800300001]
  [0x7805d1d360c08682740bc3605e0200175808804e9b040425400f00ba3a6c18100c4004])))) (.fork (.fork (.tip
  (readPivot 985 550 1 4 [] [0x2201746c1010404001])) (.tip (readPivot 304 306 1 4 []
  [0x3c031008004c4001]))) (.fork (.tip (readPivot 625 629 1 8 []
  [0x3a02e0e81906c0c80600274014009d746c181075c002])) (.tip (readPivot 939 895 1 (-4) []
  [0x3c02e8e82021a0807804e9b04042ee012009d3608085d601e01747410100c4004])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 690 718 1 (-4) [] [])) (.tip (readPivot 125 127 1 (-4) []
  [0x3c02f008001f8001]))) (.tip (readPivot 666 668 1 (-4) [] [0x3c02f00800a6c001]))) (.fork (.tip
  (readPivot 843 845 1 4 [] [0x3c03100800d30001])) (.tip (readPivot 923 925 1 (-4) []
  [0x3c02f00800e70001])))) (.fork (.fork (.tip (readPivot 757 759 1 4 [] [0x3c03100800bd8001]))
  (.tip (readPivot 987 989 1 4 [] [0x3c03100800f70001]))) (.fork (.tip (readPivot 628 702 1 4 []
  [0x24013a6c1010d4c001])) (.tip (readPivot 833 298 1 (-2) [0x1040800260001]
  [0x22013a6c101049c001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 564 35 1 (-4) [] []))
  (.tip (readPivot 235 237 1 (-4) [] [0x3c02f008003b0001]))) (.tip (readPivot 204 206 1 (-4) []
  [0x3c02f00800334001]))) (.fork (.tip (readPivot 670 153 1 (-4) [] [])) (.tip (readPivot 160 162 1
  (-4) [] [0x3c02f00800284001])))) (.fork (.fork (.tip (readPivot 253 255 1 4 []
  [0x3c031008003f8001])) (.tip (readPivot 700 790 1 (-4) [0x10409d36080812601f813a6c10101a4002]
  [0xe80bc3a05e1b02f01800c54e81906c0c804002e801100ba3a6c1810a00003]))) (.fork (.tip (readPivot 460
  462 1 (-4) [] [0x3c02f00800734001])) (.tip (readPivot 653 655 1 4 []
  [0x3c03100800a38001]))))))))))

end KnightMoveScan

end Knot
