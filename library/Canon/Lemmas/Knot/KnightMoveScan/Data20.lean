/-
Data of the scan of the diagram with 38 crossings, part 20.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data19

/-!
# Data of the scan of the counterexample, part 20

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 32 to 33 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 32. -/
noncomputable def step32 : Step where
  points := [27, 65]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x418304d84])) (.tip ([0x418304d84]))) (.fork (.tip ([0x418304d84])) (.tip
    ([0x1d8304d84])))) (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x3e8304d84])))) (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x418304d84]))) (.tip
    ([0x3a8304d84]))) (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x418304d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84])))
    (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84])))) (.fork (.fork (.tip ([0x3e8304d84]))
    (.tip ([0x1d8304d84]))) (.tip ([0x418304d84])))) (.fork (.fork (.fork (.tip ([0x3a8304d84]))
    (.tip ([0x3a8304d84]))) (.tip ([0x3e8304d84]))) (.fork (.fork (.tip ([0x418304d84])) (.tip
    ([0x3e8304d84]))) (.tip ([0x3e8304d84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x1d8304d84]))) (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))))
    (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3a8304d84]))) (.tip ([0x3e8304d84])))) (.fork
    (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3e8304d84]))) (.fork
    (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3a8304d84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3a8304d84]))) (.tip ([0x418304d84]))) (.fork
    (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x418304d84])))) (.fork (.fork
    (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x418304d84]))) (.fork (.fork
    (.tip ([0x3e8304d84])) (.tip ([0x1d8304d84]))) (.tip ([0x3e8304d84]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.fork (.tip
    ([0x3e8304d84])) (.tip ([0x3e8304d84])))) (.fork (.fork (.tip ([0x418304d84])) (.tip
    ([0x3a8304d84]))) (.tip ([0x3e8304d84])))) (.fork (.fork (.fork (.tip ([0x1d8304d84])) (.tip
    ([0x3a8304d84]))) (.tip ([0x3e8304d84]))) (.fork (.fork (.tip ([0x418304d84])) (.tip
    ([0x3e8304d84]))) (.tip ([0x3e8304d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x418304d84]))
    (.tip ([0x418304d84]))) (.tip ([0x418304d84]))) (.fork (.fork (.tip ([0x3e8304d84])) (.tip
    ([0x3a8304d84]))) (.tip ([0x3e8304d84])))) (.fork (.fork (.fork (.tip ([0x3a8304d84])) (.tip
    ([0x3a8304d84]))) (.tip ([0x418304d84]))) (.fork (.fork (.tip ([0x418304d84])) (.tip
    ([0x3a8304d84]))) (.tip ([0x3e8304d84])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d8304d84])) (.tip ([0x3e8304d84]))) (.fork (.tip ([0x418304d84])) (.tip ([0x1d8304d84]))))
    (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x418304d84])))) (.fork
    (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x1d8304d84]))) (.fork
    (.fork (.tip ([0x3a8304d84])) (.tip ([0x3a8304d84]))) (.tip ([0x418304d84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3e8304d84]))) (.fork
    (.fork (.tip ([0x3a8304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3e8304d84])))) (.fork (.fork
    (.fork (.tip ([0x3e8304d84])) (.tip ([0x1d8304d84]))) (.tip ([0x418304d84]))) (.fork (.fork
    (.tip ([0x3e8304d84])) (.tip ([0x1d8304d84]))) (.tip ([0x3e8304d84])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.fork (.tip
    ([0x3a8304d84])) (.tip ([0x3e8304d84])))) (.fork (.fork (.tip ([0x3a8304d84])) (.tip
    ([0x3e8304d84]))) (.tip ([0x418304d84])))) (.fork (.fork (.fork (.tip ([0x1d8304d84])) (.tip
    ([0x3e8304d84]))) (.tip ([0x418304d84]))) (.fork (.fork (.tip ([0x418304d84])) (.tip
    ([0x3e8304d84]))) (.tip ([0x3e8304d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x418304d84]))
    (.tip ([0x418304d84]))) (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84])))) (.fork (.fork
    (.tip ([0x3a8304d84])) (.tip ([0x1d8304d84]))) (.tip ([0x418304d84])))) (.fork (.fork (.fork
    (.tip ([0x3a8304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x418304d84]))) (.fork (.fork (.tip
    ([0x3e8304d84])) (.tip ([0x3a8304d84]))) (.tip ([0x3e8304d84])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3e8304d84])) (.tip ([0x418304d84]))) (.fork (.tip ([0x418304d84])) (.tip
    ([0x1d8304d84])))) (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x3e8304d84])))) (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3a8304d84]))) (.tip
    ([0x3e8304d84]))) (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x418304d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3a8304d84])))
    (.tip ([0x418304d84]))) (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3a8304d84]))) (.tip
    ([0x418304d84])))) (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x1d8304d84]))) (.tip
    ([0x418304d84]))) (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x3e8304d84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip
    ([0x3e8304d84]))) (.fork (.tip ([0x3e8304d84])) (.tip ([0x1d8304d84])))) (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x3a8304d84]))) (.tip ([0x418304d84])))) (.fork (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x418304d84]))) (.fork (.fork (.tip
    ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3e8304d84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x418304d84])) (.tip ([0x418304d84]))) (.tip ([0x3a8304d84]))) (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x418304d84])))) (.fork (.fork (.fork (.tip
    ([0x3a8304d84])) (.tip ([0x418304d84]))) (.tip ([0x418304d84]))) (.fork (.fork (.tip
    ([0x1d8304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3e8304d84])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1d8304d84])) (.tip ([0x3e8304d84]))) (.fork (.tip ([0x3a8304d84])) (.tip
    ([0x1d8304d84])))) (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x1d8304d84]))) (.tip
    ([0x418304d84])))) (.fork (.fork (.fork (.tip ([0x3a8304d84])) (.tip ([0x3a8304d84]))) (.tip
    ([0x3e8304d84]))) (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x3a8304d84]))) (.tip
    ([0x418304d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d8304d84])) (.tip ([0x418304d84])))
    (.tip ([0x3a8304d84]))) (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3a8304d84]))) (.tip
    ([0x3e8304d84])))) (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x418304d84]))) (.fork (.fork (.tip ([0x3a8304d84])) (.tip ([0x1d8304d84]))) (.tip
    ([0x418304d84]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x418304d84]))) (.fork (.tip ([0x3e8304d84])) (.tip ([0x1d8304d84]))))
    (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x3a8304d84]))) (.tip ([0x418304d84])))) (.fork
    (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x418304d84]))) (.fork
    (.fork (.tip ([0x418304d84])) (.tip ([0x3a8304d84]))) (.tip ([0x418304d84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x418304d84]))) (.fork (.tip ([0x418304d84])) (.tip
    ([0x3a8304d84])))) (.fork (.fork (.tip ([0x3a8304d84])) (.tip ([0x1d8304d84]))) (.tip
    ([0x418304d84])))) (.fork (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x3e8304d84]))) (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x3a8304d84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip
    ([0x1d8304d84]))) (.fork (.tip ([0x418304d84])) (.tip ([0x3a8304d84])))) (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3a8304d84])))) (.fork (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x418304d84]))) (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x3a8304d84]))) (.tip ([0x3a8304d84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x418304d84])) (.tip ([0x3a8304d84]))) (.tip ([0x3e8304d84]))) (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x1d8304d84]))) (.tip ([0x418304d84])))) (.fork (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3e8304d84]))) (.fork (.fork (.tip
    ([0x3e8304d84])) (.tip ([0x1d8304d84]))) (.tip ([0x1d8304d84]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.fork (.tip ([0x3e8304d84])) (.tip
    ([0x3a8304d84])))) (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3a8304d84]))) (.tip
    ([0x418304d84])))) (.fork (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x418304d84]))) (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x1d8304d84]))) (.tip
    ([0x418304d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x418304d84])))
    (.tip ([0x3e8304d84]))) (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x1d8304d84]))) (.tip
    ([0x3e8304d84])))) (.fork (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x3e8304d84]))) (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x418304d84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d8304d84])) (.tip
    ([0x1d8304d84]))) (.fork (.tip ([0x3e8304d84])) (.tip ([0x1d8304d84])))) (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x1d8304d84]))) (.tip ([0x418304d84])))) (.fork (.fork (.fork (.tip
    ([0x3a8304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3e8304d84]))) (.fork (.fork (.tip
    ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3e8304d84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3a8304d84]))) (.fork (.fork (.tip
    ([0x3e8304d84])) (.tip ([0x3a8304d84]))) (.tip ([0x418304d84])))) (.fork (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3e8304d84]))) (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3a8304d84])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x418304d84]))) (.fork (.tip
    ([0x418304d84])) (.tip ([0x3a8304d84])))) (.fork (.fork (.tip ([0x418304d84])) (.tip
    ([0x3e8304d84]))) (.tip ([0x418304d84])))) (.fork (.fork (.fork (.tip ([0x1d8304d84])) (.tip
    ([0x3a8304d84]))) (.tip ([0x3e8304d84]))) (.fork (.fork (.tip ([0x418304d84])) (.tip
    ([0x3e8304d84]))) (.tip ([0x418304d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3e8304d84]))
    (.tip ([0x3e8304d84]))) (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84])))) (.fork (.fork
    (.tip ([0x3a8304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3e8304d84])))) (.fork (.fork (.fork
    (.tip ([0x3e8304d84])) (.tip ([0x3a8304d84]))) (.tip ([0x418304d84]))) (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x418304d84])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.fork (.tip ([0x3e8304d84])) (.tip
    ([0x1d8304d84])))) (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3a8304d84]))) (.tip
    ([0x418304d84])))) (.fork (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x1d8304d84]))) (.tip
    ([0x3e8304d84]))) (.fork (.fork (.tip ([0x3a8304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x418304d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3a8304d84])))
    (.tip ([0x418304d84]))) (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x418304d84])))) (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x418304d84]))) (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x3a8304d84]))) (.tip
    ([0x3e8304d84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip
    ([0x3e8304d84]))) (.fork (.tip ([0x418304d84])) (.tip ([0x1d8304d84])))) (.fork (.fork (.tip
    ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x418304d84])))) (.fork (.fork (.fork (.tip
    ([0x3e8304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3e8304d84]))) (.fork (.fork (.tip
    ([0x3a8304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x3e8304d84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip ([0x418304d84]))) (.fork (.fork (.tip
    ([0x3e8304d84])) (.tip ([0x1d8304d84]))) (.tip ([0x418304d84])))) (.fork (.fork (.fork (.tip
    ([0x3e8304d84])) (.tip ([0x418304d84]))) (.tip ([0x418304d84]))) (.fork (.fork (.tip
    ([0x3e8304d84])) (.tip ([0x3a8304d84]))) (.tip ([0x418304d84])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1d8304d84])) (.tip ([0x3e8304d84]))) (.fork (.tip ([0x418304d84])) (.tip
    ([0x1d8304d84])))) (.fork (.fork (.tip ([0x3e8304d84])) (.tip ([0x1d8304d84]))) (.tip
    ([0x3e8304d84])))) (.fork (.fork (.fork (.tip ([0x3a8304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x1d8304d84]))) (.fork (.fork (.tip ([0x3a8304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x418304d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d8304d84])) (.tip ([0x3e8304d84])))
    (.tip ([0x3a8304d84]))) (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3a8304d84]))) (.tip
    ([0x418304d84])))) (.fork (.fork (.fork (.tip ([0x418304d84])) (.tip ([0x3e8304d84]))) (.tip
    ([0x418304d84]))) (.fork (.fork (.tip ([0x3a8304d84])) (.tip ([0x1d8304d84]))) (.tip
    ([0x3e8304d84])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x408300d84]))) (.fork (.tip ([0x408300d84])) (.tip ([0x1d8300d84]))))
    (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3e8300d84])))) (.fork
    (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x408300d84]))) (.tip ([0x3a8300d84]))) (.fork
    (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x408300d84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.fork (.tip ([0x408300d84])) (.tip
    ([0x3e8300d84])))) (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x1d8300d84]))) (.tip
    ([0x408300d84])))) (.fork (.fork (.fork (.tip ([0x3a8300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x3e8300d84]))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x3e8300d84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip
    ([0x1d8300d84]))) (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84])))) (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip ([0x3e8300d84])))) (.fork (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3e8300d84]))) (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3a8300d84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip ([0x408300d84]))) (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x408300d84])))) (.fork (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x408300d84]))) (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x1d8300d84]))) (.tip ([0x3e8300d84]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.fork (.tip ([0x3e8300d84])) (.tip
    ([0x3e8300d84])))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x3e8300d84])))) (.fork (.fork (.fork (.tip ([0x1d8300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x3e8300d84]))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x3e8300d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x408300d84])))
    (.tip ([0x408300d84]))) (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x3e8300d84])))) (.fork (.fork (.fork (.tip ([0x3a8300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x408300d84]))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x3e8300d84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d8300d84])) (.tip
    ([0x3e8300d84]))) (.fork (.tip ([0x408300d84])) (.tip ([0x1d8300d84])))) (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x408300d84])))) (.fork (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x1d8300d84]))) (.fork (.fork (.tip
    ([0x3a8300d84])) (.tip ([0x3a8300d84]))) (.tip ([0x408300d84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3e8300d84]))) (.fork (.fork (.tip
    ([0x3a8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3e8300d84])))) (.fork (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x1d8300d84]))) (.tip ([0x408300d84]))) (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x1d8300d84]))) (.tip ([0x3e8300d84])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.fork (.tip
    ([0x3a8300d84])) (.tip ([0x3e8300d84])))) (.fork (.fork (.tip ([0x3a8300d84])) (.tip
    ([0x3e8300d84]))) (.tip ([0x408300d84])))) (.fork (.fork (.fork (.tip ([0x1d8300d84])) (.tip
    ([0x3e8300d84]))) (.tip ([0x408300d84]))) (.fork (.fork (.tip ([0x408300d84])) (.tip
    ([0x3e8300d84]))) (.tip ([0x3e8300d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x408300d84]))
    (.tip ([0x408300d84]))) (.fork (.tip ([0x3e8300d84])) (.tip ([0x3e8300d84])))) (.fork (.fork
    (.tip ([0x3a8300d84])) (.tip ([0x1d8300d84]))) (.tip ([0x408300d84])))) (.fork (.fork (.fork
    (.tip ([0x3a8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x408300d84]))) (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x3a8300d84]))) (.tip ([0x3e8300d84])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3e8300d84])) (.tip ([0x408300d84]))) (.fork (.tip ([0x408300d84])) (.tip
    ([0x1d8300d84])))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x3e8300d84])))) (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x3e8300d84]))) (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x408300d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3a8300d84])))
    (.tip ([0x408300d84]))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x408300d84])))) (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x1d8300d84]))) (.tip
    ([0x408300d84]))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x3e8300d84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip
    ([0x3e8300d84]))) (.fork (.tip ([0x3e8300d84])) (.tip ([0x1d8300d84])))) (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip ([0x408300d84])))) (.fork (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x408300d84]))) (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3e8300d84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x408300d84])) (.tip ([0x408300d84]))) (.tip ([0x3a8300d84]))) (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x408300d84])))) (.fork (.fork (.fork (.tip
    ([0x3a8300d84])) (.tip ([0x408300d84]))) (.tip ([0x408300d84]))) (.fork (.fork (.tip
    ([0x1d8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3e8300d84])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1d8300d84])) (.tip ([0x3e8300d84]))) (.fork (.tip ([0x3a8300d84])) (.tip
    ([0x1d8300d84])))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x1d8300d84]))) (.tip
    ([0x408300d84])))) (.fork (.fork (.fork (.tip ([0x3a8300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x3e8300d84]))) (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x408300d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d8300d84])) (.tip ([0x408300d84])))
    (.tip ([0x3a8300d84]))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x3e8300d84])))) (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x408300d84]))) (.fork (.fork (.tip ([0x3a8300d84])) (.tip ([0x1d8300d84]))) (.tip
    ([0x408300d84]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x408300d84]))) (.fork (.tip ([0x3e8300d84])) (.tip ([0x1d8300d84]))))
    (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x3a8300d84]))) (.tip ([0x408300d84])))) (.fork
    (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x408300d84]))) (.fork
    (.fork (.tip ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip ([0x408300d84]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x408300d84]))) (.fork (.tip ([0x408300d84])) (.tip
    ([0x3a8300d84])))) (.fork (.fork (.tip ([0x3a8300d84])) (.tip ([0x1d8300d84]))) (.tip
    ([0x408300d84])))) (.fork (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x3e8300d84]))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x3a8300d84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip
    ([0x1d8300d84]))) (.fork (.tip ([0x408300d84])) (.tip ([0x3a8300d84])))) (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3a8300d84])))) (.fork (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x408300d84]))) (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip ([0x3a8300d84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip ([0x3e8300d84]))) (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x1d8300d84]))) (.tip ([0x408300d84])))) (.fork (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3e8300d84]))) (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x1d8300d84]))) (.tip ([0x1d8300d84]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.fork (.tip ([0x3e8300d84])) (.tip
    ([0x3a8300d84])))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x408300d84])))) (.fork (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x408300d84]))) (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x1d8300d84]))) (.tip
    ([0x408300d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x408300d84])))
    (.tip ([0x3e8300d84]))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x1d8300d84]))) (.tip
    ([0x3e8300d84])))) (.fork (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x3e8300d84]))) (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x408300d84])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d8300d84])) (.tip
    ([0x1d8300d84]))) (.fork (.tip ([0x3e8300d84])) (.tip ([0x1d8300d84])))) (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x1d8300d84]))) (.tip ([0x408300d84])))) (.fork (.fork (.fork (.tip
    ([0x3a8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3e8300d84]))) (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3e8300d84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3a8300d84]))) (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x3a8300d84]))) (.tip ([0x408300d84])))) (.fork (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3e8300d84]))) (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3a8300d84])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x408300d84]))) (.fork (.tip
    ([0x408300d84])) (.tip ([0x3a8300d84])))) (.fork (.fork (.tip ([0x408300d84])) (.tip
    ([0x3e8300d84]))) (.tip ([0x408300d84])))) (.fork (.fork (.fork (.tip ([0x1d8300d84])) (.tip
    ([0x3a8300d84]))) (.tip ([0x3e8300d84]))) (.fork (.fork (.tip ([0x408300d84])) (.tip
    ([0x3e8300d84]))) (.tip ([0x408300d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x3e8300d84]))
    (.tip ([0x3e8300d84]))) (.fork (.tip ([0x3e8300d84])) (.tip ([0x3e8300d84])))) (.fork (.fork
    (.tip ([0x3a8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3e8300d84])))) (.fork (.fork (.fork
    (.tip ([0x3e8300d84])) (.tip ([0x3a8300d84]))) (.tip ([0x408300d84]))) (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x408300d84])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.fork (.tip ([0x3e8300d84])) (.tip
    ([0x1d8300d84])))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x408300d84])))) (.fork (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x1d8300d84]))) (.tip
    ([0x3e8300d84]))) (.fork (.fork (.tip ([0x3a8300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x408300d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3a8300d84])))
    (.tip ([0x408300d84]))) (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x408300d84])))) (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x408300d84]))) (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x3e8300d84]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip
    ([0x3e8300d84]))) (.fork (.tip ([0x408300d84])) (.tip ([0x1d8300d84])))) (.fork (.fork (.tip
    ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x408300d84])))) (.fork (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3e8300d84]))) (.fork (.fork (.tip
    ([0x3a8300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x3e8300d84]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip ([0x408300d84]))) (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x1d8300d84]))) (.tip ([0x408300d84])))) (.fork (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x408300d84]))) (.tip ([0x408300d84]))) (.fork (.fork (.tip
    ([0x3e8300d84])) (.tip ([0x3a8300d84]))) (.tip ([0x408300d84])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1d8300d84])) (.tip ([0x3e8300d84]))) (.fork (.tip ([0x408300d84])) (.tip
    ([0x1d8300d84])))) (.fork (.fork (.tip ([0x3e8300d84])) (.tip ([0x1d8300d84]))) (.tip
    ([0x3e8300d84])))) (.fork (.fork (.fork (.tip ([0x3a8300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x1d8300d84]))) (.fork (.fork (.tip ([0x3a8300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x408300d84]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d8300d84])) (.tip ([0x3e8300d84])))
    (.tip ([0x3a8300d84]))) (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3a8300d84]))) (.tip
    ([0x408300d84])))) (.fork (.fork (.fork (.tip ([0x408300d84])) (.tip ([0x3e8300d84]))) (.tip
    ([0x408300d84]))) (.fork (.fork (.tip ([0x3a8300d84])) (.tip ([0x1d8300d84]))) (.tip
    ([0x3e8300d84]))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 641)) (.fork (.tip 320) (.tip 910))) (.fork (.fork (.tip 163) (.tip 782)) (.tip 479)))
    (.fork (.fork (.fork (.tip 86) (.tip 715)) (.tip 399)) (.fork (.fork (.tip 244) (.tip 846))
    (.tip 564)))) (.fork (.fork (.fork (.fork (.tip 42) (.tip 677)) (.fork (.tip 360) (.tip 942)))
    (.fork (.fork (.tip 206) (.tip 814)) (.tip 521))) (.fork (.fork (.fork (.tip 124) (.tip 748))
    (.tip 436)) (.fork (.fork (.tip 282) (.tip 878)) (.tip 605))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 24) (.tip 660)) (.fork (.tip 339) (.tip 926))) (.fork (.fork (.tip 184) (.tip 798))
    (.tip 501))) (.fork (.fork (.fork (.tip 105) (.tip 732)) (.tip 419)) (.fork (.fork (.tip 265)
    (.tip 862)) (.tip 584)))) (.fork (.fork (.fork (.fork (.tip 64) (.tip 698)) (.tip 380)) (.fork
    (.fork (.tip 224) (.tip 830)) (.tip 542))) (.fork (.fork (.fork (.tip 140) (.tip 766)) (.tip
    457)) (.fork (.fork (.tip 302) (.tip 894)) (.tip 624)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 12) (.tip 652)) (.fork (.tip 330) (.tip 918))) (.fork (.fork (.tip 172) (.tip 790))
    (.tip 490))) (.fork (.fork (.fork (.tip 96) (.tip 724)) (.tip 409)) (.fork (.fork (.tip 256)
    (.tip 854)) (.tip 575)))) (.fork (.fork (.fork (.fork (.tip 53) (.tip 687)) (.tip 370)) (.fork
    (.fork (.tip 214) (.tip 822)) (.tip 532))) (.fork (.fork (.fork (.tip 132) (.tip 756)) (.tip
    446)) (.fork (.fork (.tip 293) (.tip 886)) (.tip 614))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 34) (.tip 669)) (.fork (.tip 350) (.tip 934))) (.fork (.fork (.tip 196) (.tip 806)) (.tip
    510))) (.fork (.fork (.fork (.tip 115) (.tip 740)) (.tip 428)) (.fork (.fork (.tip 274) (.tip
    870)) (.tip 594)))) (.fork (.fork (.fork (.fork (.tip 76) (.tip 706)) (.tip 391)) (.fork (.fork
    (.tip 234) (.tip 838)) (.tip 554))) (.fork (.fork (.fork (.tip 152) (.tip 774)) (.tip 468))
    (.fork (.fork (.tip 311) (.tip 902)) (.tip 632))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 6) (.tip 647)) (.fork (.tip 325) (.tip 914))) (.fork (.fork (.tip 167) (.tip 786))
    (.tip 484))) (.fork (.fork (.fork (.tip 92) (.tip 720)) (.tip 404)) (.fork (.fork (.tip 250)
    (.tip 850)) (.tip 570)))) (.fork (.fork (.fork (.fork (.tip 48) (.tip 682)) (.fork (.tip 366)
    (.tip 946))) (.fork (.fork (.tip 210) (.tip 818)) (.tip 527))) (.fork (.fork (.fork (.tip 128)
    (.tip 752)) (.tip 440)) (.fork (.fork (.tip 288) (.tip 882)) (.tip 609))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 30) (.tip 664)) (.fork (.tip 345) (.tip 930))) (.fork (.fork (.tip 190)
    (.tip 802)) (.tip 505))) (.fork (.fork (.fork (.tip 110) (.tip 736)) (.tip 424)) (.fork (.fork
    (.tip 270) (.tip 866)) (.tip 588)))) (.fork (.fork (.fork (.fork (.tip 70) (.tip 702)) (.tip
    385)) (.fork (.fork (.tip 229) (.tip 834)) (.tip 548))) (.fork (.fork (.fork (.tip 146) (.tip
    770)) (.tip 462)) (.fork (.fork (.tip 306) (.tip 898)) (.tip 628)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 18) (.tip 656)) (.fork (.tip 334) (.tip 922))) (.fork (.fork (.tip
    178) (.tip 794)) (.tip 495))) (.fork (.fork (.fork (.tip 100) (.tip 728)) (.tip 414)) (.fork
    (.fork (.tip 261) (.tip 858)) (.tip 580)))) (.fork (.fork (.fork (.fork (.tip 58) (.tip 693))
    (.tip 375)) (.fork (.fork (.tip 219) (.tip 826)) (.tip 536))) (.fork (.fork (.fork (.tip 136)
    (.tip 760)) (.tip 451)) (.fork (.fork (.tip 298) (.tip 890)) (.tip 619))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 38) (.tip 673)) (.fork (.tip 355) (.tip 938))) (.fork (.fork (.tip 201)
    (.tip 810)) (.tip 516))) (.fork (.fork (.fork (.tip 120) (.tip 744)) (.tip 432)) (.fork (.fork
    (.tip 278) (.tip 874)) (.tip 599)))) (.fork (.fork (.fork (.fork (.tip 82) (.tip 710)) (.tip
    395)) (.fork (.fork (.tip 238) (.tip 842)) (.tip 559))) (.fork (.fork (.fork (.tip 157) (.tip
    778)) (.tip 473)) (.fork (.fork (.tip 316) (.tip 906)) (.tip 636)))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 644)) (.fork (.tip 323) (.tip 912))) (.fork
    (.fork (.tip 165) (.tip 784)) (.tip 481))) (.fork (.fork (.fork (.tip 89) (.tip 718)) (.tip
    401)) (.fork (.fork (.tip 247) (.tip 848)) (.tip 567)))) (.fork (.fork (.fork (.fork (.tip 45)
    (.tip 679)) (.fork (.tip 363) (.tip 944))) (.fork (.fork (.tip 208) (.tip 816)) (.tip 524)))
    (.fork (.fork (.fork (.tip 126) (.tip 750)) (.tip 438)) (.fork (.fork (.tip 285) (.tip 880))
    (.tip 607))))) (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 662)) (.fork (.tip 342) (.tip
    928))) (.fork (.fork (.tip 187) (.tip 800)) (.tip 503))) (.fork (.fork (.fork (.tip 107) (.tip
    734)) (.tip 421)) (.fork (.fork (.tip 267) (.tip 864)) (.tip 586)))) (.fork (.fork (.fork (.fork
    (.tip 67) (.tip 700)) (.tip 383)) (.fork (.fork (.tip 226) (.tip 832)) (.tip 545))) (.fork
    (.fork (.fork (.tip 143) (.tip 768)) (.tip 460)) (.fork (.fork (.tip 304) (.tip 896)) (.tip
    626)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 654)) (.fork (.tip 332)
    (.tip 920))) (.fork (.fork (.tip 175) (.tip 792)) (.tip 492))) (.fork (.fork (.fork (.tip 98)
    (.tip 726)) (.tip 411)) (.fork (.fork (.tip 259) (.tip 856)) (.tip 577)))) (.fork (.fork (.fork
    (.fork (.tip 56) (.tip 690)) (.tip 373)) (.fork (.fork (.tip 216) (.tip 824)) (.tip 534)))
    (.fork (.fork (.fork (.tip 134) (.tip 758)) (.tip 449)) (.fork (.fork (.tip 296) (.tip 888))
    (.tip 616))))) (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip 671)) (.fork (.tip 353) (.tip
    936))) (.fork (.fork (.tip 198) (.tip 808)) (.tip 513))) (.fork (.fork (.fork (.tip 118) (.tip
    742)) (.tip 430)) (.fork (.fork (.tip 276) (.tip 872)) (.tip 597)))) (.fork (.fork (.fork (.fork
    (.tip 79) (.tip 708)) (.tip 393)) (.fork (.fork (.tip 236) (.tip 840)) (.tip 556))) (.fork
    (.fork (.fork (.tip 154) (.tip 776)) (.tip 471)) (.fork (.fork (.tip 313) (.tip 904)) (.tip
    634))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 649)) (.fork (.tip
    327) (.tip 916))) (.fork (.fork (.tip 169) (.tip 788)) (.tip 487))) (.fork (.fork (.fork (.tip
    94) (.tip 722)) (.tip 407)) (.fork (.fork (.tip 253) (.tip 852)) (.tip 572)))) (.fork (.fork
    (.fork (.fork (.tip 51) (.tip 685)) (.fork (.tip 368) (.tip 948))) (.fork (.fork (.tip 212)
    (.tip 820)) (.tip 530))) (.fork (.fork (.fork (.tip 130) (.tip 754)) (.tip 443)) (.fork (.fork
    (.tip 290) (.tip 884)) (.tip 611))))) (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip 667))
    (.fork (.tip 348) (.tip 932))) (.fork (.fork (.tip 193) (.tip 804)) (.tip 507))) (.fork (.fork
    (.fork (.tip 113) (.tip 738)) (.tip 426)) (.fork (.fork (.tip 272) (.tip 868)) (.tip 591))))
    (.fork (.fork (.fork (.fork (.tip 73) (.tip 704)) (.tip 388)) (.fork (.fork (.tip 232) (.tip
    836)) (.tip 551))) (.fork (.fork (.fork (.tip 149) (.tip 772)) (.tip 465)) (.fork (.fork (.tip
    309) (.tip 900)) (.tip 630)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 658))
    (.fork (.tip 336) (.tip 924))) (.fork (.fork (.tip 181) (.tip 796)) (.tip 498))) (.fork (.fork
    (.fork (.tip 103) (.tip 730)) (.tip 417)) (.fork (.fork (.tip 263) (.tip 860)) (.tip 582))))
    (.fork (.fork (.fork (.fork (.tip 61) (.tip 696)) (.tip 377)) (.fork (.fork (.tip 222) (.tip
    828)) (.tip 539))) (.fork (.fork (.fork (.tip 138) (.tip 763)) (.tip 454)) (.fork (.fork (.tip
    300) (.tip 892)) (.tip 621))))) (.fork (.fork (.fork (.fork (.fork (.tip 40) (.tip 675)) (.fork
    (.tip 357) (.tip 940))) (.fork (.fork (.tip 204) (.tip 812)) (.tip 519))) (.fork (.fork (.fork
    (.tip 122) (.tip 746)) (.tip 434)) (.fork (.fork (.tip 280) (.tip 876)) (.tip 602)))) (.fork
    (.fork (.fork (.fork (.tip 84) (.tip 713)) (.tip 397)) (.fork (.fork (.tip 241) (.tip 844))
    (.tip 561))) (.fork (.fork (.fork (.tip 160) (.tip 780)) (.tip 476)) (.fork (.fork (.tip 318)
    (.tip 908)) (.tip 639))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 2) (.tip 643)) (.fork (.tip 322) (.tip 911))) (.fork (.fork (.tip 164) (.tip 783)) (.tip
    480))) (.fork (.fork (.fork (.tip 88) (.tip 717)) (.tip 400)) (.fork (.fork (.tip 246) (.tip
    847)) (.tip 566)))) (.fork (.fork (.fork (.fork (.tip 44) (.tip 678)) (.fork (.tip 362) (.tip
    943))) (.fork (.fork (.tip 207) (.tip 815)) (.tip 523))) (.fork (.fork (.fork (.tip 125) (.tip
    749)) (.tip 437)) (.fork (.fork (.tip 284) (.tip 879)) (.tip 606))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 26) (.tip 661)) (.fork (.tip 341) (.tip 927))) (.fork (.fork (.tip 186)
    (.tip 799)) (.tip 502))) (.fork (.fork (.fork (.tip 106) (.tip 733)) (.tip 420)) (.fork (.fork
    (.tip 266) (.tip 863)) (.tip 585)))) (.fork (.fork (.fork (.fork (.tip 66) (.tip 699)) (.tip
    382)) (.fork (.fork (.tip 225) (.tip 831)) (.tip 544))) (.fork (.fork (.fork (.tip 142) (.tip
    767)) (.tip 459)) (.fork (.fork (.tip 303) (.tip 895)) (.tip 625)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 14) (.tip 653)) (.fork (.tip 331) (.tip 919))) (.fork (.fork (.tip
    174) (.tip 791)) (.tip 491))) (.fork (.fork (.fork (.tip 97) (.tip 725)) (.tip 410)) (.fork
    (.fork (.tip 258) (.tip 855)) (.tip 576)))) (.fork (.fork (.fork (.fork (.tip 55) (.tip 689))
    (.tip 372)) (.fork (.fork (.tip 215) (.tip 823)) (.tip 533))) (.fork (.fork (.fork (.tip 133)
    (.tip 757)) (.tip 448)) (.fork (.fork (.tip 295) (.tip 887)) (.tip 615))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 35) (.tip 670)) (.fork (.tip 352) (.tip 935))) (.fork (.fork (.tip 197)
    (.tip 807)) (.tip 512))) (.fork (.fork (.fork (.tip 117) (.tip 741)) (.tip 429)) (.fork (.fork
    (.tip 275) (.tip 871)) (.tip 596)))) (.fork (.fork (.fork (.fork (.tip 78) (.tip 707)) (.tip
    392)) (.fork (.fork (.tip 235) (.tip 839)) (.tip 555))) (.fork (.fork (.fork (.tip 153) (.tip
    775)) (.tip 470)) (.fork (.fork (.tip 312) (.tip 903)) (.tip 633))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 8) (.tip 648)) (.fork (.tip 326) (.tip 915))) (.fork (.fork
    (.tip 168) (.tip 787)) (.tip 486))) (.fork (.fork (.fork (.tip 93) (.tip 721)) (.tip 406))
    (.fork (.fork (.tip 252) (.tip 851)) (.tip 571)))) (.fork (.fork (.fork (.fork (.tip 50) (.tip
    684)) (.fork (.tip 367) (.tip 947))) (.fork (.fork (.tip 211) (.tip 819)) (.tip 529))) (.fork
    (.fork (.fork (.tip 129) (.tip 753)) (.tip 442)) (.fork (.fork (.tip 289) (.tip 883)) (.tip
    610))))) (.fork (.fork (.fork (.fork (.fork (.tip 31) (.tip 666)) (.fork (.tip 347) (.tip 931)))
    (.fork (.fork (.tip 192) (.tip 803)) (.tip 506))) (.fork (.fork (.fork (.tip 112) (.tip 737))
    (.tip 425)) (.fork (.fork (.tip 271) (.tip 867)) (.tip 590)))) (.fork (.fork (.fork (.fork (.tip
    72) (.tip 703)) (.tip 387)) (.fork (.fork (.tip 231) (.tip 835)) (.tip 550))) (.fork (.fork
    (.fork (.tip 148) (.tip 771)) (.tip 464)) (.fork (.fork (.tip 308) (.tip 899)) (.tip 629))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 20) (.tip 657)) (.fork (.tip 335) (.tip 923)))
    (.fork (.fork (.tip 180) (.tip 795)) (.tip 497))) (.fork (.fork (.fork (.tip 102) (.tip 729))
    (.tip 416)) (.fork (.fork (.tip 262) (.tip 859)) (.tip 581)))) (.fork (.fork (.fork (.fork (.tip
    60) (.tip 695)) (.tip 376)) (.fork (.fork (.tip 221) (.tip 827)) (.tip 538))) (.fork (.fork
    (.fork (.tip 137) (.tip 762)) (.tip 453)) (.fork (.fork (.tip 299) (.tip 891)) (.tip 620)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 39) (.tip 674)) (.fork (.tip 356) (.tip 939))) (.fork
    (.fork (.tip 203) (.tip 811)) (.tip 518))) (.fork (.fork (.fork (.tip 121) (.tip 745)) (.tip
    433)) (.fork (.fork (.tip 279) (.tip 875)) (.tip 601)))) (.fork (.fork (.fork (.fork (.tip 83)
    (.tip 712)) (.tip 396)) (.fork (.fork (.tip 240) (.tip 843)) (.tip 560))) (.fork (.fork (.fork
    (.tip 159) (.tip 779)) (.tip 475)) (.fork (.fork (.tip 317) (.tip 907)) (.tip 638)))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip 646)) (.fork (.tip 324) (.tip
    913))) (.fork (.fork (.tip 166) (.tip 785)) (.tip 483))) (.fork (.fork (.fork (.tip 91) (.tip
    719)) (.tip 403)) (.fork (.fork (.tip 249) (.tip 849)) (.tip 569)))) (.fork (.fork (.fork (.fork
    (.tip 47) (.tip 681)) (.fork (.tip 365) (.tip 945))) (.fork (.fork (.tip 209) (.tip 817)) (.tip
    526))) (.fork (.fork (.fork (.tip 127) (.tip 751)) (.tip 439)) (.fork (.fork (.tip 287) (.tip
    881)) (.tip 608))))) (.fork (.fork (.fork (.fork (.fork (.tip 29) (.tip 663)) (.fork (.tip 344)
    (.tip 929))) (.fork (.fork (.tip 189) (.tip 801)) (.tip 504))) (.fork (.fork (.fork (.tip 109)
    (.tip 735)) (.tip 423)) (.fork (.fork (.tip 269) (.tip 865)) (.tip 587)))) (.fork (.fork (.fork
    (.fork (.tip 69) (.tip 701)) (.tip 384)) (.fork (.fork (.tip 228) (.tip 833)) (.tip 547)))
    (.fork (.fork (.fork (.tip 145) (.tip 769)) (.tip 461)) (.fork (.fork (.tip 305) (.tip 897))
    (.tip 627)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 17) (.tip 655)) (.fork (.tip
    333) (.tip 921))) (.fork (.fork (.tip 177) (.tip 793)) (.tip 494))) (.fork (.fork (.fork (.tip
    99) (.tip 727)) (.tip 413)) (.fork (.fork (.tip 260) (.tip 857)) (.tip 579)))) (.fork (.fork
    (.fork (.fork (.tip 57) (.tip 692)) (.tip 374)) (.fork (.fork (.tip 218) (.tip 825)) (.tip
    535))) (.fork (.fork (.fork (.tip 135) (.tip 759)) (.tip 450)) (.fork (.fork (.tip 297) (.tip
    889)) (.tip 618))))) (.fork (.fork (.fork (.fork (.fork (.tip 37) (.tip 672)) (.fork (.tip 354)
    (.tip 937))) (.fork (.fork (.tip 200) (.tip 809)) (.tip 515))) (.fork (.fork (.fork (.tip 119)
    (.tip 743)) (.tip 431)) (.fork (.fork (.tip 277) (.tip 873)) (.tip 598)))) (.fork (.fork (.fork
    (.fork (.tip 81) (.tip 709)) (.tip 394)) (.fork (.fork (.tip 237) (.tip 841)) (.tip 558)))
    (.fork (.fork (.fork (.tip 156) (.tip 777)) (.tip 472)) (.fork (.fork (.tip 315) (.tip 905))
    (.tip 635))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 11) (.tip 651)) (.fork
    (.tip 329) (.tip 917))) (.fork (.fork (.tip 171) (.tip 789)) (.tip 489))) (.fork (.fork (.fork
    (.tip 95) (.tip 723)) (.tip 408)) (.fork (.fork (.tip 255) (.tip 853)) (.tip 574)))) (.fork
    (.fork (.fork (.fork (.tip 52) (.tip 686)) (.fork (.tip 369) (.tip 949))) (.fork (.fork (.tip
    213) (.tip 821)) (.tip 531))) (.fork (.fork (.fork (.tip 131) (.tip 755)) (.tip 445)) (.fork
    (.fork (.tip 292) (.tip 885)) (.tip 613))))) (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip
    668)) (.fork (.tip 349) (.tip 933))) (.fork (.fork (.tip 195) (.tip 805)) (.tip 509))) (.fork
    (.fork (.fork (.tip 114) (.tip 739)) (.tip 427)) (.fork (.fork (.tip 273) (.tip 869)) (.tip
    593)))) (.fork (.fork (.fork (.fork (.tip 75) (.tip 705)) (.tip 390)) (.fork (.fork (.tip 233)
    (.tip 837)) (.tip 553))) (.fork (.fork (.fork (.tip 151) (.tip 773)) (.tip 467)) (.fork (.fork
    (.tip 310) (.tip 901)) (.tip 631)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 23) (.tip
    659)) (.fork (.tip 338) (.tip 925))) (.fork (.fork (.tip 183) (.tip 797)) (.tip 500))) (.fork
    (.fork (.fork (.tip 104) (.tip 731)) (.tip 418)) (.fork (.fork (.tip 264) (.tip 861)) (.tip
    583)))) (.fork (.fork (.fork (.fork (.tip 63) (.tip 697)) (.tip 379)) (.fork (.fork (.tip 223)
    (.tip 829)) (.tip 541))) (.fork (.fork (.fork (.tip 139) (.tip 765)) (.tip 456)) (.fork (.fork
    (.tip 301) (.tip 893)) (.tip 623))))) (.fork (.fork (.fork (.fork (.fork (.tip 41) (.tip 676))
    (.fork (.tip 359) (.tip 941))) (.fork (.fork (.tip 205) (.tip 813)) (.tip 520))) (.fork (.fork
    (.fork (.tip 123) (.tip 747)) (.tip 435)) (.fork (.fork (.tip 281) (.tip 877)) (.tip 604))))
    (.fork (.fork (.fork (.fork (.tip 85) (.tip 714)) (.tip 398)) (.fork (.fork (.tip 243) (.tip
    845)) (.tip 563))) (.fork (.fork (.fork (.tip 162) (.tip 781)) (.tip 478)) (.fork (.fork (.tip
    319) (.tip 909)) (.tip 640)))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 6544)) (.fork (.tip 3200) (.tip 10016))) (.fork (.fork (.tip 1600) (.tip
    8176)) (.fork (.tip 4912) (.tip 12064)))) (.fork (.fork (.fork (.tip 768) (.tip 7312)) (.fork
    (.tip 4096) (.tip 11040))) (.fork (.fork (.tip 2384) (.tip 9056)) (.tip 5776)))) (.fork (.fork
    (.fork (.fork (.tip 352) (.tip 6928)) (.fork (.tip 3648) (.tip 10528))) (.fork (.fork (.tip
    2016) (.tip 8624)) (.fork (.tip 5328) (.tip 12576)))) (.fork (.fork (.fork (.tip 1152) (.tip
    7728)) (.fork (.tip 4496) (.tip 11552))) (.fork (.fork (.tip 2816) (.tip 9536)) (.tip 6160)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 161) (.tip 6721)) (.fork (.tip 3424) (.tip 10272)))
    (.fork (.fork (.tip 1825) (.tip 8384)) (.fork (.tip 5136) (.tip 12320)))) (.fork (.fork (.fork
    (.tip 929) (.tip 7521)) (.fork (.tip 4320) (.tip 11296))) (.fork (.fork (.tip 2592) (.tip 9280))
    (.tip 5968)))) (.fork (.fork (.fork (.fork (.tip 576) (.tip 7120)) (.fork (.tip 3872) (.tip
    10784))) (.fork (.fork (.tip 2209) (.tip 8833)) (.fork (.tip 5568) (.tip 12832)))) (.fork (.fork
    (.fork (.tip 1360) (.tip 7936)) (.fork (.tip 4704) (.tip 11808))) (.fork (.fork (.tip 3024)
    (.tip 9792)) (.tip 6337)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 6640))
    (.fork (.tip 3312) (.tip 10144))) (.fork (.fork (.tip 1728) (.tip 8272)) (.fork (.tip 5008)
    (.tip 12192)))) (.fork (.fork (.fork (.tip 848) (.tip 7424)) (.fork (.tip 4193) (.tip 11168)))
    (.fork (.fork (.tip 2480) (.tip 9168)) (.tip 5872)))) (.fork (.fork (.fork (.fork (.tip 480)
    (.tip 7009)) (.fork (.tip 3744) (.tip 10656))) (.fork (.fork (.tip 2128) (.tip 8737)) (.fork
    (.tip 5440) (.tip 12704)))) (.fork (.fork (.fork (.tip 1264) (.tip 7840)) (.fork (.tip 4608)
    (.tip 11680))) (.fork (.fork (.tip 2912) (.tip 9664)) (.tip 6241))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 256) (.tip 6848)) (.fork (.tip 3552) (.tip 10400))) (.fork (.fork (.tip
    1920) (.tip 8512)) (.fork (.tip 5232) (.tip 12448)))) (.fork (.fork (.fork (.tip 1040) (.tip
    7617)) (.fork (.tip 4400) (.tip 11424))) (.fork (.fork (.tip 2720) (.tip 9408)) (.tip 6064))))
    (.fork (.fork (.fork (.fork (.tip 672) (.tip 7201)) (.fork (.tip 3984) (.tip 10912))) (.fork
    (.fork (.tip 2304) (.tip 8928)) (.tip 5696))) (.fork (.fork (.fork (.tip 1472) (.tip 8064))
    (.fork (.tip 4816) (.tip 11936))) (.fork (.fork (.tip 3105) (.tip 9920)) (.tip 6448)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 6592)) (.fork (.tip 3248) (.tip
    10080))) (.fork (.fork (.tip 1664) (.tip 8224)) (.fork (.tip 4960) (.tip 12128)))) (.fork (.fork
    (.fork (.tip 801) (.tip 7360)) (.fork (.tip 4144) (.tip 11104))) (.fork (.fork (.tip 2432) (.tip
    9120)) (.tip 5825)))) (.fork (.fork (.fork (.fork (.tip 416) (.tip 6976)) (.fork (.tip 3696)
    (.tip 10592))) (.fork (.fork (.tip 2064) (.tip 8688)) (.fork (.tip 5392) (.tip 12640)))) (.fork
    (.fork (.fork (.tip 1216) (.tip 7777)) (.fork (.tip 4560) (.tip 11616))) (.fork (.fork (.tip
    2864) (.tip 9600)) (.tip 6208))))) (.fork (.fork (.fork (.fork (.fork (.tip 208) (.tip 6784))
    (.fork (.tip 3488) (.tip 10336))) (.fork (.fork (.tip 1872) (.tip 8448)) (.fork (.tip 5184)
    (.tip 12384)))) (.fork (.fork (.fork (.tip 992) (.tip 7568)) (.fork (.tip 4353) (.tip 11360)))
    (.fork (.fork (.tip 2656) (.tip 9344)) (.tip 6016)))) (.fork (.fork (.fork (.fork (.tip 624)
    (.tip 7168)) (.fork (.tip 3920) (.tip 10848))) (.fork (.fork (.tip 2256) (.tip 8880)) (.fork
    (.tip 5632) (.tip 12896)))) (.fork (.fork (.fork (.tip 1409) (.tip 8000)) (.fork (.tip 4752)
    (.tip 11872))) (.fork (.fork (.tip 3072) (.tip 9856)) (.tip 6384)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 128) (.tip 6688)) (.fork (.tip 3361) (.tip 10208))) (.fork (.fork
    (.tip 1792) (.tip 8320)) (.fork (.tip 5072) (.tip 12256)))) (.fork (.fork (.fork (.tip 896)
    (.tip 7488)) (.fork (.tip 4256) (.tip 11232))) (.fork (.fork (.tip 2528) (.tip 9217)) (.tip
    5920)))) (.fork (.fork (.fork (.fork (.tip 528) (.tip 7072)) (.fork (.tip 3808) (.tip 10720)))
    (.fork (.fork (.tip 2176) (.tip 8784)) (.fork (.tip 5504) (.tip 12768)))) (.fork (.fork (.fork
    (.tip 1313) (.tip 7888)) (.fork (.tip 4641) (.tip 11744))) (.fork (.fork (.tip 2976) (.tip
    9728)) (.tip 6304))))) (.fork (.fork (.fork (.fork (.fork (.tip 289) (.tip 6881)) (.fork (.tip
    3600) (.tip 10464))) (.fork (.fork (.tip 1968) (.tip 8560)) (.fork (.tip 5281) (.tip 12512))))
    (.fork (.fork (.fork (.tip 1088) (.tip 7664)) (.fork (.tip 4448) (.tip 11488))) (.fork (.fork
    (.tip 2753) (.tip 9472)) (.tip 6112)))) (.fork (.fork (.fork (.fork (.tip 720) (.tip 7264))
    (.fork (.tip 4032) (.tip 10976))) (.fork (.fork (.tip 2337) (.tip 8992)) (.tip 5729))) (.fork
    (.fork (.fork (.tip 1536) (.tip 8128)) (.fork (.tip 4864) (.tip 12000))) (.fork (.fork (.tip
    3152) (.tip 9953)) (.tip 6497)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 16) (.tip 6561)) (.fork (.tip 3216) (.tip 10048))) (.fork (.fork (.tip 1632) (.tip 8193))
    (.fork (.tip 4929) (.tip 12096)))) (.fork (.fork (.fork (.tip 784) (.tip 7329)) (.fork (.tip
    4112) (.tip 11072))) (.fork (.fork (.tip 2401) (.tip 9088)) (.tip 5808)))) (.fork (.fork (.fork
    (.fork (.tip 384) (.tip 6945)) (.fork (.tip 3680) (.tip 10560))) (.fork (.fork (.tip 2032) (.tip
    8656)) (.fork (.tip 5360) (.tip 12608)))) (.fork (.fork (.fork (.tip 1184) (.tip 7760)) (.fork
    (.tip 4528) (.tip 11584))) (.fork (.fork (.tip 2848) (.tip 9568)) (.tip 6177))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 192) (.tip 6752)) (.fork (.tip 3456) (.tip 10304))) (.fork (.fork
    (.tip 1856) (.tip 8416)) (.fork (.tip 5153) (.tip 12352)))) (.fork (.fork (.fork (.tip 960)
    (.tip 7552)) (.fork (.tip 4336) (.tip 11328))) (.fork (.fork (.tip 2624) (.tip 9312)) (.tip
    5985)))) (.fork (.fork (.fork (.fork (.tip 592) (.tip 7137)) (.fork (.tip 3904) (.tip 10816)))
    (.fork (.fork (.tip 2240) (.tip 8864)) (.fork (.tip 5600) (.tip 12864)))) (.fork (.fork (.fork
    (.tip 1392) (.tip 7968)) (.fork (.tip 4736) (.tip 11840))) (.fork (.fork (.tip 3041) (.tip
    9824)) (.tip 6368)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 97) (.tip 6657)) (.fork
    (.tip 3344) (.tip 10176))) (.fork (.fork (.tip 1760) (.tip 8289)) (.fork (.tip 5040) (.tip
    12224)))) (.fork (.fork (.fork (.tip 865) (.tip 7456)) (.fork (.tip 4224) (.tip 11200))) (.fork
    (.fork (.tip 2497) (.tip 9200)) (.tip 5889)))) (.fork (.fork (.fork (.fork (.tip 512) (.tip
    7040)) (.fork (.tip 3776) (.tip 10688))) (.fork (.fork (.tip 2145) (.tip 8768)) (.fork (.tip
    5472) (.tip 12736)))) (.fork (.fork (.fork (.tip 1296) (.tip 7856)) (.fork (.tip 4624) (.tip
    11712))) (.fork (.fork (.tip 2944) (.tip 9696)) (.tip 6272))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 272) (.tip 6864)) (.fork (.tip 3584) (.tip 10432))) (.fork (.fork (.tip 1952) (.tip
    8528)) (.fork (.tip 5264) (.tip 12480)))) (.fork (.fork (.fork (.tip 1057) (.tip 7648)) (.fork
    (.tip 4417) (.tip 11456))) (.fork (.fork (.tip 2736) (.tip 9440)) (.tip 6081)))) (.fork (.fork
    (.fork (.fork (.tip 704) (.tip 7232)) (.fork (.tip 4001) (.tip 10944))) (.fork (.fork (.tip
    2320) (.tip 8960)) (.tip 5712))) (.fork (.fork (.fork (.tip 1504) (.tip 8096)) (.fork (.tip
    4833) (.tip 11968))) (.fork (.fork (.tip 3136) (.tip 9936)) (.tip 6480))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip 6608)) (.fork (.tip 3280) (.tip 10112)))
    (.fork (.fork (.tip 1696) (.tip 8240)) (.fork (.tip 4976) (.tip 12160)))) (.fork (.fork (.fork
    (.tip 832) (.tip 7392)) (.fork (.tip 4176) (.tip 11136))) (.fork (.fork (.tip 2464) (.tip 9152))
    (.tip 5856)))) (.fork (.fork (.fork (.fork (.tip 448) (.tip 6992)) (.fork (.tip 3713) (.tip
    10624))) (.fork (.fork (.tip 2096) (.tip 8720)) (.fork (.tip 5409) (.tip 12672)))) (.fork (.fork
    (.fork (.tip 1232) (.tip 7808)) (.fork (.tip 4577) (.tip 11648))) (.fork (.fork (.tip 2881)
    (.tip 9632)) (.tip 6224))))) (.fork (.fork (.fork (.fork (.fork (.tip 225) (.tip 6816)) (.fork
    (.tip 3520) (.tip 10368))) (.fork (.fork (.tip 1889) (.tip 8480)) (.fork (.tip 5200) (.tip
    12416)))) (.fork (.fork (.fork (.tip 1024) (.tip 7600)) (.fork (.tip 4384) (.tip 11392))) (.fork
    (.fork (.tip 2688) (.tip 9376)) (.tip 6032)))) (.fork (.fork (.fork (.fork (.tip 641) (.tip
    7184)) (.fork (.tip 3952) (.tip 10880))) (.fork (.fork (.tip 2273) (.tip 8897)) (.tip 5664)))
    (.fork (.fork (.fork (.tip 1440) (.tip 8032)) (.fork (.tip 4784) (.tip 11904))) (.fork (.fork
    (.tip 3088) (.tip 9888)) (.tip 6416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 144)
    (.tip 6704)) (.fork (.tip 3392) (.tip 10240))) (.fork (.fork (.tip 1808) (.tip 8352)) (.fork
    (.tip 5104) (.tip 12288)))) (.fork (.fork (.fork (.tip 912) (.tip 7504)) (.fork (.tip 4288)
    (.tip 11264))) (.fork (.fork (.tip 2560) (.tip 9248)) (.tip 5952)))) (.fork (.fork (.fork (.fork
    (.tip 545) (.tip 7088)) (.fork (.tip 3840) (.tip 10752))) (.fork (.fork (.tip 2192) (.tip 8816))
    (.fork (.tip 5536) (.tip 12800)))) (.fork (.fork (.fork (.tip 1344) (.tip 7905)) (.fork (.tip
    4672) (.tip 11776))) (.fork (.fork (.tip 3008) (.tip 9760)) (.tip 6320))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 320) (.tip 6912)) (.fork (.tip 3617) (.tip 10496))) (.fork (.fork (.tip
    1985) (.tip 8592)) (.fork (.tip 5312) (.tip 12544)))) (.fork (.fork (.fork (.tip 1120) (.tip
    7696)) (.fork (.tip 4480) (.tip 11520))) (.fork (.fork (.tip 2784) (.tip 9504)) (.tip 6128))))
    (.fork (.fork (.fork (.fork (.tip 737) (.tip 7280)) (.fork (.tip 4064) (.tip 11008))) (.fork
    (.fork (.tip 2368) (.tip 9024)) (.tip 5760))) (.fork (.fork (.fork (.tip 1568) (.tip 8144))
    (.fork (.tip 4880) (.tip 12032))) (.fork (.fork (.tip 3169) (.tip 9984)) (.tip 6528)))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip 6560)) (.fork
    (.tip 3201) (.tip 10032))) (.fork (.fork (.tip 1616) (.tip 8192)) (.fork (.tip 4928) (.tip
    12080)))) (.fork (.fork (.fork (.tip 769) (.tip 7328)) (.fork (.tip 4097) (.tip 11056))) (.fork
    (.fork (.tip 2400) (.tip 9072)) (.tip 5792)))) (.fork (.fork (.fork (.fork (.tip 368) (.tip
    6944)) (.fork (.tip 3664) (.tip 10544))) (.fork (.fork (.tip 2017) (.tip 8640)) (.fork (.tip
    5344) (.tip 12592)))) (.fork (.fork (.fork (.tip 1168) (.tip 7744)) (.fork (.tip 4512) (.tip
    11568))) (.fork (.fork (.tip 2832) (.tip 9552)) (.tip 6176))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 176) (.tip 6736)) (.fork (.tip 3440) (.tip 10288))) (.fork (.fork (.tip 1840) (.tip
    8400)) (.fork (.tip 5152) (.tip 12336)))) (.fork (.fork (.fork (.tip 944) (.tip 7536)) (.fork
    (.tip 4321) (.tip 11312))) (.fork (.fork (.tip 2608) (.tip 9296)) (.tip 5984)))) (.fork (.fork
    (.fork (.fork (.tip 577) (.tip 7136)) (.fork (.tip 3888) (.tip 10800))) (.fork (.fork (.tip
    2224) (.tip 8848)) (.fork (.tip 5584) (.tip 12848)))) (.fork (.fork (.fork (.tip 1376) (.tip
    7952)) (.fork (.tip 4720) (.tip 11824))) (.fork (.fork (.tip 3040) (.tip 9808)) (.tip 6352))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 96) (.tip 6656)) (.fork (.tip 3328) (.tip
    10160))) (.fork (.fork (.tip 1744) (.tip 8288)) (.fork (.tip 5024) (.tip 12208)))) (.fork (.fork
    (.fork (.tip 864) (.tip 7440)) (.fork (.tip 4208) (.tip 11184))) (.fork (.fork (.tip 2496) (.tip
    9184)) (.tip 5888)))) (.fork (.fork (.fork (.fork (.tip 496) (.tip 7024)) (.fork (.tip 3760)
    (.tip 10672))) (.fork (.fork (.tip 2144) (.tip 8752)) (.fork (.tip 5456) (.tip 12720)))) (.fork
    (.fork (.fork (.tip 1280) (.tip 7841)) (.fork (.tip 4609) (.tip 11696))) (.fork (.fork (.tip
    2928) (.tip 9680)) (.tip 6256))))) (.fork (.fork (.fork (.fork (.fork (.tip 257) (.tip 6849))
    (.fork (.tip 3568) (.tip 10416))) (.fork (.fork (.tip 1936) (.tip 8513)) (.fork (.tip 5248)
    (.tip 12464)))) (.fork (.fork (.fork (.tip 1056) (.tip 7632)) (.fork (.tip 4416) (.tip 11440)))
    (.fork (.fork (.tip 2721) (.tip 9424)) (.tip 6080)))) (.fork (.fork (.fork (.fork (.tip 688)
    (.tip 7216)) (.fork (.tip 4000) (.tip 10928))) (.fork (.fork (.tip 2305) (.tip 8944)) (.tip
    5697))) (.fork (.fork (.fork (.tip 1488) (.tip 8080)) (.fork (.tip 4832) (.tip 11952))) (.fork
    (.fork (.tip 3120) (.tip 9921)) (.tip 6464))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 48) (.tip 6593)) (.fork (.tip 3264) (.tip 10096))) (.fork (.fork (.tip 1680) (.tip
    8225)) (.fork (.tip 4961) (.tip 12144)))) (.fork (.fork (.fork (.tip 816) (.tip 7376)) (.fork
    (.tip 4160) (.tip 11120))) (.fork (.fork (.tip 2448) (.tip 9136)) (.tip 5840)))) (.fork (.fork
    (.fork (.fork (.tip 432) (.tip 6977)) (.fork (.tip 3712) (.tip 10608))) (.fork (.fork (.tip
    2080) (.tip 8704)) (.fork (.tip 5408) (.tip 12656)))) (.fork (.fork (.fork (.tip 1217) (.tip
    7792)) (.fork (.tip 4576) (.tip 11632))) (.fork (.fork (.tip 2880) (.tip 9616)) (.tip 6209)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip 6800)) (.fork (.tip 3504) (.tip 10352)))
    (.fork (.fork (.tip 1888) (.tip 8464)) (.fork (.tip 5185) (.tip 12400)))) (.fork (.fork (.fork
    (.tip 1008) (.tip 7584)) (.fork (.tip 4368) (.tip 11376))) (.fork (.fork (.tip 2672) (.tip
    9360)) (.tip 6017)))) (.fork (.fork (.fork (.fork (.tip 640) (.tip 7169)) (.fork (.tip 3936)
    (.tip 10864))) (.fork (.fork (.tip 2272) (.tip 8896)) (.fork (.tip 5648) (.tip 12912)))) (.fork
    (.fork (.fork (.tip 1424) (.tip 8016)) (.fork (.tip 4768) (.tip 11888))) (.fork (.fork (.tip
    3073) (.tip 9872)) (.tip 6400)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 129) (.tip
    6689)) (.fork (.tip 3376) (.tip 10224))) (.fork (.fork (.tip 1793) (.tip 8336)) (.fork (.tip
    5088) (.tip 12272)))) (.fork (.fork (.fork (.tip 897) (.tip 7489)) (.fork (.tip 4272) (.tip
    11248))) (.fork (.fork (.tip 2544) (.tip 9232)) (.tip 5936)))) (.fork (.fork (.fork (.fork (.tip
    544) (.tip 7073)) (.fork (.tip 3824) (.tip 10736))) (.fork (.fork (.tip 2177) (.tip 8800))
    (.fork (.tip 5520) (.tip 12784)))) (.fork (.fork (.fork (.tip 1328) (.tip 7904)) (.fork (.tip
    4656) (.tip 11760))) (.fork (.fork (.tip 2992) (.tip 9744)) (.tip 6305))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 304) (.tip 6896)) (.fork (.tip 3616) (.tip 10480))) (.fork (.fork (.tip
    1984) (.tip 8576)) (.fork (.tip 5296) (.tip 12528)))) (.fork (.fork (.fork (.tip 1104) (.tip
    7680)) (.fork (.tip 4464) (.tip 11504))) (.fork (.fork (.tip 2768) (.tip 9488)) (.tip 6113))))
    (.fork (.fork (.fork (.fork (.tip 736) (.tip 7265)) (.fork (.tip 4048) (.tip 10992))) (.fork
    (.fork (.tip 2352) (.tip 9008)) (.tip 5744))) (.fork (.fork (.fork (.tip 1552) (.tip 8129))
    (.fork (.tip 4865) (.tip 12016))) (.fork (.fork (.tip 3168) (.tip 9968)) (.tip 6512))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip 6576)) (.fork (.tip
    3232) (.tip 10064))) (.fork (.fork (.tip 1648) (.tip 8208)) (.fork (.tip 4944) (.tip 12112))))
    (.fork (.fork (.fork (.tip 800) (.tip 7344)) (.fork (.tip 4128) (.tip 11088))) (.fork (.fork
    (.tip 2416) (.tip 9104)) (.tip 5824)))) (.fork (.fork (.fork (.fork (.tip 400) (.tip 6960))
    (.fork (.tip 3681) (.tip 10576))) (.fork (.fork (.tip 2048) (.tip 8672)) (.fork (.tip 5376)
    (.tip 12624)))) (.fork (.fork (.fork (.tip 1200) (.tip 7776)) (.fork (.tip 4544) (.tip 11600)))
    (.fork (.fork (.tip 2849) (.tip 9584)) (.tip 6192))))) (.fork (.fork (.fork (.fork (.fork (.tip
    193) (.tip 6768)) (.fork (.tip 3472) (.tip 10320))) (.fork (.fork (.tip 1857) (.tip 8432))
    (.fork (.tip 5168) (.tip 12368)))) (.fork (.fork (.fork (.tip 976) (.tip 7553)) (.fork (.tip
    4352) (.tip 11344))) (.fork (.fork (.tip 2640) (.tip 9328)) (.tip 6000)))) (.fork (.fork (.fork
    (.fork (.tip 608) (.tip 7152)) (.fork (.tip 3905) (.tip 10832))) (.fork (.fork (.tip 2241) (.tip
    8865)) (.fork (.tip 5616) (.tip 12880)))) (.fork (.fork (.fork (.tip 1408) (.tip 7984)) (.fork
    (.tip 4737) (.tip 11856))) (.fork (.fork (.tip 3056) (.tip 9840)) (.tip 6369)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 112) (.tip 6672)) (.fork (.tip 3360) (.tip 10192))) (.fork
    (.fork (.tip 1776) (.tip 8304)) (.fork (.tip 5056) (.tip 12240)))) (.fork (.fork (.fork (.tip
    880) (.tip 7472)) (.fork (.tip 4240) (.tip 11216))) (.fork (.fork (.tip 2512) (.tip 9216)) (.tip
    5904)))) (.fork (.fork (.fork (.fork (.tip 513) (.tip 7056)) (.fork (.tip 3792) (.tip 10704)))
    (.fork (.fork (.tip 2160) (.tip 8769)) (.fork (.tip 5488) (.tip 12752)))) (.fork (.fork (.fork
    (.tip 1312) (.tip 7872)) (.fork (.tip 4640) (.tip 11728))) (.fork (.fork (.tip 2960) (.tip
    9712)) (.tip 6288))))) (.fork (.fork (.fork (.fork (.fork (.tip 288) (.tip 6880)) (.fork (.tip
    3585) (.tip 10448))) (.fork (.fork (.tip 1953) (.tip 8544)) (.fork (.tip 5280) (.tip 12496))))
    (.fork (.fork (.fork (.tip 1072) (.tip 7649)) (.fork (.tip 4432) (.tip 11472))) (.fork (.fork
    (.tip 2752) (.tip 9456)) (.tip 6096)))) (.fork (.fork (.fork (.fork (.tip 705) (.tip 7248))
    (.fork (.tip 4016) (.tip 10960))) (.fork (.fork (.tip 2336) (.tip 8976)) (.tip 5728))) (.fork
    (.fork (.fork (.tip 1520) (.tip 8112)) (.fork (.tip 4848) (.tip 11984))) (.fork (.fork (.tip
    3137) (.tip 9952)) (.tip 6496))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 65)
    (.tip 6624)) (.fork (.tip 3296) (.tip 10128))) (.fork (.fork (.tip 1712) (.tip 8256)) (.fork
    (.tip 4992) (.tip 12176)))) (.fork (.fork (.fork (.tip 833) (.tip 7408)) (.fork (.tip 4192)
    (.tip 11152))) (.fork (.fork (.tip 2465) (.tip 9153)) (.tip 5857)))) (.fork (.fork (.fork (.fork
    (.tip 464) (.tip 7008)) (.fork (.tip 3728) (.tip 10640))) (.fork (.fork (.tip 2112) (.tip 8736))
    (.fork (.tip 5424) (.tip 12688)))) (.fork (.fork (.fork (.tip 1248) (.tip 7824)) (.fork (.tip
    4592) (.tip 11664))) (.fork (.fork (.tip 2896) (.tip 9648)) (.tip 6240))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 240) (.tip 6832)) (.fork (.tip 3536) (.tip 10384))) (.fork (.fork (.tip
    1904) (.tip 8496)) (.fork (.tip 5216) (.tip 12432)))) (.fork (.fork (.fork (.tip 1025) (.tip
    7616)) (.fork (.tip 4385) (.tip 11408))) (.fork (.fork (.tip 2704) (.tip 9392)) (.tip 6048))))
    (.fork (.fork (.fork (.fork (.tip 656) (.tip 7200)) (.fork (.tip 3968) (.tip 10896))) (.fork
    (.fork (.tip 2288) (.tip 8912)) (.tip 5680))) (.fork (.fork (.fork (.tip 1456) (.tip 8048))
    (.fork (.tip 4800) (.tip 11920))) (.fork (.fork (.tip 3104) (.tip 9904)) (.tip 6432)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip 6720)) (.fork (.tip 3408) (.tip 10256)))
    (.fork (.fork (.tip 1824) (.tip 8368)) (.fork (.tip 5120) (.tip 12304)))) (.fork (.fork (.fork
    (.tip 928) (.tip 7520)) (.fork (.tip 4304) (.tip 11280))) (.fork (.fork (.tip 2576) (.tip 9264))
    (.tip 5953)))) (.fork (.fork (.fork (.fork (.tip 560) (.tip 7104)) (.fork (.tip 3856) (.tip
    10768))) (.fork (.fork (.tip 2208) (.tip 8832)) (.fork (.tip 5552) (.tip 12816)))) (.fork (.fork
    (.fork (.tip 1345) (.tip 7920)) (.fork (.tip 4688) (.tip 11792))) (.fork (.fork (.tip 3009)
    (.tip 9776)) (.tip 6336))))) (.fork (.fork (.fork (.fork (.fork (.tip 336) (.tip 6913)) (.fork
    (.tip 3632) (.tip 10512))) (.fork (.fork (.tip 2000) (.tip 8608)) (.fork (.tip 5313) (.tip
    12560)))) (.fork (.fork (.fork (.tip 1136) (.tip 7712)) (.fork (.tip 4481) (.tip 11536))) (.fork
    (.fork (.tip 2800) (.tip 9520)) (.tip 6144)))) (.fork (.fork (.fork (.fork (.tip 752) (.tip
    7296)) (.fork (.tip 4080) (.tip 11024))) (.fork (.fork (.tip 2369) (.tip 9040)) (.tip 5761)))
    (.fork (.fork (.fork (.tip 1584) (.tip 8160)) (.fork (.tip 4896) (.tip 12048))) (.fork (.fork
    (.tip 3184) (.tip 10000)) (.tip 6529)))))))))) σ)
  numSlots := 950
  kept := Store.get step32Kept
  numPivots := 224
  pivot := Store.get step32Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 4) (.tip 299)) (.fork (.tip 28) (.tip 1095))) (.fork (.fork (.tip 168) (.tip 855))
    (.fork (.tip 507) (.tip 566)))) (.fork (.fork (.fork (.tip 490) (.tip 729)) (.fork (.tip 208)
    (.tip 1242))) (.fork (.fork (.tip 326) (.tip 607)) (.tip 606)))) (.fork (.fork (.fork (.fork
    (.tip 97) (.tip 452)) (.fork (.tip 527) (.tip 1170))) (.fork (.fork (.tip 385) (.tip 915))
    (.fork (.tip 620) (.tip 233)))) (.fork (.fork (.fork (.tip 196) (.tip 789)) (.fork (.tip 428)
    (.tip 226))) (.fork (.fork (.tip 412) (.tip 571)) (.tip 630))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 5) (.tip 684)) (.fork (.tip 86) (.tip 397))) (.fork (.fork (.tip 572) (.tip 104))
    (.fork (.tip 534) (.tip 259)))) (.fork (.fork (.fork (.tip 458) (.tip 759)) (.fork (.tip 613)
    (.tip 460))) (.fork (.fork (.tip 307) (.tip 457)) (.tip 671)))) (.fork (.fork (.fork (.fork
    (.tip 472) (.tip 708)) (.fork (.tip 49) (.tip 466))) (.fork (.fork (.tip 231) (.tip 575)) (.fork
    (.tip 604) (.tip 121)))) (.fork (.fork (.fork (.tip 135) (.tip 819)) (.fork (.tip 492) (.tip
    580))) (.fork (.fork (.tip 242) (.tip 535)) (.tip 639)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 15) (.tip 672)) (.fork (.tip 327) (.tip 1113))) (.fork (.fork (.tip 377) (.tip
    870)) (.fork (.tip 513) (.tip 1410)))) (.fork (.fork (.fork (.tip 404) (.tip 53)) (.fork (.tip
    432) (.tip 395))) (.fork (.fork (.tip 551) (.tip 978)) (.tip 615)))) (.fork (.fork (.fork (.fork
    (.tip 175) (.tip 581)) (.fork (.tip 640) (.tip 598))) (.fork (.fork (.tip 228) (.tip 599))
    (.fork (.tip 567) (.tip 386)))) (.fork (.fork (.fork (.tip 120) (.tip 319)) (.fork (.tip 481)
    (.tip 1341))) (.fork (.fork (.tip 190) (.tip 1041)) (.tip 374))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 40) (.tip 352)) (.fork (.tip 360) (.tip 83))) (.fork (.fork (.tip 167) (.tip 199))
    (.fork (.tip 546) (.tip 1452)))) (.fork (.fork (.fork (.tip 194) (.tip 771)) (.fork (.tip 515)
    (.tip 1305))) (.fork (.fork (.tip 484) (.tip 373)) (.tip 627)))) (.fork (.fork (.fork (.fork
    (.tip 26) (.tip 98)) (.fork (.tip 405) (.tip 361))) (.fork (.fork (.tip 388) (.tip 939)) (.tip
    256))) (.fork (.fork (.fork (.tip 144) (.tip 840)) (.fork (.tip 504) (.tip 1380))) (.fork (.fork
    (.tip 306) (.tip 601)) (.tip 654))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    6) (.tip 454)) (.fork (.tip 315) (.tip 1104))) (.fork (.fork (.tip 180) (.tip 70)) (.fork (.tip
    505) (.tip 637)))) (.fork (.fork (.fork (.tip 84) (.tip 735)) (.fork (.tip 423) (.tip 1254)))
    (.fork (.fork (.tip 436) (.tip 969)) (.tip 533)))) (.fork (.fork (.fork (.fork (.tip 45) (.tip
    172)) (.fork (.tip 518) (.tip 463))) (.fork (.fork (.tip 222) (.tip 921)) (.fork (.tip 561)
    (.tip 278)))) (.fork (.fork (.fork (.tip 103) (.tip 795)) (.fork (.tip 471) (.tip 439))) (.fork
    (.fork (.tip 285) (.tip 1029)) (.tip 181))))) (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip
    696)) (.fork (.tip 351) (.tip 1143))) (.fork (.fork (.tip 632) (.tip 236)) (.fork (.tip 211)
    (.tip 1440)))) (.fork (.fork (.fork (.tip 430) (.tip 762)) (.fork (.tip 578) (.tip 1293)))
    (.fork (.fork (.tip 577) (.tip 996)) (.tip 154)))) (.fork (.fork (.fork (.fork (.tip 63) (.tip
    67)) (.fork (.tip 500) (.tip 592))) (.fork (.fork (.tip 2) (.tip 936)) (.fork (.tip 151) (.tip
    1500)))) (.fork (.fork (.fork (.tip 134) (.tip 831)) (.fork (.tip 392) (.tip 1371))) (.fork
    (.fork (.tip 328) (.tip 1071)) (.tip 131)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    16) (.tip 415)) (.fork (.tip 80) (.tip 1122))) (.fork (.fork (.tip 508) (.tip 179)) (.fork (.tip
    525) (.tip 1422)))) (.fork (.fork (.fork (.tip 421) (.tip 316)) (.fork (.tip 524) (.tip 1272)))
    (.fork (.fork (.tip 249) (.tip 314)) (.tip 202)))) (.fork (.fork (.fork (.fork (.tip 57) (.tip
    265)) (.fork (.tip 553) (.tip 280))) (.fork (.fork (.tip 34) (.tip 930)) (.fork (.tip 322) (.tip
    155)))) (.fork (.fork (.fork (.tip 74) (.tip 813)) (.fork (.tip 483) (.tip 1353))) (.fork (.fork
    (.tip 294) (.tip 1053)) (.tip 655))))) (.fork (.fork (.fork (.fork (.fork (.tip 17) (.tip 227))
    (.fork (.tip 623) (.tip 164))) (.fork (.fork (.tip 251) (.tip 906)) (.fork (.tip 401) (.tip
    509)))) (.fork (.fork (.fork (.tip 96) (.tip 780)) (.fork (.tip 425) (.tip 1317))) (.fork (.fork
    (.tip 260) (.tip 1011)) (.tip 43)))) (.fork (.fork (.fork (.fork (.tip 296) (.tip 115)) (.fork
    (.tip 68) (.tip 433))) (.fork (.fork (.tip 449) (.tip 448)) (.tip 650))) (.fork (.fork (.fork
    (.tip 156) (.tip 301)) (.fork (.tip 529) (.tip 409))) (.fork (.fork (.tip 128) (.tip 1083))
    (.tip 338)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 663))
    (.fork (.tip 29) (.tip 65))) (.fork (.fork (.tip 174) (.tip 858)) (.fork (.tip 539) (.tip
    1398)))) (.fork (.fork (.fork (.tip 491) (.tip 176)) (.fork (.tip 209) (.tip 1248))) (.fork
    (.fork (.tip 542) (.tip 963)) (.tip 609)))) (.fork (.fork (.fork (.fork (.tip 79) (.tip 368))
    (.fork (.tip 517) (.tip 1176))) (.fork (.fork (.tip 216) (.tip 918)) (.fork (.tip 558) (.tip
    521)))) (.fork (.fork (.fork (.tip 111) (.tip 792)) (.fork (.tip 465) (.tip 1329))) (.fork
    (.fork (.tip 379) (.tip 133)) (.tip 305))))) (.fork (.fork (.fork (.fork (.fork (.tip 22) (.tip
    690)) (.fork (.tip 116) (.tip 1137))) (.fork (.fork (.tip 631) (.tip 885)) (.fork (.tip 560)
    (.tip 1434)))) (.fork (.fork (.fork (.tip 148) (.tip 355)) (.fork (.tip 450) (.tip 1287)))
    (.fork (.fork (.tip 649) (.tip 107)) (.tip 203)))) (.fork (.fork (.fork (.fork (.tip 473) (.tip
    170)) (.fork (.tip 499) (.tip 469))) (.fork (.fork (.tip 1) (.tip 628)) (.fork (.tip 588) (.tip
    1494)))) (.fork (.fork (.fork (.tip 138) (.tip 825)) (.fork (.tip 391) (.tip 370))) (.fork
    (.fork (.tip 344) (.tip 617)) (.tip 130)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    18) (.tip 675)) (.fork (.tip 333) (.tip 274))) (.fork (.fork (.tip 629) (.tip 356)) (.fork (.tip
    519) (.tip 1416)))) (.fork (.fork (.fork (.tip 596) (.tip 750)) (.fork (.tip 435) (.tip 1266)))
    (.fork (.fork (.tip 410) (.tip 981)) (.tip 149)))) (.fork (.fork (.fork (.fork (.tip 52) (.tip
    46)) (.fork (.tip 378) (.tip 1194))) (.fork (.fork (.tip 119) (.tip 565)) (.fork (.tip 541)
    (.tip 670)))) (.fork (.fork (.fork (.tip 126) (.tip 807)) (.fork (.tip 482) (.tip 1347))) (.fork
    (.fork (.tip 272) (.tip 1047)) (.tip 646))))) (.fork (.fork (.fork (.fork (.fork (.tip 41) (.tip
    353)) (.fork (.tip 622) (.tip 1158))) (.fork (.fork (.tip 250) (.tip 903)) (.fork (.tip 549)
    (.tip 248)))) (.fork (.fork (.fork (.tip 93) (.tip 334)) (.fork (.tip 453) (.tip 1311))) (.fork
    (.fork (.tip 485) (.tip 320)) (.tip 158)))) (.fork (.fork (.fork (.fork (.tip 295) (.tip 717))
    (.fork (.tip 398) (.tip 1227))) (.fork (.fork (.tip 389) (.tip 945)) (.tip 257))) (.fork (.fork
    (.fork (.tip 150) (.tip 846)) (.fork (.tip 608) (.tip 643))) (.fork (.fork (.tip 127) (.tip
    602)) (.tip 657))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip 669))
    (.fork (.tip 321) (.tip 475))) (.fork (.fork (.tip 186) (.tip 867)) (.fork (.tip 506) (.tip
    340)))) (.fork (.fork (.fork (.tip 403) (.tip 741)) (.fork (.tip 429) (.tip 487))) (.fork (.fork
    (.tip 550) (.tip 283)) (.tip 106)))) (.fork (.fork (.fork (.fork (.tip 94) (.tip 173)) (.fork
    (.tip 434) (.tip 1185))) (.fork (.fork (.tip 225) (.tip 924)) (.fork (.tip 479) (.tip 238))))
    (.fork (.fork (.fork (.tip 117) (.tip 161)) (.fork (.tip 474) (.tip 215))) (.fork (.fork (.tip
    287) (.tip 1035)) (.tip 182))))) (.fork (.fork (.fork (.fork (.fork (.tip 20) (.tip 367)) (.fork
    (.tip 23) (.tip 1149))) (.fork (.fork (.tip 204) (.tip 894)) (.fork (.tip 540) (.tip 1446))))
    (.fork (.fork (.fork (.tip 193) (.tip 768)) (.fork (.tip 514) (.tip 1299))) (.fork (.fork (.tip
    267) (.tip 380)) (.tip 624)))) (.fork (.fork (.fork (.fork (.tip 66) (.tip 711)) (.fork (.tip
    399) (.tip 1218))) (.fork (.fork (.tip 237) (.tip 413)) (.tip 597))) (.fork (.fork (.fork (.tip
    230) (.tip 100)) (.fork (.tip 501) (.tip 595))) (.fork (.fork (.tip 329) (.tip 1077)) (.tip
    648)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 681)) (.fork (.tip 339)
    (.tip 1128))) (.fork (.fork (.tip 201) (.tip 493)) (.fork (.tip 531) (.tip 532)))) (.fork (.fork
    (.fork (.tip 422) (.tip 317)) (.fork (.tip 444) (.tip 1278))) (.fork (.fork (.tip 583) (.tip
    984)) (.tip 157)))) (.fork (.fork (.fork (.fork (.tip 644) (.tip 266)) (.fork (.tip 387) (.tip
    1203))) (.fork (.fork (.tip 35) (.tip 933)) (.fork (.tip 579) (.tip 145)))) (.fork (.fork (.fork
    (.tip 64) (.tip 476)) (.fork (.tip 486) (.tip 1359))) (.fork (.fork (.tip 241) (.tip 1059))
    (.tip 656))))) (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 451)) (.fork (.tip 366) (.tip
    212))) (.fork (.fork (.tip 308) (.tip 912)) (.fork (.tip 619) (.tip 416)))) (.fork (.fork (.fork
    (.tip 102) (.tip 783)) (.fork (.tip 427) (.tip 358))) (.fork (.fork (.tip 276) (.tip 1017))
    (.tip 44)))) (.fork (.fork (.fork (.fork (.tip 78) (.tip 726)) (.fork (.tip 411) (.tip 1236)))
    (.fork (.fork (.tip 325) (.tip 954)) (.tip 520))) (.fork (.fork (.fork (.tip 162) (.tip 302))
    (.fork (.tip 530) (.tip 538))) (.fork (.fork (.tip 371) (.tip 1089)) (.tip 298))))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 292)) (.fork (.tip 309)
    (.tip 1098))) (.fork (.fork (.tip 171) (.tip 178)) (.fork (.tip 586) (.tip 1395)))) (.fork
    (.fork (.fork (.tip 81) (.tip 124)) (.fork (.tip 417) (.tip 1245))) (.fork (.fork (.tip 310)
    (.tip 960)) (.tip 313)))) (.fork (.fork (.fork (.fork (.tip 39) (.tip 382)) (.fork (.tip 372)
    (.tip 1173))) (.fork (.fork (.tip 213) (.tip 187)) (.fork (.tip 555) (.tip 1467)))) (.fork
    (.fork (.fork (.tip 108) (.tip 335)) (.fork (.tip 462) (.tip 1326))) (.fork (.fork (.tip 282)
    (.tip 1023)) (.tip 271))))) (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip 687)) (.fork
    (.tip 345) (.tip 1134))) (.fork (.fork (.tip 653) (.tip 882)) (.fork (.tip 589) (.tip 1431))))
    (.fork (.fork (.fork (.tip 269) (.tip 350)) (.fork (.tip 470) (.tip 1284))) (.fork (.fork (.tip
    258) (.tip 990)) (.tip 91)))) (.fork (.fork (.fork (.fork (.tip 461) (.tip 88)) (.fork (.tip
    393) (.tip 1209))) (.fork (.fork (.tip 32) (.tip 659)) (.fork (.tip 585) (.tip 1491)))) (.fork
    (.fork (.fork (.tip 262) (.tip 822)) (.fork (.tip 495) (.tip 1365))) (.fork (.fork (.tip 214)
    (.tip 1065)) (.tip 185)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 19) (.tip 76))
    (.fork (.tip 330) (.tip 1116))) (.fork (.fork (.tip 192) (.tip 163)) (.fork (.tip 516) (.tip
    1413)))) (.fork (.fork (.fork (.tip 547) (.tip 747)) (.fork (.tip 443) (.tip 1263))) (.fork
    (.fork (.tip 289) (.tip 284)) (.tip 445)))) (.fork (.fork (.fork (.fork (.tip 54) (.tip 206))
    (.fork (.tip 375) (.tip 1191))) (.fork (.fork (.tip 139) (.tip 662)) (.fork (.tip 570) (.tip
    1479)))) (.fork (.fork (.fork (.tip 123) (.tip 804)) (.fork (.tip 480) (.tip 1344))) (.fork
    (.fork (.tip 288) (.tip 1044)) (.tip 143))))) (.fork (.fork (.fork (.fork (.fork (.tip 11) (.tip
    359)) (.fork (.tip 363) (.tip 1155))) (.fork (.fork (.tip 210) (.tip 900)) (.fork (.tip 400)
    (.tip 1455)))) (.fork (.fork (.fork (.tip 136) (.tip 774)) (.fork (.tip 424) (.tip 1308)))
    (.fork (.fork (.tip 273) (.tip 1005)) (.tip 109)))) (.fork (.fork (.fork (.fork (.tip 72) (.tip
    714)) (.fork (.tip 544) (.tip 1224))) (.fork (.fork (.tip 243) (.tip 942)) (.tip 464))) (.fork
    (.fork (.fork (.tip 147) (.tip 843)) (.fork (.tip 502) (.tip 1383))) (.fork (.fork (.tip 224)
    (.tip 341)) (.tip 337))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip
    666)) (.fork (.tip 318) (.tip 1107))) (.fork (.fork (.tip 183) (.tip 864)) (.fork (.tip 557)
    (.tip 1404)))) (.fork (.fork (.fork (.tip 56) (.tip 738)) (.fork (.tip 426) (.tip 1257))) (.fork
    (.fork (.tip 246) (.tip 972)) (.tip 612)))) (.fork (.fork (.fork (.fork (.tip 48) (.tip 146))
    (.fork (.tip 568) (.tip 1182))) (.fork (.fork (.tip 118) (.tip 559)) (.fork (.tip 376) (.tip
    1473)))) (.fork (.fork (.fork (.tip 197) (.tip 798)) (.fork (.tip 523) (.tip 1335))) (.fork
    (.fork (.tip 331) (.tip 1032)) (.tip 239))))) (.fork (.fork (.fork (.fork (.fork (.tip 61) (.tip
    699)) (.fork (.tip 354) (.tip 1146))) (.fork (.fork (.tip 166) (.tip 891)) (.fork (.tip 537)
    (.tip 1443)))) (.fork (.fork (.fork (.tip 90) (.tip 765)) (.fork (.tip 563) (.tip 1296))) (.fork
    (.fork (.tip 264) (.tip 999)) (.tip 621)))) (.fork (.fork (.fork (.fork (.tip 25) (.tip 50))
    (.fork (.tip 396) (.tip 1215))) (.fork (.fork (.tip 235) (.tip 610)) (.fork (.tip 594) (.tip
    1503)))) (.fork (.fork (.fork (.tip 254) (.tip 834)) (.fork (.tip 498) (.tip 1374))) (.fork
    (.fork (.tip 440) (.tip 1074)) (.tip 645)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    24) (.tip 678)) (.fork (.tip 336) (.tip 1125))) (.fork (.fork (.tip 198) (.tip 876)) (.fork
    (.tip 528) (.tip 1425)))) (.fork (.fork (.fork (.tip 641) (.tip 756)) (.fork (.tip 441) (.tip
    1275))) (.fork (.fork (.tip 252) (.tip 407)) (.tip 618)))) (.fork (.fork (.fork (.fork (.tip
    418) (.tip 47)) (.fork (.tip 384) (.tip 1200))) (.fork (.fork (.tip 38) (.tip 574)) (.fork (.tip
    576) (.tip 1485)))) (.fork (.fork (.fork (.tip 129) (.tip 616)) (.fork (.tip 635) (.tip 1356)))
    (.fork (.fork (.tip 297) (.tip 1056)) (.tip 647))))) (.fork (.fork (.fork (.fork (.fork (.tip
    59) (.tip 221)) (.fork (.tip 526) (.tip 1164))) (.fork (.fork (.tip 217) (.tip 909)) (.fork
    (.tip 552) (.tip 1461)))) (.fork (.fork (.fork (.tip 99) (.tip 512)) (.fork (.tip 459) (.tip
    1320))) (.fork (.fork (.tip 245) (.tip 1014)) (.tip 92)))) (.fork (.fork (.fork (.fork (.tip
    346) (.tip 723)) (.fork (.tip 408) (.tip 1233))) (.fork (.fork (.tip 365) (.tip 951)) (.tip
    665))) (.fork (.fork (.fork (.tip 159) (.tip 101)) (.fork (.tip 536) (.tip 1389))) (.fork (.fork
    (.tip 112) (.tip 1086)) (.tip 497)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 7) (.tip 293)) (.fork (.tip 312) (.tip 1101))) (.fork (.fork (.tip 177) (.tip 861))
    (.fork (.tip 587) (.tip 1401)))) (.fork (.fork (.fork (.tip 55) (.tip 732)) (.fork (.tip 420)
    (.tip 1251))) (.fork (.fork (.tip 311) (.tip 966)) (.tip 277)))) (.fork (.fork (.fork (.fork
    (.tip 42) (.tip 383)) (.fork (.tip 362) (.tip 1179))) (.fork (.fork (.tip 219) (.tip 200))
    (.fork (.tip 478) (.tip 1470)))) (.fork (.fork (.fork (.tip 114) (.tip 160)) (.fork (.tip 468)
    (.tip 1332))) (.fork (.fork (.tip 431) (.tip 1026)) (.tip 633))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 8) (.tip 693)) (.fork (.tip 348) (.tip 1140))) (.fork (.fork (.tip 593) (.tip 888))
    (.fork (.tip 590) (.tip 1437)))) (.fork (.fork (.fork (.tip 87) (.tip 275)) (.fork (.tip 562)
    (.tip 1290))) (.fork (.fork (.tip 261) (.tip 993)) (.tip 668)))) (.fork (.fork (.fork (.fork
    (.tip 60) (.tip 89)) (.fork (.tip 638) (.tip 1212))) (.fork (.fork (.tip 234) (.tip 626)) (.fork
    (.tip 591) (.tip 1497)))) (.fork (.fork (.fork (.tip 253) (.tip 828)) (.fork (.tip 467) (.tip
    1368))) (.fork (.fork (.tip 303) (.tip 1068)) (.tip 642)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 21) (.tip 77)) (.fork (.tip 85) (.tip 1119))) (.fork (.fork (.tip 195) (.tip 873))
    (.fork (.tip 522) (.tip 1419)))) (.fork (.fork (.fork (.tip 548) (.tip 753)) (.fork (.tip 438)
    (.tip 1269))) (.fork (.fork (.tip 290) (.tip 406)) (.tip 446)))) (.fork (.fork (.fork (.fork
    (.tip 95) (.tip 705)) (.fork (.tip 381) (.tip 1197))) (.fork (.fork (.tip 140) (.tip 927))
    (.fork (.tip 573) (.tip 1482)))) (.fork (.fork (.fork (.tip 229) (.tip 810)) (.fork (.tip 634)
    (.tip 1350))) (.fork (.fork (.tip 291) (.tip 1050)) (.tip 636))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 58) (.tip 220)) (.fork (.tip 554) (.tip 1161))) (.fork (.fork (.tip 584) (.tip
    455)) (.fork (.tip 394) (.tip 1458)))) (.fork (.fork (.fork (.tip 137) (.tip 777)) (.fork (.tip
    456) (.tip 1314))) (.fork (.fork (.tip 244) (.tip 1008)) (.tip 110)))) (.fork (.fork (.fork
    (.fork (.tip 75) (.tip 720)) (.fork (.tip 545) (.tip 1230))) (.fork (.fork (.tip 364) (.tip
    948)) (.tip 664))) (.fork (.fork (.fork (.tip 153) (.tip 849)) (.fork (.tip 503) (.tip 1386)))
    (.fork (.fork (.tip 122) (.tip 247)) (.tip 496))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 12) (.tip 343)) (.fork (.tip 324) (.tip 1110))) (.fork (.fork (.tip 189) (.tip 71))
    (.fork (.tip 510) (.tip 1407)))) (.fork (.fork (.fork (.tip 605) (.tip 744)) (.fork (.tip 442)
    (.tip 1260))) (.fork (.fork (.tip 437) (.tip 975)) (.tip 323)))) (.fork (.fork (.fork (.fork
    (.tip 51) (.tip 205)) (.fork (.tip 569) (.tip 1188))) (.fork (.fork (.tip 37) (.tip 661)) (.fork
    (.tip 564) (.tip 1476)))) (.fork (.fork (.fork (.tip 125) (.tip 801)) (.fork (.tip 477) (.tip
    1338))) (.fork (.fork (.tip 332) (.tip 1038)) (.tip 142))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 62) (.tip 702)) (.fork (.tip 357) (.tip 1152))) (.fork (.fork (.tip 207) (.tip 897))
    (.fork (.tip 543) (.tip 1449)))) (.fork (.fork (.fork (.tip 188) (.tip 511)) (.fork (.tip 263)
    (.tip 1302))) (.fork (.fork (.tip 270) (.tip 1002)) (.tip 667)))) (.fork (.fork (.fork (.fork
    (.tip 69) (.tip 82)) (.fork (.tip 402) (.tip 1221))) (.fork (.fork (.tip 240) (.tip 611)) (.tip
    600))) (.fork (.fork (.fork (.tip 141) (.tip 837)) (.fork (.tip 614) (.tip 1377))) (.fork (.fork
    (.tip 223) (.tip 1080)) (.tip 651)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 13)
    (.tip 232)) (.fork (.tip 342) (.tip 1131))) (.fork (.fork (.tip 652) (.tip 879)) (.fork (.tip
    625) (.tip 1428)))) (.fork (.fork (.fork (.tip 268) (.tip 349)) (.fork (.tip 447) (.tip 1281)))
    (.fork (.fork (.tip 255) (.tip 987)) (.tip 191)))) (.fork (.fork (.fork (.fork (.tip 419) (.tip
    169)) (.fork (.tip 390) (.tip 1206))) (.fork (.fork (.tip 31) (.tip 658)) (.fork (.tip 582)
    (.tip 1488)))) (.fork (.fork (.fork (.tip 132) (.tip 816)) (.fork (.tip 489) (.tip 1362)))
    (.fork (.fork (.tip 300) (.tip 1062)) (.tip 184))))) (.fork (.fork (.fork (.fork (.fork (.tip
    36) (.tip 152)) (.fork (.tip 369) (.tip 1167))) (.fork (.fork (.tip 218) (.tip 286)) (.fork
    (.tip 488) (.tip 1464)))) (.fork (.fork (.fork (.tip 105) (.tip 786)) (.fork (.tip 281) (.tip
    1323))) (.fork (.fork (.tip 279) (.tip 1020)) (.tip 304)))) (.fork (.fork (.fork (.fork (.tip
    347) (.tip 73)) (.fork (.tip 414) (.tip 1239))) (.fork (.fork (.tip 494) (.tip 957)) (.tip
    603))) (.fork (.fork (.fork (.tip 165) (.tip 852)) (.fork (.tip 556) (.tip 1392))) (.fork (.fork
    (.tip 113) (.tip 1092)) (.tip 660)))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1b830e0467d21d453b04d8c])) (.tip ([0x1b830e0467d15d483b04d8c]))) (.fork (.tip
    ([0x1b830e0467d15d483b04d8c])) (.tip ([0x1b830e0487d15d413b18d8c])))) (.fork (.fork (.tip
    ([0x1b830e0417d15d463b20d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0417d21d463b14d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0467d21d453b04d8c])) (.tip
    ([0x1b830e0457d21d463b04d8c]))) (.tip ([0x1b830e0457d05d463b20d8c]))) (.fork (.fork (.tip
    ([0x1b830e0467d15d483b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0457d19d483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0417d15d463b20d8c]))) (.fork (.tip
    ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c])))) (.fork (.fork (.tip
    ([0x1b830e0417d15d463b20d8c])) (.tip ([0x1b830e0487d15d413b18d8c]))) (.tip
    ([0x1b830e0467d15d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0457d05d463b20d8c])) (.tip
    ([0x1b830e0457d05d483b18d8c]))) (.tip ([0x1b830e0417d19d483b14d8c]))) (.fork (.fork (.tip
    ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0417d15d483b18d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0457d21d413b18d8c]))) (.fork (.tip
    ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c])))) (.fork (.fork (.tip
    ([0x1b830e0467d21d453b04d8c])) (.tip ([0x1b830e0457d05d483b18d8c]))) (.tip
    ([0x1b830e0417d15d483b18d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0417d15d463b20d8c])) (.tip
    ([0x1b830e0417d15d463b20d8c]))) (.tip ([0x1b830e0417d19d483b14d8c]))) (.fork (.fork (.tip
    ([0x1b830e0417d21d463b14d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0457d05d463b20d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0467d21d453b04d8c])) (.tip ([0x1b830e0457d05d463b20d8c]))) (.tip
    ([0x1b830e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0417d15d463b20d8c])) (.tip
    ([0x1b830e0417d21d453b18d8c]))) (.tip ([0x1b830e0457d19d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0487d15d463b04d8c])) (.tip ([0x1b830e0417d15d463b20d8c]))) (.tip
    ([0x1b830e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0417d19d483b14d8c])) (.tip
    ([0x1b830e0487d15d413b18d8c]))) (.tip ([0x1b830e0417d15d483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1b830e0457d19d483b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c])))
    (.fork (.tip ([0x1b830e0417d19d483b14d8c])) (.tip ([0x1b830e0417d15d483b18d8c])))) (.fork (.fork
    (.tip ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0457d05d483b18d8c]))) (.tip
    ([0x1b830e0417d21d463b14d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0487d15d413b18d8c])) (.tip
    ([0x1b830e0457d05d463b20d8c]))) (.tip ([0x1b830e0417d19d483b14d8c]))) (.fork (.fork (.tip
    ([0x1b830e0457d19d483b04d8c])) (.tip ([0x1b830e0417d21d453b18d8c]))) (.tip
    ([0x1b830e0417d21d463b14d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0467d21d453b04d8c])) (.tip ([0x1b830e0457d21d463b04d8c]))) (.tip
    ([0x1b830e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0417d21d463b14d8c])) (.tip
    ([0x1b830e0457d05d483b18d8c]))) (.tip ([0x1b830e0417d19d483b14d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0457d05d483b18d8c])) (.tip ([0x1b830e0457d05d463b20d8c]))) (.tip
    ([0x1b830e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0457d21d463b04d8c])) (.tip
    ([0x1b830e0457d05d483b18d8c]))) (.tip ([0x1b830e0417d21d463b14d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1b830e0457d21d413b18d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.fork
    (.tip ([0x1b830e0487d15d463b04d8c])) (.tip ([0x1b830e0487d15d413b18d8c])))) (.fork (.fork (.tip
    ([0x1b830e0417d19d483b14d8c])) (.tip ([0x1b830e0417d21d453b18d8c]))) (.tip
    ([0x1b830e0467d15d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0457d21d463b04d8c])) (.tip
    ([0x1b830e0417d21d453b18d8c]))) (.tip ([0x1b830e0457d21d413b18d8c]))) (.fork (.fork (.tip
    ([0x1b830e0457d05d463b20d8c])) (.tip ([0x1b830e0457d05d483b18d8c]))) (.tip
    ([0x1b830e0467d15d483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0417d15d463b20d8c]))) (.tip
    ([0x1b830e0417d15d463b20d8c]))) (.fork (.fork (.tip ([0x1b830e0457d05d463b20d8c])) (.tip
    ([0x1b830e0417d15d483b18d8c]))) (.tip ([0x1b830e0417d19d483b14d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0417d21d463b14d8c])) (.tip ([0x1b830e0457d21d413b18d8c]))) (.tip
    ([0x1b830e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0417d19d483b14d8c])) (.tip
    ([0x1b830e0457d21d413b18d8c]))) (.tip ([0x1b830e0417d15d483b18d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1b830e0457d21d463b04d8c])) (.tip
    ([0x1b830e0417d15d483b18d8c]))) (.fork (.tip ([0x1b830e0457d05d483b18d8c])) (.tip
    ([0x1b830e0417d15d483b18d8c])))) (.fork (.fork (.tip ([0x1b830e0457d05d463b20d8c])) (.tip
    ([0x1b830e0417d21d453b18d8c]))) (.tip ([0x1b830e0487d15d463b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0487d15d413b18d8c])) (.tip ([0x1b830e0417d15d463b20d8c]))) (.tip
    ([0x1b830e0457d19d483b04d8c]))) (.fork (.fork (.tip ([0x1b830e0457d19d483b04d8c])) (.tip
    ([0x1b830e0417d21d453b18d8c]))) (.tip ([0x1b830e0417d21d463b14d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x1b830e0457d19d483b04d8c])) (.tip ([0x1b830e0457d21d463b04d8c]))) (.fork (.tip
    ([0x1b830e0417d15d463b20d8c])) (.tip ([0x1b830e0417d21d453b18d8c])))) (.fork (.fork (.tip
    ([0x1b830e0457d05d463b20d8c])) (.tip ([0x1b830e0457d21d413b18d8c]))) (.tip
    ([0x1b830e0457d19d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0457d05d483b18d8c])) (.tip
    ([0x1b830e0417d15d463b20d8c]))) (.tip ([0x1b830e0457d19d483b04d8c]))) (.fork (.fork (.tip
    ([0x1b830e0417d21d463b14d8c])) (.tip ([0x1b830e0457d05d483b18d8c]))) (.tip
    ([0x1b830e0417d19d483b14d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0417d19d483b14d8c])) (.tip ([0x1b830e0487d15d463b04d8c]))) (.fork (.tip
    ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0457d21d413b18d8c])))) (.fork (.fork (.tip
    ([0x1b830e0467d15d483b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0417d19d483b14d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0457d21d463b04d8c])) (.tip
    ([0x1b830e0457d05d463b20d8c]))) (.tip ([0x1b830e0417d21d453b18d8c]))) (.fork (.fork (.tip
    ([0x1b830e0417d15d463b20d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0467d15d483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0467d15d483b04d8c])) (.tip ([0x1b830e0457d05d463b20d8c]))) (.tip
    ([0x1b830e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0457d21d463b04d8c])) (.tip
    ([0x1b830e0457d05d483b18d8c]))) (.tip ([0x1b830e0467d15d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0467d15d483b04d8c])) (.tip ([0x1b830e0457d21d413b18d8c]))) (.tip
    ([0x1b830e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0457d19d483b04d8c])) (.tip
    ([0x1b830e0417d21d453b18d8c]))) (.tip ([0x1b830e0417d15d483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1b830e0467d15d483b04d8c])) (.tip ([0x1b830e0417d15d463b20d8c])))
    (.fork (.tip ([0x1b830e0417d21d463b14d8c])) (.tip ([0x1b830e0457d21d413b18d8c])))) (.fork (.fork
    (.tip ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0457d05d483b18d8c]))) (.tip
    ([0x1b830e0467d21d453b04d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0487d15d463b04d8c])) (.tip
    ([0x1b830e0417d15d463b20d8c]))) (.tip ([0x1b830e0467d15d483b04d8c]))) (.fork (.fork (.tip
    ([0x1b830e0417d15d483b18d8c])) (.tip ([0x1b830e0417d21d453b18d8c]))) (.tip
    ([0x1b830e0417d15d463b20d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0467d21d453b04d8c])) (.tip ([0x1b830e0487d15d463b04d8c]))) (.tip
    ([0x1b830e0457d05d463b20d8c]))) (.fork (.fork (.tip ([0x1b830e0457d21d463b04d8c])) (.tip
    ([0x1b830e0417d15d483b18d8c]))) (.tip ([0x1b830e0467d15d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0457d05d483b18d8c])) (.tip ([0x1b830e0457d21d463b04d8c]))) (.tip
    ([0x1b830e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0457d21d413b18d8c])) (.tip
    ([0x1b830e0417d15d483b18d8c]))) (.tip ([0x1b830e0417d15d463b20d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1b830e0457d21d413b18d8c])) (.tip ([0x1b830e0417d21d453b18d8c]))) (.fork
    (.tip ([0x1b830e0457d05d463b20d8c])) (.tip ([0x1b830e0487d15d413b18d8c])))) (.fork (.fork (.tip
    ([0x1b830e0457d19d483b04d8c])) (.tip ([0x1b830e0487d15d413b18d8c]))) (.tip
    ([0x1b830e0467d15d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0457d05d463b20d8c])) (.tip
    ([0x1b830e0457d05d483b18d8c]))) (.tip ([0x1b830e0417d15d483b18d8c]))) (.fork (.fork (.tip
    ([0x1b830e0417d15d483b18d8c])) (.tip ([0x1b830e0457d05d483b18d8c]))) (.tip
    ([0x1b830e0467d15d483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0487d15d413b18d8c])) (.tip ([0x1b830e0487d15d463b04d8c]))) (.tip
    ([0x1b830e0457d05d463b20d8c]))) (.fork (.fork (.tip ([0x1b830e0457d21d463b04d8c])) (.tip
    ([0x1b830e0457d05d483b18d8c]))) (.tip ([0x1b830e0417d19d483b14d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0457d05d483b18d8c])) (.tip
    ([0x1b830e0487d15d413b18d8c]))) (.tip ([0x1b830e0467d15d483b04d8c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b830e0467d15d483b04d8c])) (.tip
    ([0x1b830e0467d15d483b04d8c]))) (.fork (.tip ([0x1b830e0417d15d483b18d8c])) (.tip
    ([0x1b830e0457d21d413b18d8c])))) (.fork (.fork (.tip ([0x1b830e0417d15d463b20d8c])) (.tip
    ([0x1b830e0457d05d483b18d8c]))) (.tip ([0x1b830e0457d21d463b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0467d21d453b04d8c])) (.tip ([0x1b830e0417d15d463b20d8c]))) (.tip
    ([0x1b830e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0467d15d483b04d8c])) (.tip
    ([0x1b830e0457d05d483b18d8c]))) (.tip ([0x1b830e0457d19d483b04d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x1b830e0467d15d483b04d8c])) (.tip ([0x1b830e0457d21d463b04d8c]))) (.fork (.tip
    ([0x1b830e0487d15d463b04d8c])) (.tip ([0x1b830e0457d05d483b18d8c])))) (.fork (.fork (.tip
    ([0x1b830e0457d05d463b20d8c])) (.tip ([0x1b830e0487d15d413b18d8c]))) (.tip
    ([0x1b830e0467d15d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0417d15d483b18d8c])) (.tip
    ([0x1b830e0417d15d483b18d8c]))) (.tip ([0x1b830e0417d19d483b14d8c]))) (.fork (.fork (.tip
    ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0457d05d483b18d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0457d19d483b04d8c])) (.tip ([0x1b830e0487d15d413b18d8c]))) (.fork (.tip
    ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0457d05d483b18d8c])))) (.fork (.fork (.tip
    ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0457d05d483b18d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0457d21d463b04d8c])) (.tip
    ([0x1b830e0417d15d463b20d8c]))) (.tip ([0x1b830e0457d19d483b04d8c]))) (.fork (.fork (.tip
    ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0457d05d483b18d8c]))) (.tip
    ([0x1b830e0457d05d463b20d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0467d21d453b04d8c])) (.tip ([0x1b830e0457d05d463b20d8c]))) (.tip
    ([0x1b830e0417d21d463b14d8c]))) (.fork (.fork (.tip ([0x1b830e0487d15d463b04d8c])) (.tip
    ([0x1b830e0487d15d413b18d8c]))) (.tip ([0x1b830e0467d15d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0417d21d453b18d8c]))) (.tip
    ([0x1b830e0417d21d463b14d8c]))) (.fork (.fork (.tip ([0x1b830e0417d19d483b14d8c])) (.tip
    ([0x1b830e0457d21d413b18d8c]))) (.tip ([0x1b830e0487d15d413b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1b830e0467d21d453b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c])))
    (.fork (.tip ([0x1b830e0417d21d463b14d8c])) (.tip ([0x1b830e0457d05d483b18d8c])))) (.fork (.fork
    (.tip ([0x1b830e0487d15d463b04d8c])) (.tip ([0x1b830e0457d05d483b18d8c]))) (.tip
    ([0x1b830e0457d21d463b04d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0417d21d453b18d8c])) (.tip
    ([0x1b830e0417d15d463b20d8c]))) (.tip ([0x1b830e0457d19d483b04d8c]))) (.fork (.fork (.tip
    ([0x1b830e0417d21d453b18d8c])) (.tip ([0x1b830e0457d21d413b18d8c]))) (.tip
    ([0x1b830e0487d15d463b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0417d21d453b18d8c])) (.tip ([0x1b830e0457d21d463b04d8c]))) (.tip
    ([0x1b830e0417d15d463b20d8c]))) (.fork (.fork (.tip ([0x1b830e0487d15d463b04d8c])) (.tip
    ([0x1b830e0487d15d413b18d8c]))) (.tip ([0x1b830e0417d15d483b18d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0417d15d483b18d8c])) (.tip ([0x1b830e0417d15d463b20d8c]))) (.tip
    ([0x1b830e0417d21d463b14d8c]))) (.fork (.fork (.tip ([0x1b830e0417d21d463b14d8c])) (.tip
    ([0x1b830e0417d15d483b18d8c]))) (.tip ([0x1b830e0487d15d463b04d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1b830e0487d15d413b18d8c])) (.tip ([0x1b830e0457d21d413b18d8c]))) (.fork
    (.tip ([0x1b830e0417d15d463b20d8c])) (.tip ([0x1b830e0457d21d413b18d8c])))) (.fork (.fork (.tip
    ([0x1b830e0457d19d483b04d8c])) (.tip ([0x1b830e0457d21d413b18d8c]))) (.tip
    ([0x1b830e0457d19d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0457d05d463b20d8c])) (.tip
    ([0x1b830e0417d15d483b18d8c]))) (.tip ([0x1b830e0417d15d483b18d8c]))) (.fork (.fork (.tip
    ([0x1b830e0417d21d453b18d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0417d15d483b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0487d15d463b04d8c])) (.tip ([0x1b830e0417d15d463b20d8c]))) (.tip
    ([0x1b830e0457d05d463b20d8c]))) (.fork (.fork (.tip ([0x1b830e0417d15d463b20d8c])) (.tip
    ([0x1b830e0457d05d483b18d8c]))) (.tip ([0x1b830e0457d19d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0487d15d463b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0417d21d463b14d8c]))) (.fork (.fork (.tip ([0x1b830e0457d19d483b04d8c])) (.tip
    ([0x1b830e0417d21d453b18d8c]))) (.tip ([0x1b830e0457d05d483b18d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1b830e0487d15d463b04d8c])) (.tip
    ([0x1b830e0467d15d483b04d8c]))) (.fork (.tip ([0x1b830e0457d19d483b04d8c])) (.tip
    ([0x1b830e0457d05d483b18d8c])))) (.fork (.fork (.tip ([0x1b830e0487d15d463b04d8c])) (.tip
    ([0x1b830e0417d15d483b18d8c]))) (.tip ([0x1b830e0487d15d463b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0457d21d413b18d8c])) (.tip ([0x1b830e0457d05d463b20d8c]))) (.tip
    ([0x1b830e0417d19d483b14d8c]))) (.fork (.fork (.tip ([0x1b830e0457d19d483b04d8c])) (.tip
    ([0x1b830e0417d21d453b18d8c]))) (.tip ([0x1b830e0457d21d463b04d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x1b830e0417d19d483b14d8c])) (.tip ([0x1b830e0417d21d463b14d8c]))) (.fork (.tip
    ([0x1b830e0417d21d463b14d8c])) (.tip ([0x1b830e0417d21d453b18d8c])))) (.fork (.fork (.tip
    ([0x1b830e0457d05d463b20d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0417d19d483b14d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0417d15d483b18d8c])) (.tip
    ([0x1b830e0457d05d463b20d8c]))) (.tip ([0x1b830e0457d21d463b04d8c]))) (.fork (.fork (.tip
    ([0x1b830e0487d15d463b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0457d21d463b04d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0417d19d483b14d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.fork (.tip
    ([0x1b830e0417d21d463b14d8c])) (.tip ([0x1b830e0487d15d413b18d8c])))) (.fork (.fork (.tip
    ([0x1b830e0467d21d453b04d8c])) (.tip ([0x1b830e0457d05d483b18d8c]))) (.tip
    ([0x1b830e0457d19d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0417d21d463b14d8c])) (.tip
    ([0x1b830e0457d21d413b18d8c]))) (.tip ([0x1b830e0417d21d453b18d8c]))) (.fork (.fork (.tip
    ([0x1b830e0457d05d463b20d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0457d19d483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0457d19d483b04d8c])) (.tip ([0x1b830e0457d05d463b20d8c]))) (.tip
    ([0x1b830e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0417d15d463b20d8c])) (.tip
    ([0x1b830e0417d15d483b18d8c]))) (.tip ([0x1b830e0467d15d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0417d21d453b18d8c]))) (.tip
    ([0x1b830e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0417d19d483b14d8c])) (.tip
    ([0x1b830e0457d05d483b18d8c]))) (.tip ([0x1b830e0417d15d483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1b830e0487d15d463b04d8c])) (.tip ([0x1b830e0417d15d463b20d8c])))
    (.fork (.tip ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0487d15d413b18d8c])))) (.fork (.fork
    (.tip ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0467d21d453b04d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0417d15d463b20d8c])) (.tip
    ([0x1b830e0417d15d463b20d8c]))) (.tip ([0x1b830e0417d19d483b14d8c]))) (.fork (.fork (.tip
    ([0x1b830e0457d05d483b18d8c])) (.tip ([0x1b830e0417d21d453b18d8c]))) (.tip
    ([0x1b830e0417d15d463b20d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0467d21d453b04d8c])) (.tip ([0x1b830e0417d15d463b20d8c]))) (.tip
    ([0x1b830e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0417d15d463b20d8c])) (.tip
    ([0x1b830e0457d21d413b18d8c]))) (.tip ([0x1b830e0457d19d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0417d21d463b14d8c])) (.tip ([0x1b830e0457d21d463b04d8c]))) (.tip
    ([0x1b830e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0417d21d463b14d8c])) (.tip
    ([0x1b830e0457d05d483b18d8c]))) (.tip ([0x1b830e0457d21d463b04d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1b830e0487d15d413b18d8c])) (.tip ([0x1b830e0417d15d463b20d8c]))) (.fork
    (.tip ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0457d21d413b18d8c])))) (.fork (.fork (.tip
    ([0x1b830e0417d15d463b20d8c])) (.tip ([0x1b830e0487d15d413b18d8c]))) (.tip
    ([0x1b830e0417d19d483b14d8c])))) (.fork (.fork (.fork (.tip ([0x1b830e0457d05d463b20d8c])) (.tip
    ([0x1b830e0417d15d483b18d8c]))) (.tip ([0x1b830e0457d21d413b18d8c]))) (.fork (.fork (.tip
    ([0x1b830e0457d05d483b18d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0457d19d483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1b830e0487d15d413b18d8c])) (.tip ([0x1b830e0417d15d463b20d8c]))) (.tip
    ([0x1b830e0457d05d463b20d8c]))) (.fork (.fork (.tip ([0x1b830e0457d19d483b04d8c])) (.tip
    ([0x1b830e0457d05d483b18d8c]))) (.tip ([0x1b830e0457d19d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x1b830e0457d21d463b04d8c])) (.tip ([0x1b830e0417d15d483b18d8c]))) (.tip
    ([0x1b830e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x1b830e0457d05d483b18d8c])) (.tip
    ([0x1b830e0487d15d413b18d8c]))) (.tip ([0x1b830e0417d15d483b18d8c])))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x43826e0467d21d453b04d8c])) (.tip
    ([0x43826e0467d15d483b04d8c]))) (.fork (.tip ([0x43826e0467d15d483b04d8c])) (.tip
    ([0x43826e0487d15d413b18d8c])))) (.fork (.fork (.tip ([0x43826e0417d15d463b20d8c])) (.tip
    ([0x43826e0417d15d483b18d8c]))) (.tip ([0x43826e0417d21d463b14d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0467d21d453b04d8c])) (.tip ([0x43826e0457d21d463b04d8c]))) (.tip
    ([0x43826e0457d05d463b20d8c]))) (.fork (.fork (.tip ([0x43826e0467d15d483b04d8c])) (.tip
    ([0x43826e0417d15d483b18d8c]))) (.tip ([0x43826e0457d19d483b04d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0417d15d463b20d8c]))) (.fork (.tip
    ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0417d15d483b18d8c])))) (.fork (.fork (.tip
    ([0x43826e0417d15d463b20d8c])) (.tip ([0x43826e0487d15d413b18d8c]))) (.tip
    ([0x43826e0467d15d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0457d05d463b20d8c])) (.tip
    ([0x43826e0457d05d483b18d8c]))) (.tip ([0x43826e0417d19d483b14d8c]))) (.fork (.fork (.tip
    ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0417d15d483b18d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0457d21d413b18d8c]))) (.fork (.tip
    ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0417d15d483b18d8c])))) (.fork (.fork (.tip
    ([0x43826e0467d21d453b04d8c])) (.tip ([0x43826e0457d05d483b18d8c]))) (.tip
    ([0x43826e0417d15d483b18d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0417d15d463b20d8c])) (.tip
    ([0x43826e0417d15d463b20d8c]))) (.tip ([0x43826e0417d19d483b14d8c]))) (.fork (.fork (.tip
    ([0x43826e0417d21d463b14d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0457d05d463b20d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0467d21d453b04d8c])) (.tip ([0x43826e0457d05d463b20d8c]))) (.tip
    ([0x43826e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0417d15d463b20d8c])) (.tip
    ([0x43826e0417d21d453b18d8c]))) (.tip ([0x43826e0457d19d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0487d15d463b04d8c])) (.tip ([0x43826e0417d15d463b20d8c]))) (.tip
    ([0x43826e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0417d19d483b14d8c])) (.tip
    ([0x43826e0487d15d413b18d8c]))) (.tip ([0x43826e0417d15d483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x43826e0457d19d483b04d8c])) (.tip ([0x43826e0417d15d483b18d8c])))
    (.fork (.tip ([0x43826e0417d19d483b14d8c])) (.tip ([0x43826e0417d15d483b18d8c])))) (.fork (.fork
    (.tip ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0457d05d483b18d8c]))) (.tip
    ([0x43826e0417d21d463b14d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0487d15d413b18d8c])) (.tip
    ([0x43826e0457d05d463b20d8c]))) (.tip ([0x43826e0417d19d483b14d8c]))) (.fork (.fork (.tip
    ([0x43826e0457d19d483b04d8c])) (.tip ([0x43826e0417d21d453b18d8c]))) (.tip
    ([0x43826e0417d21d463b14d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0467d21d453b04d8c])) (.tip ([0x43826e0457d21d463b04d8c]))) (.tip
    ([0x43826e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0417d21d463b14d8c])) (.tip
    ([0x43826e0457d05d483b18d8c]))) (.tip ([0x43826e0417d19d483b14d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0457d05d483b18d8c])) (.tip ([0x43826e0457d05d463b20d8c]))) (.tip
    ([0x43826e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0457d21d463b04d8c])) (.tip
    ([0x43826e0457d05d483b18d8c]))) (.tip ([0x43826e0417d21d463b14d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x43826e0457d21d413b18d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.fork
    (.tip ([0x43826e0487d15d463b04d8c])) (.tip ([0x43826e0487d15d413b18d8c])))) (.fork (.fork (.tip
    ([0x43826e0417d19d483b14d8c])) (.tip ([0x43826e0417d21d453b18d8c]))) (.tip
    ([0x43826e0467d15d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0457d21d463b04d8c])) (.tip
    ([0x43826e0417d21d453b18d8c]))) (.tip ([0x43826e0457d21d413b18d8c]))) (.fork (.fork (.tip
    ([0x43826e0457d05d463b20d8c])) (.tip ([0x43826e0457d05d483b18d8c]))) (.tip
    ([0x43826e0467d15d483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0417d15d463b20d8c]))) (.tip
    ([0x43826e0417d15d463b20d8c]))) (.fork (.fork (.tip ([0x43826e0457d05d463b20d8c])) (.tip
    ([0x43826e0417d15d483b18d8c]))) (.tip ([0x43826e0417d19d483b14d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0417d21d463b14d8c])) (.tip ([0x43826e0457d21d413b18d8c]))) (.tip
    ([0x43826e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0417d19d483b14d8c])) (.tip
    ([0x43826e0457d21d413b18d8c]))) (.tip ([0x43826e0417d15d483b18d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x43826e0457d21d463b04d8c])) (.tip
    ([0x43826e0417d15d483b18d8c]))) (.fork (.tip ([0x43826e0457d05d483b18d8c])) (.tip
    ([0x43826e0417d15d483b18d8c])))) (.fork (.fork (.tip ([0x43826e0457d05d463b20d8c])) (.tip
    ([0x43826e0417d21d453b18d8c]))) (.tip ([0x43826e0487d15d463b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0487d15d413b18d8c])) (.tip ([0x43826e0417d15d463b20d8c]))) (.tip
    ([0x43826e0457d19d483b04d8c]))) (.fork (.fork (.tip ([0x43826e0457d19d483b04d8c])) (.tip
    ([0x43826e0417d21d453b18d8c]))) (.tip ([0x43826e0417d21d463b14d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x43826e0457d19d483b04d8c])) (.tip ([0x43826e0457d21d463b04d8c]))) (.fork (.tip
    ([0x43826e0417d15d463b20d8c])) (.tip ([0x43826e0417d21d453b18d8c])))) (.fork (.fork (.tip
    ([0x43826e0457d05d463b20d8c])) (.tip ([0x43826e0457d21d413b18d8c]))) (.tip
    ([0x43826e0457d19d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0457d05d483b18d8c])) (.tip
    ([0x43826e0417d15d463b20d8c]))) (.tip ([0x43826e0457d19d483b04d8c]))) (.fork (.fork (.tip
    ([0x43826e0417d21d463b14d8c])) (.tip ([0x43826e0457d05d483b18d8c]))) (.tip
    ([0x43826e0417d19d483b14d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0417d19d483b14d8c])) (.tip ([0x43826e0487d15d463b04d8c]))) (.fork (.tip
    ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0457d21d413b18d8c])))) (.fork (.fork (.tip
    ([0x43826e0467d15d483b04d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0417d19d483b14d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0457d21d463b04d8c])) (.tip
    ([0x43826e0457d05d463b20d8c]))) (.tip ([0x43826e0417d21d453b18d8c]))) (.fork (.fork (.tip
    ([0x43826e0417d15d463b20d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0467d15d483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0467d15d483b04d8c])) (.tip ([0x43826e0457d05d463b20d8c]))) (.tip
    ([0x43826e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0457d21d463b04d8c])) (.tip
    ([0x43826e0457d05d483b18d8c]))) (.tip ([0x43826e0467d15d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0467d15d483b04d8c])) (.tip ([0x43826e0457d21d413b18d8c]))) (.tip
    ([0x43826e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0457d19d483b04d8c])) (.tip
    ([0x43826e0417d21d453b18d8c]))) (.tip ([0x43826e0417d15d483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x43826e0467d15d483b04d8c])) (.tip ([0x43826e0417d15d463b20d8c])))
    (.fork (.tip ([0x43826e0417d21d463b14d8c])) (.tip ([0x43826e0457d21d413b18d8c])))) (.fork (.fork
    (.tip ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0457d05d483b18d8c]))) (.tip
    ([0x43826e0467d21d453b04d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0487d15d463b04d8c])) (.tip
    ([0x43826e0417d15d463b20d8c]))) (.tip ([0x43826e0467d15d483b04d8c]))) (.fork (.fork (.tip
    ([0x43826e0417d15d483b18d8c])) (.tip ([0x43826e0417d21d453b18d8c]))) (.tip
    ([0x43826e0417d15d463b20d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0467d21d453b04d8c])) (.tip ([0x43826e0487d15d463b04d8c]))) (.tip
    ([0x43826e0457d05d463b20d8c]))) (.fork (.fork (.tip ([0x43826e0457d21d463b04d8c])) (.tip
    ([0x43826e0417d15d483b18d8c]))) (.tip ([0x43826e0467d15d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0457d05d483b18d8c])) (.tip ([0x43826e0457d21d463b04d8c]))) (.tip
    ([0x43826e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0457d21d413b18d8c])) (.tip
    ([0x43826e0417d15d483b18d8c]))) (.tip ([0x43826e0417d15d463b20d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x43826e0457d21d413b18d8c])) (.tip ([0x43826e0417d21d453b18d8c]))) (.fork
    (.tip ([0x43826e0457d05d463b20d8c])) (.tip ([0x43826e0487d15d413b18d8c])))) (.fork (.fork (.tip
    ([0x43826e0457d19d483b04d8c])) (.tip ([0x43826e0487d15d413b18d8c]))) (.tip
    ([0x43826e0467d15d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0457d05d463b20d8c])) (.tip
    ([0x43826e0457d05d483b18d8c]))) (.tip ([0x43826e0417d15d483b18d8c]))) (.fork (.fork (.tip
    ([0x43826e0417d15d483b18d8c])) (.tip ([0x43826e0457d05d483b18d8c]))) (.tip
    ([0x43826e0467d15d483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0487d15d413b18d8c])) (.tip ([0x43826e0487d15d463b04d8c]))) (.tip
    ([0x43826e0457d05d463b20d8c]))) (.fork (.fork (.tip ([0x43826e0457d21d463b04d8c])) (.tip
    ([0x43826e0457d05d483b18d8c]))) (.tip ([0x43826e0417d19d483b14d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0457d05d483b18d8c])) (.tip
    ([0x43826e0487d15d413b18d8c]))) (.tip ([0x43826e0467d15d483b04d8c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x43826e0467d15d483b04d8c])) (.tip
    ([0x43826e0467d15d483b04d8c]))) (.fork (.tip ([0x43826e0417d15d483b18d8c])) (.tip
    ([0x43826e0457d21d413b18d8c])))) (.fork (.fork (.tip ([0x43826e0417d15d463b20d8c])) (.tip
    ([0x43826e0457d05d483b18d8c]))) (.tip ([0x43826e0457d21d463b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0467d21d453b04d8c])) (.tip ([0x43826e0417d15d463b20d8c]))) (.tip
    ([0x43826e0487d15d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0467d15d483b04d8c])) (.tip
    ([0x43826e0457d05d483b18d8c]))) (.tip ([0x43826e0457d19d483b04d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x43826e0467d15d483b04d8c])) (.tip ([0x43826e0457d21d463b04d8c]))) (.fork (.tip
    ([0x43826e0487d15d463b04d8c])) (.tip ([0x43826e0457d05d483b18d8c])))) (.fork (.fork (.tip
    ([0x43826e0457d05d463b20d8c])) (.tip ([0x43826e0487d15d413b18d8c]))) (.tip
    ([0x43826e0467d15d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0417d15d483b18d8c])) (.tip
    ([0x43826e0417d15d483b18d8c]))) (.tip ([0x43826e0417d19d483b14d8c]))) (.fork (.fork (.tip
    ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0457d05d483b18d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0457d19d483b04d8c])) (.tip ([0x43826e0487d15d413b18d8c]))) (.fork (.tip
    ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0457d05d483b18d8c])))) (.fork (.fork (.tip
    ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0457d05d483b18d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0457d21d463b04d8c])) (.tip
    ([0x43826e0417d15d463b20d8c]))) (.tip ([0x43826e0457d19d483b04d8c]))) (.fork (.fork (.tip
    ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0457d05d483b18d8c]))) (.tip
    ([0x43826e0457d05d463b20d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0467d21d453b04d8c])) (.tip ([0x43826e0457d05d463b20d8c]))) (.tip
    ([0x43826e0417d21d463b14d8c]))) (.fork (.fork (.tip ([0x43826e0487d15d463b04d8c])) (.tip
    ([0x43826e0487d15d413b18d8c]))) (.tip ([0x43826e0467d15d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0417d21d453b18d8c]))) (.tip
    ([0x43826e0417d21d463b14d8c]))) (.fork (.fork (.tip ([0x43826e0417d19d483b14d8c])) (.tip
    ([0x43826e0457d21d413b18d8c]))) (.tip ([0x43826e0487d15d413b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x43826e0467d21d453b04d8c])) (.tip ([0x43826e0417d15d483b18d8c])))
    (.fork (.tip ([0x43826e0417d21d463b14d8c])) (.tip ([0x43826e0457d05d483b18d8c])))) (.fork (.fork
    (.tip ([0x43826e0487d15d463b04d8c])) (.tip ([0x43826e0457d05d483b18d8c]))) (.tip
    ([0x43826e0457d21d463b04d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0417d21d453b18d8c])) (.tip
    ([0x43826e0417d15d463b20d8c]))) (.tip ([0x43826e0457d19d483b04d8c]))) (.fork (.fork (.tip
    ([0x43826e0417d21d453b18d8c])) (.tip ([0x43826e0457d21d413b18d8c]))) (.tip
    ([0x43826e0487d15d463b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0417d21d453b18d8c])) (.tip ([0x43826e0457d21d463b04d8c]))) (.tip
    ([0x43826e0417d15d463b20d8c]))) (.fork (.fork (.tip ([0x43826e0487d15d463b04d8c])) (.tip
    ([0x43826e0487d15d413b18d8c]))) (.tip ([0x43826e0417d15d483b18d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0417d15d483b18d8c])) (.tip ([0x43826e0417d15d463b20d8c]))) (.tip
    ([0x43826e0417d21d463b14d8c]))) (.fork (.fork (.tip ([0x43826e0417d21d463b14d8c])) (.tip
    ([0x43826e0417d15d483b18d8c]))) (.tip ([0x43826e0487d15d463b04d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x43826e0487d15d413b18d8c])) (.tip ([0x43826e0457d21d413b18d8c]))) (.fork
    (.tip ([0x43826e0417d15d463b20d8c])) (.tip ([0x43826e0457d21d413b18d8c])))) (.fork (.fork (.tip
    ([0x43826e0457d19d483b04d8c])) (.tip ([0x43826e0457d21d413b18d8c]))) (.tip
    ([0x43826e0457d19d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0457d05d463b20d8c])) (.tip
    ([0x43826e0417d15d483b18d8c]))) (.tip ([0x43826e0417d15d483b18d8c]))) (.fork (.fork (.tip
    ([0x43826e0417d21d453b18d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0417d15d483b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0487d15d463b04d8c])) (.tip ([0x43826e0417d15d463b20d8c]))) (.tip
    ([0x43826e0457d05d463b20d8c]))) (.fork (.fork (.tip ([0x43826e0417d15d463b20d8c])) (.tip
    ([0x43826e0457d05d483b18d8c]))) (.tip ([0x43826e0457d19d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0487d15d463b04d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0417d21d463b14d8c]))) (.fork (.fork (.tip ([0x43826e0457d19d483b04d8c])) (.tip
    ([0x43826e0417d21d453b18d8c]))) (.tip ([0x43826e0457d05d483b18d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x43826e0487d15d463b04d8c])) (.tip
    ([0x43826e0467d15d483b04d8c]))) (.fork (.tip ([0x43826e0457d19d483b04d8c])) (.tip
    ([0x43826e0457d05d483b18d8c])))) (.fork (.fork (.tip ([0x43826e0487d15d463b04d8c])) (.tip
    ([0x43826e0417d15d483b18d8c]))) (.tip ([0x43826e0487d15d463b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0457d21d413b18d8c])) (.tip ([0x43826e0457d05d463b20d8c]))) (.tip
    ([0x43826e0417d19d483b14d8c]))) (.fork (.fork (.tip ([0x43826e0457d19d483b04d8c])) (.tip
    ([0x43826e0417d21d453b18d8c]))) (.tip ([0x43826e0457d21d463b04d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x43826e0417d19d483b14d8c])) (.tip ([0x43826e0417d21d463b14d8c]))) (.fork (.tip
    ([0x43826e0417d21d463b14d8c])) (.tip ([0x43826e0417d21d453b18d8c])))) (.fork (.fork (.tip
    ([0x43826e0457d05d463b20d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0417d19d483b14d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0417d15d483b18d8c])) (.tip
    ([0x43826e0457d05d463b20d8c]))) (.tip ([0x43826e0457d21d463b04d8c]))) (.fork (.fork (.tip
    ([0x43826e0487d15d463b04d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0457d21d463b04d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0417d19d483b14d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.fork (.tip
    ([0x43826e0417d21d463b14d8c])) (.tip ([0x43826e0487d15d413b18d8c])))) (.fork (.fork (.tip
    ([0x43826e0467d21d453b04d8c])) (.tip ([0x43826e0457d05d483b18d8c]))) (.tip
    ([0x43826e0457d19d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0417d21d463b14d8c])) (.tip
    ([0x43826e0457d21d413b18d8c]))) (.tip ([0x43826e0417d21d453b18d8c]))) (.fork (.fork (.tip
    ([0x43826e0457d05d463b20d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0457d19d483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0457d19d483b04d8c])) (.tip ([0x43826e0457d05d463b20d8c]))) (.tip
    ([0x43826e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0417d15d463b20d8c])) (.tip
    ([0x43826e0417d15d483b18d8c]))) (.tip ([0x43826e0467d15d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0417d21d453b18d8c]))) (.tip
    ([0x43826e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0417d19d483b14d8c])) (.tip
    ([0x43826e0457d05d483b18d8c]))) (.tip ([0x43826e0417d15d483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x43826e0487d15d463b04d8c])) (.tip ([0x43826e0417d15d463b20d8c])))
    (.fork (.tip ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0487d15d413b18d8c])))) (.fork (.fork
    (.tip ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0467d21d453b04d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0417d15d463b20d8c])) (.tip
    ([0x43826e0417d15d463b20d8c]))) (.tip ([0x43826e0417d19d483b14d8c]))) (.fork (.fork (.tip
    ([0x43826e0457d05d483b18d8c])) (.tip ([0x43826e0417d21d453b18d8c]))) (.tip
    ([0x43826e0417d15d463b20d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0467d21d453b04d8c])) (.tip ([0x43826e0417d15d463b20d8c]))) (.tip
    ([0x43826e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0417d15d463b20d8c])) (.tip
    ([0x43826e0457d21d413b18d8c]))) (.tip ([0x43826e0457d19d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0417d21d463b14d8c])) (.tip ([0x43826e0457d21d463b04d8c]))) (.tip
    ([0x43826e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0417d21d463b14d8c])) (.tip
    ([0x43826e0457d05d483b18d8c]))) (.tip ([0x43826e0457d21d463b04d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x43826e0487d15d413b18d8c])) (.tip ([0x43826e0417d15d463b20d8c]))) (.fork
    (.tip ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0457d21d413b18d8c])))) (.fork (.fork (.tip
    ([0x43826e0417d15d463b20d8c])) (.tip ([0x43826e0487d15d413b18d8c]))) (.tip
    ([0x43826e0417d19d483b14d8c])))) (.fork (.fork (.fork (.tip ([0x43826e0457d05d463b20d8c])) (.tip
    ([0x43826e0417d15d483b18d8c]))) (.tip ([0x43826e0457d21d413b18d8c]))) (.fork (.fork (.tip
    ([0x43826e0457d05d483b18d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0457d19d483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x43826e0487d15d413b18d8c])) (.tip ([0x43826e0417d15d463b20d8c]))) (.tip
    ([0x43826e0457d05d463b20d8c]))) (.fork (.fork (.tip ([0x43826e0457d19d483b04d8c])) (.tip
    ([0x43826e0457d05d483b18d8c]))) (.tip ([0x43826e0457d19d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x43826e0457d21d463b04d8c])) (.tip ([0x43826e0417d15d483b18d8c]))) (.tip
    ([0x43826e0457d21d463b04d8c]))) (.fork (.fork (.tip ([0x43826e0457d05d483b18d8c])) (.tip
    ([0x43826e0487d15d413b18d8c]))) (.tip ([0x43826e0417d15d483b18d8c]))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x438119f487514e88])) (.tip ([0x46810df457520e88]))) (.fork (.tip
    ([0x45810df487518e88])) (.tip ([0x468115f437520e88])))) (.fork (.fork (.tip
    ([0x468115f437520e88])) (.tip ([0x488115f437518e88]))) (.fork (.tip ([0x468115f48750ce88]))
    (.tip ([0x46810df457520e88]))))) (.fork (.fork (.fork (.tip ([0x438121f457518e88])) (.tip
    ([0x438119f457520e88]))) (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438115f467520e88]))))
    (.fork (.fork (.tip ([0x48810df457518e88])) (.tip ([0x468115f437520e88]))) (.fork (.tip
    ([0x45810df467520e88])) (.tip ([0x438115f467520e88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x468121f45750ce88])) (.tip ([0x438115f487518e88]))) (.fork (.tip ([0x438115f467520e88]))
    (.tip ([0x468121f45750ce88])))) (.fork (.fork (.tip ([0x438115f487518e88])) (.tip
    ([0x48810df457518e88]))) (.fork (.tip ([0x438115f487518e88])) (.tip ([0x468121f45750ce88])))))
    (.fork (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x46810df457520e88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x46810df487514e88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438119f487514e88]))) (.fork (.tip ([0x45810df487518e88]))
    (.tip ([0x46810df457520e88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x45810df467520e88]))) (.fork (.tip ([0x468115f437520e88]))
    (.tip ([0x438119f457520e88])))) (.fork (.fork (.tip ([0x438115f487518e88])) (.tip
    ([0x438121f457518e88]))) (.fork (.tip ([0x45810df467520e88])) (.tip ([0x468115f437520e88])))))
    (.fork (.fork (.fork (.tip ([0x48810df457518e88])) (.tip ([0x48810df457518e88]))) (.fork (.tip
    ([0x488115f437518e88])) (.tip ([0x438115f467520e88])))) (.fork (.fork (.tip
    ([0x438119f487514e88])) (.tip ([0x48810df457518e88]))) (.fork (.tip ([0x438115f467520e88]))
    (.tip ([0x46810df457520e88])))))) (.fork (.fork (.fork (.fork (.tip ([0x46810df487514e88]))
    (.tip ([0x438119f457520e88]))) (.fork (.tip ([0x438115f487518e88])) (.tip
    ([0x468121f45750ce88])))) (.fork (.fork (.tip ([0x488115f437518e88])) (.tip
    ([0x46810df487514e88]))) (.fork (.tip ([0x46810df457520e88])) (.tip ([0x438121f457518e88])))))
    (.fork (.fork (.fork (.tip ([0x438115f467520e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x46810df487514e88])))) (.fork (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x438119f457520e88]))) (.tip ([0x48810df457518e88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438115f467520e88])))
    (.fork (.tip ([0x438115f467520e88])) (.tip ([0x46810df457520e88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x48810df457518e88]))) (.fork (.tip ([0x438115f487518e88]))
    (.tip ([0x46810df457520e88]))))) (.fork (.fork (.fork (.tip ([0x468121f45750ce88])) (.tip
    ([0x46810df457520e88]))) (.fork (.tip ([0x438115f487518e88])) (.tip ([0x46810df457520e88]))))
    (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x488115f437518e88]))) (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x438115f467520e88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x468121f45750ce88]))) (.fork (.tip ([0x438115f487518e88]))
    (.tip ([0x468115f48750ce88])))) (.fork (.fork (.tip ([0x48810df457518e88])) (.tip
    ([0x48810df457518e88]))) (.fork (.tip ([0x45810df487518e88])) (.tip ([0x468115f437520e88])))))
    (.fork (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x48810df457518e88]))) (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x468115f48750ce88])))) (.fork (.fork (.tip
    ([0x488115f437518e88])) (.tip ([0x46810df457520e88]))) (.fork (.tip ([0x438121f457518e88]))
    (.tip ([0x438119f487514e88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x45810df467520e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip ([0x438119f457520e88]))
    (.tip ([0x46810df487514e88])))) (.fork (.fork (.tip ([0x488115f437518e88])) (.tip
    ([0x438115f487518e88]))) (.fork (.tip ([0x438121f457518e88])) (.tip ([0x438119f457520e88])))))
    (.fork (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x468115f437520e88])))) (.fork (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x48810df457518e88]))) (.fork (.tip ([0x45810df467520e88]))
    (.tip ([0x468121f45750ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x438119f487514e88]))
    (.tip ([0x438119f457520e88]))) (.fork (.tip ([0x438115f487518e88])) (.tip
    ([0x438119f487514e88])))) (.fork (.fork (.tip ([0x438121f457518e88])) (.tip
    ([0x468115f437520e88]))) (.fork (.tip ([0x438119f457520e88])) (.tip ([0x468121f45750ce88])))))
    (.fork (.fork (.fork (.tip ([0x438115f467520e88])) (.tip ([0x488115f437518e88]))) (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x46810df457520e88])))) (.fork (.fork (.tip
    ([0x45810df487518e88])) (.tip ([0x46810df487514e88]))) (.tip ([0x438119f457520e88]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x438119f457520e88])) (.tip
    ([0x438119f457520e88]))) (.fork (.tip ([0x45810df467520e88])) (.tip ([0x438115f467520e88]))))
    (.fork (.fork (.tip ([0x438121f457518e88])) (.tip ([0x48810df457518e88]))) (.fork (.tip
    ([0x46810df457520e88])) (.tip ([0x468115f437520e88]))))) (.fork (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x46810df457520e88]))) (.fork (.tip ([0x438121f457518e88]))
    (.tip ([0x438119f457520e88])))) (.fork (.fork (.tip ([0x438121f457518e88])) (.tip
    ([0x46810df457520e88]))) (.fork (.tip ([0x438119f457520e88])) (.tip ([0x438119f457520e88]))))))
    (.fork (.fork (.fork (.fork (.tip ([0x468121f45750ce88])) (.tip ([0x46810df457520e88]))) (.fork
    (.tip ([0x45810df467520e88])) (.tip ([0x468121f45750ce88])))) (.fork (.fork (.tip
    ([0x45810df467520e88])) (.tip ([0x48810df457518e88]))) (.fork (.tip ([0x45810df487518e88]))
    (.tip ([0x438119f487514e88]))))) (.fork (.fork (.fork (.tip ([0x438115f487518e88])) (.tip
    ([0x46810df487514e88]))) (.fork (.tip ([0x488115f437518e88])) (.tip ([0x46810df487514e88]))))
    (.fork (.fork (.tip ([0x48810df457518e88])) (.tip ([0x468115f48750ce88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438119f487514e88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x438119f457520e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip
    ([0x468115f437520e88])) (.tip ([0x468115f437520e88])))) (.fork (.fork (.tip
    ([0x48810df457518e88])) (.tip ([0x48810df457518e88]))) (.fork (.tip ([0x438115f487518e88]))
    (.tip ([0x46810df457520e88]))))) (.fork (.fork (.fork (.tip ([0x48810df457518e88])) (.tip
    ([0x438121f457518e88]))) (.fork (.tip ([0x438121f457518e88])) (.tip ([0x438119f457520e88]))))
    (.fork (.fork (.tip ([0x438119f457520e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip
    ([0x46810df457520e88])) (.tip ([0x468115f48750ce88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x438119f487514e88])) (.tip ([0x438115f467520e88]))) (.fork (.tip ([0x438121f457518e88]))
    (.tip ([0x46810df457520e88])))) (.fork (.fork (.tip ([0x45810df487518e88])) (.tip
    ([0x46810df457520e88]))) (.fork (.tip ([0x468115f437520e88])) (.tip ([0x438121f457518e88])))))
    (.fork (.fork (.fork (.tip ([0x438119f457520e88])) (.tip ([0x48810df457518e88]))) (.fork (.tip
    ([0x45810df467520e88])) (.tip ([0x468115f437520e88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x468115f437520e88]))) (.tip ([0x438115f487518e88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x438121f457518e88])) (.tip ([0x438115f467520e88])))
    (.fork (.tip ([0x438115f467520e88])) (.tip ([0x438119f457520e88])))) (.fork (.fork (.tip
    ([0x45810df487518e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip ([0x45810df467520e88]))
    (.tip ([0x46810df457520e88]))))) (.fork (.fork (.fork (.tip ([0x46810df487514e88])) (.tip
    ([0x48810df457518e88]))) (.fork (.tip ([0x438121f457518e88])) (.tip ([0x438115f467520e88]))))
    (.fork (.fork (.tip ([0x438119f457520e88])) (.tip ([0x488115f437518e88]))) (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x468115f48750ce88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x438119f487514e88])) (.tip ([0x46810df457520e88]))) (.fork (.tip ([0x438115f487518e88]))
    (.tip ([0x438115f467520e88])))) (.fork (.fork (.tip ([0x488115f437518e88])) (.tip
    ([0x468115f48750ce88]))) (.fork (.tip ([0x438119f487514e88])) (.tip ([0x438119f487514e88])))))
    (.fork (.fork (.fork (.tip ([0x438119f457520e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip
    ([0x45810df467520e88])) (.tip ([0x46810df487514e88])))) (.fork (.fork (.tip
    ([0x46810df487514e88])) (.tip ([0x438119f457520e88]))) (.tip ([0x48810df457518e88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x468115f48750ce88])) (.tip ([0x438121f457518e88]))) (.fork
    (.tip ([0x438115f467520e88])) (.tip ([0x438121f457518e88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x48810df457518e88]))) (.fork (.tip ([0x45810df487518e88]))
    (.tip ([0x46810df457520e88]))))) (.fork (.fork (.fork (.tip ([0x45810df487518e88])) (.tip
    ([0x46810df457520e88]))) (.fork (.tip ([0x438115f487518e88])) (.tip ([0x46810df487514e88]))))
    (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x46810df487514e88]))) (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x468121f45750ce88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x468121f45750ce88])) (.tip ([0x438119f457520e88]))) (.fork (.tip ([0x438115f487518e88]))
    (.tip ([0x438121f457518e88])))) (.fork (.fork (.tip ([0x48810df457518e88])) (.tip
    ([0x46810df457520e88]))) (.fork (.tip ([0x438119f457520e88])) (.tip ([0x438119f457520e88])))))
    (.fork (.fork (.fork (.tip ([0x438119f457520e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip
    ([0x46810df487514e88])) (.tip ([0x468115f437520e88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x46810df457520e88]))) (.tip ([0x438119f457520e88])))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x438119f487514e88])) (.tip
    ([0x438119f457520e88]))) (.fork (.tip ([0x438115f467520e88])) (.tip ([0x468115f437520e88]))))
    (.fork (.fork (.tip ([0x45810df487518e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip
    ([0x438119f457520e88])) (.tip ([0x438115f467520e88]))))) (.fork (.fork (.fork (.tip
    ([0x468121f45750ce88])) (.tip ([0x438119f457520e88]))) (.fork (.tip ([0x438121f457518e88]))
    (.tip ([0x468115f437520e88])))) (.fork (.fork (.tip ([0x488115f437518e88])) (.tip
    ([0x438119f457520e88]))) (.fork (.tip ([0x438119f457520e88])) (.tip ([0x468115f437520e88]))))))
    (.fork (.fork (.fork (.fork (.tip ([0x468115f48750ce88])) (.tip ([0x438119f457520e88]))) (.fork
    (.tip ([0x438115f467520e88])) (.tip ([0x438121f457518e88])))) (.fork (.fork (.tip
    ([0x438119f487514e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip ([0x45810df487518e88]))
    (.tip ([0x468115f48750ce88]))))) (.fork (.fork (.fork (.tip ([0x488115f437518e88])) (.tip
    ([0x468115f48750ce88]))) (.fork (.tip ([0x488115f437518e88])) (.tip ([0x438119f487514e88]))))
    (.fork (.fork (.tip ([0x438121f457518e88])) (.tip ([0x46810df487514e88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x468115f437520e88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x438115f467520e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x46810df457520e88])))) (.fork (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x48810df457518e88]))) (.fork (.tip ([0x438115f487518e88]))
    (.tip ([0x438119f457520e88]))))) (.fork (.fork (.fork (.tip ([0x438121f457518e88])) (.tip
    ([0x468115f48750ce88]))) (.fork (.tip ([0x45810df487518e88])) (.tip ([0x468115f437520e88]))))
    (.fork (.fork (.tip ([0x46810df487514e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip
    ([0x45810df467520e88])) (.tip ([0x468115f437520e88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x438119f487514e88])) (.tip ([0x46810df457520e88]))) (.fork (.tip ([0x45810df487518e88]))
    (.tip ([0x438119f457520e88])))) (.fork (.fork (.tip ([0x438115f487518e88])) (.tip
    ([0x438119f457520e88]))) (.fork (.tip ([0x438115f467520e88])) (.tip ([0x468121f45750ce88])))))
    (.fork (.fork (.fork (.tip ([0x468115f437520e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x46810df457520e88])))) (.fork (.fork (.tip
    ([0x468115f437520e88])) (.tip ([0x46810df457520e88]))) (.tip ([0x488115f437518e88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x46810df457520e88])))
    (.fork (.tip ([0x45810df467520e88])) (.tip ([0x468115f437520e88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip ([0x468115f48750ce88]))
    (.tip ([0x438119f457520e88]))))) (.fork (.fork (.fork (.tip ([0x438119f487514e88])) (.tip
    ([0x46810df457520e88]))) (.fork (.tip ([0x45810df487518e88])) (.tip ([0x468115f437520e88]))))
    (.fork (.fork (.tip ([0x438115f467520e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x468115f437520e88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x45810df467520e88])) (.tip ([0x438119f457520e88]))) (.fork (.tip ([0x45810df487518e88]))
    (.tip ([0x46810df457520e88])))) (.fork (.fork (.tip ([0x48810df457518e88])) (.tip
    ([0x488115f437518e88]))) (.fork (.tip ([0x438119f487514e88])) (.tip ([0x468115f48750ce88])))))
    (.fork (.fork (.fork (.tip ([0x488115f437518e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x438119f487514e88])))) (.fork (.fork (.tip
    ([0x438119f487514e88])) (.tip ([0x46810df457520e88]))) (.fork (.tip ([0x438121f457518e88]))
    (.tip ([0x46810df487514e88]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x45810df467520e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip ([0x46810df457520e88]))
    (.tip ([0x468115f48750ce88])))) (.fork (.fork (.tip ([0x438121f457518e88])) (.tip
    ([0x488115f437518e88]))) (.fork (.tip ([0x438115f487518e88])) (.tip ([0x46810df457520e88])))))
    (.fork (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip
    ([0x488115f437518e88])) (.tip ([0x438119f487514e88])))) (.fork (.fork (.tip
    ([0x468115f437520e88])) (.tip ([0x438119f487514e88]))) (.fork (.tip ([0x438115f467520e88]))
    (.tip ([0x468115f48750ce88])))))) (.fork (.fork (.fork (.fork (.tip ([0x468121f45750ce88]))
    (.tip ([0x46810df457520e88]))) (.fork (.tip ([0x488115f437518e88])) (.tip
    ([0x46810df487514e88])))) (.fork (.fork (.tip ([0x48810df457518e88])) (.tip
    ([0x438119f457520e88]))) (.fork (.tip ([0x438115f467520e88])) (.tip ([0x468115f48750ce88])))))
    (.fork (.fork (.fork (.tip ([0x468115f437520e88])) (.tip ([0x488115f437518e88]))) (.fork (.tip
    ([0x438119f487514e88])) (.tip ([0x46810df457520e88])))) (.fork (.fork (.tip
    ([0x45810df487518e88])) (.tip ([0x438119f457520e88]))) (.tip ([0x438115f467520e88]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x438119f457520e88])) (.tip
    ([0x438115f467520e88]))) (.fork (.tip ([0x45810df467520e88])) (.tip ([0x468115f437520e88]))))
    (.fork (.fork (.tip ([0x438121f457518e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip
    ([0x46810df457520e88])) (.tip ([0x438119f457520e88]))))) (.fork (.fork (.fork (.tip
    ([0x468115f48750ce88])) (.tip ([0x438119f457520e88]))) (.fork (.tip ([0x48810df457518e88]))
    (.tip ([0x46810df457520e88])))) (.fork (.fork (.tip ([0x48810df457518e88])) (.tip
    ([0x48810df457518e88]))) (.fork (.tip ([0x438119f457520e88])) (.tip ([0x46810df457520e88]))))))
    (.fork (.fork (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438121f457518e88]))) (.fork
    (.tip ([0x45810df487518e88])) (.tip ([0x468121f45750ce88])))) (.fork (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip ([0x438115f487518e88]))
    (.tip ([0x46810df487514e88]))))) (.fork (.fork (.fork (.tip ([0x488115f437518e88])) (.tip
    ([0x48810df457518e88]))) (.fork (.tip ([0x438115f467520e88])) (.tip ([0x438115f487518e88]))))
    (.fork (.fork (.tip ([0x488115f437518e88])) (.tip ([0x438119f457520e88]))) (.fork (.tip
    ([0x45810df487518e88])) (.tip ([0x46810df487514e88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x438115f467520e88])) (.tip ([0x45810df487518e88]))) (.fork (.tip
    ([0x438119f457520e88])) (.tip ([0x438119f487514e88])))) (.fork (.fork (.tip
    ([0x48810df457518e88])) (.tip ([0x488115f437518e88]))) (.fork (.tip ([0x45810df487518e88]))
    (.tip ([0x468115f437520e88]))))) (.fork (.fork (.fork (.tip ([0x438115f487518e88])) (.tip
    ([0x468121f45750ce88]))) (.fork (.tip ([0x48810df457518e88])) (.tip ([0x46810df457520e88]))))
    (.fork (.fork (.tip ([0x46810df457520e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip
    ([0x45810df467520e88])) (.tip ([0x468121f45750ce88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x438119f487514e88])) (.tip ([0x468115f437520e88]))) (.fork (.tip ([0x48810df457518e88]))
    (.tip ([0x468115f48750ce88])))) (.fork (.fork (.tip ([0x438121f457518e88])) (.tip
    ([0x438115f467520e88]))) (.fork (.tip ([0x45810df467520e88])) (.tip ([0x468121f45750ce88])))))
    (.fork (.fork (.fork (.tip ([0x46810df457520e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip
    ([0x45810df467520e88])) (.tip ([0x438119f457520e88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438119f487514e88]))) (.tip ([0x488115f437518e88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x438121f457518e88])) (.tip ([0x468115f437520e88])))
    (.fork (.tip ([0x45810df467520e88])) (.tip ([0x46810df457520e88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x48810df457518e88]))) (.fork (.tip ([0x438115f467520e88]))
    (.tip ([0x46810df457520e88]))))) (.fork (.fork (.fork (.tip ([0x438121f457518e88])) (.tip
    ([0x438121f457518e88]))) (.fork (.tip ([0x48810df457518e88])) (.tip ([0x468115f437520e88]))))
    (.fork (.fork (.tip ([0x438115f467520e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip
    ([0x45810df467520e88])) (.tip ([0x468121f45750ce88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x438119f487514e88])) (.tip ([0x46810df457520e88]))) (.fork (.tip ([0x438115f487518e88]))
    (.tip ([0x468115f437520e88])))) (.fork (.fork (.tip ([0x488115f437518e88])) (.tip
    ([0x438119f487514e88]))) (.fork (.tip ([0x438119f457520e88])) (.tip ([0x46810df487514e88])))))
    (.fork (.fork (.fork (.tip ([0x46810df457520e88])) (.tip ([0x45810df487518e88]))) (.fork (.tip
    ([0x45810df467520e88])) (.tip ([0x438119f487514e88])))) (.fork (.fork (.tip
    ([0x46810df457520e88])) (.tip ([0x46810df457520e88]))) (.tip ([0x438121f457518e88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x438121f457518e88])) (.tip ([0x48810df457518e88]))) (.fork
    (.tip ([0x468115f437520e88])) (.tip ([0x468121f45750ce88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x48810df457518e88]))) (.fork (.tip ([0x438115f487518e88]))
    (.tip ([0x468115f437520e88]))))) (.fork (.fork (.fork (.tip ([0x488115f437518e88])) (.tip
    ([0x438119f457520e88]))) (.fork (.tip ([0x488115f437518e88])) (.tip ([0x438119f487514e88]))))
    (.fork (.fork (.tip ([0x45810df487518e88])) (.tip ([0x468115f48750ce88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x468115f48750ce88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x438119f487514e88])) (.tip ([0x438119f457520e88]))) (.fork (.tip ([0x438115f487518e88]))
    (.tip ([0x468121f45750ce88])))) (.fork (.fork (.tip ([0x438121f457518e88])) (.tip
    ([0x438115f467520e88]))) (.fork (.tip ([0x438119f457520e88])) (.tip ([0x46810df457520e88])))))
    (.fork (.fork (.fork (.tip ([0x46810df457520e88])) (.tip ([0x488115f437518e88]))) (.fork (.tip
    ([0x46810df487514e88])) (.tip ([0x438119f457520e88])))) (.fork (.fork (.tip
    ([0x468115f48750ce88])) (.tip ([0x438115f467520e88]))) (.tip ([0x438119f457520e88])))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip ([0x438119f487514e88]))
    (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip ([0x438115f467520e88])) (.tip
    ([0x438115f487518e88]))) (.tip ([0x438115f467520e88])))) (.fork (.fork (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip ([0x438115f487518e88]))
    (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip ([0x438119f457520e88])) (.tip
    ([0x438121f457518e88]))) (.tip ([0x438115f467520e88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x438119f487514e88])) (.tip ([0x438115f467520e88]))) (.fork (.tip ([0x438115f487518e88]))
    (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip ([0x438115f467520e88])) (.tip
    ([0x438115f487518e88]))) (.tip ([0x438115f487518e88])))) (.fork (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip ([0x438115f467520e88]))
    (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip ([0x438115f467520e88])) (.tip
    ([0x438115f487518e88]))) (.tip ([0x438121f457518e88])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x438119f487514e88])) (.tip ([0x438115f467520e88]))) (.fork (.tip
    ([0x438119f457520e88])) (.tip ([0x438121f457518e88])))) (.fork (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438119f457520e88]))) (.tip ([0x438119f457520e88])))) (.fork
    (.fork (.fork (.tip ([0x438121f457518e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438115f467520e88])))) (.fork (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438119f487514e88]))) (.tip ([0x438115f467520e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438121f457518e88]))) (.tip ([0x438119f457520e88])))) (.fork
    (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438115f487518e88]))) (.tip ([0x438121f457518e88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x438119f457520e88])) (.tip ([0x438121f457518e88])))
    (.fork (.tip ([0x438121f457518e88])) (.tip ([0x438121f457518e88])))) (.fork (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438119f457520e88]))) (.tip ([0x438119f487514e88])))) (.fork
    (.fork (.fork (.tip ([0x438119f487514e88])) (.tip ([0x438119f457520e88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438119f457520e88])))) (.fork (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x438121f457518e88]))) (.tip ([0x438115f467520e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x438121f457518e88])) (.tip ([0x438119f457520e88]))) (.fork (.tip
    ([0x438119f457520e88])) (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x438119f457520e88]))) (.tip ([0x438121f457518e88])))) (.fork
    (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438115f467520e88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438121f457518e88]))) (.tip ([0x438119f457520e88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x438121f457518e88])) (.tip ([0x438119f457520e88]))) (.fork
    (.tip ([0x438115f467520e88])) (.tip ([0x438115f467520e88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438115f467520e88]))) (.tip ([0x438115f487518e88])))) (.fork
    (.fork (.fork (.tip ([0x438115f467520e88])) (.tip ([0x438115f467520e88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438119f457520e88])))) (.fork (.fork (.tip
    ([0x438119f457520e88])) (.tip ([0x438115f467520e88]))) (.tip ([0x438119f457520e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438119f457520e88])))) (.fork (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438115f487518e88]))) (.tip ([0x438115f487518e88])))) (.fork
    (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip
    ([0x438119f487514e88])) (.tip ([0x438115f487518e88]))) (.tip ([0x438121f457518e88]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x438119f487514e88])) (.tip
    ([0x438119f487514e88]))) (.fork (.tip ([0x438121f457518e88])) (.tip ([0x438119f457520e88]))))
    (.fork (.fork (.tip ([0x438119f457520e88])) (.tip ([0x438121f457518e88]))) (.tip
    ([0x438115f467520e88])))) (.fork (.fork (.fork (.tip ([0x438115f487518e88])) (.tip
    ([0x438115f467520e88]))) (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438115f487518e88]))))
    (.fork (.fork (.tip ([0x438121f457518e88])) (.tip ([0x438121f457518e88]))) (.tip
    ([0x438115f487518e88]))))) (.fork (.fork (.fork (.fork (.tip ([0x438115f467520e88])) (.tip
    ([0x438121f457518e88]))) (.fork (.tip ([0x438115f467520e88])) (.tip ([0x438119f457520e88]))))
    (.fork (.fork (.tip ([0x438121f457518e88])) (.tip ([0x438121f457518e88]))) (.tip
    ([0x438119f457520e88])))) (.fork (.fork (.fork (.tip ([0x438119f457520e88])) (.tip
    ([0x438115f467520e88]))) (.fork (.tip ([0x438121f457518e88])) (.tip ([0x438115f487518e88]))))
    (.fork (.fork (.tip ([0x438119f457520e88])) (.tip ([0x438115f487518e88]))) (.tip
    ([0x438115f487518e88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x438115f467520e88]))
    (.tip ([0x438115f467520e88]))) (.fork (.tip ([0x438119f457520e88])) (.tip
    ([0x438119f457520e88])))) (.fork (.fork (.tip ([0x438115f467520e88])) (.tip
    ([0x438115f467520e88]))) (.tip ([0x438115f487518e88])))) (.fork (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip ([0x438115f467520e88]))
    (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip ([0x438115f487518e88])) (.tip
    ([0x438115f467520e88]))) (.tip ([0x438119f457520e88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438115f487518e88]))) (.fork (.tip ([0x438115f467520e88]))
    (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip ([0x438119f487514e88])) (.tip
    ([0x438115f487518e88]))) (.tip ([0x438119f457520e88])))) (.fork (.fork (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x438115f467520e88]))) (.fork (.tip ([0x438121f457518e88]))
    (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip ([0x438119f487514e88])) (.tip
    ([0x438115f487518e88]))) (.tip ([0x438115f467520e88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438115f467520e88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438121f457518e88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438119f487514e88]))) (.tip ([0x438119f457520e88])))) (.fork
    (.fork (.fork (.tip ([0x438115f467520e88])) (.tip ([0x438115f467520e88]))) (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438121f457518e88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438121f457518e88]))) (.tip ([0x438119f487514e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438119f457520e88]))) (.fork (.tip
    ([0x438115f467520e88])) (.tip ([0x438121f457518e88])))) (.fork (.fork (.tip
    ([0x438119f487514e88])) (.tip ([0x438115f487518e88]))) (.tip ([0x438115f487518e88])))) (.fork
    (.fork (.fork (.tip ([0x438115f467520e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip
    ([0x438119f457520e88])) (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip
    ([0x438119f457520e88])) (.tip ([0x438115f487518e88]))) (.tip ([0x438115f467520e88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x438119f457520e88])) (.tip ([0x438115f487518e88]))) (.fork
    (.tip ([0x438115f467520e88])) (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438115f487518e88]))) (.tip ([0x438119f487514e88])))) (.fork
    (.fork (.fork (.tip ([0x438119f457520e88])) (.tip ([0x438119f457520e88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438115f467520e88]))) (.tip ([0x438119f457520e88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x438115f467520e88])) (.tip ([0x438121f457518e88]))) (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438115f487518e88])))) (.fork (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438115f487518e88]))) (.tip ([0x438115f467520e88])))) (.fork
    (.fork (.fork (.tip ([0x438115f487518e88])) (.tip ([0x438115f467520e88]))) (.fork (.tip
    ([0x438115f487518e88])) (.tip ([0x438121f457518e88])))) (.fork (.fork (.tip
    ([0x438121f457518e88])) (.tip ([0x438115f487518e88]))) (.tip ([0x438119f457520e88]))))))))) i)

/-- The stage with 33 crossings scanned. -/
noncomputable def stage33 : Stage :=
  readStage 33 502 12 [27, 65, 60, 63, 56, 61, 42, 59, 52, 57, 46, 54, 55, 40,
  53, 49, 50, 51, 21, 48, 44, 47, 14, 45, 36, 43, 38, 41, 34, 39, 32, 37, 0, 35, 30, 33, 9, 31, 24,
  28, 23, 26, 17, 25, 20, 22, 19, 3, 18, 5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1, 2, 7] [(1, 7), (2,
  6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15, 3), (5, 17), (16,
  14), (3, 19), (18, 14), (19, 21), (20, 22), (22, 14), (17, 25), (25, 23), (23, 27), (26, 14), (24,
  28), (28, 0), (9, 31), (31, 29), (30, 32), (33, 29), (0, 34), (35, 29), (32, 36), (37, 29), (34,
  38), (39, 27), (38, 40), (41, 29), (36, 42), (43, 29), (14, 44), (45, 27), (44, 46), (47, 21),
  (21, 48), (49, 50), (51, 46), (40, 52), (53, 27), (46, 54), (55, 27), (52, 56), (57, 29), (42,
  58), (59, 29), (56, 60), (61, 27), (60, 62), (63, 29), (27, 65)] (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 0 124
  [0x1f019804000d0026017c74101001004c02e8e82020014003300800004004])) (.tip (readGen
  [0x407ce8e84] 9 136
  [0x400184800543e02a0100057802802fa01d060410d00a00be80e818102d003402f9d02807410200d4005,
  0x1d01b0740a8]))) (.fork (.tip (readGen [0x407cf8e84] 11 138
  [0xa4e80d83a05d0380f810101f805e02fa03a3a100807c029017d01d1d080403a00e80c0747418100dc024,
  0x740631d02b81c07c0808128023017474101024803a0301f027474102021803a0301f0274741020211f01,
  0x8c0603e740c0815ef80cc740691d03181c07c0808148023017d01d03020514002e9d01740800132f80cc,
  0x3a0c08184f809c740661d02a01c03a080817f000e47c05a1d03c01ba3a08081760230180f9d030205880,
  0x20a3be02e8e8174080026e0230180e8e830208900740603a3a0c0820a01d0180f8e8302062808c0603a,
  0x2e81c07408082c60260180e8e83020b13e02e9d01740a03a040415201180be80e818105200460301d02,
  0x80e8e84020c3007405f40747420105f40340301d1d0604179740661d03301407c08082caf80cc740631d,
  0x20d500740603a3a0c08348023017d01d03020cf008c0603a7c74201064c0460301f1d060418d00e80be,
  0x6805f40740c083b00230180f9d1d08041ac01180be80e8e84])) (.tip (readGen [0xfa04074e8e86] 14
  143 [0x60414c01600c07ce8181038c04c02fa03a06040c800a00be740a01d040806300400ba8074181016400c,
  0x71004c02f9d02020de009805d1d04041b48006c3a0360e81e00c0031401a018074101055404c02ea01d,
  0x3402e8e82020e8c00361d01b0080039e026017ce8101])))) (.fork (.fork (.tip (readGen
  [0xfa04074e8e86] 14 143 [0x4002d1d0198080039e02601807410102a0002])) (.tip (readGen
  [0x4074f8e84] 11 140
  [0x2301807410106b00280300e82020d4807405f3a040415201180c07408081280230180e810101f8005]))) (.fork
  (.tip (readGen [0x3e8100e84] 13 142
  [0x7405d1d04041cb01180c03a080819a023017ce81010074003])) (.tip (readGen [0x407ce8e84] 18 148
  [0x6805d1d04041f301300be80e8181019c002]))))) (.fork (.fork (.fork (.tip (readGen
  [0x3a7cf8e84] 4 130 [0x4c02f8e82020b9806805f3a040404401300c03a080804201a0180741010048004]))
  (.tip (readGen [0xe8e82] 9 135
  [0x4041458005a3e03301000485d0168740cc04000de00d00ba3a0808038f809c3a04e0274741010068008,
  0x1d0198740cc04f8e82020c8806805d3e807420105c9d0168740b404f9d02020af806805f1d]))) (.fork (.tip
  (readGen [0xf8e82] 11 139
  [0x7c05d3a02e8e81741000148e80c63a063020004a4002e9f0174e80b4060007e00e80be747418100f800d,
  0x20bec002d1d019808002ca01a0180f9d03020b180980603e3a0c0817e0260180f813a3a0810177000c6,
  0x8c0603a3a0c0835801d017ce8e83020d5008c05f3a0500e82040c9808c05f3a3a0c0830c023017ce8e83, 0x0]))
  (.tip (readGen [0x3e74e8e84] 9 136
  [0x241d0120080017202c01747410102b001002e8e820204f002005d1d040409700a00ba7c741810068012,
  0x3c0e81c008002be01a0180e8e830209e80b005f3a040410100400be7408081bc0140174f8e830205ebe,
  0xa00be7474181064405802e9f1d060418b01600ba807418105c802802f9d1d06041673a06081008afba,
  0x1d0240080069802802f9d02020d100500603a04041a1])))) (.fork (.fork (.tip (readGen
  [0xea0407cf8e86] 17 147
  [0x60412f01300be80e818103400640301d020206700c805f3a04040617c05f8100825be02e0080012c00a,
  0x260180f8e83020f700820601d04051c001200c03a0808381000b47c06c3a0270180053c01c02fa01d])) (.tip
  (readGen [0xfa04074e8e86] 11 139
  [0x40416201180be740a01d040815201300ba8074181029003a02ea01d060409400b80ba807418101f800c,
  0x60419300e80c07ce8181061804c02e9f1d060417c00a00ba807418105940460300e82020b2008c05f3a,
  0x1f018ce80c604001ac800663a033010006a404602f9d1d]))) (.fork (.tip (readGen [0x101f3e74e8e86]
  15 145 [0x680603a04041bd00d00ba3a08081a401a0180f81010194003])) (.tip (readGen
  [0x3e74e8e84] 15 144
  [0x301f027474102032dd01e004000ca024017ce8e830202f80500603a3a0c080ac026017474101011c00e,
  0x28db806005d3e3a0c0836e038017500e8302098ba03c00800398e815004001ca018017ce81010370028,
  0x10c0c07ce818147c1d0168740b404001e400d00c07408083c201f8174f8e83])))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0xe9f3e8100e86] 4 129
  [0x2e9f1d06040797c05a3a02d0e81680c00043000cc7c0661d0330180004804c0301d027c741020030007,
  0x9805f1d040411600d00be807418103e003402f9d02807410203c804c])) (.tip (readGen [0xf8e82] 11
  139 [0x8ce80c604000a401180be740808145000b47405a020004a00740603e0404093800573a02b810001f8010,
  0x68e80b4040016501180c07408082c801d0180f9d03020b1808c0603e740c082a40230174741010412001,
  0x2f9d1d06041aa01300c0747418106a404602f9d02020cf00740601d040418d01180be7474181061a001,
  0xe80c0747418106b003a]))) (.fork (.tip (readGen [0x3e74e8e84] 10 136
  [0x74f80c6740631d0318200024600198e80b4040008e01300c07c09d1d040808000a00ba7c74181006c023,
  0xc8f809c3a05c037474101028200150f80d83a078037474101027e00168f80cc3a06c0374741010262001,
  0x2e8e82028584003c1f0150740b806e8e8202058400330e816809d1d04040ae3a05f8174741014282001,
  0x206fc002a0e81b009d1d04040c48005a3a0390e81b00df3a04040c17c05a3a03301407c080816e740bf,
  0x3f01ba3a0808221000cc7405a0200081c002e9d0198740c606f9d0202081400319d01bc740e406f9d02,
  0x80e8e83020a000b00603e747420104d003402f9d1d060412a8005a1d02d013e7408082230009c7c06c1d,
  0x7ce81010584e818805f3a3a0c0a2a3000d83a064027ce8e83020a8806805f3a3a0c0828cf809c3a04e02,
  0x50740c804e9f1d060417b800633a02b8e81680df3a040417874060817ce8101458600150e80c83a07803,
  0x56201d05b1f3a05f1f1d0581d1d04d00480e001a801300be7500e84020c81d03100ba7c7418145ee001,
  0x740609d03041407ce81814739d0190740c80501f3a06041ce80741417c74141010418046a203e059203a])) (.tip
  (readGen [0xe9f3e8100e86] 11 139
  [0x3a0810128029017ce81403a08100fc02c0180f8e830201f00b00603e3a0c08074023017c7410100dc011,
  0x31404602f8e8202061009805f3a0500e820405200980601d04040a200e80c03a0808134026017ce8140,
  0x260260180f8e83020c300980603e3a0c082fa026017ce8e83020be008c05f403a0c082c6023017ce8101,
  0xe80be7408083aa0230180f8e83020d54002e9f017408003])))) (.fork (.fork (.tip (readGen
  [0xf8e82] 10 137
  [0x390180027e00198e80d83a066030004c008c05d1d040409100d00ba3a080811c0260180f81010200020,
  0x2ddd01207409004000b07405a1d02d010002b80340301d0202056ba0270e81380800141000cc7406c1d,
  0x3a0c08204023017ce8e830206fc002d1d0198740d806000c401300be7474181030404c0301f027474102,
  0x50004c0300e8202094809805f3a3a0c08223000b4740721d0360180044003402e8e8202081808c05f3a,
  0x58600168e809c3a054037ce8101054403402f9d02020a33a03040c074080a280e80c83a0780280e8101,
  0x40819200a00c07c74181063200168e80d83a066037c7410105ec03a02f9d1d060417801600be7474181,
  0x8041ce3a05f01747410146a200150f809c3a05203747410106a00340301d1d06041a701300be740a01d,
  0x500603a3a0c083a80140180f9d1d])) (.tip (readGen [0xea0407cf8e86] 11 139
  [0x2f9d02807410206a40340301d1d060417c8005d3e0319d0174740ba08001637405d1d02e81000548004, 0x34])))
  (.fork (.tip (readGen [0xf8e82] 18 149
  [0x4c0300e82020f780680603e04040d100700ba3a08080ce00e017ce81010134004])) (.tip (readGen
  [0xe9f3e8100e86] 14 143
  [0x7100340301d027c74102032002802fa01d060406301600be740a01d040805900d00be80741810154008,
  0x8004e1d0270100077003402f9d02020e880980603e3a0c0838a026017c74101]))))) (.fork (.fork (.fork (.tip
  (readGen [0xf8e82] 8 135
  [0x2096806805d1d04040d900a00ba3a080816602c017ce810102a8e815004000680260180e810100c400b,
  0x6041cc01300ba3a0808340026017ce8101063802802f9d1d060415d740661d033010004f803402f9d02,
  0x2802f9d1d])) (.tip (readGen [0x407ce8e84] 19 150 [0x1401747410107d4001]))) (.fork (.tip
  (readGen [0xf8e82] 11 139
  [0x3a05a030004a007405d1d0404084740541d02a010001f804602f9d1d060403e01180be747418100e8013,
  0x2fc0340301f02747410202ec03a0301d0202058ba0318e818c0800148023017ce81010289f0168e80a8,
  0x5f5d0198740cc040016501180c07ce8181058c03a0301f020209b808c05d1d040410601300c07c74181,
  0x4c02f9d1d06041aa01180be74080833c01d018074101063402802f9d1d060418601180be7474181])) (.tip
  (readGen [0x101f02] 14 143
  [0x8074181032804c0301d1d06040c800d00ba8074181018c05802fa01d060405900d00ba8074181015400a,
  0x77003402f9d1d06041cf8005a3e02d010006c803402f9d1d060418a00d00c07c09d1d04080e301180be,
  0x1300ba7c74181])))) (.fork (.fork (.tip (readGen [0xf8e82] 4 129
  [0x7c09d1d040808300d00c0747418101e404c0301d0202039809805f3a0500e8204010c002d0080004c006,
  0x1f0168740cc04000f200d00c0])) (.tip (readGen [] 8 136
  [0x4c0301f02020b8806805d1d040415d00d00be3a080821401d017c7410100d0004]))) (.fork (.tip
  (readGen [0x407cf8e84] 4 130
  [0x340301d020207c009805d1d040408300d00c07c08080260260174741010030004])) (.tip (readGen
  [0x407ce8e84] 16 146 [0x2601747410106e0001]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x3e74e8e84] 2 126
  [0x3a08081def80cc02000813a0660100036006805f3a3a0c0801e01a017500e83020074003300800024006,
  0x7c0661d033013a])) (.tip (readGen [0x101f3e74e8e86] 13 141
  [0x2c008017d01d1d080406201300c07ce8e840202c00500603a3a0c080a9000cc7406c1d0330180005400d,
  0x98f80b4740661d0330200036dd0120740900501f020206380b00603a3a0c0814e0260180f813a3a08101,
  0x74fa01d08041b101600ba807418106c1f01b0e80f03a06c0380e8101062404c0301f02747410204da001,
  0x1a0180e813e3a08103a002601]))) (.fork (.tip (readGen [0xfa04074e8e86] 7 133
  [0x2f9d020208e807e0603e740c0a1fc01c0180f9d030207f3e02d0e8198080011402601807410100bc008,
  0x1f0198e80cc040018101600be740a01d040816c00a00c07ce8181047c034])) (.tip (readGen [0xe8e82]
  13 143 [0x680603e040418900d00be74080818e026017c741010188003])))) (.fork (.fork (.tip
  (readGen [0xf8e82] 17 147
  [0x700603a040406101040c07ce8181412c0480301f3a060404b01080be3a080a03e028017c74101007c015,
  0x40763e03040804341f01f0e80a804000d000fc0c07c080a19c01c0180f8101033803f0301d020283080,
  0x80e8e83028e400700603a3a0c083900080180f9d03020a7807e0603e04e8e820487600700603e04e8e82,
  0x20f8808205f3a0500e82048f700f005f3a0500e82040f7007e0601d04051ed00e00c03a08083da01f81,
  0x820603a3a0c0a3e20240180e8e83])) (.tip (readGen [0x3a7cf8e84] 12 140
  [0x80f9d030203e808c05f3a040407b00b80be80e8181015c02e02e9f1d060403c01300ba7c741810050017,
  0x6040c301600be740a01d04080c001c00ba7c7418102f1f0150740a804000a601180be74080813802c01,
  0x40015301180c07c0808292e80cc3a05a02000a1805005f3a04041357c05a1d02d0100044c0280301f1d,
  0x74f8e83020cb00b00603e3a0c0832a038017ce81403a0810328e809c3a04e027c741010621d018c740c6,
  0x3e02d1d0120740cc06001da00a00ba7c74181070402802f9d1d06041af01180c03a080833001401]))) (.fork (.tip
  (readGen [0x101f3e74e8e86] 15 145 [0x500603a04041f000e80ba3a080819601d0174741010168003]))
  (.tip (readGen [0xfa04074e8e86] 18 149
  [0x6805d1d04041ef01300be7408082600320180e8101019c003]))))) (.fork (.fork (.fork (.tip
  (readGen [0xea0407cf8e86] 7 133
  [0x2fa01d06040fe00d00be740a01d040808a01600be80e818100ca00168f80cc7405a1d02d020000a800d,
  0x4f000d87c06c3a0330e8198100024c008017d00e830208f80500601d040411d00400be80e81810424028,
  0x60407002fa03a3a10082e1000fc7c06c1d039018005b004c0301d1d06041587c06c3a03601407c08082,
  0x4c02f9d028074102])) (.tip (readGen [0xea0407cf8e86] 9 137
  [0x580300e82020e680e00601d040418400a00c03a08082bc026017ce810104fc004]))) (.fork (.tip
  (readGen [0x4074f8e84] 15 144 [0x8005a3a03301000158001])) (.tip (readGen
  [0x3e74e8e84] 11 140 [0x3a02f9d02020d500680603a04041a901180be74080830c02301747410101f8004]))))
  (.fork (.fork (.tip (readGen [] 1 126
  [0x7c05a010003a806805f1d040406e00d00ba3a08080d401a0180f810101a4004])) (.tip (readGen
  [0xea0407cf8e86] 11 139
  [0x7d01d030204a00740603a040409300b80be80e818101f803402fa01d060403e00d00be807418100e8016,
  0x300e820208900740601d040410501180c03a08081840260180e8e830205f809805d403a0c0817601d01,
  0x2e9d01740c002c6026018074101058a0018c740c6040015201180c074080826e01701807410104b8034,
  0x6041aa01180c07c74181064c02202fa01d060418600e80be807418105f403402fa03a06041658005a3e,
  0x230180f8101076004602f9d02807410206b003a02fa01d]))) (.fork (.tip (readGen [0x3e74e8e84] 15
  144 [0x7ce8e83020663e0331d019808000ca022017ce8e830202f808c05f3a3a0c08092023017474101011c00b,
  0x2e9f1d06041b700f00c07c08081d2e80d802000e600e00be7408081b801a0180f813a3a08101a401d01,
  0x1100c07ce818106e4030])) (.tip (readGen [0x407ce8e84] 16 146
  [0x4c02f8e82020f5807405f3a04041e900d00c07408081ce0230180741010174004])))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x101f02] 10 137
  [0x7c09d1d04080df800661d02d010002f80340301d1d06040b701180ba3a080811a026018074101020000a,
  0x631f0168740b40501f02020bd809805f1d040412900d00be8074181044004c02ea01d060410f01180c0,
  0x7c05a1d02d0100])) (.tip (readGen [0xe8e82] 5 131
  [0x6805f1d04040f501300be3a08081e801a017ce810103b403402e9f1d060404500700be8074181009000a,
  0x7c05a1d033010005d803402f9d020208d00680603e040411901300c07c080822e02c0174f8e830207d00]))) (.fork
  (.tip (readGen [0xf8e82] 11 139
  [0x2801d01747410102120015cf80ba740571d02e820001f804c02f9d1d060403e01300be747418100e801c,
  0x318200029005202f9d0202051007405f3a040409a01180c07c0808133000b47c05d3a02a0e817410001,
  0x80320180f8e830205f808c05d1d04040b800e80c074080816201d0180e810102be0018cf80c6740631d,
  0x59403a0301f3a060416301180c07ce8181054803a0301f020209b808c05d1d040410600e80ba3a08082,
  0x740a01d040819300e80c03a080831a01a017ce8e83020c300a405f3a3a0c082fb000b47406c1d0330180,
  0x7ce810107600460300e82020ea80740603a3a0c0835801d017ce8e83020d5008c05f3a040419e01180be, 0x2301]))
  (.tip (readGen [0xe9f3e8100e86] 13 141
  [0x1600be740a01d04080cd01300be740a01d04080c900a00c074f8e8402063809805d3e8074201016000e,
  0x80f9d1d08041b100a00be747418106c004c02f9d02020cd809805f1d040419a01300be740a01d0408138,
  0x6808003b7000b47406602000e8005005d3e3a0c083960260180f8e83020e480680603e3a0c0838601a01,
  0x4002d0e81])))) (.fork (.fork (.tip (readGen [0x4074f8e84] 14 144
  [0xb00601d040418a01600be7408080c60140180e81010164003])) (.tip (readGen [0x101f02] 8 135
  [0x1000d87c06c02000b8805005f403a0c0821401a0174741010400003]))) (.fork (.tip (readGen
  [0x407ce8e84] 9 136
  [0x747410202f40280301d020205b005005f40740c0816803801807410102ac0280301f0274741020068011,
  0x40813f00a00c03a0808266e80a83a0540200092802005f403a0c0821a026017ce810103680580301f02,
  0x40018400a00ba7c7418105ca0017ef80bf040115e800443e0281d015074090080015e00d00be740a01d,
  0x7c06c3a0360100073405802f8e82020c7ba03040804611d0190740a8])) (.tip (readGen [0x3a7cf8e84]
  12 140 [0x33010002980340301f3a060407d01180be80e8181015df018c740c6040005301180ba7c7418100f0011,
  0x86f80c67405d1d0330180044c0460301f1d06040c300a00ba7c7418102f003402fa03a06040b27c0661d,
  0x40419800d00c07c74181065403402f9d0280741020651d0198740b404f8e82020c43a02d0e819808002,
  0x740a802001da01180c03a08083b20230174f8e83020e080740601d]))))) (.fork (.fork (.fork (.tip
  (readGen [0x3e74e8e84] 12 140
  [0x4e8e820403e808c0603a3a0c080aee80ba3a05d020001e008c0603a04040397c0423a02101000050018,
  0x6040c0740541d036010002f00340301d1d06040b201600be7474181029804602e8e820204e005c0603e,
  0x20a9808c05f3a3a0c0828601a01747410104d404602f9d1d060411301900c07ce8181030c01c02ea01d,
  0x3a0c08328e80bf3a060827ce81014621d0158740d404f9d02020c43e0330e819808002fe01d017ce8e83,
  0x20ed3a02e8e8174080038201a0174f8e83020d7be02a1d0150080032c0140180f9d03020ca806805d40,
  0x14017ce8e83])) (.tip (readGen [0xf8e82] 14 143
  [0x520140180f9d0302031c00361f01e0e80f03a054040002c80c80603e740c080aa01a0180f8101010400b,
  0x9e02601807410106d001c0301d1d060418a00a00be7474181038e00168f80cc04000ca01300c07c08081,
  0x9805f3a0500e82040ee00c80603a3a0c083]))) (.fork (.tip (readGen [0x3e74e8e84] 12 140
  [0x2ea01d060407f01780c07c09d1d040807d7405a1d02d010000f200168f80d8740661d02a0200005001a,
  0xf8740fc06000bc01c00c0747418102c802802f9d1d06040a601180ba3a080813801a0180f8101021404c,
  0x40413500e80be7474181044c04c0301d020208380380603e740c08186026017500e8302060400361d01,
  0x60418701300c07ce818105f803a0301d02020bd00980603a3a0c082cc029017ce8e83020a1805005d1d,
  0x240100065805802ea01d06041943a05f817ce8101462200168e80d83a056037ce810106200640301f3a,
  0x7c0663a02e8e815c0c003820140174f8e83020d780740603a04041a5740481d])) (.tip (readGen
  [0x101f02] 17 147 [])))) (.fork (.fork (.tip (readGen [0x3e74e8e84] 4 130
  [0x4c02f9d02020b980980603a040407900d00ba3a0808088026017474101004c004])) (.tip (readGen
  [0xe8e82] 11 139
  [0x9805f1d04040a200d00be3a080813401a017ce81010219f01b0740d8040003e7c0661d033010000e800d,
  0x3a06602000be80680603e040417901300be3a08082900260180f813a3a081017e0260174f8e830205200,
  0x26017c74101076004c02fa03a06041ac7c0543a0330e81680c0030ce80cc]))) (.tip (readGen
  [0xea0407cf8e86] 5 131
  [0x300e82020ba009805f3a04040f901300be80e818101140580301f1d060402400a00ba80741810034005,
  0x34]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xf8e82] 1 125
  [0x1f019804000dc01a017474101002003402f9d02020034002d00800014004])) (.tip (readGen
  [0x3e74e8e84] 12 140
  [0xfe0170180f813a3a08100fa0260180e8e830202b808c05f3a3a0c080a7000b4740541d02d0180005000c,
  0x1001d0180f810104200460301d0202083803805d403a0c0818001a017ce8e8302053008c05d403a0c080,
  0x740631d0318100070403402ea01d06041948005a3a02d013e7408083]))) (.fork (.tip (readGen
  [0x3e74e8e84] 12 140
  [0x403e80980603a3a0c080ae023017ce8e8302029ba0318e818c0800078f80b47405a1d03601800050014,
  0x740541d02a010002f00340301d1d06040b201300be7474181029804c0301f020204280500603e04e8e82,
  0x7405f3a3a0c0828602601747410104d404602f9d1d060411301300c07ce8181030c02802ea01d06040c0,
  0x5ef80b4740661d036018006580340301f3a060419500a00ba80741810651d0150740f004f9d02020c400,
  0xe80cc3a06602000e0809805d3e3a0c083])) (.tip (readGen [0x407ce8e84] 10 138
  [0x1d0168740b404001ce00d00be74080830a0260180f813a3a08102f601a0180741010540004])))) (.fork (.fork
  (.tip (readGen [0xf8e82] 5 131
  [0x2d010003ea00168f80cc740661d0330200011404c02f9d028074102009004c0301f0274741020034005,
  0x3402f9d1d06041767c05a1d])) (.tip (readGen [0xea0407cf8e86] 14 143
  [0x7500e830206400680603a04040a98006c3e0360100018c02802fa03a0604059800663e0330100015400a,
  0x7c74181077003402fa01d06041c500d00c03a08083880140180e8e83020d9009805f40740c0819402601,
  0x1900c0]))) (.fork (.tip (readGen [0xf8e82] 11 139
  [0x3a05a030004a007405d1d04040847c0631d02b810001f804c02f9d1d060403e01300be747418100e8013,
  0x7c080826e023017474101041803a0300e8202062be0319d018c0800148023017ce81010289f0174e80ba,
  0x40418d00e80be7474181061804602f9d1d060417d7406c1d036010005940460301f3a060416300e80c0,
  0x1d017ce8101076003a0301d1d06041ac01180be747418106a804602f9d02020cf00740601d])) (.tip
  (readGen [0x407ce8e84] 15 144
  [0x800663e0331d0198740cc08001c600d00be8074181033002e02ea01d06040cb00e80ba80741810168007,
  0x3e0360e81b008003e0e80a83a05402000f400b005d1d04041d3]))))) (.fork (.fork (.fork (.tip
  (readGen [0xe9f3e8100e86] 6 133 [0x9805f1d040417701300be7408082ac01a018074101009c003]))
  (.tip (readGen [0x407ce8e84] 9 136
  [0x500601d0404133800543e0360100049403402f9d020206d00b00603a04040b600a00be80e818102d000c,
  0x74f8e83020b9400241f01b0e80d83a04804000af009805f3a0500e820409f809805f3a0500e820409e80,
  0x1000d87405402000e6805005f1d040418f800783a02a0e81b00c0030802c01]))) (.fork (.tip (readGen
  [0xf8e82] 12 141
  [0x4c0230180f810102940340301f020203e808c0603a040405701180be7408080a601a017474101005000b,
  0x4041da01300ba3a080832c01a018074101065003a02f9d02020a180500601d04040c000d00be7408081,
  0x9805f3a])) (.tip (readGen [0x407ce8e84] 12 140
  [0x7d00e8302029c002b9f0198e80ba3a054040001fc002a1f01687409c060003b01600be80e8181005001d,
  0x4040a301300ba807418102540460301d0202043805005d403a0c080fa014017ce81403a08100ae01d01,
  0x260230180e8101042200150f809c3a072030006180b005f403a0c0814c017017500e830205280740601d,
  0x800187800663e02d1d018c740ba080017e00e80be8074181050c03a0300e82020a1005c05f403a0c082,
  0x2f8e82020cf807405f1d04041983a05f8180f81014620e81400603e04041888005a3e02a1d01b0740b4,
  0x1600c07c09d1d04081af00e80c07c09d1d04081ad800723a0330e81b00c0035601d017ce81010694034,
  0x5005f403a0c083b401d017474101075c04c02fa03a06041c1])))) (.fork (.fork (.tip (readGen
  [0xf8e82] 17 147
  [0x4081ee00d00c0747418107200340301f3a060414f00d00c07c09d1d04080ec7c0661d02d01000340005,
  0x1300be740a01d])) (.tip (readGen [0x4074f8e84] 12 140
  [0x6040bc01300c0747418101fdf018c740ba040005701180be740a01d040803f01300ba8074181005000d,
  0x62004c02f9d028074102061c03a02f9d02807410205fa00198f80b4740661d0330200059802802ea01d,
  0x740c083b400e017ce81403a0810356026017ce81403a081032a02c0180e8e83020ca00b005f3a8074201,
  0x680603e]))) (.fork (.tip (readGen [0x3e74e8e84] 15 144
  [0x4000e68005d3a031810003940460301f027474102032c04202f9d1d060405c00d00c074741810158006,
  0x1400ba7c7418106ddf0168740b4])) (.tip (readGen [0x3e74e8e84] 16 146
  [0xca01c0180e810106e80580301f0202075809005d1d04040d301600ba3a08080c801e0174741010120006,
  0x1200c07408083])))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x3e74e8e84] 13 142
  [0xf80cc3a05a0200063808c0603a3a0c080b001d0180f81010054003])) (.tip (readGen [0xe9f3e8100e86]
  14 143 [0x38c04c02f9d028074102032805802fa01d060406301c00be740a01d040805901900be80741810154009,
  0x331f0150740b406001dc01300c07c74181071403402f8e82020de006805f3a04041b400a00c07c74181, 0x40])))
  (.fork (.tip (readGen [0xf8e82] 12 141
  [0x8c0603e040409500e80c07408080ae01a0174741010050003])) (.tip (readGen [0x3e8100e84] 13 142
  [0x3a02f9d02020ed806805f1d04041b000e80ba3a080832e0230180741010258004])))) (.fork (.fork (.tip
  (readGen [0xea0407cf8e86] 14 143
  [0x4040a98006c3e0361d01b0740d8080006300a00be80e8181016600168f80e4740541d02a0200015400b,
  0x6041c500d00c03a08083880140180e8e83020d9009805f40740c0819401a017500e830206400680603a,
  0x1900c07c74181077002802f9d028074102073c03402fa01d])) (.tip (readGen [0xea0407cf8e86] 14 143
  [0x80e8181032802802ea01d06040c88006c1d0360100018c05802fa03a06040598006c3e03601000154008,
  0xb00603e3a0c083b801a017ce8101055404c02fa03a060414c01300be]))) (.fork (.tip (readGen
  [0x407cf8e84] 15 144
  [0x960140180f813a3a08100cb000cc740631d03a818001680700301f3a060405601300be80e81810124012,
  0x40413a00400c07c7418104c404802e8e8202074c002a1f0120e80a806000d28006c3a0318e81bc0c001,
  0x3a0c083c6014018074101074c0280301d1d06041bd01400be807418106dc0380300e82020db00680603a,
  0x208180e8e83028f800900603a3a0c083e002c0180e8e83020f400980603e04e8e82040f200900603a])) (.tip
  (readGen [0xfa04074e8e86] 11 139
  [0x2e9f1d06040bf01300c03a0808162023017500e8302052009805d403a0c081280230180e81010210012,
  0x5c01d0180e8101041804602f9d0202082808c0603a040410400e80ba3a080818a01d017ce81010308034,
  0x6805d3e3a0c082f800e017500e83020b280980601d040416401180be740a01d040815200e80be7408082,
  0x7c05d3a0318e81680c00359000d87c06c3a02a0e81b010003520230180f9d03020c300]))))) (.fork (.fork
  (.fork (.tip (readGen [0xf8e82] 9 137
  [0xbe014017ce8101043802802f9d020208680b005d1d04040b900a00ba3a080816801a0180e810100d4007,
  0x5005f3a040419101600ba3a08082])) (.tip (readGen [0xea0407cf8e86] 11 139
  [0x80e8181029003a02fa03a060409400d00be80e818101f803402fa01d060403e00d00be807418100e8013,
  0x3a06302000a900680601d040412e00e80c03a08082240260180e8e830205f807405f3a04040b100e80be,
  0x60417d01300c0747418105f003a02f9d02020b24002e9f0168740c6060016301180c03a08082c4f80ba,
  0x230180f8101076004602f9d02807410206b003a02fa01d06041aa00b80be8074181061803a02fa01d]))) (.fork
  (.tip (readGen [0x3e74e8e84] 10 138
  [0x1300c07408082c001a0180e8e83020a0006805d1d040411001300c07c080817401a017474101027c007,
  0x1a0180e8101061405802e9f1d060417b])) (.tip (readGen [0x3e8100e84] 15 144
  [0x6040d201300be740a01d04080cc00d00be8074181032c03402fa01d060405a01900ba8074181015800c,
  0xee809805f3a3a0c0838c01c0180f8e83020db809005f1d04041b601300c07474181039402802fa01d,
  0x5802f9d1d06041f0800661d033010007aa00198e80a83a05a03])))) (.fork (.fork (.tip (readGen
  [0x4074f8e84] 6 132
  [0x3a0808237000cc740661d036018003ec0340300e8202044009805f3a040402801600c07ce8181009c005,
  0xd00c0])) (.tip (readGen [0x407ce8e84] 6 132
  [0x98f80b4740661d033020005d404c02f9d02807410203ec02802ea01d060404600a00be8074181009c005,
  0x200198f80cc7405a1d033020005de001]))) (.fork (.tip (readGen [0x3a7cf8e84] 6 132
  [0x3a0c081dc0260174f8e8302044806805f3a040402b00d00c07c0808051000a87c05a1d02d0180009c00d,
  0x8074102055805802f8e820208f009805f1d040411c00d00be80e818103ec0340301f020207b005005d3e,
  0x1600c07c7418105d403402f9d1d060416d00d00be7474181055c04c02f9d02])) (.tip (readGen [] 19 150
  [0xd00c07c08083ea026017c741010138002]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x101f3e74e8e86] 5 131
  [0xe80c07c08081da0260180f813a3a081008a0260180e813e3a0810048f80cc7405a1d02d01800034007,
  0x1a0180e810105d00460301d020208b806805d1d04040f3])) (.tip (readGen [0x3a7cf8e84] 9 136
  [0x40019101300be740a01d040817201300ba7c74181057e00168f80cc040010d01900be74741810068005,
  0x1d0168740b4]))) (.fork (.tip (readGen [0xe8e82] 10 137
  [0xd00ba7c74181026003a02f9d0202048809805f3a040408e01180c07c080811a023017474101006c01c,
  0x301f3a06040b701600ba7c7418102c004c02e9f1d06040ae01600ba7c74181028003402e9f1d060409f,
  0x7c05a3a0318e81740c00204f80b47405d1d0288180037c03402e9f1d06040c47c04e1d02d01000304034,
  0x40414601300c074f8e84020a000500603e3a0c08268f80cc7405a1d0360180044403402e9f1d0604110,
  0x7c0633a031810005e1f01387409c04001613a05f817c741014545d01207408804f8e82020a8809805f1d,
  0x270e813809f3a04041a800d00be80741810641f017e740bf04e8e82028bdbe02b0e815809d1d040417b,
  0x3e0241d01987409c0701f02020e73a])) (.tip (readGen [0x101f02] 11 139
  [0x2e8e820208280680603a3a0c08176023017d00e830204a008c0601d040409301180be807418101f8009,
  0x1180be3a080831b000cc3a06602000be008c05d403a0c082c601d01747410104b8046])))) (.fork (.fork (.tip
  (readGen [0x4074f8e84] 19 150 [0x2c0180e81010138001])) (.tip (readGen [0xf8e82] 15
  145 [0x9a01401807410104c40280301f020206900b005d1d040406500e00be7408080be02c0180e81010158008,
  0x580300e82020ee80a005f1d04041b700d00c07408082]))) (.fork (.tip (readGen [0x3a7cf8e84] 16
  146 [0xb00601d04041eb00a00be7408080c80260180f81010174003])) (.tip (readGen [0xe8e82] 9
  137 [0x2201a017ce8101057c06402f8e820208700b005f1d040410d00d00be7408081720260174741010068007,
  0x680603e04041cd01900be3a08083]))))) (.fork (.fork (.fork (.tip (readGen [0xf8e82] 7 133
  [0x2c017ce810104b0e8120040021202c0174741010375d0168740cc04000308005a1d033010000b4005])) (.tip
  (readGen [0x3a7cf8e84] 8 134
  [0x74741810145d019805f3a040403400e80c07ce818100b804102f9d1d060501901200be7474181006400c,
  0x40012d7c05a1d03301000431d01b005f3a040410a00d00ba7c7418102d5f0198e80cc04000aa00b80be,
  0x3e0318e8174080031ce80cc3a066027c7410105760018cf80ba]))) (.fork (.tip (readGen [0xf8e82] 10
  137 [0x3a07802000503a0270e8138080013ee80a83a054020004c006805f3a3a0c0806c026017c74101006c01b,
  0x405bba0304e81820802160f80cc7406a1d038018002c1f0198740cc04000ae01300c074080815ae80f0,
  0x8c05f3a3a0c08204026017ce8e830206fba0270e8138080018801a017ce8e830206080500603e04e8e82,
  0xa2e80be3a05f0280e81014501d0160740b00501d02020a0005005f3a3a0c08222e80843a042020008800,
  0x20bd808c05f3a3a0c082f001a017ce8e83020b0ba0304e818209f3a0405151740701d038013e7408082,
  0xa803e0180f9d1d08041ce7c0609d031c13a3a080a350f80c83a06402747410106a1d0150740a804f8e82,
  0xc80603a3a0c083])) (.tip (readGen [0xfa04074e8e86] 12 141
  [0x1300c07ce8181062004c02f9d02020c3808c05d1d040407f01300c03a08080ae0260180e81010050005])))) (.fork
  (.fork (.tip (readGen [0x3e74e8e84] 3 128
  [0xe2740cc020007800d00ba3a08080e001a0180e810101b403402f9d1d060402001300ba80741810044007,
  0x9805f3a040411500d00ba3a08081])) (.tip (readGen [0xea0407cf8e86] 8 135
  [0x68f80b4040012800a00be8074181048c05802fa03a060410a00d00c03a080820001a017ce810100cc005,
  0x2001]))) (.fork (.tip (readGen [0x101f3e74e8e86] 18 149
  [0x680603a040413001300ba3a08081a200e0180f8101019c003])) (.tip (readGen [0xe9f3e8100e86] 17
  147 [0x7408083da014017c74101070004c0301f1d060412f00d00be740a01d04080d001300be8074181012c006,
  0x200168f80b404001ee01300be])))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 10 136
  [0x740661d033013e3a0808130023017ce8e830204880980603e3a0c08101000ba7c05d1d02d0180006c01c,
  0x2a0e815009f1d04040b000a00ba7c741810285d01387409c04f8e82020503a0360e81b009f1d040409f,
  0x8c09d1d04041027c0721d039013a3a08081bf000b474066027c741010311f01b0740d804e8e8202060ba,
  0x80f8e840209a006805d3e3a0c08254f80b43a05a0274741010445d01b0740d804f8e82020883e0318e81,
  0x74f8e83028a89d03800ba7c74181054403402e9f1d0604146740541d02401407409f1d040814001600ba,
  0xf0f8e82f0e8e82f003c04000bdc002e9f0174740b406e8e82020bc3e03c0e81e009d1d04041613a06201,
  0x3a081039c740c302f9d1d06051a801300ba7d00e84020c83e740a0be3a0a0ba3a0a0808210022f6f9d02,
  0xf80c13a0608280f813a3a081239cf80c83a0640280f813a])) (.tip (readGen [0xe8e82] 7 133
  [0x3a05a030007f805005f3a04040dd7c05a3a02d0100035c02802e9f1d060403201300ba7c7418100c000e,
  0x20963e02a0e8150080023e01a0180f8101047404102e9f1d060510901200ba7c741810425f01b0e80cc,
  0x3600be740808304f80f03a07802747410105c1d01b0740d8040015901300ba7c7418104ec02802f8e82, 0x3a])))
  (.fork (.tip (readGen [0xf8e82] 13 141
  [0x40409d3a06c010004b1d02400be7408080c4e80b43a0660280e8101016004c0301f027474102014800c,
  0x98740cc040013600a00c07c09d1d04080db740541d02a01000335f0150740d804e8e820206380680603a,
  0x1600c07474181072ce81b005f1d04041b1740661d033010004e1d01])) (.tip (readGen [] 14 142
  [0xb6740be02f8e820282cba0240e816009f1d040405901300ba80f8e840202a802005d3e80742010078018,
  0x7474101038dd0168740cc04f8e820206500500603e3a0c081520208174f8e830282d80c005d3e3a0c080,
  0xaae80a802f8e82020a6006805d3e3a0c08272014017ce8e83020721d02fc0ba3a080a1c6f80a83a05c02,
  0x4041c57c0543a0360e81200c0036a0260180f8101067401c02fa03a3a10083140260180e813e3a08102,
  0x3a10083b8e80c13a06082008e93e0361d0190740e006001d201f00be80e8e84020e7be03c0e81e009d1d,
  0x3e02a0e815009d1d04041e201300be7474181078006402e9f40])))) (.fork (.fork (.tip (readGen
  [0x3a7cf8e84] 16 146
  [0x1800c07c74181071c05802f9d020206780e005f1d040406601600be7408080c80320180f81010174006,
  0x410301f1d06051c7])) (.tip (readGen [0xfa04074e8e86] 8 135
  [0x740a01d040812801600c07ce8181048c02802ea01d060410a01300be74080820002601807410100cc006,
  0x1d0198740b4040018301300be]))) (.fork (.tip (readGen [0xe8e82] 16 145
  [0x8e01a017474101035804c02e9f1d06040cf8004e3e0331d0198740cc080006601300ba7c741810190005,
  0x7c0661d03301407c08083])) (.tip (readGen [0xe9f3e8100e86] 15 145
  [0x1600be3a08083e0026017ce81010774002]))))) (.fork (.fork (.fork (.tip (readGen
  [0x3e74e8e84] 13 142
  [0x1600c07c080818c02c017474101025802802f9d1d060406201300c07c08080a401a0180e810100f400c,
  0x9805d1d040413801300ba3a080826c0140180f8101036c01002e8e8202066be0241d0150740d806000c7,
  0x1c00c074080839602c0174f8e83020d880])) (.tip (readGen [0x4074f8e84] 9 136
  [0xb00603a04f8e820405e80b005d403a0c08169000e47405a1d03c018000d40280301d027c74102006800e,
  0x2d020004f402802f9d02807410204940280301f3a060410d00a00be80e8181042c0580300e820206d00,
  0x3a080834201f8180e8e83028b900700603a3a0c082e50009c7405a1d02a018004fe00168f80cc7405a1d,
  0x1c00be740a01d04081cd00400c0]))) (.fork (.tip (readGen [0x3e74e8e84] 13 142
  [0x68740b404000c701180ba3a080812c01a017ce8e8302031008c0603a3a0c080b00260180e81010100006,
  0x1180ba7c7418106c5d01])) (.tip (readGen [0x407ce8e84] 15 144
  [0x747410106d803402fa03a06040e501600ba8074181034803402ea01d06040cb00a00ba8074181016800a,
  0x3a04404000f8400361f01b008003d1000b47c05a3a02d0e8168100038c0180180f813a3a081036e01c01,
  0x3a05f81008f84002a1f0150e80a8])))) (.fork (.fork (.tip (readGen [0x407cf8e84] 14 142
  [0x301f020282cbe0221d01500a03e04040597c0483a0360e81b00e03a04040557c0661d02d0100010401a,
  0x2a0e81980c00152740bf0301d0202831be0361d0120740b80701d020203180b005f40740c080b6f80bf,
  0x80e8e840287180c005f407474201038e00198740cc04000d48004e3e02a0e81680dd1d04040c88005a3e,
  0x6c80340300e82020ce80b00603e747420106280280301d1d06040ea00a00c07c09d1d04080e401040be,
  0x1300c0747418107280580301d1d06041c400a00be807418106d40280301f1d06041b43a078018074101,
  0x7474201078804c0301d1d06041df01600c074f8e84020ee00680603e3a0c083a20380180f9d1d08041cf,
  0xb005f40])) (.tip (readGen [0x101f02] 12 141
  [0x7405d1d040418700f40c03a080812a01e817c7410101fc003]))) (.tip (readGen [0xe8e82] 13 141
  [0x7c7410101880340301f1d060405e00d00c074f8e840202c006805f1d040404200100be80741810074017,
  0x3a0c08192e80f03a078027ce8101031c01002e9f1d06040963a060817c74101418a00150e80d83a07003,
  0x60413600d00be7408081fb000d87406c0200071008205d3e3a0c0a19a02a0174f8e8302066809805d3e,
  0x240e812009d1d04041b101040c07c7418145280540301f1d060414a00d00ba7c7418104e002802e9f1d,
  0x7c05a02000ef00b005f403a0c083a0f80b43a05a02000e1be0330e819808003760260174f8e83020d9be,
  0x1000cc])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xe8e82]
  1 125 [0x1f019804000d4026017ce8101002004c02f8e82020034002d0080000c004])) (.tip (readGen
  [0xe8e82] 11 139
  [0x747410205f00340301f1d060415201300c07c080820a026017ce8101041001c0301f02747410202fc009,
  0x3402fa03a06041ac00d00be8074181064e001b0f80d804001867405a1d02d010005f40280301f02]))) (.fork (.tip
  (readGen [0x101f3e74e8e86] 4 129
  [0x260180e810104580340301f02747410203c9f0198e80b43a05a0300041c003300800030004])) (.tip
  (readGen [0x3e74e8e84] 8 136
  [0x2c017ce8101073004c0301d02020c1805005f3a040415d00d00ba3a080827c02c01747410100d0005])))) (.fork
  (.fork (.tip (readGen [0x3a7cf8e84] 14 142
  [0x4f9d020202cbe0361d01c8740cc0701f020202ac00330e81680800086f80a8740540280741010078015,
  0x7ce81810351d0168740b404f9d02020653e02a0e815008000b6e80bf3a05f827ce81014165d0158740ac,
  0xa00ba7c7418103a005802e9f1d06040e4740541d02a013e3a08081c6038017501f1d08040e000d00c0,
  0x7ce8e83020da80500603a7c74201062804c02fa03a060415574054017ce81010531d0198740cc0400139,
  0x50740a804f8e82020f13a0390e81680a01d04041dc01600be7474181074804c0301d3e3a100839e02c01, 0x1d01]))
  (.tip (readGen [0xea0407cf8e86] 13 141
  [0x7c0783a03c01407c08080c50009c7404e027ce8101016200150e80a8040005401300ba80741810054015,
  0x74fa01d08050c700500ba7d00e8402063c00361d01b0080014e026017d01d030204b00680603a040407c,
  0x50080028801a017d01d030209c009805f40740c0826c026017500e830206d806805f40740c0819201f81,
  0x1300be8074181070c04c02fa03a3a100836201a0180741010669f0150740a80500e82020c4ba0360e81,
  0x580301f1d06041db00d00c07c74181074003402fa01d06041c9]))) (.fork (.tip (readGen
  [0x407ce8e84] 12 140
  [0x60407d01300be740a01d04080578005a1d02d010000fe00150740a8040003b01300be80e81810050017,
  0x6040a500e80c03a0808146023017500e830204a80980603a040408501180ba7c7418101fc03402ea01d,
  0x2f9d0202083c00361f0168740cc06000c301600ba7c74181030002802f9d02807410202c803a02ea01d,
  0x98740cc0701f02020c44002d1d01c8740a806001878005d1d02e810005f802802f9d028074102059803a,
  0x8074181076804602f8e82020ec807405f1d040419f00e80be3a0808331000d83a06c02000cabe0361d01, 0xd00be]))
  (.tip (readGen [0xfa04074e8e86] 14 143
  [0x38740d806001cf00d00c07ce8181071403402f9d02020e200500601d04040a801300ba80741810164006,
  0x4c02e8e82020e8c002d1d01]))))) (.fork (.fork (.fork (.tip (readGen [0xf8e82] 5 131
  [0x1300be7408081ea0140180f810103cdf0150040008a01a017ce81403a0810048014018074101008c008,
  0x1300be747418105d804c02e8e820208d3e0361d0150740a806000fa])) (.tip (readGen [0x407ce8e84] 11
  138 [0x2e9f403a10081280080174fa01d080407e7c0481d02401407c080807cf80903a0480280f810100e8020,
  0x740781d03c0140740808176014017ce81403a08101620140174fa01d08040a401300be80741810288028,
  0x97006805f1d040412b800541d02a0100044803402e9f1d06040c5800723e0270e81b00dd1d04040bf,
  0xb13e0240e81b00a01d040415200d00c03a080828e01a017500e830209bc00241f0150e80b43a04204,
  0x2d010005e401c02f9d0280741020591f017e0601d04051637c05c3a03601403a08082c7000e43a07202,
  0x7c080830cf80a87405a1d02701c07c08082fa740c102e8e82028be400360e819009d1d040417c7405a1d,
  0x3d000b43a05a027c74101064c04c02e9f1d060418d7c05f9d02fc1407c080a30cf80b87404e1d02b01c0,
  0x1600be80741810762001c8e80cc3a078037ce810106b1f01387409c0501f02020d5009805f403a0c083]))) (.fork
  (.tip (readGen [0x3a7cf8e84] 12 140
  [0x80f8101028c0460301f3a060407d01180be80e8181015df0174e80ba040005301300ba7c741810050010,
  0x40014301300be74080826a0230180f8e8302061809805f3a0500e82040603e0331d0198080014c02301,
  0x74f8e83020cb00680603e3a0c0832a01a017ce81403a0810328e80cc3a066027c741010621f0174740ba,
  0xf80cc7406602000ed009805f3a3a0c0835e02601])) (.tip (readGen [0xe8e82] 10 137
  [0x74f8e830205000b005d3e3a0c0813e02c0174f8e830204c3a0330e8198080006c01d017474101006c01f,
  0x390100030401002e9f1d06040b000d00ba7c7418102b802802f8e8202050807e05d3e3a0c0a14001601,
  0x44004c02f9d0202081be0319d015c0800204f80de740661d03a8180037c04c02e9f1d06040c47c0721d,
  0x7c7410105440340301d3e3a10082800320180f8e830209a3e02a1d01987409c060011101900ba7c74181,
  0x74740ba04001787c0609d03041004585f01c0e80cc3a06a03000b09d03100be3a080a2a2e80f03a06402,
  0x4041a801180c07c080834602c017d00e83020c83e030ce818409d1d040517b3a06801747410105edd01,
  0x7405f9d03041c07c080a39cf80c47405c1d03b01c07c080839ce80c102f9d02028d43a0350e81f809f3a,
  0xf80c2])))) (.fork (.fork (.tip (readGen [0x3a7cf8e84] 14 144
  [0x980601d04041dc01300c07c08080c601a017ce81010164003])) (.tip (readGen [0x407ce8e84] 12 140
  [0x2ea01d060409500e80ba7c7418101fc02e02f9d028074102015e00174f80c67405d1d02e820000fc00e,
  0x8cf80ba740631d031820005f804c02f9d028074102059804c02fa01d06040a600d00ba80741810294046,
  0x33018006ae00168e80cc040019501300ba7c741810651f0168740b40501f02020c43e02a0080061e001,
  0x5005f403a0c083b5000d8740661d]))) (.fork (.tip (readGen [0xe8e82] 14 143
  [0x2fa01d06041dc01300be7408081c9000cc7c05a0200071806805f1d040405b01300c07c741810154005, 0x34]))
  (.tip (readGen [0xe8e82] 15 145
  [0xcc01d017c74101033003402f9d0202032808805f1d040405f00f80be3a08080b801d017c74101012400a,
  0xe80be7408083c801e0180f8101078c0340301f02020de80880603e04041b901300be7408081])))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [0xe9f3e8100e86] 5 131
  [0x208c80740601d04040f401180be740a01d0408045800663e0330e81980c00048026017ce8101008c005,
  0x4602f8e82])) (.tip (readGen [0x407ce8e84] 12 140
  [0x2ea01d060407d00e80be740a01d04080578005a1d02d010000fe00168f80b4740661d02d020000ec014,
  0x7d00e8302053006805d403a0c0814a01a018074101028c04602ea01d060409500e80ba7c7418101fc034,
  0x7c0543a0330e8150100030ef80ba3a05d02000bf400330e8198080018601a017ce81403a081016402601,
  0x6001ab00d00be3a080833e01d017c741010662001b0740d804001957c0541d02a01407c0808311000b4,
  0xd00be8074181076804602f8e82020ecc00331d01b0740e4]))) (.fork (.tip (readGen
  [0x101f3e74e8e86] 12 139
  [0x8040537c0663a0318e81a40e03a040403f7406c1d0360140740808076f80d87406c0280f81010050024,
  0x680c0010af80cc3a06602747410101f40460301f02747410201ec0280301f3a3a10080ae01d017d01d1d,
  0x4601a0180e8e830204dc00318e817409d1d04040958005d3e0319d0174740ba08000878005a3a02a0e81,
  0x4040c301600ba80f8e840206000680603e747420102ca0018c740c604e8e820205280a40603a3a0c081,
  0x3a1008286017017d01d1d0804113800633a0318100042003a0301f3a06041077c04e3a0240e81680e03a,
  0x74080830ef80ba740781d03481c07408082fc01a0180f9d1d080416601300c07474181052403a02fa03a,
  0x2a026017501f1d08041943a05f817d01d03028c43a0360e817009f40740c08310f80b47406c1d03301c0,
  0x390e81680a03a04041ab01180c07409f1d040819f01180c07409f1d0408198740541d02a01407408083,
  0x76803a02ea01d06041d77c0663a03301407c080838202c0174fa01d08041af00e80ba7d00e84020d6ba,
  0xb005f407474201])) (.tip (readGen [0xe9f3e8100e86] 11 139
  [0x301d027c7410202ec04602f9d028074102029004c02f9d028074102025004602f9d02807410201f800c,
  0x3a0c082f801a017ce81403a08102ca01d017d00e83020b1808c05f1d040416200e80be8074181054804c,
  0x230174f8e83020d64002e9d018c08003260260180f8e83020c3009805f3a])))) (.fork (.fork (.tip
  (readGen [0x101f3e74e8e86] 14 143
  [0x2a0200032002802e8e820205480200603e04e8e820402c80200603a3a0c080aa0260174741010104011,
  0x80e810103a805802fa03a06040e37c06c1d02a0100038004c0301f027474102032a00198f80d8740661d,
  0x4041c401300c0740808378008017500e83020d900e00603e740c0831401a0180f813a3a081029801401,
  0xb00603a04f8e82040ee00200603e740c0839e014017d01d03020e280680603a])) (.tip (readGen
  [0xea0407cf8e86] 12 141
  [0xd00c07c08083b402c01807410106ac04c02fa01d060418800d00c03a080830e0230180e81010254005]))) (.fork
  (.tip (readGen [0x407cf8e84] 16 146
  [0x4c0300e820209900780603e04040d301100c07408080c00220180e81010128004])) (.tip (readGen [] 15
  144 [0x4001b701300be7474181039804602f9d1d06040e500f80ba7c74181017004c0301d027c741020158007,
  0x9805f403a0c083ba01a0180f8101074df0190e80c8]))))) (.fork (.fork (.fork (.tip (readGen
  [0xf8e82] 8 135
  [0xb005f3a040410c7c0543a02a0100042805802e8e8202059ba0330e819808000680260180e810100cc009,
  0xb005f3a3a0c08398008017ce8e83020aebe02d1d0168080027c014017ce8e830209180])) (.tip (readGen
  [0x101f02] 17 147 [0x26017ce8e83020f8809805d403a0c0809602c0180f8101007c003]))) (.fork (.tip
  (readGen [0x4074f8e84] 13 142
  [0x500603e740c080c4023017ce8101017a001a4e80d2040005800a00c03a080808001d01807410100f400b,
  0x84026017ce810105100460301d020209c00740603a040413601300ba8074181031c0340301d020204b00,
  0xd00c03a08083])) (.tip (readGen [0x101f02] 15 145
  [0x4602f8e82020f5009805d1d04041e800e80c03a080819601a0180741010168004])))) (.fork (.fork (.tip
  (readGen [0xea0407cf8e86] 4 129
  [0x7d01d0302079009805d403a0c0810601a017ce810101cc0340301f1d060401200d00ba80741810030007,
  0x1a0180741010458e819804001f002601])) (.tip (readGen [0x3e8100e84] 10 138
  [0x1300be7408083240260180f8e83020bd806805d1d040416001300c03a0808220026018074101027c005]))) (.fork
  (.tip (readGen [0xf8e82] 5 131
  [0x1300c07c08081e601d01747410103b40460301d020203a400319f018c080008a026018074101008c006,
  0x8c05f3a04040f4])) (.tip (readGen [] 18 148
  [0x3a0360e815008003e802c0180f810107cc0340301d027c741020130003]))))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0xe8e82] 3 129
  [0x1a017c7410103dc04c02f9d020203c00980603e040407700d00be3a0808040026017ce8101002c005])) (.tip
  (readGen [0xf8e82] 9 137
  [0x2601807410105c804c02f9d020208680980603e040410b01300ba3a08081680230180e810100d4005]))) (.fork
  (.tip (readGen [0xfa04074e8e86] 8 135
  [0x9805f3a040412401c00c07ce8181048c02802ea01d060410a01300be7408081b001401807410100c4007,
  0x800663a0330100060c0340300e820209e00])) (.tip (readGen [0xfa04074e8e86] 15 145
  [0x1600be7408083e00260174741010774002])))) (.fork (.fork (.tip (readGen [0xea0407cf8e86] 17
  147 [0x7d00e8302097809805f40740c081a000e0180e81010339f01820402096f80c87404e1d0270180012c00a,
  0x4081f101300c07c7418107b803f0300e82028e000700601d04041c08005a3e0241d01c80c0029e03201,
  0x700be740a01d])) (.tip (readGen [0xea0407cf8e86] 14 143
  [0x2f9d02020a580980601d04040ea01300ba8074181038200168f80b4040005501300c07c741810078007,
  0x340301f1d06041dc01180be80e81810530046]))) (.fork (.tip (readGen [0xf8e82] 15 145
  [0x2601807410107a80100300e82020ee809805d1d04040e501300be7408081980260180f8101032c005])) (.tip
  (readGen [0x407ce8e84] 15 144
  [0x8074181034802802ea01d06040cb00a00be80e8181019405002fa01d060405f00a00ba80741810168012,
  0x4081b701200ba3a080836c026017ce81403a081029a01a01807410104e805802e9f1d060413100a00ba,
  0xc602c017474101074e001b0740d804001c6800543e02a010006f600190e80b804001b900c00c07c09d1d,
  0x2001e07409004001f07c0541d02a010007a004802f8e82020f3ba02e0e817008003]))))) (.fork (.fork (.fork
  (.tip (readGen [0xea0407cf8e86] 8 135
  [0x7e05f40740c0a21401c017d01d030208500500601d040410001300c03a08081b002c017ce810100cc009,
  0x100300e82020ad006805f3a040413c800663e033010004a00340300e820209200])) (.tip (readGen
  [0x3a7cf8e84] 11 138
  [0x44e80cc3a066027ce81010250e816805f3a040407e01180be7408080f4e80ae3a057027c7410100f8012,
  0x60410601600c07ce8e840205f80c805d407c7420102edd015c740ae04f9d02020523e02e8e817408001,
  0x740661d033013e7408082ca740b40301f02020b1be0318e818c080028201d01807410104ac04c02e9f1d,
  0x740631d0330180067803a02f9d0280741020635d01a4740d204f8e82020c33a0348e81a409f1d040417d,
  0x740691d031813e3a0808354f80c6]))) (.fork (.tip (readGen [0x3a7cf8e84] 9 136
  [0x2f9d1d06040bd01300ba7c7418102e403402f9d020205600680603e04040ab00700be74741810068012,
  0x70740a0040010e7c05f9d02fc1004435f0170740b8040010d01300be3a0808202014017c741010378028,
  0x40b93e0391d0198740f0060016700d00ba7c74181057c01c0301f1d06041257c05f9d02fc1004439f01,
  0x6805f1d04041a27c0543a0330e81380c00322026017ce8e83020c5806805f3a0500e82])) (.tip (readGen
  [0xe8e82] 12 141 [0x4c0301f02020d5be0330e81680800310026017ce81010050003])))) (.fork (.fork
  (.tip (readGen [0xe8e82] 2 127
  [0x2040806805f1d040407101300be7408080d80260180f810101ac03402f8e8202007be03300800028006,
  0x3402f9d02])) (.tip (readGen [0xf8e82] 14 143
  [0x416600170f80a8740421d0210200016404c0301f3a060405501300be7408080860260180f81010104014,
  0x35200198e80d83a066030006500680603e04040a901600c074080815002c0180f9d0302031c002fc080,
  0x20e280500601d04041b401040c0747418146280600301d1d060418a00a00ba3a08081d001a0180f8101,
  0xcc026017474101078003402f9d02807410207700340300e82020e880680603a3a0c0839e014017ce8e83,
  0xd00c03a08083]))) (.fork (.tip (readGen [0x407ce8e84] 15 144
  [0x8074102053404c02e9f1d060413101300ba8074181034803402fa03a060406501100be8074181017c009,
  0x8006c3e036010007c1f0168740cc04001bd800623a02f010006e40380301f02747410206dc04602f9d02])) (.tip
  (readGen [0x3e8100e84] 16 146 [0x5005f3a04041eb01300ba3a08083d20140180741010190003]))))))
  (.fork (.fork (.fork (.fork (.tip (readGen [] 10 138
  [0x2f9d1d06041a88005a3e0331d0198740cc080017b01600ba7c7418105440340301d027c741020500005,
  0x4c0301f0274741020738058])) (.tip (readGen [0x3e74e8e84] 6 132
  [0x3a06602000773a02d0e8198080011201a01747410100ac03402f9d1d060402900d00be7474181009c00d,
  0x2e9f1d060415701300ba8074181055802802f9d020208f006805f3a040411c01300c0740808236e80e4,
  0xd00ba7c7418105b405802f9d1d060416b740781d0360100056c064]))) (.fork (.tip (readGen
  [0x3a7cf8e84] 12 140
  [0x98740cc04000a601180be7408081380260180f8101026df018c740c6040005300d00ba7c74181005000e,
  0x40ca3a02d0e819809f1d04041887c0631d0318100050df018c740c6040011300d00c07c74181030df01,
  0x330e81500c003b40260174f8e83020e0805005d3e3a0c0832c00e0180f8e83020ca806805f3a0500e82,
  0x7c05a3a])) (.tip (readGen [0x407ce8e84] 14 142
  [0x18c07002e9f403a10080b2026017d00e8302021809805d403a0c08083000d83a06c027c741010078013,
  0xc6e80b83a05c0280f8101038c03402ea01d06040d47406c1d0360140740808190e80f03a078028074101,
  0x2e8e82020ceba02a0e815009f3a040418a8006c3e0361d01b0740d808000ea7405f9d02fc1407c080a1,
  0x4f9d02020e7c002d1f0168e80b43a05a04000e5400361d0138740b406001c401300ba7c7418106d004c,
  0xe80b43a05a02000efc002a0e815009f1d04041dc01300ba7c741810745d0150740a8])))) (.fork (.fork (.tip
  (readGen [0x407cf8e84] 16 146
  [0x700300e82020dc005005d1d04040e700a00c07c08080c80260180e81010174004])) (.tip (readGen
  [0x407ce8e84] 9 136
  [0x7ce8101068404c02f8e82020c7c002d1f0150e80b4060015e00d00c074080816c02601807410102ac005,
  0x2601]))) (.fork (.tip (readGen [0xfa04074e8e86] 10 137
  [0x74f8e830205f002005f40740c0817402c01807410102b405802ea01d060409f00400ba80741810260013,
  0x2888009005d403a0c08220014017ce81403a081021e0260180f9d030208100500603e740c081be00801,
  0x40016000a00be740a01d04081507406c1d03601403a0808280014017ce81403a0810268020817500e83,
  0x7c06c1d02a0100069c03402f9d02020d180b005d3e3a0c08319000d8740781d03601800615d0150740d8,
  0x1d0150740a804001d4])) (.tip (readGen [0x3a7cf8e84] 13 142
  [0x1d018074101076dd0168740cc040006201180be80e81810160003]))))) (.fork (.fork (.fork (.tip
  (readGen [0xe8e82] 12 141
  [0x7c0541d0360100062004602f8e820208980980603e04040c301180be7408080780260180f810100ec006,
  0x6805f1d04041da])) (.tip (readGen [0xea0407cf8e86] 16 145
  [0x2033400320e819008000c1000cc7405a1d03601800175f0170e80b8040004a01100be80e8181012000d,
  0x7c01f8180e8e83028dc00400603a3a0c0837002c017500e8302075809005f40740c081a6030017d00e83,
  0xb00603e3a0c083d8740c10300e82028e39d03800c03a080838e02c017ce81403a08103]))) (.fork (.tip
  (readGen [0x101f3e74e8e86] 11 139
  [0x7405a1d02d020002ec03a0301f02747410202900460301f027474102025004c0301f02747410201f800a,
  0x52023017d01d03020c3009805d403a0c082f80260180f813a3a08102ca01d0180e8101058a00168f80cc,
  0x1d0180f9d03020d600680603e740c083])) (.tip (readGen [0xfa04074e8e86] 17 147
  [0xb0080039002c017d01d030207600b005d403a0c081a0032018074101018401c02f9d028074102012c006,
  0xf809c3a04e02000f8c00361d01])))) (.fork (.fork (.tip (readGen [0xf8e82] 12 139
  [0x701d020202bba0318e818c09f3a04040537c0661d033013a3a0808078f80b43a05a0274741010050019,
  0x20533e02e8e81740800138f80c6740541d02b81c07c08080fb000c67c05d020003dbe0319d0198740d2,
  0x2fc0ba3a080a178f80a83a05c02747410102f1f0198e80a83a05a0380e810102c9d0198740cc04f9d02,
  0x3a05d027ce8101050df0198740cc040013500e80c07ce8e8402061be0331d0150740b40700e82020601d,
  0x68740b40700e82020ca1d03600be74741810621f0168740b404e8e82020bf808c0603a3a0c082f4e80ba,
  0x2f8e82020d7807405f3a0500e82040cc3e0330e81f809d1d040419600d00c07ce8e84020cabe02a1d01,
  0x3a0360e81b009f3a04041da7c0661d033013a3a0808382740d8])) (.tip (readGen [0xfa04074e8e86] 13
  141 [0x8074102015003402fa03a0604052800781d03c0100010200198740cc040003d00a00be74741810074019,
  0x8074181025801002f9d403a10080c4026017ce81403a08100bce80cc3a066028074101016004c02f9d02,
  0xb00603e740c081c4026017d01d030206dbe0361d0198740b40701d020206380680601d040409d00d00ba,
  0x740808335000d83a06c02000cbc002d0e81680800300026017ce81403a0810288026017500e830209c00,
  0x6041bb01300ba807418106cc03402ea03e3a10083620140174f8e83020d8009805d1d040419b01300be,
  0x4c02f9d1d06041d001300c07ce8181072404c0301f3a]))) (.tip (readGen [0xf8e82] 6 133
  [0x26017ce810105ac04c02e8e82020ad80980603a04040fb01300ba3a08081dc01a017ce8101009c005])))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x3a7cf8e84] 2 126
  [0x20007100d00ba7c7418101b1f0198e80cc3a0660300007809805f3a0500e8204007400330080001c006,
  0x7405a1d02d013e7408081def80cc])) (.tip (readGen [0x3e74e8e84] 12 140
  [0x6040a600e80c07c09d1d040807d01480c07474181015c03a02f9d1d06040537c05a3a02d01000050010,
  0x40418801300ba3a080826a0230180e8101041c04c0301f3a06040c300d00ba8074181030004c02f9d1d,
  0x9805d3e3a0c0835ef80b43a06602000cb00680603e740c0832a014017500e83020ca3a02d0e81c809f3a,
  0x9805f3a3a0c083b4e80c63a06302000e080]))) (.fork (.tip (readGen [0x3e74e8e84] 12 140
  [0x301f0202043808c05d1d040407b01180c07474181015c04602f9d1d06040537405d1d02e810000f0012,
  0x747410104d403a02f9d1d060411300d00c07ce8181030c0340301d1d06040b200d00be74741810298046,
  0x20ca3a02a0e815009f3a040418801180c07408082f4023017ce8e83020a9807405f3a3a0c0828601a01,
  0x5005f3a3a0c083b4e80b43a05a02000e0806805d3e3a0c0835e02c017500e83])) (.tip (readGen
  [0xe8e82] 12 141 [0x26017c741010769d0198740b4040018801300c07c080830e026017ce81010050004]))))
  (.fork (.fork (.tip (readGen [0x407cf8e84] 7 134
  [0x1300c07408082d801a018074101056004c02fa03a060412700a00c07c08082120260180f810100c8006,
  0x5802fa01d0604170])) (.tip (readGen [0x3a7cf8e84] 11 138
  [0x74f8e8302042400318e818c09f3a040407e7406f1d037813e3a080807ce80d23a069027c7410100e8015,
  0x348e81681000144f80ba7405d020004d400319d0168740ba06f9d020204a007405d3e3a0c0810c01d01,
  0x301f1d060412e01180c03a080825601a017501f1d08040bb7406f1d031813e740808149000ba7c0663a,
  0x98740cc04f9d02020b2be0349d018c740cc0701f02020b1be0319d018c08002900230180f8101051c04c,
  0x680c0033c01d017ce81403a081031b000cc7405a1d02d01be3a080830ce80c63a063027c7410105f5d01,
  0x400318e81a409f1d04041aa8005d3a0318e81]))) (.fork (.tip (readGen [0x101f3e74e8e86] 14 143
  [0x740c0839e0260180f9d03020c500740603e04e8e82040a600680603a04040ea7c0661d02d01000380005,
  0x680603e])) (.tip (readGen [0x407ce8e84] 16 146
  [0x20f5c00361f0150e80d83a06c04000e3807e05d1d04051b800e00ba3a08083700260180741010174005,
  0x5802f8e82]))))) (.fork (.fork (.fork (.tip (readGen [0x101f02] 7 133
  [0x40016e800663e0330e81b00c002b001a017474101047403402fa01d060402d00d00ba807418100a8005,
  0x200168f80b4])) (.tip (readGen [0xea0407cf8e86] 8 135
  [0x9805f3a0500e82040c1c00331f0198e80b43a066040009400e005f403a0c0824602c0180741010400004, 0x0])))
  (.fork (.tip (readGen [0x3a7cf8e84] 13 142
  [0x2e9f1d06040c700d00c07c080814e023017ce81010259f0168e80b4040006201180be80e81810160006,
  0x1180be747418106c4034])) (.tip (readGen [0x3e74e8e84] 10 138
  [0x80026017ce8101044403402f9d020206f809805d1d04040c400d00ba3a080816001a017474101028000b,
  0x740541d027018006a004c0301d02020d3806805d3e3a0c082f600e017ce8e83020a880b00603a3a0c082,
  0x680603e740c0839cf80b4])))) (.fork (.fork (.tip (readGen [0xe8e82] 17 147
  [0x6805f403a0c083dc0260180f8e83020a7806805d3e3a0c081a000e017474101007c004])) (.tip (readGen
  [0x4074f8e84] 13 142
  [0x7405f3a040414401300ba8074181031dd0174740ba040005801180be7408080a80260180741010100006,
  0x460300e82020cb80]))) (.fork (.tip (readGen [0x3e74e8e84] 16 146
  [0x980603e04040e701100ba3a080819e024017ce81010198003])) (.tip (readGen [0x3e8100e84] 15 144
  [0x40805f01300be8074181016803f02ea01d060505600e00ba8074181015803402f9d0280741020124013,
  0xd00c07474181039407002fa01d06040d201600be8074181032c0580301d1d060406501400be740a01d,
  0x7005f3a3a0c083c601a0174741010786001207409004001dd01400c07c7418106de001e0740f00400131,
  0x3a0c0a3e0028017ce8e83020f84002a1d0198740cc06001ea01200be7408083ce01a0180e8e83020f200,
  0x8405f3a])))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 8 134
  [0x20279d03300be3a080806801d0180f8e83020173e03f1d0198740f00600019800633e02e8100005c00b,
  0xd00be747418102d404c02e9f1d06040aa01300ba3a0808116f80ae7405d1d02d0180014403a02f8e82,
  0xf80cc3a0660274741010574e81b005f1d040410a])) (.tip (readGen [0x407ce8e84] 5 130
  [0x6040f401600ba807418103cc04602f9d02807410201d20016805f1d040402401300ba7c74181008c008,
  0xe80cc02001748005d3a0318100046600174f80c67405d1d02e8200045c04602fa01d]))) (.fork (.tip
  (readGen [0xf8e82] 14 143
  [0x330e8198080019402c0180f813a3a08101900140180e810102a2001b0f80d8740541d03602000164007,
  0xb005f3a0500e82040ee00500603e3a0c08364014017ce8e8302071be])) (.tip (readGen [0x3e74e8e84]
  13 142 [0x68740a806000c700d00c07c080818c023017474101025802802f9d1d060406201300c074741810160009,
  0x340301d02020e5808c05d3e3a0c0836201d0180e8101065c04c02e8e8202066be0331d01])))) (.fork (.fork
  (.tip (readGen [0x4074f8e84] 16 146 [])) (.tip (readGen [0x3e8100e84] 7 134
  [0x2e8e82020ae009805f1d040415800d00be740a01d040812701600c03a080821201a01807410100c8006,
  0xa00c07c7418105c004c]))) (.fork (.tip (readGen [] 17 146
  [0x3a100829e0320180f9d1d08040ec7405a1d02d013e3a08081a1000c1020101f800763e0390100007c006,
  0x6805d3e807420107b807002ea03e])) (.tip (readGen [] 12 140
  [0x60407d00b80c07409f1d040805700e80ba7c74181014c03402f9d1d060403c00d00be7474181005001a,
  0x1c00be8074181030007002f9d1d06040bc01600c07409f1d04080b200a00ba7c7418102980700301f1d,
  0x2e9f1d060414300d00be3a080826a01d0174f8e8302089807405d1d04040fc00580c07c09d1d04080c3,
  0x2e8e82028c41d02800ba3a080831001a017ce8e83020bf807405f1d040416901180ba7c74181054c046,
  0x2a018006bdf0198040035a01a017ce8e83020cb00b00603e04e8e82040ca80c805f403a0c08328740bf,
  0x460301f02020eb805005f3a3a0c08382f8084740661d]))))) (.fork (.fork (.fork (.tip (readGen
  [0xe8e82] 11 139
  [0x2e9f1d060407e7c0693a034810000f9f018c740c6040003a00e80be74080807001d0180f810100dc019,
  0xb005d3e3a0c08148023017c74101026802202e9f1d060409400e80be74080810c01a017ce81010210046,
  0xc6023017c74101050404602f9d0202083008c05f3a040410400a00c07ce818102ec03a02f9d020205c00,
  0x8074181064df018ce80a23a06603000c33e02e9d017408002fa0260174f8e83020b280980603e3a0c082,
  0x7c74101076003a02fa03a06041ac7c0573a02b810006a80460301f02020d200a405f1d040419e00d00be, 0x1d01]))
  (.tip (readGen [0xf8e82] 14 143
  [0x520380180e810102a00580301f3a0604063800483e02a1d015074090080005901300c07ce8181015400b,
  0x1300c07474181073c0640301d1d060418a01600be7474181038e00198740b404000ca00d00c07c08081,
  0x6805f3a0500e82040ee00680601d04041d1]))) (.fork (.tip (readGen [0x101f3e74e8e86] 10 137
  [0x2ea01d06040be800663e02d010002ea00198f80b4740661d033020002dc0340301f0274741020260014,
  0x40811000d00c07474181043c04602fa03a060410200d00be80e8181037c0580301f027474102031004c,
  0x301f3a060416001600be80e8e84020a880500603e747420105000340301d1d060413400d00c07c09d1d,
  0x20d180680603a04f8e82040c8009805d403a0c083180140174fa01d080417b01300c0747418105a004c,
  0x3a03c0e81e00a03e04041a801300c07ce8181069c03a0301d02])) (.tip (readGen [0x101f02] 16 145
  [0x8074181034c05802fa01d060406401300ba8074181018001c02ea01d060405d01300ba8074181012800a,
  0x7e05d1d04051c7800483e0360e81700dd1d04041c7800721d039010004c80640301d1d06040e700d00be,
  0x700ba7c7418107ace81])))) (.fork (.fork (.tip (readGen [0x101f02] 3 129
  [0x980601d04040f001300ba3a08080ee01a017c741010044003])) (.tip (readGen [0xe8e82] 6 133
  [0xee01a0180f810105d403402f8e82020b5806805f3a040415b01300be7408081dc01a017c74101009c006,
  0x1300c07c08082]))) (.tip (readGen [0xea0407cf8e86] 7 133
  [0x3a080823a02c017d00e830207f009805f3a0500e8204045009805f3a040402f740661d033010000a8007,
  0x4002a008005b005802fa01d060411f01300c0])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x3e8100e84] 3 128
  [0x807418103c00340300e8202038006805d1d040406d800663e0330e81980c00022026017ce81010040005,
  0xd00be])) (.tip (readGen [0x3a7cf8e84] 10 138
  [0x1600be80e8181050003402f9d020208800980603e040410f01300be74080814001a017ce8101027c00a,
  0x7c74181073800402e9f1d06041a800a00be747418105ec03402f8e82020b0be0271d0138740a80600151,
  0xa00c0]))) (.fork (.tip (readGen [0x3e74e8e84] 11 138
  [0x40407e01180ba3a08080f4e80cc02f9d020201f3a0330e819809f3a040403a740631d031810000e0019,
  0x7c0631d031813a3a080812801d0180e8101023dd015c740ba04000843a06081747410141f8e81c005d1d,
  0x3a0630200083006805d407c7420102fce81b00603e04040bb7405a010005c3e0318e817409d1d04040a4,
  0x5f4e815005d1d040416501180c07ce8e84020b1808c05f3a3a0c0829001d0180f813a3a081026ee80c6,
  0x60419e01180ba80741810635d018205f3a0405186740641d039013e74080830ce80d83a066027ce8101,
  0x740541d02d0140740808358e80c63a069027ce810106a803a02f9d1d])) (.tip (readGen [0x3a7cf8e84] 9
  136 [0x2f9d1d06040bd00a00ba7c7418102e405802f9d020204f00b005f3a040409701600be74741810068017,
  0x84740c2040110d7c0681d0340100043402802f8e820208080e005f1d04040de01040be747418142f4060,
  0x2e0180059c03402fa03a060413d01040c07c7418144940480301f1d06041257c0619d030c1004439f01,
  0xa00c03a080831e014017ce8e83020c5805005f3a0500e82040b93e02fce817e08022cef80a0740541d,
  0x1002e9f1d06041a601600be3a0808344f80c23a06082008c8be03a1d01e0740c80600191])))) (.fork (.fork
  (.tip (readGen [0xf8e82] 20 151 [])) (.tip (readGen [0xea0407cf8e86] 17 147
  [0x7404e03000a7803805f403a0c0825e026017d01d030206800c80603a04040ce8004e3e0270100012c008,
  0x4c0301f1d06041ee01040c03a080a380024018074101070200168f80d8]))) (.fork (.tip (readGen
  [0x407cf8e84] 18 148
  [0x807410107cc04c0301d1d06041308005a3e0330100034402802fa03a060404d00d00c07ce81810130006,
  0x5005f403a0c083e802c01])) (.tip (readGen [0x407ce8e84] 11 140
  [0x23017ce810106b003a0301f02020c3009805d1d040417c01300c03a08082c60230180741010548005]))))) (.fork
  (.fork (.fork (.tip (readGen [0x407cf8e84] 9 136
  [0x7202c01747410102d80280301f020205600500603a04040ab01600c07c080813c02c0180f8101025c010,
  0x301f027474102057c0280301d1d060415e00d00c07ce818104f6001e0040021602c0180f813a3a08101,
  0x7474102069804102fa03a060519101200be80e818106440580301f1d060417200a00be80e8181059c058,
  0x3f0301f02747410246980380301f02])) (.tip (readGen [0x407ce8e84] 12 140
  [0x701f02020c44002d1f0168080030ee80c63a06302000bf008c0601d04040a300d00be80e81810050008,
  0x2802fa01d06041da01180be3a080833f000b43a05a02000cabe0331d0168740d8]))) (.fork (.tip
  (readGen [0xf8e82] 11 139
  [0x2e8e82020423a0270e813808000fc01a017ce8e830201f006805f3a3a0c0807401d01747410100e0016,
  0x8c05d1d04040b800e80c074080815ef80ba7405d0200052007405f3a04040a2740631d0318100025004c,
  0xc601d017ce8101052004602f9d02020a0808c0603e040413700e80ba3a080820c02c0180f8e830205f80,
  0x54023017ce8101067803a0300e82020c6802c05f3a3a0c0830c01a017ce8e83020be80740603e740c082,
  0x260180e8e83020d6007405f3a3a0c083])) (.tip (readGen [0x101f02] 14 143
  [0x740601d04040d400e80c07474181032004c0300e820205480b005d403a0c080c601d0180741010104009,
  0xe80be3a08083cc01d017474101077e00168e80cc3a06c03000d900380603e04e8e820407180])))) (.fork (.fork
  (.tip (readGen [0xf8e82] 2 127
  [0x2026017ce810101c404c0301f0202037806805d1d040406c01300be74080801e0260180741010038007,
  0xf80b402000ef01300ba3a08081])) (.tip (readGen [0x101f02] 8 135
  [0xd00be3a08082de02c017474101056802802fa01d060410a00d00ba3a080820002601807410100b8006,
  0x4002a1f01e0740d80600171]))) (.fork (.tip (readGen [0x3e74e8e84] 7 134
  [0x5005d3e3a0c082e001a017ce8e830209380b005d1d040410900a00be7408081fc01a01747410100c8006,
  0x4c0301d02020c080])) (.tip (readGen [0xe9f3e8100e86] 18 149
  [0x6805f3a04041ef01300be3a080826000e0180741010134003])))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0xe9f3e8100e86] 15 145 [0x7805f1d04041b901300be74080826201e018074101017c003]))
  (.tip (readGen [0xe8e82] 7 133
  [0x7c066020008f805005d3e3a0c08212e80ba3a05d020007fba02d0e816808001fc026017ce81010374009,
  0x7405d1d02e813e740808304740a802e8e82020b8009805f1d040412c7405d1d02e813e3a080824f000b4]))) (.fork
  (.tip (readGen [0xf8e82] 10 137
  [0xb00a03a040414000d00ba3a0808206026017ce81010285f0198740b404000a0800663e02d0100027c00b,
  0x4e8e82020d43a0270e813809f1d040417b7405f817ce81014545d01287409c04f9d02020a8be03c1d01,
  0xe0180f9d1d08041ce7c05f81747410146a1f014074090])) (.tip (readGen [0x3a7cf8e84] 12 140
  [0x40413500e80c07c74181030c05802f9d028074102030004c0301f3a060407d00d00be80e8181015c00d,
  0x3e01a0174f8e83020cb009805f3a0500e82040ca3a02a00be3a0808310f80c63a06302000a1806805f3a,
  0x3e02d1d0168740a806001da00e80ba7c74181070403402f9d1d06041af01180c03a08083])))) (.fork (.fork
  (.tip (readGen [0xea0407cf8e86] 14 143
  [0x6040c8800483a02a0e81500c000c6014017d01d030202cc00241f012008000aa0260180e81010104009,
  0x1300c03a080838802601807410106f005802fa01d06040e300d00be80e8181032804c02ea01d])) (.tip
  (readGen [0x407ce8e84] 10 138
  [0x4c02f8e82020c9006805f3a040416001300c03a080821e01a0180e810102e8004]))) (.fork (.tip
  (readGen [0xe8e82] 10 137
  [0x3a08082f6e80cc3a05a027c7410105460018cf80ba04000df01300be3a080814201d017474101006c006,
  0x3e02d1d01980a03e04041ce7c05a1d033013a])) (.tip (readGen [0xe8e82] 14 143
  [0x2e9f1d06040ca01600be3a08080b601f8174f8e830282c807005d3e3a0c080b2026017c74101010c00d,
  0x3a0c083b8f80a83a05402000e2805005f3a04040e800a00be7408081c8f80f0740541d0360180038c04c,
  0x9805f3a04041e001300c07c08083be020817d00e83028ee00f005f40]))))) (.fork (.fork (.fork (.tip
  (readGen [0xe8e82] 12 141
  [0x2a023017c74101050c03a0301f0202061806805f3a04040bc01300be3a080814c0230180f810100fc008,
  0x4602f9d02020e0806805f3a040419600d00c07c08083])) (.tip (readGen [0xf8e82] 9 137
  [0x38017474101057c0340301d020209f80e005d1d04040b900400ba3a080816802c017c741010068005]))) (.fork
  (.tip (readGen [0x101f02] 11 139
  [0x8c05f1d04040c501180ba3a0808185000b47c066020005f80980603a3a0c0817601d018074101024c00b,
  0x8005a1d02d010005f003a02ea01d060416301180c03a080826e02301747410104b803a02e8e820208280,
  0x1180c07c09d1d0408186])) (.tip (readGen [0xfa04074e8e86] 17 147
  [0x400331d016808003e201a0180741010184002])))) (.fork (.fork (.tip (readGen [0xf8e82] 12 141
  [0x6805f3a04041da01180c03a08080fe0230180e8101015c003])) (.tip (readGen [0x407ce8e84] 13
  142 [0xd00c07408081b6032017d01d030206380500601d04040a701300c03a08080a801a0180e81010054007,
  0x4c02f8e82020e8009805f3a04041c2]))) (.tip (readGen [0xe8e82] 8 135
  [0xe201d0180f8e83020944002d1f0168e80b43a05a0400091809805d3e3a0c0821401d0180f81010400006,
  0x7405f40740c0830601a0180f813a3a08102]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [] 1 126
  [0x80066010003a80980603e040406901300be3a080800a026017474101000c004])) (.tip (readGen
  [0xe8e82] 10 137
  [0x4f8e82020a880680603a7c74201050004c02f9d0202081c00319f0174080020401d017474101006c008,
  0x1d0198740cc0501f02020e73a0360e81b009f3a04041a83a06c01747410105edd01b0740d8]))) (.fork (.tip
  (readGen [0x3e74e8e84] 3 128
  [0x1300be74080822a01a01747410103c40340301f02020413e0330080002c004])) (.tip (readGen
  [0xfa04074e8e86] 8 135
  [0x68f80b4040018300a00c07ce8181048c02802ea01d060410a00d00be74080820002601807410100cc005,
  0x2001])))) (.fork (.fork (.tip (readGen [0x407cf8e84] 15 144
  [0x1300be80e8181033200198e80b43a06c0300065be02d1d0168740d8060005a01c00c07ce8181015800c,
  0x300e82020e980a005f403a0c0836e02401807410106d804c0301f027474102039600150740a804000d2,
  0x1300c07c7418107a80580301d1d06041e800a00c07c741810774028])) (.tip (readGen [0x3a7cf8e84] 12
  140 [0x7ce810101ec04602fa03a06040577c05d3a02e8100014c03402e9f1d060403c01300ba7c741810050015,
  0x7c7418102f003402fa03a06040b27c0663a0330100029804602f9d020204e00980603e740c080fa02301,
  0x7c05d3a0318e81680c002860230180f8101050804c0301f1d06040c301600be740a01d04080c001600ba,
  0x20cc006805d3e3a0c0832c026017ce81403a0810328e80cc3a05a027c74101062004c02e9f1d060417f,
  0x1f0198e80b404001da00d00ba7c7418107040460300e82]))) (.fork (.tip (readGen [0xe8e82] 11 139
  [0x2f8e8202051008c05d3e3a0c08128023017ce81010211f0168740b4040003e7c05a1d02d010000e8010,
  0x2e9f1d060416500e80c07c74181058c03a02f9d020208300740603e04040c200e80ba7c74181029003a,
  0x6041ac7c05d1d02e810006a803a02f8e82020cf3e02e9d0198740ba06001867c05d1d02e810005f4028,
  0x23017c74101076004602fa03a])) (.tip (readGen [0x3e74e8e84] 13 142
  [0x98740b406000c700700c07c080818c01a017474101025802802f9d1d060406201600c07474181016000a,
  0x301d02020e580680603a04041c200d00ba3a080826c0260180f8101036c06402e8e8202066be0361d01, 0x1c])))))
  (.fork (.fork (.fork (.tip (readGen [0xe9f3e8100e86] 5 131
  [0x807410103d003a02f9d0280741020115d01980400048026017ce8101008c04c0301d027c741020034007,
  0x9805f1d040417401180be3a080823201d01])) (.tip (readGen [0xe8e82] 10 137
  [0x3a0c08189000cc7c066020006080680603e04e8e820405f006805d3e3a0c0813e023017474101006c012,
  0x301f0202091006805d3e3a0c08221000c67c06302000814002e9f0174e80ba3a063040006f809805d3e,
  0x40017801300c07c7418105a200198740cc04f8e82020a880380603e3a0c082a001a017c74101051803a,
  0x80e81810751f01b00603e04041ce01300be8074181064a00198f80e43a06c03747410105edd018c740c6,
  0xd00be]))) (.fork (.tip (readGen [0x3a7cf8e84] 11 138
  [0x7c05d02000514002e8e817409f3a04040948005d1d031813e7408080fce80c63a063027c7410100f800f,
  0xe80ba7c7418104180280301f3a3a100817e01a017501f1d08040bb740631d031813e740808149000c6,
  0x2e8e815c09f1d04041867405a1d02d013e3a08082fae80b43a05a027ce81010594e81980603e0404163,
  0x4002e9d0174740cc06f8e82020d5400319f0174e80ba3a05d04000cf008c05f3a0500e82040c6ba])) (.tip
  (readGen [0xfa04074e8e86] 10 137
  [0x7500e8302062006805d3e3a0c0817c014017d01d030205d00980601d04040ad00a00ba8074181026000f,
  0x545d0168740b40500e82020a0009805d403a0c082200230180f9d030208100680603e740c081be02601,
  0x800663a0330100069c03a02f9d02020d1809805d3e3a0c08318e80b43a06602000b0009805f3a8074201,
  0x3a0360e81b00a03a04041a8])))) (.fork (.fork (.tip (readGen [0x4074f8e84] 18 148
  [0x800663a02d01000130001])) (.tip (readGen [0xe8e82] 11 139
  [0x747410202fc03402e9f1d06040a401180ba7c74181025003402e9f1d060407e7405d1d02e810000f800c,
  0xc33a0318e818c08002fa0260174f8e83020b280680603e3a0c082c601d0180f8101058804c0301f02,
  0xe80c63a05d02000d5008c05f403a0c08326f80ba3a06302]))) (.fork (.tip (readGen [0xe8e82] 15 143
  [0x4f9d0202032ba0310e818809f1d040405f800611d02f813e3a08080b9000c63a05d027c74101012400a,
  0x310e818810001b801f017474101035402802ea03e3a10081a5000ba3a063027c741010331d0138740b4,
  0x7c05a3a02a0e81680e03e04041bd740621d03101407c0808373000bc7c0623a])) (.tip (readGen
  [0xfa04074e8e86] 16 145
  [0x60406600fc0ba8074181419003002ea01d060406401600be740a01d040805d01100ba8074181012000e,
  0x1080ba7c7418146e005002e9f1d06041b801200be740a01d040814e01400ba8074181034c0700301f3a,
  0xb00c003d3000b83a05c02000f2c003c0e81e009f3a04041c78006c3a036010006fa00170740b804001ba,
  0x8005a3a0330e81])))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x3e8100e84] 4 130
  [0x3402e8e820203c809805f3a040402100d00c03a080802601a017ce81010048004])) (.tip (readGen
  [0xe8e82] 11 139
  [0x2051008c05d3e3a0c0812801a0174f8e830203f3e02d0e8168080007cf80b4740631d02e818000e800f,
  0xfa01d0180f8e83020b180740603e040411200d00c07c09d1d04080bf00d00ba7c74181029003402f8e82,
  0x3a06602000d5006805f1d040419e01180be8074181064df015ce80c63a05a03000c33e02e8e817408002,
  0x1180be3a08083b0e80cc]))) (.fork (.tip (readGen [0x3e74e8e84] 11 138
  [0x2e8e820203d3a0304e818209f3a040503e740761d035013e74080807ce80fc3a07e027ce810100e801c,
  0x301f02020493e02d1d0150740b406000867c0543a0270e81680c00108f80fc3a07e02747410101f804c,
  0x7c0641d032013a3a0808148038017ce8e8302051006805f3a3a0c08134f809c3a0420274741010250034,
  0xc03e017501f1d08040bf7c0483a02401407c0808176f80b47405a020005c3e0304e818209d1d04050a4,
  0xe009f3a040417d01c00c07ce8e84020b180b005f3a3a0c08290026017ce8e83020a0be0331d019808002,
  0x69006402f9d1d060419e00a00be7500e84020c9ba03c00be74080830ce80c102f9d02028beba0320e81,
  0x1f0168e80b40501d02020d63a02d0e819809f3a04041aa01300c07ce8181])) (.tip (readGen
  [0x3a7cf8e84] 10 138
  [0x3a0c082f6026017c741010585f01c8e80d83a06603000a8805005f40740c0828001a017ce81010280008,
  0x580301f1d06041ce01c00ba7c7418106a004c0300e82020c900c805f3a])))) (.fork (.fork (.tip
  (readGen [] 9 136
  [0x50e80a83a054040005e80e005f1d040409e7c0609d0304100406a001b0f80c87406c1d0320200006800f,
  0x3a081024a0080174f8e8302087002005d3e3a0c0821a038017474101040401002e8e820206f400361f01,
  0x3c1f012008003160380174f8e83020b3802005f3a3a0c082be0260180e813e3a081027a0140180f813a,
  0xe005f3a3a0c0834c0080174f8e83020c8c0])) (.tip (readGen [0x3a7cf8e84] 11 140
  [0x4602f8e82020d500740603e040416300e80c07c08082a4023017ce81010250004]))) (.fork (.tip
  (readGen [0x407cf8e84] 19 150 [0xa00c03a08083ea0320180f81010138002])) (.tip
  (readGen [0x3e8100e84] 15 144
  [0x7c74101074c04c02f9d1d06041c600a00c07c7418106dc03402fa01d06040cb00d00ba80741810158008,
  0xb005f3a3a0c083e0014017ce8e83020f44002d0e816808003ba02c01]))))) (.fork (.fork (.fork (.tip
  (readGen [0x4074f8e84] 9 136
  [0x74080826601a018074101036802802ea01d06040b401600be740808157000b4740661d02a018000d400b,
  0x6840580301d1d060417200400be740a01d040815e800661d033010004fdd0198740cc040013d00a00be,
  0x14017ce81403a081039a02c018074101])) (.tip (readGen [0x3e8100e84] 16 146
  [0x3c02e8e82020dd006805f1d040413201100c03a08081a601c0180741010190004]))) (.fork (.tip
  (readGen [0x4074f8e84] 12 140
  [0x14c03402f9d02807410200fc03a02ea01d060403c00d00be740a01d040803b01300ba80741810050015,
  0x1300c07ce8181029803a02fa03a06040a500d00be80e818102540280301d1d060407f00e80c07ce8181,
  0x7ce8181050c03a0301f3a060411301300be740a01d04080c301600ba807418102f1f0168740cc04000b2,
  0x56026017500e83020cb00680603a3a0c0832801a017cea01d080418800a00be740a01d040818700e80c0,
  0x2c0180f9d03020ed006805d403a0c0838202c017ce81403a08103])) (.tip (readGen [] 14 144
  [0x580301f02020d900b005d1d04040e300d00be3a0808194008017c741010164004])))) (.fork (.fork (.tip
  (readGen [0x3a7cf8e84] 3 128
  [0x7ce810103c40340301f0202039006805f3a040407001300be740a01d040801100d00ba7c74181002c007,
  0x1a017c741010454e819804001ee02601])) (.tip (readGen [0x101f02] 9 137
  [0x9805f1d040417200d00ba3a08082bc026018074101042c003]))) (.fork (.tip (readGen [0xf8e82] 4
  129 [0x6808001e40260180f813a3a0810106f80cc02000447c0631d0318100008804c02f9d0280741020048006,
  0x23017ce8e830208c400331d01])) (.tip (readGen [0xfa04074e8e86] 18 149
  [0xa00c07408080ce0260180741010130002]))))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x3e74e8e84] 3 128
  [0x260180f8101020a0016804000f001a01747410101c00340301d0202036c002d0080002c005])) (.tip
  (readGen [0xf8e82] 8 135
  [0x1300be740808219000cc7c05a0200085009805d1d04040b37c05d3a031810000d0004]))) (.fork (.tip
  (readGen [0x3e74e8e84] 7 134
  [0x12014017ce810103fc01002f9d020207f009805f3a04040d700d00c074080811401401747410100c000a,
  0xf80a8020018200d00ba3a080827601a017ce8e8302093805005f3a040411f00a00ba3a08082])) (.tip
  (readGen [0x407ce8e84] 14 144
  [0x4c02f8e82020ee006805f3a040418a00d00c0740808190026018074101018c004])))) (.fork (.fork (.tip
  (readGen [0x3a7cf8e84] 16 146
  [0xd801c017ce8101034c02802f9d020203200a00603e040406001200c07c0808094022017ce81010120006,
  0x1600c03a08083])) (.tip (readGen [0xea0407cf8e86] 13 141
  [0x7ce8101016200168e80b4040005401300ba807418101480280301f1d060401d00d00ba8074181005401c,
  0x308e81840a03e04050627c0681d03401407c08080c5000a87c05a1d02d0180017a00108e80a83a04e03,
  0x7d01d0302066806805f40740c0819200e0174fa01d08040c700a00ba807418103180340301d020203e3e,
  0x52a00168e80cc3a05403000a2005005f40740c082700140180f8e830208a006805d403a0c081b602c01,
  0x668e817a0601d040518900d00be740a01d0408180800663e02d1d0198740cc08001548006c3e0360100,
  0xd00be8074181072404c02fa01d06041c300d00be80e8e84020d880500603a3a0c0836001a018074101,
  0x1300c07c74181076c04c0301f1d06041d0]))) (.fork (.tip (readGen [0xf8e82] 14 143
  [0x740a01d04081dc00a00c07474181073c05802e8e8202072400330e81680800194014017ce8101016c005,
  0xa00be])) (.tip (readGen [0xe8e82] 14 143
  [0x2f8e820202d802005d3e3a0c080b20140180f8e830202a806805f1d040404300a00be8074181007800d,
  0x980603e04041ca7c06c1d0360100071405802e8e82020da80500603e04040ea00d00ba7c741810328058,
  0x1d0150740a804001e201600be8074181077005802e8e82020e900]))))) (.fork (.fork (.fork (.tip
  (readGen [0x3a7cf8e84] 7 134
  [0x1201c017ce8101042402802f8e820207f809805f1d04040d701600be74080806401a0180f810100a800b,
  0x20b8002005f1d040415900d00be740808276f80cc3a05a020009380b005f1d040411f00fc0be74080a2,
  0x8017ce8e83])) (.tip (readGen [0x3e8100e84] 11 138
  [0x301d1d06040847c0663a02e8e81740e01d040407e00880c07ce8e840201f005c0603e747420100e801d,
  0x8c05f3a0500e820404d3e0331d0198740cc0700e820204a007405d1d040408f01180c074741810218046,
  0x360e81e009f1d04040bf00e80ba807418102bdf0168e80b40500e8202052006805f3a0500e820405100,
  0x2fa01d060413701180be740808256023017ce8e8302082808c0603a3a0c08208f80c63a0630200062c0,
  0x59404602ea01d060416400e80be7500e84020b1808c05f3a8074201054803a02f9d0280741020520046,
  0x68040031a02f0180f9d1d080418601180c07ce8e84020be808c05f3a3a0c082f2e80a83a054028074101,
  0x1000ba3a05d02747410106b003a0301f3a3a1008355000cc3a06602747410106a6001]))) (.fork (.tip
  (readGen [0x407cf8e84] 15 144
  [0x4072809805f40740c08199000e47c0661d0360180032e001b0740d8040005a01300c07ce8181015800a,
  0x700c07c7418107740280300e82020e980680603a3a0c0838c02c017d00e83020db80980603e04e8e82,
  0x280301d1d06041f0])) (.tip (readGen [0xfa04074e8e86] 12 141
  [0x3a02f9d02020d5808c05f3a0404187010c0ba3a08080fe021818074101015c004])))) (.fork (.fork (.tip
  (readGen [0x101f02] 2 127
  [0x7c05a010003b00680601d040406f00d00ba3a08080d601a017c741010038004])) (.tip (readGen
  [0xf8e82] 13 141
  [0x7c05a3a02d01407408080b00260180f813a3a08100a4026017ce8101010805802f9d0280741020074017,
  0x7c05f817474101431df0140740d804e8e820206380c80603e04e8e82040633e0361d0198740cc0600096,
  0x747410103f402802f9d1d06040e200d00c07c09d1d04080db7c0543a0210e81380c0019af80a802000c9,
  0x6c600168740cc040016a00a00c07ce81810529f0168e80cc3a06c030009c3e0331d0198080026c02601,
  0x6041cb01300be7474181070c03402f9d1d06041bb7c0663a02d0e81500c00366e80d83a078027c74101,
  0x3402f9d02807410207400640301d1d]))) (.fork (.tip (readGen [0x101f3e74e8e86] 16 145
  [0x4080d301c00be80e818101980580301d1d060406000b80c0747418101740460301f027474102012000f,
  0xc00ba807418106e2001c8f809c740721d039020003add018204021cee80c802000e701300c07c09d1d,
  0x3a08103d6f80d87406c0280e8101071c0640301f3a06041be00d00c07ce818106e803e02ea01d06051b8,
  0x320180e813e3a08103d800e0180e813e])) (.tip (readGen [0xfa04074e8e86] 17 147
  [0x200150740a804001c801600be740a01d040814f00a00ba80741810340003])))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [] 9 136
  [0xc5809805d1d040410100d00ba3a08081bc026017c74101027a00198f80cc740661d03302000068005,
  0x1000cc7c05a02])) (.tip (readGen [0x407ce8e84] 6 132
  [0x2fa03a060408901300ba807418101180340300e8202014009805f403a0c0804e026017474101009800f,
  0x1600c07c080823c0260180f8101047003402f9d020208d80680601d04040f600700be80e818103b804c,
  0x6001778006c3e036010005d40340301f02747410205b40340301f027474102055c03402e9f1d0604156,
  0x4002a1f0150740a8]))) (.fork (.tip (readGen [0x407cf8e84] 12 140
  [0x60007d00b80c07ce8181015c0340301d1d060403f00d00c07c09d1d040803c00d00c0747418100ec01e,
  0x5280680603a04040a301180c07c08081380260180e8101026c04c02e8e8202042c003c1f01c8e80b4,
  0x7474181030c0700301f1d06040c001c00c07c09d1d04080bc01300c07ce818102ca00168e80ba3a05d03,
  0x7d01d03020a1808c0603a040414200a00c07c080826a026017d01d0302089807405d1d040410801300c0,
  0x3a0c0832a0380180f8e83020ca005005f40747420106200340301d1d060417e00e80c074080829202c01,
  0x500603e04e8e82040e0802005f403a0c0835e023017d00e83020d680200603e04e8e82040cb00b00603a,
  0x700be80e818107680460300e82020eb80])) (.tip (readGen [0xe8e82] 13 141
  [0x28313a03e0e81f009f1d040406200700c074f8e840202c009805f1d040404201300be80741810074015,
  0x335d0182740c104f9d0202863ba0350e81a809f3a04040c700a00ba7c741810259d0182740c104f8e82,
  0xd00ba7c7418104e003402e9f1d06041367405f9d02fc1004389d0170740b804000e200d00ba7c74181,
  0x74f8e83020d9be02a0e815009d1d04041b101300ba3a080833801a0180f810106680340301f1d060414a,
  0xe80b43a05a02000ef3e02a1d0168740b406001c97c06c3a0270e81680c0038602c01])))) (.fork (.fork (.tip
  (readGen [0xf8e82] 15 145 [0x980601d04041dd00e80c07c080819601d0180f81010168003])) (.tip
  (readGen [0xe8e82] 8 135
  [0x1180be3a080831cf809c7405a02000ae80980603e040415a00d00be74080816a026017c7410102a8006,
  0x8c05f3a04041a0]))) (.fork (.tip (readGen [0x3e74e8e84] 9 136
  [0xb005d1d04040ac00400ba3a080813c008017474101025c04102e9f1d060501a01200ba7c741810068017,
  0x301d020206d002005d3e3a0c0817af80907406c1d036018002e5d017e0402168e80b83a054020005a00,
  0xf0740f8040015f00400be7474181043802802f9d1d060410d01600be740808202008017ce81010378034,
  0x7474181064405802e9f1d060418b01040ba807418145c804802ea01d0604172740609d0304100457dd01,
  0x3e0360e8150080034c014017ce8101068803f02f9d1d060519100800be])) (.tip (readGen
  [0xe9f3e8100e86] 13 141
  [0x16004c02fa01d060405400d00c07409f1d0408052740541d0360100007404c0301d027c74102005401a,
  0x7c05f9d02fc1403a080a0c4f80a0740541d02e01c03a08080c402c017d00e830202f00f805d3e8074201,
  0x280260180e813e3a08101b6026017ce81403a08101920260180e9f1d08040c700d00be740a01d0408096,
  0xb005f403a0c0828802c017ce81403a081027001a017ce81403a081026d000cc7c0663a02d0e819810002,
  0x747418106c004c02f9d02020cd809805f1d040419a8006c1d036013e3a0808312014017d00e83020a500,
  0x6001db00a00ba7c74181072c04c0301f1d06041c900d00c07c74181070c03402e9f1d06041c200a00be,
  0x4002a1d0168740b4]))))) (.fork (.fork (.fork (.tip (readGen [0xfa04074e8e86] 13 141
  [0x820400241d01e0740a00600040800541d02a010000f405802f9d1d060401d00700be80e8181005401c,
  0x8074201018804c02f9d0280741020179d01820601d04050587c07e3a03b0e81e00e01d04040583a05f81,
  0x206380b005f40740c0818c026018074101027403402ea01d060409600f80be7500e8402831003005f3a,
  0x3a0810288026017500e830209c005005d403a0c0826c026017ce8e830208a3e02a1d0198740e40701d02,
  0x28c4c00321d0170740d006f9d02020c4be0330e8198080030001a017ce81403a08102a8032017ce8140,
  0x4001cb8004e1d0270100070805802ea03e3a1008363000b43a05a02000cbc00305d017e740c206f9d02,
  0x3402f9d1d06041db00d00be74741810742001b0740a8])) (.tip (readGen [0x3a7cf8e84] 15 144
  [0x6040d201c00ba7c741810195f0188e80bc3a064030002e3e0330e81980800092026017ce8101011c009,
  0x1600c07c7418106f402002f9d1d06041b700d00c07c0808274018017c7410103700280301f3a]))) (.fork (.tip
  (readGen [0x3e74e8e84] 10 138
  [0x6805f3a040416101600be747418105440340301d1d060414001300c07c08081740260174741010280008,
  0x4c0301f3a06041ce7c05a3a0330e81b00c0035002c0174f8e83020bd80])) (.tip (readGen [0x407ce8e84]
  16 146 [0x8e01a017ce810106e80340300e82020a7003805d1d040413200a00c07c08080cc0260180741010180006,
  0x400361f01b008003])))) (.fork (.fork (.tip (readGen [0xfa04074e8e86] 5 131
  [0x4c02f9d02020ba00980601d04040f900d00ba80741810114003])) (.tip (readGen [0x407ce8e84] 12
  140 [0x60407f01180be740a01d0408057800661d033010000fe00198740cc040003b01300be80e81810050011,
  0x680800186023017500e8302052808c0601d04040a300d00c03a080813601d0180e8101021c04602e9f1d,
  0x62200168e80d83a05a03000c3ba0318e818c08002fc01d017ce810105e80460300e82020a4c00330e81,
  0x4602f8e82020ecc00330e8198080032af80cc740660280f8101]))) (.tip (readGen [0x4074f8e84] 6 132
  [0x74741810559f0168740cc04000fb01300ba807418103b804c02fa03a060404601300c07ce8181009c007,
  0xd00be740a01d040817700d00be740a01d040817500d00c0]))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0xf8e82] 2 127
  [0x4002d008003bc04c0301f020203780980601d040400e00d00ba3a080801201a017ce8101001c005])) (.tip
  (readGen [0x407ce8e84] 12 140
  [0x61e0018cf80ba740631d031820005f80460301d0202084007405f3a040410701300be80741810298008,
  0x3805f403a0c083b5000d83a06c02000d5c002d0e8168080032b000a87c05a1d02d0180]))) (.fork (.tip
  (readGen [0x101f3e74e8e86] 13 141
  [0x1780520301f3a3a10080b00230180e8e830202a4002e9f018ce80ba3a05d04000291d03300800054011,
  0x74741020335d0198740cc0501f0202063c00331f0168080018c00e017d01d1d080406201300c07474181,
  0x5100460301f02747410204e00460301d027c7410204520018cf80ba740631d0318200036c0340301f02,
  0x40ed808c05d3e807420106c5f0168e80cc3a06c0380e810106240340301d1d060414a01180c07474181,
  0x740603a04f8e82])) (.tip (readGen [0xfa04074e8e86] 11 139
  [0x8001a900d00ba7c7418105f003a02f9d028074102058c03a02ea01d060409400e80ba807418101f8006,
  0x1d0174740ba04001ac800663e02d1d0198740cc])))) (.fork (.fork (.tip (readGen [0xf8e82] 6 133
  [0x1a018074101055804c0301d020207d809805d1d04040ee00d00c07c080808c01a017ce8101009c005])) (.tip
  (readGen [0x3a7cf8e84] 10 136
  [0x7ce8101027dd015005f3a040409800e80ba7c7418102440340301f3a060408001300be7474181006c01d,
  0x82e80f002f9d02020583e0331d0198740d806000a174060817ce81014281d019005f3a04040a07404801,
  0x3a05d027c741010409d01387409c04f8e820206fba02d0e819809f3a04040c4740541d02a013e3a08081,
  0x2a1d01500a03e0404134740661d033010004a9d0198740cc04f8e8202088ba02400be740808220e80ba,
  0x7e01e84008a8be7408c3e3a0843a3a09003000a8c00331d0198080028ce80f03a06c027d01d03020a03e,
  0x3a048017ce8e83020bdba0330e819809f1d0404178740481d024013e3a08082c2f9d027cf8e827ee8e82,
  0x210e81580a03e3a0c0839c740bd02e9f1d06051a87c05a3a02d01403a0808320740bd02f9d1d060517b,
  0x3a05f8180f8e83028e73a]))) (.fork (.tip (readGen [0x3e8100e84] 12 140
  [0x80007f01300be807418101f403402ea01d060405700e80be740a01d040805300e80c0747418100f0015,
  0x6040bc01300ba807418102c804c02f9d028074102029803a02fa01d06040958005d3e0319d0174740ae,
  0x2ea01d060416600e80be740a01d040814300e80be740a01d0408113740541d0360100030004c0301d1d,
  0x7408083300260180e8e83020cb00500603e7474201062003402f9d1d060418700e80be747418105f804c,
  0x2c017ce81403a08103b401d017ce810107640340301d1d06041c101180be])) (.tip (readGen [0xe8e82]
  15 145 [0x680603e04041c600a00ba3a080836e026017c741010330003]))))) (.fork (.fork (.fork (.tip
  (readGen [] 6 132
  [0x360e81b008002ae01a017474101047003402f8e8202016006805d3e3a0c080520260180f81010098006,
  0x7c05401000b6be])) (.tip (readGen [0x407ce8e84] 10 138
  [0xa001401807410104d00460301f020208100740603e04040df01300c07c080818201a01747410102f800b,
  0x2d0e8168100039c0260180f813a3a08102f602601807410105a004c02fa01d060415100a00c03a08082,
  0xd00be7408083a9000cc7c0663a]))) (.fork (.tip (readGen [0x407cf8e84] 13 142
  [0x980603e040409601600be80e818101880340301f3a060405801300c07408080a801a0174741010054009,
  0x280300e82020d800500603a3a0c0831201a0180e810105100280301d020205380])) (.tip (readGen
  [0xfa04074e8e86] 13 141
  [0x1300be80e8181014a0017e740bf04010408005c3a0360e81400c00081000a87405a1d027018000f401d,
  0x2f9d0280741020179d0182740c10500e820282c3a0380e81c00a01d040405800d00be740a01d0408054,
  0x50e80903a0540380e8101031c04c02ea01d060409600fc0be7500e8402831004005f3a80742010188058,
  0x8074102051005802ea01d060413800a00c07ce8181038803402fa03a06040db00a00ba80741810335f01,
  0x6041b000d00ba3a080833601a017ce8101066a00168740b40400197740661d0330100060005802f9d02,
  0x930009c3a04e02000e100680603e740c0837601a017500e83020d980e005d407c7420106c405802e9f1d,
  0x6805f3a3a0c083a0e80d83a06c02000e580680603e740c083])))) (.fork (.fork (.tip (readGen
  [0x3e74e8e84] 16 146 [0x980603a04041be01100ba3a08081a6024017ce81010198003])) (.tip
  (readGen [0xf8e82] 12 141
  [0xcc01e817ce8101050c0340300e8202060007405d1d04040bc00e80c07c08080fa021817ce8101014c007,
  0x8c05d1d040419601180c07408082]))) (.fork (.tip (readGen [0x3e74e8e84] 16 146
  [0x680603a04041e900a00c07c08081ce02c0174741010190003])) (.tip (readGen [0xfa04074e8e86] 17
  147 [0x740c0825e01a017d01d030207600b005d403a0c081a000e018074101018406402f9d028074102012c00b,
  0x39018007c401c02e8e82020f6c00361d01b00800390020817ce8101470004802f9d02020e000380603e,
  0x20018204023e3000c87c0723a])))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x101f3e74e8e86] 14 143
  [0x1600c07ce81810629f01b0740a804000c801600c07474181018c0280301f0274741020164004])) (.tip
  (readGen [0xe8e82] 4 129
  [0x3a063020008c00980603e040411600d00ba7c7418103c804602e9f1d060402201300be80741810048006,
  0x1d019804002e6e80c6]))) (.fork (.tip (readGen [0x407cf8e84] 13 142
  [0x3a0c0831202c0180f813a3a081018e014017d01d030203100980603e740c080b001a0174741010054005,
  0xb00603a])) (.tip (readGen [0x407ce8e84] 13 142
  [0xb0f80d8040018901300be80e8181031c0340300e8202053803805f403a0c080c40230180e81010054009,
  0x8c05f1d04041db01180c07c09d1d04081b101300ba3a0808360023017ce8101065e001])))) (.fork (.fork (.tip
  (readGen [0xea0407cf8e86] 15 145 [0x26017ce81010158001])) (.tip (readGen
  [0x4074f8e84] 15 144
  [0x7ce8181033005802ea01d060406500e00c07ce8181017c03402fa03a060405a800783a03c0100015800d,
  0x4081b78005a3a02d010005340280301d1d060413101300ba8074181039402802fa03a06040d201300c0,
  0x1c00be740a01d04081f001300c0747418107a80580301d1d06041dd01400c07409f1d]))) (.fork (.tip
  (readGen [] 16 144
  [0x2f8e8202067c00240e81e009d1d0404066740541d02a013e3a08080c9000cc3a05a027c74101012000b,
  0x80f810144c9f0170e80b80501f0202099400361f01507409006000d68006c3a036013e3a08081a6740f0,
  0xf80c10301f027474102471df0190740a80501f027474102071c02802fa03a3a1008374f80bf7405f82])) (.tip
  (readGen [0x3e8100e84] 12 140
  [0x3a0c080ae01d017ce81403a08100a60290180e8e830201e007405d1d040403901600c07474181005001d,
  0x9805f3a0500e820405300740601d040409c800633a02a0e815c0c000fe014017d00e830203e807405d40,
  0x740a01d040811300e80ba3a080820f000a83a06c020006000380603a3a0c0817801a017500e830205900,
  0x20c3807405f3a3a0c082fc01a017500e83020b3005c05f3a0500e82040a180b00601d040413500e80be,
  0x2f9d02020cc00c80603a3a0c0832d000a8740661d027018006500640301f3a3a1008310008017ce8e83,
  0x2f9d02020ec807405f1d04041d701600c0747418107040700301f1d06041af00e80c07c7418106b4046,
  0x5802f9d028074102076803a]))))) (.fork (.fork (.fork (.tip (readGen [0x4074f8e84] 10 138
  [0x580300e82020c2805005f3a04041507406c1d03601000500003])) (.tip (readGen [0xf8e82] 13 141
  [0x8cf80cc3a066020004b3a0360e815009f3a0404062740540180e8101016004c02f9d028074102007400f,
  0xb6f80b47404e1d02a01800335f0174740ba04000c97c04e1d033013a3a080818e02c0180f813a3a08101,
  0x6201a0180f9d03020a54002e9f018ce80c63a063040009b009805f3a3a0c081c401d0180f813a3a08101,
  0x3a02f9d02807410207400580301d1d06041cb7405d1d034813e3a08083]))) (.fork (.tip (readGen
  [0x3e74e8e84] 9 136
  [0x9805d3e3a0c0817a01a0180f810102d803402e8e820204f006805d1d040409700700ba7c741810068010,
  0x3c0e81c80c002be01a0180e8e830209e806805f3a3a0c0821c026017ce8101040402802f9d020206f00,
  0x4041a201300be7474181064404c02e9f1d060418b00d00ba807418105c803402f9d1d06041677c0663a,
  0x1f0198e809c3a04803000d3006805f3a])) (.tip (readGen [] 15 144
  [0x7474181039803a02e9f1d06040cc00d00be7474181019404402e9f1d060405f00f80ba7c741810170009,
  0x1a0180f813a3a081037a0220180f813a3a081037201e0180f810106d803402fa01d060413101300be])))) (.fork
  (.fork (.tip (readGen [] 2 128 [0x9805f1d04040ef01300c07c08080ec01a0174741010028003]))
  (.tip (readGen [0x407ce8e84] 7 134
  [0x4c02f9d02020c080980601d040416c00d00ba3a08082b00140180f810103f8004]))) (.fork (.tip
  (readGen [0x3a7cf8e84] 6 132
  [0x9805f1d040411c01300c07c08081ec01a0174f8e8302077009805f3a040402b740661d033010000a400c,
  0x33010005ac03402e9f1d060415b00700be7474181055c03402f9d028074102055805802f8e820208f00,
  0x1300c07c7418105d404c02f9d1d060416d7c05a1d])) (.tip (readGen [0x101f02] 20 151 [])))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x101f3e74e8e86] 6 133
  [0x680603a040417501300c07c08081dc0260174741010118003])) (.tip (readGen [0x3a7cf8e84] 10 138
  [0xa00be747418105ec04c0301f02020a8009805f3a040411000d00c07c080821e026017ce8101027c006,
  0x680601d0404192]))) (.fork (.tip (readGen [0x407ce8e84] 11 138
  [0x80e8101024804c02f9d0202047809805f40740c081080080174fa01d080407e800661d033010000dc021,
  0x4080b101900be8074181028803402fa01d060409a00a00ba7d00e840204a009805d403a0c0812601a01,
  0x800721d03301000416001500400185000e47c07202747410102fc04c02fa03a06040b800d00be740a01d,
  0x20a3806805d403a0c0826f000a87c0543a0330e8168100025c01a017c7410104ac03402fa03a0604106,
  0x7c04e3a0330e81b00e01d0404163800663a0360e81680c002c4f80b43a05a02807410105480340300e82,
  0x5f600150740a804e8e82020be400331f016808002f20080174fa01d080416500d00be740a01d0408164,
  0x2fa01d060419e800541d02a013e3a0808326f8090740661d02d01c07c080830ce80cc3a0660280f8101,
  0x5802fa01d06041d88006c3a036013e740808358f80a83a0540280f810106a804c])) (.tip (readGen
  [0x3e8100e84] 12 140
  [0x2f003402f9d028074102029802e02fa01d060407d01180be740a01d040805300d00c07474181005000d,
  0x10023017ce8e83020bf009805d403a0c082cc023017474101041e001387409c04000c000d00c07474181,
  0x6805f3a0500e82040ed008c0603a3a0c08382023017ce8101067c04c0301f3a3a10083])))) (.fork (.fork (.tip
  (readGen [0x3a7cf8e84] 19 150 [0x1a017ce81010138001])) (.tip (readGen [0x4074f8e84]
  16 146 [0x2c01807410106f80480300e82020dd007005f3a040414e01400c07408080c801c017ce81010128005])))
  (.fork (.tip (readGen [0xf8e82] 14 143
  [0x38004c0301f0274741020321d0168740b4040005901300c07ce8181015403402f9d0280741020078009,
  0x7ce81403a08103b80260180e8e83020e7be02e8e818c080029801d0180e8101052c0340301f027474102, 0x2601]))
  (.tip (readGen [0x407ce8e84] 10 138
  [0x2f9d02020b000b00601d040415000d00be740a01d040814001300c03a080821e01a0180e810102e8008,
  0x1000cc7c05a3a0330e8198100039c026017c7410106480340301f02747410205ec034]))))) (.fork (.fork (.fork
  (.tip (readGen [0xf8e82] 8 135
  [0xa00ba3a080816a02c01747410102cdd0150740a8040003400d00c074080806201a0180f810100b800c,
  0x60417101300c03a08082de014017ce8e83020ae809805f3a040412d3a0480100085009805d1d04040d9,
  0xd00c07474181060c0580301f1d])) (.tip (readGen [0x3a7cf8e84] 9 136
  [0x5005f3a04040ac01600be74080813c02c017ce8101025c03f02f9d1d060501a00e00be74741810068014,
  0x301f0202099be02a0e81b0080021a020817ce8e830285e809005f3a3a0c0817a02c0174f8e830205c80,
  0x807410205c9f0150e80a8040016701600ba7c74181057c0280301f1d060415e00d00be80e818104f4028,
  0x28d3007005d3e3a0c0834cf80c17406082008c8be0321d01900800322014018074101063c01002f9d02,
  0x1f8174f8e83]))) (.fork (.tip (readGen [0x4074f8e84] 11 138
  [0x980a03a040409400e80ba80741810211f0198e80c63a0690380e810101f803a02f9d02807410200dc01a,
  0x7d00e840205d809805d403a0c08171000ba7c0630200058c002e9f018ce80ba3a05d0400057be0330e81,
  0x6805f3a0500e8204082805c05d403a0c08208026017ce81403a08101840380180e9f1d08040bf01f00ba,
  0x1480be740a01d04081627405d1d02e813e7408082a4023017ce81403a081025c023017500e830208300,
  0xe80be740a01d04081797406c1d03601407408082cb000ba3a05d02000b24002d0e816809f3a0404163,
  0x58e809c3a04e02807410106a403a02f9d02807410206900520301f3a3a1008326026017cea01d080417d,
  0x4c0301d1d06041d5740631d03181403a08083])) (.tip (readGen [] 13 142
  [0x2f8e8202064809805f3a3a0c0818e01a017c74101025804102e9f1d060506201800ba7c74181018800d,
  0x5c026017c7410105a805802f8e820209c006805f1d040413600fc0ba3a080a1c401c0174741010388058,
  0x3402e8e82020ef3e02a1d0198740cc06001b100a00c07c08083])))) (.fork (.fork (.tip (readGen
  [0xfa04074e8e86] 4 129
  [0x26017ce8101045803402ea01d06040f23a066010003c80680601d040407300d00be74741810084005])) (.tip
  (readGen [] 7 134
  [0xdc02c017474101056402802f8e8202084806805d1d04040ff00d00be3a080806001a017c7410100b4008,
  0xd00be74741810609f01e0740f0040017000d00c07c08082]))) (.fork (.tip (readGen [0x3e74e8e84] 6
  132 [0x740808239000cc7c05a3a02a018003b9f0198e80cc040008900d00c074080811001a01747410100ac009,
  0x2c0180f9d03020ba806805d3e3a0c082da01a0174f8e83020ab80b005f3a040411e01300be])) (.tip
  (readGen [0x3e8100e84] 18 148
  [0x4001ef00d00be807418103440280301d1d060406700700be740a01d040804d01300ba80741810130007,
  0xb00603e3a0c083e8014017c7410107cdd0168740cc])))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0xe9f3e8100e86] 14 143
  [0x6808003b8023017ce81403a0810298026017c7410103a803402fa01d0604055800663a02d01000078005,
  0x4002d0e81])) (.tip (readGen [0x407ce8e84] 8 134
  [0x6a014017d01d030205980b005d3e807420100d002802f9d02807410200cc04c02f9d02807410200c4011,
  0x8074201042a001b0e80cc3a05a0300080006805f40740c081b3000b47405a020006c00b005f40740c081,
  0x6805f403a0c0825af80b43a05a02807410104a200198740cc040012401040ba7d00e8402885009005d3e,
  0x7ce8101060df01b0e80d80501f02020aec00361f0150e80d83a06c04000ad009805f3a0500e820409e00,
  0x1000cc7406602]))) (.fork (.tip (readGen [0x4074f8e84] 14 142
  [0x4f9d0202031ba02fce817e0a03a04050597405c1d02e01407408080b3000d83a06c027ce81010154010,
  0x7cea01d08040e37405a1d02d01407408081940260174fa01d08040c88006c3a036010002a200150740a8,
  0x40e2009805f3a0500e82040de00980603a3a0c08368e80f00300e82020c5400331d016808002aa02c01,
  0x680603a3a0c083a2e80c10300e82028e7be0361d0190740f00700e82020e7809805f3a0500e82])) (.tip
  (readGen [0x101f02] 15 143
  [0x7d01d1d080406500e00ba7d00e840202fbe0361d0168740cc0700e820202d002005f3a80742010158017,
  0x4c5f0150e80903a06c038074101034801c02e9f403a1008198f80d8740541d03601c03a080819601401,
  0x7af80e03a0700280f810106de00170e80c83a05803000db006805d403a0c08275000a83a054027c74101,
  0x7406081008e9c002a1d0190740f006001d3800663e0330e81b00dd1d04041c6800541d02a013a3a08083,
  0x2e013a3a08083d1000b83a05c027474101078c04c02f9d1d06041e1800543a03c0e81b00df1d04041dd,
  0x3a080a3e1000d87c0441d02801ba3a08083e1000b43a05a027c7410107a8e817e05d1d04051e8800541d,
  0x7c05f9d02fc13a])))) (.fork (.fork (.tip (readGen [0xea0407cf8e86] 17 147
  [0x2f9d028074102072200120f80a8740541d0240200053c01002ea01d06040ec01600be80e81810340005,
  0x1c00c07c7418107b8028])) (.tip (readGen [0xe8e82] 9 137
  [0x26017c74101064403402f9d02020af80680603e040415e01300be3a080821c01a017ce810102e4005]))) (.fork
  (.tip (readGen [0x3e74e8e84] 8 134
  [0x68f80b43a06603747410100d00460301f02747410200b803f02e9f1d060501900e00ba7c74181006400c,
  0x8005a3e0331d0198740cc08000b5800661d033010002cc03402f9d1d06040aa01480ba7c741810146001,
  0x1000b43a05a027ce8101057404c02f9d1d060410c7c054017474101042a0018ce80ba04000d9])) (.tip
  (readGen [0x3e8100e84] 16 146 [0x14017c7410106e0001]))))) (.fork (.fork (.fork (.tip
  (readGen [0xfa04074e8e86] 14 143
  [0x6040ca01300be80e8181032002802f9d028074102018c03f02ea01d060505900e00ba8074181016400c,
  0x4041c401300be74080837802601747410106d1d01b0740d8040018a01600c07ce8181038c03402ea01d,
  0xd00ba3a08083a3000f07407802000e7809805f3a])) (.tip (readGen [0x4074f8e84] 10 138
  [0xa00be7408082d003801807410105800280301f3a060415100a00c07408081880140180e8101027c009,
  0xa00c03a08083a8008017500e83020d400200601d04041a701c00c07409f1d040817b]))) (.fork (.tip
  (readGen [] 10 138
  [0x401d017474101037c04c02f8e8202062009805d1d04040c101300c07c080817c026017c74101027c00b,
  0x2f9d1d06041a8740661d033010005ec07002e9f1d060415100a00c07409f1d040814001180ba3a08082,
  0x580301f0274741020738070])) (.tip (readGen [0x407ce8e84] 16 146
  [0x1a017ce810106f803402e8e820209900700603e040406600f00c03a08080c001e0180741010128005])))) (.fork
  (.fork (.tip (readGen [0x407cf8e84] 13 142
  [0x680603a040414a00d00c07c080819a0260180f813a3a081018e01a0174741010318004])) (.tip (readGen
  [0xe8e82] 12 141
  [0x820230180f810105f802e0301f0202061806805f1d04040a601180be3a08080a601a017ce81010050006,
  0x1180be7408083]))) (.tip (readGen [0x3e74e8e84] 14 142
  [0x8609d1d04050598006c3e0340e81e00dd1d040405901600c07ce8e840202a80b005f3a8074201007801b,
  0xb0740d804e8e820206500b00603e04e8e8204054807e05f3a3a0c0a0b601c017ce8e830202dbe0308e81,
  0xe004001c8e80d83a06c027ce8101038df0150e80a83a0480380f8101038004c0301f0274741020352001,
  0x80e8e83020aac00330e81c809d1d040414c00d00be747418104e600150f80d87406c1d036020003a1d01,
  0x2401c074080839ee80a83a054027ce8101071402802e9f1d06041b5740721d039014074080831401401,
  0xe00be7500e84020ee007e05d3e3a0c0a3a401c0174f8e83020e93a02fc0c074080a39ef80d87405c1d,
  0x1d01b0740d804f9d02020f1400331d016808003c001f817cea01d08051dc])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0xe8e82] 2 127
  [0x1300c07c08080d7000cc020000a01300be740808012026017c74101001c004])) (.tip (readGen
  [0x3e74e8e84] 11 138
  [0x3a0660174741010290e816805d1d04040947c05a1d033013a3a08080fce80c63a063027ce810100f800f,
  0x8041637c05d1d02e8100041a00174f80c6040010400a00ba80f8e840205fba02d0e81680a03e04040bb,
  0x3a0c0831ae80b43a05a027ce81010619d0168740b404f9d02020be9d02a00ba3a08082ca0230180f9d1d,
  0x7c0633a02e814074080835801d017ce8e83020cf008c05d40]))) (.fork (.tip (readGen
  [0x101f3e74e8e86] 5 131 [0xe80c074080822e02601747410103cc0460301f0202076c002d00800034004]))
  (.tip (readGen [0xfa04074e8e86] 9 137
  [0x5802f9d02020e6805005f3a040415e00d00c03a080827e02c01807410100d4004])))) (.fork (.fork (.tip
  (readGen [0x3a7cf8e84] 15 144
  [0x409880200603e740c081a5000cc7405a1d03601800332001a0740d0040005f7c0663a0330100012400e,
  0x2f9d02807410207740280301f1d06041bd01200c07c7418106e40340301f020209d002005f3a0500e82,
  0x3a0c083e001a017ce81403a08103d40140180f8e83020f400900601d04041e701300ba7c741810790058,
  0x200603e])) (.tip (readGen [0x3a7cf8e84] 13 142
  [0x6805f3a04040cd00700ba7c74181031c05802f9d020204b3a02a0e815008000c4026018074101007400a,
  0x1a018074101074004c02f9d1d06041b100d00c07c080829401a0180f8101051004c02f9d020209b00]))) (.fork
  (.tip (readGen [0x407ce8e84] 13 142
  [0xd00be74080839601a018074101052804c02fa03a06040c700d00c074080818c026017c741010074005])) (.tip
  (readGen [0xe8e82] 14 143
  [0x301f02020e23a02a0e815008001c602c017c74101016c03402e9f1d060405900d00c07c741810154009,
  0x1300be8074181077005802e8e82020e9009805f40740c0839ef80d8740661d0330180071404c]))))) (.fork (.fork
  (.fork (.tip (readGen [0x3e8100e84] 6 132
  [0x7474101046c03402ea01d06040fb00e80c03a0808056023017ce81403a081004e01d017c741010098006,
  0x3a02e8e818c08002ac02301])) (.tip (readGen [0xe8e82] 9 137
  [0x1a0180f810107340340301f02020c200b00603e040415e01300be3a080821a026017ce810102d0005]))) (.fork
  (.tip (readGen [0xea0407cf8e86] 13 141
  [0x7406c1d02e01c07c08080c5000b47405a027ce8101016200168e80b4040005401600ba80741810054011,
  0x6040db00a00ba7d00e8402063ba0360e8150080014e026017d01d030204b1d02fc0c07c080a0c4f8090,
  0x7ce81403a081032ef80f03a0780280741010625f0168740b4040014401300be80e818104d804c02ea01d,
  0x1300c07c74181076c0340301f1d06041d001300be80e8e84020d880b00603a3a0c0836002601])) (.tip
  (readGen [0x407ce8e84] 11 138
  [0x80407e7c0541d02a01407c080807cf80a83a0540280f810100ea00168f80b4740661d02d020000dc025,
  0x1600be8074181026802802ea01d060409901900ba7d00e840204a009805d403a0c0812602c0174fa01d,
  0x205d809805f3a0500e8204058809805f3a0500e8204057809805d3e8074201029002802fa01d06040a2,
  0x361f0168740cc06000c2800663e027013a3a080817ee80c13a0608280e810142edd01f0740f80501d02,
  0x3a05a0300097400331d01980800225000b4740720200082809805f40740c0820801a0174f8e8302062c0,
  0x740781d02701c03a08082c7000fc740661d03c01800589f0138e80b43a054038074101054a00198e80a8,
  0x7c08082fb000a83a05402747410105f200168f80cc7405a1d02d020005e401002e9f403a10082caf809c,
  0x2e9f1d060418d7c0609d03041407c080a30cf80ec7404e1d03201c07c080830cf80b47405a1d02a01c0,
  0x501f02020d5400361d01b009f3a04041a98005a3e0331d0168740b408001a401600be8074181067804c,
  0x700be80741810762001b0e80cc3a066037ce810106b1f0168740b4])))) (.fork (.fork (.tip (readGen
  [0xea0407cf8e86] 15 145 [0x500601d04041f000e80c074080819601d0180e81010168003])) (.tip
  (readGen [0xea0407cf8e86] 12 141
  [0x1300c07c08083b401a01807410106ac03402fa01d060418801300c03a080830e01d017ce8101015c005]))) (.fork
  (.tip (readGen [0xe8e82] 15 145 [0x680603e04041e801180be7408081ca023017c741010330003]))
  (.tip (readGen [0x407ce8e84] 16 146
  [0x7c06c1d02e0180071c01c0301d020207580c80603a04040e700d00c03a08080c000e0180741010174009,
  0x3805f1d04041ec00700be3a08083d601a017ce81010794e817e040238f00090])))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0xf8e82] 5 131
  [0x680603a04040f97c05a1d0330100011403402f9d028074102009004c0301f0274741020034004])) (.tip
  (readGen [0x3a7cf8e84] 13 142
  [0x5005f3a04040967c06c1d036010001880340301f020202f006805f40740c080b0008018074101007400d,
  0x9401a017ce810104e003402f9d020209b00680601d040411401c00be74080819a02c0174f8e830206380,
  0x26018074101074002802f9d1d06041b101c00c07c08082]))) (.fork (.tip (readGen [0x407cf8e84] 12
  140 [0x40007d01180c07ce8181015c03a02fa03a060405301180c0747418100fc04c0301f0274741020050010,
  0x208400c80603e3a0c08181000c6740630200052808c0603a04040a37c05d3a02e81000256001a4f80d2,
  0x820140180e8e83020d5809805f40747420106200340301d1d060417e00d00c07ce8181059803a02e8e82,
  0xb005f40740c083b401d0180f813a3a08103])) (.tip (readGen [0xe9f3e8100e86] 12 141
  [0xd00be74080832800e0180f8e83020c4009805f1d040418701300c03a080814c023017ce810101fc006,
  0x6805f1d0404195])))) (.fork (.fork (.tip (readGen [0x3a7cf8e84] 13 142
  [0x700be74080819a00e0174f8e830206380b005f3a040409600d00c07c08080a80320180741010074009,
  0x680601d04041d001300be747418106c401c0301f02020a5009805f3a0404136])) (.tip (readGen
  [0x3a7cf8e84] 13 142
  [0x2f9d0202064803805d3e3a0c0818ef80a874054020003100680603e040405e00d00be80e8181016000d,
  0x6601a0180f810105500580301f02020a5006805f3a040413801600be3a08081c402c017ce81010334034,
  0x4c02f8e82020e1809805f1d04041bb01300be7408083]))) (.fork (.tip (readGen [0xf8e82] 17 147
  [0x500603e740c0829ef80d87406c020006800c80603a040406101040be3a080a03e024017c74101007c006,
  0xb005f3a0500e82040f700])) (.tip (readGen [0x101f02] 16 145
  [0x7ce8e83020f4c002a0e815009d1d04041c7800543e0361d01b0740a808001b800e80ba80741810174004,
  0x1d01]))))) (.fork (.fork (.fork (.tip (readGen [0x4074f8e84] 9 136
  [0x9f80b00603e740c0821a02c017d01d030208580b005d403a0c08169000d87c0661d033018000d4007,
  0x5005f3a0500e82040c200b00603a3a0c082e5000b47c05a02])) (.tip (readGen [0xea0407cf8e86] 10
  137 [0x80e8e830205f00c805d403a0c0817402c017500e830205b806805f3a04040ad00d00be80e8181027c014,
  0x740c08221000a83a0480200087806805f403a0c08204023017d00e830206f803805f403a0c0818202c01,
  0x2f9d0280741020581f01387409c0501f02020a8be02d0e819808002a1000cc7c05a020009a006805f40,
  0x500e82040d380740601d04041a301300c07c7418106480280301f1d060419001300c074741810630064,
  0x1f01387409c0500e82020e7006805f3a]))) (.fork (.tip (readGen [0x3e74e8e84] 9 136
  [0x807418105c9d0168740b4040015f7c0663a02d010002e600168e80cc04000b400700ba7c741810068006,
  0x4c02f9d1d060419100d00ba])) (.tip (readGen [0xf8e82] 14 143
  [0x2a402802f9d020202dbe03c1d01b0740d8060005901300c07ce8181015405802f9d0280741020078010,
  0x20aaba0360080053005802e8e820207200500603e04e8e82040703a0330e816808001940260180f8101,
  0x4041d200d00c07474181073c05802f8e82020da80980601d04041b401300c0747418106280340301d02,
  0x6805f3a0500e82040ee005005f1d])))) (.fork (.fork (.tip (readGen [0x4074f8e84] 5 130
  [0xe8e80ba3a05d0280e810101140340301f3a3a100804801a0180e8e8302011806805d3e8074201003400b,
  0x45ce819804001f20230180f9d030207a009805f40740c081e6023017500e8302076be0318e817408000,
  0x3a02f9d028074102046403a02f9d028074102])) (.tip (readGen [0xe8e82] 5 131
  [0x3a05a02000bb00680603e040417400d00ba7c7418103e805802e9f1d060404501600be80741810090005,
  0xe80b4]))) (.fork (.tip (readGen [0x407cf8e84] 6 132
  [0x1180c07408081ed000cc020004601180c07c08080560230180741010098004])) (.tip (readGen
  [0x101f02] 19 149 [0x1d0198740b404001f501300be80741810138002]))))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x3e74e8e84] 4 130
  [0x3402f9d02020b980980603e040408301300ba3a08080880260180f81010030004])) (.tip (readGen
  [0x407cf8e84] 10 138
  [0xd00be807418105ec0340301f020208800980603a040410f00d00ba3a080817401a0180f8101027c005]))) (.fork
  (.tip (readGen [0xe8e82] 9 135
  [0x720260174f8e830204f006805f3a0404090800663e02d0100023200168f80e43a06c037474101006800e,
  0x2086c00330e81980800202f80cc3a066020006f4002d1f019809d1d04040bd8006c3a02a013e7408081,
  0x20c5c00360e815009f1d040416700d00be3a080828b000903a078027c74101043a00120740f004f8e82,
  0x10009c3a072027c74101064600198f80b404e8e82])) (.tip (readGen [] 10 138
  [0x74f8e83020a880980603a04f8e82040a0007405d1d040410201180ba3a08081be01a017c74101027c008,
  0x340301f027474102073802802f9d1d06041a801300c07c080831801401])))) (.fork (.fork (.tip
  (readGen [0xea0407cf8e86] 18 149 [0xa00c07c080809a01a017ce81010130002])) (.tip
  (readGen [0x4074f8e84] 15 144
  [0x2d010005340280301d1d060413101600be80e8181034805802ea01d060406501200c07ce8181017c007,
  0x1600be740a01d04081bd01200be740a01d04081b97c0661d]))) (.fork (.tip (readGen [0x407cf8e84]
  16 146 [0x1f81807410146e00200300e82020dc00b005d1d04040e701600c07c08080c801a0180e81010174005]))
  (.tip (readGen [0xfa04074e8e86] 14 143
  [0x7ce810103a803402fa03a06040e001300be80e8181032003402ea01d060405900d00be74741810078008,
  0x800663a0330100073c04602ea01d060414c00e80c03a080829602601]))))) (.fork (.fork (.fork (.tip
  (readGen [0xf8e82] 7 133
  [0x7ce8e830207f00680603a3a0c08115000b47c05a020001900680603a040402f7c0661d033010000b400b,
  0x5b80340301f1d06041588005a3a02d013e74080824e014017ce8e830208fc00361f01b0080021201401,
  0x4002a0e815009f1d040417001300c07c74181])) (.tip (readGen [0xe9f3e8100e86] 12 139
  [0xa405f3a807420101f404602f9d02807410201edf0174e80ba0500e820202980980603a7c742010050017,
  0x7c0663a03301403a080814c01d017d00e8302051807405f3a8074201025600174740ba04f9d020203f80,
  0x1180ba7c74181041e001c8e80d83a07e037ce810103000280301d3e3a10081780140174fa01d08040b2,
  0x62200168740b404f8e82020c3ba02e8e817409f1d040417e01180ba7c7418105e804602fa01d0604142,
  0x800633a02e8100066200198740cc04f8e82020cac00330e819809f3a04041947405a1d03301407c74181,
  0x1f0198e80cc3a054038074101076803a0301d3e3a1008383000cc020019f]))) (.fork (.tip (readGen
  [0xea0407cf8e86] 10 137
  [0x80e8e830205f009805d403a0c0817402c017500e830205b806805f3a04040ad00d00be80e8181027c013,
  0x2fa03a06041103a0540100087806805f403a0c08204023017d00e830206f803805f403a0c0818202601,
  0x63003402fa03a3a10082f6e80cc3a06602000b43e0270e81380a03e04041517405a1d02d010004d0034,
  0x387409c0500e82020e700740601d04041a301900c07c7418106480280301f1d060419001300c07474181, 0x1f01]))
  (.tip (readGen [0x407ce8e84] 13 142
  [0x3e0330e8168080031201d017ce81403a08100b00230180e81010054003])))) (.fork (.fork (.tip
  (readGen [0x407ce8e84] 3 128
  [0x680603a04040827c05a010003b80680601d040407201300be7408080da01a017c741010040005])) (.tip
  (readGen [0x3a7cf8e84] 7 134
  [0xd00c07c08082d8f80b43a066020009380b005f3a040410901600be3a08081fc01a017ce810100c8007,
  0x1300ba7c74181060805802f9d1d0604170]))) (.fork (.tip (readGen [0x101f3e74e8e86] 17 147
  [0x80e8e83020a7809805f40740c0825ef80cc740660200076006805d1d04040ce00d00c07474181012c007,
  0x280301f3a06041f100a00c074080838002601])) (.tip (readGen [0xe9f3e8100e86] 17 147
  [0x2d1d0198740b408001ee01600be8074181053c04c0301d027c7410203b003402f9d0280741020340004,
  0x8005a3e])))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 11 138
  [0x4f8e82020524002d1d016809f1d04040948005a1d033013e3a08080fcf80cc3a06602747410100f800d,
  0x3a10082c601a017ce8e83020833e0241d01687409c0701f020205f80500603e747420102edd0198740cc,
  0x7c05a1d02a01ba3a080830d000b47c05a1d02a01ba3a08082fae80a83a054027c74101059404c02ea03e,
  0x1a0174f8e83020cf009805f403a0c0831b000b4])) (.tip (readGen [0xfa04074e8e86] 7 133
  [0x7ce8181047c03402f9d020208ec002d1d0168080011401a01807410100bc03402f9d02807410200a800a,
  0x7ce81403a08102d9000d8740661d0330180057004c02e9f1d060415800d00be740a01d040812600a00c0,
  0x800543a02d0e81680c0030202601]))) (.fork (.tip (readGen [0xea0407cf8e86] 13 141
  [0x7ce810101620018c740c6040005400e80ba8074181014804c0301f1d060401d01300ba80741810054018,
  0x740c0812cf80bf3a05f8280f81014189f0128740940501f0202031400318e818c08000bd000cc3a06602,
  0xa2008c0603e3a0c082280380174fa01d08040c7800541d02a0100029c04602f9d020204e808c05f40,
  0x3a080a312f80c87405a1d03501c03a0808313000c67c05d02000aa4002d0e81680800295000c63a06302,
  0x500e82040e5809805f3a0500e82040e100a405f40747420106c40580301d1d06041b07c0609d0304140,
  0x8c0603e3a0c083b60230180f8e83020e8006805f3a])) (.tip (readGen [0x3e8100e84] 14 142
  [0x587409c0700e820202c807e05f3a8074201415403802f9d403a10080ab000d874054027ce81010078019,
  0xd00be807418102a401002f9d403a10080c602c017ce81403a08100b6e80bf0300e820282cbe0241d01,
  0x7474201438c0480301f3a3a10081c6026017d00e830206a1d03600c03a080819402c017d01d1d08040c8,
  0x2f8e82020cec003f0e81f809d1d040418a7c0663a03301403a08082980140180e8e830207200820603e,
  0xe8809805f3a3a0c0839402c017ce8e83020e200500603e3a0c0836b000b47c05a1d02a018006d0034,
  0xb00603e7474201078804c02f9d1d06041df7406c1d036013e7408083b9000b43a05a02])))) (.fork (.fork (.tip
  (readGen [0x3a7cf8e84] 15 144
  [0x747418106dc03402e9f1d06040e6800631d02e810003300460301f3a06040cb740611d03081000170007,
  0x280301f1d06041f000d00be740a01d04081dd01400be])) (.tip (readGen [0x3e74e8e84] 7 134
  [0xa00ba7c7418105c00340301d02020ae005005d1d040410900a00be7408081fc02601747410100c8006,
  0x1f0168740b40400182]))) (.fork (.tip (readGen [0x101f3e74e8e86] 14 143
  [0x740c083140260180f813a3a0810195000cc740660200064006805d1d04040a900a00c074741810154009,
  0x700c07ce8181073c03402fa03a06041c500d00c0740808388014017500e83020d900980603e])) (.tip
  (readGen [0xe9f3e8100e86] 14 143
  [0x8006c3a02a0100077005802e9f1d060418a01600be8074181018c02802f9d0280741020164004]))))) (.fork
  (.fork (.fork (.tip (readGen [0x407ce8e84] 13 142
  [0x300e820202f009805f3a0500e820402c00740603a040405201180be74080807a026017c74101007400d,
  0x2a0e81b0080031201a018074101052804602f8e820208a00980603a04040db00d00be80e8181031c046,
  0xe80be3a08083b601d017c74101074003402f9d02020e5be])) (.tip (readGen [0xf8e82] 8 135
  [0x7474101036405802e8e8202059806805f1d04040517c0663a0390e81e00c00068038017c74101006400b,
  0x2e8e82020d03a0240e8150080027c0260180e810104f002802f9d02020863e0361d01b0080021402c01,
  0x1c00be74741810730028]))) (.fork (.tip (readGen [0x101f3e74e8e86] 12 141
  [0xe01e8180e810105f803a0301f020205e008605d1d04040a500f40ba3a080812a0218180e810100fc007,
  0x740603a04041ab00e80c07408083])) (.tip (readGen [0xe8e82] 14 143
  [0x3c0080038c0580301f3a06040e000400ba7c7418101640340301f1d060405500a00be8074181007800e,
  0xa00ba3a080836a026017d01d03020c5006805d3e3a0c082980140180f810103a802802f9d02020723e,
  0x7c02fa01d06041dc00d00be80e8181073df0150e80b43a05a03000e280980603e04041bc])))) (.fork (.fork
  (.tip (readGen [0xf8e82] 13 141
  [0x60405401300c07c09d1d040805200fc0c0747418141000200301d1d060404000700c0747418100f4020,
  0x7ce8101018804c0301f3a060405e740608180e81014161f0198e80f83a0660380e8101016004c0301f3a,
  0x1300c074080813b0009074054020004b00980603e040407c8005fba02fc13e74080a0c5000b87405c02,
  0x36e00150740a804000cd7c0663a033010003260018205d1d04050c78006a3e0330e81e00dd1d04040c7,
  0x740c08289000cc7c0663a036018004e200150e80a8040013600a00be747418103880340301f027474102,
  0x66e80cc3a066027c7410106c40700301f1d06041b000d00c03a08083360260180e8e83020c000980603e,
  0xb00603a3a0c0839601a017ce8e83020e180200603a3a0c0838401a017ce8e83020ddba02d0e816808003,
  0x6805f3a0500e82040e800])) (.tip (readGen [] 11 140
  [0x3a02e8e82020c300680603e040417c00e80be3a080812801d017c7410101f8004]))) (.tip (readGen
  [0x4074f8e84] 7 134 [0x680601d040418101300c03a08082b801a017ce81010498003]))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x3a7cf8e84] 3 128
  [0x1000cc02000f701300c07c08080e4026017ce810101c20019804000400260180741010040005])) (.tip
  (readGen [0xfa04074e8e86] 13 141
  [0x8740840501d020206380b005d403a0c0812ce80cc3a066028074101016003402f9d0280741020150008,
  0x1000cc3a06602000e1009805d407c7420106c600168740b4040019701300ba807418104d9d01]))) (.fork (.tip
  (readGen [0x101f3e74e8e86] 13 141
  [0x3a10080c401a0180e8e830202f00680603e747420101600340301d1d0604054800663a0330100014801b,
  0xa00c07474181029c04c0301f027474102025803402e8e820203e008205f407474201418806002fa03a,
  0x1600c07c09d1d04080cd7405f9d02fc1407c080a18ee80b83a05c0280f8101031e00150e80a804000c6,
  0x60414400d00c07c09d1d040813800d00c07409f1d040811400a00be80e8181038a00168e80b404000db,
  0x80e81010669d017e740bf0501d02028c4ba02e0e81700a03a040418901300c0747418105500340301d1d,
  0x72c03402fa03a06041c900d00be80e818106ec0340301f02747410206cc04c02e9f403a100836201a01,
  0xa00c07ce8181])) (.tip (readGen [0x407ce8e84] 13 142
  [0x1180be3a08083b7000b47c0663a0330e8168100031201a017ce81403a08100b00230180e81010054004])))) (.fork
  (.fork (.tip (readGen [0xf8e82] 16 145
  [0x2e0e817008001a6f80d002000cf740641d02e010001900480301f3a0604060800621d02f01000120008,
  0x1c00c07c7418104c80580301f02747410203ac03002f8e820206b3e])) (.tip (readGen [0xea0407cf8e86]
  12 139 [0x3181407c08080a6e80a83a05402807410100fdd01387409c0500e820201d806805d3e8074201005001a,
  0x2ea01d06040857c0513a02881407408080fa01d017d01d030203dc00319d018c09f3a04040577c0633a,
  0x8005a3a02b8e818c0c00147000cc74066020004dba0318e818c0a03a040409501180ba8074181021c04c,
  0x84e80cc3a066028074101030c01c0301d3e3a1008180f80b47405a0280f81010299d01500603a04040a5,
  0x651d01b0740d804fa01d06041887405a1d02d01403a08082fd000ba7405d02000a4be02e8e817408002,
  0x2e9f403a100838201d0180f8e83020cf80740603e3a0c08330e80d80300e82020ca80680603a7c74201,
  0xf80a8740540280f81010768046]))) (.fork (.tip (readGen [0x3e74e8e84] 14 144
  [0x980603a040418a01300c07c080819001a0174741010164003])) (.tip (readGen [0x407ce8e84] 17 148
  [0x3402f8e82020f7009805f3a04041c801300c03a080829e0260180e810103b0004]))))) (.fork (.fork (.fork
  (.tip (readGen [0x3a7cf8e84] 7 134
  [0x7c05a3a02d0100049c0340301f020209300b005f3a040410900a00be3a08081fc01a017ce810100c8007,
  0x14017ce8e83020b800680603e040416c])) (.tip (readGen [0x3a7cf8e84] 8 136
  [0x98020817c74101457404802f8e82020ae809805f3a040413e01300c07c0808250038017c74101048c006,
  0xa00be3a08083]))) (.fork (.tip (readGen [0xea0407cf8e86] 14 143
  [0x6805f3a04040a88005a3e03301000154002])) (.tip (readGen [0xfa04074e8e86] 11 139
  [0x2e8e820206280740601d04040b101180ba8074181029003402ea01d060409400b80ba807418101f800b,
  0xc8740cc08001a901180c07ce8181061803402ea01d060416501300be74080825c023017ce81010448046,
  0x20018cf80c604001ac8005a3e02d1d01])))) (.fork (.fork (.tip (readGen [0x3e74e8e84] 19 150
  [0x260174741010138001])) (.tip (readGen [0x3a7cf8e84] 10 138
  [0x2201a017ce8101044004602f8e8202081008c05f1d04040df01300be3a0808182026017ce810102c000e,
  0x5a004c02f8e82020b0be0391d019808002a2014017d01d03020a000680603e040413400d00be3a08082,
  0x980603e3a0c0839c0320174f8e83020d4006805f3a3a0c082f60260180f8101]))) (.fork (.tip (readGen
  [0x101f3e74e8e86] 17 147
  [0x7409f1d04081ee00a00c07474181053e00168f80cc7405a1d02d020003b004c0301f0274741020340004,
  0x1300c0])) (.tip (readGen [0xe9f3e8100e86] 16 145
  [0x4080d301300be8074181018005202fa01d060405d00d00be8074181012804602f9d028074102012000d,
  0x3a080a38f000e03a070027c74101071c03402fa01d060414e00700c07409f1d04080e700d00be740a01d,
  0x2001c8e809c04001ec8005f81008f5c002e008007ac03402e9f1d06041e5800609d030413e])))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [] 9 136
  [0x204b805005d1d040408c00a00be3a08080a1000d87c0543a0360e8150100003402c0180f8101006001a,
  0x20f80d8740781d032020002f402802f9d1d06040b900a00be3a080815802c017c74101027805802f8e82,
  0x1800ba7c74181043804102e9f1d060510d01800ba7c74181043402802e8e82020809d030408042f6001,
  0x57c0280301f02747410205780340301d027c7410204f40700301f027474102049404102e9f1d060510e,
  0x1400ba7c74181064600150740a8040018b00fc0ba7c74181459c03802e9f1d060416701600be7474181,
  0x3f02f9d1d06051a600e00be7474181069804202e9f1d0605191])) (.tip (readGen [0x407ce8e84] 6 132
  [0x980601d04040f600a00be80e818103b804c02fa03a060408900d00be740808110026017474101009800a,
  0xb00c002ea01a0180f813a3a08102da01a0180f813a3a08102ae02c0180f8101047804c0301f020208e00,
  0x8006c3e0361d01]))) (.fork (.tip (readGen [0xf8e82] 10 137
  [0x68e80903a04e030004fc00331f0168e80b43a05a040004c006805f3a3a0c0806c026017c74101006c01b,
  0x6ef80d87407e1d03f018002c1f0198740cc04000ae00d00be740808142f80d8740781d03601800281f01,
  0x40410300e80be74741810409f0168e809c3a0540300062003805f3a3a0c0818201a0180f813a3a08101,
  0x4041517c0663a0270e81200e03a040414000d00c07ce818104d1f0168e80843a0480300088009805d1d,
  0x22013e3a08082f6023017ce8e83020bc003805f3a3a0c082c2e80bf02f9d02028a8ba0250e810809f3a,
  0x747410146a1f0198740ec04e8e82020d4006805f3a0500e82040c83a02fce817e09f1d040517b740441d,
  0xb00603a3a0c083a800e0180f9d1d08041ce3a06081])) (.tip (readGen [0xfa04074e8e86] 14 143
  [0x3e0360e81b0080039e01401807410102a005802f9d0280741020154003])))) (.fork (.fork (.tip
  (readGen [0x4074f8e84] 13 142
  [0x1600be740a01d040818901600ba8074181031c0280301f3a06040627c0661d02d01000160004])) (.tip
  (readGen [] 7 134 [0x7c07801000b800680603e040415800a00be3a080821201a01747410103fc004])))
  (.fork (.tip (readGen [0xe8e82] 8 135
  [0xb0014017ce810102d402802f9d020205980e005f1d04040aa00d00ba3a08080a20380174741010064010,
  0x3a080825ae80c10201123740641d02a0100048c01002f8e8202086009805f3a04040d901300c07c08081,
  0x73005802f8e82020c73e02f5d0182740bf060115d7407c1d02e0100057403402e9f1d060413e00d00be,
  0xf80d8740481d0360180])) (.tip (readGen [0x101f02] 13 141
  [0x3a100a0b001c017cea01d080405800d00ba807418101500640301d1d060405200700c07474181005401e,
  0x1300be8074181025804202e9f403a100a0c40280174fa01d080406200700ba8074181017803f02f9d40,
  0x4e8e820407100500603a3a0c081b6038017d00e8302066803805f407474201031c0280301d1d06040c6,
  0x20a5003805d403a0c08288014017d00e830209c009805f403a0c0826c01a0174f8e830208a00b00603e,
  0x107408804e8e82020c4806805f3a3a0c0830001a017d00e83020b5009805d403a0c082a8038017500e83,
  0x3a0540280f810106c600120e80a83a05403000d8400361f01b0080035d000bf3a05f8274741014626001,
  0x260180f813a3a08103bc0260174f8e83020ed809805d3e3a0c083a0e80a8]))))) (.fork (.fork (.fork (.tip
  (readGen [0x407ce8e84] 12 140
  [0x6040538005a3e0330e81500c0007f000a83a054020001d807405f3a040403901300be80e8181005001a,
  0x2a01a0180e8101021402e02e9f1d060407f00d00ba807418101f402202f9d028074102015c03a02fa01d,
  0x38f809c3a06c0300061807405d403a0c0814a01d018074101028c04c0300e820204d807405d403a0c081,
  0x8005a3e0271d0108740cc08001878005d1d02e810005f803a02fa01d060414300b80be8074181044e001,
  0x6bc03a0301f02747410206b404602f8e82020cf808c05f1d04041987c0723a02d0e81200e03e0404188,
  0x3a02f8e82020ec807405d1d04041d701300be80e818107040580301f027474102])) (.tip (readGen
  [0x407cf8e84] 12 140
  [0xb000c67c0693a033018001f404c0301d1d060403f01180c07c09d1d040803c01600c0747418100ec012,
  0x800260180f9d0302059400319d018c080014a0230180e8101028dd0174740ba040009500d00ba3a08081,
  0x8c0603a3a0c082fc023017d01d03020a1808c05f40740c0822601a0180e8e830206180980603e3a0c081,
  0x460301f02747410207040340301f02747410206580280301d1d060419500d00be80e8e84020c400]))) (.fork (.tip
  (readGen [0x101f3e74e8e86] 11 139
  [0x301f020205c007405d1d040409901180c07c09d1d040809401180ba3a08081260230180f81010210011,
  0x74080822401d0180f810104180460301d0202082809805d403a0c0817f000d8740661d033018002ec046,
  0x40417900a00c07c09d1d040816501300c07474181058c04c0301d02020b1007405d1d040413701180c0,
  0x1300c07ce818106b003a0301d02020d200740603a])) (.tip (readGen [] 16 146
  [0xd00c07c09d1d04081c701900c07c080837001a017c741010190003])))) (.fork (.fork (.tip (readGen
  [0x407ce8e84] 4 130
  [0xf001a0180e8101020c03402f9d020203c809805f1d040402100d00be3a080802401a0180e81010030006,
  0x1300c03a08081])) (.tip (readGen [0x407ce8e84] 7 134
  [0x1a01807410105b003402f9d02020ae006805d1d040415800d00c03a080824c0140180f810103f8005]))) (.tip
  (readGen [0x3a7cf8e84] 4 130
  [0x3402f8e82020b980980603e04040f801300be740808088026017ce8101004c004])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x3a7cf8e84] 3 128
  [0x4040f101300ba7c7418101e1f0168e80b43a05a030001000680601d040401001300ba7c74181002c007,
  0x1300be3a080822af80b43a05a020007b806805f3a])) (.tip (readGen [0xea0407cf8e86] 11 139
  [0x20b1400319f0198e80c6060015200a00ba807418102ec03402fa03a060409400d00be80e818101f800b,
  0x20c9806805f403a0c0830c0260180e8e83020be008c05f3a0404164800633e0318100058c03a0300e82,
  0x1d017ce81403a08103580230180f8e83]))) (.fork (.tip (readGen [0xfa04074e8e86] 12 139
  [0x8c05f3a8074201014dd0174740ba0501d020201e400318e818c0800072e809c3a04e0280e8101005001a,
  0x3a06902747410101fc02802e9f403a10080fa023017500e830203dbe02e9d0174740e40700e820202b80,
  0x20740b80500e8202059006805f3a8074201029803a02f9d028074102028c04602e9f403a100812b000d2,
  0x7405d1d0330180041e00150740a804e8e82020603a0210e81380a03a04040bc3a05f81807410142c9d01,
  0x68740b40500e82020b3008c05f3a0500e82040a4807405f3a8074201050c03a02f9d403a1008227000ba,
  0x7ce81010655d0168740b40501f3a0604188800721d039013e74080830f000cc740631d031818005e9d01,
  0x20018ce80c604001a5740661d033014074080832d000cc3a06602])) (.tip (readGen [0xe9f3e8100e86]
  10 137 [0x301d027c7410202e80340301d027c7410202dc04c02f9d028074102027c04c02f9d0280741020260015,
  0x60410200e80c07c74181037c04c02f9d02807410203100640301f1d06040c101300be747418102f8034,
  0x3901c03a08082a201a0174fa01d080414000d00be740a01d040811001600be8074181043c04c0301f1d,
  0x7405a1d0330200064003402f9d1d060418c00d00c07ce8e84020bd806805d3e3a0c082c0f80f0740661d,
  0x39013e3a080839c02c0180e9f1d08041a801180be3a0808347000a8740661d02d0180064a00198f80cc,
  0x800721d])))) (.fork (.fork (.tip (readGen [0xf8e82] 9 135
  [0x40009e7406c1d02a0100025c02802e8e82020484002a0e81b008000a0e80f03a048027c74101006800a,
  0xa00be74080828ae80cc3a05a0280e810104f407002f9d1d06040de740541d036010002b1d01b0740a8,
  0x3a0360e815009f3a0404167])) (.tip (readGen [0xea0407cf8e86] 18 149
  [0x980601d040413000d00c07408081a200e0180f81010134003]))) (.fork (.tip (readGen [0xf8e82] 17
  147 [0x1900c07c09d1d04080ec8004e3e02d1d0168740e408000d001040be3a080a03e024017c74101007c006,
  0x3402f9d02807410207b80700301f3a060414f])) (.tip (readGen [0xfa04074e8e86] 15 145
  [0x1a0180741010158001]))))) (.fork (.fork (.fork (.tip (readGen [0x4074f8e84] 8 134
  [0x740a01d040810000d00be740a01d04080d87c05a3a02d010000ce00198f80b4740661d033020000c400b,
  0x40013c8005a3a02d013e740808250008017cea01d08041237c0783a03c0e81e00e03a040410a01300be,
  0x1d0168740b40500e82020c180500603a7c7420105c405802f9d0280741020569d0198740cc])) (.tip
  (readGen [0xe8e82] 18 149
  [0x2802e8e82020fa00980603e040413001300be7408080ce01a017c741010134004]))) (.fork (.tip
  (readGen [0x4074f8e84] 12 140
  [0x3a057040002b80740603e740c080a6023017500e830201e00740601d040403901600ba80741810050014,
  0x390e81c808001640260180f9d030205300680603a3a0c080fe02c017d01d030203ec002b9f018ce80c6,
  0x301f3a060414301180be7408082840230180f9d030208980e00603a3a0c08180032017500e830205e40,
  0x8074181065804c0301d1d060419400700be740a01d040818700e80c03a08082f401d017ce81010524046,
  0x740601d04041a500d00ba])) (.tip (readGen [] 13 142
  [0x3a08081c4023017c74101032404c02f9d1d06040c701300ba7c7418101880340301d027c741020160007,
  0x7c05a01000d880680603e04041b000d00ba])))) (.fork (.fork (.tip (readGen [0x407cf8e84] 3 128
  [0xe819804001e0026017474101020804c0301d020203900980603e040407000d00c07c741810044005])) (.tip
  (readGen [0x3e8100e84] 9 136
  [0xb005f403a0c0821602c0180e8e830205c80500601d04040ac01600c03a080813c02c018074101025c011,
  0x500e82040b380b00603a3a0c082be01f817ce8e83028af007005f3a3a0c082bc01a017500e830209e80,
  0x7ce81403a0812322024017ce81403a081032202c017ce8101063e00150f80f03a06c03000b9005005f3a,
  0xfc0c0747418146980380301d1d06041a601600ba3a080834202081]))) (.fork (.tip (readGen [0xf8e82]
  3 129 [0xee01a0180f810103c004c02e8e820203c006805f3a040402001300c03a0808022026017474101002c006,
  0xd00be7408081])) (.tip (readGen [0x3e8100e84] 19 150
  [0xa00be3a08083ea0320180741010138002])))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 18
  148 [0x4c02f9d1d060406701300ba7c741810134002])) (.tip (readGen [0xe8e82] 8 135
  [0x5005d3e3a0c08214023017ce8101036403402f9d020205a809805f3a04040b300d00ba7c7418100d000b,
  0x2d1d016808002ba023017c7410104b40460301f1d060412800e80c07c0808248e80cc3a066020009180,
  0xb00603e04e8e82040b8be]))) (.fork (.tip (readGen [0xf8e82] 11 139
  [0x29003a02f9d0202051400331f0174e80ba060009401180c07c0808127000cc7405d1d02e818001f8011,
  0x980603e740c082c60230180f9d03020a9007405d1d040410400d00c07c09d1d04080bb7c05d1d0318100,
  0x740a01d040819301180c03a080831a017017ce8e83020c300980603e3a0c082f8f80cc3a05a02000b280,
  0x8c0603a3a0c08358023017ce8e83020d5007405f3a040419e01180be])) (.tip (readGen
  [0xe9f3e8100e86] 13 141
  [0xc80603a7c74201031c03402f9d0280741020259f0120e80900500e820203100b005d3e8074201016000a,
  0x74003402e9f1d06041c28006c1d036013e3a0808312026017d00e83020a2006805f3a0500e820409b00,
  0x200168740b404001db800663a02d0100])))) (.fork (.fork (.tip (readGen [0x3a7cf8e84] 16 146
  [0x8e0260180f8101053804c02f9d020206980b005f1d040406600a00be7408080c801a0180f81010180006,
  0x500603e3a0c083])) (.tip (readGen [0x3e74e8e84] 10 138
  [0x3805f3a3a0c082a20260180e8e83020a0006805d1d040411000d00ba3a080814001a017474101027c00a,
  0x680603e740c0839ce80b43a04e02000d4006805d3e3a0c082f6026017ce8101058404c0301d02020b000, 0x0])))
  (.fork (.tip (readGen [0xe8e82] 11 139
  [0x2d010005f404c0301f1d060416301300c07c080825c00e0180f813a3a081017e01a017c741010288008,
  0x3e0330e8198080035401a017c74101067a00198740b404001867405a1d])) (.tip (readGen [0x407ce8e84]
  15 144 [0x8074181034802802fa01d06040cc00a00ba8074181032c03002fa01d060405f00700ba80741810168012,
  0x36010006f5d0190740b804001b901300c03a080827401c0180e810103a403402fa03a06040e501600ba,
  0x3c018007a003802f8e82020f3c002e1f019008003c6026017ce8101078600150740a804001c68006c1d,
  0x8005ebe02f9d017a740be08011f07c0581d02c010007c1f018204023d0f80c8740541d]))))) (.fork (.fork
  (.fork (.tip (readGen [0x407ce8e84] 13 142
  [0x2fa03a06040c700fc0be8074181418803802fa01d060406201600be7408080800260180e8101005400d,
  0x80f813a3a081036202c01747410106c2001e0f80f0040018901300c03a080828801a0180e8101036c064,
  0x4c02f8e82020ed809805f1d04041d001300be74080838402601])) (.tip (readGen [0x4074f8e84] 10 138
  [0x7ce81403a081039c03801807410106140280301d027c7410205ee001b0f80a87406c1d03602000500004,
  0x2c01]))) (.fork (.tip (readGen [0x101f02] 12 141
  [0x8c05d1d04040c300d00be3a080818001d01807410101f4003])) (.tip (readGen [0xe8e82] 17 147
  [0x3402e8e82020f9006805f40740c083e20140180f81010700003])))) (.fork (.fork (.tip (readGen
  [0x3e8100e84] 13 142
  [0x4041db00a00be747418106240280301d1d06040c701600be740a01d040806201300ba80741810160005,
  0x6805f3a])) (.tip (readGen [0x3e74e8e84] 13 142
  [0x4040c97c05d3a02b8e81680c0018e026017474101025801c02f9d1d060406201180c07474181016000e,
  0x74f8e83020d880740603a040418001180ba3a080826c026017ce8101038803402e8e8202066807405d1d,
  0x260180e8101072c04602f9d02020e1808c05f3a04041bb01180ba3a080836602601]))) (.tip (readGen
  [0xe8e82] 8 135
  [0x360e81500800246014017c74101043004c0301f0202080005005f3a04040b300d00ba7c7418100d0007,
  0x740541d03601000731f0120e80f03a04803000aeba]))))))))))

/-- The kept slots of step 33. -/
noncomputable def step33Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 1 1 [])) (.tip (readKept 1002 1
  [0x20e63a02f808006d403f0308e82020d8007e0611d040419300fc0ba3a080831e020817474101044c007,
  0x10408007340430308e82]))) (.tip (readKept 521 1 [0x4202fc08004f8001]))) (.fork (.fork (.tip
  (readKept 243 1 [0x3e0309d02020e4007c0613a04041c501080c2747418103ec003])) (.tip (readKept 1225 1
  [0x1080c2740609d030418006c5d017e0400348e80ba3a05f0284e81010464003]))) (.tip (readKept 770 1
  [0x1040c27408083a6020817508e83020c2c202fdd017e08002d5080bf020016300fc0c274741810304005])))) (.fork
  (.fork (.fork (.tip (readKept 135 1 [0x4202fc08003a0001])) (.tip (readKept 1128 1
  [0x4202fc0800524001]))) (.tip (readKept 653 3
  [0x360218184e810104ec04202ea11d060412b00e80c2740808197080bd020004984061ba030c10000a8006,
  0x10c0c27408083]))) (.fork (.fork (.tip (readKept 380 1
  [0x3f02e8e82020fb00840613a040415901080ba3a080826801f0184e810104c4004])) (.tip (readKept 1321 1
  [0x7474181038003c02ea11d06040dd00e80c27474181037210178e80cc3a064030006bc20308080014801f,
  0x40414800e80c2747418104b610190040020a020817508e83020814202d8e816c09d1d04040fb01200c2,
  0x6021017474101060403f02ea11d06041808405b3a02f8e81700c002f201f0184e8e83020ab80680611d,
  0x6d80460308e82020d780680613a3a0c0833c01f017474101066403a02e8e82020c700780613a3a0c083,
  0x74403c02ea11d06041c800f80ba8474181071404202e8e82020df008805d1d04041bc00fc0ba8474181,
  0x308e82020f9807c0611d04041eb00f00ba3a08083ba01f01000eb807805d1d04041d401040ba8474181,
  0x2201847410107e003e]))) (.tip (readKept 888 2 [0x2181000f5808c040029001e0184741010414003])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 66 1
  [0x3080c23a08081d8740c40308e82020374202f4e817a08000cb080bf0200043840609d030410000c000b,
  0x3a0c0825e021017508e8302094807c0613a3a0c08251080be3a05f02747410104840410308e820207f9d,
  0x3f0308e82020db80840613a])) (.tip (readKept 1063 1
  [0x7f003f0308e8202061807e0613a04040ad8405f810003b007e05d423a0c080e60208184e81010168006,
  0x208184e8101]))) (.tip (readKept 603 1
  [0x3a05a027474101032e13a04fa11d0519d1d04f804608000918405f810002c1d03300c2747418100a800a,
  0xbb080c63a06302747410104ee13a051211d0511d1d0510044080012b7405d1d03181423a080824f080b4,
  0x21018c740c604e8e82020cdba0304e817a0a11d04041717405f9d030c1423a08082]))) (.fork (.fork (.tip
  (readKept 306 1 [0x7e05d1d040408500fc0ba3a080807202081747410100b0003])) (.tip (readKept 1269 2
  [0xfc0ba847418106c61017c04002fee80c23a0610284741010464003]))) (.tip (readKept 822 1
  [0x420304080003c001])))) (.fork (.fork (.fork (.tip (readKept 192 1
  [0x747410107f003f0309d0202061807e05d1d04040ad8405fba02fce817e0c000e60208174741010168005, 0x2081]))
  (.tip (readKept 1173 1
  [0x747410103fe1017c05d1d04040ec8405e01747410101b804302ea11d060406500fc0ba847418100c000b,
  0x7c080025e01f0184e8e8302094ba0308e81840800250e80c23a0610284e810104861017e040021201f81,
  0x4102e8e82020dbba02f8e81]))) (.tip (readKept 714 1
  [0x8205d1d040409e00fc0c274080811402081747410101e4003]))) (.fork (.fork (.tip (readKept 448 2
  [0xf80c2747418104fdd016c740b60508e8202091c202f0e818809d1d04040d400f00c2747418102f0010,
  0x3a0c0834c0208184e8e83020bf007e0613a3a0c082e8e80c43a06202000b63a02d0e81700a13a040415a,
  0xe80c27474181077dd0178740bc04001c97405f1d02f8100070e1017ce80bc3a05e03000e1007c0613a,
  0x1100c2747418107f610188e80be3a05f03000f9008405d1d04041ed])) (.tip (readKept 1382 1 []))) (.tip
  (readKept 938 1
  [0xfc0c23a080838e01f81000c4007c0611d040417701080c23a08082b2021018474101054c005])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 20 1
  [0x305d0182740c10600088840608100031c2030408000d40410309d1d060402901040c274741810028006,
  0x1f817508e8302047c2])) (.tip (readKept 1032 1
  [0xf80c2747418102ac03f02ea11d060409e8405f8100049007e05d423a0c080f202081847410100f4008,
  0x1f8184e8101058403f0308e820208a80820611d040410a]))) (.tip (readKept 573 1 [0x1040800400001])))
  (.fork (.fork (.tip (readKept 268 2
  [0x2000f401180c27408081e0021018474101038403e0309d0202052008c0611d040409a010c080020c009,
  0x42020014000f40c274080820001e01847410103f8043])) (.tip (readKept 1241 1
  [0x3601e810009d807c05d1d040412b0118080032c043020008001040c23a08080de01e8184e810100a8007,
  0x7a04003]))) (.tip (readKept 799 1
  [0x1080c23a08081460210184e8101020a1017e04000ea0210184e81010164004])))) (.fork (.fork (.fork (.tip
  (readKept 161 1
  [0x2081847410107b003e0308e82020e64202fce817e08002d3080bf0200107840609d0304100029c005])) (.tip
  (readKept 1154 1
  [0x8405f1d02f813a3a080820ae80c43a0620284e81010381d0170740b80508e820206ec202fc08000b800e,
  0x2e0e817009d1d04041797405f9d02fc1427408082ae021017508e83020a43a02e0e81700a13a040412d,
  0x90740c80508e82020e4009005d423a0c0835ee80b83a05c0284e81010679d017c740be0509d02020c1c2,
  0x8405d423a0c083f0e80c23a0610284741010745d01]))) (.tip (readKept 671 1 [0xf40800044001]))) (.fork
  (.fork (.tip (readKept 407 1
  [0x7e040022f09d029908e8298e8e8298026040006a3a02f0e81780a13a04040bc740620184e810100c8015,
  0x5b21017c740be04e8e82020af3a02f80c274080829f080be7405f020009a9d02d00ba8474181048e101,
  0x4041b27405f1d02f814274080834ce80c40309d02020c63a02f80c27408082e9080c43a062027474101,
  0x7474181077a1017c740be04e8e82020e1c202f8e817c09d1d04041c2840613a030810006e5d01900613a,
  0x880a13a04041fd8405d1d02e813a3a08083e5080be7405f02000f33a02f0e81780a13a04041df00f80c2,
  0x3a0310e81])) (.tip (readKept 1346 3
  [0x309d020204000880613a040406d8405d3a02b810001261015ce80ae040002a01180c274741810000012,
  0x96e80cc02000bf01300c274080817a01e81747410102880410309d1d060409400d00ba84741810244046,
  0x20b9808c05d1d040417100b80c27408082760230184e810104e004402ea11d060412b01c00c27408081,
  0x880c27408083360218184e810105f40430309d02]))) (.tip (readKept 916 1
  [0x207d808805d423a0c081c1080c27405f1d0310180037404202ea11d06040dc00e00c27474181035c020,
  0x20bc807e05d423a0c082ae01f01847410105300440309d02020a4007c05d423a0c0825a740bc0308e82,
  0x60419e00f80c23a080833201f018474101064003e0308e82020c7007c05d423a0c0830601f0184e8e83,
  0x780611d04041bc010808006e21017ce80be04001b600f80c23a08083680210184e810106bc03402ea11d,
  0xe780780611d04041ce8406a3a0310e81a00c00391080ca740621d0328180071403e0308e82020df00,
  0x4041eb01200c23a08083bb080c27406102000ee00900611d04041d4840613a0310e817c0c003a202101,
  0x210184e810107e003e0309d02020f980840613a]))))) (.fork (.fork (.fork (.fork (.tip (readKept 96 1
  [0x4202fc0800128001])) (.tip (readKept 1092 1
  [0x20012e0104080047003f0309d020208a007e0611d040410e00fc0c23a08081fa01f01847410100ac007,
  0x1080c1740609d03101800550041]))) (.tip (readKept 626 1 [0x4202fc08003f0001]))) (.fork (.fork
  (.tip (readKept 348 1
  [0xa801f01747410104c80420309d020208c008405d1d040411400e80c274080821c01e0184e810100ac009,
  0x3f02001cb010408005b40420309d02020b5807c0613a3a0c082])) (.tip (readKept 1296 2
  [0x780611d040416a00f8080051803c0308e8202071007e040019201f818474101021c005]))) (.tip (readKept 860
  1 [0x309d1d06040ed010c0c23a08081920210184e8e8302060c2030ce8186080010e02101847410101b0015,
  0x847410105180420308e82020a1805c05d423a0c0827c01f010009b80780611d040411b00fc08003c8042,
  0x7474181061c02e02ea11d0604185840691d034810005aa10168740b0040016300f40c23a080829c01701,
  0x308e82020ff807c0613a04041f100f80c23a080835201f0184e8101067003e0309d1d060419200e00c2, 0x3c]))))
  (.fork (.fork (.fork (.tip (readKept 224 2
  [0xce3a0304e817e0800328e80be3a0610284e8101057ce817c040022ce80be3a0610284741010304009,
  0x1d017c740c204001f17405f9d030410007a5d0184740be04001b301080ba3a0808342e80be3a06102])) (.tip
  (readKept 1195 1 []))) (.tip (readKept 738 1
  [0x84e8e83020ad3a03080c274080827f09d027108e8268e8e82880c001a8e80bc3a05f0284e810102f0010,
  0x309d02020d33a02fc0c27408082fd080bf0200178740608184e810105d21017805d1d040416c3a05e01,
  0x7b5d017c740be0509d02020efc203100ba3a0808393080c202e8e82020e1c203100ba3a0808384e80c2,
  0xe80c43a0610284e810107f61018c740be04e8e82020f94202f8080]))) (.fork (.tip (readKept 480 2
  [0x84e810103fdd01840613a04040ec740620184e810101b803d0309d1d060406501040c2747418100c000a,
  0x74080836e021017508e8302097ba030808004a403e02ea11d06041287405f1d02f81423a080824202081, 0xfc0c2]))
  (.tip (readKept 974 1
  [0x1080c23a0808288020818474101041004102e8e8202068008204001600208174741010140005]))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 8 1 [0x4202fc08000c4001])) (.tip (readKept 1016
  2 [0x1f81000f5807c05d1d040419e00f80800520003]))) (.tip (readKept 561 2
  [0xfc0ba3a08083620210184e8e830208cc202f8080042c003]))) (.fork (.fork (.tip (readKept 259 1
  [0x21018474101055803f0309d0202080007e0611d04040e3010408002a0004])) (.tip (readKept 1230 1
  [0x747418107fa1017e740bf04e8e82020aa4202fc080040404102ea11d06040f900fc0c27474181039c005,
  0xfc0c2]))) (.tip (readKept 785 1
  [0x84e8101052003802ea11d060412d01200c27474181041404402ea11d06040e08405c3a02e0100037400e,
  0x2ea11d060419e00f80ba8474181060ce817e040030001c0184e8e83020bc807e05d423a0c082ae01c01,
  0x1080c27408083f1080c27406102000e8c20321d019008003900240184e810106bc038])))) (.fork (.fork (.fork
  (.tip (readKept 150 2
  [0x4601f81847410103bdd0154740aa0509d020206a4202f9d0160740c606000bc840613a030810000c801c,
  0x40415a8405fba02fc100053e10188e80c23a061030009f807c0613a0404135840651d030813a3a08082,
  0x308e817c0800319080c17405f9d030818005fa1017c04002c8021017508e83020af3a02c0e81880a11d,
  0x70c04402ea11d06041c201080c2740808373080c6740621d030818006ca10188e80c23a06103000d33a,
  0x77c0420308e82020ef007c05d423a0c083b401f018474101076404602ea11d06041c901100ba8474181,
  0xfe80840611d04041f701300ba847418107c803e0309d02020f6807c0613a04041e6740591d0318100,
  0x210184e80d03a05d03])) (.tip (readKept 1143 1
  [0x20bc80820613a040412d84062010007d80820611d04040dd01040c27408081b801f017474101035c009,
  0x1f818474101077003f02001bc0104080063804102e8e82]))) (.tip (readKept 664 2
  [0xaa007c0611d040410e01080c23a08081f2021010007a807c0613a04040e701040ba847418102b8007,
  0xf80c27408083fd080be7405f02]))) (.fork (.fork (.tip (readKept 393 2
  [0x8405f010006cc20309d017e740c106000c9840621d031013a3a0808182e80bf3a061828474101021c013,
  0x310e81780c0028ce80c43a0620284e81010509d0178740bc0509d020209f3a02f0e81980a11d04040e2,
  0x74080830ae80bc3a06e02847410105a9d0188740bc0508e82020afc202f9d0182740bf060014e8405c3a,
  0x309d02020d0c20311d017c740c2060019884062017474101064a1017805d1d04041877405a1d02d0142,
  0x1080be740609d02fc18007fc04102ea11d06041e900f00ba8474181074c03e])) (.tip (readKept 1336 1 [])))
  (.tip (readKept 902 1
  [0x30ce81880c001d801f8184e810103a403f0309d020206a807c0613a04040d2840613a030810001b8006,
  0x8405d1d040414784060ba]))))) (.fork (.fork (.fork (.fork (.tip (readKept 81 2
  [0x6040e28405f1d02f813a3a080819309d028908e8288e8e828802204000609d02f00ba8474181021c011,
  0x320e819009d1d04041463a0640184e8e83020a11d03400c2747418104fa1017c04001e2740b002ea11d,
  0x511d1d051004408001873a054017508e83020b51d03300ba8474181057e10184740c204e8e82020a742,
  0x78740bc0508e82020e9c202f0e817809d1d040419884e813c847413c747413c00f0200064a13a051211d,
  0x840611d030813a3a08083fee80c13a06082847410107a5d01])) (.tip (readKept 1077 1
  [0x4041df00f80ba8474181056a1017ee80bf3a05f8300091807c0613a3a0c081a801f81747410102f0007,
  0x2081747410107f40410308e82020f9007e05d1d]))) (.tip (readKept 616 1
  [0x8ce80c6040013e01100c274080823601f017508e8302076807e0613a04040c900e80ba84741810304011,
  0x8ce80c6040018500e80c2747418105a80440309d1d060416301180c274080828c01f0184e8101050e101,
  0x840613a04041a901080ba3a0808338020817474101065004202ea11d060419200f00ba8474181061e101,
  0x208184e810107fc04202e8e82020f880]))) (.fork (.fork (.tip (readKept 339 1
  [0xfc0ba3a0808076020817474101009c002])) (.tip (readKept 1283 2 [0x7c0613a040405e010c0800108002])))
  (.tip (readKept 851 1
  [0x80015a3a0630184e8e8302091c202fc0800448e817805d423a0c081a8e80c33a06182847410102f0008,
  0x7a740bd0508e82020fe9d03080c27408083e4e80c33a061828474101077e13a050e11d0505d1d0504043,
  0x1d01])))) (.fork (.fork (.fork (.tip (readKept 204 3
  [0x3b0309d02020b8808a0613a040415d01180c274080824e0250184e8e83020489d02f40800218005])) (.tip
  (readKept 1181 1
  [0x7474101044e1017a740bd040010700ec0ba8474181040c04402ea11d06040df84061ba030c100029c022,
  0x40417b8405d3a02fce817e0c002d20208184e8101054003e02ea11d060413a00fc0c274080827202101,
  0xcb807c0611d040419500f00c23a0808326021017474101063e1017ae80bd3a05e03000c680820613a,
  0x8405c3a02e010006d40420308e82020d8007605d423a0c0835c02101000d100820400340e80c13a05f82,
  0x20f1007e0613a04041d501300c23a08083980220184e8101072803e0309d02020e3007c05d1d04041c0,
  0xfc08007c003e0308e82020f600780613a04041e801080c27408083ca01f818474101078c0420308e82,
  0x2101847410107e80410309d02020fc80840611d04041f4]))) (.tip (readKept 726 1
  [0x740611d02f810004c1d0182740bf0508e82020734202fc0800340003]))) (.fork (.fork (.tip (readKept 460
  1 [0x84e810107d803f02001db00fc08006ac03e0308e82020b3808205d423a0c0821601f8184e81010190006,
  0x2081])) (.tip (readKept 1393 2
  [0x3f0308e820200f007c05d423a0c08035080be020001201040ba84741810030004]))) (.tip (readKept 954 1
  [0xf40800068001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 45 1
  [0x4202fc0800220001])) (.tip (readKept 1046 1 [0x4202fc08002a8001]))) (.tip (readKept 588 2
  [0x1f0184e810101ac03d02e8e82020214202f80800094003]))) (.fork (.fork (.tip (readKept 292 1
  [0x4203040800014001])) (.tip (readKept 1250 3
  [0x7c05d1d040412b0118080032c04602000bd00f40800264004]))) (.tip (readKept 810 1
  [0xf80ba847418105861017e040023d080be3a05f02747410102ac003])))) (.fork (.fork (.fork (.tip
  (readKept 183 2 [0x7405c9d02e4142740808363080be020013384e814e847414e747414e01382000464003])) (.tip
  (readKept 1162 1
  [0x1d017c740ba0508e82020d8ba0304e817e0a11d04041a43a068017508e830208cc202fc08002d4004]))) (.tip
  (readKept 696 1
  [0x56020817508e830204f007e0613a3a0c0810801f017508e830203c807e0611d040403d0104080008000f,
  0x8474101045403f0308e8202085007e0613a04040f600fc080034c03f0308e820205980860613a3a0c081,
  0x208184e8101058403e0308e82020a2807e0611d040412600fc0c23a080823c01f81]))) (.fork (.fork (.tip
  (readKept 419 1 [])) (.tip (readKept 1376 1
  [0x3f0308e8202029807c040004c020818474101007a10184740c2040001201040c274741810044005]))) (.tip
  (readKept 926 2
  [0x8000e2740611d03081423a0808192740b80309d1d06040c184e8142847414274741420108200021c011,
  0x3a05f0284741010539d0170740b80508e82020a31d02c00ba847418104fa13a052211d0521d1d0520048,
  0x6161017c04002df09d029108e82a0e8e82a002404000b5427409d423a09f3a3a09f007410002bee80be,
  0x4041d3740621d03101423a0808330740c80309d1d06041923a05c0184e8e83020c39d02e00ba8474181,
  0x7405f1d02f81423a08083fee80bf3a0608284e810107a5d01900613a]))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 112 1
  [0x3e803f02000f7840609d02fc10003980420308e820206300780613a3a0c0815401f8184741010130009,
  0x1e0184e81010510042020012400f80c27408082080210184e8101])) (.tip (readKept 1113 1
  [0x104080054c001]))) (.tip (readKept 641 1 [0x4202fc0800564001]))) (.fork (.fork (.tip (readKept
  362 1 [0x4202fc08000e0001])) (.tip (readKept 1307 1
  [0x7a01f0100058808205d1d04040998405f1d02f810002440410309d1d060402201040ba84741810000009,
  0x2081847410105c610184e80c23a0620300095807c05d1d04040cb00f80ba3a08081]))) (.tip (readKept 876 2
  [0x309d02020b600840611d040413f00fc08003bc0440308e820205e007e04000ce01f01847410100c8009,
  0x1f0184e8101076803e02001d900f808006a8042])))) (.fork (.fork (.fork (.tip (readKept 233 1
  [0x84e8e83020bc808c0613a040414801100ba847418104b403a0309d1d0604105840623a03101000374008,
  0x4202f1d01780800391080bf02001b600f00c274080835e02201])) (.tip (readKept 1213 1
  [0x4202fc08005e4001]))) (.tip (readKept 755 1 [0x4202fc0800510001]))) (.fork (.tip (readKept 498 1
  [0x1040c27474181041e10182e80c63a0628300081c20309d0188740c206000df00f80c27474181029c012,
  0x84e810106c210182e80bf3a05f03000d700840613a3a0c0832e0210184e8101064c0480309d1d0604169,
  0x7e05d1d04041e500fc0c27408083c40220184e8101073004402e8e82020e5007c0613a3a0c0836a02101,
  0x7c0613a04041fa01080c27408083e801f0184e810107b003c02e8e82020f400])) (.tip (readKept 990 1
  [0x1080c2740808260020817474101041003f02e8e820207d008405d423a0c081540208184e81010140006,
  0x8405d1d0404144])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 5 1
  [0x2081847410100f004102e8e8202018807e0611d040401f01040800034004])) (.tip (readKept 1007 1
  [0xa802081000e700780611d04041c800f40c23a080838a02081000de00840613a040419e01040800638008,
  0x1f81000ee807e04003]))) (.tip (readKept 533 2
  [0x84e8e83020a100880613a3a0c0827c01e017508e8302071007e05d1d04040c900fc0ba8474181021c00e,
  0x3a06102000c3807005d423a0c082d4022017508e83020af808205d1d040414e01100ba3a080828c02201,
  0x2081747410107fc0410308e82020f4807c05d1d04041988405f3a02f8e817c0c00324e80c2]))) (.fork (.fork
  (.tip (readKept 254 1 [0x4202fc08005ac001])) (.tip (readKept 1227 1
  [0x420308e8202080c202f8e817c0800194740be02000c501040c27474181017c004]))) (.tip (readKept 779 2
  [0x70740bc04e8e820209180820611d04040ef740611d03081427408081a9080bc740611d02f818002f0011,
  0x2f8e817c0800364740c2020018c8405f1d02f810005f8e81700611d040415a8405f1d02f810004fe101,
  0x84740be06001df01080ba847418107680420308e82020ec807c05d423a0c0839201f017508e83020e142,
  0x420311d017c740c206001fd00f80c23a08083ee01f017508e83020f94202f1d01])))) (.fork (.fork (.fork
  (.tip (readKept 145 1 [0x3a02fc08003b0001])) (.tip (readKept 1135 1 [0x1d02fc08005a8001]))) (.tip
  (readKept 659 1
  [0x305d018208003fce80c20309d02020aa00820613a3a0c081f3080c1740608200073c202fc0800224005, 0x42])))
  (.fork (.fork (.tip (readKept 386 1
  [0x20a2007e0613a04040ea01080ba3a08081d00210184e8101034004102e8e82020614203080800238006,
  0x4202e8e82])) (.tip (readKept 1334 1 []))) (.tip (readKept 897 3
  [0x309d020208000980611d04040fe00f408003d003c0308e820207080740611d040409a00e8080020c007,
  0xf00800500043]))))) (.fork (.fork (.fork (.fork (.tip (readKept 75 1 [0x4202fc080061c001])) (.tip
  (readKept 1069 1
  [0x68740b804e8e820209180820611d04040ef740651d03281427408081a9080ba740611d02f018002f0016,
  0x2f810005f803e02ea11d060415e740611d02d81423a08082b5080bf020014f8405f1d02f810004fe101,
  0x6041c300f80ba8474181070a1017c740be04001b28405f1d02f8100069a10184740c2040018c8405f1d,
  0x6001df00f80c23a08083bc021017508e83020ed00840611d04041d900f80ba8474181072403e02ea11d,
  0x420319d017c740c406001fd00f80c23a08083ee01d017508e83020f94202e9d0184740bc]))) (.tip (readKept 609
  1 [0x1d018c740be04001308405f81000753a030ce817e0a11d04040e63a06201747410102a8004]))) (.fork (.fork
  (.tip (readKept 318 1
  [0x3a0608284e8101027403f0309d0202038c202fc080018c0410309d1d060402901040c274741810028005,
  0xe80c1])) (.tip (readKept 1272 1 [0x2101747410104ac03e02000cb01040800264003]))) (.tip (readKept
  843 1 [0x2201847410104c210182740c204000e601100c2747418102a8003])))) (.fork (.fork (.fork (.tip
  (readKept 201 1
  [0xe001f0184e8e8302070ba0308e817c0800148740bf020009000e80c23a08080fc0230184741010184009,
  0x3c0309d1d06041568405f1d02f810004000440309d1d06040fe840633a02e8e81980c001])) (.tip (readKept 1178
  2 [0x209f1d02a00c23a08081c5080bd3a05e8200064c20318e818c09d1d04040c13a05d018474101021c012,
  0x3a08082bf080c33a06182000a7420330e8198080028ce80c43a0620284e81010509d0198740cc0509d02,
  0x25080c63a063027474101061dd0184740c20509d02020c2ba0318e812c0a11d040416a740611d0338142,
  0x8205d423a0c083d201d017508e83020e9c202f808006a610174740ba04001988405d1d02e813a3a08083,
  0x1080c33a06182000ff80]))) (.tip (readKept 720 1
  [0x21018a740ca04e8e82020d8c20308e817c09d1d04041a48405f81000951d02880c274741810464004]))) (.fork
  (.fork (.tip (readKept 454 1
  [0x3f08e827c01f02000ad1d02f00c27474181048ce818805d423a0c081a8e80bf3a05e82847410102f0008,
  0x3a0304e81860a11d04041fd7405f9d02fc1427408083e4e80bf3a05e828474101077e1017e04003])) (.tip
  (readKept 1387 1 [0x4202fc0800020001]))) (.tip (readKept 947 3
  [0x20015d00f00c23a08082560230100093808c05d1d04040bf01100c23a080812201d0184e81010000008,
  0x46020017a00f808005c4042])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 26 1
  [0x23c03f0309d1d060408884060810001c42030408000d803f02ea11d060402900fc0ba84741810028006,
  0x1d0304080])) (.tip (readKept 1038 1 [0x4202fc0800210001]))) (.tip (readKept 582 1
  [0x104080014c03d0309d020200d007c0611d040401200f40ba3a080802201f8184e81010030005]))) (.fork (.fork
  (.tip (readKept 277 1 [])) (.tip (readKept 1247 1
  [0xf80ba847418106c61017e04002b6e80c43a0620284741010464003]))) (.tip (readKept 805 1
  [0x40409701080ba3a0808103080bf7405f820003c420314e817e09d1d04040738405f9d02fc100016800b,
  0x309d020209e007c0613a04040d100fc0c27474181030e10186740bf04000ad8405f8100054807c05d1d,
  0x8405e9d030410007f0041])))) (.fork (.fork (.fork (.tip (readKept 172 1
  [0x3040800635d017e740c1040016901040ba8474181040c03f02ea11d06040df8405fba02fc100029c00b,
  0x7e0611d04041e200f80c2740808395080c27406102000da808205d423a0c0835d080bf7405f82000cbba,
  0x420309d02020f400])) (.tip (readKept 1157 1
  [0x840611d040416b7405f1d02f81000550041020011a00f80c23a080821c021017474101033c005]))) (.tip
  (readKept 686 1 [0x4202fc080022c001]))) (.fork (.fork (.tip (readKept 413 2
  [0x8604003d60220184e810107200460200148010808003b8004])) (.tip (readKept 1356 3
  [0x4502e8e82020b8807605d1d040415d00e80ba3a080824e01b017508e8302048ba02f4080015c005]))) (.tip
  (readKept 920 1
  [0x84e8e83020bc80840613a040414801100ba847418104b403e0309d1d0604105840623a03101000374008,
  0x4202fc080074610178e80bc04001c800f00c274080835e02201]))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 103 1 [0x4202fc0800024001])) (.tip (readKept 1098 1 [0x2101747410103b0001]))) (.tip
  (readKept 632 1
  [0x2f8100077e1017e04002fc740bc0308e82020ad4202f8e817c09d1d04041238405f1d02f810002f0006,
  0x210184740c204001fd8405f1d]))) (.fork (.fork (.tip (readKept 358 2
  [0x4040ef8405a1d031013a3a08081a80220184e8e830205e007c0611d040406900f80c2747418100c8021,
  0x53c0420309d1d060413f01080ba3a080826ae80c83a064028474101048c04102e8e820208b807c0613a,
  0xf001f0184e810105d40430309d1d0604174840611d02f810005b0e81900613a040415a00f80c27474181,
  0x540220184e8e83020d3007c0613a3a0c0831801f01847410106240440309d1d060417e00f80ba3a08082,
  0x87080c6740641d0318180070804202001bb01200c2747418106c9d017c740be04001ad00f80c27408083,
  0x4041e68405e3a02d0e81700c003b401e0184e8101076610188e80c83a06203000e4c202f9d018408003,
  0x440309d02020fbc20319d0188740be06001f200f80ba3a08083dae80ba3a05d02000f3808405d1d])) (.tip
  (readKept 1303 1 [0x208184741010000001]))) (.tip (readKept 868 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 229 1
  [0x40413401100c27408082620220184e8e830208cc202f5d017e740c2060010b01080ba847418102e000f,
  0xee01f0184e810105c804102e8e82020b7007e0613a040415b00f80c27408082a601e01000a6807c05d1d,
  0x3e02001e400fc080076003f0309d02020e3807e05d1d04041b100f80c27408082])) (.tip (readKept 1199 1
  [0xfc0c27408083cb080c27406102000dac20305d018208002d2020817508e8302081c202fc080029c005]))) (.tip
  (readKept 748 2
  [0xf80c27408083780220184e810106380420309d02020c0807c05d1d040414800f00ba8474181035c00b,
  0xd6021017474101078403f0309d02020ee80840613a04041ce01180c2747418107200460309d1d06041c5,
  0xfc0ba3a08083]))) (.fork (.tip (readKept 493 1
  [0x20b4ba0308e81840800275080c1740641d031c180040dd0182740c104000df01040c27474181029c011,
  0x6e9d017e740bf04001ae010c0c27474181065c03f0309d1d060418d00fc0ba3a08082f60258184e8e83,
  0x3a08083ca01f8184e8101078804202e8e82020ea808405d1d04041ca01080ba3a080838c0208184e8101,
  0x3f02e8e82020fc807c05d1d04041e800f40ba])) (.tip (readKept 982 1 [0x4202fc0800134001])))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 14 1 [0x8405f810001e420304080007c002]))
  (.tip (readKept 1026 1
  [0x7405b1d02d81423a080820b080c43a05a0274741010381d018c740ca0509d020206ec202fc080031c00e,
  0x318e81940a11d04041798405f9d030c13a3a08082af080c4740651d03181800520e81a005d1d040412d,
  0x74740b60509d02020e43a02e8e816c080035f080b83a06c027474101067a1017c740c604e8e82020c1ba,
  0x420309d017c740bc06001f83a05e0184e81010745d01]))) (.tip (readKept 567 1 [0x4202fc080052c001])))
  (.fork (.fork (.tip (readKept 262 1
  [0x3a08082a602101847410104c61018ce80c43a061030008c808205d423a0c0821601f0184e8101019000f,
  0x840611d040417700f80c23a08082ec01f01847410105c80410309d02020b7007e0611d040415b01080c2,
  0x840613a04041f600f8080076c03e02001d600fc0c23a080838e01f01000d580])) (.tip (readKept 1236 2
  [0x7e0611d040417101040c23a08082bb080be020012b840611d03081000244004]))) (.tip (readKept 790 1
  [0x4202fc08001dc001])))) (.fork (.fork (.fork (.tip (readKept 156 1
  [0x3a05f8284e8101041e1017a740b904e8e82020819d02e00ba3a08081bee80b93a05e8284e8101029c01f,
  0x880613a040418d740590184e810105a61017e04002a4e80c13a060820009c80820613a3a0c0826ce80bf,
  0x4041ae00f80ba84741810695d0170740bc0509d02020cb808405d1d040419100f00ba8474181063dd01,
  0x2f8100071803f0309d1d06041ba7405e1d032014274080836a01f0184e8e83020d84202f8e818c09d1d,
  0x6041e300f80c274741810789d017e740bf04001d501080c274741810731d0168740bc04001ca7405f1d,
  0xf80ba3a08083dc01f8184e8e83020f63a0330e818808003d1080c5740631d0304180079403e0309d1d,
  0x1f0184e8e83020fd3a0304e818208003f201f81747410107d403e0309d1d06041f4])) (.tip (readKept 1148 2
  [0x40417701080c27408082ce01f0184e8101054c042020014d01080ba3a080826801f0184e810104c4007,
  0x3f02e8e82020fb007c0613a]))) (.tip (readKept 668 1 [0x7e04001b601f8184e81010300002]))) (.fork
  (.fork (.tip (readKept 404 1
  [0x3a05c0184e8e83020713a02fce817e0a13a04040c93a062017508e83020609d02f80c27474181021c010,
  0x60415f740609d030414274080829ce80c43a0620284e8101051a13a051211d0511d1d0510044080013e,
  0x24740c402ea11d060418784e81428474142747414201082000614e81680613a3a0c082d4740c40309d1d,
  0x7408083ff080be3a05f027474101074dd01820400342e80be3a05f0284e81010660e817805d423a0c083,
  0x740609d0304142])) (.tip (readKept 1339 1
  [0xf40ba847418106c5d018c740c60508e820208cc202fc0800390003]))) (.tip (readKept 909 1
  [0x3c02e8e82020c2807805d1d040413e01100ba3a080812601f8184e8101021c004]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 91 1 [0x4202fc0800114001])) (.tip (readKept 1089 1
  [0x1080ba3a0808290e80c23a0610200096c202fc080043403e02ea11d060410501080c274741810374008,
  0x7c0613a3a0c0839001f01747410106bc04202ea11d0604179]))) (.tip (readKept 620 1
  [0x208184e81010550001]))) (.fork (.fork (.tip (readKept 345 1
  [0x3a05f8200088ba02f0e81880a11d04041058405e1d02f013a3a08081c0e80c83a0620284e81010374014,
  0x3201423a08082f3080c13a060827474101055dd0198740b40400148840621d032013a3a080825ae80c1,
  0x74080836d080bc7405e1d02f018006be10190740c804e8e82020cf420308e818409d1d0404183740621d,
  0x509d02020e8ba02b0e81900a13a04041c87405d1d031814274080838a740bf02001bd740609d02fc142,
  0x2f9d0178740c206001f8740611d02f810007cdd018c740ba04001eb7405e1d03101000785d0176740c1, 0x42]))
  (.tip (readKept 1291 2
  [0x7c05d1d040413401080c27408082620210184e8e830208cc202f8e8184080021601f0174741010190006,
  0x3f02e8e82020d880]))) (.tip (readKept 856 1 [0x4202fc0800334001])))) (.fork (.fork (.fork (.tip
  (readKept 207 1 [0x110080055403a02000c400f40c23a080818001e0184e81010094004])) (.tip (readKept 1190
  1 [0x7e05d1d04041e700fc0ba3a08083b40208184e8e83020ad3a0308e818408001a80208184e810102f0007,
  0x1f8184e810107f403f02e8e82020f900]))) (.tip (readKept 732 1 [0x4202fc080050c001]))) (.fork (.tip
  (readKept 476 1
  [0x840613a040411800ec0c274080821d080c43a0620200065007e0613a3a0c080be01e0184e810100ac007,
  0x7e040039601e8184e8e83020aa00])) (.tip (readKept 961 1
  [0x2081000e600820611d04041b500fc080064c003])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 60 1 [0xf80800450001])) (.tip (readKept 1054 1 [0x4202fc08001a0001]))) (.tip (readKept
  599 1 [0x304e818e0c001940210184e8e8302050008405d1d040408901080c23a08080b801f0184e810100ac00d,
  0x84e8e83020aa00740613a040410e00f80c23a080820201f017474101039c0420309d1d06040d6840613a,
  0xf80ba3a08083fc01f81000d6007e04002da01c81]))) (.fork (.fork (.tip (readKept 300 1
  [0x820613a040403601040c23a080806b080c1020002101040800050004])) (.tip (readKept 1261 1
  [0x208184e81010044001]))) (.tip (readKept 819 2
  [0x1d0184740c20400130740609d03041423a08081cd080be02000c63a06201747410102a8004])))) (.fork (.fork
  (.fork (.tip (readKept 187 3
  [0x308e820206580940613a3a0c08123080bd3a05e8200043008c0611d040408001180ba847418100a800e,
  0x20b880840613a040415d010c080052804c0308e820209d80880613a3a0c082560230184e8101049c034,
  0x980611d040419b00f40c23a08082fa0260184e810105e803e0309d02])) (.tip (readKept 1168 1
  [0x8405f3a02f8e81780c00398740bf02001957405f9d02f41423a08082d2e80c13a061828474101029c005,
  0x420305d0182740c206001ec]))) (.tip (readKept 704 1
  [0x1040c2740808073080bf020003401040c2747418100a0003]))) (.fork (.fork (.tip (readKept 428 2
  [0x6ae80b43a05a028474101048c0410309d0202077c20328e81c409d1d04040d400f80c2747418100c8018,
  0x3a05f03000af3a02f8e81840a13a040415a01040c27474181053c03c0309d1d060413f01080ba3a08082,
  0xe1007c05d1d04041b900e80c2747418106c803c0309d1d06041a600fc0c2747418105fa1017ce80be,
  0xed00840613a04041d98405f3a02e8e81780c00393080be7405e1d02f8180070e1017ce80bc3a05f03,
  0x6001f201080ba3a08083da021017474101079803e0309d1d06041df00f80c27408083bd080c27406102,
  0x3e0309d02020fbc202f1d0170740b4])) (.tip (readKept 1379 2
  [0x3d020001e00e80c27408080340218184e81010030003]))) (.tip (readKept 932 2
  [0x7c0611d040419000f80c23a080829801d0184e810105200440309d1d060410500e00c27474181035c012,
  0x6001c500f80c23a080837c01e01847410106f004202001b800f80c23a080836801e017508e83020cf00,
  0x3a08083ba024018474101075004202001cf00f00c23a080839d080d23a06902000e4420331d018c740ca,
  0x3e0309d02020f9807a0613a04041eb01200c2]))))) (.fork (.fork (.fork (.fork (.tip (readKept 124 1
  [0x4202fc080006c001])) (.tip (readKept 1120 1 [0x4202fc08003b4001]))) (.tip (readKept 647 1
  [0x4202fc08004c8001]))) (.fork (.fork (.tip (readKept 374 2
  [0x4041c700f80c27408082e401f0184e8101054c041020014d00fc0ba3a08082680208184e810104c4009,
  0x4102e8e82020fb007e04003c801f81000ec007e0613a])) (.tip (readKept 1312 2
  [0x1f017474101055804102e8e8202071807c05d1d040404401100800040004]))) (.tip (readKept 885 1
  [0xd89d02fc080068dd0184740be040012c7405f1d0318142740808232e80c23a05f02847410102e0006,
  0x7405f1d030810007da1017ee80c13a05f03])))) (.fork (.fork (.fork (.tip (readKept 236 1
  [0x3e0200118010c0800438002])) (.tip (readKept 1216 2 [0x7c05d1d0404154010408002ec002]))) (.tip
  (readKept 764 1 [0x4202fc0800338001]))) (.fork (.tip (readKept 506 1
  [0x304e8182080030a01f8184e8e83020b54202fdd0182080027c01f817508e8302060ba02fc080024c006,
  0x4102e8e82020e9ba])) (.tip (readKept 999 1
  [0x4102e8e82020e99d0304080061403f0309d1d060416a00fc0ba84741810304004]))))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 2 1 [])) (.tip (readKept 1004 1
  [0x3a05f028474101056a1017e740c104e8e8202091ba02f0e81780a13a04040d48405f9d030410002f0008,
  0x840609d02fc10007f404202ea11d06041f28405f9d0304100077e1017e0400364e80be]))) (.tip (readKept 522 1
  [0x5b003f0309d1d060415a00fc08004d5d017c740be04000d400fc0c27408081780208184e810100c8009,
  0x410309d02020fe808205d1d04041f201040ba3a08083ce020817474101]))) (.fork (.fork (.tip (readKept 246
  1 [0x840611d040415400f80800460002])) (.tip (readKept 1226 1
  [0x6401f0184e810104600440309d0202087007e0613a04040fd00f80c23a080819e0220184e810100ac00a,
  0x4202e8e82020ff0082040039601f0184e810105ac0460309d1d060415401080ba3a08082]))) (.tip (readKept 772
  2 [0x7474181048c03e020011d00e80ba8474181035003a0308e820205e007e04000ce01f01847410100c800d,
  0x4041df00f80c274080839201f0184e8101070803e0308e82020d94202f1d0178740bc060015a00f00c2,
  0x2201847410107f40420309d02020f900780611d])))) (.fork (.fork (.fork (.tip (readKept 137 1
  [0xfc0ba3a080828e0210184e810104a403f0309d02020841d02f808003b0004])) (.tip (readKept 1130 2
  [0x7508e830209f4202d0e816808001c401e818474101032403e0309d1d06040c18405e9d02f4100021c011,
  0x60016a840643a0308e818c0c002be021818474101053804c0308e82020a3008805d423a0c0828402701,
  0xe80c23a080833001d0184e8e83020c9008c0613a3a0c0830e026017508e83020c2c20299d0178740ae,
  0x2181847410107fc0410309d02020f480840613a04041d3]))) (.tip (readKept 655 2
  [0x1080c27408082ac01f817474101040003f0309d0202071807e04000cc0210184e81010110005]))) (.fork (.fork
  (.tip (readKept 385 1
  [0x309d0202085008405d423a0c08157080c274061020004f420309d018408000f201f0184e810100f4007,
  0x420309d020208aba02fc080043003e])) (.tip (readKept 1322 1
  [0x40417701100ba3a08082b2021017474101054c03e0308e82020a580880611d040413401040800230007,
  0x3f02e8e82020e3807c05d1d]))) (.tip (readKept 894 1
  [0x4402ea11d06041fe740621d03101423a08082a8022017508e8302073c202fc080026c004]))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 72 1 [0x4202fc08002e4001])) (.tip (readKept 1065 1
  [0x82040022a01f810008500820613a040409e00fc0c23a08081140208184e810101e4005]))) (.tip (readKept 606
  1 [0x3a08081fc740bd0308e82020784203040ba3a08081c3080c3020007e8405e8100030c202fc080012c008,
  0x4203080ba3a08082ac740c10308e82020804202f80ba]))) (.fork (.fork (.tip (readKept 309 1
  [0x4202fc08000f0001])) (.tip (readKept 1271 1
  [0x40410e00fc0ba84741810329d017c740be04000a0840613a0304e81820c000be02101847410100ac006,
  0x1f810009700840611d]))) (.tip (readKept 823 2
  [0xbee80bc3a05e0284e81010509d0184740be040011b01080ba3a08081e3080c23a0610274741010304009,
  0xd3080c63a063027474101061dd0188740c40509d02020c280840611d040416f7405f1d02f81423a08082,
  0x7e05d423a0c083])))) (.fork (.fork (.fork (.tip (readKept 198 3
  [0xb8c20309d017e740c3060015d840631d0318100049e1017a0400144e80be3a0650284741010244005,
  0x21017ce80c13a05e83])) (.tip (readKept 1175 2
  [0xd40210184e8e83020af80780613a04041463a06201000a1008805d423a0c0818201f0184e810101b000d,
  0x7c05d1d04041b301080ba3a080833801f817474101065210178e80b83a05c03000c2808c0613a3a0c082,
  0x1080ba3a08083e202081747410107a403e02e8e82020e980]))) (.tip (readKept 717 1
  [0x840671d033813a3a080820ae80c43a0620284e81010381d0168740b40508e820206ec202fc080032000e,
  0x2d0e816809d1d04041797405f9d02fc1427408082ae019017508e83020a43a02d0e81680a13a040412d,
  0x98740cc0508e82020e4009805d423a0c0835ee80b83a05c0284e81010679d017c740be0509d02020c1c2,
  0x8405d423a0c083f0e80c23a0610284741010745d01]))) (.fork (.fork (.tip (readKept 451 1
  [0x7405f9d03041427408082b4e80c13a060828474101048ce817805d1d04040d401040c2747418102f0008,
  0x3f0309d1d06041fd7406101000f94202fc080079c0410309d1d06041df])) (.tip (readKept 1385 1
  [0x7c0611d040401a00f80c27408080220208184741010030003]))) (.tip (readKept 946 1
  [0x4202e8e82020ff00840613a3a0c082a801f0184e810103e404202e8e8202073ba02fc08002b8005])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 25 1 [])) (.tip (readKept 1034 1
  [0x3ea10182740bf04000e600f80c2747418102a803f0308e8202028007e0611d040404c00fc08000cc009,
  0x1f0184e8101051003e0308e8202098008204002480208184e8101]))) (.tip (readKept 576 1
  [0x7e0613a040417101040c27408082ba0210184e8e83020489d02fc0800174004]))) (.fork (.fork (.tip
  (readKept 274 2 [0x3f0309d02020d8ba03080800464002])) (.tip (readKept 1244 1
  [0x1f0184e810105580420309d020207f008605d1d04040f000fc0c27408081c201f8174741010290005]))) (.tip
  (readKept 801 1
  [0x2061807e0611d04040ba01040c27408080f0020817508e8302039807c04000c001f0184e81010168008,
  0x3f020013c010808003440430308e82])))) (.fork (.fork (.fork (.tip (readKept 167 1
  [0x74741010521d0190740c8040012d00e00ba84741810415d0178740bc04000e001200c27474181037400d,
  0x7005d1d04041af740641d03201000679d0184740c2040018301200ba847418105e4e818204002ae02401,
  0x3e02e8e82020fc007c0613a3a0c083a201c0184e8e83020e400])) (.tip (readKept 1156 1
  [0x1602101747410103e1d0182740c104000e4840613a0304e81820c001b5080c23a06102747410102e0014,
  0x209a3a0308e81840800262021017508e83020963a02d8e816c0a11d04041197405d1d02e81427408082,
  0x2ea11d060416e740611d0308100059e10184e80bc3a05f03000a9808205d423a0c0829601f017508e83,
  0x10c0ba847418106c404102ea11d06041a300fc08006121017e740bf040017f8405f1d02f810005dc041,
  0xf40ba847418107da1017ee80c104001c7]))) (.tip (readKept 680 1 [0x4202fc0800274001]))) (.fork
  (.fork (.tip (readKept 410 2
  [0x40419001080c274080831c01f0184e8101060403e020017c01080c27408082980220174741010520011,
  0x3a0c083900190184e8e83020e280880613a04041bc840643a032010006780420309d02020cc807c0613a,
  0x309d02020f5008405d1d04041e100f40c27408083ba01e0184e810107500420309d02020e700740613a,
  0x2101747410107ac042])) (.tip (readKept 1350 1
  [0x3f0309d02020ff4202fdd017e08002a802081847410103e403f0309d0202073c202fc0800358005]))) (.tip
  (readKept 917 1
  [0xec020818474101071c03f0308e82020bf80780611d040417701180c23a08082a60208184e8101052c006,
  0xfc0c27408083]))))) (.fork (.fork (.fork (.fork (.tip (readKept 98 2
  [0x208184e8101030c03e0200097010808002061018404000e601f0174741010168005])) (.tip (readKept 1096 1
  [0x4202fc0800238001]))) (.tip (readKept 629 1 [0x4202fc080046c001]))) (.fork (.fork (.tip
  (readKept 355 1 [0x1040c274080838a021018474101035c002])) (.tip (readKept 1302 1 []))) (.tip
  (readKept 865 6 [0x1080ba02000c000f80c23a08080d60218184e81010108003])))) (.fork (.fork (.fork
  (.tip (readKept 227 1 [0x4202fc08005a0001])) (.tip (readKept 1197 2
  [0x1040c23a080838a01f81000c7008405d1d04040d701040800298004]))) (.tip (readKept 747 1
  [0xea80840613a3a0c08398e80bc0309d02020da9d03080c27408082d2e80bf3a05f8284e8101029c008,
  0x3f0309d1d06041ec84060ba0304100079403f0309d1d06041e27405f81]))) (.fork (.tip (readKept 491 2
  [0x209aba02d8e816c0a11d04041233a05001747410103500360309d1d06040bc00f80c2747418100c8012,
  0x820613a3a0c082e8e80bc3a05e02000b63a02b8e815c0a13a040415a01040c27474181053c04202e8e82,
  0xbee80c23a06102000e1007c05d1d04041b900f00c2747418106ca1017c040035a01f0184e8e83020c600,
  0x4a0309d1d06041fd740641d032010007c804202e8e82020f3006c0613a3a0c083])) (.tip (readKept 976 1
  [0x4202fc08002ac001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 13 1 []))
  (.tip (readKept 1020 2
  [0x7508e830209f4202f0e817808001c401f818474101032403e0309d1d06040c18405f9d02fc100021c00f,
  0x7508e83020c2c202d9d017c740b8060016a3a06101000af80820611d040414e01100c23a080828c02201,
  0x308e82020ff80840613a04041d300f80c23a080833001f0184e8e83020c900840613a3a0c0830e02301, 0x41])))
  (.tip (readKept 564 1 []))) (.fork (.fork (.tip (readKept 260 1
  [0x108080055403e020006b01080c23a08080bc01f0184e81010094004])) (.tip (readKept 1233 2
  [0x3e02e8e82020ab00840611d040410000e80c23a08081e0021817474101038c004]))) (.tip (readKept 786 1
  [0x1080c23a08082e401f018474101054c03e0308e8202098808405d423a0c0821601f0184e8101019000a,
  0x108080076c04202001d600f808006ac03e0308e82020bb80840611d0404176])))) (.fork (.fork (.fork (.tip
  (readKept 152 1
  [0x308e820209b007c05d1d0404113840611d0308100041c04402ea11d060410301040ba8474181037c013,
  0x7e0611d040419500f80ba3a080831e740c4020018d01040c23a0808317080c5740631d02fc18005a403f,
  0x70610188e80c404001b501040ba847418106b804202e8e82020d2807c0400345080c13a06082000cb80,
  0x208184e810107e403f0309d02020f280820611d04041e300f8080])) (.tip (readKept 1147 1
  [0x1040ba847418105e403e02e8e82020a41d030408004b404202ea11d060410501040c274741810374007,
  0x1f8184e8e83020e4007e05d1d04041af]))) (.tip (readKept 667 6
  [0x4040fe01180ba3a08081e00218184e8101038c03e0309d020207080840613a04040ac010c0800294008,
  0x1d0184e8101055804302e8e820208000880613a]))) (.fork (.fork (.tip (readKept 400 2
  [0x2ea11d06041a500fc0c2740808340020817508e83020c7807e05d1d04041667405f9d02fc1000548010,
  0x4001c600f80ba84741810701d0190740c40509d02020da807c0613a3a0c083600208184e810106a003c,
  0x84e8e83020fa007c05d1d04041ee3a05e01000f4007e0613a04041e000f80c2747418107321017ce80c2,
  0x7c0613a3a0c083f402101])) (.tip (readKept 1337 1 [0xf80800040001]))) (.tip (readKept 907 1
  [0x4202fc0800234001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 83 1 [])) (.tip (readKept
  1083 1 [0x8474101078a1017ce80be04001b58405f81000cbc202f9d017e740bf060016900f80ba8474181040c006,
  0x1040c27408083ca02081]))) (.tip (readKept 619 1
  [0x79003d020014d00f40ba3a08082680218184e810104c61017ee80bf040010b01040ba847418102e0007,
  0x7e05d1d04041f600fc080]))) (.fork (.fork (.tip (readKept 342 1
  [0x740a1423a0a13a3a0a10084100020709d028508e8284e8e827c01f040006f9d03080c27474181029c01d,
  0x20c6c202fc080059a1017e740bf04e8e820209cba02fce817e0a13a04041363a0610184e8e8302083c2,
  0x3100c23a080834a740c40309d1d06041978405f1d02f81000644e81900611d040418f3a0620184e8e83,
  0x740808374740b40309d1d06041b5740611d030814274080836109d027f08e8282e8e828602284000d71d,
  0xaae80be3a05f0284e8101073210188740bc04e8e82020e5420308e818409d1d04041c6740609d0304142,
  0x3a06202747410107a1d0184740c20509d02020f1ba02fce817e0a13a04041e2840609d030413a3a08083,
  0x304e818208003eae80c23a0610284e810107d210184740c204001ee740609d03041427408083d9080bc,
  0xe80c23a0610284e810107ea1017e740bf04e8e82020fcc2])) (.tip (readKept 1286 1
  [0xf80ba847418106c5d0188740c40508e820208cc202fc0800368003]))) (.tip (readKept 853 1
  [0x508e82020b4ba030ce81860a13a04041037405f9d02fc1427408081bee80bd3a05f828474101029c018,
  0x2fce817e0a11d04041973a05f01000ca808e0613a3a0c0831ee80c23a0610284741010635d0182740c1,
  0x3a080836b080c23a06102000d83a0308e81840a13a04041ae01080c2747418106940420308e82020cd3a,
  0xfc0ba84741810755d0184740ba04001cc00f00ba8474181072803e0309d1d06041c0740621d0310142,
  0x8805d423a0c083d001f817508e83020f2c20304e818208003c7080bf7405f82000f100820611d04041e0,
  0x8405e1d02f010007d21017ee80bf3a06103000f600])))) (.fork (.fork (.fork (.tip (readKept 206 2
  [0x308e820207f007a04001e801d0184e810103c003c0308e820207080680611d040409a00e8080020c008,
  0x7804002800218184e81010400048])) (.tip (readKept 1189 2
  [0x8205d1d04041e97405e1d02f010006140420309d1d060415f740611d03101000508004]))) (.tip (readKept 729
  1 [0x210184e8101061403e0308e82020b50084040028c0210184e810104f8004]))) (.fork (.fork (.tip
  (readKept 463 1
  [0x747418106d61017e040035c01f8184e8e83020b4c202fdd017c740bf060010300fc0c27474181029c009,
  0xfc0c27408083d802081747410107940410309d02020f100840613a04041cc00f80c2])) (.tip (readKept 1396 1
  []))) (.tip (readKept 960 1 [0x4202fc0800568001])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 47 1
  [0x7508e8302027807e05d423a0c0808f080c13a0608200022c20304e81820800068020818474101004c006,
  0x1040c23a08083f601f81])) (.tip (readKept 1047 2 [0x7c05d1d040412100fc0800194002]))) (.tip
  (readKept 591 1 [0xf40800008001]))) (.fork (.fork (.tip (readKept 298 1
  [0x8405f8100018c202fc0800038002])) (.tip (readKept 1258 1 [0x4202fc080000c001]))) (.tip (readKept
  813 1 [0x2097807c0611d040412901080c2740808251080c274061020009080820611d04040e900f80800270006,
  0x3e0309d02])))) (.fork (.fork (.fork (.tip (readKept 186 1 [0x1d02fc0800418001])) (.tip (readKept
  1165 3 [0x7508e830204a420328e8194080012201d01747410102000460309d1d060404901300ba84741810000013,
  0x980611d040410f00880ba3a080819601d0184e8e830205f806805d1d04040bd010c0ba3a080813201f81,
  0x308e82020b880840611d040415d00e80ba3a0808271080b8740651d030818004ac0460308e820209380,
  0x4c02e8e82020cd807a05d1d040417d01180c23a08082f401e81747410105cc03e]))) (.tip (readKept 698 1
  [0x40409700f80c2740808102020817508e830203c3a02f0e817c0a13a040407301080ba8474181016800a,
  0x2ea11d06041fc00fc0c23a0808278021018474101034403e02ea11d06040ad8405f810005080840613a, 0x42])))
  (.fork (.fork (.tip (readKept 425 2
  [0x3a0660284e810103880430309d1d06040c97405b1d02d81423a0808182e80c33a0618284e8101021c012,
  0x7a0613a3a0c0829c01a0184e8e83020a34202f0e815809d1d04041428405a1d02d013a3a080827ce80cc,
  0x740a11d04041878405d1d036813a3a080830ae80cc3a0680284e810105a9d0164740b60509d02020af80,
  0x3a05f03000f4c20309d0194740c806001d301180c274741810661d018c740c60508e82020c93a02e8e81,
  0x1e8184e8e83020ffc202f808007c61017ee80bd])) (.tip (readKept 1378 1
  [0x7a0611d040401a0104080005c002]))) (.tip (readKept 929 1
  [0x40415e84e8139847413b747413d00dc2000568e81680613a3a0c08246e80bc3a05d02847410102f000b,
  0x77e1017ee80bf04001de7405f0184e8101070dd017e740bf0508e82020d34202fc08005d5d017c0613a,
  0x3a0310e818c0a11d04041fd740609d02fc1427408083e4e80bc3a05d028474101]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 115 1 [0x1080c27408082c3080bf02000b401080c2747418102ac003])) (.tip
  (readKept 1117 1 [0x1f8184e81010550001]))) (.tip (readKept 644 1 [0x4202fc0800280001]))) (.fork
  (.fork (.tip (readKept 371 1
  [0x7405e9d03041427408082d2740c202e8e82020819d02f00ba3a08081bee80be3a05f0284e8101029c00d,
  0x728e81900613a04041b53a06201747410106b9d017c740be0509d02020cbba0308e81840a13a040418d,
  0x8405f81000fcba0310e818808003d1080c1740609d02f8180079403f0309d1d06041e27405e1d02f0100])) (.tip
  (readKept 1309 1 [0x4202fc080033c001]))) (.tip (readKept 882 1
  [0x3a06203000a4420308e818409d1d040412d7405d1d02e81423a080820ae80c23a0610284e81010374008,
  0x21017e04003c2e80be3a05f0284e810107221017c740be04001af3a06201847410105e610184e80c6])))) (.fork
  (.fork (.fork (.tip (readKept 234 1
  [0xfc0c23a08082ec01f018474101059c0440308e82020a9807c05d423a0c082160210184e8101019000a,
  0xfc080076c0410308e82020e38084040035602101000c500880611d0404177])) (.tip (readKept 1214 2
  [0x4041f600f80ba3a08082ce021017474101056404402e8e82020a9807e0611d040414b00f808003e0006,
  0x820611d]))) (.tip (readKept 758 2 [0x1080bf7406082000764202f808001b8002]))) (.fork (.tip
  (readKept 503 1 [0x4202fc08004bc001])) (.tip (readKept 993 1 [0x4202fc0800484001])))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 7 1 [])) (.tip (readKept 1015 2
  [0x820613a3a0c0831a01f8184e8e83020b4ba02f808004e9d017e740bf04000df00fc0c27474181029c00a,
  0x8405d1d04041e800f80ba3a08083940210184e8e83020daba0304e8182080035c01f8184e8e83020cb80, 0x0])))
  (.tip (readKept 547 1
  [0x4041c500fc080066403c020018e00fc080060403f020014c01080ba3a080820a022017474101035c00b,
  0xfc08007a804102001dd00f808007380450308e82020e400860611d]))) (.fork (.fork (.tip (readKept 257 1
  [0x1100c2747418104ac0340308e8202065c202fc080025003e0309d1d060409101180ba847418100a8009,
  0x1180c23a08083360208184e810105c403f0309d02020ae808c0611d040413b])) (.tip (readKept 1228 3
  [0x7508e830204a4202f8e817c0800122023017474101020003a0309d1d060404900dc0ba8474181000000f,
  0x95808c0611d04041270118080048003a0308e8202087808c05d1d04040cb010c0ba3a080813202081,
  0x3a02e8e82020cd808c0611d040417a00f80c23a08082e2021018474101057610184e80c23a06203]))) (.tip
  (readKept 780 1
  [0x308e82020d8007e05d1d04041a500fc080066803f0308e82020c9807e05d1d040418f01040800570009,
  0x3f0308e82020fa00840611d04041cc7405f9d030410006d403f])))) (.fork (.fork (.fork (.tip (readKept
  146 1 [0x210184e8101058c001])) (.tip (readKept 1136 1
  [0x7e0613a04041f200fc0c27408083cf080c17406082000ad008405d423a0c081a801e81847410102f0006,
  0x420308e82020fe80]))) (.tip (readKept 662 2
  [0x4040f001180c27408081c601e0184e810103840420309d02020560086040014a0230184e81010268009,
  0xd00c27408082ac021817474101040004c0309d020207f009805d1d]))) (.fork (.fork (.tip (readKept 390 1
  [0x4202fc0800330001])) (.tip (readKept 1335 1 [0xf8080032c001]))) (.tip (readKept 900 1
  [0x4202fc0800308001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 78 1
  [0x7805d1d04041df8405f81000e83a3a09e00780800246740c80309d1d06040d43a05e01747410102f0007,
  0xe818805d1d04041fd3a05e01847410107c8e81])) (.tip (readKept 1074 1
  [0x30810004b403c02ea11d06041057405e1d02f0100038003e0309d1d06040dd00e00ba8474181035c015,
  0x880613a040419900f80c27408083200240184e810106380420309d02020a6008805d1d0404148740611d,
  0x780613a3a0c0838a02081747410106f40420309d1d06041b601080ba3a080835ee80c83a06402000cf00,
  0x1080c27408083d401f8184e8101077403e0309d1d06041d101080c274080839c01d0184e8e83020e400,
  0x7805d1d04041f8]))) (.tip (readKept 615 1
  [0x747410103fe1017c05d1d04040ec8405e01747410101b804302ea11d060406500fc0ba847418100c000b,
  0x51dd017c740be040012f00f80c2747418104a5d0184740c20400128740611d030814274080824201f81,
  0x4102e8e82020dbba02fc080]))) (.fork (.fork (.tip (readKept 337 1
  [0x8405f8100023808205d1d040403901040ba847418100a0003])) (.tip (readKept 1275 1
  [0x4202fc080017c001]))) (.tip (readKept 844 1
  [0x23018474101048403e0308e8202075807e04001aa0208184e81010234004])))) (.fork (.fork (.fork (.tip
  (readKept 202 1
  [0x3100460309d1d06040c0011808002c80380309d0202035808c0613a3a0c080bc01a0184741010090008,
  0x840613a04040f301180ba3a08081b60230184e8101])) (.tip (readKept 1180 1
  [0xdee80aa3a0530284e81010352101ace80b43a06b030005e00840611d0404067840621d031010000c801f,
  0x7e080029f080c8740611d031818004fe101c8740dc04e8e820209180880611d040411d00f40c23a08081,
  0x7405f9d031418005fa10184740c2040017401100ba84741810579d017c740e20508e82020ad3a02fce81,
  0x65080c8740621d0320180069a10178e80c23a05d03000c6007c05d1d040418901080ba3a0808305080c4,
  0x108080074804a02ea11d06041c901180ba8474181070c04c02ea11d06041c2840683a0308e819c0c003,
  0x309d02020f3420359d0170740d606001df01100c23a08083bc01d017508e83020ed00740611d04041d9,
  0x1080b2740651d02c018007f40460308e82020fb80a005d423a0c083e401f0184e810107b403e]))) (.tip (readKept
  724 2 [0x3f020014101040ba847418103b00410308e820206aba02f8e818408000e00208174741010194005])))
  (.fork (.fork (.tip (readKept 457 1
  [0x508e82020daba030ce81860a11d0404169740619d0304142740808206e80bf3a05f828474101029c009,
  0x7e08003d801f817508e83020f2c202fc080078e1017ee80bf04001e2840613a03081000731d0184740c2,
  0x4202fdd01])) (.tip (readKept 1390 1 [0x1f8184741010008001]))) (.tip (readKept 951 1
  [0xf8080055404302000c4010c0c23a08081800210184e81010094004])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 34 1 [0x4202fc080013c001])) (.tip (readKept 1039 1
  [0x410308e8202074007e04001600208184e8e8302047007e04000a201f0174741010134005]))) (.tip (readKept
  585 1 [0xfd080c33a0618200078007e0613a3a0c081c3080bf020009800f40c23a08080fc0218184741010184008,
  0x7c0613a3a0c082ad080bf3a05f820008000840613a3a0c081]))) (.fork (.fork (.tip (readKept 279 2
  [0xfc0800400001])) (.tip (readKept 1248 1
  [0x84e810107fa1017ee80bf040015400f80c2740808264020810008e007c0611d0404118010808003d4006,
  0x1f01]))) (.tip (readKept 807 1
  [0x3a060820004f007e0613a3a0c0811401f817508e83020424202f4e818208000f201f017474101016c00d,
  0x309d020208f007c0613a04041157405f9d0304100043003f02e8e820207b008605d423a0c08156e80c3,
  0x8205d1d040416100f80c274080828a01f8184e8101049803f])))) (.fork (.fork (.fork (.tip (readKept 180
  3 [0xf408005c403c0308e82020958074040021e01a0184e81010000004])) (.tip (readKept 1160 1
  [0x840611d031813a3a0808141080be3a05f027474101017e1017c740be040005c00e80ba847418100ac01a,
  0x36210184740c204e8e820206b3a02f8e817c080019ee80c23a05d0284741010328e817c0611d04040c5,
  0x40404202ea11d06040f900f80ba3a08081ea0210184e8e8302073807e05d1d04040e500fc0c27474181,
  0x2e8e820208d008c05d423a0c0823001f0184e8e830208a007605d423a0c0821d080c27405f1d0310180,
  0x820611d040416d00f80ba847418105ac03f0200162840639d031c13a3a08082a802101747410104b803f,
  0x840613a3a0c083fc01f818474101072c0410308e82020d600]))) (.tip (readKept 689 1
  [0x1040c2740808146020817474101020804102e8e820202cba02fc0800104004]))) (.fork (.fork (.tip
  (readKept 416 1
  [0x1040ba3a08083ca01f0184e8e83020da807e0613a3a0c082d2e80bf3a05f8200081c202fc080037c005])) (.tip
  (readKept 1374 3
  [0x7a0611d04040c48405e9d02f410003000420308e8202035808c04000c40218184e81010108005]))) (.tip
  (readKept 923 1 [0x3e020011801040800438002]))))) (.fork (.fork (.fork (.fork (.tip (readKept 105 1
  [0x404115840611d030810002ae1017c040010801f010003e807a0613a3a0c080f201f018474101016c009,
  0xf80ba3a080828a01f817474101049803f02e8e820208f007c05d1d])) (.tip (readKept 1112 1
  [0x4202fc08003ec001]))) (.tip (readKept 638 1
  [0x3a09fba3a09f807a10002a8e80c13a06082847410103e5d017a740bf0509d0202073c202fc0800074005,
  0x1d017a740bf0509d02020ff427409ec2]))) (.fork (.fork (.tip (readKept 359 1
  [0x1040ba3a08083d001f018474101070003f0309d1d06041b501040c2740808360021818474101063c007,
  0x208184e810107d003f02001ee])) (.tip (readKept 1304 1
  [0x309d02020d1807c0613a040412c840611d0308100046404502ea11d060410b00f80c2747418102e0008,
  0x840613a04041f600fc0c23a080838e0208184e810106c403f]))) (.tip (readKept 873 1 [0xf80800090001]))))
  (.fork (.fork (.fork (.tip (readKept 230 1 [0x3e02001fe00f80800450002])) (.tip (readKept 1207 1
  [0x840613a3a0c082ae0230184e8e830209680700613a3a0c081c0023017508e830206ec202fc080014800c,
  0x2ea11d06041c800e80c23a080835e0280184e8e83020cf00880613a3a0c08307080c63a06302000bc80,
  0x780611d04041f800f00ba8474181074403a]))) (.tip (readKept 752 1
  [0x2001e401040c274080838e01f0184e8101054c043020014d010c0ba3a080826801e8184e810104c4006, 0x41])))
  (.fork (.tip (readKept 496 1
  [0x7405c1d02e01427408082b4e80bc3a05e028474101048ce816005d1d04040d400f00c2747418102f0008,
  0x880613a3a0c083fae80c43a06202000f900780613a3a0c083bf080bf02001da])) (.tip (readKept 988 1
  [0x1080ba847418102ae10182e80c1040009e84060ba030410001e61017e04000e801f8184e810100f4008,
  0x2081747410105840410309d020208a807e0613a040410a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 19 1 [])) (.tip (readKept 1029 2
  [0xb73a0308e817c0800258e80c63a0630284e81010465d0184740be0508e820205c1d02f808002bc007,
  0xe80be3a06102000fb3a02f4e817a0800363080c23a05f02]))) (.tip (readKept 570 1
  [0x1d02fc0800314001]))) (.fork (.fork (.tip (readKept 263 1 [0xf00800438001])) (.tip (readKept
  1239 1 []))) (.tip (readKept 792 1
  [0x410308e8202051ba0304e8182080012a020810002b007e0611d040404e00fc0ba84741810104005])))) (.fork
  (.fork (.fork (.tip (readKept 158 1
  [0x74741810408e81980613a04040fb7405e1d0310100038210174e80ba04000dc01200ba8474181035c01d,
  0x3a05f82000ab807c0613a040414c01300ba3a0808290020817474101044403c02ea11d060410500fc0c2,
  0x84e810106640380309d02020c73a02fce817e08003060208184e8e83020c0008405d423a0c082f2e80bf,
  0x3a0c0838a01f0184e810106f803c0309d02020de007c05d1d04041af8405c3a0340e81900c0033c01f01,
  0x747410107840450309d02020ee80880613a04041d401040c27474181074403e0309d02020e7008c0613a,
  0x1f01747410107e004202e8e82020f9808c05d1d04041eb00f80c27408083d401e01])) (.tip (readKept 1151 1
  [0xf201f817508e83020ab80980613a040414801040c274080822201e0184e8e83020829d02f00800374010,
  0x8405d3a02e810007140410309d02020dec20305d0182080036c028017508e83020cf00840613a3a0c082,
  0x309d02020f9808c0613a04041eb00f00c27408083c3080bd7405e82000e8c202d1d0168740c406001c8,
  0x1e0184e810107e0042]))) (.tip (readKept 670 2 [0x1f010006d807a04000840210174741010094003])))
  (.fork (.fork (.tip (readKept 405 1
  [0x747414801302000351d0176740bb0509d020205e008205d423a0c080d2e80c13a0608284e810100c801d,
  0x2fce817e080026a740c402ea11d060412300fc0c2747418104480410309d1d06040ef84e8148847414c,
  0x840609d030410005e1d017e740bf0509d02020ba1d03300c274741810569d017e740bf0509d020209fc2,
  0x6b40410309d1d06041aa7405f9d02fc14274080834c020817508e83020c4ba0304e81820a13a040417e,
  0x7261017e740bf04e8e82020e1c202f4e817a09d1d04041c200fc0ba3a0808377080c13a060827474101,
  0x4041df840621d031013a3a08083b40210184e8e83020ec807c05d423a0c083a1080be3a05f027474101,
  0x84e810107f610176740bb04e8e82020f9420304e818208003db080bf3a05f82000f33a030ce81860a13a,
  0xe80c33a06182])) (.tip (readKept 1345 1
  [0xe80c402001fe740620184e810105500420309d1d06040f9740620100073ba02fc0800360005]))) (.tip (readKept
  914 1 [0x508e8202083ba0304e817e0a13a04041037405f1d02f81427408081bee80bc3a05d028474101029c01d,
  0x63e1017e04002e0e80c13a06182847410105a404102ea11d060413984060ba030410004d9d017e740bf,
  0x820a13a04041ae00f80c274741810695d0178740bc0508e82020cb80840613a040419100f00c27474181,
  0xf80ba8474181071a1017ee80bf04001ba740651d03281423a080836b080be7405f02000d83a02fce81,
  0x7ce80be04001e38405fba02fc100078803f02ea11d06041d5840643a0310100073003c02ea11d06041ca,
  0x309d02020fac202f9d017c08003e801f0184e810107ba10178e80be04001ec01100ba847418107a2101,
  0x21017ce80be04001fa01040ba847418107e403f]))))) (.fork (.fork (.fork (.fork (.tip (readKept 93 1
  [0x7e04001460208184741010254002])) (.tip (readKept 1091 1
  [0x40415b00f80ba3a08082580240184e8e830208cc202fdd0186740c4060010b00f80ba847418102e0009,
  0x8405d1d04041f600f80ba3a080836201f817474101069003f02e8e82020d1807e0613a]))) (.tip (readKept 623 2
  [0x840543a02e8e81740c00197080be3a05f02747410102461017c04000dae80cf3a0618284e810100a8009,
  0x66c04102ea11d060417100fc0ba8474181057610198e80c33a061830009dc20320e818809d1d040412b,
  0x1080cc740619d030c180]))) (.fork (.fork (.tip (readKept 346 1
  [0x4e8e820208580880611d04040f801040c2747418103900410309d1d06040da3a06301847410102e001b,
  0x304e817e0c0026801f8184e8e8302098c20308e81840800258e80b03a05c0284e810104661016e740bb,
  0x3a0c082e5080bf3a06082000b7008c0613a3a0c082ce01d0184e8e83020a9807e05d1d040414d8405f3a,
  0x7c0613a040418a01040c274080831001f81000c300740613a3a0c082ee0228184e8e83020bb00880613a,
  0x3a08083b00208184e8e83020e3c20311d0182740c106001b1840609d0304100068c03e0309d02020ce80,
  0x8405e9d02f410007d803f02e8e82020f200840613a04041db00fc0ba])) (.tip (readKept 1294 1
  [0x4202fc08003ac001]))) (.tip (readKept 859 1
  [0x84e810103fdd01840613a04040ec740620184e810101b803d0309d1d060406501040c2747418100c000b,
  0x3a0c0825f080c2740610200094807c05d423a0c08250e80be3a05f02847410104861017e040021002081,
  0x3f0309d02020db808405d42])))) (.fork (.fork (.fork (.tip (readKept 221 1
  [0xd909d028908e827808000dce80bd3a06182847410101961017e040007ee80c13a05f82847410100c0008,
  0x7405f9d030410006ddd0184740be0509d0202094ba0304e817e08001ff09d028508e827c08001])) (.tip (readKept
  1194 1 [0x309d02020ef80840613a3a0c082b4020817508e8302091ba0304e818408001a80208184e810102f0007,
  0xfc0c27408083fa01f81747410107c8041]))) (.tip (readKept 735 1
  [0x840613a030810004fe10188740c404e8e8202091ba02e0e81700a13a04040d48405f3a02f810002f000e,
  0x86022017508e83020e1420309d0184080034d080bf7405f82000bf3a030408005d003c02ea11d060416c,
  0x840613a030810007f404402ea11d06041f200f80c27408083da022017508e83020e4808405d423a0c083]))) (.fork
  (.tip (readKept 477 1 [0x1f81000b8807c0611d040412b01080c23a080812201f8184e81010000004])) (.tip
  (readKept 966 1
  [0x7805d423a0c0825a0220184e8e8302082c202fc080040804402ea11d06040e08405e3a02f0100037400e,
  0x2ea11d060419e00f80ba8474181060c03c0309d1d060417900fc0ba8474181055c03c0309d02020a400,
  0x1080c27408083f1080c27406102000e8c20311d018808003900220184e810106bc038])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 63 1 [0x4202fc0800058001])) (.tip (readKept 1056 1
  [0xf80c23a080818601f017508e830203980820611d040403a00fc08000bc004]))) (.tip (readKept 600 3
  [0x20015d00f00c23a08082560260100093807405d1d04040bf01200c23a080812201a0184e81010000008,
  0x4c020017a00f008005c4044]))) (.fork (.fork (.tip (readKept 304 1
  [0x3a06082747410102761017e040011e01f81747410101c404102ea11d060402901040ba84741810028005,
  0x1080c1])) (.tip (readKept 1264 1
  [0x7508e83020bc807405d1d04041487405f1d02f810004b404602ea11d060410500f80c274741810374008,
  0x840613a3a0c0839002101747410106bdd017e040030601f01]))) (.tip (readKept 820 2
  [0x2074807c0611d04040d500f80c23a08081a4020810003fba0318e817c08000e001f017474101019400d,
  0x74080825e02201847410104a403e0309d02020944202f9d017c080024201f818474101042003f0308e82,
  0x2081000b280820613a040414701080c2])))) (.fork (.fork (.fork (.tip (readKept 189 1
  [0x4202fc080027c001])) (.tip (readKept 1169 2
  [0x2e8e817c0c00391080bc7405e02000e2807c0611d040419900f80c23a080831c0220184e81010520008,
  0x210184e810107ac03e0309d02020f0807e0611d04041dd8405e3a]))) (.tip (readKept 712 1
  [0x7f003f0309d0202061807e05d1d04040ad7405f9d02fc10001cc04102e8e820202d4202fc0800150006,
  0x20817474101]))) (.fork (.fork (.tip (readKept 445 1 [0x4202fc0800670001])) (.tip (readKept 1380
  1 [0x84040000e01e8184741010008002]))) (.tip (readKept 935 1
  [0x74060820009b3a02fce817e0a11d04041077405e9d02f4142740808206e80c13a05e828474101029c01a,
  0x780613a3a0c0831ee80be3a05f0284741010635d017e740bf0508e82020b4808205d423a0c08273080c1,
  0x6c1d017a740bf0509d02020d7007c0613a3a0c0834ae80be3a05f028474101065c0420309d02020c880,
  0x3a06103000e6007c05d423a0c0838d080be7405f82000dd3a0318e818c0a11d04041b58405f3a02f8100,
  0x2f9d0182740bf06001ec8405f3a02f8100078e10184740c204001e200fc0ba8474181075610188e80be,
  0x2f9d017c08003f4020817508e83020fc807e0613a04041f58405f3a02f810007d003e0309d02020f742, 0x42])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 127 1 [0x1d02fc0800118001])) (.tip (readKept 1125 1
  [0x20c680780613a3a0c082d2e80be3a05f020009d4202fdd017c740bf06001037405f9d02fc100037c010,
  0x20e5007c0611d04041c0740609d030410006b803e0309d1d060419700fc0c274080832a0208184e8e83,
  0x747410107a004102e8e82020f280820613a04041e200fc0ba3a08083aa01f0184e8101073003e02e8e82,
  0x1040c27408083d802101]))) (.tip (readKept 650 1
  [0x8205d1d040417100fc0ba3a08082ba01f017508e8302048ba02fc0800088004]))) (.fork (.fork (.tip
  (readKept 377 1
  [0x7405e9d02f41427408082d3080bf02001508405f9d02fc13a3a0808206e80c23a0610284e8101029c007,
  0x420309d1d06041ec01040c27474181078803c0309d1d06041cc])) (.tip (readKept 1319 1
  [0x7405e9d02f41423a0808206e80c43a062028474101037e10188740c404e8e8202053c202fc080015400d,
  0x2f01423a080835d080c43a062027474101065e10178740bc04e8e82020c6c20304e818209d1d0404169,
  0xd00208184e8e83020f2808405d423a0c083c40240184e8e83020e54202d8e816c09d1d04041b57405e1d,
  0x700613a3a0c083]))) (.tip (readKept 887 1
  [0x84e8e83020cb807c0611d040418f00f80c27474181063403e0309d1d0604107740609d0304100037c00c,
  0x7e404202001ee00fc0c27408083c602101847410107021017ee80bf04001ae01080c23a080834a01f81,
  0x1080c27408083f4020817474101])))) (.fork (.fork (.fork (.tip (readKept 241 1
  [0x1f8184e81010000001])) (.tip (readKept 1219 1
  [0xf80c23a0808362022017508e830208cc202fc08002e0003]))) (.tip (readKept 767 1
  [0xfc0c27408083a601f817508e83020c2ba0304e818208002d5080bf02000e201040c274741810304005]))) (.fork
  (.tip (readKept 509 1 [0x4202fc08004a0001])) (.tip (readKept 1000 1
  [0x7e05d1d04041e700fc0ba3a08082d80208184e8e83020ad3a0308e818408001a80208184e810102f0007,
  0x1f8184e810107f403f02e8e82020f900]))))))))))

/-- The pivots of step 33. -/
noncomputable def step33Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 239 242 1 12 [] [])) (.tip (readPivot 251 281 1 (-24) []
  [0xe00611d04044d700a00ba3a08085200260184e81010410003]))) (.fork (.tip (readPivot 86 1243 1 (-4) []
  [0x1d02f00801368001])) (.tip (readPivot 784 787 1 (-12) [] [0x380184e81010908001])))) (.fork
  (.fork (.tip (readPivot 824 826 1 12 [] [])) (.tip (readPivot 267 270 2 24
  [0x309d020208000780611d04040fe010c08003d00420308e8202070808c0611d040409a010c080020c006, 0x3d]
  [0x360080043610138e809c0400104740541d02a0100033c0420309d1d060505701400c27474181015c00c,
  0x3a05402001db807c0613a3a0c0a6d20180184e8e83021b4808205d423a0c0a520024017508e830214842,
  0x1f0184e8e8302a6b80600613a3a0c089aee80a8]))) (.fork (.tip (readPivot 864 866 1 12 []
  [0x1300c274080824001a0184741010358002])) (.tip (readPivot 1123 1126 1 6 []
  [0x1080cc3a066020021c007405d1d040435e01180ba3a08085d00230184741010674004]))))) (.fork (.fork
  (.fork (.tip (readPivot 326 113 1 12 [] [0x3a033008001c0001])) (.tip (readPivot 1231 1234 6 (-24)
  [0x740613a3a0c0817e020817508e830204a008c05d1d040408000e80c274741810124004]
  [0x2101b0740a804e8e820226d4202a00801344002]))) (.fork (.tip (readPivot 643 1364 1 (-12) [] []))
  (.tip (readPivot 1070 1073 1 (-12) [0x1f817474101063c001] [0x4202d008010c0001])))) (.fork (.fork
  (.tip (readPivot 52 803 1 6 [] [0x1d03180800c88001])) (.tip (readPivot 930 933 1 6 []
  [0x4203180800e90001]))) (.fork (.tip (readPivot 529 177 1 12 [] [])) (.tip (readPivot 828 854 1
  (-12) [0x6001b501180c23a08083600210174741010694042020019a01100c23a0808326023817474101063c008,
  0x21018474101073003e02e8e82020e04202f1d017c740ba]
  [0x1873a02a0e815008005d0e80cc3a0660200111c20360e81b009d1d040421b00a00ba8474181067400c,
  0x84741010fc9d0168740b40508e82021e180680611d04043a4840543a0330e81380c006bd080a83a05402,
  0x840541d02a013a3a0808870e80b43a05a02002181d02fc0c23a080a7e4e809c3a04a02])))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 1238 1240 1 (-12) [] [0x4202d0080135c001])) (.tip (readPivot 398
  401 1 (-6) [] []))) (.fork (.tip (readPivot 200 1375 1 (-72) []
  [0x1080c23a080a0ae028018474101015c002])) (.tip (readPivot 1072 1075 1 (-6) [0x21017474101035c001]
  [0x98740a8060045500d00c23a080836a01d017508e83020d180740613a040417c840661d03301000290005,
  0x4202d1d01])))) (.fork (.fork (.tip (readPivot 1066 991 1 (-12) [] [0x1a0184741010d20001])) (.tip
  (readPivot 376 379 1 6 [] []))) (.fork (.tip (readPivot 725 727 1 12 [] [])) (.tip (readPivot 77
  79 1 (-12) [] []))))) (.fork (.fork (.fork (.tip (readPivot 1041 1044 1 (-12) [] [])) (.tip
  (readPivot 722 831 2 (-24) [0x1040c23a08081cc02101747410102a8002]
  [0x1080d8740541d03601800cf8001]))) (.fork (.tip (readPivot 977 980 1 (-12) []
  [0x4202d00800f4c001])) (.tip (readPivot 773 1013 1 6 [0x108080064c001]
  [0x4c0309d1d0604438840633a02e81000f0c002])))) (.fork (.fork (.tip (readPivot 830 1100 1 (-12) []
  [])) (.tip (readPivot 913 915 1 12 [] []))) (.fork (.tip (readPivot 594 598 1 (-4) []
  [0x260184741010da4001])) (.tip (readPivot 1183 1185 1 12
  [0x84e810104e610186740c3040010701140ba8474181040c03c02ea11d06040df8405eba02f4100029c017,
  0x60018d00fc0c27408082f7080c6740609d030418005a403f0309d02020a8008405d423a0c0827402081,
  0x840623a031010006d404502ea11d06041ae7405f9d0304100065c0420308e82020cac2030dd0186740c4,
  0x20f1807c0611d04041e201040c27408083aa01e018474101073003c0309d02020e500840613a04041c6,
  0x840611d04041ec01100c27408083d001f0184e810107940410308e82]
  [0x740721d03f01423a08083a801a017508e83020d7809805d423a0c0833ae80843a0660284e810100e0014,
  0x2fce817e0a13a0405211740441d0220142740808422e80bf0309d0202907ba02e0e81500a13a040420f,
  0x4043c300d00ba84741810de210198e80cc040030e840663a03301000ba2101b0740d804e8e820210dba,
  0x221c4202d1d01680800860e80c13a0610284741014fc9d01c0740d00508e82021f93a03c0e81e00a11d,
  0xe80e43a05a02847410114c5d01680400941080c23a06102747410150e2101a0740d004e8e82]))))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 1386 1388 1 12 [] [])) (.tip (readPivot 858 875 1
  (-24) [] []))) (.fork (.tip (readPivot 44 46 1 (-12) [] [])) (.tip (readPivot 967 970 1 (-12)
  [0x3f0308e82020bf807c0611d040415901040c27408082960210184e810104d0004]
  [0x1080b402003c900a00ba847418108b8002])))) (.fork (.fork (.tip (readPivot 682 684 1 12
  [0x3f020003901040c274080806801f81847410100a0003]
  [0x1d02d00800aac0340309d1d060414e740661d033010000d4003])) (.tip (readPivot 541 579 1 6
  [0x1f8184741010414001] [0x1d03180800908001]))) (.fork (.tip (readPivot 716 718 1 (-12) [] []))
  (.tip (readPivot 963 1331 1 (-12) [] [0xb00611d04044b200d00c23a08088aa0230184e8101068c003])))))
  (.fork (.fork (.fork (.tip (readPivot 331 50 1 (-12) [] [0x260174741010538001])) (.tip (readPivot
  508 511 1 (-12) [] []))) (.fork (.tip (readPivot 577 261 1 12 [] [0x4203300800410001])) (.tip
  (readPivot 396 402 1 12 [0xfc0800680042020019a00f80c23a0808326022017474101063c004]
  [0x3a05a02001af420390e819808005d0026017508e83020ce80680613a040419a840661d03301000264009,
  0x4202a0e815009d1d04044388406c01002183a0330e81680a11d04043c300d00c23a0808748e80cc])))) (.fork
  (.fork (.tip (readPivot 1053 1055 1 (-12) [] [])) (.tip (readPivot 226 228 1 (-12) [] []))) (.fork
  (.tip (readPivot 134 136 1 12 [] [])) (.tip (readPivot 524 528 1 12 [0x208184e810106d4001]
  [0x60443801300c274741810fc803a0309d02021f7808c0613a3a0c08787080b47405a1d02d0180083c005,
  0x5802ea11d])))))) (.fork (.fork (.fork (.fork (.tip (readPivot 24 28 1 12 [] [])) (.tip
  (readPivot 275 278 1 12 [] [0x4203300800454001]))) (.fork (.tip (readPivot 584 586 1 (-12) []
  [0x1040c23a080a0ae024018474101015c002])) (.tip (readPivot 836 838 1 12
  [0x840611d040416a00fc0c23a08082be0210184741010388003] [0x4203300800d14001])))) (.fork (.fork (.tip
  (readPivot 602 604 1 12 [] [])) (.tip (readPivot 435 438 1 12 [] [0x42033008006d4001]))) (.fork
  (.tip (readPivot 1344 1347 1 (-12) [] [])) (.tip (readPivot 168 231 1 12
  [0x40417701080c27408082e40210184e8101054c03e020014d00f00ba3a08082680210184e810104c4007,
  0x410309d02020e380840613a]
  [0x500613a3a0c083b00260184e8e830208380980613a3a0c081d8e80b402000e6840663a033010000f0006,
  0x210150e80d83a078030011700]))))) (.fork (.fork (.fork (.tip (readPivot 361 364 1 (-12) [] []))
  (.tip (readPivot 1351 1354 6 (-24)
  [0x1d0184e810102fc0410308e820204a008c040010001d0184e81010124004]
  [0x1080a802005498406c1d02a01001368002]))) (.fork (.tip (readPivot 1218 1221 1 24 [] [])) (.tip
  (readPivot 494 918 1 6
  [0x7e0611d040419000fc0c23a080831c01f81847410105300440309d1d060410500e80c27474181035c008,
  0x7e0611d04041b401180ba8474181067803e0308e82020cc80]
  [0x1ca807405d423a0c085e1080cc3a06602000daba02d0e81680a13a04041a33a06c0184741010290009,
  0x52c9d0120740a00508e82022593a02fc0c23a080a8aae80ac3a07e02847410111561018ce80c63a06303,
  0x3a05f818474101])))) (.fork (.fork (.tip (readPivot 673 382 1 (-12) [0xf80800168001] [])) (.tip
  (readPivot 737 739 1 (-12) [] []))) (.fork (.tip (readPivot 1142 1217 1 (-12) []
  [0x1d02d00801300001])) (.tip (readPivot 500 891 2 12
  [0x601e01847410105e403f02e8e82020ab807805d1d040412d01100ba3a08081c001e0184e8101037400a,
  0x840613a04041d101100c274080839002201000d7807005d1d040419e00f80ba3a08083]
  [0x740541d02a0100074a101e0e80d83a06c03000d2c20361d01e0740d806001a300a00c2747418102bc00a,
  0x309d1d06044b201600c2747418110f8e816804006f4e80bf3a05f82009214202a1d0140740b80600242,
  0x1080c2747418152c8050])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 6 10 1
  (-12) [] [])) (.tip (readPivot 195 141 1 12 [] [0x1a0184741010f4c001]))) (.fork (.tip (readPivot
  1037 1040 1 (-12) [] [])) (.tip (readPivot 1152 1158 1 12
  [0x3a06103000a9807e05d423a0c08296021017508e830209a3a02f8e817c080026201f01747410103e0008,
  0x840609d030410005fe10184740c204001777405f1d02f8100059e1017ce80c4]
  [0x516e13a04a211d04e1d1d04a0038080045b7406c1d03601423a08083b0e80cc3a0660284e810100f0006,
  0x1d02400ba3a0808980740cc0200485847413f00fc100])))) (.fork (.fork (.tip (readPivot 1365 1368 1
  (-6) [] [])) (.tip (readPivot 754 756 1 12 [] []))) (.fork (.tip (readPivot 209 211 3 36
  [0xf808001ac001] [0x4202fce818208021ad080b83a064020006b4203900800348003])) (.tip (readPivot 373
  375 2 (-24)
  [0x1100ba3a080829001e017508e83020829d03100c27408081f601f0184e8e830206e9d03100800370007,
  0x1040c2747418106d80410309d1d0604180] [0x210168740e404e8e82021214202a008005d8002]))))) (.fork
  (.fork (.fork (.tip (readPivot 87 89 1 12 [] [])) (.tip (readPivot 110 1036 1 (-12)
  [0x208184e8101041003f0308e8202028007e0611d040404c00fc08000cc004]
  [0x3a0330080102c04c0309d1d06043d3740661d03301000d20003]))) (.fork (.tip (readPivot 596 271 1 36 []
  [0x1040c23a080a0ae024018474101015c002])) (.tip (readPivot 1224 971 1 (-12) [] [])))) (.fork (.fork
  (.tip (readPivot 578 943 1 (-6) [] [])) (.tip (readPivot 149 151 1 (-12) [] []))) (.fork (.tip
  (readPivot 1338 1341 1 12 [] [])) (.tip (readPivot 1265 621 1 12
  [0x43020014d010c0ba3a080826801e8184e810104c4003] [0x1080cc020026c840721d027010008b8002]))))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 11 302 1 12 [] [0x42033008004b4001])) (.tip
  (readPivot 562 565 1 12 [] [0x42033008008d0001]))) (.fork (.tip (readPivot 256 258 1 12 [] []))
  (.tip (readPivot 130 487 1 (-24) [0x1f0184741010304001]
  [0x2101b0740a804002f901600ba3a08084000140184e8101078c003])))) (.fork (.fork (.tip (readPivot 711
  713 1 12 [] [])) (.tip (readPivot 1115 1118 1 (-12) [] [0xd00c27408084680260184741010454002])))
  (.fork (.tip (readPivot 1193 1196 1 (-12) [] [])) (.tip (readPivot 173 176 1 6
  [0x820611d04041c800fc08006f003e0309d02020cf0082040031c01f017474101035c005]
  [0x360e81680c008ab080c674063020021f007405d423a0c083a4029017508e83020d1ba02e808002bc007,
  0x1080e4740661d036018012ca10168740cc0400478840663a]))))) (.fork (.fork (.fork (.tip (readPivot 703
  706 1 12 [] [])) (.tip (readPivot 351 580 1 (-12) [] []))) (.fork (.tip (readPivot 114 116 1 (-12)
  [] [])) (.tip (readPivot 1184 1187 1 (-6) [0x1080800664044020018e01040800530003]
  [0xb0740b4060045501180c27408085e0026017508e83020d1808c0613a040417c8405a1d02701000290006,
  0x2101c8e80cc3a06c0300259420331d01])))) (.fork (.fork (.tip (readPivot 987 989 1 (-12) [] []))
  (.tip (readPivot 734 743 1 12 [0xf80c23a08082b401f017474101048c002] []))) (.fork (.tip (readPivot
  205 208 1 8 [0x1f0184e810103c0001] [0x140184e8e83021b4ba02e0080033c002])) (.tip (readPivot 879 499
  1 (-6) [0x82040039801f81847410106d404102001b00104080064c004]
  [0x74740ba04003c300d00c23a08086bc01d0184741010c3804c0309d1d060421b00a00ba8474181083c006,
  0x1080ae7405d1d02d01800fc9d01]))))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 210 213
  1 (-12) [] [])) (.tip (readPivot 384 387 1 (-12) [] [0x80184e81010b48001]))) (.fork (.tip
  (readPivot 1208 1211 1 (-24) [] [0x4202a008012e8001])) (.tip (readPivot 778 781 1 (-6) [] []))))
  (.fork (.fork (.tip (readPivot 1060 1094 1 12 [] [])) (.tip (readPivot 162 165 1 12 []
  [0x4203300800290001]))) (.fork (.tip (readPivot 389 391 1 (-12) [] [])) (.tip (readPivot 957 1011
  1 6 [] [0x1a0184e8e830221c4202e9d0174740ba06003f27405d1d02e81000f0c003]))))) (.fork (.fork (.fork
  (.tip (readPivot 314 323 1 12 [] [])) (.tip (readPivot 421 474 1 (-24)
  [0xf80ba3a080821602081847410102e0002] []))) (.fork (.tip (readPivot 1353 1359 1 (-12) []
  [0x380613a040429c01900c274080852000e0184741010410003])) (.tip (readPivot 1030 601 1 (-12)
  [0x8204002da0228184e8e83020aa008c0613a040410e00f80c23a08080b80210184e810100ac005]
  [0x840481d024013a3a0808468e80cc3a0660284e81010455d01200613a04040ef840661d033010002d0007,
  0x4c0309d1d060453e740541d02a01423a080898c740cc0200258])))) (.fork (.fork (.tip (readPivot 985 1176
  1 12 [] [])) (.tip (readPivot 761 449 1 (-12) [] [0x1300c274080860a01a0174741010830002]))) (.fork
  (.tip (readPivot 144 147 1 (-12) [] [])) (.tip (readPivot 1009 1330 1 12
  [0x3e02001cc00fc0c23a08082d2020818474101029c003]
  [0xe81680400a6202c0184e8e830221c420361d0198740cc06003f2740661d03301000f0c004])))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 68 70 1 12 [] [0x4203300800114001])) (.tip (readPivot 788 1251 1
  (-12) [0xf80c23a08082300218184741010438002] [0x1d02d00801388001]))) (.fork (.tip (readPivot 984
  986 1 (-12) [] [0x4202d00800f64001])) (.tip (readPivot 444 446 1 12 [] [])))) (.fork (.fork (.tip
  (readPivot 1210 1361 1 (-6) [] [])) (.tip (readPivot 1192 783 1 6 [] [0x3a03180800c38001])))
  (.fork (.tip (readPivot 56 59 1 (-6) [] [])) (.tip (readPivot 468 470 1 (-12) []
  [0x230184e81010694001]))))) (.fork (.fork (.fork (.tip (readPivot 308 310 1 12 [] [])) (.tip
  (readPivot 795 816 1 24 [0x3e02000d100fc0c27408080f00210184e81010168003]
  [0x2d01000c8a10198740cc040031c00a00ba84741810ad004c02ea11d0604078740540184e810100a0007,
  0x1d01500400842e80a8020032f840663a]))) (.fork (.tip (readPivot 996 1138 1 12 [] [])) (.tip
  (readPivot 1140 1145 1 (-12) [0x7e040031c021017474101035c002]
  [0x1d02d008011e210168e80b4040045500e80ba8474181068c003])))) (.fork (.fork (.tip (readPivot 759 762
  1 12 [] [0x4203300800be4001])) (.tip (readPivot 378 381 1 6 [] [0x42031808005f0001]))) (.fork
  (.tip (readPivot 625 627 1 12 [] [])) (.tip (readPivot 37 677 1 (-12)
  [0x1f8100056807e05d1d040407301040800168003]
  [0x1a0184e8101108610168e80b43a05a030015200980613a3a0c080d9080a87405a1d02d018000a0004])))))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 217 219 1 12 [] [])) (.tip
  (readPivot 965 968 1 (-12) [] []))) (.fork (.tip (readPivot 365 369 1 12 []
  [0x1300c2740808632e80b43a05a02000b84203300800094003])) (.tip (readPivot 535 537 2 (-24)
  [0x1f81747410105f804102e8e82020ba007c05d423a0c082b5080be7405f1d02f0180048c004]
  [0x4202a00800860001])))) (.fork (.fork (.tip (readPivot 1384 289 1 (-24) [] [0x3a02a00800480001]))
  (.tip (readPivot 1188 1191 1 12 [] []))) (.fork (.tip (readPivot 899 901 1 12 [] [])) (.tip
  (readPivot 447 412 1 6 [0x3f020016c01040c27408082b4020818474101048c003]
  [0xd00c274080860a0260174741010830002]))))) (.fork (.fork (.fork (.tip (readPivot 649 1367 1 (-12)
  [] [])) (.tip (readPivot 510 513 1 (-12) [0x210184e8101046c03f02ea11d06040ed01040ba84741810304003]
  [0x210198740cc04e8e820217cc202d00800800002]))) (.fork (.tip (readPivot 197 199 1 12 [] [])) (.tip
  (readPivot 1133 154 1 6 [0x20817474101044c001] [0x210168740cc04e8e820221c1d03180800264002]))))
  (.fork (.fork (.tip (readPivot 1260 1262 2 24 [0x208184e81010108001] [0x42036008013b4001])) (.tip
  (readPivot 1164 1166 1 (-12)
  [0x3a0630284741010328e81840611d04040c58405f1d02e813a3a0808141080c23a061027474101017c008,
  0x2f9d0184740bc060010100f80ba847418103e40410309d1d06040d88405f1d02f813a3a08081ace80be, 0x42]
  [0x8405a01002469d02c00ba84741810424002]))) (.fork (.tip (readPivot 766 956 1 12 [] [])) (.tip
  (readPivot 1139 469 1 12 [0xfc0c23a08082d201f8184e8101040c002] [0x1d03300800750001])))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 1392 1394 1 (-12) [] [])) (.tip (readPivot 850 852 1 (-12)
  [] []))) (.fork (.tip (readPivot 1031 1033 1 (-12) [] [])) (.tip (readPivot 532 534 1 12 [] []))))
  (.fork (.fork (.tip (readPivot 1206 1209 1 (-24) [] [])) (.tip (readPivot 155 157 1 12 [] [])))
  (.fork (.tip (readPivot 1035 143 1 (-12) [] [])) (.tip (readPivot 1131 1182 1 6
  [0x48c0420308e820208ec20311d017e740c306000bc01040c23a08080cf080c17405f9d030818000c800d,
  0x62404102e8e82020c13a02fce817e08002fce80c13a06082000ba00820613a04041353a05e017474101,
  0x8205d423a0c08386021017508e83020e13a0304e8182080034c01f817474101]
  [0x308e8202982ba02d0e81a80a11d04043058405a1d033013a3a0808430e80a83a0480284e81010830007,
  0x3a063010024ec20330e816809d1d04044637405a1d02d01423a080877a740c1]))))) (.fork (.fork (.fork (.tip
  (readPivot 1101 1104 1 (-12) [] [])) (.tip (readPivot 646 648 1 (-12) [] []))) (.fork (.tip
  (readPivot 581 583 3 36 [0x1f0184e810101ac001]
  [0x1080e402002467405f9d030414274080a1ace80b83a0640284e81010358003])) (.tip (readPivot 1003 1006 1
  (-6) [] [])))) (.fork (.fork (.tip (readPivot 35 38 1 12 [0x1f8184e810101a0001]
  [0x4203300800094001])) (.tip (readPivot 164 170 1 6 [0x42020015300fc08004c4002]
  [0x1300c274080845c0260184e810100f0002]))) (.fork (.tip (readPivot 138 877 1 (-24)
  [0x410308e8202064807c0613a3a0c0818201f01847410101b0003]
  [0x1d015004006d8e80a83a0540284e81010be4002])) (.tip (readPivot 911 354 1 6
  [0xfc0c27408082b401f0174741010350002] [0x7405d1d02d01000584001]))))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 329 332 1 12 [] [0x420330080052c001])) (.tip (readPivot 1059 723 1 (-24)
  [0x7e05d1d04040ab00fc0c274080813c01f8184e810101e4003] [0xe80d802002d200d00ba8474181030c002])))
  (.fork (.tip (readPivot 108 839 1 (-12) [] [])) (.tip (readPivot 1018 237 2 12
  [0x440308e82020bb807e0611d040417600f80c23a08082ce022018474101054c004]
  [0x8474101516dd01e0740900508e820222dc20360e81b008003b0e80cc02000ec01600ba847418100f0006,
  0x100309d1d06044c03a05e81])))) (.fork (.fork (.tip (readPivot 95 97 1 (-12) [] [])) (.tip
  (readPivot 896 898 1 12
  [0x308e820209d807c0613a040412701080ba847418102fe1017e740bf040008601080ba847418100a8005, 0x44]
  [0x1080cc02003817406c1d03201427408084a8e80d03a0680284741010474003]))) (.fork (.tip (readPivot 247
  250 1 (-6) [] [])) (.tip (readPivot 526 530 2 (-12)
  [0x5c0208184e8101065c03f0309d02020c680820613a040416901040ba3a08081be0208184e8101029c006,
  0xfc0ba3a08083] [0x3a03300800844001]))))) (.fork (.fork (.fork (.tip (readPivot 282 1255 1 12 []
  [])) (.tip (readPivot 719 721 1 12 [] []))) (.fork (.tip (readPivot 1045 1048 1 12 [] [])) (.tip
  (readPivot 483 489 1 (-12) [0xfc0c27408082d801e81847410102f0002]
  [0x2231ba0330e819808007ff080907405a1d02101800c1404c0309d1d060421801f00ba84741810830005,
  0x260184e8e83])))) (.fork (.fork (.tip (readPivot 701 133 1 12 [] [])) (.tip (readPivot 1134 1137
  1 12 [] []))) (.fork (.tip (readPivot 608 610 1 12 [] [])) (.tip (readPivot 782 1328 2 12
  [0x9c01d018474101072003e0308e82020e28088040033202401000c70084040029801e017474101035c008,
  0x1f81000ee808404003]
  [0x360100089802802ea11d06041d200d00ba8474181068e10150740a804000af7406c1d02a0100029000a,
  0x40e80f03a0480300259420304080515610190e80f03a06c030022ac20331d01b0740cc060043e8406c1d,
  0x4202fc08052ca101])))))) (.fork (.fork (.fork (.fork (.tip (readPivot 214 216 1 (-12) [] []))
  (.tip (readPivot 1287 1290 1 12 [0x3c0308e8202087008404001ea021017474101033c003]
  [0x1080cc0200509840541d03601000a64002]))) (.fork (.tip (readPivot 1253 1256 1 (-12) []
  [0x1a0174741010da4001])) (.tip (readPivot 633 863 1 12 [0x21817474101063c001]
  [0x4203300800d78001])))) (.fork (.fork (.tip (readPivot 368 675 1 6 [] [])) (.tip (readPivot 959
  962 1 (-6) [] []))) (.fork (.tip (readPivot 1285 1288 1 12 [] [])) (.tip (readPivot 495 497 1
  (-12) [] []))))) (.fork (.fork (.fork (.tip (readPivot 707 710 1 12 [] [0x1a0184741011084001]))
  (.tip (readPivot 1014 1017 1 6 [] []))) (.fork (.tip (readPivot 694 111 1 (-12) []
  [0x1a0184e810101e0001])) (.tip (readPivot 934 937 1 6 [] [])))) (.fork (.fork (.tip (readPivot 941
  944 1 6 [] [])) (.tip (readPivot 593 595 3 36
  [0x7e04002e202081000ae8086040024e0210184741010244004]
  [0x2d0e819808004a9080e402002528405a1d02d010008f6101b0740a80400117840541d02a010003ec006,
  0x2c0184e8e83022aac2]))) (.fork (.tip (readPivot 139 142 1 12 [] [])) (.tip (readPivot 1023 1326 1
  6 [0x82040039801f81847410106d4002]
  [0x740611d04042e801180c23a08084460260184e8e830210d809805d423a0c0841e01d0184e8101067400c,
  0xe40260184741010fbdd0174740ba04003c301180c27408086f00170184741010d780340308e820218700,
  0x280309d1d0604438840513a02d0e815c0c007])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 12 16 1 (-12) [] [])) (.tip (readPivot 185 1362 1 8
  [0x4402000f901040c274080818a01f0184741010280003] []))) (.fork (.tip (readPivot 203 1373 1 24 []
  [])) (.tip (readPivot 347 349 1 12
  [0x208cc20314e818209d1d040410b00fc0c27474181039003f0309d1d06040da3a05f01847410102e0006,
  0x840609d02fc10005b9d0188740c40509d02] [0x4203300800570001])))) (.fork (.fork (.tip (readPivot 126
  1043 1 12 [] [])) (.tip (readPivot 995 997 1 12 [0x208184e810104f8001] [0x4203300800f90001])))
  (.fork (.tip (readPivot 818 833 1 (-6) [0x1f01747410102a8001] [])) (.tip (readPivot 515 519 1 6
  [0x1f0184e810106d4001]
  [0x1180c274080861c0230184e81010ba004c02ea11d060421b00e80ba3a080835e0230174741010674008,
  0x5005d423a0c0887001d0184e810110c00340309d1d06043c3]))))) (.fork (.fork (.fork (.tip (readPivot
  1389 1391 2 (-24) [0x1f818474101007803e02ea11d060401a01040ba84741810030003]
  [0x1080a8020056e3a0780184741010364002])) (.tip (readPivot 802 808 1 (-12)
  [0x84040022a0218184e810101e4002]
  [0x2a008010aa10198e80b43a06c030021200680611d04042bd00d00c23a08080e002601747410101a8005, 0x3a])))
  (.fork (.tip (readPivot 1200 1203 1 12 [] [0x42033008012c8001])) (.tip (readPivot 543 546 1 (-6)
  [] [])))) (.fork (.fork (.tip (readPivot 651 657 1 (-24) [0x1f0184e81010110001]
  [0x3a03600800a40001])) (.tip (readPivot 341 343 1 12 [] []))) (.fork (.tip (readPivot 842 845 1 12
  [] [])) (.tip (readPivot 512 516 1 (-12) [0x3f02e8e82020b60082040026a01f8184e810100c8003]
  [0xa00c274741810c1404c02ea11d06042188406c3a0330e81980c00419080cc740661d0330180080c00a,
  0x740613a040449d01300ba8474181118c04c0309d1d06043ff01300c274741810ef40340309d1d060436f,
  0x1d0198740cc0509d020228a00])))))) (.fork (.fork (.fork (.fork (.tip (readPivot 62 64 1 12 [] []))
  (.tip (readPivot 223 848 1 12 [] []))) (.fork (.tip (readPivot 320 322 1 12
  [0x3f0309d0202042808205d423a0c0809e01f8184e810100e4e817e04000680208184e810100b0005]
  [0x1d02d00c274080855601a017508e83020b6ba02d00800504003])) (.tip (readPivot 736 745 1 12
  [0x7c0611d0404193010c0ba3a080831e01f017474101044c003]
  [0x1d0198740b40508e82021e1c203300800ba0002])))) (.fork (.fork (.tip (readPivot 307 794 1 12
  [0x1f8184741010138001] [0x420331d0198740cc06003193a05a0184741010b0c002])) (.tip (readPivot 1280
  1282 1 (-12) [] [0x4202d00801404001]))) (.fork (.tip (readPivot 1349 1352 1 (-4) [] [])) (.tip
  (readPivot 501 264 2 12
  [0x8e01f01847410105dc0420308e82020bb00840611d040417200f80c23a08082a601f01847410104c4006,
  0xfc0c23a08083]
  [0x2117420360e81b008003b1080cc740661d0330180041e10168740b404000ec01300ba847418100f0008,
  0x1c00c274741811300e81860611d040545b740541d03601423a08088b602c017508e83]))))) (.fork (.fork (.fork
  (.tip (readPivot 27 29 1 (-12) [] [])) (.tip (readPivot 433 436 1 12 [] []))) (.fork (.tip
  (readPivot 660 663 6 (-24) [0xf40ba3a08081440230184e810102000440309d0202036ba02d00800124004]
  [0x1d01b0740a80509d020226d4202a00800a58002])) (.tip (readPivot 232 235 1 (-12) []
  [0x700c274080848402c0184e81010694002])))) (.fork (.fork (.tip (readPivot 1062 1064 1 12 [] []))
  (.tip (readPivot 175 178 1 24 [0xf0080054c001]
  [0x5802e8e82022604203c0e81e008008b601a0184e810100f0003]))) (.fork (.tip (readPivot 120 132 1 (-12)
  [0x3f0308e820205580820611d04040840108080016c003]
  [0x260184e81010af6101b0040018602601847410101a8003])) (.tip (readPivot 466 423 1 12 []
  [0xa00c27474181116c0340309d02021cd80500613a04041d801300c27408081d801a01747410100f0006,
  0x500611d04044c0]))))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 9 31 1 12 [] []))
  (.tip (readPivot 238 240 1 (-12) [] [0x4202d008003bc001]))) (.fork (.tip (readPivot 1095 1097 1 12
  [] [])) (.tip (readPivot 1107 1110 1 12 [] [0x4203300801154001])))) (.fork (.fork (.tip (readPivot
  321 324 1 (-12) [] [0x1d03300800b0c001])) (.tip (readPivot 834 618 1 (-12)
  [0x1f01000a3007c0613a040413e00f80ba3a080818201f818474101021c004]
  [0x50740a8040044d840483a03c01000f900280308e82021b6005005d423a0c085f202c0184e81010800006,
  0x740541d02a01001445d01]))) (.fork (.tip (readPivot 763 765 1 (-12) [] [])) (.tip (readPivot 1084
  1087 1 6 [] [0x42031808010f8001]))))) (.fork (.fork (.fork (.tip (readPivot 1153 1155 1 (-12) []
  [])) (.tip (readPivot 1267 1273 1 (-12) [0xf80c23a080821c01f01847410100ac002]
  [0xe80b402004f83a07801847410103bc002]))) (.fork (.tip (readPivot 945 948 1 (-12) [] [])) (.tip
  (readPivot 462 465 1 6 [] [])))) (.fork (.fork (.tip (readPivot 757 760 1 12 [] [])) (.tip
  (readPivot 890 179 1 (-12) [0x210184e81010464001] []))) (.fork (.tip (readPivot 417 420 1 6 []
  [0x420318080068c001])) (.tip (readPivot 554 889 1 (-6)
  [0xfc0c274080839802081847410107000410309d1d06041b501040c23a080834a01f818474101063c005]
  [0x84e81010fc9d0198740cc0509d02021e19d03180800de00460309d1d06042233a054018474101086c006,
  0x7406c1d03601423a0808870e80de3a06902])))))) (.fork (.fork (.fork (.fork (.tip (readPivot 212 218
  1 24 [0x1080c274080803401f8184e81010030002] [0x4202a00800364001])) (.tip (readPivot 809 812 1
  (-12) [] []))) (.fork (.tip (readPivot 676 1093 1 12 [0x10408001e4001] [0x26017474101030c001]))
  (.tip (readPivot 527 531 1 (-6) [] [0x740613a04044b200e80c27408088aa01e817474101068c003]))))
  (.fork (.fork (.tip (readPivot 1281 1284 1 12 [] [])) (.tip (readPivot 427 1316 1 6
  [0x208184e81010568001] []))) (.fork (.tip (readPivot 58 61 1 (-6) [] [0x4202e808000f0001])) (.tip
  (readPivot 1132 434 1 (-6)
  [0x820613a04041c301040c23a080834c0208184e8101057a10182e80c1040015a01040c27474181048c005, 0x0]
  [0x8c05d423a0c0840b080ba7405d1d02e818006c4002]))))) (.fork (.fork (.fork (.tip (readPivot 311 313
  1 (-12) [0x2081747410100e0001] [0x4202d008004e0001])) (.tip (readPivot 520 523 1 12 [] [])))
  (.fork (.tip (readPivot 832 1102 1 (-12) [] [0x4202d00801134001])) (.tip (readPivot 153 159 1 (-6)
  [0x1f81000cc8084040031c01d017474101035c003]
  [0x4004788406c3a02a0e81e00c008aa02601847410106d404c02ea11d06041a3840541d02a01000290005,
  0x210198740cc])))) (.fork (.fork (.tip (readPivot 872 88 1 24 [0xfc0800184001]
  [0x1080b43a06602001b4c20360080015c002])) (.tip (readPivot 631 861 1 12 [] []))) (.fork (.tip
  (readPivot 285 287 1 (-12) [] [0xe017474101015c001])) (.tip (readPivot 558 283 1 (-12)
  [0x820613a04041540104080039c002]
  [0xd00c2740808533080b43a05a020013dc202d1d01680800469080b4020011a01300c274741810454005]))))))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 0 4 1 12 [] [])) (.tip
  (readPivot 1229 1232 1 (-4) [] [0x1100ba84741810424001]))) (.fork (.tip (readPivot 691 121 1 6
  [0x42030408001cc001] [0x42031808001e0001])) (.tip (readPivot 744 750 1 (-6) []
  [0x420360e81b008009640230184e81010bc0002])))) (.fork (.fork (.tip (readPivot 688 325 1 6 [] []))
  (.tip (readPivot 728 730 1 (-12) [0x3f02ea11d06040ec740611d02f810001c0002] [0x4202d00800b64001])))
  (.fork (.tip (readPivot 1049 1052 1 12 [] [0x260184741010be4001])) (.tip (readPivot 545 548 1 (-6)
  [0x8405fba02fc10006d4001] [0x1080b43a05a02747410110e1d0174740ba0508e82021e1c202e8080088c003])))))
  (.fork (.fork (.fork (.tip (readPivot 30 333 1 12 [] [])) (.tip (readPivot 992 994 1 (-12) []
  []))) (.fork (.tip (readPivot 697 699 1 12 [] [0x260184e810101e0001])) (.tip (readPivot 403 399 1
  12 [] [0x3a02d00800638001])))) (.fork (.fork (.tip (readPivot 871 874 1 (-12) []
  [0x1d02d00800da4001])) (.tip (readPivot 973 140 1 (-12) [0x2081847410102ac001]
  [0x1d02d0080022c001]))) (.fork (.tip (readPivot 1242 1245 1 (-12) []
  [0xd00c23a080876e00e0174741010da4002])) (.tip (readPivot 881 883 1 (-12) []
  [0x4202d1d0138740a80600242840661d03301000694002])))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 288 290 1 (-12) [] [])) (.tip (readPivot 439 442 1 (-12) [] []))) (.fork (.tip
  (readPivot 1222 1370 1 6 [] [])) (.tip (readPivot 429 432 1 6 [0x1e818474101063c001]
  [0x42031808006bc001])))) (.fork (.fork (.tip (readPivot 106 1042 1 (-12) [] [0x4202d00801044001]))
  (.tip (readPivot 395 397 1 (-12) [0x4202f8e817c09d1d040412300fc0c274080822e0210184e81010440003]
  [0x4202d00800630001]))) (.fork (.tip (readPivot 793 797 1 6 []
  [0x1d01980400843080ba7406302001914202e9d0174740ba060031c01600ba84741810ad0004])) (.tip (readPivot
  919 922 1 (-12) [] [0xd00c274080848402c0184e81010694002]))))) (.fork (.fork (.fork (.tip
  (readPivot 297 299 1 12 [] [0x4203300800078001])) (.tip (readPivot 550 1292 1 (-12) [] [])))
  (.fork (.tip (readPivot 1311 1313 2 24 [0xfc0c274741810088001] [0x4203600801480001])) (.tip
  (readPivot 245 248 1 (-24) [0x1f0184e81010464001] [0x42036008003dc001])))) (.fork (.fork (.tip
  (readPivot 42 315 1 (-12) [0xfc0c23a080805201f8184741010028002]
  [0x740b40308e82020a59d02d008004ea10198740cc040013801300c2747418104b4004])) (.tip (readPivot 571
  574 1 12 [0x1f0184741010244001] [0xa00c274741811556101b0740cc040023d8406c1d036010003ec003])))
  (.fork (.tip (readPivot 80 82 1 12 [] [])) (.tip (readPivot 424 426 1 12 []
  [0x8405a3a0210e81200c0060f080b47404e1d02a018008a0002]))))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 102 104 1 12 [] [])) (.tip (readPivot 1172 1174 1 (-12) [] []))) (.fork (.tip
  (readPivot 658 661 1 (-4) [] [])) (.tip (readPivot 1122 1124 2 (-24)
  [0x2081747410105f803f02e8e82020ba008405d423a0c082b5080c2740611d0310180048c004]
  [0x4202a0080118c001])))) (.fork (.fork (.tip (readPivot 652 654 1 12 [] [])) (.tip (readPivot 1127
  1129 1 (-12) [] []))) (.fork (.tip (readPivot 1099 1298 1 24 [0x20818474101021c001]
  [0x420361d01b0740d80600511840781d03c01001134002])) (.tip (readPivot 775 1012 1 6
  [0x82040038401f81000b600840613a040415a01040c23a08082460208174741010350005]
  [0xd00c274080860a0260174741010830002]))))) (.fork (.fork (.fork (.tip (readPivot 295 43 1 (-12)
  [0x1040800028001] [0x210198040029601a01747410104b4002])) (.tip (readPivot 479 482 1 (-12) [] [])))
  (.fork (.tip (readPivot 804 806 1 12 [] [0x1a01747410101e0001])) (.tip (readPivot 1177 1179 1 12
  [] [])))) (.fork (.fork (.tip (readPivot 69 849 1 12 [] [])) (.tip (readPivot 1105 1108 1 12 []
  []))) (.fork (.tip (readPivot 118 903 1 (-12) [0x4102000d501080800348002]
  [0x100308e82021ecba02d0e8198080069c01a0184741010d08003])) (.tip (readPivot 904 553 1 (-24)
  [0x7805d1d040418501080c27408082be0220174741010508003]
  [0x4202a1d01b0740f006003077406c1d03c010008a0002])))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 18 22 1 12 [] [])) (.tip (readPivot 273 276 1 12 [] []))) (.fork (.tip (readPivot 1276
  1279 1 (-12) [] [0x4202d008013f8001])) (.tip (readPivot 862 1171 1 6 [0x1040800638001] []))))
  (.fork (.fork (.tip (readPivot 367 674 1 6 [] [0x4203180800a84001])) (.tip (readPivot 640 642 1 12
  [] []))) (.fork (.tip (readPivot 392 394 1 12 [] [])) (.tip (readPivot 1021 880 2 (-24)
  [0x3e0309d02020b6007c0611d040413f010408003bc003]
  [0x3c01000ef6101b0740f0040036f840543a02a01000c140580309d1d060421801600ba84741810830006,
  0x1d0150740a804003ff840781d]))))) (.fork (.fork (.fork (.tip (readPivot 49 54 1 (-12)
  [0x2081847410100a0001] [0x260184e8e83020a71d02d008000d4002])) (.tip (readPivot 740 751 1 (-6)
  [0x1f817474101040c001] []))) (.fork (.tip (readPivot 71 73 1 (-12) [] [])) (.tip (readPivot 514
  518 2 12 [0x840613a040418c00fc0c27408082e80210184e8e83020ad007e0613a040414f01080ba8474181048c006,
  0x440309d02020d900] [0x4203300800814001])))) (.fork (.fork (.tip (readPivot 40 678 1 12 [] []))
  (.tip (readPivot 1212 1215 1 (-12) [] []))) (.fork (.tip (readPivot 85 266 1 (-4) []
  [0x1d02f00800424001])) (.tip (readPivot 370 372 1 12 []
  [0xe80a83a054020010880980613a3a0c083a9080b47405a1d036018000e0003])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readPivot 3 328 1 12 [] [0x260174741010024001])) (.tip (readPivot 539
  542 1 (-12) [] []))) (.fork (.tip (readPivot 312 316 1 12 [0x1f81847410100a0001]
  [0x8405a0100155809805d1d040416d00d00c274741810538003])) (.tip (readPivot 998 1001 1 12 [] []))))
  (.fork (.fork (.tip (readPivot 90 92 1 12 [] [])) (.tip (readPivot 815 817 1 (-12) []
  [0x7405a1d02d01000b48001]))) (.fork (.tip (readPivot 569 1369 1 12 [] [])) (.tip (readPivot 1010
  244 1 (-6) [] [0xd00c23a08089640260184741011154002]))))) (.fork (.fork (.fork (.tip (readPivot 587
  590 1 (-12) [] [])) (.tip (readPivot 742 753 1 (-6) [0x3d02ea11d060410501080ba8474181035c002]
  [0x21017404005e1080ba3a05d027474101068c002]))) (.fork (.tip (readPivot 1357 669 1 24 []
  [0x4203600800a70001])) (.tip (readPivot 536 556 1 6 [0xfc080063c001]
  [0x4202d0e816808008700230174741010d7803a02e8e82021744202a0080086c004])))) (.fork (.fork (.tip
  (readPivot 979 1050 1 24 [] [0x4203600801064001])) (.tip (readPivot 611 613 1 (-12)
  [0x1040c274080828e02201847410104a403e0309d0202094007e0611d0404108740631d02f810001c0005]
  [0x4202d00800990001]))) (.fork (.tip (readPivot 1340 1343 1 12 [] [0x42033008014f8001])) (.tip
  (readPivot 1204 57 1 12 [0x7c0613a04041b500fc0c27408082d201f817474101040c003]
  [0x14017508e830221c00500613a3a0c087e401a0184e8e83021e1c202d008000e0004])))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 291 294 1 (-12) [] [0x4202d0080051c001])) (.tip (readPivot 1057 1061 1
  (-12) [0xfc08000f4001] [0x1080cc7405a0200215420331d0198740cc060042400a00ba8474181030c003])))
  (.fork (.tip (readPivot 334 94 1 12 [] [0x980611d04042c300d00c27408082e001a0184e81010094003]))
  (.tip (readPivot 1167 1170 1 6 [] [])))) (.fork (.fork (.tip (readPivot 1318 1320 1 12 [] []))
  (.tip (readPivot 953 955 1 12 [0x7e04000d601f8184e81010094002]
  [0x4203300800ee806402ea11d0604120740721d03901000358003]))) (.fork (.tip (readPivot 840 847 1 12 []
  [0x1080cc7405a1d03301800d38001])) (.tip (readPivot 746 749 1 6 [] []))))) (.fork (.fork (.fork
  (.tip (readPivot 21 23 1 (-12) [] [])) (.tip (readPivot 507 525 1 12 [0x1f8184e810100c8001]
  [0x260184e8e83021dec203300800830002]))) (.fork (.tip (readPivot 1161 1163 1 12 [] [])) (.tip
  (readPivot 1300 1205 1 6 [] [0x1300ba3a08088700230184741010f0c002])))) (.fork (.fork (.tip
  (readPivot 798 800 1 (-12) [] [0x1a0184e81010a84001])) (.tip (readPivot 928 931 1 6 [] [])))
  (.fork (.tip (readPivot 84 666 1 12 [] [0x1d03300800a64001])) (.tip (readPivot 430 440 1 6
  [0x84e810104d80410309d1d0604107740611d0308100040dd0188740c404000df011c0c27474181029c01a,
  0x2e01f01000c880880611d040418f00f80c2747418106340420309d1d060416900fc0ba3a080827201f81,
  0x309d1d06041b501080c2740808361080c27405e9d02f418006b80420308e82020d2808c0613a3a0c083,
  0xc602081747410107540380309d02020e6009005d1d04041ca01080ba3a080838c0208184e810106e8036,
  0x309d02020fa008404003dc0218184e810107b003802e8e82020f4007e05d1d04041e501080c27408083, 0x42]
  [0xdbba02d0e8168080035f080b47406602000ce9d03040ba3a080a071080f03a06402747410100e0017,
  0x8609d1d040520f8406c1d036013a3a080841e740bf0309d02028ea3a0240e81700a13a04041d48406301,
  0x84e8e8302111ba03c00c23a0808437080c13a060827474101484610190740c804e8e8202108c2030ce81,
  0x7408087e40208184e8e83029f780900613a3a0c087df080cc7405a02001bc00680613a3a0c086bc02601,
  0x6044a07405f9d02fc1423a080a870e80b83a04402847410110e00340309d1d0604430740781d0240142,
  0x740540184e810114c40340309d1d]))))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 293 296
  1 (-12) [] [0x4202d0080049c001])) (.tip (readPivot 1088 1090 1 (-12) [] []))) (.fork (.tip
  (readPivot 906 908 1 (-12) [] [])) (.tip (readPivot 171 174 1 6 [] [])))) (.fork (.fork (.tip
  (readPivot 981 983 1 12 [] [])) (.tip (readPivot 557 559 1 12 [] [0x42033008008b8001]))) (.fork
  (.tip (readPivot 855 857 1 12 [] [])) (.tip (readPivot 1005 1008 1 (-6)
  [0x1080c23a080839801f817474101063c002]
  [0x840541d02a013a3a0808870e80b43a04e0284741010fca1017404007dee80b43a05a0284741010f0c004])))))
  (.fork (.fork (.fork (.tip (readPivot 471 473 1 12 [] [0x4203300800760001])) (.tip (readPivot 1146
  1149 1 (-6) [] []))) (.fork (.tip (readPivot 39 41 1 12 [0x2081747410101cc001]
  [0x42033008000a0001])) (.tip (readPivot 490 492 1 (-12) [] [])))) (.fork (.fork (.tip (readPivot
  622 624 1 12 [] [])) (.tip (readPivot 892 181 1 (-12)
  [0x3d0309d1d060415401080c27408082300218184e81010438003]
  [0x1080e43a07202747410108d1d01387409c0509d020208ac202d008002d0003]))) (.fork (.tip (readPivot 1119
  1121 1 12 [] [])) (.tip (readPivot 1314 741 2 12
  [0x2e8e82020b600740613a3a0c082b401f0184e810104fc03a02ea11d0604123840623a02f0100035000c,
  0x9201f017474101070c03c02e8e82020e1007c0613a04041a601040c27408082fc01f8184e810105d0044,
  0x7c0613a04041df00f00ba3a08083]
  [0xe00613a3a0c086de0380184e8e8302182c202d00800b9005802ea11d0604218740481d02401000830008,
  0x1d01b0740d80509d020228a00500613a3a0c087fe0380184e8e83021de80])))))) (.fork (.fork (.fork (.fork
  (.tip (readPivot 637 639 1 (-12) [] [])) (.tip (readPivot 768 774 2 (-24)
  [0x420308e820205e008204000ce02101847410100c8003] [0xe80a83a05402001de9d03600800c14002]))) (.fork
  (.tip (readPivot 679 681 1 (-12) [] [])) (.tip (readPivot 437 443 2 12
  [0xee02101847410105640360308e82020a9807e0613a040414b00f80c274080826801f01847410104c4008,
  0x1f81000c400820611d040417f00f80c23a08082]
  [0x3600800f2407002ea11d060422e840481d0240100076210198740cc04000ec00400ba847418100f0008,
  0x700309d1d06044c03a062818474101516dd0120740d00508e820222dc2])))) (.fork (.fork (.tip (readPivot
  575 1371 1 24 [] [])) (.tip (readPivot 572 280 1 24 [] [0x420360080045c001]))) (.fork (.tip
  (readPivot 1329 1332 1 (-6) [] [])) (.tip (readPivot 549 551 1 (-12) [] [0x4202d00800898001])))))
  (.fork (.fork (.fork (.tip (readPivot 101 1067 1 12 [] [0x1d033008010a8001])) (.tip (readPivot 408
  411 1 (-12) [] [0x4202d00800668001]))) (.fork (.tip (readPivot 645 1366 1 (-12) []
  [0x4202d00801554001])) (.tip (readPivot 344 1159 1 (-12)
  [0x20014800e00ba3a080825a020810008880780611d040410501200ba3a08081c001c0184e8101037400c,
  0x4041b6012008006bc03002e8e82020cf007805d1d040418300f00c23a08082f201e817474101055c044, 0x820613a]
  [0x7405f1d02fc100490a10138e80a43a0440300121420361d0150740f006001a5740781d03c0100068c008,
  0x1040c2747418152c80600309d1d06044b201040c2747418151540600309d1d0604455])))) (.fork (.fork (.tip
  (readPivot 99 107 1 (-6) [0x20818474101016c001] [0x740cc0308e8202061c2031808001a8002])) (.tip
  (readPivot 1289 1363 3 24 [0x4402e8e820209580740613a04040bf00e808002f4003]
  [0x847418148f403802ea11d060423d00400ba8474181045c03f02ea11d06050fb00e00ba847418103ec011,
  0x30410053fa10190740c804004fe8406c3a02a0100136805802e8e820226880380611d040438100fc0ba,
  0x2fc100555610190740b80400555740541d02a0100152404102e8e8202a90009005d1d0404520840609d,
  0x840611d02f8100559a101a0740b00400566840609d]))) (.fork (.tip (readPivot 969 972 1 (-12) [] []))
  (.tip (readPivot 1297 1106 1 6 [0xfc080077c03f0308e82020ad007e05d1d040412300fc08002f0004]
  [0x1080d8740661d033018014521018ce80c63a063030022880b00611d04043bd01180ba84741810584004])))))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 1257 1259 1 (-12) [] [])) (.tip
  (readPivot 353 356 1 6 [] []))) (.fork (.tip (readPivot 949 952 1 (-8) [] [0x3a02e00800edc001]))
  (.tip (readPivot 1263 1266 1 (-12) [] [0x320174741010908001])))) (.fork (.fork (.tip (readPivot 65
  67 1 (-12) [] [])) (.tip (readPivot 731 733 1 12 [] []))) (.fork (.tip (readPivot 100 109 1 (-12)
  [] [0x1d02d008001b0001])) (.tip (readPivot 552 555 1 (-6) [] []))))) (.fork (.fork (.fork (.tip
  (readPivot 363 366 1 (-12) [] [0x4202d008005b4001])) (.tip (readPivot 1076 1079 1 (-12) [] [])))
  (.fork (.tip (readPivot 51 695 1 (-6) [] [0x1d02e80800ad8001])) (.tip (readPivot 884 1306 1 (-12)
  [0x210100096007c0613a040411900f00ba3a080821602101847410102e0004] [])))) (.fork (.fork (.tip
  (readPivot 317 319 1 (-12) [] [])) (.tip (readPivot 769 771 1 12 [] []))) (.fork (.tip (readPivot
  1278 1372 1 24 [] [0x7e05d1d04054d700e00ba3a08089ae0260184741010410003])) (.tip (readPivot 456 459
  1 6 [] [0x840663a03301000750001])))))) (.fork (.fork (.fork (.fork (.tip (readPivot 301 335 1
  (-12) [] [])) (.tip (readPivot 1078 1081 1 (-12) [] [0x4202d008010e0001]))) (.fork (.tip
  (readPivot 505 1103 1 (-12) [] [])) (.tip (readPivot 912 964 1 (-6) [] [0x3a02e80800f0c001]))))
  (.fork (.fork (.tip (readPivot 589 592 1 (-12) [0xf40c274080803401e8174741010044002]
  [0x1080b4020024f840721d02701000364002])) (.tip (readPivot 1202 1116 1 12 []
  [0xe816804008b60230184e810100f0002]))) (.fork (.tip (readPivot 700 702 1 (-12) []
  [0x4202d00800af4001])) (.tip (readPivot 1051 776 1 12
  [0x8205d1d040418500fc0c27408082d401f8184741010304003]
  [0x980613a3a0c087c8e80b402003078405a1d02d01000be4003]))))) (.fork (.fork (.fork (.tip (readPivot
  715 841 1 (-12) [] [0x3a02d00800d20001])) (.tip (readPivot 182 184 1 12 [] []))) (.fork (.tip
  (readPivot 796 383 1 (-12) [0x210184e810101e4001] [0xb005d423a0c0818602601747410101a8002])) (.tip
  (readPivot 485 488 2 24 [0x1f01000ce0082040032801f0184741010304003]
  [0x2101b0740a804002f901600ba3a08084000140184e8101078c003])))) (.fork (.fork (.tip (readPivot 191
  194 1 (-12) [] [])) (.tip (readPivot 1342 1348 3 36
  [0x70032010006580740613a04040bf014808002f40410308e820204a008c040010001d0184e81010124007,
  0x8c04002]
  [0x847418108f5d0120740f0040011d01600ba8474181045c03f02ea11d06050fb00500ba847418103ec010,
  0x27f420361d01b07409006004da01900c23a08087020140184e81010a5803f02ea11d060523d00e00ba,
  0x7ae80bf3a0610300aaac202a1d0170740d006005558404801002a4c202fce817e08029fd080b83a05c02,
  0x4202f9d016e740ba0601566840581d0240100159a101]))) (.fork (.tip (readPivot 269 272 1 36
  [0x23010006200860611d04040c000f008001ac003]
  [0x91806402ea11d06041208405f1d0304100435a10118740ec04000d68406081008694203200800348008,
  0x820611d04054ed01200c23a08089da0320184e8101])) (.tip (readPivot 431 441 1 6
  [0x2001e100e80c274080839001e8184e8101071404802e8e82020cf008c040029001f0184741010414007,
  0x10c08007ac03e]
  [0x6001a301300ba3a08082ed080d87405a1d0330180057c04c0309d1d06040af00d00c274741810290014,
  0x68e80d23a06903000e900680613a04041cc01300c274080836b080a83a05402000d2c20271d0108740a8,
  0x7408087540230184e81010e5403a02e8e82021783a0304e81820802485080b4740641d0350180090a101,
  0x6054b200900c2747418112c80580309d1d060447800d00c27474181115401c0309d1d060443e00e80c2,
  0x2301847410114a803e0309d1d]))))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 327 330 1
  12 [] [])) (.tip (readPivot 560 563 1 12 [] []))) (.fork (.tip (readPivot 685 687 1 12 [] []))
  (.tip (readPivot 1324 1327 1 6 [] [])))) (.fork (.fork (.tip (readPivot 605 607 1 (-12) [] []))
  (.tip (readPivot 566 568 1 12 [] []))) (.fork (.tip (readPivot 1381 1383 1 12 []
  [0x4203300801598001])) (.tip (readPivot 886 478 1 (-12)
  [0x218184e8e83020aa007c0613a040411801140c274080821c0220184e810100ac004]
  [0x747410108d21016804003bae80e43a0720284e81010455d017e0613a04050ef740500184e810103bc005,
  0x10809c3a04e02]))))) (.fork (.fork (.fork (.tip (readPivot 472 475 1 (-12) [] [])) (.tip
  (readPivot 1235 1237 1 12 [] []))) (.fork (.tip (readPivot 975 978 1 (-12) [] [])) (.tip
  (readPivot 940 942 1 12 [0x410309d020209a007e05d423a0c082160208184e81010190003]
  [0xe80b402003ad00d00ba847418108b8002])))) (.fork (.fork (.tip (readPivot 1377 215 1 (-36) []
  [0x1d02700800358001])) (.tip (readPivot 253 255 1 (-12) [] []))) (.fork (.tip (readPivot 1293 1295
  1 (-12) [] [])) (.tip (readPivot 350 352 1 (-12) [0x84040029001f0184741010414002]
  [0x4202d0e8198080048401a0184e8e83021131d0330080057c003])))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 123 125 1 (-12) [] [])) (.tip (readPivot 628 630 1 12 [] []))) (.fork (.tip (readPivot
  893 895 1 (-12) [] [])) (.tip (readPivot 665 1254 3 (-36)
  [0x4202e8e82020958074040019601e8184e810102fc003]
  [0x390180139610198e80b404004da01040ba8474181494804802ea11d060425200a00ba8474181045c005,
  0x1080e4740721d])))) (.fork (.fork (.tip (readPivot 692 122 1 6 [] [])) (.tip (readPivot 1246 1249
  1 12 [] []))) (.fork (.tip (readPivot 656 672 1 12 [] [0x1080b47405a1d02d01800a7c001])) (.tip
  (readPivot 921 924 1 (-12) [0x1040c23a080838e02081000d5807e05d423a0c082160208184e81010190004]
  [0x1080b4020039b840541d02a0100076210198740cc04000ec00d00ba847418100f0004]))))) (.fork (.fork
  (.fork (.tip (readPivot 683 55 1 (-12) [] [0x1a0184e81010b0c001])) (.tip (readPivot 1252 286 1
  (-8) [0x1040c274080817e0208184e810100a8002] [0x22017508e830212a3a03200800474002]))) (.fork (.tip
  (readPivot 1220 1223 1 24 [] [0x4203600801318001])) (.tip (readPivot 225 360 2 24
  [0x40415a00f00c2747418104fdd017c740ba0508e820209180880613a3a0c0817801f01847410101a400c,
  0x84e8e83020bf007c05d1d040417801040c2747418105d210188e80c63a06303000b63a02f8e817c0a13a,
  0xe80be3a05f02000d6807c0613a04041aa00f80c23a080831201f81]
  [0x7474101483210110740a804e8e82021061d02a00ba3a080840a01a0184e8e83020c61d02a0080059c00d,
  0xef5d0184740c20509d0202982ba0340e81a00a13a04043057406c1d03601423a0808431080bf3a05e82,
  0x7e740bf0509d02029ffba02e0e81700a13a04043ff740609d030414274080a77ae80e03a0700284e8101,
  0xe80a83a054028474101118dd01])))) (.fork (.fork (.tip (readPivot 193 196 1 (-12)
  [0x1f81747410101e4001] [0x1080b47405a1d02d0180030c001])) (.tip (readPivot 517 1186 1 (-6)
  [0x7a0613a040416900f80ba3a080827401f017474101040c003] []))) (.fork (.tip (readPivot 1111 1114 1
  (-12) [] [])) (.tip (readPivot 32 48 1 (-12) [0x3f0309d020202380820611d04040450104080004c003]
  [0x680613a040416d8406601000a700680611d040414100d00ba847418100d4004])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readPivot 1395 1397 1 12 [] [0x42033008015d0001])) (.tip (readPivot
  160 163 1 12 [] []))) (.fork (.tip (readPivot 846 910 1 12 [] [])) (.tip (readPivot 74 76 1 12 []
  [])))) (.fork (.fork (.tip (readPivot 336 338 1 12 [] [0x2601747410100d4001])) (.tip (readPivot
  614 617 1 (-12) [] []))) (.fork (.tip (readPivot 1025 1027 1 (-12) [] [])) (.tip (readPivot 1086
  1305 1 12 [] [0x500611d04041d801300c23a08081d801a0184e810100f0003]))))) (.fork (.fork (.fork (.tip
  (readPivot 53 709 1 (-12) [] [])) (.tip (readPivot 870 597 1 4 [] [0x1d03100800950001]))) (.fork
  (.tip (readPivot 1198 1201 1 12 [] [])) (.tip (readPivot 777 414 1 (-6) [0x208184e8101064c001]
  [0x4202e80800674001])))) (.fork (.fork (.tip (readPivot 148 958 1 (-24) [0x2101847410100c8001]
  [0x1080a8740541d02a01800ef4001])) (.tip (readPivot 1144 1150 1 6 [0xf8080054c001]
  [0x260174741011302101b0740d8040045b00d00c23a08083b001d0184e810100f0004]))) (.fork (.tip (readPivot
  634 636 1 (-12) [] [0x4202d008009ec001])) (.tip (readPivot 450 452 1 (-12) [] [])))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 867 869 1 (-12) [] [0x4202d00800d90001])) (.tip (readPivot
  406 409 1 (-12) [] []))) (.fork (.tip (readPivot 690 693 1 12 [0x208174741010168001]
  [0x1080cc740661d03301800ad0001])) (.tip (readPivot 1082 1085 1 6 [] [])))) (.fork (.fork (.tip
  (readPivot 1355 1358 1 8 [] [])) (.tip (readPivot 166 169 1 (-12) [] [0x80174741010908001])))
  (.fork (.tip (readPivot 1080 357 1 (-3) [] [])) (.tip (readPivot 1317 1323 1 (-6)
  [0x3a0808332021817474101063803f02e8e82020c0c202f8e8184080020b080c27405d1d02f0180035c00b,
  0x8474181072004402ea11d06041c500fc0ba3a080837c01f01747410106f00360309d1d060419e01040ba,
  0x8405d1d04041d401280ba]
  [0x3a073028474101068c04c0309d1d06041768405d1d02e813a3a080815f080d83a06c027474101029000e,
  0x740613a3a0c085e0e80a83a054028474101074803402ea11d06041b5740609d03041423a080a346e80f2,
  0xc809d1d04044b2840541d036013a3a08088f1080e43a0720274741011156101bc740de04e8e820221f00,
  0x3a031808014aa10186740c304e8e8202a59420390e81]))))) (.fork (.fork (.fork (.tip (readPivot 705 708
  1 12 [] [0x4203300800b0c001])) (.tip (readPivot 481 484 1 (-12)
  [0x21018474101046c03f0309d1d06040ed01040c274741810304003]
  [0x1d0198740cc0509d020217cc202d0080078c002]))) (.fork (.tip (readPivot 827 829 1 (-12) []
  [0x4202d00800cf0001])) (.tip (readPivot 129 486 1 (-24)
  [0x309d1d060412100fc08003fe1017c04001d9080bc020006e010c0c23a08080ca01f81847410100c0009,
  0x7c05d1d040412f00f80c274080825202101747410104a0042]
  [0x3c00c23a08088320140184e8e83021ec80500613a3a0c085b2e80d802001e58405a1d02d01000208005, 0x1d]))))
  (.fork (.fork (.tip (readPivot 789 791 1 12 [] [])) (.tip (readPivot 1109 1333 1 6
  [0xfc080054c001] [0x8405a3a0330100116c001]))) (.fork (.tip (readPivot 117 119 1 12
  [0x1080bf3a0608200073007c0611d04040c601100c2747418102a8003] [0x42033008001d8001])) (.tip
  (readPivot 878 1325 2 12
  [0x78e80be3a06103000ad00840611d040413f01100c27474181048c03f02000ef00d80ba8474181035000d,
  0xb20210184e810107240420309d02020e100840611d04041b200f80c23a080831802101847410105fa101,
  0x230184e810107c803e0309d02020ed007c04003]
  [0x1dec20240e812008006de0140184e8e830210c3a02fc0c274080a2c2e80b83a0480284e81010584008,
  0x1d02d008014b1d0150740a80508e820228a3a0360e81b008007ff080903a04802]))))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 821 825 1 (-12) [] [0x4203300800ce0001])) (.tip (readPivot 249 252
  1 (-6) [] [0x4202e808003ec001]))) (.fork (.tip (readPivot 303 305 1 (-12) []
  [0x1a01747410104e8001])) (.tip (readPivot 538 540 1 12 [] [0x420330080086c001])))) (.fork (.fork
  (.tip (readPivot 33 36 1 12 [] [])) (.tip (readPivot 1068 1071 1 (-12) [] []))) (.fork (.tip
  (readPivot 1308 1310 1 (-12) [] [])) (.tip (readPivot 936 939 1 6
  [0x308e82020de009005d423a0c0833c01f01847410106380420309d1d060410501100c27474181035c007,
  0x4202e9d0172740bf06001c88405eba02f41000714042]
  [0x221f4203180800ea9d01b0740d80509d02020e93a02fc0c274080a346e808e3a04b0284e8101068c008,
  0x2f8e817c0a11d04054b2740461d02301423a0808964e80a83a0540284741011155d0150740a80508e82, 0x3a])))))
  (.fork (.fork (.fork (.tip (readPivot 340 1058 1 12 [] [0x3a03300801084001])) (.tip (readPivot 502
  504 1 (-12) [] []))) (.fork (.tip (readPivot 1028 1360 1 (-12) [] [])) (.tip (readPivot 1141 422 1
  6 [0x7e0611d040417900fc0ba3a080825a01f8184e81010374003] [0xe80b43a05a02001213a02e80800694002]))))
  (.fork (.fork (.tip (readPivot 265 950 1 12 [] [])) (.tip (readPivot 925 927 1 12 [] []))) (.fork
  (.tip (readPivot 905 1024 1 (-24) [] [0x3a02a00800ffc001])) (.tip (readPivot 458 461 2 12
  [0x309d0184080038a01f01847410106f00420308e82020c700840613a040414800f00c27474181035c00a,
  0x84e810107ac0420309d02020f080820611d04041dd740611d02f810007721018ce80c43a06103000e442, 0x2081]
  [0x21214203300800731d01c8740cc0509d02020d2ba03040c274080a346e80c83a06c0284e8101068c009,
  0x3a080a964e80c83a07402847410112c8e81200611d04044557405f8184e81014909d01287409c0509d02,
  0x740609d0308142])))))) (.fork (.fork (.fork (.fork (.tip (readPivot 15 17 1 12 []
  [0xd00ba3a080803601a0184e81010054002])) (.tip (readPivot 811 814 1 (-12)
  [0x3a060830006800840611d04040cd00fc0ba84741810309d017c0613a040408e7405f1d02f81000134009,
  0x8405d423a0c082080210184e810103f210182e80c104000ea00fc0ba847418103a21017ce80bf]
  [0x210150740a804e8e82021e9c202d00800cb4002]))) (.fork (.tip (readPivot 188 190 1 (-12) [] []))
  (.tip (readPivot 453 455 1 (-12) [] [])))) (.fork (.fork (.tip (readPivot 1274 1277 1 (-12) []
  [])) (.tip (readPivot 1019 1022 1 12 [] []))) (.fork (.tip (readPivot 415 418 1 6 [] [])) (.tip
  (readPivot 1299 1301 1 (-12) [0x1040c23a08082b4020817474101048c002] [0x4202d00801450001])))))
  (.fork (.fork (.fork (.tip (readPivot 220 222 1 (-12) [] [])) (.tip (readPivot 837 1315 1 (-12) []
  [0x1300c23a08087fe0140184741010ef4002]))) (.fork (.tip (readPivot 635 284 1 (-12) [] [])) (.tip
  (readPivot 464 467 1 6 [0x1f0184741010414001] [0x4203180800748001])))) (.fork (.fork (.tip
  (readPivot 388 835 1 12 [] [0x3a03300800d08001])) (.tip (readPivot 1268 1270 1 12 [] []))) (.fork
  (.tip (readPivot 128 131 1 (-12) [0xf40c23a08080ca02081847410100c0002]
  [0x1d02400c23a080883202c0184e8e83021ec9d03300800208003])) (.tip (readPivot 612 544 1 (-24)
  [0xbe02081000a70088040028c0220184e810104f803c0308e8202071007e040019201f818474101021c00c,
  0x20019800f80ba3a0808324021017474101061c0440309d02020c280700611d040416a01080c23a08082, 0x3e]
  [0xfc0ba84741814c1c00802ea11d060430700a00ba847418108a1d0150040043e038018474101078c00b,
  0x226c202fce817e08027c9080a07406c1d02e01800f900100308e82021b6420241d0150740a80600345,
  0x3a02a0e81500800a22e80f03a04802])))))))))))

end KnightMoveScan

end Knot
