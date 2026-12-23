/-
Data of the scan of the diagram with 38 crossings, part 22.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data21

/-!
# Data of the scan of the counterexample, part 22

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 34 to 35 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 34. -/
noncomputable def step34 : Step where
  points := [58, 69]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1d8b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork
    (.tip ([0x428b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork
    (.tip ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x428b11d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d8b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x1d8b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x448b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork
    (.tip ([0x448b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork
    (.tip ([0x448b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x448b11d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x428b11d04]))) (.fork (.tip ([0x448b11d04]))
    (.tip ([0x1d8b11d04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x448b11d04]))
    (.tip ([0x428b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x1d8b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x448b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x428b11d04]))) (.tip ([0x428b11d04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d8b11d04]))
    (.tip ([0x1d8b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x428b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x448b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x1d8b11d04]))) (.tip ([0x448b11d04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x1d8b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x448b11d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x448b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x428b11d04]))) (.fork (.tip ([0x428b11d04]))
    (.tip ([0x428b11d04])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d8b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x1d8b11d04]))) (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d8b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x428b11d04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x428b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork
    (.tip ([0x448b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04])))) (.fork (.fork (.fork
    (.tip ([0x448b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x448b11d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d8b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.tip ([0x428b11d04]))
    (.tip ([0x448b11d04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x428b11d04]))
    (.tip ([0x428b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x1d8b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x428b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x448b11d04]))) (.tip ([0x428b11d04]))))) (.fork (.fork (.fork (.fork (.tip ([0x448b11d04]))
    (.tip ([0x428b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x428b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x428b11d04]))) (.tip ([0x448b11d04]))) (.fork (.tip ([0x428b11d04])) (.tip
    ([0x448b11d04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x448b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x448b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x428b11d04]))) (.tip ([0x448b11d04]))))) (.fork (.fork (.fork (.fork (.tip ([0x428b11d04]))
    (.tip ([0x1d8b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x1d8b11d04]))) (.tip ([0x428b11d04])))) (.fork (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x1d8b11d04]))) (.tip ([0x448b11d04]))) (.fork (.tip ([0x428b11d04])) (.tip
    ([0x428b11d04]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d8b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x448b11d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d8b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x1d8b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork
    (.tip ([0x448b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork
    (.tip ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x428b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip
    ([0x1d8b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.tip ([0x428b11d04]))
    (.tip ([0x1d8b11d04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x428b11d04]))
    (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x1d8b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x428b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x1d8b11d04]))) (.tip ([0x428b11d04]))))) (.fork (.fork (.fork (.fork (.tip ([0x448b11d04]))
    (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x448b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x428b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x1d8b11d04]))) (.tip ([0x448b11d04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x448b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x428b11d04])))) (.fork (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x428b11d04]))) (.fork (.tip ([0x428b11d04]))
    (.tip ([0x448b11d04])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d8b11d04])) (.tip ([0x428b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip
    ([0x448b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x448b11d04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x428b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork
    (.tip ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x428b11d04])))) (.fork (.fork (.fork
    (.tip ([0x428b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d8b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x448b11d04]))) (.tip ([0x1d8b11d04])))) (.fork (.fork (.fork (.tip
    ([0x428b11d04])) (.tip ([0x1d8b11d04]))) (.tip ([0x428b11d04]))) (.fork (.tip ([0x428b11d04]))
    (.tip ([0x428b11d04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x448b11d04]))
    (.tip ([0x428b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x448b11d04])) (.tip
    ([0x1d8b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x428b11d04]))) (.tip ([0x448b11d04]))))) (.fork (.fork (.fork (.fork (.tip ([0x448b11d04]))
    (.tip ([0x428b11d04]))) (.tip ([0x448b11d04]))) (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x448b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x428b11d04]))) (.tip ([0x448b11d04]))) (.fork (.tip ([0x428b11d04])) (.tip
    ([0x448b11d04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d8b11d04])) (.tip
    ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x428b11d04]))) (.tip ([0x448b11d04])))) (.fork (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x448b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x1d8b11d04]))) (.tip ([0x448b11d04]))))) (.fork (.fork (.fork (.fork (.tip ([0x428b11d04]))
    (.tip ([0x428b11d04]))) (.tip ([0x428b11d04]))) (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x1d8b11d04]))) (.tip ([0x428b11d04])))) (.fork (.fork (.fork (.tip ([0x428b11d04])) (.tip
    ([0x1d8b11d04]))) (.tip ([0x448b11d04]))) (.fork (.tip ([0x428b11d04])) (.tip
    ([0x428b11d04])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d8b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x428b15d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d8b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x1d8b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x458b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork
    (.tip ([0x458b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork
    (.tip ([0x458b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x458b15d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x428b15d04]))) (.fork (.tip ([0x458b15d04]))
    (.tip ([0x1d8b15d04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x458b15d04]))
    (.tip ([0x428b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x1d8b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x458b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x428b15d04]))) (.tip ([0x428b15d04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d8b15d04]))
    (.tip ([0x1d8b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x428b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x458b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x1d8b15d04]))) (.tip ([0x458b15d04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x1d8b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x458b15d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x458b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x428b15d04]))) (.fork (.tip ([0x428b15d04]))
    (.tip ([0x428b15d04])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d8b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x1d8b15d04]))) (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d8b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x428b15d04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x428b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork
    (.tip ([0x458b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04])))) (.fork (.fork (.fork
    (.tip ([0x458b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x458b15d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d8b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.tip ([0x428b15d04]))
    (.tip ([0x458b15d04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x428b15d04]))
    (.tip ([0x428b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x1d8b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x428b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x458b15d04]))) (.tip ([0x428b15d04]))))) (.fork (.fork (.fork (.fork (.tip ([0x458b15d04]))
    (.tip ([0x428b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x428b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x428b15d04]))) (.tip ([0x458b15d04]))) (.fork (.tip ([0x428b15d04])) (.tip
    ([0x458b15d04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x458b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x458b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x428b15d04]))) (.tip ([0x458b15d04]))))) (.fork (.fork (.fork (.fork (.tip ([0x428b15d04]))
    (.tip ([0x1d8b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x1d8b15d04]))) (.tip ([0x428b15d04])))) (.fork (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x1d8b15d04]))) (.tip ([0x458b15d04]))) (.fork (.tip ([0x428b15d04])) (.tip
    ([0x428b15d04]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d8b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x458b15d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d8b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x1d8b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork
    (.tip ([0x458b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork
    (.tip ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x428b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x1d8b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.tip ([0x428b15d04]))
    (.tip ([0x1d8b15d04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x428b15d04]))
    (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x1d8b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x428b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x1d8b15d04]))) (.tip ([0x428b15d04]))))) (.fork (.fork (.fork (.fork (.tip ([0x458b15d04]))
    (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x458b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x428b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x1d8b15d04]))) (.tip ([0x458b15d04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x458b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x428b15d04])))) (.fork (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x428b15d04]))) (.fork (.tip ([0x428b15d04]))
    (.tip ([0x458b15d04])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d8b15d04])) (.tip ([0x428b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip
    ([0x458b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x458b15d04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x428b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork
    (.tip ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x428b15d04])))) (.fork (.fork (.fork
    (.tip ([0x428b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d8b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x458b15d04]))) (.tip ([0x1d8b15d04])))) (.fork (.fork (.fork (.tip
    ([0x428b15d04])) (.tip ([0x1d8b15d04]))) (.tip ([0x428b15d04]))) (.fork (.tip ([0x428b15d04]))
    (.tip ([0x428b15d04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x458b15d04]))
    (.tip ([0x428b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x458b15d04])) (.tip
    ([0x1d8b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x428b15d04]))) (.tip ([0x458b15d04]))))) (.fork (.fork (.fork (.fork (.tip ([0x458b15d04]))
    (.tip ([0x428b15d04]))) (.tip ([0x458b15d04]))) (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x458b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x428b15d04]))) (.tip ([0x458b15d04]))) (.fork (.tip ([0x428b15d04])) (.tip
    ([0x458b15d04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d8b15d04])) (.tip
    ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x428b15d04]))) (.tip ([0x458b15d04])))) (.fork (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x458b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x1d8b15d04]))) (.tip ([0x458b15d04]))))) (.fork (.fork (.fork (.fork (.tip ([0x428b15d04]))
    (.tip ([0x428b15d04]))) (.tip ([0x428b15d04]))) (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x1d8b15d04]))) (.tip ([0x428b15d04])))) (.fork (.fork (.fork (.tip ([0x428b15d04])) (.tip
    ([0x1d8b15d04]))) (.tip ([0x458b15d04]))) (.fork (.tip ([0x428b15d04])) (.tip
    ([0x428b15d04]))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 621)) (.tip 299)) (.fork (.fork (.tip 152) (.tip 780)) (.tip 448))) (.fork (.fork
    (.fork (.tip 75) (.tip 700)) (.tip 372)) (.fork (.fork (.tip 229) (.tip 859)) (.tip 538))))
    (.fork (.fork (.fork (.fork (.tip 38) (.tip 661)) (.tip 333)) (.fork (.fork (.tip 196) (.tip
    818)) (.tip 494))) (.fork (.fork (.fork (.tip 114) (.tip 743)) (.tip 408)) (.fork (.fork (.tip
    263) (.tip 897)) (.tip 581))))) (.fork (.fork (.fork (.fork (.fork (.tip 19) (.tip 641)) (.tip
    316)) (.fork (.fork (.tip 175) (.tip 796)) (.tip 472))) (.fork (.fork (.fork (.tip 93) (.tip
    722)) (.tip 389)) (.fork (.fork (.tip 247) (.tip 878)) (.tip 557)))) (.fork (.fork (.fork (.fork
    (.tip 57) (.tip 681)) (.tip 351)) (.fork (.fork (.tip 213) (.tip 840)) (.tip 518))) (.fork
    (.fork (.fork (.tip 133) (.tip 762)) (.tip 430)) (.fork (.tip 282) (.tip 603)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 9) (.tip 632)) (.tip 308)) (.fork (.fork (.tip 163) (.tip
    788)) (.tip 460))) (.fork (.fork (.fork (.tip 83) (.tip 712)) (.tip 380)) (.fork (.fork (.tip
    238) (.tip 869)) (.tip 548)))) (.fork (.fork (.fork (.fork (.tip 46) (.tip 672)) (.tip 342))
    (.fork (.fork (.tip 205) (.tip 830)) (.tip 506))) (.fork (.fork (.fork (.tip 122) (.tip 753))
    (.tip 418)) (.fork (.fork (.tip 273) (.tip 907)) (.tip 591))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 28) (.tip 651)) (.tip 325)) (.fork (.fork (.tip 186) (.tip 807)) (.tip 482)))
    (.fork (.fork (.fork (.tip 103) (.tip 733)) (.tip 397)) (.fork (.fork (.tip 255) (.tip 888))
    (.tip 569)))) (.fork (.fork (.fork (.fork (.tip 65) (.tip 691)) (.tip 362)) (.fork (.fork (.tip
    221) (.tip 851)) (.tip 529))) (.fork (.fork (.fork (.tip 141) (.tip 772)) (.tip 438)) (.fork
    (.tip 291) (.tip 612))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip
    627)) (.tip 303)) (.fork (.fork (.tip 157) (.tip 784)) (.tip 454))) (.fork (.fork (.fork (.tip
    79) (.tip 706)) (.tip 376)) (.fork (.fork (.tip 233) (.tip 863)) (.tip 543)))) (.fork (.fork
    (.fork (.fork (.tip 42) (.tip 667)) (.tip 337)) (.fork (.fork (.tip 200) (.tip 824)) (.tip
    500))) (.fork (.fork (.fork (.tip 118) (.tip 747)) (.tip 413)) (.fork (.fork (.tip 267) (.tip
    903)) (.tip 586))))) (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 647)) (.tip 321)) (.fork
    (.fork (.tip 181) (.tip 801)) (.tip 478))) (.fork (.fork (.fork (.tip 98) (.tip 728)) (.tip
    393)) (.fork (.fork (.tip 251) (.tip 883)) (.tip 563)))) (.fork (.fork (.fork (.fork (.tip 61)
    (.tip 686)) (.tip 356)) (.fork (.fork (.tip 217) (.tip 845)) (.tip 524))) (.fork (.fork (.fork
    (.tip 137) (.tip 767)) (.tip 434)) (.fork (.tip 287) (.tip 607)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 14) (.tip 637)) (.tip 312)) (.fork (.fork (.tip 169) (.tip 792)) (.tip
    466))) (.fork (.fork (.fork (.tip 89) (.tip 717)) (.tip 385)) (.fork (.fork (.tip 243) (.tip
    873)) (.tip 552)))) (.fork (.fork (.fork (.fork (.tip 51) (.tip 677)) (.tip 346)) (.fork (.fork
    (.tip 209) (.tip 835)) (.tip 512))) (.fork (.fork (.fork (.tip 128) (.tip 758)) (.tip 424))
    (.fork (.tip 278) (.tip 597))))) (.fork (.fork (.fork (.fork (.fork (.tip 34) (.tip 655)) (.tip
    329)) (.fork (.fork (.tip 191) (.tip 813)) (.tip 488))) (.fork (.fork (.fork (.tip 109) (.tip
    737)) (.tip 403)) (.fork (.fork (.tip 259) (.tip 893)) (.tip 575)))) (.fork (.fork (.fork (.fork
    (.tip 71) (.tip 696)) (.tip 368)) (.fork (.fork (.tip 225) (.tip 855)) (.tip 534))) (.fork
    (.fork (.fork (.tip 147) (.tip 776)) (.tip 442)) (.fork (.tip 295) (.tip 617)))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip 624)) (.tip 301)) (.fork (.fork
    (.tip 154) (.tip 782)) (.tip 451))) (.fork (.fork (.fork (.tip 77) (.tip 703)) (.tip 374))
    (.fork (.fork (.tip 231) (.tip 861)) (.tip 540)))) (.fork (.fork (.fork (.fork (.tip 40) (.tip
    664)) (.tip 335)) (.fork (.fork (.tip 198) (.tip 821)) (.tip 497))) (.fork (.fork (.fork (.tip
    116) (.tip 745)) (.tip 410)) (.fork (.fork (.tip 265) (.tip 900)) (.tip 584))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 22) (.tip 644)) (.tip 318)) (.fork (.fork (.tip 178) (.tip 799))
    (.tip 475))) (.fork (.fork (.fork (.tip 96) (.tip 725)) (.tip 391)) (.fork (.fork (.tip 249)
    (.tip 880)) (.tip 560)))) (.fork (.fork (.fork (.fork (.tip 59) (.tip 684)) (.tip 353)) (.fork
    (.fork (.tip 215) (.tip 843)) (.tip 521))) (.fork (.fork (.fork (.tip 135) (.tip 764)) (.tip
    432)) (.fork (.tip 285) (.tip 605)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12)
    (.tip 634)) (.tip 310)) (.fork (.fork (.tip 166) (.tip 790)) (.tip 463))) (.fork (.fork (.fork
    (.tip 86) (.tip 715)) (.tip 383)) (.fork (.fork (.tip 241) (.tip 871)) (.tip 550)))) (.fork
    (.fork (.fork (.fork (.tip 48) (.tip 674)) (.tip 344)) (.fork (.fork (.tip 207) (.tip 832))
    (.tip 509))) (.fork (.fork (.fork (.tip 125) (.tip 756)) (.tip 421)) (.fork (.fork (.tip 276)
    (.tip 909)) (.tip 594))))) (.fork (.fork (.fork (.fork (.fork (.tip 31) (.tip 653)) (.tip 327))
    (.fork (.fork (.tip 188) (.tip 810)) (.tip 485))) (.fork (.fork (.fork (.tip 106) (.tip 735))
    (.tip 400)) (.fork (.fork (.tip 257) (.tip 890)) (.tip 572)))) (.fork (.fork (.fork (.fork (.tip
    68) (.tip 694)) (.tip 365)) (.fork (.fork (.tip 223) (.tip 853)) (.tip 532))) (.fork (.fork
    (.fork (.tip 144) (.tip 774)) (.tip 440)) (.fork (.tip 293) (.tip 614))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 630)) (.tip 305)) (.fork (.fork (.tip 160)
    (.tip 786)) (.tip 457))) (.fork (.fork (.fork (.tip 81) (.tip 709)) (.tip 378)) (.fork (.fork
    (.tip 235) (.tip 866)) (.tip 546)))) (.fork (.fork (.fork (.fork (.tip 44) (.tip 670)) (.tip
    340)) (.fork (.fork (.tip 203) (.tip 827)) (.tip 503))) (.fork (.fork (.fork (.tip 120) (.tip
    750)) (.tip 415)) (.fork (.fork (.tip 270) (.tip 905)) (.tip 588))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 26) (.tip 649)) (.tip 323)) (.fork (.fork (.tip 184) (.tip 804)) (.tip
    480))) (.fork (.fork (.fork (.tip 101) (.tip 731)) (.tip 395)) (.fork (.fork (.tip 253) (.tip
    885)) (.tip 566)))) (.fork (.fork (.fork (.fork (.tip 63) (.tip 688)) (.tip 359)) (.fork (.fork
    (.tip 219) (.tip 848)) (.tip 527))) (.fork (.fork (.fork (.tip 139) (.tip 770)) (.tip 436))
    (.fork (.tip 289) (.tip 610)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip
    639)) (.tip 314)) (.fork (.fork (.tip 172) (.tip 794)) (.tip 469))) (.fork (.fork (.fork (.tip
    91) (.tip 719)) (.tip 387)) (.fork (.fork (.tip 245) (.tip 876)) (.tip 554)))) (.fork (.fork
    (.fork (.fork (.tip 54) (.tip 679)) (.tip 348)) (.fork (.fork (.tip 211) (.tip 837)) (.tip
    515))) (.fork (.fork (.fork (.tip 131) (.tip 760)) (.tip 427)) (.fork (.tip 280) (.tip 600)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip 658)) (.tip 331)) (.fork (.fork (.tip 194)
    (.tip 816)) (.tip 491))) (.fork (.fork (.fork (.tip 112) (.tip 740)) (.tip 406)) (.fork (.fork
    (.tip 261) (.tip 895)) (.tip 578)))) (.fork (.fork (.fork (.fork (.tip 73) (.tip 698)) (.tip
    370)) (.fork (.fork (.tip 227) (.tip 857)) (.tip 536))) (.fork (.fork (.fork (.tip 150) (.tip
    778)) (.tip 445)) (.fork (.tip 297) (.tip 619))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 1) (.tip 622)) (.tip 300)) (.fork (.fork (.tip 153) (.tip 781)) (.tip
    449))) (.fork (.fork (.fork (.tip 76) (.tip 701)) (.tip 373)) (.fork (.fork (.tip 230) (.tip
    860)) (.tip 539)))) (.fork (.fork (.fork (.fork (.tip 39) (.tip 662)) (.tip 334)) (.fork (.fork
    (.tip 197) (.tip 819)) (.tip 495))) (.fork (.fork (.fork (.tip 115) (.tip 744)) (.tip 409))
    (.fork (.fork (.tip 264) (.tip 898)) (.tip 582))))) (.fork (.fork (.fork (.fork (.fork (.tip 20)
    (.tip 642)) (.tip 317)) (.fork (.fork (.tip 176) (.tip 797)) (.tip 473))) (.fork (.fork (.fork
    (.tip 94) (.tip 723)) (.tip 390)) (.fork (.fork (.tip 248) (.tip 879)) (.tip 558)))) (.fork
    (.fork (.fork (.fork (.tip 58) (.tip 682)) (.tip 352)) (.fork (.fork (.tip 214) (.tip 841))
    (.tip 519))) (.fork (.fork (.fork (.tip 134) (.tip 763)) (.tip 431)) (.fork (.tip 283) (.tip
    604)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip 633)) (.tip 309)) (.fork
    (.fork (.tip 164) (.tip 789)) (.tip 461))) (.fork (.fork (.fork (.tip 84) (.tip 713)) (.tip
    381)) (.fork (.fork (.tip 239) (.tip 870)) (.tip 549)))) (.fork (.fork (.fork (.fork (.tip 47)
    (.tip 673)) (.tip 343)) (.fork (.fork (.tip 206) (.tip 831)) (.tip 507))) (.fork (.fork (.fork
    (.tip 123) (.tip 754)) (.tip 419)) (.fork (.fork (.tip 274) (.tip 908)) (.tip 592))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 29) (.tip 652)) (.tip 326)) (.fork (.fork (.tip 187) (.tip
    808)) (.tip 483))) (.fork (.fork (.fork (.tip 104) (.tip 734)) (.tip 398)) (.fork (.fork (.tip
    256) (.tip 889)) (.tip 570)))) (.fork (.fork (.fork (.fork (.tip 66) (.tip 692)) (.tip 363))
    (.fork (.fork (.tip 222) (.tip 852)) (.tip 530))) (.fork (.fork (.fork (.tip 142) (.tip 773))
    (.tip 439)) (.fork (.tip 292) (.tip 613))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 5) (.tip 628)) (.tip 304)) (.fork (.fork (.tip 158) (.tip 785)) (.tip 455))) (.fork (.fork
    (.fork (.tip 80) (.tip 707)) (.tip 377)) (.fork (.fork (.tip 234) (.tip 864)) (.tip 544))))
    (.fork (.fork (.fork (.fork (.tip 43) (.tip 668)) (.tip 338)) (.fork (.fork (.tip 201) (.tip
    825)) (.tip 501))) (.fork (.fork (.fork (.tip 119) (.tip 748)) (.tip 414)) (.fork (.fork (.tip
    268) (.tip 904)) (.tip 587))))) (.fork (.fork (.fork (.fork (.fork (.tip 25) (.tip 648)) (.tip
    322)) (.fork (.fork (.tip 182) (.tip 802)) (.tip 479))) (.fork (.fork (.fork (.tip 99) (.tip
    729)) (.tip 394)) (.fork (.fork (.tip 252) (.tip 884)) (.tip 564)))) (.fork (.fork (.fork (.fork
    (.tip 62) (.tip 687)) (.tip 357)) (.fork (.fork (.tip 218) (.tip 846)) (.tip 525))) (.fork
    (.fork (.fork (.tip 138) (.tip 768)) (.tip 435)) (.fork (.tip 288) (.tip 608)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 15) (.tip 638)) (.tip 313)) (.fork (.fork (.tip 170) (.tip
    793)) (.tip 467))) (.fork (.fork (.fork (.tip 90) (.tip 718)) (.tip 386)) (.fork (.fork (.tip
    244) (.tip 874)) (.tip 553)))) (.fork (.fork (.fork (.fork (.tip 52) (.tip 678)) (.tip 347))
    (.fork (.fork (.tip 210) (.tip 836)) (.tip 513))) (.fork (.fork (.fork (.tip 129) (.tip 759))
    (.tip 425)) (.fork (.tip 279) (.tip 598))))) (.fork (.fork (.fork (.fork (.fork (.tip 35) (.tip
    656)) (.tip 330)) (.fork (.fork (.tip 192) (.tip 814)) (.tip 489))) (.fork (.fork (.fork (.tip
    110) (.tip 738)) (.tip 404)) (.fork (.fork (.tip 260) (.tip 894)) (.tip 576)))) (.fork (.fork
    (.fork (.fork (.tip 72) (.tip 697)) (.tip 369)) (.fork (.fork (.tip 226) (.tip 856)) (.tip
    535))) (.fork (.fork (.fork (.tip 148) (.tip 777)) (.tip 443)) (.fork (.tip 296) (.tip
    618)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 625)) (.tip
    302)) (.fork (.fork (.tip 155) (.tip 783)) (.tip 452))) (.fork (.fork (.fork (.tip 78) (.tip
    704)) (.tip 375)) (.fork (.fork (.tip 232) (.tip 862)) (.tip 541)))) (.fork (.fork (.fork (.fork
    (.tip 41) (.tip 665)) (.tip 336)) (.fork (.fork (.tip 199) (.tip 822)) (.tip 498))) (.fork
    (.fork (.fork (.tip 117) (.tip 746)) (.tip 411)) (.fork (.fork (.tip 266) (.tip 901)) (.tip
    585))))) (.fork (.fork (.fork (.fork (.fork (.tip 23) (.tip 645)) (.tip 319)) (.fork (.fork
    (.tip 179) (.tip 800)) (.tip 476))) (.fork (.fork (.fork (.tip 97) (.tip 726)) (.tip 392))
    (.fork (.fork (.tip 250) (.tip 881)) (.tip 561)))) (.fork (.fork (.fork (.fork (.tip 60) (.tip
    685)) (.tip 354)) (.fork (.fork (.tip 216) (.tip 844)) (.tip 522))) (.fork (.fork (.fork (.tip
    136) (.tip 765)) (.tip 433)) (.fork (.tip 286) (.tip 606)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 13) (.tip 635)) (.tip 311)) (.fork (.fork (.tip 167) (.tip 791)) (.tip
    464))) (.fork (.fork (.fork (.tip 87) (.tip 716)) (.tip 384)) (.fork (.fork (.tip 242) (.tip
    872)) (.tip 551)))) (.fork (.fork (.fork (.fork (.tip 49) (.tip 675)) (.tip 345)) (.fork (.fork
    (.tip 208) (.tip 833)) (.tip 510))) (.fork (.fork (.fork (.tip 126) (.tip 757)) (.tip 422))
    (.fork (.fork (.tip 277) (.tip 910)) (.tip 595))))) (.fork (.fork (.fork (.fork (.fork (.tip 32)
    (.tip 654)) (.tip 328)) (.fork (.fork (.tip 189) (.tip 811)) (.tip 486))) (.fork (.fork (.fork
    (.tip 107) (.tip 736)) (.tip 401)) (.fork (.fork (.tip 258) (.tip 891)) (.tip 573)))) (.fork
    (.fork (.fork (.fork (.tip 69) (.tip 695)) (.tip 366)) (.fork (.fork (.tip 224) (.tip 854))
    (.tip 533))) (.fork (.fork (.fork (.tip 145) (.tip 775)) (.tip 441)) (.fork (.tip 294) (.tip
    615))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7) (.tip 631)) (.tip 306))
    (.fork (.fork (.tip 161) (.tip 787)) (.tip 458))) (.fork (.fork (.fork (.tip 82) (.tip 710))
    (.tip 379)) (.fork (.fork (.tip 236) (.tip 867)) (.tip 547)))) (.fork (.fork (.fork (.fork (.tip
    45) (.tip 671)) (.tip 341)) (.fork (.fork (.tip 204) (.tip 828)) (.tip 504))) (.fork (.fork
    (.fork (.tip 121) (.tip 751)) (.tip 416)) (.fork (.fork (.tip 271) (.tip 906)) (.tip 589)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 650)) (.tip 324)) (.fork (.fork (.tip 185)
    (.tip 805)) (.tip 481))) (.fork (.fork (.fork (.tip 102) (.tip 732)) (.tip 396)) (.fork (.fork
    (.tip 254) (.tip 886)) (.tip 567)))) (.fork (.fork (.fork (.fork (.tip 64) (.tip 689)) (.tip
    360)) (.fork (.fork (.tip 220) (.tip 849)) (.tip 528))) (.fork (.fork (.fork (.tip 140) (.tip
    771)) (.tip 437)) (.fork (.tip 290) (.tip 611)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 17) (.tip 640)) (.tip 315)) (.fork (.fork (.tip 173) (.tip 795)) (.tip 470))) (.fork
    (.fork (.fork (.tip 92) (.tip 720)) (.tip 388)) (.fork (.fork (.tip 246) (.tip 877)) (.tip
    555)))) (.fork (.fork (.fork (.fork (.tip 55) (.tip 680)) (.tip 349)) (.fork (.fork (.tip 212)
    (.tip 838)) (.tip 516))) (.fork (.fork (.fork (.tip 132) (.tip 761)) (.tip 428)) (.fork (.tip
    281) (.tip 601))))) (.fork (.fork (.fork (.fork (.fork (.tip 37) (.tip 659)) (.tip 332)) (.fork
    (.fork (.tip 195) (.tip 817)) (.tip 492))) (.fork (.fork (.fork (.tip 113) (.tip 741)) (.tip
    407)) (.fork (.fork (.tip 262) (.tip 896)) (.tip 579)))) (.fork (.fork (.fork (.fork (.tip 74)
    (.tip 699)) (.tip 371)) (.fork (.fork (.tip 228) (.tip 858)) (.tip 537))) (.fork (.fork (.fork
    (.tip 151) (.tip 779)) (.tip 446)) (.fork (.tip 298) (.tip 620)))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 6848)) (.fork (.tip 3472) (.tip 10064))) (.fork (.fork (.tip 1728) (.tip
    8432)) (.fork (.tip 5296) (.tip 11760)))) (.fork (.fork (.fork (.tip 880) (.tip 7632)) (.fork
    (.tip 4401) (.tip 10912))) (.fork (.fork (.tip 2512) (.tip 9264)) (.tip 6144)))) (.fork (.fork
    (.fork (.fork (.tip 432) (.tip 7248)) (.fork (.tip 3920) (.tip 10544))) (.fork (.fork (.tip
    2144) (.tip 8832)) (.tip 5744))) (.fork (.fork (.fork (.tip 1312) (.tip 8016)) (.fork (.tip
    4880) (.tip 11344))) (.fork (.fork (.tip 2992) (.tip 9648)) (.tip 6496))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 224) (.tip 7024)) (.fork (.tip 3697) (.tip 10304))) (.fork (.fork (.tip
    1952) (.tip 8656)) (.tip 5536))) (.fork (.fork (.fork (.tip 1104) (.tip 7824)) (.fork (.tip
    4656) (.tip 11104))) (.fork (.fork (.tip 2736) (.tip 9456)) (.tip 6320)))) (.fork (.fork (.fork
    (.fork (.tip 672) (.tip 7456)) (.fork (.tip 4176) (.tip 10720))) (.fork (.fork (.tip 2320) (.tip
    9056)) (.tip 5920))) (.fork (.fork (.fork (.tip 1504) (.tip 8224)) (.fork (.tip 5056) (.tip
    11552))) (.fork (.fork (.tip 3217) (.tip 9841)) (.tip 6673)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 113) (.tip 6929)) (.fork (.tip 3600) (.tip 10176))) (.fork (.fork (.tip
    1840) (.tip 8528)) (.fork (.tip 5424) (.tip 11856)))) (.fork (.fork (.fork (.tip 976) (.tip
    7712)) (.fork (.tip 4528) (.tip 11008))) (.fork (.fork (.tip 2624) (.tip 9344)) (.tip 6225))))
    (.fork (.fork (.fork (.fork (.tip 544) (.tip 7360)) (.fork (.tip 4048) (.tip 10640))) (.fork
    (.fork (.tip 2225) (.tip 8944)) (.tip 5824))) (.fork (.fork (.fork (.tip 1424) (.tip 8113))
    (.fork (.tip 4976) (.tip 11440))) (.fork (.fork (.tip 3120) (.tip 9744)) (.tip 6592))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 320) (.tip 7136)) (.fork (.tip 3808) (.tip 10432))) (.fork
    (.fork (.tip 2048) (.tip 8736)) (.tip 5632))) (.fork (.fork (.fork (.tip 1201) (.tip 7904))
    (.fork (.tip 4768) (.tip 11216))) (.fork (.fork (.tip 2864) (.tip 9536)) (.tip 6400)))) (.fork
    (.fork (.fork (.fork (.tip 753) (.tip 7537)) (.fork (.tip 4288) (.tip 10816))) (.fork (.fork
    (.tip 2400) (.tip 9152)) (.tip 6048))) (.fork (.fork (.fork (.tip 1632) (.tip 8320)) (.fork
    (.tip 5184) (.tip 11648))) (.fork (.fork (.tip 3344) (.tip 9952)) (.tip 6768))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 64) (.tip 6896)) (.fork (.tip 3536) (.tip
    10112))) (.fork (.fork (.tip 1776) (.tip 8480)) (.fork (.tip 5360) (.tip 11808)))) (.fork (.fork
    (.fork (.tip 928) (.tip 7665)) (.fork (.tip 4464) (.tip 10960))) (.fork (.fork (.tip 2560) (.tip
    9297)) (.tip 6192)))) (.fork (.fork (.fork (.fork (.tip 480) (.tip 7296)) (.fork (.tip 3984)
    (.tip 10592))) (.fork (.fork (.tip 2192) (.tip 8881)) (.tip 5777))) (.fork (.fork (.fork (.tip
    1361) (.tip 8064)) (.fork (.tip 4928) (.tip 11377))) (.fork (.fork (.tip 3056) (.tip 9696))
    (.tip 6545))))) (.fork (.fork (.fork (.fork (.fork (.tip 272) (.tip 7072)) (.fork (.tip 3744)
    (.tip 10368))) (.fork (.fork (.tip 2000) (.tip 8689)) (.tip 5584))) (.fork (.fork (.fork (.tip
    1168) (.tip 7857)) (.fork (.tip 4704) (.tip 11152))) (.fork (.fork (.tip 2800) (.tip 9489))
    (.tip 6353)))) (.fork (.fork (.fork (.fork (.tip 720) (.tip 7504)) (.fork (.tip 4224) (.tip
    10769))) (.fork (.fork (.tip 2353) (.tip 9104)) (.tip 5984))) (.fork (.fork (.fork (.tip 1568)
    (.tip 8272)) (.fork (.tip 5120) (.tip 11600))) (.fork (.fork (.tip 3280) (.tip 9888)) (.tip
    6720)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip 6976)) (.fork (.tip 3664)
    (.tip 10240))) (.fork (.fork (.tip 1904) (.tip 8592)) (.fork (.tip 5488) (.tip 11920)))) (.fork
    (.fork (.fork (.tip 1040) (.tip 7776)) (.fork (.tip 4592) (.tip 11056))) (.fork (.fork (.tip
    2672) (.tip 9392)) (.tip 6272)))) (.fork (.fork (.fork (.fork (.tip 608) (.tip 7409)) (.fork
    (.tip 4112) (.tip 10673))) (.fork (.fork (.tip 2272) (.tip 8992)) (.tip 5872))) (.fork (.fork
    (.fork (.tip 1457) (.tip 8176)) (.fork (.tip 5009) (.tip 11488))) (.fork (.fork (.tip 3184)
    (.tip 9808)) (.tip 6640))))) (.fork (.fork (.fork (.fork (.fork (.tip 384) (.tip 7200)) (.fork
    (.tip 3857) (.tip 10496))) (.fork (.fork (.tip 2097) (.tip 8784)) (.tip 5681))) (.fork (.fork
    (.fork (.tip 1264) (.tip 7952)) (.fork (.tip 4832) (.tip 11280))) (.fork (.fork (.tip 2928)
    (.tip 9584)) (.tip 6448)))) (.fork (.fork (.fork (.fork (.tip 816) (.tip 7584)) (.fork (.tip
    4352) (.tip 10864))) (.fork (.fork (.tip 2464) (.tip 9216)) (.tip 6097))) (.fork (.fork (.fork
    (.tip 1681) (.tip 8369)) (.fork (.tip 5248) (.tip 11697))) (.fork (.fork (.tip 3408) (.tip
    10016)) (.tip 6801)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 32)
    (.tip 6865)) (.fork (.tip 3504) (.tip 10080))) (.fork (.fork (.tip 1745) (.tip 8464)) (.fork
    (.tip 5328) (.tip 11792)))) (.fork (.fork (.fork (.tip 912) (.tip 7648)) (.fork (.tip 4432)
    (.tip 10929))) (.fork (.fork (.tip 2528) (.tip 9280)) (.tip 6161)))) (.fork (.fork (.fork (.fork
    (.tip 448) (.tip 7264)) (.fork (.tip 3952) (.tip 10576))) (.fork (.fork (.tip 2161) (.tip 8864))
    (.tip 5760))) (.fork (.fork (.fork (.tip 1344) (.tip 8032)) (.fork (.tip 4912) (.tip 11360)))
    (.fork (.fork (.tip 3024) (.tip 9680)) (.tip 6528))))) (.fork (.fork (.fork (.fork (.fork (.tip
    241) (.tip 7056)) (.fork (.tip 3728) (.tip 10336))) (.fork (.fork (.tip 1969) (.tip 8672)) (.tip
    5553))) (.fork (.fork (.fork (.tip 1136) (.tip 7840)) (.fork (.tip 4688) (.tip 11121))) (.fork
    (.fork (.tip 2768) (.tip 9472)) (.tip 6336)))) (.fork (.fork (.fork (.fork (.tip 689) (.tip
    7473)) (.fork (.tip 4208) (.tip 10752))) (.fork (.fork (.tip 2336) (.tip 9073)) (.tip 5952)))
    (.fork (.fork (.fork (.tip 1536) (.tip 8241)) (.fork (.tip 5088) (.tip 11569))) (.fork (.fork
    (.tip 3248) (.tip 9872)) (.tip 6704)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 144)
    (.tip 6960)) (.fork (.tip 3632) (.tip 10208))) (.fork (.fork (.tip 1872) (.tip 8560)) (.fork
    (.tip 5456) (.tip 11888)))) (.fork (.fork (.fork (.tip 1008) (.tip 7744)) (.fork (.tip 4560)
    (.tip 11025))) (.fork (.fork (.tip 2641) (.tip 9361)) (.tip 6256)))) (.fork (.fork (.fork (.fork
    (.tip 576) (.tip 7392)) (.fork (.tip 4080) (.tip 10656))) (.fork (.fork (.tip 2256) (.tip 8976))
    (.tip 5841))) (.fork (.fork (.fork (.tip 1440) (.tip 8144)) (.fork (.tip 4992) (.tip 11472)))
    (.fork (.fork (.tip 3152) (.tip 9776)) (.tip 6609))))) (.fork (.fork (.fork (.fork (.fork (.tip
    352) (.tip 7168)) (.fork (.tip 3840) (.tip 10464))) (.fork (.fork (.tip 2080) (.tip 8753)) (.tip
    5664))) (.fork (.fork (.fork (.tip 1232) (.tip 7921)) (.fork (.tip 4800) (.tip 11248))) (.fork
    (.fork (.tip 2896) (.tip 9553)) (.tip 6417)))) (.fork (.fork (.fork (.fork (.tip 784) (.tip
    7568)) (.fork (.tip 4320) (.tip 10833))) (.fork (.fork (.tip 2432) (.tip 9184)) (.tip 6080)))
    (.fork (.fork (.fork (.tip 1664) (.tip 8352)) (.fork (.tip 5216) (.tip 11680))) (.fork (.fork
    (.tip 3376) (.tip 9984)) (.tip 6784))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 96) (.tip 6912)) (.fork (.tip 3568) (.tip 10144))) (.fork (.fork (.tip 1808) (.tip 8497))
    (.fork (.tip 5392) (.tip 11825)))) (.fork (.fork (.fork (.tip 945) (.tip 7696)) (.fork (.tip
    4496) (.tip 10992))) (.fork (.fork (.tip 2592) (.tip 9328)) (.tip 6208)))) (.fork (.fork (.fork
    (.fork (.tip 512) (.tip 7328)) (.fork (.tip 4016) (.tip 10609))) (.fork (.fork (.tip 2208) (.tip
    8912)) (.tip 5808))) (.fork (.fork (.fork (.tip 1392) (.tip 8096)) (.fork (.tip 4945) (.tip
    11408))) (.fork (.fork (.tip 3088) (.tip 9713)) (.tip 6576))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 288) (.tip 7104)) (.fork (.tip 3776) (.tip 10400))) (.fork (.fork (.tip 2016) (.tip
    8720)) (.tip 5600))) (.fork (.fork (.fork (.tip 1184) (.tip 7888)) (.fork (.tip 4736) (.tip
    11184))) (.fork (.fork (.tip 2832) (.tip 9520)) (.tip 6384)))) (.fork (.fork (.fork (.fork (.tip
    736) (.tip 7520)) (.fork (.tip 4256) (.tip 10800))) (.fork (.fork (.tip 2384) (.tip 9120)) (.tip
    6016))) (.fork (.fork (.fork (.tip 1600) (.tip 8288)) (.fork (.tip 5152) (.tip 11632))) (.fork
    (.fork (.tip 3312) (.tip 9920)) (.tip 6737)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    192) (.tip 6993)) (.fork (.tip 3680) (.tip 10272))) (.fork (.fork (.tip 1936) (.tip 8624))
    (.fork (.tip 5520) (.tip 11952)))) (.fork (.fork (.fork (.tip 1072) (.tip 7793)) (.fork (.tip
    4624) (.tip 11088))) (.fork (.fork (.tip 2704) (.tip 9424)) (.tip 6289)))) (.fork (.fork (.fork
    (.fork (.tip 640) (.tip 7440)) (.fork (.tip 4144) (.tip 10704))) (.fork (.fork (.tip 2289) (.tip
    9024)) (.tip 5888))) (.fork (.fork (.fork (.tip 1488) (.tip 8208)) (.fork (.tip 5040) (.tip
    11520))) (.fork (.fork (.tip 3200) (.tip 9824)) (.tip 6656))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 401) (.tip 7217)) (.fork (.tip 3888) (.tip 10513))) (.fork (.fork (.tip 2128) (.tip
    8800)) (.tip 5712))) (.fork (.fork (.fork (.tip 1296) (.tip 7984)) (.fork (.tip 4849) (.tip
    11312))) (.fork (.fork (.tip 2960) (.tip 9616)) (.tip 6464)))) (.fork (.fork (.fork (.fork (.tip
    848) (.tip 7601)) (.fork (.tip 4384) (.tip 10880))) (.fork (.fork (.tip 2481) (.tip 9233)) (.tip
    6128))) (.fork (.fork (.fork (.tip 1712) (.tip 8400)) (.fork (.tip 5265) (.tip 11728))) (.fork
    (.fork (.tip 3440) (.tip 10033)) (.tip 6832))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 16) (.tip 6864)) (.fork (.tip 3488) (.tip 10065))) (.fork (.fork
    (.tip 1744) (.tip 8448)) (.fork (.tip 5312) (.tip 11776)))) (.fork (.fork (.fork (.tip 896)
    (.tip 7633)) (.fork (.tip 4416) (.tip 10928))) (.fork (.fork (.tip 2513) (.tip 9265)) (.tip
    6160)))) (.fork (.fork (.fork (.fork (.tip 433) (.tip 7249)) (.fork (.tip 3936) (.tip 10560)))
    (.fork (.fork (.tip 2160) (.tip 8848)) (.tip 5745))) (.fork (.fork (.fork (.tip 1328) (.tip
    8017)) (.fork (.tip 4896) (.tip 11345))) (.fork (.fork (.tip 3008) (.tip 9664)) (.tip 6512)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 240) (.tip 7040)) (.fork (.tip 3712) (.tip 10320)))
    (.fork (.fork (.tip 1968) (.tip 8657)) (.tip 5552))) (.fork (.fork (.fork (.tip 1120) (.tip
    7825)) (.fork (.tip 4672) (.tip 11120))) (.fork (.fork (.tip 2752) (.tip 9457)) (.tip 6321))))
    (.fork (.fork (.fork (.fork (.tip 688) (.tip 7472)) (.fork (.tip 4192) (.tip 10736))) (.fork
    (.fork (.tip 2321) (.tip 9072)) (.tip 5936))) (.fork (.fork (.fork (.tip 1520) (.tip 8240))
    (.fork (.tip 5072) (.tip 11568))) (.fork (.fork (.tip 3232) (.tip 9856)) (.tip 6688)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 128) (.tip 6944)) (.fork (.tip 3616) (.tip 10192)))
    (.fork (.fork (.tip 1856) (.tip 8544)) (.fork (.tip 5440) (.tip 11872)))) (.fork (.fork (.fork
    (.tip 992) (.tip 7728)) (.fork (.tip 4544) (.tip 11024))) (.fork (.fork (.tip 2640) (.tip 9360))
    (.tip 6240)))) (.fork (.fork (.fork (.fork (.tip 560) (.tip 7376)) (.fork (.tip 4064) (.tip
    10641))) (.fork (.fork (.tip 2240) (.tip 8960)) (.tip 5840))) (.fork (.fork (.fork (.tip 1425)
    (.tip 8128)) (.fork (.tip 4977) (.tip 11456))) (.fork (.fork (.tip 3136) (.tip 9760)) (.tip
    6608))))) (.fork (.fork (.fork (.fork (.fork (.tip 336) (.tip 7152)) (.fork (.tip 3824) (.tip
    10448))) (.fork (.fork (.tip 2064) (.tip 8752)) (.tip 5648))) (.fork (.fork (.fork (.tip 1216)
    (.tip 7920)) (.fork (.tip 4784) (.tip 11232))) (.fork (.fork (.tip 2880) (.tip 9552)) (.tip
    6416)))) (.fork (.fork (.fork (.fork (.tip 768) (.tip 7552)) (.fork (.tip 4304) (.tip 10832)))
    (.fork (.fork (.tip 2416) (.tip 9168)) (.tip 6064))) (.fork (.fork (.fork (.tip 1648) (.tip
    8336)) (.fork (.tip 5200) (.tip 11664))) (.fork (.fork (.tip 3360) (.tip 9968)) (.tip
    6769))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 6897)) (.fork (.tip
    3552) (.tip 10128))) (.fork (.fork (.tip 1792) (.tip 8496)) (.fork (.tip 5376) (.tip 11824))))
    (.fork (.fork (.fork (.tip 944) (.tip 7680)) (.fork (.tip 4480) (.tip 10976))) (.fork (.fork
    (.tip 2576) (.tip 9312)) (.tip 6193)))) (.fork (.fork (.fork (.fork (.tip 496) (.tip 7312))
    (.fork (.tip 4000) (.tip 10608))) (.fork (.fork (.tip 2193) (.tip 8896)) (.tip 5792))) (.fork
    (.fork (.fork (.tip 1376) (.tip 8080)) (.fork (.tip 4944) (.tip 11392))) (.fork (.fork (.tip
    3072) (.tip 9712)) (.tip 6560))))) (.fork (.fork (.fork (.fork (.fork (.tip 273) (.tip 7088))
    (.fork (.tip 3760) (.tip 10384))) (.fork (.fork (.tip 2001) (.tip 8704)) (.tip 5585))) (.fork
    (.fork (.fork (.tip 1169) (.tip 7872)) (.fork (.tip 4720) (.tip 11168))) (.fork (.fork (.tip
    2816) (.tip 9504)) (.tip 6368)))) (.fork (.fork (.fork (.fork (.tip 721) (.tip 7505)) (.fork
    (.tip 4240) (.tip 10784))) (.fork (.fork (.tip 2368) (.tip 9105)) (.tip 6000))) (.fork (.fork
    (.fork (.tip 1584) (.tip 8273)) (.fork (.tip 5136) (.tip 11616))) (.fork (.fork (.tip 3296)
    (.tip 9904)) (.tip 6736)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 176) (.tip 6992))
    (.fork (.tip 3665) (.tip 10256))) (.fork (.fork (.tip 1920) (.tip 8608)) (.fork (.tip 5504)
    (.tip 11936)))) (.fork (.fork (.fork (.tip 1056) (.tip 7792)) (.fork (.tip 4608) (.tip 11072)))
    (.fork (.fork (.tip 2688) (.tip 9408)) (.tip 6288)))) (.fork (.fork (.fork (.fork (.tip 624)
    (.tip 7424)) (.fork (.tip 4128) (.tip 10688))) (.fork (.fork (.tip 2288) (.tip 9008)) (.tip
    5873))) (.fork (.fork (.fork (.tip 1472) (.tip 8192)) (.fork (.tip 5024) (.tip 11504))) (.fork
    (.fork (.tip 3185) (.tip 9809)) (.tip 6641))))) (.fork (.fork (.fork (.fork (.fork (.tip 400)
    (.tip 7216)) (.fork (.tip 3872) (.tip 10512))) (.fork (.fork (.tip 2112) (.tip 8785)) (.tip
    5696))) (.fork (.fork (.fork (.tip 1280) (.tip 7968)) (.fork (.tip 4848) (.tip 11296))) (.fork
    (.fork (.tip 2944) (.tip 9600)) (.tip 6449)))) (.fork (.fork (.fork (.fork (.tip 832) (.tip
    7600)) (.fork (.tip 4368) (.tip 10865))) (.fork (.fork (.tip 2480) (.tip 9232)) (.tip 6112)))
    (.fork (.fork (.fork (.tip 1696) (.tip 8384)) (.fork (.tip 5264) (.tip 11712))) (.fork (.fork
    (.tip 3424) (.tip 10032)) (.tip 6816)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 48) (.tip 6880)) (.fork (.tip 3520) (.tip 10096))) (.fork (.fork (.tip 1760) (.tip
    8465)) (.fork (.tip 5344) (.tip 11793)))) (.fork (.fork (.fork (.tip 913) (.tip 7664)) (.fork
    (.tip 4448) (.tip 10944))) (.fork (.fork (.tip 2544) (.tip 9296)) (.tip 6176)))) (.fork (.fork
    (.fork (.fork (.tip 464) (.tip 7280)) (.fork (.tip 3968) (.tip 10577))) (.fork (.fork (.tip
    2176) (.tip 8880)) (.tip 5776))) (.fork (.fork (.fork (.tip 1360) (.tip 8048)) (.fork (.tip
    4913) (.tip 11376))) (.fork (.fork (.tip 3040) (.tip 9681)) (.tip 6544))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 256) (.tip 7057)) (.fork (.tip 3729) (.tip 10352))) (.fork (.fork (.tip
    1984) (.tip 8688)) (.tip 5568))) (.fork (.fork (.fork (.tip 1152) (.tip 7856)) (.fork (.tip
    4689) (.tip 11136))) (.fork (.fork (.tip 2784) (.tip 9488)) (.tip 6352)))) (.fork (.fork (.fork
    (.fork (.tip 704) (.tip 7488)) (.fork (.tip 4209) (.tip 10768))) (.fork (.fork (.tip 2352) (.tip
    9088)) (.tip 5968))) (.fork (.fork (.fork (.tip 1552) (.tip 8256)) (.fork (.tip 5104) (.tip
    11584))) (.fork (.fork (.tip 3264) (.tip 9873)) (.tip 6705)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 145) (.tip 6961)) (.fork (.tip 3648) (.tip 10224))) (.fork (.fork (.tip
    1888) (.tip 8576)) (.fork (.tip 5472) (.tip 11904)))) (.fork (.fork (.fork (.tip 1024) (.tip
    7760)) (.fork (.tip 4576) (.tip 11040))) (.fork (.fork (.tip 2656) (.tip 9376)) (.tip 6257))))
    (.fork (.fork (.fork (.fork (.tip 592) (.tip 7408)) (.fork (.tip 4096) (.tip 10672))) (.fork
    (.fork (.tip 2257) (.tip 8977)) (.tip 5856))) (.fork (.fork (.fork (.tip 1456) (.tip 8160))
    (.fork (.tip 5008) (.tip 11473))) (.fork (.fork (.tip 3168) (.tip 9792)) (.tip 6624))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 368) (.tip 7184)) (.fork (.tip 3856) (.tip 10480))) (.fork
    (.fork (.tip 2096) (.tip 8768)) (.tip 5680))) (.fork (.fork (.fork (.tip 1248) (.tip 7936))
    (.fork (.tip 4816) (.tip 11264))) (.fork (.fork (.tip 2912) (.tip 9568)) (.tip 6432)))) (.fork
    (.fork (.fork (.fork (.tip 800) (.tip 7569)) (.fork (.tip 4336) (.tip 10848))) (.fork (.fork
    (.tip 2448) (.tip 9200)) (.tip 6096))) (.fork (.fork (.fork (.tip 1680) (.tip 8368)) (.fork
    (.tip 5232) (.tip 11696))) (.fork (.fork (.tip 3392) (.tip 10000)) (.tip 6800))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112) (.tip 6928)) (.fork (.tip 3584) (.tip
    10160))) (.fork (.fork (.tip 1824) (.tip 8512)) (.fork (.tip 5408) (.tip 11840)))) (.fork (.fork
    (.fork (.tip 960) (.tip 7697)) (.fork (.tip 4512) (.tip 10993))) (.fork (.fork (.tip 2608) (.tip
    9329)) (.tip 6224)))) (.fork (.fork (.fork (.fork (.tip 528) (.tip 7344)) (.fork (.tip 4032)
    (.tip 10624))) (.fork (.fork (.tip 2224) (.tip 8928)) (.tip 5809))) (.fork (.fork (.fork (.tip
    1408) (.tip 8112)) (.fork (.tip 4960) (.tip 11424))) (.fork (.fork (.tip 3104) (.tip 9728))
    (.tip 6577))))) (.fork (.fork (.fork (.fork (.fork (.tip 304) (.tip 7120)) (.fork (.tip 3792)
    (.tip 10416))) (.fork (.fork (.tip 2032) (.tip 8721)) (.tip 5616))) (.fork (.fork (.fork (.tip
    1200) (.tip 7889)) (.fork (.tip 4752) (.tip 11200))) (.fork (.fork (.tip 2848) (.tip 9521))
    (.tip 6385)))) (.fork (.fork (.fork (.fork (.tip 752) (.tip 7536)) (.fork (.tip 4272) (.tip
    10801))) (.fork (.fork (.tip 2385) (.tip 9136)) (.tip 6032))) (.fork (.fork (.fork (.tip 1616)
    (.tip 8304)) (.fork (.tip 5168) (.tip 11633))) (.fork (.fork (.tip 3328) (.tip 9936)) (.tip
    6752)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 208) (.tip 7008)) (.fork (.tip 3696)
    (.tip 10288))) (.fork (.fork (.tip 1937) (.tip 8640)) (.tip 5521))) (.fork (.fork (.fork (.tip
    1088) (.tip 7808)) (.fork (.tip 4640) (.tip 11089))) (.fork (.fork (.tip 2720) (.tip 9440))
    (.tip 6304)))) (.fork (.fork (.fork (.fork (.tip 656) (.tip 7441)) (.fork (.tip 4160) (.tip
    10705))) (.fork (.fork (.tip 2304) (.tip 9040)) (.tip 5904))) (.fork (.fork (.fork (.tip 1489)
    (.tip 8209)) (.fork (.tip 5041) (.tip 11536))) (.fork (.fork (.tip 3216) (.tip 9840)) (.tip
    6672))))) (.fork (.fork (.fork (.fork (.fork (.tip 416) (.tip 7232)) (.fork (.tip 3904) (.tip
    10528))) (.fork (.fork (.tip 2129) (.tip 8816)) (.tip 5728))) (.fork (.fork (.fork (.tip 1297)
    (.tip 8000)) (.fork (.tip 4864) (.tip 11328))) (.fork (.fork (.tip 2976) (.tip 9632)) (.tip
    6480)))) (.fork (.fork (.fork (.fork (.tip 864) (.tip 7616)) (.fork (.tip 4400) (.tip 10896)))
    (.fork (.fork (.tip 2496) (.tip 9248)) (.tip 6129))) (.fork (.fork (.fork (.tip 1713) (.tip
    8416)) (.fork (.tip 5280) (.tip 11744))) (.fork (.fork (.tip 3456) (.tip 10048)) (.tip
    6833)))))))))) σ)
  numSlots := 911
  kept := Store.get step34Kept
  numPivots := 267
  pivot := Store.get step34Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 672)) (.fork (.tip 592) (.tip 972))) (.fork (.fork (.tip 529) (.tip 807))
    (.fork (.tip 531) (.tip 32)))) (.fork (.fork (.fork (.tip 244) (.tip 744)) (.fork (.tip 281)
    (.tip 418))) (.fork (.fork (.tip 181) (.tip 721)) (.tip 544)))) (.fork (.fork (.fork (.fork
    (.tip 91) (.tip 708)) (.fork (.tip 793) (.tip 206))) (.fork (.fork (.tip 192) (.tip 852)) (.tip
    649))) (.fork (.fork (.fork (.tip 114) (.tip 187)) (.fork (.tip 407) (.tip 133))) (.fork (.fork
    (.tip 740) (.tip 437)) (.tip 651))))) (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 82))
    (.fork (.tip 728) (.tip 1008))) (.fork (.fork (.tip 171) (.tip 127)) (.tip 561))) (.fork (.fork
    (.fork (.tip 102) (.tip 28)) (.fork (.tip 347) (.tip 1059))) (.fork (.fork (.tip 443) (.tip
    921)) (.tip 636)))) (.fork (.fork (.fork (.fork (.tip 685) (.tip 499)) (.fork (.tip 737) (.tip
    1029))) (.fork (.fork (.tip 454) (.tip 595)) (.tip 597))) (.fork (.fork (.fork (.tip 126) (.tip
    783)) (.fork (.tip 492) (.tip 556))) (.fork (.fork (.tip 335) (.tip 482)) (.tip 20)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 26) (.tip 632)) (.fork (.tip 345) (.tip 993))) (.fork
    (.fork (.tip 689) (.tip 819)) (.fork (.tip 220) (.tip 2)))) (.fork (.fork (.fork (.tip 97) (.tip
    750)) (.fork (.tip 29) (.tip 1047))) (.fork (.fork (.tip 234) (.tip 775)) (.tip 620)))) (.fork
    (.fork (.fork (.fork (.tip 57) (.tip 720)) (.fork (.tip 650) (.tip 295))) (.fork (.fork (.tip
    320) (.tip 867)) (.tip 588))) (.fork (.fork (.fork (.tip 120) (.tip 395)) (.fork (.tip 271)
    (.tip 230))) (.fork (.fork (.tip 427) (.tip 188)) (.tip 660))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 33) (.tip 696)) (.fork (.tip 372) (.tip 1020))) (.fork (.fork (.tip 180) (.tip
    840)) (.tip 573))) (.fork (.fork (.fork (.tip 725) (.tip 565)) (.fork (.tip 477) (.tip 263)))
    (.fork (.fork (.tip 317) (.tip 361)) (.tip 642)))) (.fork (.fork (.fork (.fork (.tip 152) (.tip
    713)) (.fork (.tip 426) (.tip 382))) (.fork (.fork (.tip 207) (.tip 888)) (.tip 615))) (.fork
    (.fork (.fork (.tip 138) (.tip 795)) (.fork (.tip 510) (.tip 1104))) (.fork (.fork (.tip 312)
    (.tip 960)) (.tip 118))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip
    631)) (.fork (.tip 722) (.tip 981))) (.fork (.fork (.tip 289) (.tip 813)) (.fork (.tip 543)
    (.tip 1113)))) (.fork (.fork (.fork (.tip 84) (.tip 683)) (.fork (.tip 440) (.tip 502))) (.fork
    (.fork (.tip 225) (.tip 524)) (.tip 760)))) (.fork (.fork (.fork (.fork (.tip 48) (.tip 714))
    (.fork (.tip 647) (.tip 370))) (.fork (.fork (.tip 331) (.tip 695)) (.tip 155))) (.fork (.fork
    (.fork (.tip 749) (.tip 768)) (.fork (.tip 658) (.tip 554))) (.fork (.fork (.tip 710) (.tip
    448)) (.tip 35))))) (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 690)) (.fork (.tip 363)
    (.tip 1014))) (.fork (.fork (.tip 691) (.tip 47)) (.tip 567))) (.fork (.fork (.fork (.tip 574)
    (.tip 560)) (.fork (.tip 471) (.tip 434))) (.fork (.fork (.tip 731) (.tip 8)) (.tip 86))))
    (.fork (.fork (.fork (.fork (.tip 103) (.tip 726)) (.fork (.tip 417) (.tip 506))) (.fork (.fork
    (.tip 626) (.tip 202)) (.tip 609))) (.fork (.fork (.fork (.tip 132) (.tip 787)) (.fork (.tip
    498) (.tip 551))) (.fork (.fork (.tip 305) (.tip 951)) (.tip 666)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 15) (.tip 684)) (.fork (.tip 354) (.tip 1002))) (.fork (.fork (.tip
    168) (.tip 394)) (.fork (.tip 92) (.tip 122)))) (.fork (.fork (.fork (.tip 430) (.tip 508))
    (.fork (.tip 459) (.tip 1053))) (.fork (.fork (.tip 182) (.tip 785)) (.tip 778)))) (.fork (.fork
    (.fork (.fork (.tip 63) (.tip 599)) (.fork (.tip 308) (.tip 11))) (.fork (.fork (.tip 490) (.tip
    873)) (.tip 739))) (.fork (.fork (.fork (.tip 227) (.tip 780)) (.fork (.tip 398) (.tip 1092)))
    (.fork (.fork (.tip 304) (.tip 942)) (.tip 736))))) (.fork (.fork (.fork (.fork (.fork (.tip 39)
    (.tip 337)) (.fork (.tip 542) (.tip 358))) (.fork (.fork (.tip 593) (.tip 709)) (.tip 191)))
    (.fork (.fork (.fork (.tip 539) (.tip 259)) (.fork (.tip 379) (.tip 773))) (.fork (.fork (.tip
    238) (.tip 461)) (.tip 70)))) (.fork (.fork (.fork (.fork (.tip 217) (.tip 735)) (.fork (.tip
    432) (.tip 145))) (.fork (.fork (.tip 216) (.tip 897)) (.tip 158))) (.fork (.fork (.fork (.tip
    302) (.tip 719)) (.fork (.tip 522) (.tip 242))) (.fork (.fork (.tip 324) (.tip 969)) (.tip
    464)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 98)) (.fork
    (.tip 635) (.tip 975))) (.fork (.fork (.tip 530) (.tip 355)) (.fork (.tip 537) (.tip 16))))
    (.fork (.fork (.fork (.tip 184) (.tip 682)) (.fork (.tip 275) (.tip 419))) (.fork (.fork (.tip
    222) (.tip 903)) (.tip 545)))) (.fork (.fork (.fork (.fork (.tip 45) (.tip 711)) (.fork (.tip
    734) (.tip 607))) (.fork (.fork (.tip 353) (.tip 855)) (.tip 582))) (.fork (.fork (.fork (.tip
    748) (.tip 765)) (.fork (.tip 526) (.tip 553))) (.fork (.fork (.tip 276) (.tip 655)) (.tip
    654))))) (.fork (.fork (.fork (.fork (.fork (.tip 62) (.tip 646)) (.fork (.tip 360) (.tip
    1011))) (.fork (.fork (.tip 569) (.tip 834)) (.tip 116))) (.fork (.fork (.fork (.tip 562) (.tip
    559)) (.fork (.tip 688) (.tip 791))) (.fork (.fork (.tip 758) (.tip 7)) (.tip 639)))) (.fork
    (.fork (.fork (.fork (.tip 686) (.tip 500)) (.fork (.tip 511) (.tip 505))) (.fork (.fork (.tip
    625) (.tip 596)) (.tip 603))) (.fork (.fork (.fork (.tip 129) (.tip 641)) (.fork (.tip 495)
    (.tip 557))) (.fork (.fork (.tip 300) (.tip 772)) (.tip 676)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 58) (.tip 121)) (.fork (.tip 605) (.tip 999))) (.fork (.fork (.tip 162)
    (.tip 55)) (.fork (.tip 293) (.tip 5)))) (.fork (.fork (.fork (.tip 343) (.tip 753)) (.fork
    (.tip 453) (.tip 197))) (.fork (.fork (.tip 164) (.tip 776)) (.tip 667)))) (.fork (.fork (.fork
    (.fork (.tip 60) (.tip 598)) (.fork (.tip 589) (.tip 10))) (.fork (.fork (.tip 742) (.tip 870))
    (.tip 416))) (.fork (.fork (.fork (.tip 226) (.tip 640)) (.fork (.tip 397) (.tip 466))) (.fork
    (.fork (.tip 166) (.tip 254)) (.tip 245))))) (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip
    702)) (.fork (.tip 375) (.tip 1023))) (.fork (.fork (.tip 186) (.tip 140)) (.tip 190))) (.fork
    (.fork (.fork (.tip 575) (.tip 566)) (.fork (.tip 483) (.tip 1074))) (.fork (.fork (.tip 261)
    (.tip 362)) (.tip 125)))) (.fork (.fork (.fork (.fork (.tip 115) (.tip 732)) (.fork (.tip 429)
    (.tip 383))) (.fork (.fork (.tip 213) (.tip 891)) (.tip 618))) (.fork (.fork (.fork (.tip 141)
    (.tip 718)) (.fork (.tip 516) (.tip 241))) (.fork (.fork (.tip 318) (.tip 966)) (.tip 463)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 678)) (.fork (.tip 424) (.tip
    987))) (.fork (.fork (.tip 391) (.tip 110)) (.fork (.tip 52) (.tip 83)))) (.fork (.fork (.fork
    (.tip 314) (.tip 520)) (.fork (.tip 332) (.tip 673))) (.fork (.fork (.tip 231) (.tip 909)) (.tip
    630)))) (.fork (.fork (.fork (.fork (.tip 51) (.tip 717)) (.fork (.tip 671) (.tip 371))) (.fork
    (.fork (.tip 319) (.tip 861)) (.tip 478))) (.fork (.fork (.fork (.tip 374) (.tip 771)) (.fork
    (.tip 659) (.tip 134))) (.fork (.fork (.tip 285) (.tip 449)) (.tip 253))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 30) (.tip 693)) (.fork (.tip 369) (.tip 1017))) (.fork (.fork (.tip 177)
    (.tip 148)) (.tip 570))) (.fork (.fork (.fork (.tip 724) (.tip 316)) (.fork (.tip 474) (.tip
    587))) (.fork (.fork (.tip 488) (.tip 460)) (.tip 112)))) (.fork (.fork (.fork (.fork (.tip 151)
    (.tip 712)) (.fork (.tip 420) (.tip 433))) (.fork (.fork (.tip 268) (.tip 882)) (.tip 612)))
    (.fork (.fork (.fork (.tip 135) (.tip 792)) (.fork (.tip 504) (.tip 142))) (.fork (.fork (.tip
    629) (.tip 954)) (.tip 356)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 53))
    (.fork (.tip 727) (.tip 1005))) (.fork (.fork (.tip 796) (.tip 277)) (.fork (.tip 172) (.tip
    23)))) (.fork (.fork (.fork (.tip 385) (.tip 509)) (.fork (.tip 272) (.tip 1056))) (.fork (.fork
    (.tip 46) (.tip 788)) (.tip 779)))) (.fork (.fork (.fork (.fork (.tip 66) (.tip 730)) (.fork
    (.tip 479) (.tip 4))) (.fork (.fork (.tip 491) (.tip 876)) (.tip 594))) (.fork (.fork (.fork
    (.tip 123) (.tip 643)) (.fork (.tip 106) (.tip 1095))) (.fork (.fork (.tip 334) (.tip 945))
    (.tip 19))))) (.fork (.fork (.fork (.fork (.fork (.tip 233) (.tip 338)) (.fork (.tip 384) (.tip
    359))) (.fork (.fork (.tip 352) (.tip 846)) (.tip 533))) (.fork (.fork (.fork (.tip 349) (.tip
    154)) (.fork (.tip 380) (.tip 1083))) (.fork (.fork (.tip 85) (.tip 422)) (.tip 648)))) (.fork
    (.fork (.fork (.fork (.tip 34) (.tip 392)) (.fork (.tip 435) (.tip 1032))) (.fork (.fork (.tip
    38) (.tip 431)) (.tip 571))) (.fork (.fork (.fork (.tip 147) (.tip 801)) (.fork (.tip 503) (.tip
    515))) (.fork (.fork (.tip 299) (.tip 476)) (.tip 757))))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 25) (.tip 541)) (.fork (.tip 333) (.tip 584))) (.fork
    (.fork (.tip 514) (.tip 810)) (.fork (.tip 534) (.tip 211)))) (.fork (.fork (.fork (.tip 81)
    (.tip 239)) (.fork (.tip 438) (.tip 1038))) (.fork (.fork (.tip 41) (.tip 386)) (.tip 624))))
    (.fork (.fork (.fork (.fork (.tip 251) (.tip 179)) (.fork (.tip 390) (.tip 409))) (.fork (.fork
    (.tip 439) (.tip 536)) (.tip 260))) (.fork (.fork (.fork (.tip 350) (.tip 209)) (.fork (.tip
    469) (.tip 665))) (.fork (.fork (.tip 273) (.tip 745)) (.tip 71))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 232) (.tip 637)) (.fork (.tip 661) (.tip 743))) (.fork (.fork (.tip 174) (.tip 77))
    (.tip 313))) (.fork (.fork (.fork (.tip 105) (.tip 194)) (.fork (.tip 468) (.tip 679))) (.fork
    (.fork (.tip 246) (.tip 794)) (.tip 716)))) (.fork (.fork (.fork (.fork (.tip 400) (.tip 487))
    (.fork (.tip 414) (.tip 653))) (.fork (.fork (.tip 698) (.tip 364)) (.tip 600))) (.fork (.fork
    (.fork (.tip 104) (.tip 786)) (.fork (.tip 236) (.tip 550))) (.fork (.fork (.tip 297) (.tip
    703)) (.tip 94)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 136)) (.fork
    (.tip 348) (.tip 996))) (.fork (.fork (.tip 159) (.tip 822)) (.fork (.tip 552) (.tip 1122))))
    (.fork (.fork (.fork (.tip 90) (.tip 401)) (.fork (.tip 450) (.tip 535))) (.fork (.fork (.tip
    292) (.tip 769)) (.tip 580)))) (.fork (.fork (.fork (.fork (.tip 415) (.tip 119)) (.fork (.tip
    402) (.tip 224))) (.fork (.fork (.tip 198) (.tip 247)) (.tip 367))) (.fork (.fork (.fork (.tip
    341) (.tip 774)) (.fork (.tip 14) (.tip 451))) (.fork (.fork (.tip 291) (.tip 936)) (.tip
    610))))) (.fork (.fork (.fork (.fork (.fork (.tip 59) (.tip 699)) (.fork (.tip 284) (.tip 146)))
    (.fork (.fork (.tip 183) (.tip 100)) (.tip 109))) (.fork (.fork (.fork (.tip 108) (.tip 751))
    (.fork (.tip 480) (.tip 1071))) (.fork (.fork (.tip 258) (.tip 436)) (.tip 130)))) (.fork (.fork
    (.fork (.fork (.tip 69) (.tip 729)) (.fork (.tip 403) (.tip 262))) (.fork (.fork (.tip 210)
    (.tip 616)) (.tip 265))) (.fork (.fork (.fork (.tip 455) (.tip 568)) (.fork (.tip 513) (.tip
    143))) (.fork (.fork (.tip 315) (.tip 963)) (.tip 311))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 40) (.tip 344)) (.fork (.tip 339) (.tip 984))) (.fork (.fork (.tip 153)
    (.tip 310)) (.fork (.tip 546) (.tip 1116)))) (.fork (.fork (.fork (.tip 376) (.tip 700)) (.fork
    (.tip 444) (.tip 1044))) (.fork (.fork (.tip 228) (.tip 906)) (.tip 563)))) (.fork (.fork (.fork
    (.fork (.tip 88) (.tip 185)) (.fork (.tip 396) (.tip 601))) (.fork (.fork (.tip 614) (.tip 858))
    (.tip 585))) (.fork (.fork (.fork (.tip 117) (.tip 101)) (.fork (.tip 694) (.tip 1086))) (.fork
    (.fork (.tip 282) (.tip 790)) (.tip 657))))) (.fork (.fork (.fork (.fork (.fork (.tip 74) (.tip
    656)) (.fork (.tip 366) (.tip 608))) (.fork (.fork (.tip 755) (.tip 837)) (.tip 221))) (.fork
    (.fork (.fork (.tip 518) (.tip 622)) (.fork (.tip 611) (.tip 1065))) (.fork (.fork (.tip 252)
    (.tip 388)) (.tip 64)))) (.fork (.fork (.fork (.fork (.tip 215) (.tip 782)) (.fork (.tip 365)
    (.tip 457))) (.fork (.fork (.tip 204) (.tip 578)) (.tip 512))) (.fork (.fork (.fork (.tip 413)
    (.tip 644)) (.fork (.tip 501) (.tip 160))) (.fork (.fork (.tip 306) (.tip 619)) (.tip 328))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 61) (.tip 22)) (.fork (.tip 425) (.tip 752)))
    (.fork (.fork (.tip 763) (.tip 828)) (.fork (.tip 558) (.tip 1128)))) (.fork (.fork (.fork (.tip
    96) (.tip 274)) (.fork (.tip 462) (.tip 256))) (.fork (.fork (.tip 240) (.tip 915)) (.tip
    799)))) (.fork (.fork (.fork (.fork (.tip 527) (.tip 766)) (.fork (.tip 408) (.tip 79))) (.fork
    (.fork (.tip 373) (.tip 325)) (.tip 617))) (.fork (.fork (.fork (.tip 322) (.tip 547)) (.fork
    (.tip 472) (.tip 467))) (.fork (.fork (.tip 89) (.tip 590)) (.tip 167))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 42) (.tip 412)) (.fork (.tip 381) (.tip 205))) (.fork (.fork (.tip 189)
    (.tip 677)) (.tip 576))) (.fork (.fork (.fork (.tip 445) (.tip 762)) (.fork (.tip 346) (.tip
    1080))) (.fork (.fork (.tip 267) (.tip 927)) (.tip 113)))) (.fork (.fork (.fork (.fork (.tip 75)
    (.tip 738)) (.fork (.tip 269) (.tip 287))) (.fork (.fork (.tip 199) (.tip 634)) (.tip 621)))
    (.fork (.fork (.fork (.tip 144) (.tip 798)) (.fork (.tip 525) (.tip 1107))) (.fork (.fork (.tip
    327) (.tip 577)) (.tip 496)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    43) (.tip 675)) (.fork (.tip 336) (.tip 978))) (.fork (.fork (.tip 150) (.tip 176)) (.fork (.tip
    540) (.tip 212)))) (.fork (.fork (.fork (.tip 173) (.tip 747)) (.fork (.tip 441) (.tip 1041)))
    (.fork (.fork (.tip 200) (.tip 604)) (.tip 627)))) (.fork (.fork (.fork (.fork (.tip 203) (.tip
    377)) (.fork (.tip 393) (.tip 410))) (.fork (.fork (.tip 195) (.tip 652)) (.tip 670))) (.fork
    (.fork (.fork (.tip 784) (.tip 149)) (.fork (.tip 470) (.tip 229))) (.fork (.fork (.tip 279)
    (.tip 746)) (.tip 406))))) (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 638)) (.fork (.tip
    662) (.tip 602))) (.fork (.fork (.tip 754) (.tip 139)) (.tip 564))) (.fork (.fork (.fork (.tip
    517) (.tip 298)) (.fork (.tip 428) (.tip 1062))) (.fork (.fork (.tip 249) (.tip 421)) (.tip
    124)))) (.fork (.fork (.fork (.fork (.tip 214) (.tip 781)) (.fork (.tip 668) (.tip 586))) (.fork
    (.fork (.tip 201) (.tip 879)) (.tip 606))) (.fork (.fork (.fork (.tip 50) (.tip 789)) (.fork
    (.tip 107) (.tip 1101))) (.fork (.fork (.tip 303) (.tip 704)) (.tip 95)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 44) (.tip 137)) (.fork (.tip 351) (.tip 770))) (.fork (.fork
    (.tip 165) (.tip 825)) (.fork (.tip 555) (.tip 1125)))) (.fork (.fork (.fork (.tip 93) (.tip
    706)) (.fork (.tip 456) (.tip 1050))) (.fork (.fork (.tip 237) (.tip 912)) (.tip 581)))) (.fork
    (.fork (.fork (.fork (.tip 674) (.tip 723)) (.fork (.tip 405) (.tip 1))) (.fork (.fork (.tip
    800) (.tip 248)) (.tip 591))) (.fork (.fork (.fork (.tip 301) (.tip 777)) (.fork (.tip 235)
    (.tip 452))) (.fork (.fork (.tip 294) (.tip 939)) (.tip 663))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 76) (.tip 705)) (.fork (.tip 378) (.tip 17))) (.fork (.fork (.tip 484) (.tip 843))
    (.tip 532))) (.fork (.fork (.fork (.tip 111) (.tip 759)) (.fork (.tip 486) (.tip 1077))) (.fork
    (.fork (.tip 264) (.tip 924)) (.tip 645)))) (.fork (.fork (.fork (.fork (.tip 72) (.tip 290))
    (.fork (.tip 280) (.tip 286))) (.fork (.fork (.tip 37) (.tip 894)) (.tip 523))) (.fork (.fork
    (.fork (.tip 493) (.tip 733)) (.fork (.tip 519) (.tip 31))) (.fork (.fork (.tip 321) (.tip 475))
    (.tip 442))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 67) (.tip 681)) (.fork
    (.tip 342) (.tip 990))) (.fork (.fork (.tip 156) (.tip 816)) (.fork (.tip 549) (.tip 1119))))
    (.fork (.fork (.fork (.tip 87) (.tip 701)) (.fork (.tip 447) (.tip 326))) (.fork (.fork (.tip
    163) (.tip 572)) (.tip 633)))) (.fork (.fork (.fork (.fork (.tip 54) (.tip 329)) (.fork (.tip
    399) (.tip 223))) (.fork (.fork (.tip 193) (.tip 864)) (.tip 278))) (.fork (.fork (.fork (.tip
    340) (.tip 307)) (.fork (.tip 13) (.tip 1089))) (.fork (.fork (.tip 288) (.tip 933)) (.tip
    56))))) (.fork (.fork (.fork (.fork (.fork (.tip 68) (.tip 797)) (.fork (.tip 680) (.tip 296)))
    (.fork (.fork (.tip 692) (.tip 128)) (.tip 175))) (.fork (.fork (.fork (.tip 538) (.tip 623))
    (.fork (.tip 481) (.tip 1068))) (.fork (.fork (.tip 255) (.tip 389)) (.tip 65)))) (.fork (.fork
    (.fork (.fork (.tip 49) (.tip 283)) (.fork (.tip 423) (.tip 458))) (.fork (.fork (.tip 485)
    (.tip 885)) (.tip 157))) (.fork (.fork (.fork (.tip 494) (.tip 761)) (.fork (.tip 507) (.tip
    161))) (.fork (.fork (.tip 309) (.tip 957)) (.tip 669)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 73) (.tip 687)) (.fork (.tip 357) (.tip 521))) (.fork (.fork (.tip 764) (.tip 831))
    (.tip 218))) (.fork (.fork (.fork (.tip 99) (.tip 756)) (.fork (.tip 465) (.tip 257))) (.fork
    (.fork (.tip 243) (.tip 918)) (.tip 715)))) (.fork (.fork (.fork (.fork (.tip 170) (.tip 767))
    (.fork (.tip 411) (.tip 80))) (.fork (.fork (.tip 697) (.tip 196)) (.tip 368))) (.fork (.fork
    (.fork (.tip 323) (.tip 548)) (.fork (.tip 473) (.tip 1098))) (.fork (.fork (.tip 628) (.tip
    948)) (.tip 169))))) (.fork (.fork (.fork (.fork (.fork (.tip 250) (.tip 178)) (.fork (.tip 387)
    (.tip 1026))) (.fork (.fork (.tip 404) (.tip 849)) (.tip 579))) (.fork (.fork (.fork (.tip 446)
    (.tip 208)) (.fork (.tip 489) (.tip 664))) (.fork (.fork (.tip 270) (.tip 930)) (.tip 131))))
    (.fork (.fork (.fork (.fork (.tip 78) (.tip 741)) (.fork (.tip 613) (.tip 1035))) (.fork (.fork
    (.tip 219) (.tip 900)) (.tip 266))) (.fork (.fork (.fork (.tip 707) (.tip 804)) (.fork (.tip
    528) (.tip 1110))) (.fork (.fork (.tip 330) (.tip 583)) (.tip 497)))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11e2ba891a1487514e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba89161487518e8a]))) (.tip ([0x11e2ba89221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba89221457518e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89161487518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba891a1487514e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba891a1487514e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89221457518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba89221457518e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba891a1457520e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba89161467520e8a]))) (.tip ([0x11e2ba89221457518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e2ba891a1457520e8a])) (.tip ([0x11e2ba89161487518e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba891a1457520e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.fork (.tip ([0x11e2ba891a1457520e8a])) (.tip
    ([0x11e2ba89161487518e8a]))) (.tip ([0x11e2ba89161487518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba891a1487514e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba89161467520e8a]))) (.tip ([0x11e2ba89221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89221457518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba891a1487514e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89221457518e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89221457518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba89161467520e8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e2ba891a1487514e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba891a1487514e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba89161487518e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba89221457518e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba89221457518e8a]))) (.tip ([0x11e2ba89221457518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba891a1487514e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89161487518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89161467520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba891a1457520e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba89161467520e8a]))) (.tip ([0x11e2ba89221457518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba891a1487514e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161467520e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba89161487518e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161467520e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89161487518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba89161467520e8a]))) (.tip ([0x11e2ba89221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba89221457518e8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e2ba89161467520e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba891a1457520e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba89221457518e8a]))) (.tip
    ([0x11e2ba89221457518e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba89161487518e8a]))) (.tip ([0x11e2ba89221457518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89161487518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89221457518e8a]))) (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba89161467520e8a]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e2ba891a1487514e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba89161487518e8a]))) (.tip ([0x11e2ba89221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba89221457518e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89221457518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba891a1487514e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba891a1487514e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89161487518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip ([0x11e2ba89221457518e8a]))) (.tip
    ([0x11e2ba89221457518e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba89161467520e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161467520e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89221457518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba89161467520e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba891a1487514e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba89221457518e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba891a1457520e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89161487518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89221457518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba891a1457520e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89221457518e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89221457518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89161487518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba891a1457520e8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e2ba891a1457520e8a])) (.tip ([0x11e2ba89161487518e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba89221457518e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba891a1457520e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89161487518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba891a1487514e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89221457518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89161467520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89221457518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba891a1487514e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba89221457518e8a]))) (.tip ([0x11e2ba891a1487514e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161467520e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba89161467520e8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba89161487518e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba89221457518e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161467520e8a])) (.tip ([0x11e2ba89221457518e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba89161467520e8a]))) (.tip ([0x11e2ba89221457518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba89221457518e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1457520e8a]))) (.tip ([0x11e2ba89221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba89161467520e8a]))) (.tip
    ([0x11e2ba891a1457520e8a]))) (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba89221457518e8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e2ba891a1487514e8a])) (.tip ([0x11e2ba891a1457520e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba89161467520e8a]))) (.tip ([0x11e2ba891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba89221457518e8a]))) (.tip
    ([0x11e2ba89161487518e8a]))) (.fork (.fork (.tip ([0x11e2ba89161487518e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89221457518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba89161487518e8a]))) (.tip
    ([0x11e2ba89161467520e8a]))) (.fork (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba891a1487514e8a]))) (.tip ([0x11e2ba89161487518e8a])))) (.fork (.fork (.fork (.tip
    ([0x11e2ba89161487518e8a])) (.tip ([0x11e2ba891a1487514e8a]))) (.tip
    ([0x11e2ba89221457518e8a]))) (.fork (.tip ([0x11e2ba89161467520e8a])) (.tip
    ([0x11e2ba89161467520e8a])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xea2c7891a1487514e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip
    ([0xea2c789161467520e8a]))) (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip
    ([0xea2c789161487518e8a]))) (.tip ([0xea2c789221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c789221457518e8a]))) (.tip ([0xea2c789161467520e8a])))
    (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip
    ([0xea2c789161487518e8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xea2c7891a1487514e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c7891a1487514e8a]))) (.fork (.fork (.tip
    ([0xea2c789161467520e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c7891a1457520e8a]))))
    (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip
    ([0xea2c789161487518e8a]))) (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789221457518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c789221457518e8a]))) (.tip
    ([0xea2c789161487518e8a]))) (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c7891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c7891a1457520e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789161467520e8a])))
    (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip
    ([0xea2c789221457518e8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789161467520e8a]))) (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789221457518e8a]))))
    (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip
    ([0xea2c789161467520e8a]))) (.fork (.tip ([0xea2c789221457518e8a])) (.tip
    ([0xea2c7891a1487514e8a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xea2c7891a1457520e8a])) (.tip ([0xea2c789161487518e8a]))) (.tip ([0xea2c789161467520e8a])))
    (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip
    ([0xea2c789221457518e8a])))) (.fork (.fork (.fork (.tip ([0xea2c7891a1457520e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c7891a1457520e8a]))) (.fork (.fork (.tip
    ([0xea2c7891a1457520e8a])) (.tip ([0xea2c789161487518e8a]))) (.tip ([0xea2c789161487518e8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xea2c7891a1487514e8a])) (.tip ([0xea2c7891a1487514e8a])))
    (.tip ([0xea2c789161467520e8a]))) (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip
    ([0xea2c789161467520e8a]))) (.tip ([0xea2c789221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c7891a1457520e8a])))
    (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip
    ([0xea2c789221457518e8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789161487518e8a])))
    (.fork (.fork (.tip ([0xea2c7891a1487514e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip
    ([0xea2c7891a1457520e8a])))) (.fork (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip
    ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789221457518e8a]))) (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789221457518e8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1457520e8a])))
    (.tip ([0xea2c7891a1457520e8a]))) (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip
    ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789161487518e8a])))
    (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c789161467520e8a])))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0xea2c7891a1487514e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c7891a1487514e8a]))) (.fork (.fork (.tip
    ([0xea2c789221457518e8a])) (.tip ([0xea2c789161487518e8a]))) (.tip ([0xea2c7891a1457520e8a]))))
    (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c789221457518e8a]))) (.tip
    ([0xea2c789161467520e8a]))) (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip
    ([0xea2c789221457518e8a]))) (.tip ([0xea2c789221457518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xea2c7891a1487514e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip
    ([0xea2c7891a1457520e8a]))) (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789161467520e8a])))
    (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip
    ([0xea2c789161487518e8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xea2c789161467520e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789161487518e8a])))
    (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip
    ([0xea2c789161467520e8a])))) (.fork (.fork (.fork (.tip ([0xea2c7891a1457520e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789161487518e8a]))) (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip ([0xea2c789221457518e8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xea2c7891a1487514e8a])) (.tip ([0xea2c789161467520e8a])))
    (.tip ([0xea2c7891a1457520e8a]))) (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c7891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c789161467520e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789161467520e8a])))
    (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1457520e8a]))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c789161487518e8a])))
    (.tip ([0xea2c789161487518e8a]))) (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip
    ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c7891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c789161467520e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip ([0xea2c789161467520e8a])))
    (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip
    ([0xea2c789161487518e8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip
    ([0xea2c789161467520e8a]))) (.tip ([0xea2c789161467520e8a]))) (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip ([0xea2c789221457518e8a]))))
    (.fork (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip
    ([0xea2c7891a1457520e8a]))) (.fork (.tip ([0xea2c789161487518e8a])) (.tip
    ([0xea2c789221457518e8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xea2c789161467520e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789161487518e8a])))
    (.fork (.fork (.tip ([0xea2c7891a1457520e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip
    ([0xea2c7891a1457520e8a])))) (.fork (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip
    ([0xea2c789221457518e8a]))) (.tip ([0xea2c789221457518e8a]))) (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c789161487518e8a]))) (.tip ([0xea2c789221457518e8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1487514e8a])))
    (.tip ([0xea2c789161467520e8a]))) (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip
    ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789161487518e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789221457518e8a])))
    (.fork (.tip ([0xea2c789161467520e8a])) (.tip ([0xea2c789161467520e8a]))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0xea2c7891a1487514e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789161467520e8a]))) (.fork (.fork (.tip
    ([0xea2c789221457518e8a])) (.tip ([0xea2c789161487518e8a]))) (.tip ([0xea2c789221457518e8a]))))
    (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c789221457518e8a]))) (.tip
    ([0xea2c789161467520e8a]))) (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip
    ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789221457518e8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xea2c7891a1487514e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip
    ([0xea2c7891a1487514e8a]))) (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c7891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip ([0xea2c7891a1457520e8a])))
    (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip
    ([0xea2c789161487518e8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xea2c789161467520e8a])) (.tip ([0xea2c789221457518e8a]))) (.tip ([0xea2c789221457518e8a])))
    (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip
    ([0xea2c7891a1457520e8a])))) (.fork (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789161487518e8a]))) (.fork (.fork (.tip
    ([0xea2c789161467520e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789221457518e8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c789161467520e8a])))
    (.tip ([0xea2c7891a1457520e8a]))) (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip
    ([0xea2c789161467520e8a]))) (.tip ([0xea2c7891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c7891a1487514e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789161467520e8a])))
    (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1487514e8a]))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c789221457518e8a])))
    (.tip ([0xea2c789161467520e8a]))) (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip
    ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c7891a1457520e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip ([0xea2c789161467520e8a])))
    (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip
    ([0xea2c789161487518e8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789161467520e8a]))) (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789221457518e8a]))))
    (.fork (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip
    ([0xea2c7891a1457520e8a]))) (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip
    ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789221457518e8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip
    ([0xea2c789161487518e8a]))) (.fork (.fork (.tip ([0xea2c7891a1457520e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c7891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789221457518e8a])))
    (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip
    ([0xea2c789221457518e8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip
    ([0xea2c789161467520e8a]))) (.tip ([0xea2c7891a1457520e8a]))) (.fork (.fork (.tip
    ([0xea2c789161467520e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789161487518e8a]))))
    (.fork (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip
    ([0xea2c789161487518e8a]))) (.fork (.tip ([0xea2c789161467520e8a])) (.tip
    ([0xea2c7891a1457520e8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xea2c7891a1457520e8a])) (.tip ([0xea2c789161487518e8a]))) (.tip ([0xea2c7891a1457520e8a])))
    (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip
    ([0xea2c7891a1457520e8a])))) (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip
    ([0xea2c789221457518e8a]))) (.tip ([0xea2c789161467520e8a]))) (.fork (.fork (.tip
    ([0xea2c7891a1457520e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789161487518e8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xea2c7891a1487514e8a])) (.tip ([0xea2c789161467520e8a])))
    (.tip ([0xea2c789161467520e8a]))) (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip
    ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789221457518e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c7891a1457520e8a])))
    (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip
    ([0xea2c789221457518e8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xea2c789161467520e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789161487518e8a])))
    (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip
    ([0xea2c789161467520e8a])))) (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip
    ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789161487518e8a]))) (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789221457518e8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xea2c7891a1487514e8a])) (.tip ([0xea2c7891a1457520e8a])))
    (.tip ([0xea2c7891a1457520e8a]))) (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip
    ([0xea2c789221457518e8a]))) (.tip ([0xea2c7891a1487514e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c789161467520e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789161467520e8a])))
    (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c789161467520e8a]))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip ([0xea2c789161487518e8a])))
    (.tip ([0xea2c789161487518e8a]))) (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip
    ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c7891a1457520e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c789161467520e8a])) (.tip ([0xea2c789221457518e8a]))) (.tip ([0xea2c789161467520e8a])))
    (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip
    ([0xea2c789221457518e8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xea2c789221457518e8a])) (.tip
    ([0xea2c789161467520e8a]))) (.tip ([0xea2c7891a1457520e8a]))) (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789221457518e8a]))))
    (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip
    ([0xea2c7891a1457520e8a]))) (.fork (.tip ([0xea2c789161487518e8a])) (.tip
    ([0xea2c789221457518e8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xea2c7891a1487514e8a])) (.tip ([0xea2c7891a1457520e8a]))) (.tip ([0xea2c789161487518e8a])))
    (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip ([0xea2c789161467520e8a]))) (.tip
    ([0xea2c7891a1457520e8a])))) (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip
    ([0xea2c789221457518e8a]))) (.tip ([0xea2c789161487518e8a]))) (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789221457518e8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xea2c789161487518e8a])) (.tip ([0xea2c789161487518e8a])))
    (.tip ([0xea2c789161467520e8a]))) (.fork (.fork (.tip ([0xea2c789161467520e8a])) (.tip
    ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789161487518e8a])))) (.fork (.fork (.fork (.tip
    ([0xea2c789161487518e8a])) (.tip ([0xea2c7891a1487514e8a]))) (.tip ([0xea2c789221457518e8a])))
    (.fork (.tip ([0xea2c789161467520e8a])) (.tip ([0xea2c789161467520e8a]))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x122246851ce86])) (.tip ([0x11a2478520e86]))) (.tip ([0x11e2488518e86]))) (.fork (.fork
    (.tip ([0x11e2488518e86])) (.tip ([0x11a2478520e86]))) (.tip ([0x11a2478520e86])))) (.fork
    (.fork (.fork (.tip ([0x1222478518e86])) (.tip ([0x11a2478520e86]))) (.tip ([0x11e2468520e86])))
    (.fork (.fork (.tip ([0x11a2478520e86])) (.tip ([0x11e2468520e86]))) (.tip
    ([0x11e2488518e86]))))) (.fork (.fork (.fork (.fork (.tip ([0x122246851ce86])) (.tip
    ([0x122246851ce86]))) (.tip ([0x1222478518e86]))) (.fork (.fork (.tip ([0x11a2478520e86])) (.tip
    ([0x1222478518e86]))) (.tip ([0x11e2488518e86])))) (.fork (.fork (.fork (.tip
    ([0x11e2488518e86])) (.tip ([0x11a2478520e86]))) (.tip ([0x11a2478520e86]))) (.fork (.fork (.tip
    ([0x1222478518e86])) (.tip ([0x122246851ce86]))) (.tip ([0x1222478518e86])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x1222478518e86]))) (.tip
    ([0x11a2478520e86]))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.tip
    ([0x11e2468520e86])))) (.fork (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x122246851ce86]))) (.tip ([0x11a2478520e86]))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x122246851ce86]))) (.tip ([0x1222478518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1222478518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x1222478518e86]))) (.fork (.fork (.tip
    ([0x1222478518e86])) (.tip ([0x11a2478520e86]))) (.tip ([0x11a2478520e86])))) (.fork (.fork
    (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11a2478520e86]))) (.tip ([0x1222478518e86]))) (.fork
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x122246851ce86]))) (.tip ([0x11e2488518e86])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86])))
    (.tip ([0x11a2478520e86]))) (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86])))
    (.tip ([0x11e2468520e86])))) (.fork (.fork (.fork (.tip ([0x11a2478520e86])) (.tip
    ([0x11a2478520e86]))) (.tip ([0x11a2478520e86]))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x122246851ce86]))) (.tip ([0x11e2468520e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x122246851ce86])) (.tip ([0x122246851ce86]))) (.tip ([0x1222478518e86]))) (.fork (.fork (.tip
    ([0x1222478518e86])) (.tip ([0x122246851ce86]))) (.tip ([0x11e2488518e86])))) (.fork (.fork
    (.fork (.tip ([0x122246851ce86])) (.tip ([0x122246851ce86]))) (.tip ([0x11a2478520e86]))) (.fork
    (.fork (.tip ([0x1222478518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2488518e86]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x11a2478520e86])) (.tip ([0x1222478518e86]))) (.tip
    ([0x11a2478520e86]))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.tip
    ([0x1222478518e86])))) (.fork (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x11e2488518e86]))) (.tip ([0x11a2478520e86]))) (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11a2478520e86]))) (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x11e2488518e86])) (.tip ([0x122246851ce86]))) (.tip ([0x11e2468520e86]))) (.fork (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2468520e86])))) (.fork (.fork
    (.fork (.tip ([0x1222478518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2488518e86]))) (.fork
    (.tip ([0x1222478518e86])) (.tip ([0x11e2488518e86])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x122246851ce86])) (.tip ([0x11a2478520e86]))) (.tip ([0x1222478518e86])))
    (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11a2478520e86]))) (.tip
    ([0x11e2468520e86])))) (.fork (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2468520e86]))) (.tip ([0x11e2468520e86]))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x122246851ce86]))) (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x122246851ce86]))) (.tip ([0x1222478518e86]))) (.fork (.fork (.tip
    ([0x1222478518e86])) (.tip ([0x122246851ce86]))) (.tip ([0x11e2468520e86])))) (.fork (.fork
    (.fork (.tip ([0x1222478518e86])) (.tip ([0x11e2488518e86]))) (.tip ([0x11a2478520e86]))) (.fork
    (.fork (.tip ([0x1222478518e86])) (.tip ([0x122246851ce86]))) (.tip ([0x11e2488518e86]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x11a2478520e86])) (.tip ([0x1222478518e86]))) (.tip
    ([0x11e2468520e86]))) (.fork (.fork (.tip ([0x11a2478520e86])) (.tip ([0x11e2468520e86]))) (.tip
    ([0x11e2468520e86])))) (.fork (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x11e2488518e86]))) (.tip ([0x11a2478520e86]))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x1222478518e86]))) (.tip ([0x1222478518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x122246851ce86])) (.tip ([0x11a2478520e86]))) (.tip ([0x122246851ce86]))) (.fork (.fork (.tip
    ([0x11a2478520e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2468520e86])))) (.fork (.fork
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2488518e86]))) (.fork
    (.tip ([0x11e2488518e86])) (.tip ([0x1222478518e86]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1222478518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11a2478520e86]))) (.fork
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11a2478520e86]))))
    (.fork (.fork (.fork (.tip ([0x11a2478520e86])) (.tip ([0x11a2478520e86]))) (.tip
    ([0x11a2478520e86]))) (.fork (.fork (.tip ([0x11a2478520e86])) (.tip ([0x11e2468520e86]))) (.tip
    ([0x1222478518e86]))))) (.fork (.fork (.fork (.fork (.tip ([0x122246851ce86])) (.tip
    ([0x11e2468520e86]))) (.tip ([0x1222478518e86]))) (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x11a2478520e86]))) (.tip ([0x11e2468520e86])))) (.fork (.fork (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x122246851ce86]))) (.tip ([0x11a2478520e86]))) (.fork (.fork (.tip
    ([0x11e2488518e86])) (.tip ([0x122246851ce86]))) (.tip ([0x11e2488518e86])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86]))) (.tip
    ([0x1222478518e86]))) (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x1222478518e86]))) (.tip
    ([0x11e2488518e86])))) (.fork (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x11e2488518e86]))) (.tip ([0x11e2468520e86]))) (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x11e2468520e86]))) (.tip ([0x1222478518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1222478518e86])) (.tip ([0x11a2478520e86]))) (.tip ([0x11a2478520e86]))) (.fork (.fork (.tip
    ([0x11a2478520e86])) (.tip ([0x11a2478520e86]))) (.tip ([0x11e2488518e86])))) (.fork (.fork
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11a2478520e86]))) (.tip ([0x1222478518e86]))) (.fork
    (.tip ([0x11e2488518e86])) (.tip ([0x122246851ce86]))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x122246851ce86])) (.tip ([0x11e2468520e86]))) (.tip
    ([0x1222478518e86]))) (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.tip
    ([0x11e2468520e86])))) (.fork (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x11e2468520e86]))) (.tip ([0x11a2478520e86]))) (.fork (.fork (.tip ([0x11a2478520e86])) (.tip
    ([0x11e2488518e86]))) (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x122246851ce86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2488518e86]))) (.fork (.fork (.tip
    ([0x1222478518e86])) (.tip ([0x122246851ce86]))) (.tip ([0x11e2488518e86])))) (.fork (.fork
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11a2478520e86]))) (.tip ([0x11e2468520e86]))) (.fork
    (.fork (.tip ([0x1222478518e86])) (.tip ([0x1222478518e86]))) (.tip ([0x11e2488518e86]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x1222478518e86]))) (.tip
    ([0x122246851ce86]))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x122246851ce86]))) (.tip
    ([0x11a2478520e86])))) (.fork (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x1222478518e86]))) (.tip ([0x11e2468520e86]))) (.fork (.fork (.tip ([0x11a2478520e86])) (.tip
    ([0x11e2468520e86]))) (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x122246851ce86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2488518e86]))) (.fork (.fork (.tip
    ([0x11a2478520e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11a2478520e86])))) (.fork (.fork
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x1222478518e86]))) (.fork
    (.tip ([0x1222478518e86])) (.tip ([0x11e2488518e86]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1222478518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11a2478520e86]))) (.fork
    (.fork (.tip ([0x1222478518e86])) (.tip ([0x122246851ce86]))) (.tip ([0x11e2468520e86]))))
    (.fork (.fork (.fork (.tip ([0x11a2478520e86])) (.tip ([0x11e2468520e86]))) (.tip
    ([0x11a2478520e86]))) (.fork (.fork (.tip ([0x11a2478520e86])) (.tip ([0x122246851ce86]))) (.tip
    ([0x122246851ce86]))))) (.fork (.fork (.fork (.fork (.tip ([0x122246851ce86])) (.tip
    ([0x11e2468520e86]))) (.tip ([0x1222478518e86]))) (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x122246851ce86]))) (.tip ([0x11e2468520e86])))) (.fork (.fork (.fork (.tip
    ([0x11a2478520e86])) (.tip ([0x122246851ce86]))) (.tip ([0x11e2468520e86]))) (.fork (.fork (.tip
    ([0x11e2488518e86])) (.tip ([0x122246851ce86]))) (.tip ([0x11e2488518e86])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86]))) (.tip
    ([0x11e2468520e86]))) (.fork (.fork (.tip ([0x1222478518e86])) (.tip ([0x122246851ce86]))) (.tip
    ([0x1222478518e86])))) (.fork (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x11e2488518e86]))) (.tip ([0x11e2468520e86]))) (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x11a2478520e86]))) (.tip ([0x1222478518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1222478518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11a2478520e86]))) (.fork (.fork (.tip
    ([0x11a2478520e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2468520e86])))) (.fork (.fork
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11a2478520e86]))) (.tip ([0x11e2488518e86]))) (.fork
    (.tip ([0x11e2488518e86])) (.tip ([0x122246851ce86])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11a2478520e86]))) (.tip ([0x1222478518e86])))
    (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.tip
    ([0x11e2468520e86])))) (.fork (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x11a2478520e86]))) (.tip ([0x11a2478520e86]))) (.fork (.fork (.tip ([0x11a2478520e86])) (.tip
    ([0x122246851ce86]))) (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x122246851ce86])) (.tip ([0x122246851ce86]))) (.tip ([0x1222478518e86]))) (.fork (.fork (.tip
    ([0x1222478518e86])) (.tip ([0x122246851ce86]))) (.tip ([0x11e2468520e86])))) (.fork (.fork
    (.fork (.tip ([0x1222478518e86])) (.tip ([0x11e2488518e86]))) (.tip ([0x11e2468520e86]))) (.fork
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2488518e86]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x11a2478520e86])) (.tip ([0x11e2488518e86]))) (.tip
    ([0x11a2478520e86]))) (.fork (.fork (.tip ([0x11a2478520e86])) (.tip ([0x122246851ce86]))) (.tip
    ([0x11a2478520e86])))) (.fork (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x11e2488518e86]))) (.tip ([0x11e2468520e86]))) (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x122246851ce86]))) (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x122246851ce86]))) (.fork (.fork (.tip
    ([0x11a2478520e86])) (.tip ([0x11a2478520e86]))) (.tip ([0x11e2468520e86])))) (.fork (.fork
    (.fork (.tip ([0x1222478518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2488518e86]))) (.fork
    (.tip ([0x1222478518e86])) (.tip ([0x1222478518e86]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11a2478520e86]))) (.fork
    (.fork (.tip ([0x122246851ce86])) (.tip ([0x122246851ce86]))) (.tip ([0x11a2478520e86]))))
    (.fork (.fork (.fork (.tip ([0x1222478518e86])) (.tip ([0x11e2468520e86]))) (.tip
    ([0x11e2468520e86]))) (.fork (.fork (.tip ([0x11a2478520e86])) (.tip ([0x122246851ce86]))) (.tip
    ([0x1222478518e86]))))) (.fork (.fork (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x11e2468520e86]))) (.tip ([0x11e2488518e86]))) (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11a2478520e86]))) (.tip ([0x11e2468520e86])))) (.fork (.fork (.fork (.tip
    ([0x11a2478520e86])) (.tip ([0x11a2478520e86]))) (.tip ([0x1222478518e86]))) (.fork (.fork (.tip
    ([0x11e2488518e86])) (.tip ([0x122246851ce86]))) (.tip ([0x11e2488518e86])))))) (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x11a2478520e86])) (.tip ([0x11e2488518e86]))) (.tip
    ([0x1222478518e86]))) (.fork (.fork (.tip ([0x11a2478520e86])) (.tip ([0x1222478518e86]))) (.tip
    ([0x11e2488518e86])))) (.fork (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2488518e86]))) (.tip ([0x11e2468520e86]))) (.fork (.fork (.tip ([0x1222478518e86])) (.tip
    ([0x11a2478520e86]))) (.tip ([0x1222478518e86]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x1222478518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11a2478520e86]))) (.fork (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2488518e86])))) (.fork (.fork
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x1222478518e86]))) (.fork
    (.tip ([0x1222478518e86])) (.tip ([0x11a2478520e86])))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2488518e86]))) (.fork (.tip
    ([0x11e2488518e86])) (.tip ([0x11e2468520e86])))) (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2468520e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))))) (.fork
    (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2488518e86])))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))) (.tip
    ([0x11e2468520e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86])))) (.fork
    (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip ([0x11e2488518e86]))
    (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2468520e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86])))) (.fork
    (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip ([0x11e2468520e86]))
    (.tip ([0x11e2488518e86]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))) (.tip ([0x11e2468520e86]))) (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2468520e86])))) (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86]))))) (.fork
    (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2488518e86])))) (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2488518e86])))) (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2468520e86]))) (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))))) (.fork
    (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2488518e86])))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86])))
    (.tip ([0x11e2488518e86]))) (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))))
    (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86]))) (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))) (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2488518e86])))) (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86])))
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))) (.tip ([0x11e2468520e86]))) (.fork
    (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86])))) (.fork (.fork (.tip ([0x11e2468520e86]))
    (.tip ([0x11e2468520e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86])))))
    (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))) (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2488518e86])))) (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86])))) (.fork
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86]))) (.fork (.tip ([0x11e2468520e86]))
    (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2468520e86]))) (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86])))) (.fork
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip ([0x11e2488518e86]))
    (.tip ([0x11e2468520e86])))))) (.fork (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2468520e86]))) (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86])))) (.fork
    (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))) (.fork (.tip ([0x11e2488518e86]))
    (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2468520e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86])))) (.fork
    (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))) (.fork (.tip ([0x11e2468520e86]))
    (.tip ([0x11e2488518e86]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2468520e86]))) (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2468520e86])))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))))) (.fork
    (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2468520e86])))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2468520e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86]))) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86])))) (.fork
    (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))) (.fork (.tip ([0x11e2488518e86]))
    (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2468520e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86])))) (.fork
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip ([0x11e2468520e86]))
    (.tip ([0x11e2468520e86]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.tip ([0x11e2488518e86]))) (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2488518e86])))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))))) (.fork
    (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))) (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2468520e86])))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2468520e86])))))) (.fork
    (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))) (.fork (.tip
    ([0x11e2488518e86])) (.tip ([0x11e2468520e86])))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86]))))) (.fork
    (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip
    ([0x11e2488518e86])) (.tip ([0x11e2488518e86])))) (.fork (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86])))
    (.tip ([0x11e2468520e86]))) (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))))
    (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))) (.fork (.tip
    ([0x11e2488518e86])) (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2488518e86])))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86])))
    (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86])))))) (.fork (.fork (.fork (.fork
    (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2468520e86])))) (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86])))
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.tip
    ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2468520e86])))) (.fork (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86])))
    (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86]))) (.tip ([0x11e2468520e86])))
    (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86])))) (.fork (.fork (.tip
    ([0x11e2488518e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip
    ([0x11e2468520e86]))))) (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2488518e86])))) (.fork
    (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip ([0x11e2468520e86]))
    (.tip ([0x11e2488518e86])))))) (.fork (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2488518e86]))) (.fork (.tip ([0x11e2488518e86])) (.tip ([0x11e2488518e86])))) (.fork
    (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip ([0x11e2468520e86]))
    (.tip ([0x11e2488518e86]))))) (.fork (.fork (.fork (.tip ([0x11e2468520e86])) (.tip
    ([0x11e2468520e86]))) (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86])))) (.fork
    (.fork (.tip ([0x11e2468520e86])) (.tip ([0x11e2468520e86]))) (.fork (.tip ([0x11e2468520e86]))
    (.tip ([0x11e2488518e86])))))))))) i)

/-- The stage with 35 crossings scanned. -/
noncomputable def stage35 : Stage :=
  readStage 35 377 12 [58, 69, 62, 64, 67, 27, 65, 60, 63, 56, 61, 42, 59, 52,
  57, 46, 54, 55, 40, 53, 49, 50, 51, 21, 48, 44, 47, 14, 45, 36, 43, 38, 41, 34, 39, 32, 37, 0, 35,
  30, 33, 9, 31, 24, 28, 23, 26, 17, 25, 20, 22, 19, 3, 18, 5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1,
  2, 7] [(1, 7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15,
  3), (5, 17), (16, 14), (3, 19), (18, 14), (19, 21), (20, 22), (22, 14), (17, 25), (25, 23), (23,
  27), (26, 14), (24, 28), (28, 0), (9, 31), (31, 29), (30, 32), (33, 29), (0, 34), (35, 29), (32,
  36), (37, 29), (34, 38), (39, 27), (38, 40), (41, 29), (36, 42), (43, 29), (14, 44), (45, 27),
  (44, 46), (47, 21), (21, 48), (49, 50), (51, 46), (40, 52), (53, 27), (46, 54), (55, 27), (52,
  56), (57, 29), (42, 58), (59, 29), (56, 60), (61, 27), (60, 62), (63, 29), (27, 65), (62, 66),
  (64, 67), (58, 68), (69, 29)] (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [] 0 123 [0x210198040008e026018474101001404c0310e8202001c203300800004004]))
  (.tip (readGen [0x428910e84] 8 135
  [0x8405a1d02d01000490058031211d060411401300c28874181037c003]))) (.tip (readGen [0x448508e84]
  12 139 [0x3a05f8289081014156101107408805121020202ac20348e81a40a242040403c01180c48474181009801c,
  0x422a201b0740e80508e82020451d033008001ea2018d080ba04000778404e1d02701448408080d7080bf,
  0x74740ba04000f1840721d03901448408081d5080d83a06c020007480980611d04040c83a061018474101,
  0x840661d0330144840808212740c30308e8202883c40210e81c80a11d0404107880631d031810003e6201,
  0xc00a11d0404143840661d033010004c8010031211d06041308406f1d034810004a8034031211d060411e,
  0x1300c288741810514e81740611d0405144880541d02401423a0808288740c40308e82028a1c40240e81,
  0x1300c28874181059c010030a21d0604147]))) (.fork (.fork (.tip (readGen [0x448508e84] 16 145
  [0x840661d0330144840808121080903a054028908101011620199080cc04000418405a1d02d010000c0008,
  0x10030a21d060416b00d00c4847418102a004c0308e82020538098062420404093])) (.tip (readGen
  [0x428910e84] 11 139 [0x4402d210168740a8060014200e80c484080828201d01887410101b4003]))) (.tip
  (readGen [0x428910e84] 14 141
  [0x201f9d030c0c2887418140f8e81c8061443a0c0807c740f0030a21d060403a00e80c2887418100a0017,
  0x8874101023e101b0740a80510e820203d9d02fc0c28874181410ce8158061443a0c08086014018510e83,
  0x3a08081f5080ba3a05d02890810102ba201b1080f03a06c0300055440362101500800149080a83a06c02,
  0x40414a8908142887414484741420110200449a242057221d05b211d057006c0800126840571d0378144,
  0xaf0068062423a0c082a5080d83a0540288741010542101b0740a80510e82020a7c202a0e81500a242,
  0x4402d21016808002d8017018908e83020b1c4840a0807e08022bd121029110e825108e82b001c04])))) (.fork
  (.fork (.fork (.tip (readGen [0x108e82] 9 136
  [0x4b220198740cc04000f001300c48408081c402601887410102780340310e82020429d0360080008c008,
  0x34030a21d060415d01300c43a0808270026018908101])) (.tip (readGen [0x428910e84] 14 143
  [0x980621d04040fa01300c484080815c01a018874101023c010030a21d060403e880541d02a0100003c00a,
  0x3f21019808002bc01a018874101053c028031211d060414b880544202a0100049804c03121020209080, 0x44])))
  (.tip (readGen [0x110e82] 15 144
  [0x840781d03c0100049e10198740cc04000a2840481d0240144840808119100d83a06c0284741010110009,
  0x400c4847418105a80580310e82020b1420240e81b008002be02c018874101055210150740a8040014c]))) (.fork
  (.fork (.tip (readGen [0x428910e84] 7 133
  [0xa00c43a0808198014018908101030804c03121020204e4403321016808000c2014018874101007c00b,
  0xa00c28874181043c028031211d06040fd00d00c43a08081da01a018510e830206f00680624204040dc,
  0x1080a80200123])) (.tip (readGen [0x110e82] 17 148 []))) (.tip (readGen
  [0x448508e84] 8 133
  [0x33018001f401c030a21d06040348406c0189081010084042030a21d060501301400c28874181004c00c,
  0x404101840540100070c202d0e8198080019d080d80312102020668020062423a0c0810d100cc8406c1d,
  0x26018908e830209bc2036008004ace81200611d]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [] 8 133
  [0x3a05a030001a00740611d04040323a066018474101008620199080fc3a0780300009c202d0080004400a,
  0x20809d03300c23a080819a01a018510e8302043008c062423a0c080fa026018874101018a20175080ae,
  0x210198740cc0510e82])) (.tip (readGen [] 7 133
  [0x2601a01887410104440280308e820206600680621d04040c200d00c23a080803e01a0184741010078007,
  0x1a018510e8302091c203c0e81e008002]))) (.tip (readGen [0x108e82] 17 148
  [0x80184741010554001]))) (.fork (.fork (.tip (readGen [0x428910e84] 5 131
  [0x1300c484080822c01a01887410100ac002])) (.tip (readGen [0x108e82] 15 144
  [0x840721d0330144840808089100de840661d034818000ec044030a21d06040388805e4202f0100009c010,
  0x8510e830205780980621d04040a501300c48408081230809c3a04e028874101023220199080cc040007c,
  0x8510e83020af80780611d040415400f80c23a08082a2014018510e83020a6002c061443a0c0824e02201,
  0x740c1020116a880784203c0e81900c002d402901]))) (.tip (readGen [0x448508e84] 11 139
  [0x340308e82020a0c20360e81b0080025e01a01890810101b4003])))) (.fork (.fork (.fork (.tip
  (readGen [0x448508e84] 17 147
  [0x8510e830287280a0061443a0c081ca02c0189081010252101b0740a804000468805a1d02d010000c4005, 0x2101]))
  (.tip (readGen [0x428910e84] 13 141
  [0x8405a1d033014484080824a01d018510e83020794402ea1018c740b4060008b00b80c2887418100f4008,
  0x1100ba8405d02000ad8098062423a0c0829a01a018908e83020a4c402ea10168740ba0600131]))) (.tip
  (readGen [0x428910e84] 17 147
  [0x31211d06040e58805fc202fc10042ca20171080b804000b200d00c484080816201a01887410100b8009,
  0x2201390809c040015800fc0c484741814554038031211d060415501080c484741814394050]))) (.fork (.fork
  (.tip (readGen [0x108e82] 11 138
  [0x20620139080a83a05a030003c8098062420404073880484202a0e81500c000da01a0188741010168012,
  0x30a21d0604104880721d039010003a004c0310e8202063c4036210198740e40600083840661d0330100,
  0x3a07802890810104be201c9080cc3a06c030009480b0061443a0c0823b100fc8406c1d0390180042001c,
  0x450a101400621d040414201600c2887418104fc04c030a21d060413c840611d030c14484080a25f080e8,
  0x1080bf3a05e828874101])) (.tip (readGen [] 19 149
  [0x2fc10045da10190740b804001768406081887410145d2101900621d04041748804e42027010005c8005,
  0x840609d]))) (.tip (readGen [0x108e82] 10 138
  [0x680611d040411c00400c43a08082060140188741010220003])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x448508e84] 3 127
  [0x42033008002f004c031211d060404b8805a1d02d01000024003])) (.tip (readGen [0x108e82] 12 140
  [0x3a06602000848068061443a0c0820e02301890810101ea10150740d80400055880661d033010000f0008,
  0xd00c28874181051004c030a21d060414301300c43a0808261080cc]))) (.tip (readGen [0x428910e84] 11
  139 [0xd00c2887418104bc0340310e8202084009806242040410401300c43a08080f202601887410101b4007,
  0x1100c13a06082008a144032210150740e00600142]))) (.fork (.fork (.tip (readGen [0x110e82] 2
  126 [0x6806242040405900d00c23a080809c026018908101012a10168040009201a0184741010034005])) (.tip
  (readGen [0x110e82] 14 142
  [0x49100b43a04e028474101010c0340308e820201fc40330e81980a11d040403e3a06c01847410100e8007,
  0x8405401000a5420360e81b00a242040412601600c48408081]))) (.tip (readGen [0x110e82] 13 140
  [0xcf080c63a057028908101022ce8182062423a0c0a0dc740e0031211d060406e3a04801847410100f400b,
  0x840808263121028310e828308e82840c0224b12102f110e829108e82d002c04000928068062423a0c081,
  0x840631d03781448408082b7080d80310e82020a6c202d0e81980a21d04041498405a1d0330144])))) (.fork (.fork
  (.fork (.tip (readGen [0x448508e84] 15 143
  [0x887414884741480120200011220171080d03a06c0300020420340e81a0080005e02401890810100b0012,
  0x4000913a05e018908e83028461d02800c484741810232242050621d050611d050404108010448908148,
  0x840541d02a01448408081f6740e00308e820205780700611d04040ab00c00c48474181029a10150740a8,
  0x84080a2d5080e83a07c02890810105a8050030a21d06041543a05e818474101449ce81200611d0404127,
  0x48031211d060416f840611d0310144])) (.tip (readGen [] 10 137
  [0x28030a21d060414000e80c43a080818a01d01847410101c8003]))) (.tip (readGen [0x428910e84] 17
  147 [0x99080cc040015801600c48474181055610198740b404000b400d00c48408081520260188741010250005,
  0x2201]))) (.fork (.fork (.tip (readGen [0x110e82] 12 138
  [0x76062423a0c0a078740b0031211d060403c840631d031814484080804d080ba3a05d0289081010094023,
  0x203b9d02d00c4847418101ace817a062423a0c0a0aa74090031211d060405500b80c484741810148e81,
  0x32610144740ae04000c88874141020108a890817c887415484741340130200022a20168740f00508e82,
  0x847410103c4e8198062423a0c081d4740a80308e82020748050062423a0c081cd080c63a063028908101,
  0x84741420104200441e242058221d05c211d054006008001078805a1d02d01423a08081f3100ba3a05d02,
  0x3a0808255080b43a05a0289081010478e8178062423a0c0a212740a0031211d060410989081448874143,
  0x840a8443a0b0423a09400701000287100d23a06302847410104ca10198740b40512102020981d02a00c2,
  0x8b08e828a02282008a244840be443a0b2423a0ae00881000289121028510e828308e827a01e04008a1c4,
  0x20b3c202d0e81500a24204041573a05f818874101451e10150740b80510e82020a39d03300c43a08082,
  0x740cc0310e82])) (.tip (readGen [] 14 143
  [0x8510e830205080500611d040408f00100c4847418100f8064030a21d060403700a00c28874181003c008,
  0x2601887410105a4070030a21d060415e8805a4202a0e81680c0029601a01]))) (.tip (readGen [0x108e82]
  12 140 [0x15100ba8405d0200035c4027210168740a806000558805d4202d0e818c0c00078023018874101009800c,
  0x30a21d060410788063420330e818c0c001d402301890810103a40460310e820206480b0061443a0c081,
  0x8c0621d040415700d00c43a0808261100cc8405a1d03601800424058]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x108e82] 6 132
  [0x26018510e830208c00980621d04040d988054420360e81500c0017e01a01890810102e8004])) (.tip
  (readGen [0x110e82] 7 134 [0xd00c23a080821e01a0189081010400002]))) (.tip (readGen
  [0x108e82] 16 146
  [0xa5080d83a0750300048420304080411610190740a8040004500400c484080808202c01890810100c000c,
  0xc800801887410105580340308e82020a980980621d04040ac01c00c43a08081500260189081010266201,
  0x860611d040516b00700c23a08082]))) (.fork (.fork (.tip (readGen [0x108e82] 12 140
  [0x4040c901180c28874181022a10174740ba040006b010c0c43a08080d3100cc840541d03301800154009,
  0xe80c28874181050c046030a21d0604107010c0c48408081ef080c33a05e8200075007a0621d])) (.tip
  (readGen [0x428910e84] 18 149
  [0xc806242040417300d00c43a08082e20260189081010564034030a21d06040fc880544202a010002d8005, 0x0])))
  (.tip (readGen [0x428910e84] 6 131
  [0x887410102fc028030a21d06040ba840661d03301000180034030a21d060401c01600c48474181006800b,
  0x2002c018510e83020874403c0e81b008001fe02c018908e830207f4403321016808001b3080fc3a05a02,
  0x210168740b405121020208c0050062423a0c082])))) (.fork (.fork (.fork (.tip (readGen
  [0x110e82] 16 146
  [0x1300c43a08082a6017018908e83020481d02fc08042361013874094040008d00400c48474181011400a,
  0x1f81887410145ac0380310e82020b580c80621d0404164880609d0304100458220190740c80400160])) (.tip
  (readGen [0x428910e84] 10 137
  [0x50061443a0c081a2026018908101031620168740b4040008800d00c43a08080e401a01887410101c000c,
  0x40413b01300c4847418104722017e740bf040110388044420240e81100c0020601a018510e830207180,
  0x440304e8182080227d100c83a07c020009f006806242]))) (.tip (readGen [0x108e82] 4 128
  [0x8c061443a0c081ac740b403121020205e8068061443a0c08099080cc020002a840631d0318100005c005, 0x0])))
  (.fork (.fork (.tip (readGen [0x448508e84] 15 145
  [0x1180c23a080824e0230184741010288034031211d060408c01180c48408080f801d01890810100ec008,
  0x1a01890810105a803a0308e82020af80680611d040414c])) (.tip (readGen [] 21 153 []))) (.tip
  (readGen [0x448508e84] 14 143
  [0x40405c00d00c48408080a9080ba3a05d0200021c402d2101b0740e4060003e840721d039010000e800e,
  0x99080d83a072030006a0098062423a0c08143100cc840661d036018001e004c0308e820202f808c0611d,
  0x980611d040416900700c4847418105780340312102020a780500611d040414a01900c48474181049a201,
  0x0]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x110e82] 2 126
  [0x1080b4020004901300c48408080160260184741010020003])) (.tip (readGen [0x110e82] 12 140
  [0x8a1c402d210190740d4060014301300c48474181042620168740b4040010700d00c484741810154005,
  0x1080c13a06082]))) (.tip (readGen [0x428910e84] 9 135
  [0x2a0100040a20151080d8040008788066420330100021403f031211d060501400e00c484741810050006,
  0x58030a21d060412d880541d]))) (.fork (.fork (.tip (readGen [0x448508e84] 16 147
  [0xd00c484080812002c0184741010234002])) (.tip (readGen [0x110e82] 13 142
  [0x1180c484080811601d01847410100f4002]))) (.tip (readGen [0x110e82] 10 136
  [0x8c740c60510e820208e1d03600c23a08081a0023018908101031a10168040018a01a01847410101d4006,
  0x1080d83a06c0289081010502101])))) (.fork (.fork (.fork (.tip (readGen [0x428910e84] 12 139
  [0x88741010154e81820621d040503c3a07c01887410100f22018c740c60400026880634202e81000094021,
  0x3a0c080f4029018510e830203bc20378e81a40a21d040406b840611d03141443a080a0ab080e83a07402,
  0x980621d04040e600e80c4840808191080bf3a05f828908101422a10170740b8051210202045009806144,
  0x40410700e80c2887418103e4046030a21d06040f1840511d02b81443a08081d401a018510e830207480,
  0x8f1d03040c43a080a213080a83a07c02887410104261017e740bf051210202883c20220e81100a242,
  0x200a242040414300d00c2887418104ca201f9080cc3a07803000980068061443a0c08255080cc3a06602,
  0x604145840609d030414484080a289080d43a06a02890810105121017a740bd0512102028a1c20240e81,
  0x1a018908e83020b3c4033210174740d2060015701f00c48474181051c034031211d])) (.tip (readGen
  [0x428910e84] 9 137 [0x9806242040415d00d00c43a08081e0014018874101008c003]))) (.tip
  (readGen [0x428910e84] 15 143
  [0x20aa4202f0e8178080014d100c68406302000528084061443a0c08081080c63a05d02887410100ec005,
  0x24018908e83]))) (.fork (.fork (.tip (readGen [0x110e82] 13 140
  [0x40409f840571d02b8144840808116740c3031211d060506e3a06c018908e83020374202a008001a8010,
  0x2a00c23a08081f0740900308e82020758038062423a0c081cf080903a05402000654202a0e81500a242,
  0xc8740e4051210202098c4840a1c43a0a1c23a0a18086100224b12102b110e82b108e82b002c04000929d,
  0x508e82020b0c20304e81820a242040515b8406d1d03681448408082b7080e43a0720288741010526101,
  0x220150740a8])) (.tip (readGen [] 17 147
  [0x20ac4202fce817e08022ab100a8840501d02201800554034030a21d06040b400d00c484741810118005,
  0x1a018510e83]))) (.tip (readGen [0x110e82] 20 152 [0x1a01887410105e0001]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [] 10 137
  [0x2c018510e83020a044031a10198740c6060011c00d00c484741810340003])) (.tip (readGen [] 9 137
  [0x1300c43a080818601a018474101008c002]))) (.tip (readGen [0x108e82] 18 148
  [0x880661d033010005c610198740cc05121020207e420360e81b00a21d04040b601300c2887418102d4005,
  0x1c030a21d0604173]))) (.fork (.fork (.tip (readGen [0x108e82] 15 144
  [0x2046420318e818c08000f9080b43a05a028908101011220198740cc040003b8405e1d02f0100009c00c,
  0x9801f01847410104d804c0310e8202052c20310e81880800130026018908101024610108740840510e82,
  0x1480c28874181057c03e0308e82020a88068061443a0c082])) (.tip (readGen [] 16 145
  [0x3c010005ac04c030a21d06040a83a0540184741010240e81b00611d040404500d00c484741810104005,
  0x840781d]))) (.tip (readGen [0x448508e84] 15 145
  [0x890810101f220169080a83a05a0300022006806242040403b00f00c23a0808070022018908101009c00a,
  0x5006242040416a00d00c23a08082be02c018474101053004c0308e820209380c8062423a0c0811801a01, 0x0]))))
  (.fork (.fork (.fork (.tip (readGen [] 9 135
  [0x8908e830203f00e00611d040407100a00c484741810088e81820402029100d8840781d0320180005000d,
  0x940020061443a0c08204014018908e830206780e00621d04040c48805a4202a0e81680c0011201401,
  0x2c018510e830209e8020062423a0c0825b080bf02011288405001])) (.tip (readGen [] 15 143
  [0x3a06082847410140ee20190740c80508e820201dc20320e81900a21d04040388805c018474101009c01b,
  0x2a00c288741810232201bc740c60508e820203e1d03080c484741814110e81e8062423a0c08089100c1,
  0x88741810294e81900611d040409801100c48474181025c058031211d06040913a05d018510e83028461d,
  0x3a080a24f080b83a05c028874101049e20178740bc0508e820207dc20320e81900a21d04040af01900c2,
  0x4001518405f9d02fc1443a080a299080ac3a04a028874101053210184740be04001368405f9d02fc144,
  0x847410105aa20169080b43a05403000b14203a8e81d40a21d040415f840581d02c0100055210178740b8,
  0x22018510e83020b69d03040c23a080a2d5100e43a06a02]))) (.tip (readGen [0x428910e84] 18 149
  [0x8408082e602601887410105c4058030a21d06040fc8806c4203c0e81b00c0016c02601890810102d4005,
  0x700c4]))) (.fork (.fork (.tip (readGen [0x108e82] 11 138
  [0x880664203301000420034030a21d06041068805a4202a0e81680c000f3100cc840541d033018001b400a,
  0x3a0808284008018510e83020a09d03040c484080a25f080fc3a06a02890810104bc04c030a21d060411d,
  0x740c10310e82028a11d03800c4])) (.tip (readGen [0x110e82] 20 152 []))) (.tip
  (readGen [0x448508e84] 11 137
  [0x84080a0db080a03a05802890810101b40340308e8202034420330e816808000ae026018908101014401a,
  0x51210202041c20270e81380a2420404079840661d039010001da10198740b404000738405f9d02f8144,
  0x360e81b00a24204040e83a060818474101434ce81900611d04040d301600c48474181031e101b0740d8,
  0x512102020841d02fc0c23a080a20c740b80308e82020831d03600c23a0808209080cc3a072020007b42,
  0x13c10044be11d05e0058040012f840721d0330144840808253100f03a078028474101047610198740cc,
  0x3a05e0184741014504e81400611d04041413a04801847410104fce81b00611d040413c847414d])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x428910e84] 4 129
  [0xd00c484080822a02601887410100a8002])) (.tip (readGen [0x108e82] 14 142
  [0x1a00801887410102aa10150740d80400096880784202a0e81b00c0011f080b43a04202890810100f800c,
  0xa1100d83a054028474101052e1017e740bf0510e82028934202e0e81700a21d040412601300c48408082,
  0x1600c43a08082d9080c13a05f828874101457a10190740b80510e82020af420360e815008002]))) (.tip
  (readGen [0x428910e84] 16 147 [0xe80c43a08081200260189081010234002]))) (.fork (.fork
  (.tip (readGen [0x110e82] 5 130 [0x440330080045a2018c740c604000d701180c484741810060003]))
  (.tip (readGen [0x110e82] 16 146 [0x8806c1d02a01000580001]))) (.tip (readGen
  [0x108e82] 8 134 [0x8c0624204040ce8405a0100066808c0621d0404084880634202e81000084004])))) (.fork
  (.fork (.fork (.tip (readGen [0x108e82] 16 144
  [0x9908e820800204000484484094423a0ac0200022c202d0e81380a24204040418405a1d02d010000b400b,
  0x55a101b0740d80510e82020540098061443a0c0814e01a018474101026e101b00400127121029910e82,
  0x220182740c60508e82028b5c403800c23a08082d7080a83a054028874101])) (.tip (readGen
  [0x448508e84] 10 137
  [0x680611d04040c501040c484741814220054031211d060408801300c48408080e402601890810101c000f,
  0x8908e830288180a0062423a0c08207080843a0420200071c20308e818408021a3080e83a074020006880,
  0x209f00980611d040413b8405f1d02fc10044ba20151080a43a04a03000970020061443a0c0823802101,
  0x38018908e83]))) (.tip (readGen [0x428910e84] 17 147
  [0x8405f820085a4402e2101700800169080c13a0608200859420320e8190080016401a01890810102b400a,
  0x7e08022b1100b88405c02000ac006e062423a0c0a2aa021818908e830287280b0062423a0c081cb100bf,
  0x4402fe101]))) (.fork (.fork (.tip (readGen [0x448508e84] 14 143
  [0x84066020003c00740611d040405c840631d0318100010e201b1080d8040003e840661d033010000e800a,
  0x3a0c082bc026018510e83020a58068062423a0c0824d080cc3a066020006a0068062423a0c08143100b4,
  0x9806242])) (.tip (readGen [0x428910e84] 15 143
  [0x2a01800294034030a21d0604091890811000401000230e81b0061443a0c0808802201887410100b000e,
  0x552101387409c0512102020939d02e00c43a08081f601e01890810102ae201a0040014d100b48405a1d,
  0x40016f880624202f010005b610182740c10510e82028b5420320e81900a21d040416a00600c48474181,
  0x220178740bc]))) (.tip (readGen [0x448508e84] 18 149
  [0x1040c23a080a2e602401847410105ce201c9080e404000fc01600c23a080816601a0189081010248005])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [0x448508e84] 7 133
  [0x8405a1d02d0180037804c0308e820206e00500624204040cc00a00c23a0808184026018474101027000b,
  0x8510e830208980b00611d040411101600c484741810400028030a21d06040fd00d00c48408081db100a8,
  0x7e061443a0c0a22601001])) (.tip (readGen [] 11 139
  [0x70030a21d060414201600c4847418104bc002]))) (.tip (readGen [0x110e82] 8 134
  [0x3a014018908101021803403121020204200b00611d040407d00d00c43a0808068038018874101004c011,
  0x680611d04040e1880721d02d01423a08081be014018474101033a201c8740b404000c101300c48408081,
  0x4041243a06c018874101045220183080bd3a05f8300880c403e0e8170080020201a018908e830207780,
  0x1100a8840661d033018005700580308e8202095c20270e81980a242]))) (.fork (.fork (.tip (readGen
  [0x110e82] 15 144
  [0x847418101f0e81200611d040404400d00c4847418100ee10170740b8040003801200c48474181009c008,
  0x210168740b4040015f840541d02a0100053210198740cc04000a200d00c4])) (.tip (readGen [0x110e82]
  9 136 [0x5a01401890810104080580308e8202067805006242040408701900c23a080804402c0188741010050007,
  0x820611d040512d01200c23a08082]))) (.tip (readGen [0x110e82] 8 134
  [0x330e819808001820260189081010274028031210202043009806242040408400a00c48474181008400b,
  0x3a0808229100a884054020008080980611d04040e1880661d03301423a08081be014018908e8302066c4,
  0x210168740b40512102020921d03600c4])))) (.fork (.fork (.fork (.tip (readGen [0x108e82] 13
  142 [0xa00c28874181049404c0310e8202045c402d21016808000dc01a01890810100f4004])) (.tip
  (readGen [0x110e82] 12 140
  [0x308e820203b80b0062423a0c080d6021818908e830282a80e0062423a0c080aa0230189081010094010,
  0x8080020e014018908e8302075008c0611d04040e900e80c4840808193100a8840481d0240180022804c,
  0x89080bd3a05f02008a19d02c0080050c03a0308e8202099008c0611d040412a8405f8100883c202b0e81,
  0x4202a0e815008002]))) (.tip (readGen [0x448508e84] 4 129
  [0x220198740cc04000bd00d00c484741810140002]))) (.fork (.tip (readGen [0x108e82] 16 146
  [0x84741010590058030a21d06041608406c1d03601000240058030a21d060408d8406c1d03601000114006,
  0x1600c23a08082d601401])) (.tip (readGen [0x448508e84] 19 151
  [0x1600c23a08081c80140189081010254002])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [] 2 127 [0x1300c23a080816e0260188741010124002])) (.tip (readGen
  [0x428910e84] 10 137
  [0x687409c040014000e80c2887418104b804c031210202082c20330e8198080020601d01887410101d0005,
  0x2201]))) (.tip (readGen [0x108e82] 11 138
  [0x980800107100cc3a066020003c8098062420404073880664202d0e81b00c000da01a018874101016800f,
  0x60411d880661d0330100042004c030a21d060410600d00c28874181034c04c0310e8202063c402d2101,
  0x8874181050610182740c1051210202897c20350e81d80a242040412f840661d02d010004a404c030a21d,
  0xe818c0621d040514201900c2]))) (.fork (.fork (.tip (readGen [0x448508e84] 14 143
  [0x20103e8804e420280e81080c0007c026018908e830201b80980611d040403600d00c48474181003c012,
  0x308e8202050005006242040408f01300c48408080f7080d83a06c020003c4402a2101b00800087080bf,
  0x31211d060412600a00c48408081f5080cc3a05a020006a00680611d04040ae01300c484741810284034,
  0x2c018908e83020af009806242040415000400c28874181052c04c])) (.tip (readGen [0x428910e84] 12
  141 [0xe80c48408082860230188741010154002]))) (.tip (readGen [0x110e82] 8 134
  [0x680a11d04040df00d00c23a080819d100cc3a05a0200060806806242040408400d00c484741810084008,
  0x4402d0e819808002b9080b43a0660289081010492201e1080903a0480300080c40330e81])))) (.fork (.fork
  (.fork (.tip (readGen [0x448508e84] 10 137
  [0x40410501600c48474181040e10182740c104010d088066420320e81a80c001a002601890810101d0009,
  0x7e062423a0c0a280004018908e83020a04402d210168080025c01a018510e830208e00500611d])) (.tip
  (readGen [0x110e82] 16 146
  [0x84741814240048031211d06040908405f9d02f4100423610170740a8040008d00a00c48474181011400a,
  0x887410145ac0380310e82020b5c40304e818208022c1100c83a06402000b000b00621d040415301040c4, 0x1f81])))
  (.tip (readGen [0x110e82] 16 146
  [0x20b24403061017e08022c1100c8840501d02a0180058001c031211d060409000a00c484741810114006,
  0x1401887410105ac0580310e82]))) (.fork (.fork (.tip (readGen [0x110e82] 9 134
  [0x312102020438098062423a0c080e201a0189081010196101e0740d80510e820200a4202d0080004800c,
  0x887410104a003a0308e82020799d03c00c23a080819f080b43a06602000624203300c43a080811308090,
  0x3a06081847410144b4e81900611d040412d8405401])) (.tip (readGen [] 16 145
  [0xd00c2887418102a2201a4740ea0508e8202048440330e81680a11d040404501300c484741810104007,
  0x420210e810808002d7100b48405a02000b2420390e81380a21d0404160]))) (.tip (readGen
  [0x448508e84] 10 137
  [0x980611d04040c500fc0c484741814220014031211d060408800d00c48408080e401a01890810101c0011,
  0x8908e83020819d0304080438e20199080fc3a0640300071c202f8e817a08021a30808c3a05a020006880,
  0x4ee10184740c2040112e8806c4203a0e81a00c0025c038018510e830208e007c062423a0c0a20600c01,
  0x1f818908e830289f0070062423a0c0827c01a018474101]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x110e82] 10 136
  [0xb00a242040408801600c23a08080ea002018908e830203a006806242040406600d00c484741810158014,
  0xa2740b70308e8202868440240e81200a11d04040d000d00c484080818d100cc840660200062c20360e81,
  0x405103840501d028014484080820602601847410103d4e81200611d04040e3880781d03c01423a08081,
  0x209f4202a0e81200a21d040411c840609d03041004416201e1080f83a0640300082c202fce817e0a242,
  0x420318e81880a24204051403a0700189081010502101e0740f00512102])) (.tip (readGen [] 8 135
  [0x98061443a0c08248740d8020011401300c43a08081b60260184741010080004]))) (.tip (readGen
  [0x108e82] 19 150
  [0x28b900900611d040417201040c288741814390048030a21d06040e48405f010084ac202c0080025400a,
  0x1080c23a080a2ec02801847410105d803f030a21d060517400e00c2887418105d00410308e82]))) (.fork (.fork
  (.tip (readGen [0x108e82] 13 140
  [0x840661d0330144840808084740d803121020201ec20330e81980a24204040393a05401887410100d4019,
  0x86021840083744840b8443a0ac423a0ac00e010000dd080d83a06c02890810101b220198740cc0400053,
  0x6000e700d00c288741810328e81b00621d040409f840691d02e81443a0808117121028710e828708e82,
  0x8405a1d02d01448408081f1080b43a05a02890810103ca1012074090051210202075c402d210150740b4,
  0x84741010524e81500621d04041313a066818510e83028929d03800c28874181049404c030a21d060411b,
  0x8408082c3080ea3a069028874101056e20168740b4040014e880661d03301423a080829b1009c3a07202,
  0x1100d80308e82020b44202a00c4])) (.tip (readGen [] 15 143
  [0x4040af01200c288741810298e81e0061443a0c08118740a8031211d060404400f00c484741810100009,
  0x20b54402d0e816808002a9080d83a06c028874101049e20188740c40508e820207dc202f0e81780a21d,
  0x220120740900508e82]))) (.tip (readGen [0x110e82] 11 138
  [0x2a01000410034031211d06040e88805a1d02d0100034c028031211d060407900400c4847418101b400d,
  0x40512f3a07001847410104bc034031211d06041298806c1d0360100047404c031211d0604108840541d,
  0x8405f9d02fc100450610170740b804001418406c1d036010004fce81880611d])))) (.fork (.fork (.fork (.tip
  (readGen [0x108e82] 9 134
  [0x3880280310e8202032c20330e81980800067121025108e82b00800047100f03a0480284741010050008,
  0x21017e740c1051210202896c202e0e81900a242040412d00d00c48408081e7080cc3a05a028908101])) (.tip
  (readGen [0x448508e84] 13 141
  [0x39010001b004c031211d060405b880661d0330100010a10120740a8040003d00d00c4847418100d4015,
  0x31211d060508b01500c48474181022e10184740c2051210202837420340e81d00a242040406e840721d,
  0x8474181048220168740b404000f28404e1d027010003ac034031211d06040cb01600c48474181027c041,
  0x6041498805a1d02d010004cc010031211d06041313a0658184741014494e81a00611d040412501300c4,
  0x58030a21d060416800100c48474181056c010030a21d]))) (.tip (readGen [0x428910e84] 18 149
  [0x8408082e6029018510e830207e44036210198740cc06000b601100c484080816601f0188741010248005,
  0xa00c4]))) (.fork (.fork (.tip (readGen [0x108e82] 11 138
  [0xb0740d804000838805a4202d010001e4034031210202039c202d0e819808000da026018874101016800a,
  0x85100cc8405a1d036018004a620169080cc3a0540300084440330e819808001d001a018874101031e201,
  0x840781d02401443a08082])) (.tip (readGen [] 20 151 [0x840661d02d010005e0001]))) (.tip
  (readGen [0x448508e84] 14 143
  [0x31211d060412601300c48408081f402601847410102ba20198740b404000438805a4202d010000f8005,
  0x28])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x428910e84] 2 125
  [0x210198740cc0510e820205bc203300800164e8198040009401a018510e8302006c20330080002c005])) (.tip
  (readGen [0x108e82] 13 140
  [0x7e08020dd121026910e827908e823800a04000371d02a00c4840808085080b43a07202887410100d4013,
  0x40410b8806c1d0360100039c04c0310e82020604202a0080023a10138740a80510e8202045c43a09f00,
  0x524e817e0621d04051313a05001887410104c4e817a061443a0c0a24b080c63a0630200086007406242,
  0x5c7409e0510e82020adc402d210198740a8060014e8806c1d03c01423a080829b1009c3a042028474101,
  0x420330e81c80a24204041613a05f018874101456e101]))) (.tip (readGen [0x110e82] 13 142
  [0x1180c4840808116029018908e830203700740611d040406c01180c48408080b601a01847410100e400a,
  0x1d018908101056e10182040224b100a88406a1d03f018004940460308e820207580740624204040cb]))) (.fork
  (.fork (.tip (readGen [0x428910e84] 3 127
  [0x2601890810103540340310e820205c1d0330080013e10198740cc040004b00d00c288741810038005])) (.tip
  (readGen [0x110e82] 15 144
  [0x4a026018474101024610150740a8051210202046440330e81980a11d040404401300c4847418100ec007,
  0x840661d0330100057e10150740a8040014c01300c48408081]))) (.tip (readGen [0x110e82] 14 142
  [0x2a00c23a08081a8740a80308e820203c4203300800170e81680611d04040433a05401847410100e8005, 0x1d]))))
  (.fork (.fork (.fork (.tip (readGen [0x108e82] 5 130
  [0x1a018510e830208bc202d0e8168080017d100cc8406c1d033018000ac003])) (.tip (readGen
  [0x448508e84] 13 141
  [0x4402d0e816808002c201a0184741010328034031211d060409f8405a1d02d010001b0004]))) (.tip
  (readGen [0x428910e84] 15 143
  [0x8874181024624204a0028040008c3a066018510e83020220084061443a0c0805e02101887410100b0009,
  0x1c018908e83020aa4202f8e817c0a21d04040fb00f80c4840808157100c802000a600e80c2]))) (.fork (.fork
  (.tip (readGen [0x110e82] 14 142
  [0x3a06181847410140fa201f8740e40508e820201f1d02400c23a0808075080a83a05402890810100dc011,
  0x680a11d04040788405a1d02d0100017e1015c740ba040005c01300c484741810150e81b00611d0404043,
  0x40014a840661d033014484080824d100cc3a05a028474101035210168740b4051210202050c402d0e81,
  0x2d010005a610168740b40512102020af0098062423a0c0829f080f03a078028874101052e101b0740d8,
  0x8405a1d])) (.tip (readGen [0x108e82] 16 146 [0x2601847410105ac001]))) (.tip
  (readGen [0x108e82] 13 142
  [0x50061443a0c0824a01a01890810103ac0520310e8202045c402d0e816808000dc01a018874101016c007,
  0x17018874101056c0340310e820209880]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 7 133
  [0x25100d802000fd01300c43a08081b801a018510e830203080680611d040401e01300c48474181006c006,
  0x88066420360e81980c002])) (.tip (readGen [0x428910e84] 13 141
  [0x310e82020374403321019808000bc01a018874101014c034030a21d06040398405a1d033010000d400e,
  0x8405c1d02a014484080824a01a018908101046e10198740b4040009f88069420318e81980c0011674090,
  0x318e81680c002b60260188741010538034031211d060414d8805a1d02d010004c61017e062420405125,
  0x8805d42]))) (.tip (readGen [] 16 143
  [0x8b10e82900240284741010114e8120062423a0c08082740e4031211d06040303a05401847410100b4011,
  0x20010018474101024211d04f80420510e8202846c23a09800a00a21d040408d887414101041423a080a0,
  0x20ab1d03c00c2887418102a22018d080b43a05d030004dc402d0e81980a11d040409300fc0c23a080a1,
  0x88741488474158012020005ae11d04f80420510e82028b0423a09800a00a21d04041603a048018510e83,
  0x2242050e21d050611d0518044080116b8908158]))) (.fork (.fork (.tip (readGen [0x428910e84] 12
  139 [0x203b9d03040c43a080a0ab080b43a0760288741010154e81f80621d040403c880631d03181000098011,
  0x2083808c061443a0c081d202601887410103980460312102020640098061443a0c080f4023018510e83,
  0x840808287100cc8405a1d036018004c0046030a21d060412a3a078018874101042610150740a80512102,
  0x440330e819808002ae026018908e83020a3c202a0e81500a24204041448405a1d02d0144])) (.tip (readGen
  [0x110e82] 15 144
  [0x84080a119080a0031210202046440360e81b00a11d040404401200c23a080808002401847410100bc00f,
  0x58080024e01c018908e830207dc20320e8190080015e0180189081010298058031210202052c202fc0c4,
  0x40416f01080c4847418145a8068031211d060416a01c00c43a08082a9080bf3a05f8200893c202b0e81,
  0x9006242]))) (.tip (readGen [0x110e82] 7 132
  [0x6040cc88066420360e81680c0018401a018908101028e20169080b4040009c01300c48474181007c00f,
  0x1300c4847418103b40340308e8202070440360e81b00a11d04040de8405a1d02d01000370058031211d,
  0x444e101c0740e00510e82020899d02a0080044610150740a8051210202080420360e81b00a21d04040fd,
  0x4203600c4840808247080c13a060828874101])))) (.fork (.fork (.fork (.tip (readGen
  [0x448508e84] 15 145
  [0x500611d040414c00d00c23a080824e014018908e8302046440330e8198080008802601890810100ec007,
  0x2c01890810105a804c0308e82020af80])) (.tip (readGen [0x110e82] 11 138
  [0x1600c23a08080e6038018908e8302036806806242040405d00a00c48408080b401a018908101009001b,
  0xd00c4847418102040340308e82020400082062423a0c0a0f2030018908e830203c80680611d0404076,
  0x38062423a0c081d1080bf3a05f8200869c202e0e817008001a6026018908101031c01c031211d0604083,
  0x68740cc040011d00a00c484741810422101f8740fc0400106840781d03c010004100340308e820207b00,
  0x360100050610150740a8040013f840541d02a010004f0e816e0611d040512f00700c4847418104a6201,
  0x210184740c20512102028a1420340e81a00a24204041428406c1d]))) (.tip (readGen [0x448508e84] 7
  133 [0x8874181044a10198740b4040010f01300c484741810400034031211d0604061880661d0330100006c005,
  0x1600c2]))) (.fork (.tip (readGen [0x448508e84] 13 141
  [0x880481d02401423a080824b100cc3a06602000794202a0e81500a242040406e840781d03c010000f4008,
  0x1300c48474181056c028030a21d060414d01600c288741810524058031211d0604131])) (.tip (readGen
  [0x108e82] 15 144
  [0x8405e1d02f010003ec044030a21d06040af840541d02a01443a0808119080cc3a0660289081010110006,
  0x1100a83a06c02000b500900611d0404154]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x108e82] 2 126 [0x1080b402000b700d00c43a080801601a0189081010020003])) (.tip
  (readGen [0x110e82] 12 140
  [0x69080b4040010700e80c23a08080f401d01847410101dc058031211d060405501600c4847418100f000a,
  0x4041578805a420270e81200c00289100b48405a02000a1806806242040413001300c484741810426201,
  0x8c06242]))) (.tip (readGen [0x428910e84] 9 135
  [0x980624204040c401180c4847418102240340310e820203880740621d040406f00700c48474181005000a,
  0x500c0027a01d01890810104e404c030a21d060412d01300c4847418104a2201e1080cc3a072030008100,
  0x88057420318e81]))) (.fork (.fork (.tip (readGen [0x448508e84] 18 149
  [0xd00c23a08082b3100b43a05a020007e0050062423a0c0816c01a01847410102d4004])) (.tip (readGen
  [0x110e82] 14 142
  [0x1f100903a048028474101010c0280308e820201fc40330e81980a11d040403e3a07801847410100e800d,
  0x1a01d018908e830207d4202e8e8174080015c01401890810102a80700312102020520098062423a0c081,
  0x9806242040416c8404801000a5420360e81b00a242040412601180c23a08082]))) (.tip (readGen
  [0x428910e84] 11 137
  [0x2041c20360e81b00a21d040407900d00c2887418101da101c87409c0510e8202036c202a0080016800e,
  0x500a242040411d8406c1d02a01443a0808211080a80310e8202074420330e8168080018f080900310e82,
  0x580100050a101b0740d80512102020a09d02400c2887418104be10138740cc0510e8202094c202a0e81,
  0x2242050e21d04fe11d0510180450a21d048211d])))) (.fork (.fork (.fork (.tip (readGen
  [0x428910e84] 13 141
  [0x2837420240e81400a21d040406e00d00c288741810108034030a21d060403d840661d033010000d4010,
  0x280e81400a242040412501600c43a08081cf100d884054020004fc402a2101500800116740bf0310e82,
  0x40015b01600c484741810534010031211d0604149880481d024010004c61017e740bf051210202892c2,
  0x58030a21d06041618805f9d02fc100456e20158740ac])) (.tip (readGen [0x428910e84] 15 145
  [0x1300c43a08082d401d018908101049e20199080cc040008c00e80c288741810110004]))) (.tip (readGen
  [0x428910e84] 16 145
  [0x23018908101029c0460310e8202049c202d0e81680a21d040404500e80c2887418100c0004]))) (.fork (.fork
  (.tip (readGen [0x428910e84] 11 137
  [0x2036c20330e819808000c7080cc3a066020002d420360e81b00a21d040405801300c28874181015c013,
  0x31e10168740b40510e8202040c202d0e81680a21d040407901300c2887418101ce10150740a80510e82,
  0x40411d8405a1d02d01443a0808211080d83a06c0289081010410034030a21d06040f68405a1d02d0100,
  0x50610150740a805121020209f9d030c0c2887418144be10120740900510e8202094c203c0e81e00a242,
  0x108e828402102008a1423a0a800a00800285080a83a054028908101])) (.tip (readGen [0x110e82] 13
  140 [0x8805a1d02d01423a0808084740bd0308e820281e9d02a00c23a080807b080cc3a06602890810100d4019,
  0x3a0c081ce0260189081010300028031211d060408e840451d03a8144840808116740bd031211d060506e,
  0x6108e82600180400092c202e8e8174080023e01d018474101042e20168740b40508e820207900e006242,
  0x3a05f82890810144c61011074088051210202098c48409f443a09f423a09f007c100224b121026110e82,
  0x3a080829b080bf3a05f828874101452610110740880510e82020a4c202400800522101b0040028d080bf,
  0xc3080be3a05f028908101456e10124740920512102020adc20304e81820a21d040514d840701d0380144,
  0x8806c1d03601423a08082]))) (.tip (readGen [0x108e82] 13 140
  [0x23a10144740ba0510e8202045c484097443a097423a097005c10000dd080ea3a06902890810100f400d,
  0x3a0808262740bf030a21d06051253a05c018510e8302092c4031a10198740c606000e78405d1d02e8100,
  0x40415b8805a1d03301423a080829b100c63a0570284741010524046030a21d06041488405d1d02e8144,
  0x21018c740ba0512102020b0c202a0e81500a21d]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [] 10 135
  [0x8805a1d02d01423a08080e5100cc3a06602847410101c004c030a21d06040678805a1d02701000054019,
  0x10740e0030a21d0604088880541d02a01423a0808104014018908e830203ac40270e81380a11d0404074,
  0xe9080b43a05a0288741010348e8186062423a0c0a1a3080b43a05a0288741010314e8182061443a0c0a1,
  0x208cc20304e81820a21d0405105840701d03801443a080820a01a018908e830207a8068062423a0c081,
  0x44b8e8160062423a0c0825d10e8282020820088e44840be443a0aa423a0be00a81000238740a80310e82,
  0x88741814500e81c0061443a0c08280740c1030a21d060513e3a070018510e830209f1d02f80c48474181,
  0x1d03100c2])) (.tip (readGen [0x110e82] 6 132
  [0x220168740b4040011800d00c4847418102fc002]))) (.tip (readGen [0x108e82] 15 144
  [0x40007c840571d02b8144840808089100b48405a020001d808806242040402f8405e1d02f0100009c011,
  0x3a05e020004c0078062420404097840609d03041443a080a119080c83a064028874101023210198740cc,
  0xb0740d4060016a01300c23a08082c402401847410105500420308e82020a8c40310e818808001f7080bc,
  0x440310e82020b780780621d040416d3a06081008b5440332101]))) (.fork (.fork (.tip (readGen
  [0x108e82] 11 138
  [0xd00c43a08080c601a01887410101740280310e820202d4202a0e815008000b001a018908101015c011,
  0x330e81b00c00107100d8840661d0330180020620199080d83a05a030003cc402a2101c874084060006d,
  0x38061443a0c0823b100e4840541d03f01800422201e1080d83a06c030007400980621d04040c78807242,
  0x3a05e818874101450a10150740a80510e82020a144030408044a620191080fc3a07e030009480])) (.tip
  (readGen [0x428910e84] 17 147
  [0x8405a02000ac0082062423a0c0a1ca024018908e830207280980621d040409400e80c2887418100c4005,
  0x1100cc]))) (.tip (readGen [0x110e82] 5 130
  [0x3a066020006b80b0062423a0c0817c01a01847410102ec028031211d060402b01300c484741810060008,
  0x8405a1d0330100045e101b0740d8040011600d00c48408081b1080cc])))) (.fork (.fork (.fork (.tip
  (readGen [0x110e82] 15 144
  [0x20460074062423a0c080f9100d23a069028474101011003a031211d060403b840621d02f010000e000e,
  0x840621d0404151840781d03c0100049c03c031211d06040fb8405d1d0318100028a10138740b40512102,
  0x7e062423a0c0a2d401c018908e83020b500980621d0404162840571d0348100057c0580310e82020aa00, 0x0]))
  (.tip (readGen [] 16 145
  [0x88741010234e81860611d040504500fc0c484741814104008031211d060404101600c4847418100c0015,
  0x3a0c08133100c53a0620284741014242201d0740c80508e82020484202dce81740a21d040508d3a04801,
  0x8a9c202a0e817008002a602c018510e83020560082061443a0c0a15003c018510e830205400b006242,
  0x70740b804001648405a9d02f81443a080a2c1080b03a0580288741010580010030a21d06041563a05f81,
  0x220183080c53a06303008b5c40322101a0740d8060016b8405f9d02fc1004592101]))) (.tip (readGen
  [0x428910e84] 19 151 [0xd00c48408081c80260188741010254002]))) (.fork (.fork (.tip
  (readGen [0x448508e84] 12 139
  [0x980a11d040410700d00c48408081cc01d0184741010320e819804000ef080903a05402890810100f000b,
  0x3a0720284741010512201b00611d04041438405d1d031810004aa10168740b4051210202084c40330e81,
  0x1a018908e83020ab8068061443a0c0828f100cc])) (.tip (readGen [] 20 151
  [0x880631d02e810005e0001]))) (.tip (readGen [0x448508e84] 12 139
  [0x40405500e80c48408080a5080a23a06302890810100f004c031211d060402600e80c484741810094017,
  0x8474101022a20175080d20400077840571d02e81448408080d6740c103121020282ac20330e81a80a242,
  0x348e818c0a24204040ea840631d02e810003a4046031211d06040c900e80c23a0808191100e43a07202,
  0x604130840661d02d010004aa101500624204041098807e1d03f01423a080820f100ba3a05d020007cc2,
  0x3301423a0808288740bf0308e82028a19d02200c23a0808287100c6840661d02e818004c8034031211d,
  0x4c031211d0604157880661d])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x448508e84] 4 129
  [0x980611d04041153a066010005e80680624204040b901300c23a080809801a01890810100a8005])) (.tip
  (readGen [0x448508e84] 7 133
  [0x8874181044e10198740cc040010f00d00c484741810400058030a21d06040fd880661d03301000378006,
  0x4c031211d060412301c00c2]))) (.tip (readGen [0x108e82] 14 142
  [0x1080d83a05402887410105780580310e82020524202d0e8168080011e01a01890810100fc004]))) (.fork (.fork
  (.tip (readGen [0x448508e84] 3 127
  [0x5e00980624204040b801300c48474181012ce8168040001c01a018908e83020064202d00800024007,
  0x680611d04040d53a06601])) (.tip (readGen [0x108e82] 14 142
  [0x68740b4051210202021806806242040403f8407e1d033014484080807d080cc3a06602890810100e8011,
  0x5121020206a0074061443a0c0815c02c018874101029220198740b4040008f8805a42033010001ee101,
  0x8874181052a10182740c10510e8202893420320e81900a21d0404126880694202e810003ea10168740cc,
  0x3a0308e82020b180980611d04041528805a1d0330100054220169080cc040014f00d00c2]))) (.tip
  (readGen [0x448508e84] 9 135
  [0x2a0e8150080025a02c018908e8302081420360080033c041030a21d060501401200c288741810050005, 0x44]))))
  (.fork (.fork (.fork (.tip (readGen [0x108e82] 18 148
  [0xe201401847410105c210168740b405121020207e4202a0e81500a21d04040b600d00c2887418102d4008,
  0x340308e82020bb8082061443a0c0a2e6024018510e83020b9c40362101b008002])) (.tip (readGen
  [0x448508e84] 11 139
  [0x840641d035018004bc04c03121020208400680611d040410400d00c48408080f201a01890810101b4007,
  0x38018908e83020a1420304e8182080225f100b4]))) (.tip (readGen [0x110e82] 15 144
  [0x938088062423a0c081f7100bc3a05e0200057c203c00c4840808119100b43a05a0284741010110008,
  0xb0062423a0c082d5080cc3a05a02000af80700621d04041548405401]))) (.fork (.fork (.tip (readGen
  [0x108e82] 14 144 [0x1300c484080807c01a018874101003c002])) (.tip (readGen [0x110e82] 17
  146 [0x84741810250e81840611d04050463a0680184741010118e81e00611d040403100d00c4847418100b800d,
  0x3a064028874101039610168740b404000b1840540100056c202fc08042a610128740e404000a900d00c4,
  0x210172740b90510e82028aac20220e81100a21d0404155840609d03041443a080a1cb080c8]))) (.tip
  (readGen [0x108e82] 9 136
  [0x8874101027804c0308e820204480980621d04040858804e4202d0e81200c00046014018474101005000a,
  0x8510e83020ae80500621d0404138880481d02a010003c003403121020206780b0061443a0c0818601401,
  0x2c01]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x108e82] 8 134
  [0x980621d040409d00a00c43a080810c026018874101021220150740a804000218805a1d03301000080008,
  0x14018510e830208080980624204040e13a054010006680])) (.tip (readGen [0x428910e84] 13 141
  [0x47c0460310e820207380740621d040408e8805bc202f4e81740c00117080b43a05a02887410101b800c,
  0x31211d06041498805a1d02d010004c610150740a8051210202092c402ea1018c080024001e818908101,
  0x220169080ba3a05703000ad808c0621d040414e01300c484741810534034]))) (.tip (readGen
  [0x428910e84] 10 137
  [0x88741810344034031210202062c403f210198740d8060008801300c43a08080e402601887410101c000c,
  0x30a21d060412e01600c48474181047220187080c13a0610300881c4036210190740d0060010301f00c2,
  0x22017e740bf040113e8805c420360e81400c0027c02601890810104ec010]))) (.fork (.fork (.tip
  (readGen [0x428910e84] 14 143
  [0x69080b404000a101300c48408080be01a018874101015220199080cc0400037880661d0330100003c007,
  0x680621d040414f01300c48474181052e201])) (.tip (readGen [0x428910e84] 15 145
  [0xe80c48408082be01d01887410100ec002]))) (.tip (readGen [0x448508e84] 8 135
  [0x1040c23a080a202024018474101040404c031210202077c20360e81b008001be02c0184741010304008,
  0x680611d040415c00a00c484741810490058030a21d0604114])))) (.fork (.fork (.fork (.tip (readGen
  [0x448508e84] 15 145 [0x28031211d060408c880661d03301000110002])) (.tip (readGen
  [0x428910e84] 11 139
  [0x5202301887410104200460310e8202074008c0621d040408300e80c43a08080f201d01887410101b4008,
  0x220121080b43a04203000a1007406242040413f01180c43a08082]))) (.tip (readGen [0x108e82] 6 132
  [0xd00c28874181046004c03121020208700980621d04040ff8405a1d02d010002fc004]))) (.fork (.tip
  (readGen [0x448508e84] 10 137
  [0x207409004000d1840661d02d01000340028031211d060408800d00c484080810401a01890810101c800e,
  0x308e8202082807e062423a0c0a20601c018908e8302081c20360e81b008001c6026018474101034a101,
  0x7e062423a0c0a28001c018908e83020a0440332101f8740f0060012e01600c288741810470028])) (.tip
  (readGen [] 7 133 [0x1080f0020011300a00c23a080819801a0188741010308003]))))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 1 125
  [0x26018474101001804c0310e82020024203300800008003])) (.tip (readGen [0x110e82] 9 136
  [0x4c0308e8202096806806242040410200d00c484080810e0230184741010088004]))) (.tip (readGen
  [0x108e82] 12 140
  [0x8204020ab100c8840661d03f0180015620175080ba040003c01180c43a080804c01d018874101009400d,
  0x3a054020008480c8061443a0c0820f100ba3a05d0200075008c0621d04040c9880631d031810001ae201,
  0x26018510e83020a1808c06242040413200d00c43a0808261100a8]))) (.fork (.fork (.tip (readGen
  [0x448508e84] 17 147
  [0x30a21d060415500d00c4847418102d00340308e820205480980624204040948405a1d02d01000118005, 0x58]))
  (.tip (readGen [0x110e82] 12 140
  [0x220198740cc04001448406c1d0360100050c034031211d060405500e80c4847418100f0004]))) (.tip
  (readGen [0x110e82] 9 136
  [0x6808002ba026018474101033e20169080d83a0660300061809806242040408500d00c48474181008c005,
  0x440330e81])))) (.fork (.fork (.fork (.tip (readGen [0x108e82] 9 136
  [0xd00c484080819e02c018874101021c0340310e8202042c4033210168080004601a0189081010088007,
  0x2803121020209680b00621d0404102])) (.tip (readGen [0x110e82] 15 144
  [0x207dc202a0e81500a242040408c3a06c018474101011003a031211d060403b8405e1d02f010000e000a,
  0xd00c43a08082c5080c63a05d02000af80840621d04041518805f420310e81840c0024401e018908e83,
  0x28031211d060416a]))) (.tip (readGen [0x428910e84] 15 145
  [0x3a03121020205100740621d040407c01180c288741810110003]))) (.fork (.fork (.tip (readGen
  [0x428910e84] 8 135
  [0xd00c28874181037c03403121020206e80980621d04040cd00a00c484080818202c0188741010080007,
  0x8406c010009200980621d04040ee])) (.tip (readGen [0x448508e84] 14 143
  [0x31210202047809806242040407b840661d033010001e220169080b4040003e00d00c48474181003c00c,
  0xe0062423a0c0824c01701890810103e802e0308e82020570098062423a0c0814201d0184741010280034,
  0x68062423a0c082bc014018510e83020a580]))) (.tip (readGen [0x448508e84] 9 135
  [0x20448068062423a0c0810b080903a054028908101008c03f030a21d060501400e00c28874181005000a,
  0x99080cc04000e28405a1d0330100033e201b0740d80508e82020618098062423a0c0813c032018510e83,
  0x840661d02d010004b2201]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 9 135
  [0x2140340308e8202019c402a0e81200a11d04040238806c420240e81500c0002801a018874101004800f,
  0x510e82020618098061443a0c0813d100d8840721d03901800224010030a21d060408700d00c28874181,
  0x2096c20360e81500800250026018908e830207100e0062423a0c0819e0140188741010312101b0740d8,
  0x82062423a0c0a25a024018908e83])) (.tip (readGen [0x110e82] 8 134
  [0x4dc0340308e8202095c203040804406201b1080c8040010101600c484080810c01a01847410101f4006,
  0x1a018908101]))) (.tip (readGen [0x448508e84] 16 145
  [0x1300c4847418102a210168740b4051210202048420330e81980a24204040458805a1d02d01000104005,
  0x70030a21d060416b]))) (.fork (.fork (.tip (readGen [0x108e82] 12 138
  [0x28026040002ac202d0080014a24204fa11d04fc03f060103c89081308874110847410800e020000f001d,
  0x1ea101b0740d805121020203bc23a09a006808000d7121027f08e827e08020ab121025910e826908e82,
  0x754402d210150740b406000e600d00c288741810320e81e0061443a0c08115080cc3a066028908101,
  0xa02000424e8184061443a0c0a20e740e8030a21d06041078405d1d02e81448408081e308e829802602,
  0x68740b40510e820208f4202e8e818c0a21d040411a890813f847413f0401109890812088741108474138,
  0x3c00c28874181050e101980624204041328405a1d03901443a0808261080ba3a06302890810104aa101,
  0x20ab9d02fc0c23a080a28f100b43a056028474101051ce81980611d04041453a078018510e83020a21d,
  0x3a066018474101059e101387409c0510e82])) (.tip (readGen [] 16 145
  [0x2846c20320e81700a21d040408d3a0480184741010114058031211d060404101600c4847418100c000d,
  0x30a21d0604156840541d0360100054c028030a21d06040a83a078018474101024210182740bf0510e82,
  0x8406082008b5c402e2101f0740f0060016b840619d03041443a080a2c1080d83a0640288741010580010,
  0x1100bf]))) (.tip (readGen [0x448508e84] 11 139
  [0x840641d038010004bc04c03121020208400680611d040410400d00c48408080f201a01890810101b4008,
  0x41031211d060514201200c48474181050a10182740c1040112f])))) (.fork (.fork (.fork (.tip
  (readGen [0x448508e84] 18 149
  [0x900611d040417301600c48408082e3100d83a06c020007e00e0062423a0c0816c02c01847410102d4006,
  0x410308e82028b980])) (.tip (readGen [0x428910e84] 14 143
  [0x8874181010c041030a21d060503e01200c2887418100f8034030a21d060403a8405a1d0330100003c00a,
  0x2a01000578058031211d060414b8806c42036010004980340310e820207d00680624204040ae01300c2,
  0x8805442]))) (.tip (readGen [0x110e82] 18 148
  [0x847410103f2101207409005121020205b420330e8198080016b0809002000b301300c48474181024800c,
  0xd8740c8060017301300c4847418105c40580310e82020b84202fc08045661017004002b3100843a04202,
  0x1300c43a08082ef080c13a06082008b9c40392101]))) (.fork (.fork (.tip (readGen [0x108e82] 10
  136 [0x5c740ae0508e820208e00740621d04040c601300c48408080eb080c63a05d020003a4202d008001c8007,
  0x4202fc0c43a080a281080a03a0480288741010502201])) (.tip (readGen [0x108e82] 19 150
  [0xc8061443a0c082e801401847410105c8002]))) (.tip (readGen [0x448508e84] 13 141
  [0x2029c4027210168740a806000428407e1d02d010000f620169080b4040003901900c4847418100d401c,
  0x8474181022e10178740bd051210202837420220e81500a242040406e8405a1d027010001b00340312102,
  0x3a07e020007580980624204040e701300c23a080819401a018908e830204f809806242040408e00400c4,
  0x40412501180c23a080823e01a018474101046e10198740cc04000f8880724202d0e81b00c001e5080e4,
  0x8874181052610168740cc040013301600c4847418104c62017e740b50508e8202892c402e0e81300a11d,
  0x6041688806081008b0c40322101b0740d8060016100b80c48474181056c028030a21d060414d01300c2,
  0x34030a21d])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x448508e84] 4 129
  [0x1080cc02000bd00d00c48408081720260184741010130003])) (.tip (readGen [0x108e82] 13 142
  [0x1180c43a08082b602301887410104c403a0310e8202045c40318e818c08000dc02301890810100e4005]))) (.tip
  (readGen [] 10 137
  [0x3301800470028031211d06040e301c00c484741810344028031211d06040d001600c288741810220008,
  0xe0061443a0c08280038018510e830209f0020062423a0c0825d100b48406c1d]))) (.fork (.fork (.tip
  (readGen [0x110e82] 3 128 [0x980611d04040bc00d00c484080809e01a0189081010030003])) (.tip
  (readGen [] 14 143
  [0x3a0c082bd100b4840541d02d0180052c04c0310e82020a500680611d040408f00100c4847418100f8005,
  0xb006144]))) (.tip (readGen [0x428910e84] 13 141
  [0x9601a018908101032a20168740b4040009f8805a4202e8e81740c00117080f03a07802887410101b800c,
  0x400131840609d030414484080a24b080e03a07002890810104940340310e8202073c403321019808001,
  0x1a018510e83020b0c403921018c740de060015b01300c48474181052610168740cc])))) (.fork (.fork (.fork
  (.tip (readGen [0x448508e84] 17 147
  [0x5202601890810102521017e040208d080a03a0480200023420270e8168080006202601890810100b800c,
  0xab080cc3a0660200076007e061443a0c0a1ca01c018510e830207280980611d04040b100700c23a08081,
  0x1f818510e83028aa8070061443a0c082])) (.tip (readGen [0x108e82] 12 140
  [0xae02301890810104a8034030a21d060410700e80c43a0808193080ba3a05d0200035c202a00800154006,
  0x1180c43a08082]))) (.tip (readGen [0x110e82] 18 148 [0x8406c01000acc2036008002d4002])))
  (.fork (.fork (.tip (readGen [0x428910e84] 13 141
  [0x40406e00d00c48408080d5080b43a05a020002f4402a210168740b4060005b00d00c2887418100e400f,
  0x5121020209280680621d04040e78805a1d02d0100027e20175080ae3a0660300045c20270e81080a21d,
  0x348e81980c002b6032018908e83020a4c40362101b00800263080bf3a05f82890810144961017074088,
  0xd00c4847418105a0034030a21d06041618806f42])) (.tip (readGen [0x110e82] 15 144
  [0x2822440348e81840a11d040404401600c4847418100ee10198740cc040003800d00c48474181009c00d,
  0x2e8e8174080014402c018474101024610120740a805121020204600bc062423a0c080f8740c10308e82,
  0x8406c1d0360100057e10150740a8040014c880611d02f81000488058031210202052c2]))) (.tip (readGen
  [0x448508e84] 13 141
  [0x3601448408080dc740d8020006c880661d0330100010a10108740b4040003d00d00c4847418100d400c,
  0x6808001e5080cc3a05a020007580980611d04040ca01300c48474181027c064031211d060408b8406c1d,
  0x4402d0e816808002c2026018908e83020adc402d0e81]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [] 6 131
  [0x1080a802001108406c1d036010003f80340310e820206d00680611d040401d00d00c484741810070005])) (.tip
  (readGen [0x110e82] 11 138
  [0x50062423a0c080f202601847410101d80340308e82020398050062423a0c080da01a0189081010174013,
  0x50740a8040010400d00c23a08081ec026018908e83020740098062423a0c08106026018908e830204080,
  0x28979d02800c23a080825e026018908e8302094c4036210168740cc060011d01600c484741810422101,
  0x7e0a2420405142840501d0280144840808285080a83a05402000a0c20360e81b0080027e740bf0308e82,
  0x4202fce81]))) (.tip (readGen [0x448508e84] 17 147
  [0x8908e83028590070062423a0c0816402601847410102b61017e740bf04010468405c1d02e0100011800a,
  0x3a0c0a2aa038018510e83020aac403321016808001d801e818510e83028728050061443a0c081ca01f81,
  0x8c06144]))) (.fork (.fork (.tip (readGen [0x428910e84] 3 127
  [0x2601890810103540340310e820205c4203300800030003])) (.tip (readGen [0x110e82] 19 150
  [0x1080c102011748406401000ba00500621d0404172840541d03601000390004]))) (.tip (readGen
  [0x428910e84] 7 133
  [0x84741810448058030a21d060410f880781d0360100040210168740b4040006101300c28874181006c005,
  0x1600c4])))) (.fork (.fork (.fork (.tip (readGen [0x448508e84] 14 143
  [0x20934202fce817e080207d100b48405c1d02b018000fa20198740cc040003a01300c48474181003c007,
  0x2c018908e83020af0050061443a0c08296014018908e83])) (.tip (readGen [0x110e82] 10 136
  [0x308e820203a807e062423a0c0a0e801c018908e830203a00b0062423a0c080e0014018874101005401d,
  0x840609d030414484080a111080f83a07c0289081010220028031211d060408200d00c4847418101fc028,
  0x20689d02ec0c23a080a1a1100cc3a046028474101034004c031210202063440272101507409c06000c5,
  0x7a0611d04050e33a048018474101038e20199080903a04203000691d031c0c23a080a1a2740e00308e82,
  0x208e4402d0e81680800233080c33a0618200882c40362101b0080020b080c33a061828908101440ce81,
  0xe00a242040413e880661d033010004e8e81720611d040512e3a05001847410104ba101c8740cc0510e82,
  0x1080c23a0608289081014502101a0740e00512102020a04203c0e81]))) (.tip (readGen [0x108e82] 5
  130 [0x26018510e830208b008c061443a0c081af100b4020002b840631d03181000060004]))) (.fork (.tip
  (readGen [0x108e82] 12 140
  [0x50c04c0310e8202098008c06242040407a880544202d0e81680c000ab100cc8405d1d031818000f0005,
  0xd00c28874181])) (.tip (readGen [0x448508e84] 13 141
  [0x8908101014e20150740a804000428406c1d024010000f620169080b4040003901600c4847418100d4018,
  0x27c022031211d060408b8405d9d02f414484080a0dd080b00312102020374202d0e813808000d801a01,
  0x36210168740cc06000f2840721d03f010003ac05803121020207380980611d04040ca00d00c48474181,
  0x4ce2017e740b40508e8202892c40220e81500a11d040412500d00c23a0808237080cc3a066020007c44,
  0xd1100f08406c02000b0802c062423a0c082b60260189081010538034030a21d06041498405a1d0330100,
  0x68061443a0c082]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x108e82]
  1 124 [0x210198040009a01a0188741010028034031210202003c202d00800018004])) (.tip (readGen
  [0x110e82] 11 138
  [0x3181000474046031211d06041088805d1d02e81000418034031211d060407900d00c4847418101b4009,
  0x1080f03a078028908101050a101447409604001413a06101847410144bce81a00611d040412f880631d]))) (.tip
  (readGen [0x428910e84] 10 137
  [0x34030a21d060412e01900c484741810472201b0740d80400103880664202d01000220004]))) (.fork (.fork
  (.tip (readGen [0x108e82] 17 148
  [0x340310e82020ac00200611d040415500d00c43a080816801a0189081010118004])) (.tip (readGen [] 13
  141 [0x8805f9d02fc1423a080a0dd100ac3a05602847410101b8028031211d060404201600c2887418100d4010,
  0x70740b80510e8202092808c0611d040410c01300c23a08081ce02c018474101023802e030a21d060408b,
  0x60014d8404e1d027010005240340310e82020a30038061443a0c08263080bf3a05f8288741014496101,
  0xe0062423a0c082c2002018510e83020adc4033210150740cc]))) (.tip (readGen [0x110e82] 11 138
  [0x31211d060408301300c4847418101e404c0308e820203980b0062423a0c080da01a018908101016800c,
  0x3a06c02000a08068062423a0c08252026018908e83020840068062423a0c081d0026018908101031c028,
  0x420304e81820a2420405142840701d0380144840808285080d8])))) (.fork (.fork (.fork (.tip
  (readGen [0x428910e84] 13 141
  [0x3a05f81887410141ba10150740880510e820203700b0061443a0c080d9100d8840661d0330180016c014,
  0x8874101039e20168740b404000cb00d00c4840808195100cc3a066020004fc4039210174740ea060008b,
  0x4c4e817e062420405125840541d02e014484080824b080cc3a06602000900050061443a0c081d602601,
  0x3a05f82008adc402e210174740a6060015b00100c484741810524034030a21d0604133880481d0240100,
  0x2c018908e83020b40098061443a0c082c3100bf])) (.tip (readGen [0x110e82] 14 144
  [0xe80c23a080807c023018908101003c002]))) (.tip (readGen [0x428910e84] 16 145
  [0x8405a1d02d010002a210198740cc0510e82020484202d0e81680a21d040404501300c288741810104005,
  0x10031211d060416b]))) (.fork (.fork (.tip (readGen [0x428910e84] 10 135
  [0x2038420318e818c08000cf100c6840630200033420318e818c0a21d040405600a00c484741810054019,
  0x56211d056005808000888405a1d02d01443a0808105080ae3a05702887410101d21018c740c60510e82,
  0x8510e83020689d02fc0c288741814340e8170061443a0c081a1080ba3a05d0289081010316242056221d,
  0x74061443a0c081e8740a8030a21d06040e38405d1d02e81448408081a4740c1030a21d06050d13a07001,
  0x89081010466101e0740f0051210202082c4840ac443a0ac423a0ac00b0100020601d018510e830207a80,
  0x58006008001403a05f818510e83028971d02e00c2887418104b8e81e0062423a0c08239080b43a05a02,
  0x89081418874141847414101042004502242058221d058211d])) (.tip (readGen [] 12 139
  [0x8805e1d02f01423a08080ab100bf0308e820281e4402e0e81380a11d040403c00d00c288741810098010,
  0x880481d02401423a0808213080f03a078028874101041c0340308e82020734402f8e817c0a11d0405055,
  0x3300800516101e0740f00510e82020a18068061443a0c0826001a018510e830208f00740611d040410a,
  0x8c0621d040416600a00c28874181055e20199080843a05403000a3c2]))) (.tip (readGen [] 18 149
  [0x2601887410105cc001]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 11 137
  [0xd00c28874181031e20198740cc0508e820203c8068062423a0c080ed100a83a05402847410101b4008,
  0x1d02fc0c288741814508e8140061443a0c08284740a80310e820208ec402d0e81680a11d0404108])) (.tip
  (readGen [0x110e82] 5 130 [0x8805a1d02d0100045c034031211d06040be01600c4847418100ac003])))
  (.tip (readGen [0x108e82] 20 152 [0x1a01847410105e0001]))) (.fork (.fork (.tip
  (readGen [0x108e82] 13 142 [0x34030a21d06041258405d1d02e810001b8002])) (.tip
  (readGen [] 18 149 []))) (.tip (readGen [0x110e82] 4 128
  [0x33008004562018c740c604000d63a05a01847410102f610168740b4040004c01180c48474181005c005, 0x44]))))
  (.fork (.fork (.fork (.tip (readGen [0x428910e84] 14 143
  [0x310e820203d8020061443a0c0807d100cc84066020001b80980624204040368805a4202d0100003c00c,
  0x7e040224d100ac840481d0270180049804c0310e820207d00b00624204040ae8805a4202d01000284034,
  0x88078420330e81c80c002bc0260188741010542201])) (.tip (readGen [] 14 141
  [0x281f1d02a00c4847418100f8e817e062423a0c0a074740a0031211d060403a00d00c4847418100a0019,
  0x8474101023e201b0740a80508e820203d9d03600c48474181010c070031211d060403f3a05e818908e83,
  0xa8740d40510e820205700e0061443a0c0815401f018510e83028520060061443a0c08149100a83a06c02,
  0x2400c288741810498e81820611d04050fa880721d03501423a08081f5080c13a06082887410142ba101,
  0x3a0540284741010542201b0740a80508e82020a7c203c0e81e00a21d040414a3a05d018510e83028931d,
  0x8805a420330100058e101b00621d040415a3a05f81008a94202a0e817008002a5100d8]))) (.tip (readGen
  [0x110e82] 19 150 [0x1080bf02011748405c01000ba00b00621d04041728406c1d02a01000390004]))) (.fork
  (.fork (.tip (readGen [0x448508e84] 11 137
  [0x2063c20318e818c0a24204040798805d1d02e810001da1016804000e70809c3a04e02890810101b400b,
  0x4be10174740c6051210202094c402d0e81680a11d040411d8405d1d02e814484080821001d018908e83,
  0x1d02400c484741810508e81200611d0404141847416401f0100])) (.tip (readGen [] 18 147
  [0x880611d02f810005dc001]))) (.tip (readGen [0x448508e84] 11 137
  [0x39c20240e81200a242040406d00d00c484741810174034031211d060405a8405a1d0330100015c016,
  0x8408081d1080f03a06c028908101020e101b00624204040818405a1d03301448408080f3080cc3a06602,
  0x3a0660289081010420e81e00611d04041048805a1d02d010003da101820624204050e8840641d0360144,
  0x3a0a400f0080025f080c1031210202894c20350e81980a2420404129880661d03301423a080823b080e4,
  0x84741814508e8140062423a0c08284740900308e82020a09d02400c23a080827f08e82880208200897c2,
  0x1d02fc0c4])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x448508e84] 3 127
  [0x5e00680624204040b801300c48474181013e20168040001c026018908e83020064203300800024007,
  0x1300c23a08081ab080b43a05a02])) (.tip (readGen [0x448508e84] 15 143
  [0x44221d05c0100011210120740f005121020201dc4032210190080005f080c83a05c028908101009c00e,
  0x209380b0062423a0c0814b080b83a064020004bc402a2101500800123080a83a06c02890810101f2242,
  0xdf080be0312102028b54202c00c48408082d4038018510e83020aa1d03040c23a080a24e740c80308e82,
  0x90062423a0c082]))) (.tip (readGen [0x110e82] 17 148 [0x140188741010554001]))) (.fork
  (.fork (.tip (readGen [0x108e82] 2 126
  [0x4202d008002dc04c0310e820202c809806242040404e00d00c43a08080940260189081010034005])) (.tip
  (readGen [] 14 143
  [0x8510e830209300680611d040408f01900c48474181010c028031211d060403e00d00c4847418100e8006,
  0x1300c43a080829400801]))) (.tip (readGen [0x108e82] 9 136
  [0x4c03121020206780980621d04040858805a420330100008c003])))) (.fork (.fork (.fork (.tip
  (readGen [0x108e82] 17 146
  [0x887410102d220169080fc04000943a0480189081010118e81500624204040318405a1d033010000b8009,
  0x50740a80510e82020ac1d02f40c23a080a2aa740c40308e82028729d03800c23a08081cb080843a06602, 0x2101]))
  (.tip (readGen [0x448508e84] 10 137
  [0x8c740ba040012e01480c28874181047004c0308e8202082c20270e813808001a001d01890810101d0006,
  0x1c00c484741810502101]))) (.tip (readGen [0x110e82] 18 148
  [0x390e81c80a11d04040fc8405f010085ac202c008002d6101b0740d804000b300d00c484741810248009,
  0x1080c13a06082008b9c20320e819008002e7080be02011598405801000acc4]))) (.fork (.fork (.tip
  (readGen [0x108e82] 12 140 [0xd00c28874181051220168740b40400055840631d031810000f0003]))
  (.tip (readGen [0x428910e84] 16 145
  [0x404090840661d03301443a080808a032018510e830202080c8061443a0c0806001a01887410100b400f,
  0x2d2101680800159100bf02010a88804a42027010002a21017e740bf0510e82028484202e0e81700a21d,
  0x8908e83028b58040062423a0c082d6032018908e83020b20098062423a0c082a7100b43a05a020005844,
  0x1300c48408082dc01e01]))) (.tip (readGen [0x108e82] 8 134
  [0x8874101027404c0310e820204200680611d040403488072420330e81e00c00042038018474101004c00b,
  0x887410104de20120740a804000ef880664202d010003b803403121020206744033210198080019a02c01,
  0xb0061443a0c082b801401]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x108e82] 7 132
  [0x260189081010380e81200400198026018874101028e20168740cc040001f840661d03301000078005])) (.tip
  (readGen [0x110e82] 12 140
  [0x1180c48408082af080cc3a06602000a200740611d040407700a00c484741810154004]))) (.tip (readGen
  [0x428910e84] 9 135
  [0x2037c20360e81e00a21d040402300d00c288741810088041031211d060501401200c484741810050014,
  0x4f0050062423a0c08113100f0840481d03c0180021e20150040010a01401887410101c40340310e82,
  0x68061443a0c081c401a018510e830206780b00624204040c4840541d02a0144840808187080b43a05a02,
  0x3121020209c8050061443a0c0825a02c018908e8302094440308e81840802205100d03a068020008100,
  0x11009c840661d024018004f4034]))) (.fork (.fork (.tip (readGen [0x428910e84] 12 139
  [0xab080b83a05c02887410101540460310e82020294202a0e81680a21d040403c8805d1d02e8100009800e,
  0x8405d020008d008c061443a0c081f201a0188741010398034030a21d06040778405f9d02fc1443a080a0,
  0x8474181051e10198740cc0512102020a2420304e81820a24204051438406a1d0350144840808287100c6,
  0x220168740b4040015700d00c4])) (.tip (readGen [0x110e82] 10 138
  [0x500611d040412e00d00c43a080823802c0184741010344003]))) (.tip (readGen [0x110e82] 9 136
  [0x360e81b0080018602601887410102240280312102020428050062423a0c08046014018874101005000a,
  0x840661d033018005740580308e82020960068062423a0c081e002c01847410103880280308e8202067c4,
  0x1100a8])))) (.fork (.fork (.fork (.tip (readGen [0x448508e84] 14 143
  [0xa00c48474181049a20198740cc04000438805a4202d010000f8003])) (.tip (readGen [0x428910e84] 10
  137 [0x880481d0240100040c04c03121020206900680621d040408200d00c43a08080e801a01887410101c8009,
  0x22017e740bf0401140880504202a0e81100c00281100d88406c1d03c018004f804c031211d060411c]))) (.tip
  (readGen [0x448508e84] 5 131 [0x1300c23a080822c01a01890810100ac002]))) (.fork (.tip
  (readGen [0x448508e84] 9 135
  [0x2a0144840808046740bf0201022840421d02b0100008803f030a21d060501400e00c288741810050017,
  0x84741810214e817e04020fd100b4840421d02e018001f8028031210202038806806242040406f840481d,
  0x33c0580308e8202062440360e81b00a11d04040c301300c484741810278028030a21d060408900d00c4,
  0x1600c2887418104a0010031211d060410288066420330100038a1017e740bf04010cf8405c1d02e0100,
  0x64031211d060413d00d00c23a0808273080bf3a05f8200896c4024210110740b8060012d])) (.tip (readGen
  [] 8 135 [0x1080d8020011401300c23a080819a01a0188741010304003])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x110e82] 1 124
  [0x2101980400090026018908101002804c0308e8202003c202d00800010004])) (.tip (readGen
  [0x428910e84] 11 139
  [0x8804e1d021010005080460310e8202084007406242040410400e80c43a08080f201d01887410101b4005]))) (.tip
  (readGen [0x108e82] 12 140
  [0x15100c6840630200035c4036210198740cc060005588063420330e81740c0007801d018874101009800c,
  0x312102020954402d210198740a806001098805d4202e810003a803a0312102020748068061443a0c081,
  0x340310e82020ab8050061443a0c0828602601887410104c003a]))) (.fork (.fork (.tip (readGen
  [0x448508e84] 15 145 [0x1600c48408082d401a018474101049c002])) (.tip (readGen [0x110e82]
  13 142 [0x220168740b4040012500e80c4847418101b8002]))) (.tip (readGen [0x110e82] 10 138
  [0x340308e820209700b006242040410301300c23a08081a20260189081010220004])))) (.fork (.fork (.fork
  (.tip (readGen [0x108e82] 10 138
  [0x3403121020209700b00621d040410301300c48408081a20260188741010220004])) (.tip (readGen
  [0x428910e84] 8 135
  [0x1300c48408082b9100cc8405a0200092005006242040410100d00c43a08081de02c0188741010084005]))) (.tip
  (readGen [0x428910e84] 8 133
  [0x887418101f4064031211d06040343a06c018874101008403e031211d060501300c00c48474181004c00f,
  0x4040cd8805a4202d0100027610182040210d100f0840641d0360180021a10168740cc040008400a00c2,
  0x68061443a0c08257080c1031210202880c203e0e81500a242040410101300c28874181033a101500621d,
  0x1100b48405a020009b80]))) (.fork (.fork (.tip (readGen [0x428910e84] 12 139
  [0xab080cc3a066028874101015403a0310e82020294202e8e812c0a21d040403c8805d1d02e81000094011,
  0x51210202045420330e81b00a21d040406b8805d4202e810001a40460312102020321d030c0c43a080a0,
  0x330e81780a21d04041093a054018908101041e10168740a80510e82020754402d00800326101087409c,
  0x840661d0390144840808286023018510e83020994402e8e81740800234740be0310e8202884c2])) (.tip
  (readGen [] 15 143
  [0x8405a1d02d01443a080824e028018510e83020530070062423a0c08081100d83a05402847410100ec006,
  0x2201b0740d80508e82020b54402e2101a0740a80600154]))) (.tip (readGen [0x448508e84] 11 139
  [0x8405a1d033010004bc04c03121020209480980611d040410401300c48408081d0026018908101020c007,
  0x14018908e83020a100680611d040413f]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 9 135
  [0x4202a008004a004c0310e820206200980611d0404071880661d03301000050004])) (.tip (readGen []
  8 135 [0x680621d040410100e80c23a080819a01d0184741010084003]))) (.tip (readGen [0x108e82]
  17 146 [0x510e820205a4402d2101b0740e406000948404e1d02d014484080808d080b43a05a02890810100c4008,
  0x88741010560e817a0611d0405155880609d030c1423a080a1cb100c83a06c028474101039610150740a8,
  0x1080a83a05402]))) (.fork (.fork (.tip (readGen [0x108e82] 14 142
  [0x5121020281f420320e81f00a242040403e840541d02a0144840808075080d83a06c028874101003c019,
  0x4b420360080023e10198740b4040007b840511d028814484080808601a01890810100fe10182740c1,
  0x240e81500a24204040d400e80c2887418102b80580310e82020520074061443a0c08141080b43a05a02,
  0x52c0340308e820209a1d02fc0c43a080a24d080a83a050028874101049a20175080b43a063030007d42,
  0x308e82020a9420330e81c808002a1080cc3a05a02000a79d03040c23a080a297100d83a070028474101,
  0x1a018510e83020b4c20210e81980a21d040415e01180c28874181056804c])) (.tip (readGen [] 17 147
  [0x20ac4402fa1018208022ab100b0840701d02401800554034030a21d06040b400d00c484741810118005,
  0x1a018510e83]))) (.tip (readGen [0x110e82] 12 140
  [0x740611d040407a00d00c23a08080ee008018908e830202a80a4062423a0c0807801d0189081010098009,
  0x220151080b43a06603000a2420330e8198080028601d01847410104a803a0308e820207480])))) (.fork (.fork
  (.fork (.tip (readGen [0x108e82] 10 136
  [0x84080825d100a83a06c028474101047003403121020207a80980621d0404066880664203301000158005,
  0x840721d0270144])) (.tip (readGen [0x448508e84] 14 143
  [0x28010000fa10182740c1040103a840641d032010000e8058031211d060403700a00c48474181003c010,
  0xe00c001a801a018908101023e101b0740d804000788805a1d02d0100010e1017e740bf040103e840501d,
  0x20af006806242040414f00400c28874181052c0100308e82020a500980611d04041218805a4203f0e81,
  0x1600c23a08082d203e018908e83]))) (.tip (readGen [0x110e82] 19 150
  [0xec02401887410105da1017e04022e9080943a07202000ba00c80621d0404172840721d02701000390006,
  0x1040c43a080a2]))) (.fork (.fork (.tip (readGen [0x448508e84] 12 139
  [0x8405d1d031810004aa2018c740c60400077840609d030414484080a0ab080c83a0640289081010154008,
  0x1d018908e83020abc402d0e81680a11d04041443a05f818474101450ce81400611d0404143])) (.tip
  (readGen [0x110e82] 19 150 [0x8805a1d033010005d0001]))) (.tip (readGen
  [0x448508e84] 10 135
  [0x203a4202d0e81980a24204040728405401890810101c0034031211d060406701c00c28874181005401d,
  0x31211d06040888406c1d0360144840808105100d884054020003ac203040c484080a0e9080c80312102,
  0xa308e82840210200868423a0a800a008001a1100cc3a0660284741010314e817e062423a0c0a110740a0,
  0x880661d03301423a08081a5121027f10e827f08e827e01f8400868c484090443a090423a090004010001,
  0x8908e83028819d02800c48474181040e20199080b404000f5880661d033010003d211d05c007004000e3,
  0x3a0c08239100d83a06c02847410104662017e740bf0508e8202882c40280e81400a11d04041053a05f81,
  0x3a0a0c23a0a08082100225d121029110e829108e829002404000971d02fc0c288741814470e814006144,
  0x3a05d018908e83028a044840a0c4])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x428910e84] 3 127 [0x8405a0100027c202d0e81680800097080b4020000c01300c288741810024004])) (.tip
  (readGen [0x448508e84] 14 141
  [0x5c006006000438908141010410040fa242058221d05c211d05c0060080003e8805a1d02d010000a0010,
  0x2055007e062423a0c0a148010018908e8302052420360e81b00a242040408f0104080410e242044211d,
  0x31211d0604126840661d0330100043610168740b405121020207d1d02a00c23a080815c038018908e83,
  0x28030a21d060416300400c288741810548e8188062423a0c0a24c740e0]))) (.tip (readGen
  [0x428910e84] 14 143 [0x840541d02a0100049804c030a21d060404300d00c2887418100f8003]))) (.fork
  (.fork (.tip (readGen [0x428910e84] 4 129
  [0x1a01887410102e4e819804000a00260189081010130003])) (.tip (readGen [] 15 145
  [0x1a0188741010530070030a21d060408c00a00c484741810110003]))) (.tip (readGen [0x428910e84] 14
  143 [0x8908101017004c030a21d060404301c00c2887418100f8028030a21d060403a8405a1d0330100003c00c,
  0x840720200093005c0621d04040fa00d00c28874181035002e031210202057420330e8198080014202301,
  0x11009c8404e02000af0098062423a0c08297100e4])))) (.fork (.fork (.fork (.tip (readGen
  [0x108e82] 6 132 [0x34030a21d06041188405a1d02d010002fc002])) (.tip (readGen [0x448508e84]
  9 135 [0x31210202038809806242040406f840609d0304100408a101a8740d4040002201600c288741810050011,
  0x3a064020006780500611d04040c401c00c288741810224028031211d06040878407e1d03f010001f8058,
  0x44b6201e1080e83a0640300096c20330e81680800258014018510e8302094420304e8182080219f080c8,
  0x14018908e830209e80980611d0404139840611d0304100]))) (.tip (readGen [0x110e82] 16 144
  [0x3a0a80060080011a740bd031211d06050458806c1d03601423a0808083100b43a04e02847410100c000f,
  0x8406c010005380680621d040409b01600c48474181024ce81e0062423a0c0812108e828401f0200846c2,
  0x80116089081488874138847414800e0200058210150740a80512102020ab4202a0e81500a24204040a8,
  0x4202f80c43a080a2d7080983a05402887410105ae242050621d04fe11d050403f]))) (.fork (.fork (.tip
  (readGen [0x108e82] 13 142
  [0xd00c43a0808196029018874101022e20199080e4040006e00d00c48408080d801a01890810100e4008,
  0x5c0621d040415b01040c288741814494048030a21d0604125])) (.tip (readGen [] 17 147
  [0x8406c1d02a01000554001]))) (.tip (readGen [0x448508e84] 14 143
  [0x847410101721018c740c60400043840421d021010000fa10198740cc040003a01300c4847418100dc00b,
  0x3a0c0829600e018908e83020934402d21019808001a801a018908e8302050c402d21019808000f001d01,
  0x32018908e83020af006806144]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x448508e84] 8
  135 [0x8405a1d02d0180037c0340308e820206e80500611d04040db01300c484080819a0140184741010304007,
  0x10030a21d060411401300c48408081dd100a8])) (.tip (readGen [0x110e82] 14 142
  [0x3a07001847410100ea10198740cc05121020201bc202d0e8198080006d080a83a054028908101003c01d,
  0x31211d060405488054018474101010ce817e0611d040503e3a05c01847410100f8e81820611d040503a,
  0x2d0144840808143080cc02000a001300c48474181025a20168740cc0508e820203c420360080017c034,
  0x40412601480c4847418103e8e81820611d04050d43a06401847410103521018c740c604000ae8405a1d,
  0x510e82020a5c202a0e8150080029402601887410104d210184740c2051210202893420370e81b80a242,
  0x360e81b00a242040415e8805d1d02e81000568028031211d060415000d00c48474181053e1013874084,
  0x840661d033010005a403a0310e82020b1c2]))) (.tip (readGen [] 17 145
  [0x3a078018510e830205a4402a0e81500a11d04040943a078018908e83020231d03600c4847418100c4008,
  0x3c00c28874181056211d050c0430401155890813e847413e00f0180439624204c211d04c002006000e5, 0x1d])))
  (.fork (.fork (.tip (readGen [0x428910e84] 14 143
  [0x3a0660200050808c06242040405c00d00c2887418100fa10168740b404000378805a1d0330100003c00a,
  0x8405a02000af0068062423a0c08297100cc84066020009300740621d04040fa00e80c484080815d080cc,
  0x1100b4])) (.tip (readGen [0x428910e84] 14 143
  [0xb0740a8040015e880544202a0100049804c0310e820207d00980624204040ae00d00c2887418100f8005,
  0x2201]))) (.tip (readGen [0x110e82] 9 136
  [0x680611d04040e2880661d0270100030c03403121020204f009806242040408501600c48474181008c007,
  0x1a01890810104e00340308e820209600])))) (.fork (.fork (.fork (.tip (readGen [0x108e82] 16
  146 [0x1600c288741810580001])) (.tip (readGen [0x110e82] 11 138
  [0x31211d060407901300c23a08080e6020818908e830283680d8062423a0c080da01a0189081010168018,
  0x8908e830207400980624204040c700400c48474181020c034031211d060408101040c4847418141e4060,
  0x50080023a01f818908e83028840070062423a0c08211080c13a06082008824203e0e81c0080020801401,
  0x9fc402d0e81680800278740b60308e82028979d02800c23a080825e014018908e8302094c402a0e81,
  0x84740c30512102028a14203a0e81b00a24204041428406c1d03601000504e817e040227f080903a05c02, 0x2101])))
  (.tip (readGen [0x448508e84] 6 131
  [0x205fc40332101b0740cc06000ba00d00c48474181018220198740cc040001c00a00c288741810068009,
  0x30a21d06041108405a1d03301000438034031211d06040ff00a00c2887418103fa10120740a80512102, 0x58])))
  (.fork (.tip (readGen [0x108e82] 15 144
  [0x4a023018510e830205100980624204040918405a1d02d01443a0808119080c63a063028908101011000b,
  0xc401d018510e83020af80980611d040415400a00c288741810530058030a21d060412701300c43a08081,
  0x44027210150740cc060016a01300c23a08082])) (.tip (readGen [0x108e82] 16 146
  [0x5580580310e82020544202a0e81500800121080f0020004500a00c484080808202601890810100c0008,
  0x840611d040516b01a00c23a08082d6014018874101]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x448508e84] 2 125
  [0x2d014484080816f080cc020004e00d00c48474181012a20199080cc3a0660300006c203300800020005,
  0x8405a1d])) (.tip (readGen [0x110e82] 13 142
  [0x7e040224b100cc840421d02e0180049403a0312102020458050062423a0c080dc02301847410100e4007,
  0x1180c48408082b602301890810104c4e81]))) (.tip (readGen [0x428910e84] 10 137
  [0x68740d8060014001300c484741810470034031210202082808c061443a0c081a002301887410101d0005,
  0x440332101]))) (.fork (.fork (.tip (readGen [] 1 125
  [0x1a01847410101340340310e82020244202d00800008003])) (.tip (readGen [] 13 141
  [0x4202d0080053403a0310e82020a4008c0611d040408e01180c28874181022c004]))) (.tip (readGen
  [0x428910e84] 12 139
  [0x980800260026018874101039a20175080c604000c901180c4840808191080d23a06902887410100f0008,
  0x22018c740c6040015701300c48474181051e10168740b40512102020a1c202d0e81])))) (.fork (.fork (.fork
  (.tip (readGen [0x108e82] 16 146
  [0x8474101054ce818204021211009c840721d03201800240064030a21d060408d8406c1d03601000114008,
  0x700c23a08082c8021018510e83028b000a0061443a0c082c002601])) (.tip (readGen [0x110e82] 16 146
  [0xb00621d040416b8406c1d02a01000234002]))) (.tip (readGen [0x110e82] 17 146 [])))
  (.fork (.fork (.tip (readGen [0x428910e84] 11 137
  [0x1b40340312102020344402a210168740b4060005d880544202d0e81680c000b4026018874101014400f,
  0x98740cc0510e8202040c20390e81c80a21d04040798405f9d02fc1443a080a0db080ac3a04a028874101,
  0x5121020208ec202d0e81680a21d0404108840661d03301443a08081d1080cc3a066028874101020e101,
  0x7b08e827a01e84008a14484088443a088423a08800201000285080cc3a06602887410104a6101e0740d8,
  0x1121027b10e82])) (.tip (readGen [] 13 141
  [0x8874181016c034031211d060404200700c4847418100f404c031211d060403901300c2887418100d401a,
  0x6040cb00a00c28874181027c016030a21d060408b3a06c01847410101b8028031211d060406c00a00c2,
  0x60412000e80c23a0808218026018908e830207900b0062423a0c081d601a018474101039c058030a21d,
  0x51804c031211d060413301900c2887418104c61017e0621d0405125840500188741010494034030a21d,
  0x456c054030a21d060415b880661d03301000536101f8740e4040014900a00c43a0808290026018874101,
  0x4402d210150740b4060016801040c28874181]))) (.tip (readGen [0x108e82] 14 142
  [0x3a066020003dc20318e818c0a24204040438406c1d024014484080807d080b43a05a02890810100e800a,
  0x3a0c08295080a83a054028874101049a201a5080d204000fa01480c2887418102b8e8150040011f080b4,
  0x2201b0740a80508e82020a5809806144]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x108e82] 5 130
  [0x310e820206c4402a2101b0740a806000be01300c4840808177080a8020002b840661d02d01000060006,
  0x1300c28874181045c04c])) (.tip (readGen [0x110e82] 6 132
  [0x8405a1d02d010004600340308e820208700680624204040ff00d00c4847418102fc004]))) (.tip (readGen
  [0x448508e84] 16 145
  [0x8310084840661d03201800106201990809c3a0480300018009806242040402d880661d02d010000a4016,
  0x3100c23a080a11a740e00308e8202046c203040c484080a08b080c83a06c0289081010114e818204020,
  0x6002c018908e83020544202d0e81680800133080c13a060828908101424210184740c20512102020481d,
  0x70061443a0c082c9100be0308e82028b04402c00c23a08082c001a018510e83020a98098062423a0c081,
  0xd00c23a08082dc023818510e83028b58090061443a0c082d601f818510e83028b200]))) (.fork (.fork (.tip
  (readGen [0x448508e84] 12 139
  [0x840521d02f01448408080ab080ba3a06f02890810100f004c031211d060402600e80c48474181009401a,
  0x8805a420378e81a40c000ef0808a3a04b02890810101ac03a0308e82020324202f8e817c0a2420405055,
  0x890810103a8e816804001d201d018474101032220182740c10508e8202845440380e81c00a11d040408a,
  0x820a11d04051078806a1d03501423a080820f100ba3a05d020007cc202e8e817408001ef080ea3a06f02,
  0x990068062423a0c08261080de3a0630200095008c062423a0c08234740d8031210202084c40304e81,
  0x31211d06041578806c1d02401423a0808289100bf0308e82028a1c402b0e81680a11d04041438406601, 0x4c]))
  (.tip (readGen [0x428910e84] 13 141
  [0x40412500d00c43a08081cf100b484066020004fc402e8e81740800117080cc3a06602887410101b8008,
  0x1100de3a06f02000ad8098062423a0c08293100cc3a0660200098c20360e81b00a242]))) (.tip (readGen
  [0x110e82] 6 132 [0x8405a1d0330100046003403121020206c80b0062423a0c0817e02601847410102e8004]))))
  (.fork (.fork (.fork (.tip (readGen [0x428910e84] 15 145
  [0x220199080b43a054030004600680621d040407c00f00c4840808070022018874101009c004])) (.tip
  (readGen [0x428910e84] 9 135
  [0x40407100d00c43a08080df080d83a078028874101008c04c030a21d060402200a00c484741810050014,
  0xd00c48474181022620151080903a06c0300043c40330e8198080010a026018510e830203f00500621d,
  0x3e01000408034030a21d06040e201600c4840808189080a83a054028908101030e20168740b4040009e,
  0x4041398805a42033010004e0070030a21d060412d01600c4847418104a220182740c10401102880641d,
  0x11009c3a042020009e806806242]))) (.tip (readGen [0x108e82] 3 128
  [0x680624204040bc01300c43a080809e0260188741010030003]))) (.fork (.fork (.tip (readGen
  [0x448508e84] 13 141
  [0x40412500d00c48408081ce023018908e8302045c203f0e81980a242040406e8405a1d02d010000f400a,
  0x8474181056c04c030a21d060414901300c4847418104c620182740c10508e8202892c40320e81900a11d,
  0x210168740cc040016101780c4])) (.tip (readGen [] 19 149
  [0xe81820621d04051743a06401887410105d0002]))) (.tip (readGen [0x448508e84] 13 141
  [0x512102020374202d0e816808000d802601847410101a804c031211d060405e01300c48474181016c010,
  0x7c1d02a008003ac0340308e820206500bc062423a0c08117080c23a06102890810141ba101a0740d0,
  0x30a21d060414900700c4847418104c4e81940611d0405125880481d03801423a080824b100b48406602,
  0x4c030a21d060416800880c48474181056c028])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x428910e84] 15 145 [0x210150740a8040008c01300c288741810110002])) (.tip
  (readGen [0x448508e84] 8 135
  [0x1300c484741810490028030a21d06041148805a1d02d0100037c003]))) (.tip (readGen [0x108e82] 15
  144 [0x1300c43a080814a0260189081010244002]))) (.fork (.fork (.tip (readGen [0x428910e84]
  4 129 [0x1300c484080822a026018510e830205ec202d0e816808000a001a01887410100a8004])) (.tip
  (readGen [0x108e82] 15 144
  [0x7808001f601a0188741010294034031210202048c402d210168740a8060003b00f00c2887418100e000b,
  0x40416200b80c28874181057c0420308e82020a880b0061443a0c08298021018510e83020914202f0e81,
  0x1080a83a05402000b500680611d]))) (.tip (readGen [0x448508e84] 10 137
  [0x880661d033010004b801c030a21d060411c00a00c48474181040c003])))) (.fork (.fork (.fork (.tip
  (readGen [0x448508e84] 16 145
  [0x51210202022c40212101080800083080cc3a05a0200018009806242040402d840661d02d010000a400d,
  0xa00c48474181055807c031211d06040a800d00c23a080814f080843a0420289081010242101f8740cc,
  0x42030a21d060516b01a00c2887418105ae20182740bf0508e82028b0440320e81700a11d0404160])) (.tip
  (readGen [0x448508e84] 12 141 [0x1300c23a080828601a0189081010154002]))) (.tip
  (readGen [0x110e82] 16 146
  [0x71080c8040016000a00c48408082ad080c13a05f8200846c20320e8170080011a02601847410100c0008,
  0x410310e82028b580900621d040416b8805fc203041004582201]))) (.fork (.fork (.tip (readGen
  [0x108e82] 10 136
  [0xeb100f08406c1d036018001d2201c8740e404000728805a4202a0e81680c000e002c018474101005401d,
  0x405088840501d02801443a0808111100f0840661d03f0180020a10198740cc040007f00a00c48408080,
  0x512102028684203d0e81e80a24204040d001300c43a080818c02c018510e8302062c202fce817e0a21d,
  0x8908101438e101c0740e00512102020718098061443a0c081a5080bd3a05e828908101434610184740c2,
  0x3a0c0a20a010018510e8302082c202f8e81860a21d0405103840581d03c01443a0808207080c13a06082,
  0x51210202897420340e81a00a242040412e8804e1d02701423a0808238026018510e830208c807e06144,
  0x3180c43a080a280740bd0310e820289f420240e81200a21d040413e00d00c2887418104ea10184740c2, 0x1d]))
  (.tip (readGen [0x428910e84] 16 145
  [0x1b080c83a05c028908101023610108740b40510e820202280f8061443a0c0808201a01887410100b400c,
  0x4000b0880421d021010002a004c031210202053c203f0e81f80a21d0404090840609d02fc14484080a1,
  0xf80c4847418145ac018031211d060416b8806c1d0360100055a20169080cc]))) (.tip (readGen
  [0x108e82] 9 136
  [0x1c00c43a0808205100b484066020007800e00621d040408700a00c43a080810a02c0184741010050005])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [0x108e82] 8 134
  [0x3840340310e820204e80680621d040408401300c48408080fa740a80200021880664202d0100008000b,
  0x20ae00980621d040413701300c4840808256014018510e8302080c40330e819808001de01a018908101,
  0x1a018510e83])) (.tip (readGen [0x110e82] 14 142
  [0x3a06c0289081010498058031211d06040fa880781d03c01423a0808087100cc3a06602847410100f8006,
  0x680621d040416301600c43a08082a5080d8]))) (.tip (readGen [0x428910e84] 14 143
  [0x8c0624204040a001300c43a080811e01a01887410101ec034030a21d060403e880661d0330100003c009,
  0x26018908e83020a5c4027210138080024c02901887410103e805203121020205700]))) (.fork (.fork (.tip
  (readGen [0x110e82] 15 144
  [0x203e4402e8e81a40a11d040404400d00c4847418100ee10188740bc040003800e00c48474181009c00f,
  0xf7080b402000a201100c4847418102621017e06242040508c840561d0210144840808118026018908e83,
  0xd401a018874101058a101b0740d8040014c00f80c43a080826d080c23a06102000910078062423a0c081,
  0x50062423a0c082])) (.tip (readGen [0x110e82] 16 146 [0x1100d8840481d02a01800580001])))
  (.tip (readGen [0x448508e84] 9 137
  [0x980611d040415d00d00c48408081e0014018474101030c003])))) (.fork (.fork (.fork (.tip
  (readGen [0x448508e84] 15 143
  [0x50030a21d060415400e00c48474181029a10168740b40400091880621d03101000100004])) (.tip
  (readGen [0x110e82] 12 140
  [0x84741810424046031211d06040ea880661d0330100022803a031211d060406b00400c484741810154007,
  0x8406081008a1c402a2101a8740fc060014301300c4]))) (.tip (readGen [0x108e82] 7 134
  [0x1300c484080821e0260188741010400002]))) (.fork (.tip (readGen [0x108e82] 11 138
  [0x69080b40400079880609d030410041b620190740c8040006d01300c43a08080b401a018874101009000c,
  0x8510e830208ec40360e81b00800211100cc3a06602000744402d210198080010201a0189081010202201,
  0x740c90310e82028a144033210198080025201401])) (.tip (readGen [0x428910e84] 7 133
  [0x8474181044c034030a21d060410f840661d03301000400028031211d06040fd00d00c288741810378006,
  0x210168740b4040012300400c4]))))))))))

/-- The kept slots of step 35. -/
noncomputable def step35Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 1 1 [])) (.tip (readKept 607 1
  [0x30c0c43a08080c0740c20310e820202f1d0304080013ce817c0621d04040318874142010810000a400a,
  0x740bf02000ae3a05f810004ac402fc0800244e81820400104740c10310e82020311d]))) (.fork (.tip (readKept
  303 1 [0x8404002340210188741010248002])) (.tip (readKept 881 2
  [0x7c04002e002081000a3007c040028001f0100087807e040021601f01887410103d4006])))) (.fork (.fork (.tip
  (readKept 155 2 [0xf4080041004302000eb01180800368003])) (.tip (readKept 725 1
  [0x20018701080c43a08082b8020810009c007e0621d040413101080c43a080820201f01887410103a4007,
  0xfc080065003f]))) (.tip (readKept 411 1 [0xfc0800014001])))) (.fork (.fork (.fork (.tip (readKept
  64 1 [0x820621d040405701080800134042020003f01080c43a080806801f01887410100b8005])) (.tip (readKept
  670 1 [0x580621d04040863a06a018874101014c0410310e8202028c43a09b006c080009201f818874101011401c,
  0x88741010350e81980621d04040cc8805f1d02f8100030e2017a740bd04000c03a05d01887410102ace81,
  0x78080020d10e82600180200071443a0b100c408001c1100d23a069020006e4402fce817e08001ac01e01,
  0x91c40320e8190080023f100c13a060820008ec40314e818a0800220740e20310e8202084c402f0e81,
  0x20b1807c0621d040414f00f80c43a080829c740fc0310e820209b1d03780c43a0808267100c23a06102,
  0x4402f4e817a08002ff100c13a06082000bf1d03500c43a08082ca740ae0310e82]))) (.fork (.tip (readKept 354
  1 [0x43c0420310e820208680820621d040410b880629d031410003d620178740bc04000e1010808002c400d,
  0x7e04002c2021018874101055c03d0310e82020a3007e0621d040413e01040c43a080826401f018874101,
  0x2201887410105c003f0310e82020b600])) (.tip (readKept 950 1
  [0x21010009280780621d040410a8805c1d02e01000274003])))) (.fork (.fork (.tip (readKept 212 1
  [0xfc08002a8041020007100fc0800130041020004a0104080009c005])) (.tip (readKept 812 2
  [0x104080041004102000f200fc08003ac003]))) (.tip (readKept 521 1
  [0x420310e8202034807c0621d040406300fc0c43a08080a801f01887410100e0004]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 36 1
  [0x7e040033001f018874101019403f020002f8805f81000128082040003c0208188741010060006])) (.tip
  (readKept 643 2
  [0xfa02081000bb0084040028a021018874101046003c020010a01080c43a08081f60180188741010274008,
  0x2101000c4807e04002]))) (.fork (.tip (readKept 328 2
  [0x3a05f02000ad440388e81a4080023401d018874101044e20182740c1040010e880621d0310100038c008,
  0x1e818874101064403c0310e82020c80084040031b100c2])) (.tip (readKept 909 2
  [0x8805f9d02fc1000568001])))) (.fork (.fork (.tip (readKept 178 1
  [0xf80c43a08082340220100089807a0621d040410e0108080032403f02000a58805d1d02f81000248009,
  0x104080062003f0310e82020ad007c0621d0404158])) (.tip (readKept 767 1 [0x1d02fc08000c0001]))) (.tip
  (readKept 478 2
  [0x4001d0100073807a04001b2021010004d00680400130029010004500a4040004203e018874101001c009,
  0x1d010009e806804002])))) (.fork (.fork (.fork (.tip (readKept 114 1
  [0x5d00be0621d04040a9010408001c803d02000703a0660100020806a0621d04040040104080000400a,
  0x4b0310e82020bb80880621d040416d00f40c43a08081c802081])) (.tip (readKept 696 1
  [0x1d02fc08000c4001]))) (.fork (.tip (readKept 396 1
  [0x7e04001c8021010005480840621d040404101080800010004])) (.tip (readKept 998 1
  [0x1d02fc08005ec001])))) (.fork (.fork (.tip (readKept 245 2
  [0x310e82020854402f8e817c08001f6021018874101037e20188740c4040009d880631d02f8100024c00e,
  0x20bb008204002d402101887410105780380310e82020924402f0e8178080023001e0188741010430044,
  0x3e020018a01080c43a080831202081887410105f403f0310e82])) (.tip (readKept 845 2
  [0x678084040018c02101887410102e6201ee740e704000b801040c43a08081580170188741010298023,
  0x7f007e0621d04040f700fc0c43a08081e601b81887410103c003c02000dd00f00c43a08081ae02101,
  0x510042020012b01740c43a0808255100a03a052020008d806c0621d040410300f80c43a080820001f01,
  0x3a08082b602101000ab00780621d040415500f80c43a08082a801f818874101053003e020014800f8080,
  0x6180340310e82020c0007c04002e201e01000b580900621d040416701080800588042020015f01200c4,
  0x780621d040419e00dc0c43a080832a01f01000c7807c040031801c818874101]))) (.tip (readKept 560 1
  [0x15100c23a05f020007d80840621d04040df00fc08002c220188740c4040009d880631d02f8100024c00d,
  0x10408005a803e0310e82020a28084040027401d01887410104922018c740be040011801100c43a08082,
  0x1f01000c500820621d040417d])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 21 1
  [0x304e8182080006602081887410100740410310e820200900820621d04040118805f9d02fc1000040005, 0x44]))
  (.tip (readKept 634 12
  [0x39c03f0310e820206c80840621d040408a88066010001e00840621d04040218805e1d02f0100001c008,
  0x7c0621d040413d00f00c43a080824001f018874101]))) (.fork (.tip (readKept 320 1
  [0x20a3007c040028201c018874101050003a0310e820208780780621d040410b8805a9d02d410003d4007,
  0x1d01887410105c00430310e82])) (.tip (readKept 897 1 [0x1d02fc0800574001])))) (.fork (.fork (.tip
  (readKept 170 1 [0x2081887410102e0001])) (.tip (readKept 746 2
  [0x3a0618200030440308e818408000bc020818874101013e2017c740be04000313a06201887410100a400a,
  0x1f81887410102b803f0310e820204a80820621d04040823a05f010003e440304e818208000c5100c3]))) (.tip
  (readKept 447 1 [0xf808002ec03c020006101080800174003])))) (.fork (.fork (.fork (.tip (readKept 86
  1 [0x20007300fc08001b80410310e82020321d02e008001722017e740c104000398805f1d02f8100008c00b,
  0x1040c43a08081f8020818874101032c0410310e82020540082040013602081887410101d8042])) (.tip (readKept
  678 1 [0x2d8e816c08001f601f810006c00760400161100d43a06e020004e80880621d04040850104080021000e,
  0x40417501080c43a08082bc01b018874101051620164740b204001180108080044804c0310e820208544,
  0x2281887410105f403f0310e82020bb007c0621d]))) (.fork (.tip (readKept 379 1
  [0x1100be3a061020008c4402fc08003ec002])) (.tip (readKept 981 2
  [0x2081808e0621d04040f000f808003740420310e820206bc402c8e81740800170026018874101029800f,
  0x3a08082ce021018874101056c0420310e82020aa006c0621d040412a880661d0310100046c0440310e82,
  0x820621d040419e01100c43a080832a01e8188741010600042020016b00f80c4])))) (.fork (.fork (.tip
  (readKept 222 1
  [0x34020818874101045e20176740bb040011600f80c43a0808226740c2020010e880651d0328100038c016,
  0x9b100bf3a06082000a1c4030ce8186080025e02081887410104b003e0310e8202094c403e0e81e008002,
  0x5a620188740be040015a8805f1d02f810005600420310e82020a980820621d040415001040c43a08082,
  0x7a0621d040419100e80c43a080832002101000c680820621d040418800fc0c43a0808304020818874101,
  0x410310e82020ce80])) (.tip (readKept 836 2
  [0x310e82020ac0082040029a01c0188741010468042020011300f00c43a080821c01e018874101038c008,
  0x3f02001910110080064003e]))) (.tip (readKept 540 2
  [0x2fce818208001e8740be02000cb880609d02fc10002a220182740bf04000a4880609d02fc100010c005, 0x44])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 44 2
  [0x2f810002322017c740bc04000733a063018874101019221d04d0034040005c3a05e818874101010c00b,
  0x4001073a06181887410103f0e81740621d04040cb3a06181887410102a0e81860621d04040a48805f9d,
  0x3a061818874101050a2017e740be])) (.tip (readKept 658 1
  [0x1f81000b18084040026c021818874101038803e0310e82020700082040019801d8188741010124006]))) (.fork
  (.tip (readKept 340 1
  [0x20017700f808003e804202000e400f008002a403a0310e8202020807404000080210188741010008007, 0x42]))
  (.tip (readKept 921 1 [0x1d02fc0800560001])))) (.fork (.fork (.tip (readKept 201 1
  [0x4102000aa00fc08001c4002])) (.tip (readKept 778 2
  [0x208b00880621d04040e300f0080032404202000a500f80800266201b0740d8040009201080800220014,
  0xf80800540042020014d00f80c43a080825e022010009480880621d040411a0108080045c0420310e82,
  0xf80800644044020019001080800608042020016900ec0c43a08082b4021018874101056003e0200153]))) (.tip
  (readKept 498 2 [0x3d02000de00e8080031403d0200083011808001fc03d020006800f408000f4006])))) (.fork
  (.fork (.fork (.tip (readKept 131 2
  [0x7808001d6026010007400940621d04040d38805e9d02dc10002ec044020007e8805d1d02b8100018400c,
  0x2f8e817c080026a01d010009680580621d0404115880651d032810003c803a0310e8202076c402f0e81,
  0x380310e82020b344])) (.tip (readKept 713 1 [0x3a020013101080800404002]))) (.fork (.tip (readKept
  405 1 [0x76740c104000a100f80c43a0808115100c63a05d020001e007c0621d0404021880581d0360100001c008,
  0x440310e820209e80880621d040412000fc08002ce201])) (.tip (readKept 1046 1
  [0x3100c43a080818a740c10310e82020419d03040c43a08080d0740bd0310e820201e9d02fc0800038006,
  0x740c10310e820206f1d])))) (.fork (.fork (.tip (readKept 277 2
  [0x218042020006c3a046018874101014c03f0310e8202028c43a0a7009c0800092020818874101011401f,
  0x206a1d02880c43a0808199100c402000c3880619d030c1000300e818c0621d04040ab3a06c018874101,
  0x38a21d04fc03f04010e0887411e0078100038220134740ae04000dc880619d030410003580420310e82,
  0x8805f9d02fc10004762016a740bb04001103a04a018874101042620194740c40400106887416c01b0100,
  0x7e0621d04051363a04a01887410104d8e81540621d0404133880551d02f8100048e20170740b8040011f,
  0x7e740bf040017e3a0460188741010594e81a00621d040416301080c43a080829e0210188741010538e81,
  0x880619d030c10005fe201])) (.tip (readKept 864 1
  [0x304e817e08002a5100be3a06102000a3440310e8178080027d100c23a05f0200085c402fc080036c006,
  0x1100c33a05e82000b644]))) (.tip (readKept 583 1
  [0xe002101000ab807c0400280020810009f0082040026401f01000878074040021601f81887410103d4008,
  0x7c04002]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 10 1 [])) (.tip
  (readKept 622 2
  [0x3a06602000321d02400c43a08080b9100bb3a05c8200021807c0621d04040323a05c018874101008c010,
  0x8e740c504000a400e80c43a0808119100c33a060820003b00680621d040407300f80c43a08080dd100cc,
  0x8874101041e2018e740c904000fc8805f9d0304100033a20164740b604000cb880629d031c10002a2201,
  0x44031ce818a080028401d01]))) (.fork (.tip (readKept 309 1
  [0x43403e0310e820208580820621d04040f98806a1d035010003d620166740b104000e1010808002c400e,
  0x3a08082ae01c818874101051803c0310e82020a0007e0621d040413e00f00c43a080821e024818874101,
  0xfc08005c80460310e82020b8007e0621d040416c01180c4])) (.tip (readKept 890 1 [0xf80800274001]))))
  (.fork (.fork (.tip (readKept 163 1 [0x210188741010008001])) (.tip (readKept 734 1
  [0xe00621d04040e3880611d0308100027c03f0310e8202047807c0621d040407b8805e9d02f410001d0014,
  0x310e820288d1d03900c43a0808235100b63a05b02000899d03d80c43a080821c02101887410103b0e81,
  0x3a05c02000b49d03700c43a08082b1100b73a05c82000a680880621d040414b00e80c43a0808292740c1,
  0x8874101066a20186740c30400191880541d02a010006400460310e82020c6c402f0e81780800311100b8, 0x2301])))
  (.tip (readKept 424 4
  [0x77100c23a06102000501d02c00c43a08080fc02081887410141840480310e82020309d02f008000ec014,
  0x3a05401887410103a0e81b00621d04040e588741410104100434e21d052004804000d301900c43a08081,
  0x2a02c01887410103ca21d053004c04000ed00fc0c43a080a1d601c01887410103ace81880621d04040ea,
  0x2f4e817a080033310e82b002c02000b3443a0ac00b0080028e740cc0310e8202096c43a094005008002, 0x44]))))
  (.fork (.fork (.fork (.tip (readKept 71 1 [0x1d02fc0800050001])) (.tip (readKept 674 1
  [0x8805f9d02f410005b22017e740bf04001528805f1d02e810004f8e8170040021601f8188741010198006,
  0x7e0621d0404197]))) (.fork (.tip (readKept 372 1 [0x2081000a3007e040021a01e81887410103d4003]))
  (.tip (readKept 960 1
  [0x1d01887410105c62018c740c6040016700e80c43a08082bf100bf02000f7880639d02e410003c0005])))) (.fork
  (.fork (.tip (readKept 218 1
  [0x3a05a0188741010404e818c0621d04040f13a07a01887410103a403f02000d18805f1d030810002d801b,
  0x3a06501887410104c4e81780621d040412e3a06101887410104980410310e820209100820621d040411c,
  0x2e80c43a0808276740c20310e820209cc402f0e8184080027002101887410104dce81820621d0405131,
  0x3a05e82000c1c40308e817c08002e9100bf3a06082000b01d03040c43a080a2b8740dc0310e82020ae1d,
  0xc980820621d040419200fc0c43a080831d100be3a05f02000c39d02f80800614e81840400309100c3,
  0x220182740c304001948805f01])) (.tip (readKept 825 1
  [0x310e820203bc402f0e817808000ea021018874101019e20184740c2040005f3a064018874101012c019,
  0x2b0e8150080014e01d018874101025003d0310e8202043c402f8e8184080010001f01887410101e002c,
  0x30c100040804602000ee8805d1d02e8100032003f02000c7880651d031810003040420310e820205e44,
  0x5e00450310e82020b700820621d040413f00f80c43a0808278020810008f00840621d0404108880639d,
  0x7e040033801e818874101066e20188740c4040019600fc080]))) (.tip (readKept 527 1
  [0x104080018c042020003801040c43a080806001f0188741010068004]))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 38 1 [0x10408002a8041020002700fc0800098003])) (.tip (readKept 650 2
  [0x887410104680440310e820208b0084040022601f818874101043a20178740c404000920108080022000c,
  0x3f020019101100800640042020018200f8080054c03e0310e82020978088040025202101]))) (.fork (.tip
  (readKept 330 4
  [0x310e8202075807404001a602181887410102ec0460310e82020308088040009c01e018874101011800c,
  0x3e02001790110080059803c0200164011008004d00480200115010808003b4042])) (.tip (readKept 912 1
  [0x1d02fc080056c001])))) (.fork (.fork (.tip (readKept 187 1
  [0xfc08004f403f020012001040c43a0808142020810004500820400042021018874101001c006])) (.tip (readKept
  773 1 [0x1d02fc0800548001]))) (.tip (readKept 487 1
  [0x20013500e80c43a080822b100c33a061820007900860621d04040d38805e810005dc402e80800184006,
  0x1100bf])))) (.fork (.fork (.fork (.tip (readKept 123 2
  [0x2f403e0310e820205a807c040015f100b83a06c0200054c402d8e81840800008021018874101000400b,
  0x2f0e817808002ef100c13a05f82000b680880621d040415900f808003e220188740bc04000e40110080, 0x44]))
  (.tip (readKept 701 1 [0x3f0310e820202c80820400086020818874101008c003]))) (.fork (.tip (readKept
  401 1 [0x40407f011808001e803d0310e8202034007c040008002481887410100f403f020003600fc080003800a,
  0x3d0310e820206f0084040015a0208100040808c0621d])) (.tip (readKept 1016 1
  [0x4e007e04000e401b810003800820400089100de3a0690200020807a0621d040400400fc080000400e,
  0xf408005640340310e82020720082040018801f810005d00820621d04040b7013c0c43a080815201f81,
  0x9e0621d0404177])))) (.fork (.fork (.tip (readKept 259 2
  [0x1f8100079808604001e001f010006b8084040017201801887410102e003f02000ac01180800298010,
  0x2001950104080061804202001800104080059c039020012a01300c43a08082360210100081808404002,
  0x1040800678043])) (.tip (readKept 851 1
  [0x4040bb00fc0c43a080814600b018874101018404c0310e820202e8068040009c0230188741010118015,
  0x310e8202079009804001da02901887410103ac04602000e600d00c43a08081b402c0100069806e0621d,
  0xf202301000b7807004002cc02601000b20074040028e02101887410104d403a020013400f8080048403a,
  0x2301000be008604002]))) (.tip (readKept 572 1
  [0x8874101065803f0310e82020640082040011c01f818874101020003f0310e820203ac402f8080012c006,
  0x2081])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 27 1
  [0x2fc08000cc03f0310e820200e807e040003201f818874101004803f0310e82020089d03040800040006, 0x1d]))
  (.tip (readKept 637 2
  [0x46804c0310e8202089c40304e817a080021d100be3a05f0200071807e0621d04040a2010408001ec00b,
  0x3a0808322021018874101064003e020018d8805f1d0308100056a20184740be0400158880581d02e0100,
  0x10c0c4]))) (.fork (.tip (readKept 323 2
  [0x5180420310e82020a0c402f8e817c080021e740bc020010b01080c43a08081a401e01887410102c4008,
  0x4402f8e817c08002e0740c2020016c880609d0304100])) (.tip (readKept 903 1 [0x1d02fc080037c001]))))
  (.fork (.fork (.tip (readKept 174 2
  [0x8c040025a02301887410103b403402000e8880619d030c10002ec03c020007e880631d03181000184007,
  0x480310e82020b300])) (.tip (readKept 760 1 [0xfc0800058001]))) (.tip (readKept 465 1
  [0xac807e0621d04040e401080c43a080815201f8100038440308e8184080008201f0188741010010007,
  0x1040c43a08082ee01f81])))) (.fork (.fork (.fork (.tip (readKept 110 1
  [0x2000fa010c080039004102000cd00d008002a40370310e8202020806804000080260188741010008008,
  0x10808005dc03d])) (.tip (readKept 687 2
  [0x20011500e80c43a080820802301887410103c804602000d300f40c43a080817601d0188741010184009,
  0x1e01000b3008c040028e01f01887410104d4034]))) (.fork (.tip (readKept 384 2
  [0x41020010400fc08003ac002])) (.tip (readKept 992 1 [0x1d02fc08000f8001])))) (.fork (.fork (.tip
  (readKept 236 1
  [0x90080024c01f8100088c402c8e81640800203100be3a05f020007480840621d04040b601040800154013,
  0x88740c8040015c00fc0c43a0808270020810009bc40378e81b00800263100bd3a05e82000974402f8e81,
  0x2001920104080063803f0310e82020c280780621d040418400e40c43a080830601f81887410105d2201,
  0x1100c43a080832801f818874101064c03d])) (.tip (readKept 841 1
  [0x8805e1d02f010004600420310e82020854402f8e817c08001f7100c83a064020004e9d02d0080024c007,
  0x420310e82020ba80840621d0404124]))) (.tip (readKept 546 1 [0x4402fc080030c001]))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 53 2
  [0x2d00c43a080814f100bf3a05f82000439d02f808001dce81780621d0404075887413c00f0100012c009,
  0x4402fce817e0800336740c40310e82020cb1d03080c43a0808204740bc0310e82020641d])) (.tip (readKept 664
  1 [0xfc08003d4001]))) (.fork (.tip (readKept 344 1
  [0x2fc100038004202000dc00fc080030003f0310e820205580820621d0404053880611d02f01000124011,
  0x310e82020998084040024601f810008e8082040022001f818874101042620178740c204000e2880619d,
  0x7e04002fe02081000bf00820621d040416501040c43a08082c601f01887410104d8041])) (.tip (readKept 930 6
  [0x2000d3010c0c43a080817601f818874101028c0340310e8202030808c0621d040405d00e8080013800f,
  0x20014701180c43a080820802481887410103c804602000ed00d00c43a08081d601d0188741010368046,
  0x11808005f0046020016f0118080059003a])))) (.fork (.fork (.tip (readKept 207 1
  [0x820621d04040333a06081000098082040002401f8188741010040004])) (.tip (readKept 809 1
  [0x4402fc0800248001]))) (.tip (readKept 516 1 [0x410310e820201a007e0621d040402e00fc080007c003]))))
  (.fork (.fork (.fork (.tip (readKept 133 1 [])) (.tip (readKept 720 1
  [0x1100bf020013b880609d02fc1000498002]))) (.tip (readKept 408 1
  [0x7e0621d04040de00f80c43a080818a01f81887410101a0003]))) (.fork (.fork (.tip (readKept 298 2
  [0x88741010458042020011300fc0c43a080821c022018874101038e20178740c404000920108080022000d,
  0xc88088040032002101000c100840621d040415a00f8080054c044020012901380c43a080823402101, 0x1f81]))
  (.tip (readKept 870 1 [0x4402fc08004e620160740cc04001318805f1d03081000498003]))) (.tip (readKept
  595 1 [0x1100bf0200057880611d02f810000b8002])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 4 1 [0x1d02fc080003c0410310e82020059d02fc0800024003])) (.tip (readKept 613
  2 [0x2a22017c0400149100bf3a060820003b1d02e00c43a08080b9100be02000433a05e018874101008c00b,
  0xa14402fce817e08001f9100bf3a05f820007a440304e817e080019d100c23a05f02000659d02f8080,
  0x1100bf3a06082]))) (.fork (.tip (readKept 307 1
  [0x7ac402e8e816c08001c201f818874101036c04202000d20108080034003e02000b10104080025c016,
  0x3a0808264027018874101043c0480310e820208680840621d040410b01080c43a08081f3100df3a06f82,
  0x55c0410310e82020a900680621d04041460118080050404a0310e82020a000840621d040413e00f80c4,
  0x7c04002e402801887410105c00430310e82020b6008204002c2022018874101])) (.tip (readKept 884 1
  [0x108080057003f0200131010808003a4003])))) (.fork (.fork (.tip (readKept 161 2
  [0x310e8202082007c04001da01f0100069807e0621d04040bb01080c43a08080c20220188741010118006, 0x3e]))
  (.tip (readKept 726 1
  [0x104080057803f020012400fc0c43a080823001f8100086007e04002140210188741010274006]))) (.tip
  (readKept 416 4
  [0x880529d02c410002ee20184740c204000a38805d1d0348100018620168740b4040005d0110080010801b,
  0x13008003bce817e04021d7100a23a0590200075805004001cb100cc3a066020006d008c0621d04040d3,
  0x900c43a080822a026018874101045220198740cc0400104880609d030410043ca20184740c204000f2,
  0x2e010004d40340310e820209a00880621d0404130013008004b40440310e8202090807c0621d0405115,
  0x680621d040417900d00c43a08082de02601887410105980340310e82020b200b00621d04041478805c1d, 0x0]))))
  (.fork (.fork (.fork (.tip (readKept 67 1 [0x3e020006901040c43a08080440210188741010068003])) (.tip
  (readKept 672 1
  [0x887410103d4e81980621d04040e101100c43a08081a001f01887410102c403e020009000fc08000e8017,
  0x6401f8100094440350e81a8080021f100bf3a05f82000869d02a0080042e20182740c104000f93a07f01,
  0x8805b9d02d410005180500310e82020a0c40328e81a40800281100c23a063020009f4402f4e817a08002,
  0x358e81ac08002e0740c4020016c01080c43a08082c3100bc3a05e02000ab9d0310080054803e020014a,
  0x3f0310e82020b944]))) (.fork (.tip (readKept 355 1
  [0x40413b00fc08004e003f0310e820209300840621d040410101040c43a08081e202401887410103a400a,
  0xfc080065003f0200193010408006100480310e82020ae007e0621d])) (.tip (readKept 954 1
  [0x104080037804202000c50104080020c041020006d010408001a0005])))) (.fork (.fork (.tip (readKept 215
  1 [0xfc08000d403f020002e00fc0800058003])) (.tip (readKept 818 1 [0x1d02fc0800218001]))) (.tip
  (readKept 523 1 [0x2081887410100a0001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 37 1
  [0x2055008204000fa02081887410101c403f0310e820202600820621d040404a8805f9d02fc10000a0006,
  0x3e0310e82])) (.tip (readKept 645 1
  [0x40011800f80c43a0808215100c23a061020007d80820400161100c43a062020004e9d02d0080024c00b,
  0x8874101062403f0310e82020be80820621d040417600f80c43a08082bc022018874101049220188740c4, 0x1f01])))
  (.fork (.tip (readKept 329 2
  [0x200195011808004a80380310e820208d807c040020601e8100078009a0621d04040b800e80800298008,
  0xfc080067803d])) (.tip (readKept 910 1
  [0x56e20182740bf040011b01040c43a08081e001f810006ec40304e818208001700210188741010298009,
  0x410310e82020ca807e0621d040418001040c43a08082ce020818874101])))) (.fork (.fork (.tip (readKept
  179 2 [0x2078007c04001ba022018874101035e2018e740b704000b801040c43a080815801b018874101029801a,
  0x2f8100046c03e0310e820208280840621d040410300f00c43a080820001f81887410103cc03e0310e82,
  0x57c0480310e82020ad808404002ac01e018874101055403f0310e82020aa00760621d040412a8805f1d,
  0x7c040031801c81887410106180340310e82020c0007c04002e201f818874101059c04202001620108080,
  0x7e0621d040419e00fc0c43a080832a02101000c780])) (.tip (readKept 770 1 [0x1d02fc08000a4001])))
  (.tip (readKept 483 1
  [0x20019500fc0800550042020012a00f80c43a080823601f010007800880621d04040b800f80800298007, 0x3f]))))
  (.fork (.fork (.fork (.tip (readKept 119 1 [0x82040007001f8188741010068002])) (.tip (readKept 698
  1 [0x1080c43a08080c401f818874101017803f02000488805f9d02fc10000a4004]))) (.fork (.tip (readKept 397
  1 [0x110080001c001])) (.tip (readKept 1001 2
  [0x7e740bf040010e880661d0330100038c0420310e820204c9d03200c43a08081240220188741010220011,
  0x840621d040412c01200c43a0808253100d63a06b020008d440310e8188080022c021018874101044e201,
  0x6440440310e82020c144030ce818a08002b401f018874101054e201840400287100bc3a05e020009780,
  0x1080c43a080833a01f818874101])))) (.fork (.fork (.tip (readKept 248 2
  [0xce02081000a60078040025401f0100080008204001e0021010006b807e0621d04040b80108080029800a,
  0x82040032a01f81000c0008404002])) (.tip (readKept 849 1
  [0x44e21d056805a040010e88741500140100038ce817804000f6740be0310e820203a1d02fc0800160011,
  0x1401000560e81780621d040414d3a06201000a59d02f0080052621d05b004c040011a3a056018874101,
  0x310e82020c81d03100800634e81780621d04041883a05c01887410105a621d051003c040015a8874150,
  0xe81880400334740b0]))) (.tip (readKept 567 2
  [0x2101000b38082040029801e0100095008204001e0021010006b80820621d04040b80108080029800a,
  0x7e040032a01f01000c3007a04003])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 23 1
  [0x1040c43a08080ca01f8188741010060002])) (.tip (readKept 636 2
  [0x8874101046220198740c4040010a880611d0308100037ce81b00621d040409d3a066018874101024c00c,
  0x308e818408002bc01f01000a8c402f8e8184080028a01e018874101049620160740b804001243a05e01,
  0x880609d02fc10005f40410310e82020b544]))) (.fork (.tip (readKept 321 1
  [0x40413b00fc08004e00410310e8202098807e0621d040412601080c43a080820201d01887410103a4009,
  0x3f02001940104080061c03e0310e82020ae00820621d])) (.tip (readKept 900 2
  [0x1100bf3a06082000a6c402f8080027c002])))) (.fork (.fork (.tip (readKept 172 1
  [0x7e740c104000f001040c43a08081ba01f818874101033ce81900621d04040b88805f1d02f8100029800c,
  0x310e82020b8c40304e818208002ce01f018874101057e2017e740c1040015b3a05e018874101046e201,
  0x22017e740bf0400195880609d02fc100060003e])) (.tip (readKept 755 1 [0x1d02fc0800170001]))) (.tip
  (readKept 460 2 [0x1f01887410105dc03c0310e820205480780621d040400401040800004004])))) (.fork (.fork
  (.fork (.tip (readKept 104 2
  [0x8874101045803e020011301040c43a080821c024018874101038e20160740b0040009200fc08001d000f,
  0x8874101056003c0310e82020a1808c0621d040412f00f008004a403c020012701580c43a080823401d01,
  0xf0080064003e020018201100c43a08082b402201])) (.tip (readKept 682 1
  [0x84740c204000fb00f80c43a08081be01f810006100820400161100bc3a05e020004e9d02f0080024c00c,
  0x20be80840621d040414501200c43a0808248021010008cc40308e81840800230018018874101042a201,
  0x3f0310e82]))) (.fork (.tip (readKept 381 1 [0x3e0310e820208d007c04002260208188741010438003]))
  (.tip (readKept 986 1
  [0x304e818a08002e2740ba0310e82020b3c40304e818a08002be740bf02000ff887414400f010002e0005, 0x44]))))
  (.fork (.fork (.tip (readKept 230 1 [0x7e040021401f0188741010274002])) (.tip (readKept 838 1
  [0x20ad008c0621d040411a00f8080044c0410310e820208700840621d04040e3880611d02f81000248008,
  0x41020019100f808006400410310e82]))) (.tip (readKept 541 1
  [0x310e8202047007a0621d04040878805e9d02fc100020220172740b704000753a058018874101012c00e,
  0x5100b93a05b8200064007e040018f100c13a05f8200060c402a8e8154080014e0210188741010250042,
  0x7a0621d040419b880639d0324100065803e0310e820209fc4030ce818608002]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 45 4
  [0x3a06801887410101d620184740c204000673a062018874101017e21d05b0064040004b00f8080005401c,
  0x3a05e01000471d02f0080023620188040010e740c80310e82020404402fce817a08000f1100a80200077,
  0x7c0621d04040c73a066018874101030620184740c204000bc3a07c018874101029e20174740b60400094,
  0x840621d040411e880611d03081000420e81780621d040410201200c43a08081dc740cc0310e820206400,
  0x600621d040419600f80c43a08082f1100c53a05f82000b7440308e818c080027f100bf3a05e820009e00,
  0x3e0310e82020ce440310080066ce81])) (.tip (readKept 661 1
  [0x3e020016500f808004d80410310e8202071007c0621d04040e000fc080014c005]))) (.fork (.tip (readKept
  342 2 [0x310e820203bc40328e819408000ea01f018874101019e2017c740be040005f3a062018874101012c019,
  0x378e81d4080014e02401887410102500460310e8202043c4030ce817a080010002101887410101e0060,
  0x2ec100040803402000ee880661d0330100032004202000c78805a9d02ec100030403e0310e820205e44,
  0x5e00380310e82020b7007c0621d040413f01080c43a080827801f010008f007c0621d04041088805a9d,
  0x840400338023018874101066e2016c740b604001960108080])) (.tip (readKept 924 2
  [0x7f80960621d04040f000f8080033e20144740b604000b800f80c43a080815802c0188741010298016,
  0x550042020014400d00c43a0808255100d43a066020008d80880621d040410301100c43a080820001f81,
  0x6000420200171010808005ac0420310e82020b380700621d040415b01100c43a08082aa023018874101,
  0x1080c43a080833c0240188741010654042020018c01200c43a080830c025018874101])))) (.fork (.fork (.tip
  (readKept 204 1 [0x10408000d0001])) (.tip (readKept 785 1 [0x1d02fc0800498001]))) (.tip (readKept
  508 1 [0x1040800070001])))) (.fork (.fork (.fork (.tip (readKept 132 2
  [0x94740b604000e400f80c43a080816b100983a0740200054c403d8e8174080000801f0188741010004009,
  0x4402b0e819808002ef100bb3a06282000b680940621d0404159010808003e2201])) (.tip (readKept 716 2
  [0x42020017000fc0800518042020010f00ec080042c004]))) (.tip (readKept 407 2
  [0x39c03f02000b38805f1d0308100028403e0310e8202045007c0621d04040218805e1d0330100001c008,
  0x840621d040413d01100c43a0808240021018874101]))) (.fork (.fork (.tip (readKept 286 1
  [0x40012e8805e1d031810004980410200122010408004722014c740a60400101880651d032810003a4012,
  0x310e82020ba440368e817408002b801881887410104e00450200137880661d036810004c62017c740be,
  0x310e82020c9806e040032402201000c7007e0621d040418500dc0c43a080830801d818874101060c03e,
  0x25818874101065003f])) (.tip (readKept 866 1
  [0x20017000fc08005b0044020014600f008004f803f02000f900fc0c43a08081ea01f0188741010384007, 0x44])))
  (.tip (readKept 587 1 [0x440304e817e0800263100c23a05f02000934402fc08003c4003]))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 15 1 [0xe8182040001e02081000061d03040800024003]))
  (.tip (readKept 626 1
  [0x320100038003e02000dc00fc0c43a0808198020810004f00860621d0404053880641d02e01000124010,
  0x310e8202099807c040023e0208100088007c0621d040410900fc080041a2016a740c504000e2880641d,
  0x2081000bf00860621d0404165010c0c43a08082c601d01887410104d803d]))) (.fork (.tip (readKept 310 1
  [0x8028018874101057003f0310e820209c808a0621d040413100f80c43a080825c01f0188741010498009,
  0x1e81000ca007e040032601f81000c2808204003])) (.tip (readKept 894 1 [0x1d02fc080024c001])))) (.fork
  (.fork (.tip (readKept 165 1 [0x84040024801f018874101024c002])) (.tip (readKept 739 1
  [0x88741010354e81820621d04050b83a07d01887410102e220184740c204000ac880421d0210100029801d,
  0x2c8100040e20170740b804001008805f1d02f810003ce20154740b004000f001080c43a08081ba02081,
  0x7408002a801f01887410104ae201c0740e0040012a3a05f818874101446ce81480621d040411b880591d,
  0x3a08082c401e818874101057e20198740cc040015b01100c43a08082ad100b83a05c02000aac402e8e81,
  0x2c0100061a2015e740af040018000d00c43a08082e201d01887410105ae20192740c9040016701180c4,
  0x220172740b9040019e880551d02a810006540420310e82020c780780621d040418c880581d]))) (.tip (readKept
  436 1 [0x20015700f8080051803f020013e0104080043404102000f901180c43a08081ea01e8188741010384008,
  0x10808005c0042])))) (.fork (.fork (.fork (.tip (readKept 74 2
  [0x220182740bf040007c8805f9d02fc100016c002])) (.tip (readKept 677 2
  [0x78740bc04000df00fc0c43a080818402101887410102c0e81700621d040409d3a062018874101024c016,
  0x3a069020009200840621d04041193a06e01887410104622016c740be040010a3a06a01887410103ee201,
  0xd401f81000b44402f8e817c08002bd100c23a06302000a2807c0621d040413a00f00c43a080824b100ce,
  0x3100bd3a05d82000be807e0621d040417a880611d030810005da20174740c2040017500f80c43a08082,
  0x220184740be040018901080c43a08083]))) (.fork (.tip (readKept 373 1
  [0x1080800570041020013101080800404003])) (.tip (readKept 980 2
  [0xf808005a403f0310e82020ad00780621d040411a01080800324004])))) (.fork (.fork (.tip (readKept 219 2
  [0x310e820206100860621d04040b03a05f8188741014274e81300621d040409d3a066018874101024c019,
  0x88741010464e81c80621d04041188805c1d02e0100043220164740aa040010a880651d02f8100037c03e,
  0xaf4402f8080057403c0200151880621d032010005140460310e8202092c40360e81c8080024802101,
  0xfc0c43a08082f5100bd3a05f82000bb1d031008005d403f0310e82020b5007c04002d1100ac3a05802,
  0x1080c43a0808317100bc3a05e02000c4c40304e817a08002fb100be020017b])) (.tip (readKept 829 2
  [0x40413600f8080048c03f020011000fc0c43a08082120208100083007c04001b801f8188741010330007,
  0x740621d]))) (.tip (readKept 530 1 [0x7e04000c402081887410100a4002]))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 39 1 [0x1f8100026807e040003e0208188741010058003])) (.tip (readKept 657 2
  [0x88741010200041020007800f008001dc0410310e820202f80780621d04040508805f1d02e8100012c010,
  0x887410103200430310e8202060807c0621d04040b200f80c43a080814e01f010004a007c040011c02081,
  0x7c0621d0404196010408005b803f020013c01040c43a080820401f01]))) (.fork (.tip (readKept 334 1
  [0x420310e820209200840621d040410c00f80c43a0808215100b83a05c020004e9d0340080024c005])) (.tip
  (readKept 913 2
  [0x310e8202069c402fce817e0800177100c23a0610200030807c0621d040404e880621d0310100011800b,
  0x310e820208ac402f8e817c0800209100c43a0620200079007c0621d04040ed8805e1d02f010003ac044,
  0xf808004b4038])))) (.fork (.fork (.tip (readKept 193 1 [0x8805f8100019c403040800040002])) (.tip
  (readKept 774 1
  [0x8805e9d02f410004ba2017c740be04001260104080048a20178740bc04001018805e1d02f010003a400c,
  0xa01f818874101061003f0310e82020c1807e0621d0404174880651d03281000572201a8740d40400131,
  0x7e0621d040419400fc0c43a08083]))) (.tip (readKept 492 1
  [0x7a01f010006c808c0400130021810004500820400112020810003580680621d040403c010c0800084008,
  0x7a04002])))) (.fork (.fork (.fork (.tip (readKept 126 2
  [0x1201f01887410101ae201b0740a8040003c00a80c43a0808042740c10201007880501d0380100001c00f,
  0x10808002f803a02000b3880521d02f0100028404c0310e820204c00480621d040408a01080c43a08081,
  0x1980c43a080827a03601887410104800460310e820207380860621d04040d9])) (.tip (readKept 705 4
  [0x220182740bf0400102880609d02fc100030620174740c204000a78805f9d03041000200004]))) (.fork (.tip
  (readKept 402 1 [0x43020002401180c43a080803801d010000b8068040001401e818874101000c005])) (.tip
  (readKept 1040 1 [0x1d02fc0800020001])))) (.fork (.fork (.tip (readKept 269 1
  [0x8310e827401a02000539d02fc0c43a080810e01f8100040443a09f007c08000ea01d018874101012c00a,
  0x1d02fc0c43a080833710e828402102000cb443a0a08084080020510e827c01f0200064008204001])) (.tip
  (readKept 860 1
  [0x61808a040018002281887410102ac0380310e820204300820621d04040538805a1d03481000124016,
  0x404109010c080041a201a0740b204000e28805e9d0344100038003002000dc00f40c43a080819801f01,
  0xc601f01887410104d803b0310e8202099805c0400246021010008f8088040023a01c010008800840621d,
  0x8a04002fe01d81000bf00820621d040416500e80c43a08082]))) (.tip (readKept 577 2
  [0x8a740c504000e28805a1d02d0100038003e0310e820206600740621d0404053880609d03041000124007,
  0xe80c43a08082ca02101887410104ce201])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 30 1
  [0x7e0621d04040658805f81000128082040003c0208188741010060004])) (.tip (readKept 642 1
  [0x20018300fc08005d003e0310e82020ae00900621d040413100fc0c43a080825c01f0188741010404007,
  0x104080064c041]))) (.fork (.tip (readKept 325 1
  [0x209c0082040026f100be3a05e02000989d0308080049a20178740bc04001018805f1d02f810003a400c,
  0x65003e02001920104080063803e0310e82020c2007e0621d04041838805f1d02d8100057003f0310e82,
  0x21018874101])) (.tip (readKept 906 1 [0x4402fc0800288001])))) (.fork (.fork (.tip (readKept 175
  2 [0xb3100be3a06102000720084040017b100bc3a0620200054c402b8e81a408000080210188741010004008,
  0x8805f1d02e810005de20182740bf040016d00f80c43a08082])) (.tip (readKept 763 1 [0xfc0800068001])))
  (.tip (readKept 474 1
  [0x3940490310e8202069c4030ce8186080017601e010003f440318e818c08000c20218188741010138010,
  0x2f4e81860800209100c93a0648200079008c0621d04040ed8805d1d02d010003ac03402000e80118080,
  0x1380c43a08082cc01e818874101051e2017e740bf0400135011808004b402e0310e820208ac4])))) (.fork (.fork
  (.fork (.tip (readKept 112 1
  [0x3a06081887410142e0e819c0621d04040b8880621d031010002b2201207409804000a600f008001a8021,
  0x7c04001fb100bd3a056820007800780621d04040dd01040c43a08081aa024018874101033c03c02000ca,
  0xb4740da040012a3a042018874101046e2016c740b604001038805c1d02e010004000430310e820207f80,
  0xa4740d6040015b8805c1d02e010005562015a740ad040015401080c43a080828801f01887410104ae201,
  0xd80c43a08082e201d01887410105ae2018e740cb040016701080c43a08082c401d818874101057e201,
  0x40019500f80c43a080831e01e01887410106322015c740ae0400186880549d0294100060003e0200173,
  0x8805d9d02ec100067a20160740b4])) (.tip (readKept 693 2
  [0x310e8202052440310e818808000b9100bf3a05f820002c80820621d0404043880611d0308100008c007,
  0x1040c43a08081e802081887410102a0041]))) (.fork (.tip (readKept 387 1 [0x1040800104001])) (.tip
  (readKept 995 1
  [0x308e817c080024b100c23a05f020005fc402fc08002d220182740bf04000b0887416c0050100024c009,
  0x440308e817c0800317100c23a05f02000c54402fce818208002f5100bf3a06082000b544])))) (.fork (.fork
  (.tip (readKept 244 1
  [0x2dc10004c620182740c1040012e880609d0304100049a2018c740c604001018805f1d02f810003a400f,
  0x8020818874101060c0410310e82020ba4402f0e817808002b802181887410104e003f02001378805b9d,
  0x7c0621d040419401040c43a080832602081000c9007c0621d040418701040c43a08083])) (.tip (readKept 843 2
  [0x887410104380580310e820207180880400132740d0020009201200800220041020007400f808000b4014,
  0x20978088040025802801000948088040024e03301887410104680480310e820208b008c040022601e81,
  0xce80900400304023018874101056803c0310e82020ac007804002a6022018874101050c0380310e82, 0x2201])))
  (.tip (readKept 549 1 [0x1d02fc08005b0001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 62 2
  [0x3100c43a080818110e82880220200055c43a0ae00a8080010c740be020005a88741580160100014c017,
  0x600c43a08081c402081887410143800680310e8202070440308e818c08001a910e828c02102000661d,
  0x600621d040411f3a05e0188741010474e81900621d0404110887412e00a81000424e81700621d0404106,
  0x30c100053e20182740c3040014e8874160018010004da21d049802204001333a070018874101048ce81,
  0xe81880621d040417f88741580160100059621d05500540400163880609d])) (.tip (readKept 666 1
  [0x900621d04040df00fc080030804202000bf010808002c220178740bc040009d880631d0358100024c019,
  0x209200840400233100be3a05f020008c00780621d040410c01200c43a0808215100b83a05c020007d80,
  0x20ba807e04002d401c018874101057803e0310e82020ae80880621d0404145010808004940500310e82,
  0xf00c43a080831202081887410105f403e0310e82020bd807e04002f401e81887410105d80440310e82,
  0x108080062c042020018a]))) (.fork (.tip (readKept 349 1
  [0x3a0590200098c40304e817e080024d100c83a0640200080c40310e818808001d2020818874101025800f,
  0x6140440310e82020c200820621d0404183880621d035010005700420310e820209c007c040026f100c6,
  0x780621d04041940110080064803e020018e01040c43a080830e01f818874101])) (.tip (readKept 932 1
  [0x2000d3010c0c43a0808176020818874101028c0700310e820203080680621d040405d01180800138014,
  0x20013000c40c43a080820802301887410103c803402000ed010c0c43a08081d60260188741010368028,
  0xf801d01000bc807404002de02401000b3006804002c802301000a3807c0621d0404135011808004d0042,
  0x7404002])))) (.fork (.fork (.tip (readKept 210 1
  [0x1040c43a08080ca02081887410100dc041020002f880608100012807e040003c01f8188741010060007,
  0x410200198])) (.tip (readKept 811 2 [0x1f81000aa007e04001e001f81887410102e0003]))) (.tip
  (readKept 519 1 [0x410310e820203e007c0621d040406200fc0c43a08080c001f818874101016c004])))) (.fork
  (.fork (.fork (.tip (readKept 149 1
  [0x310e820208d8082040020a0208100080008804001e001f810006b80760621d04040b801180800298009,
  0x42020019500f408004a8044])) (.tip (readKept 723 1 [0x1d02fc0800460001]))) (.tip (readKept 410 2
  [0x41020002400f80c43a0808038021010000d8082040002e01e818874101000c005]))) (.fork (.fork (.tip
  (readKept 300 1 [0x1f0188741010570041020013800fc0c43a080826201f01887410103a4004])) (.tip (readKept
  876 2 [0x108080057003a0200131010408004b8003]))) (.tip (readKept 598 1
  [0x4402fc0800088001])))))))))

/-- The pivots of step 35. -/
noncomputable def step35Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 0 190 1 12 [] [])) (.tip (readPivot 152 154 1 (-12) [] [0x4402d00800264001])))
  (.fork (.tip (readPivot 702 807 1 (-12) [0x21018874101012c001] [0x1d02d00800c98001])) (.tip
  (readPivot 160 918 1 (-24) [0x42020012a00fc08003c0002] [0x1100b43a06602001e71d02a00800e54002]))))
  (.fork (.fork (.tip (readPivot 1024 1043 1 72 [] [0x3a05f8100a091d02e00801048002])) (.tip
  (readPivot 370 883 1 (-12) [0x82040021e02081887410103d4002] [0x1d02d00800dc8001]))) (.tip
  (readPivot 611 859 1 (-12) [0x820621d04040ab880609d03041000124002] [0x1d03300800d68001])))) (.fork
  (.fork (.fork (.tip (readPivot 265 616 1 (-12) [] [0x4402d0080099c001])) (.tip (readPivot 953 1034
  2 144 [0x104080039c04102000d900fc080022803a0310e820201e007e0400042021018874101001c006]
  [0x1100d802003bc8806c01001dd1d036008007e0003]))) (.tip (readPivot 122 124 1 12
  [0x1f01887410101f8001] [0x1d033008001ec001]))) (.fork (.fork (.tip (readPivot 68 520 1 (-12) []
  [0x260188741010970001])) (.tip (readPivot 234 237 1 (-12)
  [0x780621d040415c010c08004e003f0310e820209880740621d04040e9010808002d8005]
  [0x3a0480188741010de220150740a8040012d00d00c43a080822001a01887410103f8004]))) (.tip (readPivot 542
  544 1 12 [] []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 12 196 1 (-12) [] [])) (.tip
  (readPivot 361 371 1 24 [0xfc0800418001] [0x1100a83a05402001624402a008005c8002]))) (.fork (.tip
  (readPivot 547 553 1 6 [] [0x44031808008a0001])) (.tip (readPivot 724 840 2 12
  [0x1d0188741010468042020011300fc0c43a080821c01f018874101038c004]
  [0x740b402003473a05401887410104c0002])))) (.fork (.fork (.tip (readPivot 609 857 1 (-12) [] []))
  (.tip (readPivot 680 1004 2 24
  [0xf8080044c0410310e820208700880621d04040e300f8080026620188740c4040009200fc0800220008,
  0x1f01887410104680420200117]
  [0x880661d033010005f8e81200621d0404130880541d0360100040ce819804001f40140188741010384007,
  0x3a06c01001f580b00621d040439c]))) (.tip (readPivot 58 60 1 (-12) [] [])))) (.fork (.fork (.fork
  (.tip (readPivot 766 741 1 (-12) [] [])) (.tip (readPivot 109 939 2 24
  [0x7a0621d04040eb01180c43a08081760260188741010184003]
  [0x3100c43a080a7a2740e00310e82021e89d03600800eaa2017e740bf04010a38805c1d02e0100028c005, 0x1d])))
  (.tip (readPivot 823 564 1 (-12) [] [0x1d02d008008cc001]))) (.fork (.fork (.tip (readPivot 176 469
  1 (-12) [] [0x1d02d00800750001])) (.tip (readPivot 710 712 2 (-24) [0xfc0800518001]
  [0x1100b43a0660200164c402a00800b1c002]))) (.tip (readPivot 180 815 1 (-12) []
  [0x1d02d00800cb8001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 1039 1041 1 12 []
  [])) (.tip (readPivot 87 826 1 12 [0x410310e82020608082040017802081000339d0308080012c004]
  [0xe81b00621d04043263a054010011e9d03600800168003]))) (.fork (.tip (readPivot 563 251 1 12 [] []))
  (.tip (readPivot 107 148 1 12
  [0x8404002d201f01887410105600420310e820208d0088040022601e8188741010438005]
  [0x440240e812008002fc740900310e82020981d0330080024c003])))) (.fork (.fork (.tip (readPivot 768 700
  1 (-12) [] [0x4402d00800aec001])) (.tip (readPivot 225 847 2 (-24)
  [0x887410103dc03d0310e8202078008c04001ba01f0100067c402c8e8154080017001c018874101029800a,
  0x42020014400f808004ae2018c740d2040011b01080c43a080820602081]
  [0x8806c1d02a01000628e818e0621d04050293a07001887410100a4003]))) (.tip (readPivot 536 538 1 (-12)
  [] [0x880661d02d01000f20001])))) (.fork (.fork (.fork (.tip (readPivot 511 524 1 (-12) []
  [0x260188741010088001])) (.tip (readPivot 51 282 1 (-12)
  [0x1f100c23a06102000869d03200c43a08081ea740b80310e8202070808404001200208188741010198006,
  0x4402c8e817408002] [0x110e822000802000ba9d03300800464002]))) (.tip (readPivot 802 966 1 12
  [0x10408002900440310e820202e00820400086021018874101008c004]
  [0x4403300800f1620198740b40400323880661d03901000af8003]))) (.fork (.fork (.tip (readPivot 690 631
  1 24 [] [0x1d036008009d8001])) (.tip (readPivot 221 223 1 (-12)
  [0x84740c204000df01040c43a080818401f81887410102c0e81900621d040409d3a062018874101024c009,
  0x4402f8e817c080028b100b83a05c0200092007c0621d0404119880681d0340100042a201]
  [0x36010009f4e81b00621d04042318874143010c100439e20168740a804000de887412800a01000298007,
  0x3a06c0188741010edce81500621d04043088806c1d]))) (.tip (readPivot 454 461 1 (-4) []
  [0x1d02f00800730001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 19 24 1 (-12) [] [])) (.tip
  (readPivot 722 158 1 6 [] []))) (.fork (.tip (readPivot 495 497 6 72 [0xfc08001ac001]
  [0x2201b0740a804001f28806081008f844032008007c0003])) (.tip (readPivot 28 200 1 12
  [0x840621d040406500fc0800148041020002f880608100012807e040003c01f8188741010060006]
  [0x3a05a01887410107fe2016804001e5100cc3a06602000639d0330080007c004])))) (.fork (.fork (.tip
  (readPivot 848 850 1 12 [] [])) (.tip (readPivot 920 922 1 12 [] []))) (.tip (readPivot 289 291 2
  (-24) [0x4402000b000fc0800210002] [0x740a802002338805401000924402a00800488003])))) (.fork (.fork
  (.fork (.tip (readPivot 526 121 1 (-12) [0x1f8188741010068001] [0x1d033008001e0001])) (.tip
  (readPivot 580 302 1 (-12) [0x1f01887410103a4001] [0x1d033008004b4001]))) (.tip (readPivot 304 171
  1 12 [] [0x1a01887410100a4001]))) (.fork (.fork (.tip (readPivot 77 659 1 12
  [0x7e0621d040405f8805e1d02f0100012c002] [0x740b40200292880541d02a01000168002])) (.tip (readPivot
  432 434 2 (-24)
  [0x84740c40400080010c0c43a08080f002601887410101de2017a740bd040005f3a05a018874101012c00c,
  0x79100be3a05e0200081007804001dd100b83a05b0200060c40310e81a0080014e0230188741010252201,
  0x7a0621d040416e010c0c43a08082]
  [0x32010005a4e817c0621d040505d3a0580188741010174e817c0621d040505a3a058018874101016800c,
  0x7c01f0200993443a0980060080064c740c102011b1880781d032010006c620182740c10401169880641d,
  0x1100bf3a05f82009abc402e0e817008006af10e82]))) (.tip (readPivot 125 127 1 (-12)
  [0x3a06401000549d03200800010002] [0x1d01009d81d02d008001f8002]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 1007 1011 1 12 [] [])) (.tip (readPivot 41 386 1 (-24) []
  [0x1d02a00800604001]))) (.fork (.tip (readPivot 274 293 1 (-24) [] [])) (.tip (readPivot 316 319 1
  (-12) [0x82040030601f018874101057003f020013800fc0c43a080826202101887410103a4005]
  [0xe817c0621d04053783a0580188741010de220198740e40400335880661d03301000a0c004])))) (.fork (.fork
  (.tip (readPivot 421 481 1 12 [] [0x1d03300800780001])) (.tip (readPivot 935 937 1 (-12)
  [0x2101887410103c0001] []))) (.tip (readPivot 1018 1020 1 (-12)
  [0x2054807e04000e401b810003800840400089100c63a05d020002080120621d040400400fc0800004009,
  0x7e040017402101887410102dc0370310e82]
  [0x98740b404001ec8806c01000f51d03600800782201b0740d804001de3a06101008ea1d0340080075000a,
  0x22017e740bf04013b4880441d02201000ed0e818c0621d04053b03a0780188741010ec2201])))) (.fork (.fork
  (.fork (.tip (readPivot 1028 1032 1 (-24) [0x1e818874101000c001] [])) (.tip (readPivot 301 167 1 6
  [] [0x1100b43a05a02000739d03180800298002]))) (.tip (readPivot 699 804 1 (-12)
  [0x440310e820202e00820400086021018874101008c003] [0x740b40200323880661d03901000af8002]))) (.fork
  (.fork (.tip (readPivot 748 750 1 12 [] [])) (.tip (readPivot 337 984 2 24
  [0x310e8202075808404001a601f01887410101840420310e820202e807c040009c0220188741010118008,
  0xfc0c43a080820801f01887410103c8042]
  [0x2401000fc620150740d804003ef3a060818874101460ce81c00621d0404183880661d0330100028c005,
  0x880481d]))) (.tip (readPivot 183 398 1 (-12) [0x1f0188741010104001] [0x1d03300800634001])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 70 80 1 (-12) [] [])) (.tip (readPivot 414 417 2 (-8)
  [0x310e8202079008404001da02101887410103ac03e02000d301040c43a08081760210188741010184007,
  0x23018874101041003e]
  [0x3a01000fbce81e00621d04043d13a060818874101460ce81c00621d04041838804e1d0330100028c008,
  0x900621d04043fe00e00c43a08087f0740c202013ef880541d]))) (.fork (.tip (readPivot 570 576 1 6
  [0x2081000471d0308080012c002] [0x1d033008008f4001])) (.tip (readPivot 832 727 1 12
  [0x82040030e01f018874101057003f020013800f80c43a080820202101887410103a4005]
  [0x3a0610188741014de0e81a00621d04043783a05a010016b1d03600800530004])))) (.fork (.fork (.tip
  (readPivot 65 522 1 12 [0x7c04000700210188741010068002] [0x1d02a008001e0001])) (.tip (readPivot
  382 813 1 (-24) [0x2081887410102e0001] [0x740a8020032c8805a1d02d010000a4002]))) (.tip (readPivot
  312 314 1 12 [0x410310e82020619d02f80800218002] [0x1d033008004e4001])))) (.fork (.fork (.fork
  (.tip (readPivot 202 206 1 12 [] [0x1a0188741010814001])) (.tip (readPivot 982 989 4 (-48)
  [0x20011500d80c43a08081e402501887410103ac03602000d3010c0c43a08081760230188741010184006, 0x54]
  [0x88741014f44e81600621d04043d13a063818874101460ce81c00621d04041838804e1d0270100028c00a,
  0x3a05e82009f8c40240e812008007e3100bd3a06182009f7c40240e81e008007df1009002003dc3a05f01,
  0x1100bd]))) (.tip (readPivot 994 996 1 (-12) [0x1d0270080024c001] []))) (.fork (.fork (.tip
  (readPivot 790 792 1 12 [] [])) (.tip (readPivot 629 644 1 12
  [0x420310e82020ae00740621d040413101040c43a080825c0210188741010404004]
  [0x740900310e82021bd1d02f40c43a080a6f1100cc02002838805a1d02d010004b4004]))) (.tip (readPivot 618
  537 1 24 [0x20810005400820400148022018874101017003f0310e820202c80820400086021018874101008c006]
  [0x2d01000f1620198740b404003233a06c0188741010bd620198740e404002be880661d03901000860005,
  0x880661d])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 2 17 1 12 []
  [0x1d03300800040001])) (.tip (readPivot 332 335 1 6 [0x7e040021401e0188741010274002]
  [0x8804e1d0270100039c001]))) (.fork (.tip (readPivot 79 656 1 (-12)
  [0x42020007300f80c43a08080c9100c83a064020002e00840621d0404043880611d0308100008c005]
  [0x1d03c00c43a080857d100b4020028f880541d036010008e8003])) (.tip (readPivot 844 928 1 (-12)
  [0x2078007e04001ba01f018874101035e2018e740c704000b800fc0c43a0808158022018874101029800e,
  0x3a08082b602101887410105540440310e82020954402f8e817c0800236021018874101040003f0310e82,
  0x2201887410106180450310e82020c000820621d040416700f40c4]
  [0xe8198040073e740f00310e82021ca9d03600800628e817e0621d04050293a04401887410100a4005])))) (.fork
  (.fork (.tip (readPivot 25 205 1 12 [] [0x1d03300800330001])) (.tip (readPivot 250 252 1 (-12)
  [0x3e020012a0108080035c002] [0x220198740b404003ce8805a1d033010006fc002]))) (.tip (readPivot 573
  578 1 12 [] [])))) (.fork (.fork (.fork (.tip (readPivot 128 1025 1 (-24) []
  [0x1d02a00801000001])) (.tip (readPivot 290 294 1 (-12)
  [0x780621d040411a0104080045c042020011300fc0c43a080821c022018874101038c005]
  [0x8805a1d02d010005f8e81500621d0404130880661d02d01000404003]))) (.tip (readPivot 794 798 1 12 []
  [0x880541d02a010000a4001]))) (.fork (.fork (.tip (readPivot 270 279 2 (-24)
  [0xfc0c43a08080a20208188741010114002] [0x1d03600800458001])) (.tip (readPivot 548 318 1 12
  [0x108080042c001] []))) (.tip (readPivot 732 735 2 (-12)
  [0x21018874101027c03f020008f011008001ec003] [0x580310e820210b1d03c0080061c002]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 630 632 1 12 [] [0x1a0188741011060001])) (.tip (readPivot 284 288 1
  (-12) [] [0x26018874101036c001]))) (.fork (.tip (readPivot 477 479 1 (-12) [0x1040800110001]
  [0x1100b43a06602000f04402d00800778002])) (.tip (readPivot 854 368 2 (-48)
  [0x310e820203bc402f0e817808000ea01f018874101019e20182740c1040005f3a064018874101012c015,
  0x7c0621d04040bc8805a1d0360100029c0420310e820204a4402f8e8188080010001f81887410101e0054,
  0xf8080047803e0310e82020844402f8e8170080020401c01000770084040018f100be3a05c020006080,
  0x1100c43a06202000cb008404002f001d81887410105b803e0310e820209f807e0621d040413c]
  [0x3a0b000c0080043d100a83a05402000d8c403c008005be20150740a804001693a05e818874101417400b,
  0x6001802001931d03080c43a080a52a740d00310e820214a9d03c00c43a080847b10e8282020820090f44,
  0x443a09f007c080264d10e82])))) (.fork (.fork (.tip (readPivot 754 756 1 12 [] [])) (.tip
  (readPivot 887 889 2 24 [0x10408004c4001] [0x1100b43a06602001bd4403600800de0002]))) (.tip
  (readPivot 706 709 1 (-12) [] [0x4402d00800b10001])))) (.fork (.fork (.fork (.tip (readPivot 633
  635 1 12 [] [])) (.tip (readPivot 655 145 1 (-12)
  [0xf80c43a0808182021010004a008204000f0022010003b807e0621d040405f8805e1d02f0100012c006]
  [0x88054010014ac40330e81680800525100cc3a05a020011e80b00621d0404169880541d02a01000168007,
  0x140188741010d5ce81500621d0404326]))) (.tip (readPivot 84 625 1 12 []
  [0x740a8020023d8805a1d03301000168002]))) (.fork (.fork (.tip (readPivot 745 83 1 (-12) [] []))
  (.tip (readPivot 590 111 2 8
  [0x2000d300fc0c43a080817601b01887410101840440310e820202e8078040009c022018874101011800f,
  0xc801e010009a0070040022a021018874101041004202000ed00f80c43a08081d601f018874101036804a,
  0x8404002f201e01000b3008804002]
  [0x4f44e81e00621d04043d1880541d03601000550e81820402147100e43a06a02000519d02e008001b8008,
  0x880781d02401000fbe201e07409004003dc3a061818874101]))) (.tip (readPivot 612 614 1 12 []
  [0xe81b00621d04042f5880661d03301000860002])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 977 979 1 (-12) [] [])) (.tip (readPivot 965 369 1 48
  [0x82040018201d0100053807e040010001f018874101012c004] [0x440330e8198080064c01a0188741010a54002])))
  (.fork (.tip (readPivot 78 749 1 24 [] [0x1d03600800bb0001])) (.tip (readPivot 561 565 2 (-12)
  [0x8874101045803e020011301040c43a080821c022018874101038e20178740c404000920104080022000c,
  0x1040c43a08082b401f01000a9807e040029a01f01887410104bc044020012901380c43a080823402101]
  [0x2a0e8150080036f100a83a05402000bf1d03c00c43a0808261100b402000fa880541d02a010003e0007,
  0x440360e81b0080046f100cc3a05a02000f1c4])))) (.fork (.fork (.tip (readPivot 1015 1019 1 12 []
  [0x4403300800fe8001])) (.tip (readPivot 429 624 1 (-24)
  [0x2000cb00fc08002a004102000a4010408001d80440310e820202e0082040008601f018874101008c009,
  0x3f02000fc00fc080033803e]
  [0x1300c43a080851e02c01887410108ea20168740b4040010a00d00c43a080811e02c018874101015c008,
  0x220168740b404003c58805a1d02d01000c8e20198740cc04002be]))) (.tip (readPivot 775 779 1 (-12) []
  [0x4402d00800c28001])))) (.fork (.fork (.fork (.tip (readPivot 597 603 1 (-12) [] [])) (.tip
  (readPivot 253 255 1 12 [] [0x44033008003f8001]))) (.tip (readPivot 905 907 1 12 [] []))) (.fork
  (.fork (.tip (readPivot 120 532 1 (-12) [] [0x1d02d0080084c001])) (.tip (readPivot 336 983 1 12
  [0x3f0310e82020ad807a0621d040412a01080c43a08081e0020818874101035c004] [0x1d03300800f58001])))
  (.tip (readPivot 968 581 1 24 [0xfc0800124001] [0x260188741010a60001]))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 191 209 1 (-12) [] [0x1d02d00800340001])) (.tip (readPivot 272 276 4 12
  [0x22018874101042803e02000d800f008002c2201a0740e0040009d01040800210005]
  [0x3a06c0100119c403600800490e81a00621d04050e73a070018874101039c004]))) (.fork (.tip (readPivot 808
  40 1 6 [] [])) (.tip (readPivot 550 246 1 12
  [0x887410104e220198740d004001318805f9d02fc10004ba2017c740be0400101880621d031010003a400a,
  0x3f020018e01080c43a080830e020818874101061003f0310e82020ba440318e819c08002b801f01]
  [0x3a0a3008608026f0740d80310e82020a61d03040c43a080a25a740c80310e82020969d033008003d4007,
  0x8204026f403001001bd44])))) (.fork (.fork (.tip (readPivot 198 592 1 12 [] [0x440330080093c001]))
  (.tip (readPivot 772 676 1 (-12) [0x42020013e00f8080042c002] []))) (.tip (readPivot 313 324 1 12
  [0xf808002c4001] [0x3a0310e82021141d033008004f0002])))) (.fork (.fork (.fork (.tip (readPivot 81
  623 1 12 [] [])) (.tip (readPivot 873 585 1 12 [0x2081887410103d4001] [0x1a01887410104f0001])))
  (.tip (readPivot 615 827 1 24 [0x7c040010001f810003a807e04000be01e018874101012c004]
  [0x1100a802003c83a06c010019300680621d040429200d00c43a080847a0140188741010168005]))) (.fork (.fork
  (.tip (readPivot 489 493 1 (-12) [] [0x4402d008007b0001])) (.tip (readPivot 627 311 1 (-12)
  [0x43c0370310e8202086807e0621d04040f9880561d02b010003d62019a740cf04000e100f808002c400b,
  0x3a08082e001d018874101055c0460310e82020a300880621d0404140010c0c43a080827c022018874101, 0xe80c4]
  [0x4b1ce81e00621d04042c73a06101887410145d4e81a00621d04041753a06c010009e1d033008004d8007,
  0xe817a0621d040536c3a063018874101]))) (.tip (readPivot 814 816 1 12 [0xfc08003ac001]
  [0x1d0240080060c001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 1042 1044 1 12 []
  [])) (.tip (readPivot 834 232 1 (-12) [0x210188741010274001] [0x1d0330080039c001]))) (.fork (.tip
  (readPivot 466 470 1 (-12) [0x1f018874101001c001] [])) (.tip (readPivot 835 837 1 (-12)
  [0x8805e9d02f4100024c001] [0x4402d00800d10001])))) (.fork (.fork (.tip (readPivot 31 214 1 (-12)
  [0x1040800098001] [])) (.tip (readPivot 278 285 2 12
  [0x1f100c63a06302000869d02580c43a08081ea740a80310e820207080780621d04040d00108080024000a,
  0xc00c43a0808283100b23a05502000a0440304e8182080026402081000944402b0e815808002]
  [0x3a090004008006e510e827c01f02008bac43a098006008002ea740a80310e820209e1d03300800470006,
  0x110e827e01f82009b944]))) (.tip (readPivot 453 455 1 (-12) [] [0x4402d00800718001])))) (.fork
  (.fork (.fork (.tip (readPivot 76 610 1 (-24) [0xfc0800080001]
  [0x1100cc3a05a02001339d02a00800984002])) (.tip (readPivot 971 975 1 (-6) []
  [0x4402e80800f38001]))) (.tip (readPivot 591 593 1 12 [0x1040800130001] [0x4403300800be0001])))
  (.fork (.fork (.tip (readPivot 471 475 1 (-2) [] [0x4402f80800768001])) (.tip (readPivot 557 559 1
  (-12) [0x1d02e0080024c001] []))) (.tip (readPivot 1021 1023 1 12 [0x3a02000e800f808001f8002]
  [0x1100cc02003fe880541d03601000730002]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 216 765 1
  12 [] [])) (.tip (readPivot 231 305 1 (-6) [] [0x1d02e808004c0001]))) (.fork (.tip (readPivot 480
  482 1 12 [0x8c040011401f8100035808c040004201a018874101001c004] [])) (.tip (readPivot 667 936 2 24
  [0x4680360310e8202089c40334e819a080021d100c83a0640200071807c04000f601f81887410101d000f,
  0x308e817c08002b5100c83a06402000ac007c0621d040414d0108080052c03e02001498806b1d0318100,
  0x380310e82020c80084040031a01f018874101062003c0310e82020b4c4]
  [0x2a0100061ce81880621d040517e3a06401887410105fa21d050404404011308874160018010004c000b,
  0x2003a7880541d03601000e7221d05c001004003923a0618188741014d1e20150740d804002808806c1d,
  0x1d030c0c43a080a787100a8])))) (.fork (.fork (.tip (readPivot 61 63 1 12 [] [])) (.tip (readPivot
  908 915 1 (-24) [] [0x8805a1d02d01000e48001]))) (.tip (readPivot 153 157 1 (-4) [] [])))) (.fork
  (.fork (.fork (.tip (readPivot 283 287 1 (-12) [] [0x4402d00800478001])) (.tip (readPivot 555 562
  1 6 [0x3d0310e820209200820621d04040df8805f1d02f81000274003]
  [0x440318e818c080076f100ba02002313a078018874101039c003]))) (.tip (readPivot 1022 491 1 12
  [0x1100ba3a0630200020809c0621d040400401040800004003] [0x1100d83a06c02001da4402d008007a8002])))
  (.fork (.fork (.tip (readPivot 1027 1031 1 (-24) [] [0x1d02a00801018001])) (.tip (readPivot 103
  105 1 (-12)
  [0x8b100bc3a05e020008c00880621d040410a8805f1d02f810003ec03f02000b0880641d03201000274006,
  0xf80c43a08082]
  [0x2d0e8168080076f100b43a0660200119c40330e81980800462740f00310e8202073c402d008001a0005, 0x44])))
  (.tip (readPivot 988 990 1 (-12) [0x4402000a901100800010002]
  [0x740bd02013b0880541d02a01000ec0002]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 43 47 1 (-12) [] [])) (.tip (readPivot 363 365 1 12 [] [0x44033008005b0001]))) (.fork
  (.tip (readPivot 817 315 1 (-6) [] [])) (.tip (readPivot 589 156 1 (-4) [0x1040800600001]
  [0x1d02f0080026c001])))) (.fork (.fork (.tip (readPivot 917 919 1 12 [] [])) (.tip (readPivot 831
  714 1 (-12) [] [0x1d02d00800b24001]))) (.tip (readPivot 227 852 1 (-2) [] [0x1d02f80800d4c001]))))
  (.fork (.fork (.fork (.tip (readPivot 242 35 1 12 [] [])) (.tip (readPivot 784 327 1 (-6) [] [])))
  (.tip (readPivot 810 42 1 6 [] [0x44031808000a4001]))) (.fork (.fork (.tip (readPivot 141 235 1 12
  [] [0x44033008003a8001])) (.tip (readPivot 941 943 1 12
  [0xf008004540420310e8202079007c0621d04040eb0108080034c004]
  [0x2201e0740f004003f1880781d02401000fbce817e0621d04051833a050018874101060c004]))) (.tip (readPivot
  228 853 1 (-2) [0x430310e8202030807e040009c0208188741010118003] []))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 34 762 1 (-12) [] [])) (.tip (readPivot 648 651 1 (-12) []
  [0x2901887410105f8001]))) (.fork (.tip (readPivot 347 350 1 (-12) [] [])) (.tip (readPivot 805 543
  1 24 [0x1f8100040007e04000ea01f018874101012c003]
  [0x440330e81680800791100b43a06602001934402a00800878003])))) (.fork (.fork (.tip (readPivot 596 602
  1 (-12) [0x410310e820202a00780621d0404038880611d03081000068003]
  [0x740cc02002593a05401887410101e0002])) (.tip (readPivot 926 933 2 4
  [0x720621d040412a880611d0308100046c03f0310e8202079c402f4e817a080017001f81887410102b0006,
  0x410310e82020aa00]
  [0x3081000e90e81880621d040431f880661d03301000628e81820621d04050293a07c01887410100a4006,
  0xe81980621d04043ce8805f1d]))) (.tip (readPivot 49 280 1 (-12) [0x108080030c001] [])))) (.fork
  (.fork (.fork (.tip (readPivot 653 403 1 (-12) [] [0x4402d00800648001])) (.tip (readPivot 55 57 1
  12 [] []))) (.tip (readPivot 238 240 1 12 [] [0x1d033008003bc001]))) (.fork (.fork (.tip
  (readPivot 604 267 1 (-12) [0x1f018874101008c001] [0x8806c010015f1d02d00800428002])) (.tip
  (readPivot 647 649 1 (-12) [] [0x1d02d00800a20001]))) (.tip (readPivot 865 102 1 (-12)
  [0x1100c63a0630200078c40310e818808001d201f8188741010258003] [0x1d03300800194001])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readPivot 1045 1047 1 (-12) [] [])) (.tip (readPivot 166 169 1
  (-12) [] []))) (.fork (.tip (readPivot 694 574 1 12 [0x1d0308080012c001] [0x1d033008008f4001]))
  (.tip (readPivot 552 556 1 12
  [0x887410104e220152740a50400131880611d030810004ba20188740c404001018805f1d02f810003a4009,
  0xf80c43a080830e020818874101060c0420310e82020ba4402c8e815408002b802181]
  [0x3600c43a0808506740b4020022b3a0480188741010530e817e0621d040512d3a05001887410104b400a,
  0x1f01009bd443a088006008006f510e826a01c02009bc443a098006008006f0740f00310e820219a9d])))) (.fork
  (.fork (.tip (readPivot 394 400 1 12 [] [])) (.tip (readPivot 343 308 1 (-12)
  [0x4040dc0108080035220178740ba04000cc01080c43a0808186740bc02000863a05d818874101012400e,
  0x4041108805b1d02d010004240460310e82020831d03140c43a08081c4740bc0310e8202070006c0621d,
  0x22012c7409604001368805f1d02f010004cc03a0310e820208f80760621d]
  [0x28b61d03400c43a08082d8740c10201139880781d038010004e6201b0740e404001330040080018800d,
  0x88740b00310e8202162443a0be00f80800530740bc0310e82028b91d02800c43a08082e4740c20310e82,
  0x1d03100c43a080a6d2740e00310e82021b49d02d40c43a080a5]))) (.tip (readPivot 263 431 1 12
  [0x7c040014801f810003b00700621d040405c00f8080010c004]
  [0x2a0e8120080057c01a0188741010a3c0280310e820211d440330e81980800214014018874101015c006,
  0x3a06c0100191c4])))) (.fork (.fork (.fork (.tip (readPivot 525 764 1 12 [] [0x1d03300800bec001]))
  (.tip (readPivot 878 880 1 12 [] []))) (.tip (readPivot 262 430 1 12
  [0x2031007a0621d040406000f80c43a08080bc01f810002780840621d04040318805f1d02f810000a4007,
  0x104080025403f0310e82]
  [0x2d0e813808004b8740c20310e82029099d03400c43a0808427100cc02001ad8805a1d0330100041c006,
  0x8806c010015dc4]))) (.fork (.fork (.tip (readPivot 75 85 1 (-12) [] [0x1d02d00800150001])) (.tip
  (readPivot 143 376 1 (-24)
  [0xf8080025003f0310e8202040007e04000f001e010003b80820621d040405f880611d0308100012c00a,
  0x7e040027802081887410104080430310e8202060807c0621d04040a7]
  [0x3a066020011ec402d0e816808002ee01401887410105a6201b0740d8040005d8806c1d03601000168009,
  0x580310e82021ab9d03c00c43a080864d100cc3a05a020014ac402d0e81980800525100b4]))) (.tip (readPivot
  366 861 1 (-6) [] [0x4402e80800d70001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 14 32 1
  12 [0x208188741010060001] [0x1d02d0080007c001])) (.tip (readPivot 451 856 1 (-12)
  [0x1040c43a080817801f01887410102500340310e820203b80820621d04040673a061018874101012c008,
  0x820621d040410800fc080031e20182740c104000c1]
  [0x740cc0200357887415801601000c98e81500621d040423d3a06c0188741010168004]))) (.fork (.tip
  (readPivot 435 867 1 12 [0x210188741010218001] [0x4403300800d88001])) (.tip (readPivot 441 446 1
  (-24) [0x20012a01300c43a08082360210100081808a04001e0021010006b80560621d04040b80128080029800a,
  0x114080065403f02001800108080059c036]
  [0x7f100a802001bd01600c43a080831401401887410105462018a740c50401029880681d034010000a400c,
  0x880781d02401000f300580310e82021d6c402f8e817c080272b100b03a05802001cac402d0e819808003,
  0x2c0188741010f5a201f8740cc04003ce])))) (.fork (.fork (.tip (readPivot 528 742 1 12 []
  [0x260188741010aec001])) (.tip (readPivot 728 730 1 (-12) [0x1f8188741010460001]
  [0x1d02d00800b64001]))) (.tip (readPivot 502 506 1 12 [0x1100800314042020006800f408000f4003]
  [0x440390e81380800818026018874101101220120740f00400276880541d036010007f0004])))) (.fork (.fork
  (.fork (.tip (readPivot 991 993 1 12 [] [])) (.tip (readPivot 628 879 1 (-12) []
  [0x1d02d00800db8001]))) (.tip (readPivot 115 130 2 24
  [0x1300c43a080813001d01887410102280420310e8202044807c0621d040406b8804e1d0330100001c007,
  0xfc08002ce2015c740ba04000a1] [0x4402fce817e0802331100b83a05c02000cc1d02a00800204003]))) (.fork
  (.fork (.tip (readPivot 459 463 1 6 [] [0x4403180800738001])) (.tip (readPivot 433 437 2 (-24)
  [0x38a20170740b804000e000f0080037003e0310e820206600740621d0404053880659d032c100012400e,
  0x40413600e80c43a080826601e010008f8084040022001e018874101042403e02001068805d9d02ec100,
  0x1d01887410105940460310e82020b180680621d]
  [0x2e00c43a0808530740a802001b4880541d036010005b0e81700621d04050623a0580188741010188007,
  0x1d02a00c43a080861a740bc0310e820294c1d]))) (.tip (readPivot 681 229 1 (-12)
  [0x7e0621d04040b98805f9d02f410002e0002] [0x740cc02000e43a06c01887410100a4002]))))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 462 464 1 (-12) [] [])) (.tip
  (readPivot 711 715 1 (-6) [] []))) (.fork (.tip (readPivot 129 1026 1 (-24)
  [0x8c0621d040403d00fc0800038002] [])) (.tip (readPivot 106 108 1 (-12) [0x8805f1d02f8100024c001]
  [0x4402d008001ac001])))) (.fork (.fork (.tip (readPivot 385 389 1 12 [] [])) (.tip (readPivot 830
  322 2 (-12) [0x480310e82020a0008c0621d040410f880659d032c10003d4003]
  [0x1d03040c43a080a6e4740e00310e82021b91d03300800504003]))) (.tip (readPivot 803 967 1 12
  [0x7e040010001f018874101012c002] [0x440330e8198080064c01a0188741010a54002])))) (.fork (.fork
  (.fork (.tip (readPivot 468 957 1 24 [] [])) (.tip (readPivot 418 420 1 12
  [0xc008004540480310e820207900700621d04040eb0120080034c004]
  [0x1100c33a06182009f8c4030ce817a08027de740cc02001a33a05d018874101460c004]))) (.tip (readPivot 185
  188 1 (-12) [0x110080001c001] []))) (.fork (.fork (.tip (readPivot 972 976 1 (-6) [] [])) (.tip
  (readPivot 345 356 1 (-12)
  [0x4c80420310e8202087807c0621d040410d8805d9d02ec10003d620188740c404000e100f808002c4009,
  0x3e0310e82020ab80820621d040414601040c43a080827c01f818874101]
  [0x4dc8e81c00621d04043723a0480188741010db0e81e00621d04041753a06601000b19d036008004f0006,
  0x3a060818874101]))) (.tip (readPivot 98 582 1 12 [] []))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 5 20 1 12 [] [0x1d0330080004c001])) (.tip (readPivot 281 273 1 12
  [0x1100c43a0620200080c402f0e817808001d201f01887410102d8003] [0x1d03300800440001]))) (.fork (.tip
  (readPivot 606 608 1 (-12) [] [0x1d02a00800bb0001])) (.tip (readPivot 962 964 1 12
  [0xfc0800534001] [0x1100cc02003c3880661d02d0100078c002])))) (.fork (.fork (.tip (readPivot 138 671
  1 (-12) [0xfc0800114001] [])) (.tip (readPivot 326 638 1 (-12)
  [0x8874101049620190740c404001248805d1d02f8100042a2017e740bf04000df3a05a0188741010274006,
  0x440304e817e080028a02101]
  [0x4402d008009f621d04f403d04010e7887411002000e7887415800a01000298004]))) (.tip (readPivot 673 220
  1 12 [] [0x440330080036c001])))) (.fork (.fork (.fork (.tip (readPivot 695 697 1 (-12) [] []))
  (.tip (readPivot 833 891 1 12 [] [0x1d03300800de8001]))) (.tip (readPivot 819 317 1 (-6) []
  [0x1d02e808004f0001]))) (.fork (.fork (.tip (readPivot 199 203 1 12 []
  [0x3a066010006a9d03300800328002])) (.tip (readPivot 684 942 1 8
  [0x1f818874101059c041020015f880609d02fc10002e0003] [0x3a06401001d69d02a00800ab4002]))) (.tip
  (readPivot 586 588 1 12 [] [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 189 7 1
  (-12) [] [])) (.tip (readPivot 93 96 1 (-12) [0x1040800330001] [0x2c0188741010b10001]))) (.fork
  (.tip (readPivot 490 494 1 (-12) [0xd00c43a0808078023018874101001c002] [])) (.tip (readPivot 358
  646 2 (-12)
  [0x20017601080800578042020014500f0080049003e0310e820208c007c040021401a0188741010274007, 0x3f]
  [0x1001a01887410108c620198740b40400128880780100073c40330e8138080014c01a01887410101ac009,
  0x1a0188741010edce817e04025b3100a83a05c020016cc402d0e819808005])))) (.fork (.fork (.tip (readPivot
  806 970 1 12 [] [])) (.tip (readPivot 683 226 2 (-24)
  [0x3a065020008b00940621d04041138805f9d02cc100043a20188740b404000e33a0680188741010248009,
  0x1100c23a06102000a1c402f8e8174080025f100bf3a05f820088d440218e816c0800235100c6]
  [0x291b9d03800c43a080846e740d80310e82020bf443a0a18072080226001001000984402a00800384006,
  0x740c10310e82]))) (.tip (readPivot 438 442 1 6 [0x8805f1d02f81000248001] [0x44031808006e4001]))))
  (.fork (.fork (.fork (.tip (readPivot 769 743 1 (-12) [] [])) (.tip (readPivot 380 568 2 (-12)
  [0x1100c43a0808234020818874101045803e020011301040c43a080821c022018874101038c005]
  [0x4402d008008de2018c740c6040017e3a06c01887410104c0003]))) (.tip (readPivot 1009 945 1 24
  [0x1040800010001] [0x1d02a00800ec0001]))) (.fork (.fork (.tip (readPivot 517 69 1 6
  [0x1f8188741010068001] [0x3a066010003c1d03180800110002])) (.tip (readPivot 951 440 1 12
  [0x210188741010468001] [0x1100b402001b78805d1d02e810005f8002]))) (.tip (readPivot 882 886 1 (-6)
  [] []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 11 29 1 12 [] [0x4403300800070001])) (.tip
  (readPivot 254 777 1 (-6) [0x3a0310e8202085007e0621d04040df880611d03081000274003]
  [0x1100c602003083a06c018874101039c002]))) (.fork (.tip (readPivot 256 260 1 12
  [0x8805f1d02f81000248001] [0x440330080040c001])) (.tip (readPivot 113 427 3 24
  [0xa7100a53a05d82000699d02e80c43a080817601f010005000900621d040407e3a05a0188741010184010,
  0x7408001da740e40310e8202075807c0621d04040ea01300c43a08081d001a0188741010394e817e04021,
  0x4001668805a1d02d0100051c03a0310e8202096c40330e81f8080022a7409c0310e82020794402e8e81,
  0x220168740b4]
  [0x20e61d036008006a805b0310e82028c1c43a09f807e080214710e827001c02000519d024008001ec00c,
  0x1f8c43a09b809208027de01e0188741014f440200310e82021e89d02fc0c43a080a398740a00310e82,
  0x443a099806608027e310e824001002])))) (.fork (.fork (.tip (readPivot 692 758 1 24 [] [])) (.tip
  (readPivot 457 467 1 (-12) [0x410310e82020724402f8e817c08000820220188741010010003]
  [0x740b402001d23a06c0188741010634002]))) (.tip (readPivot 135 505 1 24 [] [0x1d036008007e0001]))))
  (.fork (.fork (.fork (.tip (readPivot 751 89 1 12 [] [0x260188741010984001])) (.tip (readPivot 869
  871 1 12 [0x50020013101080800498002] [0x1d03c00800de8001]))) (.tip (readPivot 257 261 1 12 []
  [0x880661d033010000a4001]))) (.fork (.fork (.tip (readPivot 450 452 1 12 [] [0x440330080070c001]))
  (.tip (readPivot 339 341 1 12
  [0x2000d300fc0c43a080817601e01887410101840420310e820202e807c040009c022018874101011800c,
  0xf80800598042020016400f808004d003c020011500fc0c43a080820801f81887410103ac044]
  [0x360e815008007b8740c10310e82029e89d03800c43a08087a3100b402001548806c1d0360100028c006,
  0x1100d83a05402001f7c4]))) (.tip (readPivot 858 868 1 (-12) [0x1040c43a08081ea0210188741010384002]
  [0x1a01887410104f0001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 1048 1050
  1 (-12) [] [])) (.tip (readPivot 147 151 1 12 [0x208100080008a0621d04040b801080800298003]
  [0x880421d021010000a4001]))) (.fork (.tip (readPivot 239 679 1 3 [] [])) (.tip (readPivot 351 353
  1 12 [0x1f81887410104c4001] [0x1d03300800580001])))) (.fork (.fork (.tip (readPivot 140 142 1 12
  [] [0x1d03300800234001])) (.tip (readPivot 821 824 1 6 [0x7c040021401e0188741010274002]
  [0x230188741010edc03a0310e82021189d02a0080039c003]))) (.tip (readPivot 507 509 2 (-24)
  [0x10408001a0001] [0x1100a83a06c020013b4402a008007f0002])))) (.fork (.fork (.fork (.tip (readPivot
  195 197 1 (-12) [] [])) (.tip (readPivot 786 952 1 6 [0x7c0621d040410a8805e1d02f01000274002]
  [0x1100c602003b73a048018874101039c002]))) (.tip (readPivot 146 150 1 12 [0x4403100800248001]
  [0x4403300800254001]))) (.fork (.fork (.tip (readPivot 510 512 1 (-12) [] [0x1d02d008007fc001]))
  (.tip (readPivot 663 782 1 (-12) [0x3f0310e820207100840621d04040e00104080014c003]
  [0x1100cc020030d8805a1d03301000a60002]))) (.tip (readPivot 472 476 2 (-4) [0x208188741010138001]
  [0x2201887410101ec001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 137 139 1 (-12) []
  [0x1d02d00800228001])) (.tip (readPivot 1006 1010 2 24
  [0x3f0310e820207900820621d04040eb00fc080034c003]
  [0x4402a00800fc620150740d804003ef3a078018874101060c003]))) (.fork (.tip (readPivot 601 264 1 12
  [0xfc0c43a08080c401e818874101018003e0310e820202f007e040009e02101887410100c4005]
  [0x2201b00400577100b43a04e020012e1d03080c43a080a426740d00310e82021099d0330080041c005])) (.tip
  (readPivot 839 973 1 (-24) [0x104080059c0420310e820208d80780621d04040b801080800298004]
  [0x1d02a00800f3220150740a804003958807e1d03f010000a4003])))) (.fork (.fork (.tip (readPivot 271 275
  1 6 [] [0x4403180800448001])) (.tip (readPivot 1003 1005 1 (-12) [0x44020012a00fc080035c002]
  [0x880541d03601000f3a20184740be040031f880631d02e810006fc003]))) (.tip (readPivot 737 740 1 12
  [0x880609d031410002e0001] [0xe817e0621d04050293a05c01887410100a4002])))) (.fork (.fork (.fork
  (.tip (readPivot 213 217 1 (-12) [0x1040800058001] [0x1d02d00800360001])) (.tip (readPivot 486 947
  2 (-48) [0xe808003ac04302000bb01180800184003]
  [0x21f8c402fce817e08027a3100b83a05c02001e89d02f0080460ce8140040030600e018874101028c007,
  0x210188741014fc40500310e82]))) (.tip (readPivot 488 949 1 (-24)
  [0x4402e8e818c080008201d0188741010010002] [0x4402a00800ed0001]))) (.fork (.fork (.tip (readPivot
  620 969 1 12 [] [0x1d03300800f20001])) (.tip (readPivot 352 842 1 6
  [0x208100092008204002140220188741010274003]
  [0x3a054020016c808c0621d0404231880609d0304100439e20190740c804000e78805d1d03181000298005,
  0x1100a8]))) (.tip (readPivot 781 783 1 (-12) [] [])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 72 82 1 (-12) [] [0x1d02d00800144001])) (.tip (readPivot 364 374 1 (-12)
  [0x2181887410103d4001] [0x44033008005d4001]))) (.fork (.tip (readPivot 46 48 1 (-12) []
  [0x1a01887410100c4001])) (.tip (readPivot 639 641 2 24 [0x440308e817c08002b401e8188741010534002]
  [0x110e82e000802001c91d03600800a00002])))) (.fork (.fork (.tip (readPivot 116 118 1 (-12) []
  [0x1d02d008001d4001])) (.tip (readPivot 668 484 1 12 [] [0x1d0330080078c001]))) (.tip (readPivot
  938 940 1 (-12) [0x3c02000a900f00800010002] [0x1100be02013b0880581d03c01000ec0002])))) (.fork
  (.fork (.fork (.tip (readPivot 793 797 1 12 [] [0x4403300800c70001])) (.tip (readPivot 456 458 1
  12 [0x1100c43a080822b100be3a05f0200079440308e818408001d601f018874101034c004]
  [0x2fc0c43a080a7e2740a00310e82021f8c40330080072621d0504041040118388741600180100060c005, 0x1d])))
  (.tip (readPivot 136 1029 1 24 [0x2301887410100f4001] [0x4403600801010001]))) (.fork (.fork (.tip
  (readPivot 956 958 1 (-12) [0x10408001a0001] [0x1d03c008009d8001])) (.tip (readPivot 688 177 1
  (-24) [0x1f010007200880621d040404100c80800010003]
  [0x140188741010ed00580310e82020e91d02400800634003]))) (.tip (readPivot 162 164 2 24
  [0x1040c43a08081760210188741010184002] [0xe81e00621d04043d18805a1d0330100028c002]))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 16 22 1 (-12) [0x41020001201040800044002]
  [0x1d02d008003400340310e820200e1d0330080004c003])) (.tip (readPivot 872 584 1 12
  [0x1f0188741010218001] [0x440330080091c001]))) (.fork (.tip (readPivot 888 892 1 (-6) [] []))
  (.tip (readPivot 292 780 2 (-24)
  [0x88741010458046020011300ec0c43a080821c028018874101038e20190740c8040009201080800220015,
  0x1080c43a080828601f01887410104bc042020012c011008004a40520310e820208d0084040022e02101,
  0x10808006200420200182010808005a40420310e82020ad007c0621d040415801080800540041020014d,
  0xfc080064403c0200190]
  [0x3a04801887410104c2201b0740a80400101880481d024010003e00280310e82020709d03c0080024c00f,
  0x6f100b43a06602000f19d02fc08046de20150740b804001b78805f1d02f810045fa20178740bc040017e,
  0x1100d83a06c02001f5c403c0e81e0080078602c0188741010e700280310e8202140440360e81b008004])))) (.fork
  (.fork (.tip (readPivot 445 449 1 (-6) [] [])) (.tip (readPivot 896 898 1 (-12) [] []))) (.tip
  (readPivot 393 395 1 (-12) [] [0x1d02d00800628001])))) (.fork (.fork (.fork (.tip (readPivot 1033
  1035 1 (-12) [] [])) (.tip (readPivot 501 503 2 12
  [0x108080048004102000e700fc080022803a0310e820201e007e0400042021018874101001c006]
  [0x7e0802813100b83a05c0200204c403600800ef2201b00400775100d802001f88806c1d033010007d8006,
  0x4402fce81]))) (.tip (readPivot 404 406 1 (-12) [0x3a06401000549d03200800010002]
  [0x1d01009d81d02d00800654002]))) (.fork (.fork (.tip (readPivot 513 515 1 12
  [0x208188741010130001] [0x1d03300800808001])) (.tip (readPivot 295 297 1 (-12)
  [0xf80c43a080823001f01887410103ec002] [0x1d02d008004a0001]))) (.tip (readPivot 901 1014 2 24
  [0x900621d04040dd00fc0c43a08081aa01e018874101033c04802000ca3a05b01887410102e0005]
  [0x2801000718e817e0621d040518a3a050018874101062a21d05040410401029887417801e010000a4007,
  0x1d02a00800fd62017e740bf04011c6880501d])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 1036 1038 1 12 [] [])) (.tip (readPivot 439 443 1 6 [0x2081887410102e0001]
  [0x260188741010628001]))) (.fork (.tip (readPivot 504 1037 1 (-72) [0xfc08001a0001]
  [0x580310e82022031d024008009d8002])) (.tip (readPivot 820 822 1 12 [] [0x1d03300800cd4001]))))
  (.fork (.fork (.tip (readPivot 771 703 1 (-12) [0x20818874101008c001] [0x1d03300800af8001])) (.tip
  (readPivot 1000 1002 1 12 [0x220188741010248001] []))) (.tip (readPivot 545 551 1 6 [] []))))
  (.fork (.fork (.fork (.tip (readPivot 531 744 1 12 [] [])) (.tip (readPivot 707 717 2 24
  [0x41020011001040c43a080821201f8100083008404001b80208188741010330005]
  [0x1100d802002cc880541d036010005c8002]))) (.tip (readPivot 799 801 1 12 [] []))) (.fork (.fork
  (.tip (readPivot 117 529 1 (-12) [0x84040007001f0188741010068002]
  [0x740b40200210880661d039010001e0002])) (.tip (readPivot 375 377 1 12
  [0xf80c43a08081c40210188741010124002] [0x220150740a80400298880481d02401000188002]))) (.tip
  (readPivot 729 159 1 6 [] []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 6 8 1 12 []
  [0x26018874101030c001])) (.tip (readPivot 895 383 2 12 [0x1f8188741010438001]
  [0x1d02d008005f8001]))) (.fork (.tip (readPivot 893 168 1 (-6) [] [])) (.tip (readPivot 357 359 1
  12 [0x2101887410104c4001] [0x1d03300800598001])))) (.fork (.fork (.tip (readPivot 621 665 1 (-12)
  [0x1f8188741010124001] [0x1d03300800a60001])) (.tip (readPivot 247 249 2 24
  [0x104080053620188740bc040009200fc0800220003]
  [0x220168740cc04001e388066010007d44036008003e0003]))) (.tip (readPivot 181 1008 1 24 []
  [0x4403600800fbc001])))) (.fork (.fork (.fork (.tip (readPivot 192 194 1 12 [0xfc0800040001] []))
  (.tip (readPivot 97 99 2 24 [0xfc0c43a08081c40208188741010124002]
  [0x1100b43a05a020014c4402a00800188002]))) (.tip (readPivot 134 409 1 24
  [0x880611d02f8100028620168740b4040003c880641d02e0100001c003] [0x4403600800660001]))) (.fork (.fork
  (.tip (readPivot 569 571 1 12 [] [0x1d033008008e8001])) (.tip (readPivot 534 473 2 48
  [0x35c03f0310e820206a80700621d04040cf01100800328e81740621d04040b8880609d030410002b0017,
  0x3a08081fe021010007ec40304e818208001e7100b73a05b820007800900621d04040dd8805e1d02f0100,
  0x350100055003e0310e82020a200840621d040412b8805f9d02fc10004a8e81780621d040411b00f40c4,
  0x3a05b82000b380780621d040416200f80c43a08082bf100ba3a05d02000ad807c0621d04041568806a1d,
  0x8c0621d040417101200c43a08082d7100b7]
  [0x88741014628e81500621d040418a3a0608188741014544e81c00621d04041518874158016010000a4014,
  0x3a06081008ec4403c0e81c008003b1100bf3a05e82008e34402800800718e81200621d040419e3a05e81,
  0x510044040132c887416001801000cb221d04f003c040031f3a05f8188741014ab4e81400621d04042ad,
  0x2a01000fd4e81500621d04043d6887413400d01000f38e81860621d04053ad3a0620188741010e9221d,
  0x880541d]))) (.tip (readPivot 796 800 1 4 [0x880621d04040b8010408002b0002]
  [0x4402f8e8184080063e01a018874101062a2017e740bf04010298805c1d02e010000a4004])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readPivot 9 13 1 (-12) [] [])) (.tip (readPivot 579 885 1 (-12) []
  [0x1d02d00800dd0001]))) (.fork (.tip (readPivot 533 535 1 12 [] [0x4403300800858001])) (.tip
  (readPivot 101 789 2 24
  [0x4300580310e82020854402d8e816c08001f6025018874101037c04102000b0880631d0338100024c014,
  0x310e82020ae80840621d0404145010808004940480310e82020924402f0e8178080023001e018874101,
  0x310e82020bd807e04002f401e81887410105d80440310e82020ba807e04002d401c018874101057803e,
  0x42020018a00f00c43a080831202101887410105f403e]
  [0x32c0c43a080a1ce740d00310e82020739d030c0c43a080a14d100fc3a07e02000359d02a008001a0010,
  0x500621d040428801600c43a08084fb100cc3a05a0200119c40330e81980800462740d80310e82020941d,
  0x380e81c0080076f100903a04802001a21d03600800c50e81880621d04052d93a0700188741010b64e81,
  0x1100c13a06082009dbc4])))) (.fork (.fork (.tip (readPivot 757 759 1 (-12) [] [])) (.tip
  (readPivot 923 925 1 12 [] [0x1d03300800e70001]))) (.tip (readPivot 539 575 1 (-12) []
  [0x8805a1d03301000f14001])))) (.fork (.fork (.fork (.tip (readPivot 268 50 1 (-12) [] [])) (.tip
  (readPivot 413 415 1 (-12) [] [0x1d02d00800678001]))) (.tip (readPivot 90 828 1 12
  [0x208188741010124001] []))) (.fork (.fork (.tip (readPivot 652 499 1 24 [] [0x1d036008007c8001]))
  (.tip (readPivot 640 338 2 (-24)
  [0x7a04002be020818874101055220188740bc040011b8805b9d032410002e0004]
  [0x3a04801000c51d03600800544002]))) (.tip (readPivot 182 388 1 24 [] [0x1d0360080060c001])))))
  (.fork (.fork (.fork (.fork (.tip (readPivot 1030 1049 1 12 [] [0x1d02d00801060001])) (.tip
  (readPivot 914 916 1 (-12) [] []))) (.fork (.tip (readPivot 747 88 1 (-12)
  [0x820621d0404076010808001cc03f020006e01040c43a08080c8740b8020005c8805f1d02f8100008c006, 0x0]
  [0x740d80310e820215f1d02d0080015c002])) (.tip (readPivot 619 56 1 24
  [0x208100840621d04040c801180c43a080814e020810004380840621d0404075880611d0308100012c007,
  0x1f018874101065803f0310e82] [0x1100cc3a05a020014ac402a008000dc002])))) (.fork (.fork (.tip
  (readPivot 73 752 1 24 [] [0x880661d03301000bbc001])) (.tip (readPivot 911 399 1 12
  [0x10808004a8001] [0x8805a1d03301000f38001]))) (.tip (readPivot 863 100 1 (-12) [] [])))) (.fork
  (.fork (.fork (.tip (readPivot 423 425 1 12 [] [])) (.tip (readPivot 719 721 1 12
  [0x41020013100fc0800498002] [0x8805a1d03301000de8001]))) (.tip (readPivot 974 978 1 (-48)
  [0x1080800184001] [0x8806c1d02a01000f44001]))) (.fork (.fork (.tip (readPivot 390 392 1 12 []
  [0x1d0330080061c001])) (.tip (readPivot 997 999 1 (-12)
  [0x8c0621d040411801100c43a08081f601d018874101024c003] []))) (.tip (readPivot 378 566 1 (-6) []
  []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 944 946 1 12 [] [])) (.tip
  (readPivot 654 144 1 (-12)
  [0x1d8042020007300f80c43a08080c9100c83a064020002e00840621d04040438805f1d02f8100008c00a,
  0xf80c43a08081f801f818874101033803e0310e820205400820400118020818874101]
  [0xa3ce81e00400474740900310e820210c1d02a00c43a0808214740b4020008f8806c1d0360100015c009,
  0x740a80310e8202191c43a088002008005ea740d80310e820215f1d0360080]))) (.fork (.tip (readPivot 660
  662 1 (-12) [] [0x1d02d00800a54001])) (.tip (readPivot 331 333 1 12 [0x2081887410104c4001]
  [0x1d03300800530001])))) (.fork (.fork (.tip (readPivot 731 733 1 (-12) [] [0x1d02d00800b70001]))
  (.tip (readPivot 685 689 1 (-4) [0x1f8188741010410001] [0x1100a83a06c02001f79d02f00800ac0002])))
  (.tip (readPivot 360 362 1 (-12) [] [0x4402d008005a4001])))) (.fork (.fork (.fork (.tip (readPivot
  33 761 1 (-12) [0xfc0800098001] [0x8805a010017c4403300800088002])) (.tip (readPivot 788 795 4 24
  [0xe80c43a08082340210100089807e0621d040410e010408001d0004]
  [0x88054010018d00500621d04041878804e1d027010005f8003]))) (.tip (readPivot 704 95 1 6 [] [])))
  (.fork (.fork (.tip (readPivot 753 91 1 12 [0x1d0308080012c001] [0x1d03300800168001])) (.tip
  (readPivot 963 485 1 12 [0xfc0800550001] [0x4402a0e81b008006580260188741010ab4002]))) (.tip
  (readPivot 948 955 1 (-12) [0x1d01887410100f0001] [0x22019804007740260188741010660002]))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 691 412 1 (-24) [] [0x4402a0080066c001])) (.tip (readPivot
  776 258 2 24 [0x3e020011301040c43a080821c022018874101038c003]
  [0x1100cc3a06602000bf4403600800404002]))) (.fork (.tip (readPivot 346 348 1 (-12) []
  [0x1d02d0080056c001])) (.tip (readPivot 233 675 1 (-12) [0x22017c740c204000f501040800198002]
  [0x980621d0404119880661d02d010003a8002])))) (.fork (.fork (.tip (readPivot 594 600 1 (-12)
  [0xf808000b8001] [])) (.tip (readPivot 875 877 2 (-24) [0x3f020014600fc08004f8002]
  [0x1100b43a06602001b74402a00800db0002]))) (.tip (readPivot 444 448 1 (-6) []
  [0x4402e808006fc001])))) (.fork (.fork (.fork (.tip (readPivot 208 211 1 12 []
  [0x2601887410103c8001])) (.tip (readPivot 554 558 1 6 [0x880609d030410004c4001]
  [0x44031808008b4001]))) (.tip (readPivot 419 422 1 12 [0xc00800010001]
  [0x400c43a08087680260188741010778002]))) (.fork (.fork (.tip (readPivot 52 54 1 (-12) [] []))
  (.tip (readPivot 184 186 1 (-12) [0x4202000a901080800010002]
  [0x740bf02013b03a05001001d81d02d008002e4003]))) (.tip (readPivot 959 961 1 (-12) [0xe408003c0001]
  [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 3 18 1 12 [0x1040800024001]
  [0x260188741010030001])) (.tip (readPivot 708 718 1 12 [] []))) (.fork (.tip (readPivot 736 738 1
  12 [] [0x1d03300800b84001])) (.tip (readPivot 929 931 2 (-24)
  [0x2078008404001ba023018874101035e2016c740a804000b801040c43a080815801c0188741010298016,
  0x3a08082a801881887410104aa20184740ca040011b00f00c43a080820001f81887410103cc03f0310e82,
  0x820621d040416701080800588041020015f01100c43a08082b602101000ab00780621d040415500fc0c4,
  0x7c040031801c81887410106180370310e82020c0007c04002e201f01000b580]
  [0xc7ce81e0040055b100cc3a06602000c51d02400800544e818a0621d04050293a07401887410100a400d,
  0x1d21d02a00800e8a201987409c040039f3a05f0188741014e54e81600621d04043953a062018874101,
  0x1100cc3a06602001eb1d03300c43a080879d100be3a05f02])))) (.fork (.fork (.tip (readPivot 599 605 1
  (-12) [] [0x4402d00800970001])) (.tip (readPivot 306 59 1 24
  [0x3a05e018874101038004202000d4880609d02fc100033220190740c404000863a055818874101012400e,
  0x4601e018874101047c03f0310e820208ec402ece817208002120208188741010418e81aa0621d04040e2,
  0x41020014e8805d1d02e810004da2017c740bc040013301200c43a08082]
  [0x89cc40360e81900800273100cc3a0720200099c43a0a3008a08020c402801000311d036008000e800e,
  0x4002983a05e01887410145c8e81400621d04041723a06101887410145b0e81a00621d040416c3a06081,
  0x3a0618188741014da4e816e0621d04052c48874143010c1004a6221d05f007c]))) (.tip (readPivot 391 173 1
  (-12) [] [0x2c0188741010718001])))) (.fork (.fork (.fork (.tip (readPivot 241 243 1 (-12) []
  [0x4402d008003c8001])) (.tip (readPivot 296 299 1 (-12) [0x46020011a0108080038c002]
  [0x340310e820211b808c0621d040417e8806c1d02a010004c0003]))) (.tip (readPivot 426 428 1 (-12)
  [0x3a05c01000549d02e00800010002] [0x1180804ec0001]))) (.fork (.fork (.tip (readPivot 224 846 1
  (-12) [] [0x1d02d00800d34001])) (.tip (readPivot 927 934 6 12
  [0x4040da0120080034c0430310e820205d807e0621d04040a300b80c43a08080c2023018874101017400e,
  0x200147012008004540460310e820208200780621d04040f2011808003b40410310e820207580740621d,
  0x3e02001660118080059003a]
  [0x2201000fbe20150740a804003aa3a062818874101460ce81a00621d0404183880721d0390100028c007,
  0x880541d02a01000fc620182740bf04013ef8807c1d]))) (.tip (readPivot 1013 1017 1 (-4)
  [0x7c04001ca01e818874101034c002] [0x1100bc3a05e02001ff4403100800fe0002]))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 26 518 1 (-12) [] [0x4402d00800814001])) (.tip (readPivot 367 874 2 12
  [0x41020011001040c43a080821201f8100083008404001b80208188741010330005]
  [0x3a04802001b4c40304e81820802589100c83a06402001624402a0e81b008002e401401887410104e4005,
  0x11009c]))) (.tip (readPivot 899 1012 1 12 [] []))) (.fork (.fork (.tip (readPivot 266 617 1
  (-12) [] [])) (.tip (readPivot 669 686 1 12 [0x7e0621d0404154880609d02fc10002e0002]
  [0x4403300800ab4001]))) (.tip (readPivot 902 904 1 (-12) [] [])))) (.fork (.fork (.fork (.tip
  (readPivot 514 66 1 6 [0x2081887410100d0001]
  [0x4402d0e8168080040a740cc0310e820206c1d03180800104003])) (.tip (readPivot 92 94 1 (-12)
  [0x21018874101029c001] [0x1d02d00800174001]))) (.tip (readPivot 787 791 1 (-3) []
  [0x4402f40800c58001]))) (.fork (.fork (.tip (readPivot 496 500 1 4 [0xf808000f4001]
  [0x1f0188741010648001])) (.tip (readPivot 855 862 1 (-12)
  [0x6e00840621d04040cc010408003000410310e820205580940621d04040538805e1d02f81000124011,
  0x20011f010408004400430310e8202084807c040020d100bb3a05c820007144034ce81ae08001c002101,
  0xfc08005f804a0310e82020b2807c0621d040416301500c43a080826c01f81887410104cc042]
  [0x20740f00400172880661d02d010005b00280310e820209c80680621d04041333a061818874101418800d,
  0x3040804b12201e0740e004002c43a0608188741014a60e81c00621d04042988805a1d033010006d2201,
  0x11009c3a04202001b4c402d0e819808006b4740c30310e82029869d]))) (.tip (readPivot 985 987 1 (-12)
  [0x1f81887410103c0001] []))))))))))

end KnightMoveScan

end Knot
