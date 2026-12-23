/-
Data of the scan of the diagram with 38 crossings, part 19.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data18

/-!
# Data of the scan of the counterexample, part 19

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 31 to 32 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 31. -/
noncomputable def step31 : Step where
  points := [60, 63]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1d7ef9e04])) (.tip ([0x3a7ef9e04]))) (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3e7ef9e04])))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip
    ([0x3a7ef9e04])))) (.fork (.fork (.fork (.tip ([0x1d7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip
    ([0x1b7ef9e04]))) (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip
    ([0x3e7ef9e04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04])))
    (.tip ([0x3a7ef9e04]))) (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip
    ([0x3a7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip
    ([0x3a7ef9e04]))) (.fork (.fork (.tip ([0x1b7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip
    ([0x3a7ef9e04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x3e7ef9e04])))) (.fork (.fork (.tip
    ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04])))) (.fork (.fork (.fork (.tip
    ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip
    ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip
    ([0x3a7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04])))) (.fork (.fork (.fork (.tip
    ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip
    ([0x1b7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3a7ef9e04])))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip
    ([0x3e7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip
    ([0x3a7ef9e04]))) (.fork (.fork (.tip ([0x1d7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip
    ([0x3a7ef9e04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d7ef9e04])) (.tip ([0x3a7ef9e04])))
    (.tip ([0x1b7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip
    ([0x3a7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x1d7ef9e04]))) (.tip
    ([0x3a7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x1d7ef9e04]))) (.tip
    ([0x3a7ef9e04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x1b7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip ([0x1d7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3a7ef9e04]))
    (.tip ([0x3e7ef9e04]))) (.tip ([0x1b7ef9e04]))) (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x1b7ef9e04])))) (.fork (.fork (.fork (.tip ([0x1b7ef9e04])) (.tip
    ([0x1d7ef9e04]))) (.tip ([0x1d7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.fork (.tip ([0x1b7ef9e04])) (.tip
    ([0x3a7ef9e04])))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip
    ([0x3e7ef9e04])))) (.fork (.fork (.fork (.tip ([0x1d7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip
    ([0x1d7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip
    ([0x3a7ef9e04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04])))
    (.tip ([0x3a7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip
    ([0x3a7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip
    ([0x3e7ef9e04]))) (.fork (.fork (.tip ([0x1b7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip
    ([0x3a7ef9e04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b7ef9e04])) (.tip
    ([0x1b7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip ([0x1d7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x1b7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x1b7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3a7ef9e04]))
    (.tip ([0x3a7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x1d7ef9e04]))) (.tip ([0x1b7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x1b7ef9e04]))) (.fork (.fork (.tip ([0x1b7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3a7ef9e04])) (.tip ([0x1d7ef9e04]))) (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))))
    (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3e7ef9e04])))) (.fork
    (.fork (.fork (.tip ([0x1d7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x1b7ef9e04]))) (.fork
    (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1d7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04]))) (.fork
    (.fork (.tip ([0x1b7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x1b7ef9e04])))) (.fork (.fork
    (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x1d7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork
    (.tip ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x1b7ef9e04]))) (.fork
    (.fork (.tip ([0x1b7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04])))) (.fork (.fork
    (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork
    (.tip ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))) (.fork (.fork
    (.tip ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04])))) (.fork (.fork (.fork
    (.tip ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x1b7ef9e04]))) (.fork (.fork (.tip
    ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3e7ef9e04]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x3e7ef9e04]))) (.fork (.tip
    ([0x1b7ef9e04])) (.tip ([0x3a7ef9e04])))) (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x3e7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x1d7ef9e04]))) (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3a7ef9e04]))
    (.tip ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))) (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x1d7ef9e04]))))
    (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3e7ef9e04])))) (.fork
    (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork
    (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x1b7ef9e04]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1d7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04]))) (.fork
    (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x1d7ef9e04]))) (.tip ([0x3e7ef9e04])))) (.fork (.fork
    (.fork (.tip ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))) (.fork (.fork
    (.tip ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1d7ef9e04])) (.tip ([0x3e7ef9e04]))) (.fork (.tip
    ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04])))) (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x1d7ef9e04]))) (.tip ([0x1b7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d7ef9e04]))
    (.tip ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x1b7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x1b7ef9e04]))) (.fork (.fork (.tip ([0x1b7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip
    ([0x1d7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04])))) (.fork (.fork (.fork (.tip
    ([0x1b7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))) (.fork (.fork (.tip
    ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3a7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip
    ([0x3e7ef9e04])) (.tip ([0x1d7ef9e04]))) (.tip ([0x3a7ef9e04])))) (.fork (.fork (.fork (.tip
    ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))) (.fork (.fork (.tip
    ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x3e7ef9e04]))) (.fork (.tip
    ([0x1b7ef9e04])) (.tip ([0x3a7ef9e04])))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7ef9e04]))
    (.tip ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x3e7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x1b7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04]))) (.fork (.fork (.tip
    ([0x3a7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04])))) (.fork (.fork (.fork (.tip
    ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))) (.fork (.fork (.tip
    ([0x3e7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x1b7ef9e04]))) (.fork (.fork (.tip
    ([0x3a7ef9e04])) (.tip ([0x1d7ef9e04]))) (.tip ([0x3e7ef9e04])))) (.fork (.fork (.fork (.tip
    ([0x3e7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x1d7ef9e04]))) (.fork (.fork (.tip
    ([0x1b7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip ([0x3e7ef9e04]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.fork (.tip ([0x1b7ef9e04])) (.tip
    ([0x1d7ef9e04])))) (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip
    ([0x3a7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x1d7ef9e04]))) (.tip
    ([0x1b7ef9e04]))) (.fork (.fork (.tip ([0x1b7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip
    ([0x1b7ef9e04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d7ef9e04])) (.tip ([0x3a7ef9e04])))
    (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip ([0x3a7ef9e04]))) (.tip
    ([0x3e7ef9e04])))) (.fork (.fork (.fork (.tip ([0x1b7ef9e04])) (.tip ([0x3e7ef9e04]))) (.tip
    ([0x3a7ef9e04]))) (.fork (.fork (.tip ([0x1b7ef9e04])) (.tip ([0x1d7ef9e04]))) (.tip
    ([0x3a7ef9e04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x3a7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x1d7ef9e04]))) (.tip ([0x3e7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x1b7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3e7ef9e04]))
    (.tip ([0x3e7ef9e04]))) (.tip ([0x1b7ef9e04]))) (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x1d7ef9e04]))) (.tip ([0x3a7ef9e04])))) (.fork (.fork (.fork (.tip ([0x3e7ef9e04])) (.tip
    ([0x3e7ef9e04]))) (.tip ([0x3e7ef9e04]))) (.fork (.fork (.tip ([0x3a7ef9e04])) (.tip
    ([0x3a7ef9e04]))) (.tip ([0x3a7ef9e04])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1d7efde04])) (.tip ([0x3a7efde04]))) (.fork (.tip
    ([0x3f7efde04])) (.tip ([0x3f7efde04])))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x3a7efde04])))) (.fork (.fork (.fork (.tip ([0x1d7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x1b7efde04]))) (.fork (.fork (.tip ([0x3a7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3f7efde04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7efde04]))
    (.tip ([0x3f7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork (.tip ([0x3a7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3a7efde04])))) (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork (.tip ([0x1b7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3a7efde04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.fork (.tip ([0x3a7efde04])) (.tip ([0x3f7efde04]))))
    (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3a7efde04])))) (.fork
    (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3f7efde04]))) (.fork
    (.fork (.tip ([0x3f7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x3f7efde04]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1d7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3f7efde04]))) (.fork
    (.fork (.tip ([0x3a7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x3f7efde04])))) (.fork (.fork
    (.fork (.tip ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3f7efde04]))) (.fork (.fork
    (.tip ([0x1b7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3a7efde04]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.fork (.tip
    ([0x3f7efde04])) (.tip ([0x3a7efde04])))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3f7efde04])))) (.fork (.fork (.fork (.tip ([0x3a7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork (.tip ([0x1d7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x3a7efde04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d7efde04]))
    (.tip ([0x3a7efde04]))) (.tip ([0x1b7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x3a7efde04])))) (.fork (.fork (.fork (.tip ([0x3a7efde04])) (.tip
    ([0x1d7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x1d7efde04]))) (.tip ([0x3a7efde04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3f7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork (.tip
    ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x1b7efde04])))) (.fork (.fork (.fork (.tip
    ([0x3f7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x3f7efde04]))) (.fork (.fork (.tip
    ([0x1d7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x3f7efde04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3a7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x1b7efde04]))) (.fork (.fork (.tip
    ([0x3a7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x1b7efde04])))) (.fork (.fork (.fork (.tip
    ([0x1b7efde04])) (.tip ([0x1d7efde04]))) (.tip ([0x1d7efde04]))) (.fork (.fork (.tip
    ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3a7efde04])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.fork (.tip
    ([0x1b7efde04])) (.tip ([0x3a7efde04])))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x3f7efde04])))) (.fork (.fork (.fork (.tip ([0x1d7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x1d7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3a7efde04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7efde04]))
    (.tip ([0x3f7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3a7efde04])))) (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x3f7efde04]))) (.fork (.fork (.tip ([0x1b7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3a7efde04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b7efde04])) (.tip ([0x1b7efde04]))) (.tip ([0x3f7efde04]))) (.fork (.fork (.tip
    ([0x1d7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x1b7efde04])))) (.fork (.fork (.fork (.tip
    ([0x3f7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x1b7efde04]))) (.fork (.fork (.tip
    ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3a7efde04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3f7efde04]))) (.fork (.fork (.tip
    ([0x3a7efde04])) (.tip ([0x1d7efde04]))) (.tip ([0x1b7efde04])))) (.fork (.fork (.fork (.tip
    ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x1b7efde04]))) (.fork (.fork (.tip
    ([0x1b7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3a7efde04]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x1d7efde04]))) (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3f7efde04])))) (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip
    ([0x3f7efde04])))) (.fork (.fork (.fork (.tip ([0x1d7efde04])) (.tip ([0x3f7efde04]))) (.tip
    ([0x1b7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip ([0x3f7efde04]))) (.tip
    ([0x3f7efde04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d7efde04])) (.tip ([0x3f7efde04])))
    (.tip ([0x3a7efde04]))) (.fork (.fork (.tip ([0x1b7efde04])) (.tip ([0x3f7efde04]))) (.tip
    ([0x1b7efde04])))) (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip ([0x1d7efde04]))) (.tip
    ([0x3f7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip ([0x3f7efde04]))) (.tip
    ([0x3a7efde04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x1b7efde04]))) (.fork (.fork (.tip ([0x1b7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x3a7efde04])))) (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3f7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x3a7efde04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3a7efde04]))
    (.tip ([0x3a7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x3a7efde04])))) (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x1b7efde04]))) (.fork (.fork (.tip ([0x3a7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3f7efde04]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3a7efde04])) (.tip ([0x3f7efde04]))) (.fork (.tip ([0x1b7efde04])) (.tip
    ([0x3a7efde04])))) (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip
    ([0x3f7efde04])))) (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.tip
    ([0x1d7efde04]))) (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3f7efde04]))) (.tip
    ([0x3a7efde04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3f7efde04])))
    (.tip ([0x3f7efde04]))) (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3f7efde04]))) (.tip
    ([0x3f7efde04])))) (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip ([0x3f7efde04]))) (.tip
    ([0x3f7efde04]))) (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3f7efde04]))) (.tip
    ([0x3a7efde04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3f7efde04]))) (.fork (.tip ([0x3a7efde04])) (.tip ([0x1d7efde04])))) (.fork (.fork (.tip
    ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3f7efde04])))) (.fork (.fork (.fork (.tip
    ([0x3a7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x3f7efde04]))) (.fork (.fork (.tip
    ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x1b7efde04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork (.tip
    ([0x3a7efde04])) (.tip ([0x1d7efde04]))) (.tip ([0x3f7efde04])))) (.fork (.fork (.fork (.tip
    ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork (.tip
    ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3a7efde04]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1d7efde04])) (.tip ([0x3f7efde04]))) (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3f7efde04])))) (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x1d7efde04]))) (.tip
    ([0x1b7efde04])))) (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.tip
    ([0x3f7efde04]))) (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip
    ([0x3a7efde04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d7efde04])) (.tip ([0x3a7efde04])))
    (.tip ([0x3a7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip ([0x3f7efde04]))) (.tip
    ([0x1b7efde04])))) (.fork (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3f7efde04]))) (.tip
    ([0x1b7efde04]))) (.fork (.fork (.tip ([0x1b7efde04])) (.tip ([0x3f7efde04]))) (.tip
    ([0x3f7efde04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3a7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3f7efde04]))) (.fork (.fork (.tip ([0x1d7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3a7efde04])))) (.fork (.fork (.fork (.tip ([0x1b7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork (.tip ([0x3a7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3a7efde04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3a7efde04]))
    (.tip ([0x3f7efde04]))) (.tip ([0x3f7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x1d7efde04]))) (.tip ([0x3a7efde04])))) (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x3a7efde04])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3a7efde04])) (.tip ([0x3f7efde04]))) (.fork (.tip ([0x1b7efde04])) (.tip
    ([0x3a7efde04])))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.tip
    ([0x3a7efde04])))) (.fork (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip
    ([0x3a7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.tip
    ([0x3a7efde04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7efde04])) (.tip ([0x3f7efde04])))
    (.tip ([0x3f7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.tip
    ([0x3f7efde04])))) (.fork (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip
    ([0x1b7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip ([0x3f7efde04]))) (.tip
    ([0x3a7efde04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork (.tip ([0x3a7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x3f7efde04])))) (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3f7efde04]))) (.tip ([0x3a7efde04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7efde04]))
    (.tip ([0x3a7efde04]))) (.tip ([0x1b7efde04]))) (.fork (.fork (.tip ([0x3a7efde04])) (.tip
    ([0x1d7efde04]))) (.tip ([0x3f7efde04])))) (.fork (.fork (.fork (.tip ([0x3f7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x1d7efde04]))) (.fork (.fork (.tip ([0x1b7efde04])) (.tip
    ([0x3a7efde04]))) (.tip ([0x3f7efde04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.fork (.tip ([0x1b7efde04])) (.tip ([0x1d7efde04]))))
    (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3a7efde04])))) (.fork
    (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x1d7efde04]))) (.tip ([0x1b7efde04]))) (.fork
    (.fork (.tip ([0x1b7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x1b7efde04]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1d7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3f7efde04]))) (.fork
    (.fork (.tip ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3f7efde04])))) (.fork (.fork
    (.fork (.tip ([0x1b7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x3a7efde04]))) (.fork (.fork
    (.tip ([0x1b7efde04])) (.tip ([0x1d7efde04]))) (.tip ([0x3a7efde04])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3a7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x3a7efde04]))) (.fork
    (.fork (.tip ([0x3f7efde04])) (.tip ([0x1d7efde04]))) (.tip ([0x3f7efde04])))) (.fork (.fork
    (.fork (.tip ([0x3f7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x1b7efde04]))) (.fork (.fork
    (.tip ([0x3f7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3a7efde04]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3f7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x1b7efde04]))) (.fork (.fork
    (.tip ([0x3f7efde04])) (.tip ([0x1d7efde04]))) (.tip ([0x3a7efde04])))) (.fork (.fork (.fork
    (.tip ([0x3f7efde04])) (.tip ([0x3f7efde04]))) (.tip ([0x3f7efde04]))) (.fork (.fork (.tip
    ([0x3a7efde04])) (.tip ([0x3a7efde04]))) (.tip ([0x3a7efde04]))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 608)) (.fork (.tip 310) (.tip 916))) (.fork (.fork (.tip 154) (.tip 765)) (.tip 460)))
    (.fork (.fork (.fork (.tip 74) (.tip 688)) (.tip 386)) (.fork (.fork (.tip 232) (.tip 840))
    (.tip 537)))) (.fork (.fork (.fork (.fork (.tip 38) (.tip 647)) (.tip 348)) (.fork (.fork (.tip
    193) (.tip 801)) (.tip 499))) (.fork (.fork (.fork (.tip 113) (.tip 727)) (.tip 423)) (.fork
    (.fork (.tip 272) (.tip 879)) (.tip 573))))) (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip
    627)) (.fork (.tip 330) (.tip 935))) (.fork (.fork (.tip 174) (.tip 783)) (.tip 480))) (.fork
    (.fork (.fork (.tip 92) (.tip 707)) (.tip 403)) (.fork (.fork (.tip 251) (.tip 859)) (.tip
    555)))) (.fork (.fork (.fork (.fork (.tip 56) (.tip 668)) (.tip 367)) (.fork (.fork (.tip 213)
    (.tip 821)) (.tip 518))) (.fork (.fork (.fork (.tip 133) (.tip 747)) (.tip 442)) (.fork (.fork
    (.tip 291) (.tip 899)) (.tip 590)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip
    618)) (.fork (.tip 319) (.tip 925))) (.fork (.fork (.tip 165) (.tip 775)) (.tip 470))) (.fork
    (.fork (.fork (.tip 83) (.tip 697)) (.tip 394)) (.fork (.fork (.tip 242) (.tip 849)) (.tip
    546)))) (.fork (.fork (.fork (.fork (.tip 48) (.tip 659)) (.tip 358)) (.fork (.fork (.tip 203)
    (.tip 810)) (.tip 509))) (.fork (.fork (.fork (.tip 124) (.tip 737)) (.tip 433)) (.fork (.fork
    (.tip 281) (.tip 889)) (.tip 581))))) (.fork (.fork (.fork (.fork (.fork (.tip 28) (.tip 637))
    (.tip 339)) (.fork (.fork (.tip 183) (.tip 792)) (.tip 490))) (.fork (.fork (.fork (.tip 102)
    (.tip 717)) (.tip 413)) (.fork (.fork (.tip 262) (.tip 869)) (.tip 564)))) (.fork (.fork (.fork
    (.fork (.tip 65) (.tip 677)) (.tip 377)) (.fork (.fork (.tip 221) (.tip 830)) (.tip 529)))
    (.fork (.fork (.fork (.tip 143) (.tip 755)) (.tip 451)) (.fork (.fork (.tip 300) (.tip 907))
    (.tip 599))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip 613)) (.fork
    (.tip 315) (.tip 921))) (.fork (.fork (.tip 159) (.tip 770)) (.tip 465))) (.fork (.fork (.fork
    (.tip 79) (.tip 693)) (.tip 390)) (.fork (.fork (.tip 236) (.tip 845)) (.tip 542)))) (.fork
    (.fork (.fork (.fork (.tip 43) (.tip 653)) (.tip 353)) (.fork (.fork (.tip 197) (.tip 806))
    (.tip 504))) (.fork (.fork (.fork (.tip 119) (.tip 732)) (.tip 428)) (.fork (.fork (.tip 276)
    (.tip 884)) (.tip 577))))) (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 632)) (.tip 334))
    (.fork (.fork (.tip 179) (.tip 787)) (.tip 485))) (.fork (.fork (.fork (.tip 96) (.tip 712))
    (.tip 409)) (.fork (.fork (.tip 256) (.tip 864)) (.tip 560)))) (.fork (.fork (.fork (.fork (.tip
    60) (.tip 673)) (.tip 372)) (.fork (.fork (.tip 217) (.tip 826)) (.tip 524))) (.fork (.fork
    (.fork (.tip 138) (.tip 751)) (.tip 447)) (.fork (.fork (.tip 296) (.tip 903)) (.tip 594))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip 623)) (.fork (.tip 325) (.tip 930)))
    (.fork (.fork (.tip 170) (.tip 779)) (.tip 475))) (.fork (.fork (.fork (.tip 88) (.tip 702))
    (.tip 399)) (.fork (.fork (.tip 246) (.tip 854)) (.tip 550)))) (.fork (.fork (.fork (.fork (.tip
    52) (.tip 663)) (.tip 362)) (.fork (.fork (.tip 209) (.tip 816)) (.tip 513))) (.fork (.fork
    (.fork (.tip 128) (.tip 742)) (.tip 437)) (.fork (.fork (.tip 286) (.tip 894)) (.tip 586)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 642)) (.tip 344)) (.fork (.fork (.tip 188)
    (.tip 796)) (.tip 494))) (.fork (.fork (.fork (.tip 107) (.tip 722)) (.tip 418)) (.fork (.fork
    (.tip 266) (.tip 874)) (.tip 569)))) (.fork (.fork (.fork (.fork (.tip 69) (.tip 683)) (.tip
    382)) (.fork (.fork (.tip 226) (.tip 835)) (.tip 533))) (.fork (.fork (.fork (.tip 148) (.tip
    759)) (.tip 455)) (.fork (.fork (.tip 306) (.tip 912)) (.tip 603)))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip 610)) (.fork (.tip 313) (.tip 919))) (.fork
    (.fork (.tip 157) (.tip 768)) (.tip 462))) (.fork (.fork (.fork (.tip 76) (.tip 691)) (.tip
    388)) (.fork (.fork (.tip 234) (.tip 842)) (.tip 540)))) (.fork (.fork (.fork (.fork (.tip 41)
    (.tip 650)) (.tip 350)) (.fork (.fork (.tip 195) (.tip 803)) (.tip 501))) (.fork (.fork (.fork
    (.tip 116) (.tip 729)) (.tip 425)) (.fork (.fork (.tip 274) (.tip 881)) (.tip 575))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 21) (.tip 629)) (.fork (.tip 332) (.tip 938))) (.fork (.fork
    (.tip 176) (.tip 785)) (.tip 482))) (.fork (.fork (.fork (.tip 94) (.tip 709)) (.tip 406))
    (.fork (.fork (.tip 254) (.tip 862)) (.tip 558)))) (.fork (.fork (.fork (.fork (.tip 58) (.tip
    670)) (.tip 370)) (.fork (.fork (.tip 215) (.tip 824)) (.tip 521))) (.fork (.fork (.fork (.tip
    135) (.tip 749)) (.tip 445)) (.fork (.fork (.tip 293) (.tip 901)) (.tip 592)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 12) (.tip 620)) (.fork (.tip 322) (.tip 927))) (.fork (.fork
    (.tip 168) (.tip 777)) (.tip 473))) (.fork (.fork (.fork (.tip 85) (.tip 700)) (.tip 396))
    (.fork (.fork (.tip 244) (.tip 852)) (.tip 548)))) (.fork (.fork (.fork (.fork (.tip 50) (.tip
    661)) (.tip 360)) (.fork (.fork (.tip 206) (.tip 813)) (.tip 511))) (.fork (.fork (.fork (.tip
    126) (.tip 739)) (.tip 435)) (.fork (.fork (.tip 284) (.tip 891)) (.tip 583))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 31) (.tip 640)) (.tip 341)) (.fork (.fork (.tip 186) (.tip 794))
    (.tip 492))) (.fork (.fork (.fork (.tip 105) (.tip 720)) (.tip 416)) (.fork (.fork (.tip 264)
    (.tip 872)) (.tip 567)))) (.fork (.fork (.fork (.fork (.tip 67) (.tip 680)) (.tip 379)) (.fork
    (.fork (.tip 223) (.tip 833)) (.tip 531))) (.fork (.fork (.fork (.tip 145) (.tip 757)) (.tip
    453)) (.fork (.fork (.tip 303) (.tip 909)) (.tip 601))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 7) (.tip 615)) (.fork (.tip 317) (.tip 923))) (.fork (.fork (.tip 162) (.tip
    773)) (.tip 468))) (.fork (.fork (.fork (.tip 81) (.tip 695)) (.tip 392)) (.fork (.fork (.tip
    239) (.tip 847)) (.tip 544)))) (.fork (.fork (.fork (.fork (.tip 46) (.tip 656)) (.tip 355))
    (.fork (.fork (.tip 200) (.tip 808)) (.tip 506))) (.fork (.fork (.fork (.tip 122) (.tip 735))
    (.tip 431)) (.fork (.fork (.tip 278) (.tip 886)) (.tip 579))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 26) (.tip 634)) (.tip 337)) (.fork (.fork (.tip 181) (.tip 789)) (.tip 487)))
    (.fork (.fork (.fork (.tip 99) (.tip 715)) (.tip 411)) (.fork (.fork (.tip 259) (.tip 866))
    (.tip 562)))) (.fork (.fork (.fork (.fork (.tip 62) (.tip 675)) (.tip 375)) (.fork (.fork (.tip
    219) (.tip 828)) (.tip 526))) (.fork (.fork (.fork (.tip 140) (.tip 753)) (.tip 449)) (.fork
    (.fork (.tip 298) (.tip 905)) (.tip 596)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    16) (.tip 625)) (.fork (.tip 328) (.tip 933))) (.fork (.fork (.tip 172) (.tip 781)) (.tip 478)))
    (.fork (.fork (.fork (.tip 90) (.tip 705)) (.tip 401)) (.fork (.fork (.tip 249) (.tip 857))
    (.tip 553)))) (.fork (.fork (.fork (.fork (.tip 54) (.tip 666)) (.tip 364)) (.fork (.fork (.tip
    211) (.tip 819)) (.tip 515))) (.fork (.fork (.fork (.tip 131) (.tip 744)) (.tip 440)) (.fork
    (.fork (.tip 289) (.tip 897)) (.tip 588))))) (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip
    644)) (.tip 346)) (.fork (.fork (.tip 190) (.tip 799)) (.tip 496))) (.fork (.fork (.fork (.tip
    110) (.tip 724)) (.tip 421)) (.fork (.fork (.tip 269) (.tip 877)) (.tip 571)))) (.fork (.fork
    (.fork (.fork (.tip 71) (.tip 685)) (.tip 384)) (.fork (.fork (.tip 229) (.tip 838)) (.tip
    535))) (.fork (.fork (.fork (.tip 151) (.tip 762)) (.tip 457)) (.fork (.fork (.tip 308) (.tip
    914)) (.tip 606))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1)
    (.tip 609)) (.fork (.tip 311) (.tip 917))) (.fork (.fork (.tip 155) (.tip 766)) (.tip 461)))
    (.fork (.fork (.fork (.tip 75) (.tip 689)) (.tip 387)) (.fork (.fork (.tip 233) (.tip 841))
    (.tip 538)))) (.fork (.fork (.fork (.fork (.tip 39) (.tip 648)) (.tip 349)) (.fork (.fork (.tip
    194) (.tip 802)) (.tip 500))) (.fork (.fork (.fork (.tip 114) (.tip 728)) (.tip 424)) (.fork
    (.fork (.tip 273) (.tip 880)) (.tip 574))))) (.fork (.fork (.fork (.fork (.fork (.tip 19) (.tip
    628)) (.fork (.tip 331) (.tip 936))) (.fork (.fork (.tip 175) (.tip 784)) (.tip 481))) (.fork
    (.fork (.fork (.tip 93) (.tip 708)) (.tip 404)) (.fork (.fork (.tip 252) (.tip 860)) (.tip
    556)))) (.fork (.fork (.fork (.fork (.tip 57) (.tip 669)) (.tip 368)) (.fork (.fork (.tip 214)
    (.tip 822)) (.tip 519))) (.fork (.fork (.fork (.tip 134) (.tip 748)) (.tip 443)) (.fork (.fork
    (.tip 292) (.tip 900)) (.tip 591)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip
    619)) (.fork (.tip 320) (.tip 926))) (.fork (.fork (.tip 166) (.tip 776)) (.tip 471))) (.fork
    (.fork (.fork (.tip 84) (.tip 698)) (.tip 395)) (.fork (.fork (.tip 243) (.tip 850)) (.tip
    547)))) (.fork (.fork (.fork (.fork (.tip 49) (.tip 660)) (.tip 359)) (.fork (.fork (.tip 204)
    (.tip 811)) (.tip 510))) (.fork (.fork (.fork (.tip 125) (.tip 738)) (.tip 434)) (.fork (.fork
    (.tip 282) (.tip 890)) (.tip 582))))) (.fork (.fork (.fork (.fork (.fork (.tip 29) (.tip 638))
    (.tip 340)) (.fork (.fork (.tip 184) (.tip 793)) (.tip 491))) (.fork (.fork (.fork (.tip 103)
    (.tip 718)) (.tip 414)) (.fork (.fork (.tip 263) (.tip 870)) (.tip 565)))) (.fork (.fork (.fork
    (.fork (.tip 66) (.tip 678)) (.tip 378)) (.fork (.fork (.tip 222) (.tip 831)) (.tip 530)))
    (.fork (.fork (.fork (.tip 144) (.tip 756)) (.tip 452)) (.fork (.fork (.tip 301) (.tip 908))
    (.tip 600))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip 614)) (.fork
    (.tip 316) (.tip 922))) (.fork (.fork (.tip 160) (.tip 771)) (.tip 466))) (.fork (.fork (.fork
    (.tip 80) (.tip 694)) (.tip 391)) (.fork (.fork (.tip 237) (.tip 846)) (.tip 543)))) (.fork
    (.fork (.fork (.fork (.tip 44) (.tip 654)) (.tip 354)) (.fork (.fork (.tip 198) (.tip 807))
    (.tip 505))) (.fork (.fork (.fork (.tip 120) (.tip 733)) (.tip 429)) (.fork (.fork (.tip 277)
    (.tip 885)) (.tip 578))))) (.fork (.fork (.fork (.fork (.fork (.tip 25) (.tip 633)) (.tip 335))
    (.fork (.fork (.tip 180) (.tip 788)) (.tip 486))) (.fork (.fork (.fork (.tip 97) (.tip 713))
    (.tip 410)) (.fork (.fork (.tip 257) (.tip 865)) (.tip 561)))) (.fork (.fork (.fork (.fork (.tip
    61) (.tip 674)) (.tip 373)) (.fork (.fork (.tip 218) (.tip 827)) (.tip 525))) (.fork (.fork
    (.fork (.tip 139) (.tip 752)) (.tip 448)) (.fork (.fork (.tip 297) (.tip 904)) (.tip 595))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 624)) (.fork (.tip 326) (.tip 931)))
    (.fork (.fork (.tip 171) (.tip 780)) (.tip 476))) (.fork (.fork (.fork (.tip 89) (.tip 703))
    (.tip 400)) (.fork (.fork (.tip 247) (.tip 855)) (.tip 551)))) (.fork (.fork (.fork (.fork (.tip
    53) (.tip 664)) (.tip 363)) (.fork (.fork (.tip 210) (.tip 817)) (.tip 514))) (.fork (.fork
    (.fork (.tip 129) (.tip 743)) (.tip 438)) (.fork (.fork (.tip 287) (.tip 895)) (.tip 587)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 34) (.tip 643)) (.tip 345)) (.fork (.fork (.tip 189)
    (.tip 797)) (.tip 495))) (.fork (.fork (.fork (.tip 108) (.tip 723)) (.tip 419)) (.fork (.fork
    (.tip 267) (.tip 875)) (.tip 570)))) (.fork (.fork (.fork (.fork (.tip 70) (.tip 684)) (.tip
    383)) (.fork (.fork (.tip 227) (.tip 836)) (.tip 534))) (.fork (.fork (.fork (.tip 149) (.tip
    760)) (.tip 456)) (.fork (.fork (.tip 307) (.tip 913)) (.tip 604)))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 611)) (.fork (.tip 314) (.tip 920))) (.fork
    (.fork (.tip 158) (.tip 769)) (.tip 463))) (.fork (.fork (.fork (.tip 77) (.tip 692)) (.tip
    389)) (.fork (.fork (.tip 235) (.tip 843)) (.tip 541)))) (.fork (.fork (.fork (.fork (.tip 42)
    (.tip 651)) (.tip 351)) (.fork (.fork (.tip 196) (.tip 804)) (.tip 502))) (.fork (.fork (.fork
    (.tip 117) (.tip 730)) (.tip 426)) (.fork (.fork (.tip 275) (.tip 882)) (.tip 576))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 22) (.tip 630)) (.fork (.tip 333) (.tip 939))) (.fork (.fork
    (.tip 177) (.tip 786)) (.tip 483))) (.fork (.fork (.fork (.tip 95) (.tip 710)) (.tip 407))
    (.fork (.fork (.tip 255) (.tip 863)) (.tip 559)))) (.fork (.fork (.fork (.fork (.tip 59) (.tip
    671)) (.tip 371)) (.fork (.fork (.tip 216) (.tip 825)) (.tip 522))) (.fork (.fork (.fork (.tip
    136) (.tip 750)) (.tip 446)) (.fork (.fork (.tip 294) (.tip 902)) (.tip 593)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 13) (.tip 621)) (.fork (.tip 323) (.tip 928))) (.fork (.fork
    (.tip 169) (.tip 778)) (.tip 474))) (.fork (.fork (.fork (.tip 86) (.tip 701)) (.tip 397))
    (.fork (.fork (.tip 245) (.tip 853)) (.tip 549)))) (.fork (.fork (.fork (.fork (.tip 51) (.tip
    662)) (.tip 361)) (.fork (.fork (.tip 207) (.tip 814)) (.tip 512))) (.fork (.fork (.fork (.tip
    127) (.tip 740)) (.tip 436)) (.fork (.fork (.tip 285) (.tip 892)) (.tip 584))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 32) (.tip 641)) (.tip 342)) (.fork (.fork (.tip 187) (.tip 795))
    (.tip 493))) (.fork (.fork (.fork (.tip 106) (.tip 721)) (.tip 417)) (.fork (.fork (.tip 265)
    (.tip 873)) (.tip 568)))) (.fork (.fork (.fork (.fork (.tip 68) (.tip 681)) (.tip 380)) (.fork
    (.fork (.tip 224) (.tip 834)) (.tip 532))) (.fork (.fork (.fork (.tip 146) (.tip 758)) (.tip
    454)) (.fork (.fork (.tip 304) (.tip 910)) (.tip 602))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 8) (.tip 616)) (.fork (.tip 318) (.tip 924))) (.fork (.fork (.tip 163) (.tip
    774)) (.tip 469))) (.fork (.fork (.fork (.tip 82) (.tip 696)) (.tip 393)) (.fork (.fork (.tip
    240) (.tip 848)) (.tip 545)))) (.fork (.fork (.fork (.fork (.tip 47) (.tip 657)) (.tip 356))
    (.fork (.fork (.tip 201) (.tip 809)) (.tip 507))) (.fork (.fork (.fork (.tip 123) (.tip 736))
    (.tip 432)) (.fork (.fork (.tip 279) (.tip 887)) (.tip 580))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 27) (.tip 635)) (.tip 338)) (.fork (.fork (.tip 182) (.tip 790)) (.tip 488)))
    (.fork (.fork (.fork (.tip 100) (.tip 716)) (.tip 412)) (.fork (.fork (.tip 260) (.tip 867))
    (.tip 563)))) (.fork (.fork (.fork (.fork (.tip 63) (.tip 676)) (.tip 376)) (.fork (.fork (.tip
    220) (.tip 829)) (.tip 527))) (.fork (.fork (.fork (.tip 141) (.tip 754)) (.tip 450)) (.fork
    (.fork (.tip 299) (.tip 906)) (.tip 597)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    17) (.tip 626)) (.fork (.tip 329) (.tip 934))) (.fork (.fork (.tip 173) (.tip 782)) (.tip 479)))
    (.fork (.fork (.fork (.tip 91) (.tip 706)) (.tip 402)) (.fork (.fork (.tip 250) (.tip 858))
    (.tip 554)))) (.fork (.fork (.fork (.fork (.tip 55) (.tip 667)) (.tip 365)) (.fork (.fork (.tip
    212) (.tip 820)) (.tip 516))) (.fork (.fork (.fork (.tip 132) (.tip 745)) (.tip 441)) (.fork
    (.fork (.tip 290) (.tip 898)) (.tip 589))))) (.fork (.fork (.fork (.fork (.fork (.tip 37) (.tip
    645)) (.tip 347)) (.fork (.fork (.tip 191) (.tip 800)) (.tip 497))) (.fork (.fork (.fork (.tip
    111) (.tip 725)) (.tip 422)) (.fork (.fork (.tip 270) (.tip 878)) (.tip 572)))) (.fork (.fork
    (.fork (.fork (.tip 72) (.tip 686)) (.tip 385)) (.fork (.fork (.tip 230) (.tip 839)) (.tip
    536))) (.fork (.fork (.fork (.tip 152) (.tip 763)) (.tip 458)) (.fork (.fork (.tip 309) (.tip
    915)) (.tip 607)))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 6832)) (.fork (.tip 3392) (.tip 10272))) (.fork (.fork (.tip 1728) (.tip
    8608)) (.fork (.tip 5088) (.tip 11985)))) (.fork (.fork (.fork (.tip 881) (.tip 7728)) (.fork
    (.tip 4240) (.tip 11153))) (.fork (.fork (.tip 2545) (.tip 9425)) (.tip 5968)))) (.fork (.fork
    (.fork (.fork (.tip 432) (.tip 7264)) (.fork (.tip 3793) (.tip 10736))) (.fork (.fork (.tip
    2128) (.tip 9009)) (.fork (.tip 5536) (.tip 12464)))) (.fork (.fork (.fork (.tip 1344) (.tip
    8192)) (.fork (.tip 4657) (.tip 11584))) (.fork (.fork (.tip 2992) (.tip 9840)) (.tip 6400)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip 7025)) (.fork (.tip 3584) (.tip 10512)))
    (.fork (.fork (.tip 1936) (.tip 8800)) (.fork (.tip 5328) (.tip 12224)))) (.fork (.fork (.fork
    (.tip 1104) (.tip 7968)) (.fork (.tip 4433) (.tip 11376))) (.fork (.fork (.tip 2737) (.tip
    9632)) (.tip 6193)))) (.fork (.fork (.fork (.fork (.tip 640) (.tip 7488)) (.fork (.tip 4016)
    (.tip 10944))) (.fork (.fork (.tip 2336) (.tip 9216)) (.tip 5744))) (.fork (.fork (.fork (.tip
    1521) (.tip 8400)) (.fork (.tip 4880) (.tip 11792))) (.fork (.fork (.tip 3184) (.tip 10064))
    (.tip 6624)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112) (.tip 6929)) (.fork (.tip
    3488) (.tip 10384))) (.fork (.fork (.tip 1840) (.tip 8720)) (.fork (.tip 5216) (.tip 12112))))
    (.fork (.fork (.fork (.tip 1008) (.tip 7856)) (.fork (.tip 4320) (.tip 11264))) (.fork (.fork
    (.tip 2656) (.tip 9536)) (.tip 6096)))) (.fork (.fork (.fork (.fork (.tip 529) (.tip 7377))
    (.fork (.tip 3904) (.tip 10848))) (.fork (.fork (.tip 2208) (.tip 9120)) (.fork (.tip 5648)
    (.tip 12560)))) (.fork (.fork (.fork (.tip 1425) (.tip 8304)) (.fork (.tip 4768) (.tip 11680)))
    (.fork (.fork (.tip 3072) (.tip 9952)) (.tip 6512))))) (.fork (.fork (.fork (.fork (.fork (.tip
    320) (.tip 7152)) (.fork (.tip 3697) (.tip 10624))) (.fork (.fork (.tip 2032) (.tip 8912))
    (.fork (.tip 5425) (.tip 12336)))) (.fork (.fork (.fork (.tip 1216) (.tip 8080)) (.fork (.tip
    4544) (.tip 11473))) (.fork (.fork (.tip 2864) (.tip 9744)) (.tip 6289)))) (.fork (.fork (.fork
    (.fork (.tip 768) (.tip 7600)) (.fork (.tip 4113) (.tip 11040))) (.fork (.fork (.tip 2448) (.tip
    9328)) (.tip 5856))) (.fork (.fork (.fork (.tip 1616) (.tip 8512)) (.fork (.tip 4976) (.tip
    11889))) (.fork (.fork (.tip 3281) (.tip 10192)) (.tip 6720))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 64) (.tip 6896)) (.fork (.tip 3440) (.tip 10321))) (.fork (.fork
    (.tip 1776) (.tip 8672)) (.fork (.tip 5152) (.tip 12048)))) (.fork (.fork (.fork (.tip 944)
    (.tip 7792)) (.fork (.tip 4273) (.tip 11216))) (.fork (.fork (.tip 2608) (.tip 9488)) (.tip
    6032)))) (.fork (.fork (.fork (.fork (.tip 480) (.tip 7328)) (.fork (.tip 3856) (.tip 10800)))
    (.fork (.fork (.tip 2161) (.tip 9072)) (.fork (.tip 5585) (.tip 12497)))) (.fork (.fork (.fork
    (.tip 1392) (.tip 8241)) (.fork (.tip 4720) (.tip 11633))) (.fork (.fork (.tip 3025) (.tip
    9904)) (.tip 6449))))) (.fork (.fork (.fork (.fork (.fork (.tip 273) (.tip 7088)) (.fork (.tip
    3648) (.tip 10576))) (.fork (.fork (.tip 1984) (.tip 8848)) (.fork (.tip 5392) (.tip 12288))))
    (.fork (.fork (.fork (.tip 1168) (.tip 8032)) (.fork (.tip 4496) (.tip 11424))) (.fork (.fork
    (.tip 2800) (.tip 9696)) (.tip 6240)))) (.fork (.fork (.fork (.fork (.tip 704) (.tip 7552))
    (.fork (.tip 4064) (.tip 10992))) (.fork (.fork (.tip 2384) (.tip 9264)) (.tip 5808))) (.fork
    (.fork (.fork (.tip 1568) (.tip 8464)) (.fork (.tip 4928) (.tip 11840))) (.fork (.fork (.tip
    3232) (.tip 10128)) (.tip 6672)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip
    6976)) (.fork (.tip 3537) (.tip 10448))) (.fork (.fork (.tip 1888) (.tip 8753)) (.fork (.tip
    5280) (.tip 12176)))) (.fork (.fork (.fork (.tip 1056) (.tip 7904)) (.fork (.tip 4384) (.tip
    11313))) (.fork (.fork (.tip 2704) (.tip 9584)) (.tip 6144)))) (.fork (.fork (.fork (.fork (.tip
    592) (.tip 7440)) (.fork (.tip 3968) (.tip 10897))) (.fork (.fork (.tip 2272) (.tip 9168)) (.tip
    5696))) (.fork (.fork (.fork (.tip 1488) (.tip 8352)) (.fork (.tip 4832) (.tip 11729))) (.fork
    (.fork (.tip 3136) (.tip 10000)) (.tip 6560))))) (.fork (.fork (.fork (.fork (.fork (.tip 384)
    (.tip 7200)) (.fork (.tip 3744) (.tip 10688))) (.fork (.fork (.tip 2065) (.tip 8960)) (.fork
    (.tip 5488) (.tip 12400)))) (.fork (.fork (.fork (.tip 1280) (.tip 8144)) (.fork (.tip 4608)
    (.tip 11536))) (.fork (.fork (.tip 2928) (.tip 9792)) (.tip 6352)))) (.fork (.fork (.fork (.fork
    (.tip 832) (.tip 7664)) (.fork (.tip 4176) (.tip 11104))) (.fork (.fork (.tip 2496) (.tip 9376))
    (.tip 5905))) (.fork (.fork (.fork (.tip 1664) (.tip 8561)) (.fork (.tip 5040) (.tip 11952)))
    (.fork (.fork (.tip 3344) (.tip 10225)) (.tip 6769)))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 32) (.tip 6864)) (.fork (.tip 3409) (.tip 10304))) (.fork (.fork
    (.tip 1745) (.tip 8640)) (.fork (.tip 5120) (.tip 12016)))) (.fork (.fork (.fork (.tip 912)
    (.tip 7760)) (.fork (.tip 4256) (.tip 11184))) (.fork (.fork (.tip 2576) (.tip 9456)) (.tip
    6000)))) (.fork (.fork (.fork (.fork (.tip 464) (.tip 7296)) (.fork (.tip 3824) (.tip 10768)))
    (.fork (.fork (.tip 2144) (.tip 9040)) (.fork (.tip 5568) (.tip 12480)))) (.fork (.fork (.fork
    (.tip 1361) (.tip 8224)) (.fork (.tip 4688) (.tip 11616))) (.fork (.fork (.tip 3008) (.tip
    9872)) (.tip 6432))))) (.fork (.fork (.fork (.fork (.fork (.tip 256) (.tip 7056)) (.fork (.tip
    3616) (.tip 10544))) (.fork (.fork (.tip 1968) (.tip 8817)) (.fork (.tip 5360) (.tip 12256))))
    (.fork (.fork (.fork (.tip 1136) (.tip 8000)) (.fork (.tip 4464) (.tip 11408))) (.fork (.fork
    (.tip 2768) (.tip 9664)) (.tip 6224)))) (.fork (.fork (.fork (.fork (.tip 672) (.tip 7520))
    (.fork (.tip 4032) (.tip 10961))) (.fork (.fork (.tip 2353) (.tip 9233)) (.tip 5776))) (.fork
    (.fork (.fork (.tip 1552) (.tip 8432)) (.fork (.tip 4896) (.tip 11824))) (.fork (.fork (.tip
    3200) (.tip 10096)) (.tip 6641)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 144) (.tip
    6960)) (.fork (.tip 3520) (.tip 10416))) (.fork (.fork (.tip 1856) (.tip 8736)) (.fork (.tip
    5248) (.tip 12144)))) (.fork (.fork (.fork (.tip 1024) (.tip 7872)) (.fork (.tip 4352) (.tip
    11296))) (.fork (.fork (.tip 2673) (.tip 9553)) (.tip 6128)))) (.fork (.fork (.fork (.fork (.tip
    560) (.tip 7408)) (.fork (.tip 3936) (.tip 10880))) (.fork (.fork (.tip 2240) (.tip 9137))
    (.fork (.tip 5680) (.tip 12576)))) (.fork (.fork (.fork (.tip 1456) (.tip 8320)) (.fork (.tip
    4800) (.tip 11712))) (.fork (.fork (.tip 3104) (.tip 9969)) (.tip 6528))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 352) (.tip 7184)) (.fork (.tip 3728) (.tip 10656))) (.fork (.fork (.tip
    2048) (.tip 8928)) (.fork (.tip 5456) (.tip 12368)))) (.fork (.fork (.fork (.tip 1248) (.tip
    8112)) (.fork (.tip 4576) (.tip 11504))) (.fork (.fork (.tip 2896) (.tip 9776)) (.tip 6320))))
    (.fork (.fork (.fork (.fork (.tip 800) (.tip 7632)) (.fork (.tip 4144) (.tip 11072))) (.fork
    (.fork (.tip 2464) (.tip 9360)) (.tip 5888))) (.fork (.fork (.fork (.tip 1632) (.tip 8544))
    (.fork (.tip 5008) (.tip 11920))) (.fork (.fork (.tip 3312) (.tip 10208)) (.tip 6752)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 81) (.tip 6912)) (.fork (.tip 3456) (.tip
    10352))) (.fork (.fork (.tip 1808) (.tip 8689)) (.fork (.tip 5184) (.tip 12080)))) (.fork (.fork
    (.fork (.tip 976) (.tip 7824)) (.fork (.tip 4304) (.tip 11232))) (.fork (.fork (.tip 2640) (.tip
    9520)) (.tip 6064)))) (.fork (.fork (.fork (.fork (.tip 512) (.tip 7360)) (.fork (.tip 3888)
    (.tip 10816))) (.fork (.fork (.tip 2192) (.tip 9104)) (.fork (.tip 5616) (.tip 12528)))) (.fork
    (.fork (.fork (.tip 1408) (.tip 8272)) (.fork (.tip 4736) (.tip 11664))) (.fork (.fork (.tip
    3056) (.tip 9920)) (.tip 6480))))) (.fork (.fork (.fork (.fork (.fork (.tip 304) (.tip 7120))
    (.fork (.tip 3680) (.tip 10608))) (.fork (.fork (.tip 2001) (.tip 8880)) (.fork (.tip 5408)
    (.tip 12305)))) (.fork (.fork (.fork (.tip 1200) (.tip 8049)) (.fork (.tip 4528) (.tip 11456)))
    (.fork (.fork (.tip 2832) (.tip 9713)) (.tip 6272)))) (.fork (.fork (.fork (.fork (.tip 736)
    (.tip 7569)) (.fork (.tip 4096) (.tip 11024))) (.fork (.fork (.tip 2416) (.tip 9296)) (.tip
    5840))) (.fork (.fork (.fork (.tip 1585) (.tip 8496)) (.fork (.tip 4945) (.tip 11872))) (.fork
    (.fork (.tip 3264) (.tip 10160)) (.tip 6704)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 192) (.tip 7008)) (.fork (.tip 3568) (.tip 10480))) (.fork (.fork (.tip 1905) (.tip 8784))
    (.fork (.tip 5297) (.tip 12208)))) (.fork (.fork (.fork (.tip 1073) (.tip 7936)) (.fork (.tip
    4416) (.tip 11344))) (.fork (.fork (.tip 2720) (.tip 9616)) (.tip 6176)))) (.fork (.fork (.fork
    (.fork (.tip 608) (.tip 7456)) (.fork (.tip 3985) (.tip 10928))) (.fork (.fork (.tip 2304) (.tip
    9200)) (.tip 5713))) (.fork (.fork (.fork (.tip 1504) (.tip 8369)) (.fork (.tip 4849) (.tip
    11760))) (.fork (.fork (.tip 3153) (.tip 10032)) (.tip 6592))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 401) (.tip 7232)) (.fork (.tip 3776) (.tip 10705))) (.fork (.fork (.tip 2096) (.tip
    8992)) (.fork (.tip 5520) (.tip 12432)))) (.fork (.fork (.fork (.tip 1312) (.tip 8160)) (.fork
    (.tip 4640) (.tip 11552))) (.fork (.fork (.tip 2960) (.tip 9809)) (.tip 6368)))) (.fork (.fork
    (.fork (.fork (.tip 864) (.tip 7696)) (.fork (.tip 4208) (.tip 11136))) (.fork (.fork (.tip
    2528) (.tip 9408)) (.tip 5936))) (.fork (.fork (.fork (.tip 1696) (.tip 8592)) (.fork (.tip
    5056) (.tip 11968))) (.fork (.fork (.tip 3360) (.tip 10256)) (.tip 6800))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 6848)) (.fork (.tip 3408) (.tip
    10288))) (.fork (.fork (.tip 1744) (.tip 8624)) (.fork (.tip 5104) (.tip 12000)))) (.fork (.fork
    (.fork (.tip 896) (.tip 7744)) (.fork (.tip 4241) (.tip 11168))) (.fork (.fork (.tip 2560) (.tip
    9440)) (.tip 5984)))) (.fork (.fork (.fork (.fork (.tip 448) (.tip 7280)) (.fork (.tip 3808)
    (.tip 10752))) (.fork (.fork (.tip 2129) (.tip 9024)) (.fork (.tip 5552) (.tip 12465)))) (.fork
    (.fork (.fork (.tip 1360) (.tip 8208)) (.fork (.tip 4672) (.tip 11600))) (.fork (.fork (.tip
    2993) (.tip 9856)) (.tip 6416))))) (.fork (.fork (.fork (.fork (.fork (.tip 240) (.tip 7040))
    (.fork (.tip 3600) (.tip 10528))) (.fork (.fork (.tip 1952) (.tip 8816)) (.fork (.tip 5344)
    (.tip 12240)))) (.fork (.fork (.fork (.tip 1120) (.tip 7984)) (.fork (.tip 4448) (.tip 11392)))
    (.fork (.fork (.tip 2752) (.tip 9648)) (.tip 6208)))) (.fork (.fork (.fork (.fork (.tip 656)
    (.tip 7504)) (.fork (.tip 4017) (.tip 10960))) (.fork (.fork (.tip 2352) (.tip 9232)) (.tip
    5760))) (.fork (.fork (.fork (.tip 1536) (.tip 8416)) (.fork (.tip 4881) (.tip 11808))) (.fork
    (.fork (.tip 3185) (.tip 10080)) (.tip 6640)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 128) (.tip 6944)) (.fork (.tip 3504) (.tip 10400))) (.fork (.fork (.tip 1841) (.tip 8721))
    (.fork (.tip 5232) (.tip 12128)))) (.fork (.fork (.fork (.tip 1009) (.tip 7857)) (.fork (.tip
    4336) (.tip 11280))) (.fork (.fork (.tip 2672) (.tip 9552)) (.tip 6112)))) (.fork (.fork (.fork
    (.fork (.tip 544) (.tip 7392)) (.fork (.tip 3920) (.tip 10864))) (.fork (.fork (.tip 2224) (.tip
    9136)) (.fork (.tip 5664) (.tip 12561)))) (.fork (.fork (.fork (.tip 1440) (.tip 8305)) (.fork
    (.tip 4784) (.tip 11696))) (.fork (.fork (.tip 3088) (.tip 9968)) (.tip 6513))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 336) (.tip 7168)) (.fork (.tip 3712) (.tip 10640))) (.fork (.fork
    (.tip 2033) (.tip 8913)) (.fork (.tip 5440) (.tip 12352)))) (.fork (.fork (.fork (.tip 1232)
    (.tip 8096)) (.fork (.tip 4560) (.tip 11488))) (.fork (.fork (.tip 2880) (.tip 9760)) (.tip
    6304)))) (.fork (.fork (.fork (.fork (.tip 784) (.tip 7616)) (.fork (.tip 4128) (.tip 11056)))
    (.fork (.fork (.tip 2449) (.tip 9344)) (.tip 5872))) (.fork (.fork (.fork (.tip 1617) (.tip
    8528)) (.fork (.tip 4992) (.tip 11904))) (.fork (.fork (.tip 3296) (.tip 10193)) (.tip
    6736))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 6897)) (.fork (.tip
    3441) (.tip 10336))) (.fork (.fork (.tip 1792) (.tip 8688)) (.fork (.tip 5168) (.tip 12064))))
    (.fork (.fork (.fork (.tip 960) (.tip 7808)) (.fork (.tip 4288) (.tip 11217))) (.fork (.fork
    (.tip 2624) (.tip 9504)) (.tip 6048)))) (.fork (.fork (.fork (.fork (.tip 496) (.tip 7344))
    (.fork (.tip 3872) (.tip 10801))) (.fork (.fork (.tip 2176) (.tip 9088)) (.fork (.tip 5600)
    (.tip 12512)))) (.fork (.fork (.fork (.tip 1393) (.tip 8256)) (.fork (.tip 4721) (.tip 11648)))
    (.fork (.fork (.tip 3040) (.tip 9905)) (.tip 6464))))) (.fork (.fork (.fork (.fork (.fork (.tip
    288) (.tip 7104)) (.fork (.tip 3664) (.tip 10592))) (.fork (.fork (.tip 2000) (.tip 8864))
    (.fork (.tip 5393) (.tip 12304)))) (.fork (.fork (.fork (.tip 1184) (.tip 8048)) (.fork (.tip
    4512) (.tip 11440))) (.fork (.fork (.tip 2816) (.tip 9712)) (.tip 6256)))) (.fork (.fork (.fork
    (.fork (.tip 720) (.tip 7568)) (.fork (.tip 4080) (.tip 11008))) (.fork (.fork (.tip 2400) (.tip
    9280)) (.tip 5824))) (.fork (.fork (.fork (.tip 1584) (.tip 8480)) (.fork (.tip 4944) (.tip
    11856))) (.fork (.fork (.tip 3248) (.tip 10144)) (.tip 6688)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 176) (.tip 6992)) (.fork (.tip 3552) (.tip 10464))) (.fork (.fork (.tip
    1904) (.tip 8768)) (.fork (.tip 5296) (.tip 12192)))) (.fork (.fork (.fork (.tip 1072) (.tip
    7920)) (.fork (.tip 4400) (.tip 11328))) (.fork (.fork (.tip 2705) (.tip 9600)) (.tip 6160))))
    (.fork (.fork (.fork (.fork (.tip 593) (.tip 7441)) (.fork (.tip 3984) (.tip 10912))) (.fork
    (.fork (.tip 2288) (.tip 9184)) (.tip 5712))) (.fork (.fork (.fork (.tip 1489) (.tip 8368))
    (.fork (.tip 4848) (.tip 11744))) (.fork (.fork (.tip 3152) (.tip 10016)) (.tip 6576))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 400) (.tip 7216)) (.fork (.tip 3760) (.tip 10704))) (.fork
    (.fork (.tip 2080) (.tip 8976)) (.fork (.tip 5504) (.tip 12416)))) (.fork (.fork (.fork (.tip
    1296) (.tip 8145)) (.fork (.tip 4624) (.tip 11537))) (.fork (.fork (.tip 2944) (.tip 9808))
    (.tip 6353)))) (.fork (.fork (.fork (.fork (.tip 848) (.tip 7680)) (.fork (.tip 4192) (.tip
    11120))) (.fork (.fork (.tip 2512) (.tip 9392)) (.tip 5920))) (.fork (.fork (.fork (.tip 1680)
    (.tip 8576)) (.fork (.tip 5041) (.tip 11953))) (.fork (.fork (.tip 3345) (.tip 10240)) (.tip
    6784)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip 6880))
    (.fork (.tip 3424) (.tip 10320))) (.fork (.fork (.tip 1760) (.tip 8656)) (.fork (.tip 5136)
    (.tip 12032)))) (.fork (.fork (.fork (.tip 928) (.tip 7776)) (.fork (.tip 4272) (.tip 11200)))
    (.fork (.fork (.tip 2592) (.tip 9472)) (.tip 6016)))) (.fork (.fork (.fork (.fork (.tip 465)
    (.tip 7312)) (.fork (.tip 3840) (.tip 10784))) (.fork (.fork (.tip 2160) (.tip 9056)) (.fork
    (.tip 5584) (.tip 12496)))) (.fork (.fork (.fork (.tip 1376) (.tip 8240)) (.fork (.tip 4704)
    (.tip 11632))) (.fork (.fork (.tip 3024) (.tip 9888)) (.tip 6448))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 272) (.tip 7072)) (.fork (.tip 3632) (.tip 10560))) (.fork (.fork (.tip
    1969) (.tip 8832)) (.fork (.tip 5376) (.tip 12272)))) (.fork (.fork (.fork (.tip 1152) (.tip
    8016)) (.fork (.tip 4480) (.tip 11409))) (.fork (.fork (.tip 2784) (.tip 9680)) (.tip 6225))))
    (.fork (.fork (.fork (.fork (.tip 688) (.tip 7536)) (.fork (.tip 4048) (.tip 10976))) (.fork
    (.fork (.tip 2368) (.tip 9248)) (.tip 5792))) (.fork (.fork (.fork (.tip 1553) (.tip 8448))
    (.fork (.tip 4912) (.tip 11825))) (.fork (.fork (.tip 3216) (.tip 10112)) (.tip 6656))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 145) (.tip 6961)) (.fork (.tip 3536) (.tip
    10432))) (.fork (.fork (.tip 1872) (.tip 8752)) (.fork (.tip 5264) (.tip 12160)))) (.fork (.fork
    (.fork (.tip 1040) (.tip 7888)) (.fork (.tip 4368) (.tip 11312))) (.fork (.fork (.tip 2688)
    (.tip 9568)) (.tip 6129)))) (.fork (.fork (.fork (.fork (.tip 576) (.tip 7424)) (.fork (.tip
    3952) (.tip 10896))) (.fork (.fork (.tip 2256) (.tip 9152)) (.fork (.tip 5681) (.tip 12592))))
    (.fork (.fork (.fork (.tip 1472) (.tip 8336)) (.fork (.tip 4816) (.tip 11728))) (.fork (.fork
    (.tip 3120) (.tip 9984)) (.tip 6544))))) (.fork (.fork (.fork (.fork (.fork (.tip 368) (.tip
    7185)) (.fork (.tip 3729) (.tip 10672))) (.fork (.fork (.tip 2064) (.tip 8944)) (.fork (.tip
    5472) (.tip 12384)))) (.fork (.fork (.fork (.tip 1264) (.tip 8128)) (.fork (.tip 4592) (.tip
    11520))) (.fork (.fork (.tip 2912) (.tip 9777)) (.tip 6336)))) (.fork (.fork (.fork (.fork (.tip
    816) (.tip 7648)) (.fork (.tip 4160) (.tip 11088))) (.fork (.fork (.tip 2480) (.tip 9361)) (.tip
    5904))) (.fork (.fork (.fork (.tip 1648) (.tip 8560)) (.fork (.tip 5024) (.tip 11936))) (.fork
    (.fork (.tip 3328) (.tip 10224)) (.tip 6768))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 96) (.tip 6928)) (.fork (.tip 3472) (.tip 10368))) (.fork (.fork (.tip 1824) (.tip
    8704)) (.fork (.tip 5200) (.tip 12096)))) (.fork (.fork (.fork (.tip 992) (.tip 7840)) (.fork
    (.tip 4305) (.tip 11248))) (.fork (.fork (.tip 2641) (.tip 9521)) (.tip 6080)))) (.fork (.fork
    (.fork (.fork (.tip 528) (.tip 7376)) (.fork (.tip 3889) (.tip 10832))) (.fork (.fork (.tip
    2193) (.tip 9105)) (.fork (.tip 5632) (.tip 12544)))) (.fork (.fork (.fork (.tip 1424) (.tip
    8288)) (.fork (.tip 4752) (.tip 11665))) (.fork (.fork (.tip 3057) (.tip 9936)) (.tip 6496)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 305) (.tip 7136)) (.fork (.tip 3696) (.tip 10609)))
    (.fork (.fork (.tip 2016) (.tip 8896)) (.fork (.tip 5424) (.tip 12320)))) (.fork (.fork (.fork
    (.tip 1201) (.tip 8064)) (.fork (.tip 4529) (.tip 11472))) (.fork (.fork (.tip 2848) (.tip
    9728)) (.tip 6288)))) (.fork (.fork (.fork (.fork (.tip 752) (.tip 7584)) (.fork (.tip 4112)
    (.tip 11025))) (.fork (.fork (.tip 2432) (.tip 9312)) (.tip 5841))) (.fork (.fork (.fork (.tip
    1600) (.tip 8497)) (.fork (.tip 4960) (.tip 11888))) (.fork (.fork (.tip 3280) (.tip 10176))
    (.tip 6705)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 208) (.tip 7024)) (.fork (.tip
    3569) (.tip 10496))) (.fork (.fork (.tip 1920) (.tip 8785)) (.fork (.tip 5312) (.tip 12209))))
    (.fork (.fork (.fork (.tip 1088) (.tip 7952)) (.fork (.tip 4432) (.tip 11360))) (.fork (.fork
    (.tip 2736) (.tip 9617)) (.tip 6192)))) (.fork (.fork (.fork (.fork (.tip 624) (.tip 7472))
    (.fork (.tip 4000) (.tip 10929))) (.fork (.fork (.tip 2320) (.tip 9201)) (.tip 5728))) (.fork
    (.fork (.fork (.tip 1520) (.tip 8384)) (.fork (.tip 4864) (.tip 11776))) (.fork (.fork (.tip
    3168) (.tip 10048)) (.tip 6608))))) (.fork (.fork (.fork (.fork (.fork (.tip 416) (.tip 7248))
    (.fork (.tip 3792) (.tip 10720))) (.fork (.fork (.tip 2112) (.tip 9008)) (.fork (.tip 5521)
    (.tip 12448)))) (.fork (.fork (.fork (.tip 1328) (.tip 8176)) (.fork (.tip 4656) (.tip 11568)))
    (.fork (.fork (.tip 2976) (.tip 9824)) (.tip 6384)))) (.fork (.fork (.fork (.fork (.tip 880)
    (.tip 7712)) (.fork (.tip 4224) (.tip 11152))) (.fork (.fork (.tip 2544) (.tip 9424)) (.tip
    5952))) (.fork (.fork (.fork (.tip 1712) (.tip 8593)) (.fork (.tip 5072) (.tip 11984))) (.fork
    (.fork (.tip 3376) (.tip 10257)) (.tip 6816)))))))))) σ)
  numSlots := 940
  kept := Store.get step31Kept
  numPivots := 268
  pivot := Store.get step31Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 663)) (.fork (.tip 321) (.tip 981))) (.fork (.fork (.tip 790) (.tip 834))
    (.fork (.tip 501) (.tip 257)))) (.fork (.fork (.fork (.tip 374) (.tip 759)) (.fork (.tip 408)
    (.tip 533))) (.fork (.fork (.tip 443) (.tip 128)) (.tip 591)))) (.fork (.fork (.fork (.fork
    (.tip 107) (.tip 711)) (.fork (.tip 602) (.tip 608))) (.fork (.fork (.tip 189) (.tip 341))
    (.fork (.tip 552) (.tip 1203)))) (.fork (.fork (.fork (.tip 184) (.tip 798)) (.fork (.tip 617)
    (.tip 1107))) (.fork (.fork (.tip 282) (.tip 310)) (.tip 627))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 21) (.tip 200)) (.fork (.tip 342) (.tip 572))) (.fork (.fork (.tip 142) (.tip 849))
    (.fork (.tip 94) (.tip 1173)))) (.fork (.fork (.fork (.tip 32) (.tip 780)) (.fork (.tip 536)
    (.tip 1092))) (.fork (.fork (.tip 740) (.tip 915)) (.tip 197)))) (.fork (.fork (.fork (.fork
    (.tip 60) (.tip 735)) (.fork (.tip 223) (.tip 1053))) (.fork (.fork (.tip 213) (.tip 613)) (.tip
    89))) (.fork (.fork (.fork (.tip 215) (.tip 209)) (.fork (.tip 480) (.tip 742))) (.fork (.fork
    (.tip 300) (.tip 169)) (.tip 648)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 70) (.tip
    86)) (.fork (.tip 330) (.tip 993))) (.fork (.fork (.tip 520) (.tip 843)) (.fork (.tip 519) (.tip
    1155)))) (.fork (.fork (.fork (.tip 79) (.tip 466)) (.fork (.tip 417) (.tip 1080))) (.fork
    (.fork (.tip 246) (.tip 906)) (.tip 609)))) (.fork (.fork (.fork (.fork (.tip 122) (.tip 626))
    (.fork (.tip 369) (.tip 1044))) (.fork (.fork (.tip 192) (.tip 592)) (.fork (.tip 561) (.tip
    7)))) (.fork (.fork (.fork (.tip 251) (.tip 40)) (.fork (.tip 462) (.tip 1113))) (.fork (.fork
    (.tip 288) (.tip 948)) (.tip 556))))) (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip 166))
    (.fork (.tip 539) (.tip 1023))) (.fork (.fork (.tip 481) (.tip 238)) (.fork (.tip 776) (.tip
    437)))) (.fork (.fork (.fork (.tip 111) (.tip 53)) (.fork (.tip 441) (.tip 662))) (.fork (.fork
    (.tip 395) (.tip 524)) (.tip 596)))) (.fork (.fork (.fork (.fork (.tip 72) (.tip 464)) (.fork
    (.tip 206) (.tip 1062))) (.fork (.fork (.tip 382) (.tip 611)) (.tip 582))) (.fork (.fork (.fork
    (.tip 151) (.tip 825)) (.fork (.tip 467) (.tip 452))) (.fork (.fork (.tip 62) (.tip 972)) (.tip
    654))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 76)) (.fork (.tip
    109) (.tip 119))) (.fork (.fork (.tip 506) (.tip 529)) (.fork (.tip 510) (.tip 773)))) (.fork
    (.fork (.fork (.tip 236) (.tip 488)) (.fork (.tip 401) (.tip 139))) (.fork (.fork (.tip 243)
    (.tip 115)) (.tip 272)))) (.fork (.fork (.fork (.fork (.tip 45) (.tip 720)) (.fork (.tip 85)
    (.tip 676))) (.fork (.fork (.tip 680) (.tip 145)) (.fork (.tip 392) (.tip 83)))) (.fork (.fork
    (.fork (.tip 250) (.tip 659)) (.fork (.tip 427) (.tip 605))) (.fork (.fork (.tip 683) (.tip
    379)) (.tip 476))))) (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip 287)) (.fork (.tip 351)
    (.tip 1020))) (.fork (.fork (.tip 718) (.tip 293)) (.fork (.tip 540) (.tip 1182)))) (.fork
    (.fork (.fork (.tip 127) (.tip 652)) (.fork (.tip 800) (.tip 1095))) (.fork (.fork (.tip 258)
    (.tip 921)) (.tip 618)))) (.fork (.fork (.fork (.fork (.tip 66) (.tip 741)) (.fork (.tip 387)
    (.tip 308))) (.fork (.fork (.tip 219) (.tip 299)) (.tip 579))) (.fork (.fork (.fork (.tip 141)
    (.tip 796)) (.fork (.tip 486) (.tip 1128))) (.fork (.fork (.tip 306) (.tip 538)) (.tip 386))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 678)) (.fork (.tip 323) (.tip 380)))
    (.fork (.fork (.tip 177) (.tip 377)) (.fork (.tip 525) (.tip 1167)))) (.fork (.fork (.fork (.tip
    358) (.tip 774)) (.fork (.tip 423) (.tip 770))) (.fork (.fork (.tip 418) (.tip 472)) (.tip
    612)))) (.fork (.fork (.fork (.fork (.tip 751) (.tip 331)) (.fork (.tip 378) (.tip 668))) (.fork
    (.fork (.tip 201) (.tip 182)) (.tip 265))) (.fork (.fork (.fork (.tip 493) (.tip 807)) (.fork
    (.tip 471) (.tip 362))) (.fork (.fork (.tip 64) (.tip 77)) (.tip 639))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 36) (.tip 702)) (.fork (.tip 357) (.tip 1029))) (.fork (.fork (.tip 548)
    (.tip 861)) (.fork (.tip 340) (.tip 1197)))) (.fork (.fork (.fork (.tip 117) (.tip 631)) (.fork
    (.tip 447) (.tip 430))) (.fork (.fork (.tip 276) (.tip 736)) (.tip 178)))) (.fork (.fork (.fork
    (.fork (.tip 78) (.tip 113)) (.fork (.tip 599) (.tip 1068))) (.fork (.fork (.tip 228) (.tip
    891)) (.tip 335))) (.fork (.fork (.fork (.tip 153) (.tip 767)) (.fork (.tip 580) (.tip 793)))
    (.fork (.fork (.tip 199) (.tip 191)) (.tip 587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 3) (.tip 669)) (.fork (.tip 203) (.tip 984))) (.fork (.fork (.tip 791) (.tip
    837)) (.fork (.tip 504) (.tip 641)))) (.fork (.fork (.fork (.tip 575) (.tip 137)) (.fork (.tip
    411) (.tip 458))) (.fork (.fork (.tip 725) (.tip 173)) (.tip 461)))) (.fork (.fork (.fork (.fork
    (.tip 100) (.tip 714)) (.fork (.tip 35) (.tip 620))) (.fork (.fork (.tip 679) (.tip 704)) (.fork
    (.tip 391) (.tip 82)))) (.fork (.fork (.fork (.tip 185) (.tip 658)) (.fork (.tip 671) (.tip
    604))) (.fork (.fork (.tip 682) (.tip 73)) (.tip 630))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 24) (.tip 103)) (.fork (.tip 345) (.tip 1014))) (.fork (.fork (.tip 403) (.tip 212))
    (.fork (.tip 534) (.tip 1176)))) (.fork (.fork (.fork (.tip 105) (.tip 783)) (.fork (.tip 784)
    (.tip 97))) (.fork (.fork (.tip 353) (.tip 918)) (.tip 295)))) (.fork (.fork (.fork (.fork (.tip
    63) (.tip 738)) (.fork (.tip 384) (.tip 578))) (.fork (.fork (.tip 26) (.tip 614)) (.tip 573)))
    (.fork (.fork (.fork (.tip 367) (.tip 368)) (.fork (.tip 483) (.tip 1125))) (.fork (.fork (.tip
    303) (.tip 963)) (.tip 95)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 34) (.tip 148))
    (.fork (.tip 336) (.tip 999))) (.fork (.fork (.tip 174) (.tip 376)) (.fork (.tip 522) (.tip
    1161)))) (.fork (.fork (.fork (.tip 96) (.tip 771)) (.fork (.tip 420) (.tip 769))) (.fork (.fork
    (.tip 638) (.tip 170)) (.tip 268)))) (.fork (.fork (.fork (.fork (.tip 583) (.tip 398)) (.fork
    (.tip 372) (.tip 667))) (.fork (.fork (.tip 195) (.tip 593)) (.fork (.tip 564) (.tip 1209))))
    (.fork (.fork (.fork (.tip 158) (.tip 804)) (.fork (.tip 468) (.tip 1116))) (.fork (.fork (.tip
    291) (.tip 254)) (.tip 636))))) (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 699)) (.fork
    (.tip 235) (.tip 1026))) (.fork (.fork (.tip 547) (.tip 858)) (.fork (.tip 407) (.tip 1191))))
    (.fork (.fork (.fork (.tip 114) (.tip 280)) (.fork (.tip 444) (.tip 554))) (.fork (.fork (.tip
    270) (.tip 933)) (.tip 349)))) (.fork (.fork (.fork (.fork (.tip 75) (.tip 532)) (.fork (.tip
    590) (.tip 1065))) (.fork (.fork (.tip 225) (.tip 703)) (.tip 334))) (.fork (.fork (.fork (.tip
    147) (.tip 828)) (.fork (.tip 448) (.tip 485))) (.fork (.fork (.tip 47) (.tip 975)) (.tip
    586))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip 672)) (.fork (.tip
    327) (.tip 764))) (.fork (.fork (.tip 171) (.tip 530)) (.fork (.tip 513) (.tip 728)))) (.fork
    (.fork (.fork (.tip 364) (.tip 196)) (.fork (.tip 526) (.tip 1077))) (.fork (.fork (.tip 394)
    (.tip 487)) (.tip 603)))) (.fork (.fork (.fork (.fork (.tip 48) (.tip 625)) (.fork (.tip 634)
    (.tip 1041))) (.fork (.fork (.tip 370) (.tip 876)) (.fork (.tip 245) (.tip 20)))) (.fork (.fork
    (.fork (.tip 126) (.tip 566)) (.fork (.tip 459) (.tip 277))) (.fork (.fork (.tip 319) (.tip
    945)) (.tip 416))))) (.fork (.fork (.fork (.fork (.fork (.tip 133) (.tip 214)) (.fork (.tip 354)
    (.tip 421))) (.fork (.fork (.tip 719) (.tip 482)) (.fork (.tip 775) (.tip 329)))) (.fork (.fork
    (.fork (.tip 130) (.tip 653)) (.fork (.tip 691) (.tip 1098))) (.fork (.fork (.tip 629) (.tip
    779)) (.tip 595)))) (.fork (.fork (.fork (.fork (.tip 69) (.tip 707)) (.fork (.tip 393) (.tip
    763))) (.fork (.fork (.tip 316) (.tip 152)) (.tip 91))) (.fork (.fork (.fork (.tip 311) (.tip
    822)) (.fork (.tip 389) (.tip 451))) (.fork (.fork (.tip 309) (.tip 661)) (.tip 226)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 681)) (.fork (.tip 643) (.tip 256))) (.fork
    (.fork (.tip 263) (.tip 211)) (.fork (.tip 749) (.tip 568)))) (.fork (.fork (.fork (.tip 359)
    (.tip 777)) (.fork (.tip 429) (.tip 623))) (.fork (.fork (.tip 739) (.tip 781)) (.tip 615))))
    (.fork (.fork (.fork (.fork (.tip 57) (.tip 732)) (.fork (.tip 68) (.tip 463))) (.fork (.fork
    (.tip 207) (.tip 628)) (.tip 266))) (.fork (.fork (.fork (.tip 135) (.tip 365)) (.fork (.tip
    761) (.tip 284))) (.fork (.fork (.tip 65) (.tip 190)) (.tip 642))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 17) (.tip 708)) (.fork (.tip 601) (.tip 446))) (.fork (.fork (.tip 186) (.tip 864))
    (.fork (.tip 541) (.tip 338)))) (.fork (.fork (.fork (.tip 120) (.tip 795)) (.fork (.tip 453)
    (.tip 1104))) (.fork (.fork (.tip 419) (.tip 737)) (.tip 624)))) (.fork (.fork (.fork (.fork
    (.tip 84) (.tip 67)) (.fork (.tip 721) (.tip 1071))) (.fork (.fork (.tip 442) (.tip 897)) (.tip
    11))) (.fork (.fork (.fork (.tip 159) (.tip 550)) (.fork (.tip 498) (.tip 1140))) (.fork (.fork
    (.tip 318) (.tip 283)) (.tip 55))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 4) (.tip 666)) (.fork (.tip 324) (.tip 118))) (.fork (.fork (.tip 505) (.tip 551))
    (.fork (.tip 647) (.tip 1143)))) (.fork (.fork (.fork (.tip 87) (.tip 762)) (.fork (.tip 722)
    (.tip 1074))) (.fork (.fork (.tip 237) (.tip 900)) (.tip 594)))) (.fork (.fork (.fork (.fork
    (.tip 42) (.tip 410)) (.fork (.tip 360) (.tip 1035))) (.fork (.fork (.tip 755) (.tip 867))
    (.fork (.tip 542) (.tip 221)))) (.fork (.fork (.fork (.tip 52) (.tip 400)) (.fork (.tip 456)
    (.tip 1110))) (.fork (.fork (.tip 500) (.tip 939)) (.tip 475))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 44) (.tip 684)) (.fork (.tip 644) (.tip 1011))) (.fork (.fork (.tip 514) (.tip
    610)) (.fork (.tip 531) (.tip 569)))) (.fork (.fork (.fork (.tip 102) (.tip 224)) (.fork (.tip
    435) (.tip 187))) (.fork (.fork (.tip 252) (.tip 782)) (.tip 343)))) (.fork (.fork (.fork (.fork
    (.tip 25) (.tip 706)) (.fork (.tip 356) (.tip 307))) (.fork (.fork (.tip 175) (.tip 298)) (.tip
    570))) (.fork (.fork (.fork (.tip 138) (.tip 813)) (.fork (.tip 797) (.tip 229))) (.fork (.fork
    (.tip 56) (.tip 960)) (.tip 385)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip
    675)) (.fork (.tip 333) (.tip 996))) (.fork (.fork (.tip 701) (.tip 260)) (.fork (.tip 794)
    (.tip 1158)))) (.fork (.fork (.fork (.tip 242) (.tip 275)) (.fork (.tip 527) (.tip 1083)))
    (.fork (.fork (.tip 673) (.tip 409)) (.tip 424)))) (.fork (.fork (.fork (.fork (.tip 51) (.tip
    726)) (.fork (.tip 635) (.tip 1047))) (.fork (.fork (.tip 371) (.tip 181)) (.fork (.tip 685)
    (.tip 38)))) (.fork (.fork (.fork (.tip 129) (.tip 161)) (.fork (.tip 465) (.tip 278))) (.fork
    (.fork (.tip 320) (.tip 571)) (.tip 497))))) (.fork (.fork (.fork (.fork (.fork (.tip 134) (.tip
    696)) (.fork (.tip 439) (.tip 445))) (.fork (.fork (.tip 665) (.tip 218)) (.fork (.tip 543)
    (.tip 1188)))) (.fork (.fork (.fork (.tip 131) (.tip 789)) (.fork (.tip 802) (.tip 1101)))
    (.fork (.fork (.tip 267) (.tip 930)) (.tip 621)))) (.fork (.fork (.fork (.fork (.tip 404) (.tip
    747)) (.fork (.tip 396) (.tip 508))) (.fork (.fork (.tip 347) (.tip 655)) (.tip 92))) (.fork
    (.fork (.fork (.tip 290) (.tip 766)) (.fork (.tip 492) (.tip 1134))) (.fork (.fork (.tip 312)
    (.tip 518)) (.tip 227))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 46) (.tip
    155)) (.fork (.tip 164) (.tip 987))) (.fork (.fork (.tip 168) (.tip 730)) (.fork (.tip 748)
    (.tip 1149)))) (.fork (.fork (.fork (.tip 93) (.tip 768)) (.fork (.tip 694) (.tip 503))) (.fork
    (.fork (.tip 559) (.tip 232)) (.tip 600)))) (.fork (.fork (.fork (.fork (.tip 101) (.tip 723))
    (.fork (.tip 366) (.tip 116))) (.fork (.fork (.tip 688) (.tip 873)) (.fork (.tip 555) (.tip
    1206)))) (.fork (.fork (.fork (.tip 104) (.tip 801)) (.fork (.tip 788) (.tip 325))) (.fork
    (.fork (.tip 285) (.tip 74)) (.tip 633))))) (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip
    690)) (.fork (.tip 478) (.tip 745))) (.fork (.fork (.tip 799) (.tip 855)) (.fork (.tip 803)
    (.tip 436)))) (.fork (.fork (.fork (.tip 193) (.tip 649)) (.fork (.tip 757) (.tip 98))) (.fork
    (.fork (.tip 261) (.tip 924)) (.tip 296)))) (.fork (.fork (.fork (.fork (.tip 535) (.tip 598))
    (.fork (.tip 390) (.tip 1059))) (.fork (.fork (.tip 222) (.tip 885)) (.tip 247))) (.fork (.fork
    (.fork (.tip 144) (.tip 819)) (.fork (.tip 646) (.tip 1131))) (.fork (.fork (.tip 61) (.tip
    969)) (.tip 469)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 13) (.tip 121)) (.fork
    (.tip 709) (.tip 1005))) (.fork (.fork (.tip 313) (.tip 846)) (.fork (.tip 772) (.tip 1170))))
    (.fork (.fork (.fork (.tip 31) (.tip 650)) (.fork (.tip 426) (.tip 1086))) (.fork (.fork (.tip
    674) (.tip 912)) (.tip 269)))) (.fork (.fork (.fork (.fork (.tip 584) (.tip 494)) (.fork (.tip
    355) (.tip 544))) (.fork (.fork (.tip 204) (.tip 733)) (.tip 88))) (.fork (.fork (.fork (.tip
    143) (.tip 208)) (.fork (.tip 474) (.tip 1119))) (.fork (.fork (.tip 294) (.tip 954)) (.tip
    698))))) (.fork (.fork (.fork (.fork (.fork (.tip 106) (.tip 705)) (.fork (.tip 176) (.tip
    607))) (.fork (.fork (.tip 183) (.tip 731)) (.fork (.tip 549) (.tip 1200)))) (.fork (.fork
    (.fork (.tip 110) (.tip 413)) (.fork (.tip 450) (.tip 455))) (.fork (.fork (.tip 279) (.tip
    724)) (.tip 2)))) (.fork (.fork (.fork (.fork (.tip 81) (.tip 753)) (.fork (.tip 402) (.tip
    328))) (.fork (.fork (.tip 231) (.tip 894)) (.tip 585))) (.fork (.fork (.fork (.tip 156) (.tip
    712)) (.fork (.tip 449) (.tip 512))) (.fork (.fork (.tip 71) (.tip 304)) (.tip 657))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 22) (.tip 154)) (.fork (.tip 163)
    (.tip 577))) (.fork (.fork (.tip 165) (.tip 716)) (.fork (.tip 507) (.tip 1146)))) (.fork (.fork
    (.fork (.tip 90) (.tip 765)) (.fork (.tip 414) (.tip 502))) (.fork (.fork (.tip 240) (.tip 903))
    (.tip 597)))) (.fork (.fork (.fork (.fork (.tip 59) (.tip 717)) (.fork (.tip 363) (.tip 1038)))
    (.fork (.fork (.tip 715) (.tip 870)) (.fork (.tip 244) (.tip 19)))) (.fork (.fork (.fork (.tip
    123) (.tip 619)) (.fork (.tip 787) (.tip 562))) (.fork (.fork (.tip 337) (.tip 942)) (.tip
    415))))) (.fork (.fork (.fork (.fork (.fork (.tip 43) (.tip 687)) (.fork (.tip 348) (.tip
    1017))) (.fork (.fork (.tip 515) (.tip 852)) (.fork (.tip 537) (.tip 1179)))) (.fork (.fork
    (.fork (.tip 108) (.tip 511)) (.fork (.tip 438) (.tip 188))) (.fork (.fork (.tip 255) (.tip
    637)) (.tip 344)))) (.fork (.fork (.fork (.fork (.tip 412) (.tip 778)) (.fork (.tip 205) (.tip
    1056))) (.fork (.fork (.tip 216) (.tip 882)) (.tip 576))) (.fork (.fork (.fork (.tip 434) (.tip
    816)) (.fork (.tip 383) (.tip 230))) (.fork (.fork (.tip 16) (.tip 966)) (.tip 651)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 23) (.tip 125)) (.fork (.tip 339) (.tip 1002))) (.fork
    (.fork (.tip 521) (.tip 523)) (.fork (.tip 361) (.tip 1164)))) (.fork (.fork (.fork (.tip 80)
    (.tip 302)) (.fork (.tip 490) (.tip 622))) (.fork (.fork (.tip 249) (.tip 909)) (.tip 425))))
    (.fork (.fork (.fork (.fork (.tip 54) (.tip 729)) (.fork (.tip 375) (.tip 1050))) (.fork (.fork
    (.tip 198) (.tip 879)) (.fork (.tip 686) (.tip 8)))) (.fork (.fork (.fork (.tip 132) (.tip 41))
    (.fork (.tip 760) (.tip 697))) (.fork (.fork (.tip 50) (.tip 951)) (.tip 557))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 124) (.tip 167)) (.fork (.tip 440) (.tip 563))) (.fork (.fork (.tip
    292) (.tip 239)) (.fork (.tip 546) (.tip 1194)))) (.fork (.fork (.fork (.tip 314) (.tip 792))
    (.fork (.tip 692) (.tip 454))) (.fork (.fork (.tip 273) (.tip 491)) (.tip 1)))) (.fork (.fork
    (.fork (.fork (.tip 322) (.tip 750)) (.fork (.tip 399) (.tip 422))) (.fork (.fork (.tip 373)
    (.tip 656)) (.tip 10))) (.fork (.fork (.fork (.tip 150) (.tip 831)) (.fork (.tip 495) (.tip
    1137))) (.fork (.fork (.tip 315) (.tip 978)) (.tip 49))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 9) (.tip 136)) (.fork (.tip 58) (.tip 990))) (.fork (.fork (.tip 700) (.tip
    840)) (.fork (.tip 516) (.tip 1152)))) (.fork (.fork (.fork (.tip 241) (.tip 274)) (.fork (.tip
    695) (.tip 140))) (.fork (.fork (.tip 560) (.tip 233)) (.tip 606)))) (.fork (.fork (.fork (.fork
    (.tip 262) (.tip 397)) (.fork (.tip 317) (.tip 677))) (.fork (.fork (.tip 689) (.tip 146))
    (.fork (.tip 558) (.tip 37)))) (.fork (.fork (.fork (.tip 157) (.tip 160)) (.fork (.tip 428)
    (.tip 326))) (.fork (.fork (.tip 350) (.tip 253)) (.tip 496))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 29) (.tip 693)) (.fork (.tip 727) (.tip 746))) (.fork (.fork (.tip 664) (.tip 217))
    (.fork (.tip 406) (.tip 1185)))) (.fork (.fork (.fork (.tip 194) (.tip 786)) (.fork (.tip 758)
    (.tip 553))) (.fork (.fork (.tip 264) (.tip 927)) (.tip 565)))) (.fork (.fork (.fork (.fork
    (.tip 616) (.tip 744)) (.fork (.tip 589) (.tip 743))) (.fork (.fork (.tip 346) (.tip 888)) (.tip
    248))) (.fork (.fork (.fork (.tip 289) (.tip 785)) (.fork (.tip 489) (.tip 484))) (.fork (.fork
    (.tip 112) (.tip 517)) (.tip 470)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 28) (.tip
    286)) (.fork (.tip 710) (.tip 1008))) (.fork (.fork (.tip 180) (.tip 281)) (.fork (.tip 528)
    (.tip 509)))) (.fork (.fork (.fork (.tip 99) (.tip 388)) (.fork (.tip 432) (.tip 1089))) (.fork
    (.fork (.tip 352) (.tip 473)) (.tip 301)))) (.fork (.fork (.fork (.fork (.tip 752) (.tip 332))
    (.fork (.tip 381) (.tip 545))) (.fork (.fork (.tip 210) (.tip 734)) (.tip 567))) (.fork (.fork
    (.fork (.tip 433) (.tip 810)) (.fork (.tip 477) (.tip 1122))) (.fork (.fork (.tip 297) (.tip
    957)) (.tip 645))))) (.fork (.fork (.fork (.fork (.fork (.tip 39) (.tip 149)) (.fork (.tip 460)
    (.tip 1032))) (.fork (.fork (.tip 754) (.tip 271)) (.fork (.tip 479) (.tip 220)))) (.fork (.fork
    (.fork (.tip 259) (.tip 632)) (.fork (.tip 670) (.tip 431))) (.fork (.fork (.tip 499) (.tip
    936)) (.tip 179)))) (.fork (.fork (.fork (.fork (.tip 574) (.tip 756)) (.fork (.tip 405) (.tip
    457))) (.fork (.fork (.tip 234) (.tip 172)) (.tip 588))) (.fork (.fork (.fork (.tip 162) (.tip
    713)) (.fork (.tip 581) (.tip 640))) (.fork (.fork (.tip 202) (.tip 305)) (.tip 660)))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x457ef1f467921d3f3b04d8c])) (.tip ([0x457ef1f4878fdd463b04d8c]))) (.fork (.tip
    ([0x457ef1f3f7919d483b04d8c])) (.tip ([0x457ef1f3f7921d413b18d8c])))) (.fork (.fork (.tip
    ([0x457ef1f3f7905d463b20d8c])) (.tip ([0x457ef1f3f7905d483b18d8c]))) (.tip
    ([0x457ef1f4678fdd483b04d8c])))) (.fork (.fork (.fork (.tip ([0x457ef1f467921d3f3b04d8c])) (.tip
    ([0x457ef1f3f7905d463b20d8c]))) (.tip ([0x457ef1f417919d483afcd8c]))) (.fork (.fork (.tip
    ([0x457ef1f4678fdd483b04d8c])) (.tip ([0x457ef1f4178fdd483b18d8c]))) (.tip
    ([0x457ef1f3f7905d463b20d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f3f7905d463b20d8c]))) (.tip
    ([0x457ef1f4178fdd463b20d8c]))) (.fork (.fork (.tip ([0x457ef1f4178fdd463b20d8c])) (.tip
    ([0x457ef1f4878fdd413b18d8c]))) (.tip ([0x457ef1f4678fdd483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.tip
    ([0x457ef1f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f417921d463afcd8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f4178fdd483b18d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.fork
    (.tip ([0x457ef1f4878fdd463b04d8c])) (.tip ([0x457ef1f3f7921d413b18d8c])))) (.fork (.fork (.tip
    ([0x457ef1f4878fdd463b04d8c])) (.tip ([0x457ef1f4878fdd413b18d8c]))) (.tip
    ([0x457ef1f4678fdd483b04d8c])))) (.fork (.fork (.fork (.tip ([0x457ef1f4178fdd463b20d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f3f7921d463b04d8c]))) (.fork (.fork (.tip
    ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f3f7905d483b18d8c]))) (.tip
    ([0x457ef1f3f7921d463b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x457ef1f467921d3f3b04d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.tip
    ([0x457ef1f3f7905d463b20d8c]))) (.fork (.fork (.tip ([0x457ef1f4178fdd463b20d8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.tip ([0x457ef1f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f4878fdd463b04d8c])) (.tip ([0x457ef1f4178fdd483b18d8c]))) (.tip
    ([0x457ef1f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f417919d483afcd8c])) (.tip
    ([0x457ef1f4878fdd413b18d8c]))) (.tip ([0x457ef1f4678fdd483b04d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x457ef1f3f7919d483b04d8c])) (.tip ([0x457ef1f4178fdd483b18d8c])))
    (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f4178fdd483b18d8c])))) (.fork (.fork
    (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip ([0x457ef1f4178fdd483b18d8c]))) (.tip
    ([0x457ef1f3f7905d483b18d8c])))) (.fork (.fork (.fork (.tip ([0x457ef1f4878fdd413b18d8c])) (.tip
    ([0x457ef1f3f7905d463b20d8c]))) (.tip ([0x457ef1f4178fdd483b18d8c]))) (.fork (.fork (.tip
    ([0x457ef1f417921d3f3b18d8c])) (.tip ([0x457ef1f3f7905d483b18d8c]))) (.tip
    ([0x457ef1f4678fdd483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x457ef1f467921d3f3b04d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.tip
    ([0x457ef1f417921d463afcd8c]))) (.fork (.fork (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.tip ([0x457ef1f4678fdd483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f4178fdd483b18d8c])) (.tip ([0x457ef1f417921d3f3b18d8c]))) (.tip
    ([0x457ef1f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7921d413b18d8c])) (.tip
    ([0x457ef1f417921d3f3b18d8c]))) (.tip ([0x457ef1f4678fdd483b04d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x457ef1f3f7921d413b18d8c])) (.tip ([0x457ef1f3f7921d463b04d8c]))) (.tip
    ([0x457ef1f4178fdd463b20d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip
    ([0x457ef1f4878fdd413b18d8c]))) (.tip ([0x457ef1f417919d483afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f3f7905d483b18d8c]))) (.tip
    ([0x457ef1f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f417921d3f3b18d8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.tip ([0x457ef1f3f7921d463b04d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x457ef1f4878fdd463b04d8c])) (.tip ([0x457ef1f3f7905d463b20d8c]))) (.tip
    ([0x457ef1f417919d483afcd8c]))) (.fork (.fork (.tip ([0x457ef1f4178fdd463b20d8c])) (.tip
    ([0x457ef1f3f7921d413b18d8c]))) (.tip ([0x457ef1f417921d463afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f417921d463afcd8c])) (.tip ([0x457ef1f417921d3f3b18d8c]))) (.tip
    ([0x457ef1f467921d3f3b04d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7905d483b18d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f4178fdd463b20d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.fork (.tip ([0x457ef1f417921d463afcd8c])) (.tip
    ([0x457ef1f4878fdd413b18d8c])))) (.fork (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.tip ([0x457ef1f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f467921d3f3b04d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.tip
    ([0x457ef1f417921d3f3b18d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7919d483b04d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f4678fdd483b04d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x457ef1f3f7919d483b04d8c])) (.tip ([0x457ef1f3f7905d463b20d8c]))) (.tip
    ([0x457ef1f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f4678fdd483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip ([0x457ef1f3f7905d463b20d8c]))) (.tip
    ([0x457ef1f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f417921d463afcd8c])) (.tip
    ([0x457ef1f4878fdd413b18d8c]))) (.tip ([0x457ef1f4678fdd483b04d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x457ef1f417919d483afcd8c])) (.tip ([0x457ef1f417921d463afcd8c]))) (.tip
    ([0x457ef1f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f467921d3f3b04d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f417919d483afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip ([0x457ef1f3f7905d483b18d8c]))) (.tip
    ([0x457ef1f417921d463afcd8c]))) (.fork (.fork (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f4878fdd463b04d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x457ef1f4678fdd483b04d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.tip
    ([0x457ef1f3f7919d483b04d8c]))) (.fork (.fork (.tip ([0x457ef1f4878fdd463b04d8c])) (.tip
    ([0x457ef1f417921d3f3b18d8c]))) (.tip ([0x457ef1f417921d463afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f4678fdd483b04d8c])) (.tip ([0x457ef1f4178fdd483b18d8c]))) (.tip
    ([0x457ef1f417921d463afcd8c]))) (.fork (.fork (.tip ([0x457ef1f417919d483afcd8c])) (.tip
    ([0x457ef1f4878fdd413b18d8c]))) (.tip ([0x457ef1f4178fdd483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x457ef1f4678fdd483b04d8c])) (.tip ([0x457ef1f417921d3f3b18d8c])))
    (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f3f7921d413b18d8c])))) (.fork (.fork
    (.tip ([0x457ef1f4178fdd463b20d8c])) (.tip ([0x457ef1f4878fdd413b18d8c]))) (.tip
    ([0x457ef1f3f7919d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x457ef1f417921d3f3b18d8c])) (.tip
    ([0x457ef1f3f7921d413b18d8c]))) (.tip ([0x457ef1f417919d483afcd8c]))) (.fork (.fork (.tip
    ([0x457ef1f3f7905d483b18d8c])) (.tip ([0x457ef1f3f7905d483b18d8c]))) (.tip
    ([0x457ef1f3f7919d483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x457ef1f467921d3f3b04d8c])) (.tip ([0x457ef1f3f7921d463b04d8c]))) (.tip
    ([0x457ef1f4178fdd463b20d8c]))) (.fork (.fork (.tip ([0x457ef1f417921d463afcd8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.tip ([0x457ef1f417919d483afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f417921d3f3b18d8c]))) (.tip
    ([0x457ef1f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip
    ([0x457ef1f3f7921d413b18d8c]))) (.tip ([0x457ef1f4678fdd483b04d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x457ef1f3f7921d413b18d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.tip
    ([0x457ef1f417921d463afcd8c]))) (.fork (.fork (.tip ([0x457ef1f417919d483afcd8c])) (.tip
    ([0x457ef1f3f7921d413b18d8c]))) (.tip ([0x457ef1f4678fdd483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.tip
    ([0x457ef1f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.tip ([0x457ef1f4878fdd413b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x457ef1f4878fdd413b18d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.tip
    ([0x457ef1f4678fdd483b04d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7905d483b18d8c])) (.tip
    ([0x457ef1f3f7921d413b18d8c]))) (.tip ([0x457ef1f4178fdd463b20d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip ([0x457ef1f3f7905d483b18d8c]))) (.tip
    ([0x457ef1f417919d483afcd8c]))) (.fork (.fork (.tip ([0x457ef1f4678fdd483b04d8c])) (.tip
    ([0x457ef1f4878fdd413b18d8c]))) (.tip ([0x457ef1f3f7921d413b18d8c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x457ef1f4678fdd483b04d8c])) (.tip
    ([0x457ef1f3f7921d413b18d8c]))) (.fork (.tip ([0x457ef1f417919d483afcd8c])) (.tip
    ([0x457ef1f4878fdd413b18d8c])))) (.fork (.fork (.tip ([0x457ef1f4878fdd463b04d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.tip
    ([0x457ef1f417921d3f3b18d8c]))) (.fork (.fork (.tip ([0x457ef1f4678fdd483b04d8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.tip ([0x457ef1f4678fdd483b04d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x457ef1f4678fdd483b04d8c])) (.tip ([0x457ef1f3f7905d463b20d8c]))) (.tip
    ([0x457ef1f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f4178fdd463b20d8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.tip ([0x457ef1f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip ([0x457ef1f3f7921d463b04d8c]))) (.tip
    ([0x457ef1f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f4878fdd463b04d8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.tip ([0x457ef1f4178fdd483b18d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x457ef1f3f7919d483b04d8c])) (.tip ([0x457ef1f3f7921d463b04d8c]))) (.fork
    (.tip ([0x457ef1f4178fdd463b20d8c])) (.tip ([0x457ef1f417921d3f3b18d8c])))) (.fork (.fork (.tip
    ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f4878fdd413b18d8c]))) (.tip
    ([0x457ef1f3f7919d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x457ef1f4178fdd463b20d8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.tip ([0x457ef1f3f7921d463b04d8c]))) (.fork (.fork (.tip
    ([0x457ef1f4178fdd463b20d8c])) (.tip ([0x457ef1f4178fdd483b18d8c]))) (.tip
    ([0x457ef1f417921d463afcd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x457ef1f467921d3f3b04d8c])) (.tip ([0x457ef1f3f7921d463b04d8c]))) (.tip
    ([0x457ef1f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f4178fdd463b20d8c])) (.tip
    ([0x457ef1f417921d3f3b18d8c]))) (.tip ([0x457ef1f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7919d483b04d8c])) (.tip ([0x457ef1f4178fdd483b18d8c]))) (.tip
    ([0x457ef1f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7919d483b04d8c])) (.tip
    ([0x457ef1f4878fdd413b18d8c]))) (.tip ([0x457ef1f4178fdd483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x457ef1f467921d3f3b04d8c])) (.tip ([0x457ef1f3f7921d413b18d8c])))
    (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f3f7905d483b18d8c])))) (.fork (.fork
    (.tip ([0x457ef1f4178fdd463b20d8c])) (.tip ([0x457ef1f417921d3f3b18d8c]))) (.tip
    ([0x457ef1f417919d483afcd8c])))) (.fork (.fork (.fork (.tip ([0x457ef1f3f7921d413b18d8c])) (.tip
    ([0x457ef1f4178fdd463b20d8c]))) (.tip ([0x457ef1f3f7921d413b18d8c]))) (.fork (.fork (.tip
    ([0x457ef1f4178fdd483b18d8c])) (.tip ([0x457ef1f4178fdd483b18d8c]))) (.tip
    ([0x457ef1f4178fdd483b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x457ef1f417921d3f3b18d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.tip
    ([0x457ef1f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.tip ([0x457ef1f417919d483afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f4178fdd483b18d8c])) (.tip ([0x457ef1f3f7921d413b18d8c]))) (.tip
    ([0x457ef1f417921d463afcd8c]))) (.fork (.fork (.tip ([0x457ef1f417921d463afcd8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.tip ([0x457ef1f3f7919d483b04d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x457ef1f4878fdd413b18d8c])) (.tip ([0x457ef1f4878fdd463b04d8c]))) (.tip
    ([0x457ef1f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f467921d3f3b04d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f4178fdd483b18d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f417921d463afcd8c])) (.tip ([0x457ef1f4178fdd483b18d8c]))) (.tip
    ([0x457ef1f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f4178fdd483b18d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f4178fdd483b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x457ef1f4878fdd413b18d8c])) (.tip ([0x457ef1f3f7905d463b20d8c]))) (.tip
    ([0x457ef1f3f7919d483b04d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip
    ([0x457ef1f417921d3f3b18d8c]))) (.tip ([0x457ef1f4878fdd463b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f4178fdd483b18d8c]))) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7905d483b18d8c])) (.tip
    ([0x457ef1f3f7921d413b18d8c]))) (.tip ([0x457ef1f4178fdd463b20d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x457ef1f4878fdd463b04d8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.fork (.tip ([0x457ef1f417921d463afcd8c])) (.tip
    ([0x457ef1f4878fdd413b18d8c])))) (.fork (.fork (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f4678fdd483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f4878fdd413b18d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7919d483b04d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f4178fdd483b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x457ef1f417919d483afcd8c])) (.tip ([0x457ef1f3f7905d463b20d8c]))) (.tip
    ([0x457ef1f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f4178fdd483b18d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.tip
    ([0x457ef1f417921d463afcd8c]))) (.fork (.fork (.tip ([0x457ef1f3f7921d413b18d8c])) (.tip
    ([0x457ef1f3f7921d413b18d8c]))) (.tip ([0x457ef1f4178fdd483b18d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x457ef1f417919d483afcd8c])) (.tip ([0x457ef1f3f7921d463b04d8c]))) (.tip
    ([0x457ef1f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f4678fdd483b04d8c])) (.tip
    ([0x457ef1f3f7921d413b18d8c]))) (.tip ([0x457ef1f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f4178fdd483b18d8c]))) (.tip
    ([0x457ef1f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip
    ([0x457ef1f3f7905d483b18d8c]))) (.tip ([0x457ef1f4178fdd463b20d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f4178fdd463b20d8c]))) (.tip
    ([0x457ef1f417919d483afcd8c]))) (.fork (.fork (.tip ([0x457ef1f4178fdd463b20d8c])) (.tip
    ([0x457ef1f417921d3f3b18d8c]))) (.tip ([0x457ef1f3f7921d463b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f4178fdd483b18d8c]))) (.tip
    ([0x457ef1f467921d3f3b04d8c]))) (.fork (.fork (.tip ([0x457ef1f417919d483afcd8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f3f7905d483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x457ef1f4878fdd463b04d8c])) (.tip ([0x457ef1f4178fdd463b20d8c])))
    (.fork (.tip ([0x457ef1f417921d463afcd8c])) (.tip ([0x457ef1f417921d3f3b18d8c])))) (.fork (.fork
    (.tip ([0x457ef1f4878fdd463b04d8c])) (.tip ([0x457ef1f4878fdd413b18d8c]))) (.tip
    ([0x457ef1f4678fdd483b04d8c])))) (.fork (.fork (.fork (.tip ([0x457ef1f4878fdd463b04d8c])) (.tip
    ([0x457ef1f417921d3f3b18d8c]))) (.tip ([0x457ef1f417919d483afcd8c]))) (.fork (.fork (.tip
    ([0x457ef1f417921d463afcd8c])) (.tip ([0x457ef1f4178fdd483b18d8c]))) (.tip
    ([0x457ef1f417919d483afcd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x457ef1f467921d3f3b04d8c])) (.tip ([0x457ef1f4878fdd463b04d8c]))) (.tip
    ([0x457ef1f3f7905d463b20d8c]))) (.fork (.fork (.tip ([0x457ef1f4878fdd463b04d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f3f7905d483b18d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f417921d463afcd8c])) (.tip ([0x457ef1f3f7921d413b18d8c]))) (.tip
    ([0x457ef1f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f417919d483afcd8c])) (.tip
    ([0x457ef1f417921d3f3b18d8c]))) (.tip ([0x457ef1f4178fdd483b18d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x457ef1f4878fdd413b18d8c])) (.tip ([0x457ef1f3f7905d463b20d8c]))) (.tip
    ([0x457ef1f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x457ef1f3f7919d483b04d8c])) (.tip
    ([0x457ef1f417921d3f3b18d8c]))) (.tip ([0x457ef1f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip ([0x457ef1f3f7905d463b20d8c]))) (.tip
    ([0x457ef1f417921d463afcd8c]))) (.fork (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f4178fdd483b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x457ef1f3f7921d463b04d8c])) (.tip ([0x457ef1f3f7905d463b20d8c]))) (.tip
    ([0x457ef1f417919d483afcd8c]))) (.fork (.fork (.tip ([0x457ef1f3f7919d483b04d8c])) (.tip
    ([0x457ef1f417921d3f3b18d8c]))) (.tip ([0x457ef1f4178fdd463b20d8c])))) (.fork (.fork (.fork
    (.tip ([0x457ef1f3f7905d463b20d8c])) (.tip ([0x457ef1f3f7905d483b18d8c]))) (.tip
    ([0x457ef1f3f7919d483b04d8c]))) (.fork (.fork (.tip ([0x457ef1f4178fdd483b18d8c])) (.tip
    ([0x457ef1f4178fdd483b18d8c]))) (.tip ([0x457ef1f4878fdd413b18d8c])))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3c7f15f467921d3f3b04d8c])) (.tip
    ([0x3c7f15f4878fdd463b04d8c]))) (.fork (.tip ([0x3c7f15f3f7919d483b04d8c])) (.tip
    ([0x3c7f15f3f7921d413b18d8c])))) (.fork (.fork (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f4678fdd483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f467921d3f3b04d8c])) (.tip ([0x3c7f15f3f7905d463b20d8c]))) (.tip
    ([0x3c7f15f417919d483afcd8c]))) (.fork (.fork (.tip ([0x3c7f15f4678fdd483b04d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f3f7905d463b20d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f3f7905d463b20d8c]))) (.tip
    ([0x3c7f15f4178fdd463b20d8c]))) (.fork (.fork (.tip ([0x3c7f15f4178fdd463b20d8c])) (.tip
    ([0x3c7f15f4878fdd413b18d8c]))) (.tip ([0x3c7f15f4678fdd483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.tip
    ([0x3c7f15f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f417921d463afcd8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f4178fdd483b18d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.fork
    (.tip ([0x3c7f15f4878fdd463b04d8c])) (.tip ([0x3c7f15f3f7921d413b18d8c])))) (.fork (.fork (.tip
    ([0x3c7f15f4878fdd463b04d8c])) (.tip ([0x3c7f15f4878fdd413b18d8c]))) (.tip
    ([0x3c7f15f4678fdd483b04d8c])))) (.fork (.fork (.fork (.tip ([0x3c7f15f4178fdd463b20d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f3f7921d463b04d8c]))) (.fork (.fork (.tip
    ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f3f7905d483b18d8c]))) (.tip
    ([0x3c7f15f3f7921d463b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3c7f15f467921d3f3b04d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.tip
    ([0x3c7f15f3f7905d463b20d8c]))) (.fork (.fork (.tip ([0x3c7f15f4178fdd463b20d8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f4878fdd463b04d8c])) (.tip ([0x3c7f15f4178fdd483b18d8c]))) (.tip
    ([0x3c7f15f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f417919d483afcd8c])) (.tip
    ([0x3c7f15f4878fdd413b18d8c]))) (.tip ([0x3c7f15f4678fdd483b04d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3c7f15f3f7919d483b04d8c])) (.tip ([0x3c7f15f4178fdd483b18d8c])))
    (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f4178fdd483b18d8c])))) (.fork (.fork
    (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip ([0x3c7f15f4178fdd483b18d8c]))) (.tip
    ([0x3c7f15f3f7905d483b18d8c])))) (.fork (.fork (.fork (.tip ([0x3c7f15f4878fdd413b18d8c])) (.tip
    ([0x3c7f15f3f7905d463b20d8c]))) (.tip ([0x3c7f15f4178fdd483b18d8c]))) (.fork (.fork (.tip
    ([0x3c7f15f417921d3f3b18d8c])) (.tip ([0x3c7f15f3f7905d483b18d8c]))) (.tip
    ([0x3c7f15f4678fdd483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3c7f15f467921d3f3b04d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.tip
    ([0x3c7f15f417921d463afcd8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f4678fdd483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f4178fdd483b18d8c])) (.tip ([0x3c7f15f417921d3f3b18d8c]))) (.tip
    ([0x3c7f15f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7921d413b18d8c])) (.tip
    ([0x3c7f15f417921d3f3b18d8c]))) (.tip ([0x3c7f15f4678fdd483b04d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3c7f15f3f7921d413b18d8c])) (.tip ([0x3c7f15f3f7921d463b04d8c]))) (.tip
    ([0x3c7f15f4178fdd463b20d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip
    ([0x3c7f15f4878fdd413b18d8c]))) (.tip ([0x3c7f15f417919d483afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f3f7905d483b18d8c]))) (.tip
    ([0x3c7f15f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f417921d3f3b18d8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f3f7921d463b04d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3c7f15f4878fdd463b04d8c])) (.tip ([0x3c7f15f3f7905d463b20d8c]))) (.tip
    ([0x3c7f15f417919d483afcd8c]))) (.fork (.fork (.tip ([0x3c7f15f4178fdd463b20d8c])) (.tip
    ([0x3c7f15f3f7921d413b18d8c]))) (.tip ([0x3c7f15f417921d463afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f417921d463afcd8c])) (.tip ([0x3c7f15f417921d3f3b18d8c]))) (.tip
    ([0x3c7f15f467921d3f3b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7905d483b18d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f4178fdd463b20d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.fork (.tip ([0x3c7f15f417921d463afcd8c])) (.tip
    ([0x3c7f15f4878fdd413b18d8c])))) (.fork (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f467921d3f3b04d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.tip
    ([0x3c7f15f417921d3f3b18d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7919d483b04d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f4678fdd483b04d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3c7f15f3f7919d483b04d8c])) (.tip ([0x3c7f15f3f7905d463b20d8c]))) (.tip
    ([0x3c7f15f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f4678fdd483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip ([0x3c7f15f3f7905d463b20d8c]))) (.tip
    ([0x3c7f15f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f417921d463afcd8c])) (.tip
    ([0x3c7f15f4878fdd413b18d8c]))) (.tip ([0x3c7f15f4678fdd483b04d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3c7f15f417919d483afcd8c])) (.tip ([0x3c7f15f417921d463afcd8c]))) (.tip
    ([0x3c7f15f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f467921d3f3b04d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f417919d483afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip ([0x3c7f15f3f7905d483b18d8c]))) (.tip
    ([0x3c7f15f417921d463afcd8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f4878fdd463b04d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3c7f15f4678fdd483b04d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.tip
    ([0x3c7f15f3f7919d483b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f4878fdd463b04d8c])) (.tip
    ([0x3c7f15f417921d3f3b18d8c]))) (.tip ([0x3c7f15f417921d463afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f4678fdd483b04d8c])) (.tip ([0x3c7f15f4178fdd483b18d8c]))) (.tip
    ([0x3c7f15f417921d463afcd8c]))) (.fork (.fork (.tip ([0x3c7f15f417919d483afcd8c])) (.tip
    ([0x3c7f15f4878fdd413b18d8c]))) (.tip ([0x3c7f15f4178fdd483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3c7f15f4678fdd483b04d8c])) (.tip ([0x3c7f15f417921d3f3b18d8c])))
    (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f3f7921d413b18d8c])))) (.fork (.fork
    (.tip ([0x3c7f15f4178fdd463b20d8c])) (.tip ([0x3c7f15f4878fdd413b18d8c]))) (.tip
    ([0x3c7f15f3f7919d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x3c7f15f417921d3f3b18d8c])) (.tip
    ([0x3c7f15f3f7921d413b18d8c]))) (.tip ([0x3c7f15f417919d483afcd8c]))) (.fork (.fork (.tip
    ([0x3c7f15f3f7905d483b18d8c])) (.tip ([0x3c7f15f3f7905d483b18d8c]))) (.tip
    ([0x3c7f15f3f7919d483b04d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3c7f15f467921d3f3b04d8c])) (.tip ([0x3c7f15f3f7921d463b04d8c]))) (.tip
    ([0x3c7f15f4178fdd463b20d8c]))) (.fork (.fork (.tip ([0x3c7f15f417921d463afcd8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f417919d483afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f417921d3f3b18d8c]))) (.tip
    ([0x3c7f15f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip
    ([0x3c7f15f3f7921d413b18d8c]))) (.tip ([0x3c7f15f4678fdd483b04d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3c7f15f3f7921d413b18d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.tip
    ([0x3c7f15f417921d463afcd8c]))) (.fork (.fork (.tip ([0x3c7f15f417919d483afcd8c])) (.tip
    ([0x3c7f15f3f7921d413b18d8c]))) (.tip ([0x3c7f15f4678fdd483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.tip
    ([0x3c7f15f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f4878fdd413b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3c7f15f4878fdd413b18d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.tip
    ([0x3c7f15f4678fdd483b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7905d483b18d8c])) (.tip
    ([0x3c7f15f3f7921d413b18d8c]))) (.tip ([0x3c7f15f4178fdd463b20d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip ([0x3c7f15f3f7905d483b18d8c]))) (.tip
    ([0x3c7f15f417919d483afcd8c]))) (.fork (.fork (.tip ([0x3c7f15f4678fdd483b04d8c])) (.tip
    ([0x3c7f15f4878fdd413b18d8c]))) (.tip ([0x3c7f15f3f7921d413b18d8c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3c7f15f4678fdd483b04d8c])) (.tip
    ([0x3c7f15f3f7921d413b18d8c]))) (.fork (.tip ([0x3c7f15f417919d483afcd8c])) (.tip
    ([0x3c7f15f4878fdd413b18d8c])))) (.fork (.fork (.tip ([0x3c7f15f4878fdd463b04d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.tip
    ([0x3c7f15f417921d3f3b18d8c]))) (.fork (.fork (.tip ([0x3c7f15f4678fdd483b04d8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f4678fdd483b04d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3c7f15f4678fdd483b04d8c])) (.tip ([0x3c7f15f3f7905d463b20d8c]))) (.tip
    ([0x3c7f15f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f4178fdd463b20d8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip ([0x3c7f15f3f7921d463b04d8c]))) (.tip
    ([0x3c7f15f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f4878fdd463b04d8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f4178fdd483b18d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3c7f15f3f7919d483b04d8c])) (.tip ([0x3c7f15f3f7921d463b04d8c]))) (.fork
    (.tip ([0x3c7f15f4178fdd463b20d8c])) (.tip ([0x3c7f15f417921d3f3b18d8c])))) (.fork (.fork (.tip
    ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f4878fdd413b18d8c]))) (.tip
    ([0x3c7f15f3f7919d483b04d8c])))) (.fork (.fork (.fork (.tip ([0x3c7f15f4178fdd463b20d8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f3f7921d463b04d8c]))) (.fork (.fork (.tip
    ([0x3c7f15f4178fdd463b20d8c])) (.tip ([0x3c7f15f4178fdd483b18d8c]))) (.tip
    ([0x3c7f15f417921d463afcd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3c7f15f467921d3f3b04d8c])) (.tip ([0x3c7f15f3f7921d463b04d8c]))) (.tip
    ([0x3c7f15f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f4178fdd463b20d8c])) (.tip
    ([0x3c7f15f417921d3f3b18d8c]))) (.tip ([0x3c7f15f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7919d483b04d8c])) (.tip ([0x3c7f15f4178fdd483b18d8c]))) (.tip
    ([0x3c7f15f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7919d483b04d8c])) (.tip
    ([0x3c7f15f4878fdd413b18d8c]))) (.tip ([0x3c7f15f4178fdd483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3c7f15f467921d3f3b04d8c])) (.tip ([0x3c7f15f3f7921d413b18d8c])))
    (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f3f7905d483b18d8c])))) (.fork (.fork
    (.tip ([0x3c7f15f4178fdd463b20d8c])) (.tip ([0x3c7f15f417921d3f3b18d8c]))) (.tip
    ([0x3c7f15f417919d483afcd8c])))) (.fork (.fork (.fork (.tip ([0x3c7f15f3f7921d413b18d8c])) (.tip
    ([0x3c7f15f4178fdd463b20d8c]))) (.tip ([0x3c7f15f3f7921d413b18d8c]))) (.fork (.fork (.tip
    ([0x3c7f15f4178fdd483b18d8c])) (.tip ([0x3c7f15f4178fdd483b18d8c]))) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3c7f15f417921d3f3b18d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.tip
    ([0x3c7f15f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f417919d483afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f4178fdd483b18d8c])) (.tip ([0x3c7f15f3f7921d413b18d8c]))) (.tip
    ([0x3c7f15f417921d463afcd8c]))) (.fork (.fork (.tip ([0x3c7f15f417921d463afcd8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f3f7919d483b04d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3c7f15f4878fdd413b18d8c])) (.tip ([0x3c7f15f4878fdd463b04d8c]))) (.tip
    ([0x3c7f15f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f467921d3f3b04d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f4178fdd483b18d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f417921d463afcd8c])) (.tip ([0x3c7f15f4178fdd483b18d8c]))) (.tip
    ([0x3c7f15f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f4178fdd483b18d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f4178fdd483b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3c7f15f4878fdd413b18d8c])) (.tip ([0x3c7f15f3f7905d463b20d8c]))) (.tip
    ([0x3c7f15f3f7919d483b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip
    ([0x3c7f15f417921d3f3b18d8c]))) (.tip ([0x3c7f15f4878fdd463b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f4178fdd483b18d8c]))) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7905d483b18d8c])) (.tip
    ([0x3c7f15f3f7921d413b18d8c]))) (.tip ([0x3c7f15f4178fdd463b20d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3c7f15f4878fdd463b04d8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.fork (.tip ([0x3c7f15f417921d463afcd8c])) (.tip
    ([0x3c7f15f4878fdd413b18d8c])))) (.fork (.fork (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f4678fdd483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f4878fdd413b18d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7919d483b04d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f4178fdd483b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3c7f15f417919d483afcd8c])) (.tip ([0x3c7f15f3f7905d463b20d8c]))) (.tip
    ([0x3c7f15f3f7921d463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f4178fdd483b18d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.tip
    ([0x3c7f15f417921d463afcd8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7921d413b18d8c])) (.tip
    ([0x3c7f15f3f7921d413b18d8c]))) (.tip ([0x3c7f15f4178fdd483b18d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3c7f15f417919d483afcd8c])) (.tip ([0x3c7f15f3f7921d463b04d8c]))) (.tip
    ([0x3c7f15f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f4678fdd483b04d8c])) (.tip
    ([0x3c7f15f3f7921d413b18d8c]))) (.tip ([0x3c7f15f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f4178fdd483b18d8c]))) (.tip
    ([0x3c7f15f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip
    ([0x3c7f15f3f7905d483b18d8c]))) (.tip ([0x3c7f15f4178fdd463b20d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c]))) (.tip
    ([0x3c7f15f417919d483afcd8c]))) (.fork (.fork (.tip ([0x3c7f15f4178fdd463b20d8c])) (.tip
    ([0x3c7f15f417921d3f3b18d8c]))) (.tip ([0x3c7f15f3f7921d463b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f4178fdd483b18d8c]))) (.tip
    ([0x3c7f15f467921d3f3b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f417919d483afcd8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f3f7905d483b18d8c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x3c7f15f4878fdd463b04d8c])) (.tip ([0x3c7f15f4178fdd463b20d8c])))
    (.fork (.tip ([0x3c7f15f417921d463afcd8c])) (.tip ([0x3c7f15f417921d3f3b18d8c])))) (.fork (.fork
    (.tip ([0x3c7f15f4878fdd463b04d8c])) (.tip ([0x3c7f15f4878fdd413b18d8c]))) (.tip
    ([0x3c7f15f4678fdd483b04d8c])))) (.fork (.fork (.fork (.tip ([0x3c7f15f4878fdd463b04d8c])) (.tip
    ([0x3c7f15f417921d3f3b18d8c]))) (.tip ([0x3c7f15f417919d483afcd8c]))) (.fork (.fork (.tip
    ([0x3c7f15f417921d463afcd8c])) (.tip ([0x3c7f15f4178fdd483b18d8c]))) (.tip
    ([0x3c7f15f417919d483afcd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3c7f15f467921d3f3b04d8c])) (.tip ([0x3c7f15f4878fdd463b04d8c]))) (.tip
    ([0x3c7f15f3f7905d463b20d8c]))) (.fork (.fork (.tip ([0x3c7f15f4878fdd463b04d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f3f7905d483b18d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f417921d463afcd8c])) (.tip ([0x3c7f15f3f7921d413b18d8c]))) (.tip
    ([0x3c7f15f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f417919d483afcd8c])) (.tip
    ([0x3c7f15f417921d3f3b18d8c]))) (.tip ([0x3c7f15f4178fdd483b18d8c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3c7f15f4878fdd413b18d8c])) (.tip ([0x3c7f15f3f7905d463b20d8c]))) (.tip
    ([0x3c7f15f4878fdd463b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7919d483b04d8c])) (.tip
    ([0x3c7f15f417921d3f3b18d8c]))) (.tip ([0x3c7f15f3f7919d483b04d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip ([0x3c7f15f3f7905d463b20d8c]))) (.tip
    ([0x3c7f15f417921d463afcd8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f4178fdd483b18d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x3c7f15f3f7921d463b04d8c])) (.tip ([0x3c7f15f3f7905d463b20d8c]))) (.tip
    ([0x3c7f15f417919d483afcd8c]))) (.fork (.fork (.tip ([0x3c7f15f3f7919d483b04d8c])) (.tip
    ([0x3c7f15f417921d3f3b18d8c]))) (.tip ([0x3c7f15f4178fdd463b20d8c])))) (.fork (.fork (.fork
    (.tip ([0x3c7f15f3f7905d463b20d8c])) (.tip ([0x3c7f15f3f7905d483b18d8c]))) (.tip
    ([0x3c7f15f3f7919d483b04d8c]))) (.fork (.fork (.tip ([0x3c7f15f4178fdd483b18d8c])) (.tip
    ([0x3c7f15f4178fdd483b18d8c]))) (.tip ([0x3c7f15f4878fdd413b18d8c]))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x467d21d453b04d88])) (.tip ([0x467d15d483b04d88]))) (.fork (.tip
    ([0x467d15d483b04d88])) (.tip ([0x487d15d413b18d88])))) (.fork (.fork (.tip
    ([0x417d15d463b20d88])) (.tip ([0x417d15d483b18d88]))) (.tip ([0x417d21d463b14d88])))) (.fork
    (.fork (.fork (.tip ([0x467d21d453b04d88])) (.tip ([0x457d21d463b04d88]))) (.tip
    ([0x457d05d463b20d88]))) (.fork (.fork (.tip ([0x467d15d483b04d88])) (.tip
    ([0x417d15d483b18d88]))) (.tip ([0x457d19d483b04d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x417d15d463b20d88]))) (.fork (.tip ([0x457d21d463b04d88]))
    (.tip ([0x417d15d483b18d88])))) (.fork (.fork (.tip ([0x417d15d463b20d88])) (.tip
    ([0x487d15d413b18d88]))) (.tip ([0x467d15d483b04d88])))) (.fork (.fork (.fork (.tip
    ([0x457d05d463b20d88])) (.tip ([0x457d05d483b18d88]))) (.tip ([0x417d19d483b14d88]))) (.fork
    (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x417d15d483b18d88]))) (.tip
    ([0x417d15d483b18d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x457d21d463b04d88]))
    (.tip ([0x457d21d413b18d88]))) (.fork (.tip ([0x457d21d463b04d88])) (.tip
    ([0x417d15d483b18d88])))) (.fork (.fork (.tip ([0x467d21d453b04d88])) (.tip
    ([0x457d05d483b18d88]))) (.tip ([0x417d15d483b18d88])))) (.fork (.fork (.fork (.tip
    ([0x417d15d463b20d88])) (.tip ([0x417d15d463b20d88]))) (.tip ([0x417d19d483b14d88]))) (.fork
    (.fork (.tip ([0x417d21d463b14d88])) (.tip ([0x417d15d483b18d88]))) (.tip
    ([0x457d05d463b20d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x467d21d453b04d88])) (.tip
    ([0x457d05d463b20d88]))) (.tip ([0x487d15d463b04d88]))) (.fork (.fork (.tip
    ([0x417d15d463b20d88])) (.tip ([0x417d21d453b18d88]))) (.tip ([0x457d19d483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x487d15d463b04d88])) (.tip ([0x417d15d463b20d88]))) (.tip
    ([0x487d15d463b04d88]))) (.fork (.fork (.tip ([0x417d19d483b14d88])) (.tip
    ([0x487d15d413b18d88]))) (.tip ([0x417d15d483b18d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x457d19d483b04d88])) (.tip ([0x417d15d483b18d88]))) (.fork (.tip
    ([0x417d19d483b14d88])) (.tip ([0x417d15d483b18d88])))) (.fork (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d05d483b18d88]))) (.tip ([0x417d21d463b14d88])))) (.fork
    (.fork (.fork (.tip ([0x487d15d413b18d88])) (.tip ([0x457d05d463b20d88]))) (.tip
    ([0x417d19d483b14d88]))) (.fork (.fork (.tip ([0x457d19d483b04d88])) (.tip
    ([0x417d21d453b18d88]))) (.tip ([0x417d21d463b14d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x467d21d453b04d88])) (.tip ([0x457d21d463b04d88]))) (.tip ([0x487d15d463b04d88]))) (.fork
    (.fork (.tip ([0x417d21d463b14d88])) (.tip ([0x457d05d483b18d88]))) (.tip
    ([0x417d19d483b14d88])))) (.fork (.fork (.fork (.tip ([0x457d05d483b18d88])) (.tip
    ([0x457d05d463b20d88]))) (.tip ([0x457d21d463b04d88]))) (.fork (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d05d483b18d88]))) (.tip ([0x417d21d463b14d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x457d21d413b18d88])) (.tip ([0x417d15d483b18d88]))) (.fork
    (.tip ([0x487d15d463b04d88])) (.tip ([0x487d15d413b18d88])))) (.fork (.fork (.tip
    ([0x417d19d483b14d88])) (.tip ([0x417d21d453b18d88]))) (.tip ([0x467d15d483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x417d21d453b18d88]))) (.tip
    ([0x457d21d413b18d88]))) (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip
    ([0x457d05d483b18d88]))) (.tip ([0x467d15d483b04d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x417d15d463b20d88]))) (.tip ([0x417d15d463b20d88]))) (.fork
    (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x417d15d483b18d88]))) (.tip
    ([0x417d19d483b14d88])))) (.fork (.fork (.fork (.tip ([0x417d21d463b14d88])) (.tip
    ([0x457d21d413b18d88]))) (.tip ([0x457d21d463b04d88]))) (.fork (.fork (.tip
    ([0x417d19d483b14d88])) (.tip ([0x457d21d413b18d88]))) (.tip ([0x417d15d483b18d88]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip
    ([0x417d15d483b18d88]))) (.fork (.tip ([0x457d05d483b18d88])) (.tip ([0x417d15d483b18d88]))))
    (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x417d21d453b18d88]))) (.tip
    ([0x487d15d463b04d88])))) (.fork (.fork (.fork (.tip ([0x487d15d413b18d88])) (.tip
    ([0x417d15d463b20d88]))) (.tip ([0x457d19d483b04d88]))) (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x417d21d453b18d88]))) (.tip ([0x417d21d463b14d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x457d19d483b04d88])) (.tip ([0x457d21d463b04d88]))) (.fork (.tip
    ([0x417d15d463b20d88])) (.tip ([0x417d21d453b18d88])))) (.fork (.fork (.tip
    ([0x457d05d463b20d88])) (.tip ([0x457d21d413b18d88]))) (.tip ([0x457d19d483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x457d05d483b18d88])) (.tip ([0x417d15d463b20d88]))) (.tip
    ([0x457d19d483b04d88]))) (.fork (.fork (.tip ([0x417d21d463b14d88])) (.tip
    ([0x457d05d483b18d88]))) (.tip ([0x417d19d483b14d88])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x417d19d483b14d88])) (.tip ([0x487d15d463b04d88]))) (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d21d413b18d88])))) (.fork (.fork (.tip
    ([0x467d15d483b04d88])) (.tip ([0x417d15d483b18d88]))) (.tip ([0x417d19d483b14d88])))) (.fork
    (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d463b20d88]))) (.tip
    ([0x417d21d453b18d88]))) (.fork (.fork (.tip ([0x417d15d463b20d88])) (.tip
    ([0x417d15d483b18d88]))) (.tip ([0x467d15d483b04d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x467d15d483b04d88])) (.tip ([0x457d05d463b20d88]))) (.tip ([0x487d15d463b04d88]))) (.fork
    (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d483b18d88]))) (.tip
    ([0x467d15d483b04d88])))) (.fork (.fork (.fork (.tip ([0x467d15d483b04d88])) (.tip
    ([0x457d21d413b18d88]))) (.tip ([0x487d15d463b04d88]))) (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x417d21d453b18d88]))) (.tip ([0x417d15d483b18d88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x467d15d483b04d88])) (.tip ([0x417d15d463b20d88])))
    (.fork (.tip ([0x417d21d463b14d88])) (.tip ([0x457d21d413b18d88])))) (.fork (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d05d483b18d88]))) (.tip ([0x467d21d453b04d88])))) (.fork
    (.fork (.fork (.tip ([0x487d15d463b04d88])) (.tip ([0x417d15d463b20d88]))) (.tip
    ([0x467d15d483b04d88]))) (.fork (.fork (.tip ([0x417d15d483b18d88])) (.tip
    ([0x417d21d453b18d88]))) (.tip ([0x417d15d463b20d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x467d21d453b04d88])) (.tip ([0x487d15d463b04d88]))) (.tip ([0x457d05d463b20d88]))) (.fork
    (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x417d15d483b18d88]))) (.tip
    ([0x467d15d483b04d88])))) (.fork (.fork (.fork (.tip ([0x457d05d483b18d88])) (.tip
    ([0x457d21d463b04d88]))) (.tip ([0x487d15d463b04d88]))) (.fork (.fork (.tip
    ([0x457d21d413b18d88])) (.tip ([0x417d15d483b18d88]))) (.tip ([0x417d15d463b20d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x457d21d413b18d88])) (.tip ([0x417d21d453b18d88]))) (.fork
    (.tip ([0x457d05d463b20d88])) (.tip ([0x487d15d413b18d88])))) (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x487d15d413b18d88]))) (.tip ([0x467d15d483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x457d05d483b18d88]))) (.tip
    ([0x417d15d483b18d88]))) (.fork (.fork (.tip ([0x417d15d483b18d88])) (.tip
    ([0x457d05d483b18d88]))) (.tip ([0x467d15d483b04d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x487d15d413b18d88])) (.tip ([0x487d15d463b04d88]))) (.tip ([0x457d05d463b20d88]))) (.fork
    (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d483b18d88]))) (.tip
    ([0x417d19d483b14d88])))) (.fork (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip
    ([0x417d15d483b18d88]))) (.tip ([0x487d15d463b04d88]))) (.fork (.fork (.tip
    ([0x457d05d483b18d88])) (.tip ([0x487d15d413b18d88]))) (.tip ([0x467d15d483b04d88])))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x467d15d483b04d88])) (.tip
    ([0x467d15d483b04d88]))) (.fork (.tip ([0x417d15d483b18d88])) (.tip ([0x457d21d413b18d88]))))
    (.fork (.fork (.tip ([0x417d15d463b20d88])) (.tip ([0x457d05d483b18d88]))) (.tip
    ([0x457d21d463b04d88])))) (.fork (.fork (.fork (.tip ([0x467d21d453b04d88])) (.tip
    ([0x417d15d463b20d88]))) (.tip ([0x487d15d463b04d88]))) (.fork (.fork (.tip
    ([0x467d15d483b04d88])) (.tip ([0x457d05d483b18d88]))) (.tip ([0x457d19d483b04d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x467d15d483b04d88])) (.tip ([0x457d21d463b04d88]))) (.fork (.tip
    ([0x487d15d463b04d88])) (.tip ([0x457d05d483b18d88])))) (.fork (.fork (.tip
    ([0x457d05d463b20d88])) (.tip ([0x487d15d413b18d88]))) (.tip ([0x467d15d483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x417d15d483b18d88])) (.tip ([0x417d15d483b18d88]))) (.tip
    ([0x417d19d483b14d88]))) (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip
    ([0x417d15d483b18d88]))) (.tip ([0x457d05d483b18d88])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x457d19d483b04d88])) (.tip ([0x487d15d413b18d88]))) (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d05d483b18d88])))) (.fork (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x417d15d483b18d88]))) (.tip ([0x457d05d483b18d88])))) (.fork
    (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x417d15d463b20d88]))) (.tip
    ([0x457d19d483b04d88]))) (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip
    ([0x457d05d483b18d88]))) (.tip ([0x457d05d463b20d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x467d21d453b04d88])) (.tip ([0x457d05d463b20d88]))) (.tip ([0x417d21d463b14d88]))) (.fork
    (.fork (.tip ([0x487d15d463b04d88])) (.tip ([0x487d15d413b18d88]))) (.tip
    ([0x467d15d483b04d88])))) (.fork (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip
    ([0x417d21d453b18d88]))) (.tip ([0x417d21d463b14d88]))) (.fork (.fork (.tip
    ([0x417d19d483b14d88])) (.tip ([0x457d21d413b18d88]))) (.tip ([0x487d15d413b18d88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x467d21d453b04d88])) (.tip ([0x417d15d483b18d88])))
    (.fork (.tip ([0x417d21d463b14d88])) (.tip ([0x457d05d483b18d88])))) (.fork (.fork (.tip
    ([0x487d15d463b04d88])) (.tip ([0x457d05d483b18d88]))) (.tip ([0x457d21d463b04d88])))) (.fork
    (.fork (.fork (.tip ([0x417d21d453b18d88])) (.tip ([0x417d15d463b20d88]))) (.tip
    ([0x457d19d483b04d88]))) (.fork (.fork (.tip ([0x417d21d453b18d88])) (.tip
    ([0x457d21d413b18d88]))) (.tip ([0x487d15d463b04d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417d21d453b18d88])) (.tip ([0x457d21d463b04d88]))) (.tip ([0x417d15d463b20d88]))) (.fork
    (.fork (.tip ([0x487d15d463b04d88])) (.tip ([0x487d15d413b18d88]))) (.tip
    ([0x417d15d483b18d88])))) (.fork (.fork (.fork (.tip ([0x417d15d483b18d88])) (.tip
    ([0x417d15d463b20d88]))) (.tip ([0x417d21d463b14d88]))) (.fork (.fork (.tip
    ([0x417d21d463b14d88])) (.tip ([0x417d15d483b18d88]))) (.tip ([0x487d15d463b04d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x487d15d413b18d88])) (.tip ([0x457d21d413b18d88]))) (.fork
    (.tip ([0x417d15d463b20d88])) (.tip ([0x457d21d413b18d88])))) (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x457d21d413b18d88]))) (.tip ([0x457d19d483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x417d15d483b18d88]))) (.tip
    ([0x417d15d483b18d88]))) (.fork (.fork (.tip ([0x417d21d453b18d88])) (.tip
    ([0x417d15d483b18d88]))) (.tip ([0x417d15d483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x487d15d463b04d88])) (.tip ([0x417d15d463b20d88]))) (.tip ([0x457d05d463b20d88]))) (.fork
    (.fork (.tip ([0x417d15d463b20d88])) (.tip ([0x457d05d483b18d88]))) (.tip
    ([0x457d19d483b04d88])))) (.fork (.fork (.fork (.tip ([0x487d15d463b04d88])) (.tip
    ([0x417d15d483b18d88]))) (.tip ([0x417d21d463b14d88]))) (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x417d21d453b18d88]))) (.tip ([0x457d05d483b18d88]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x487d15d463b04d88])) (.tip
    ([0x467d15d483b04d88]))) (.fork (.tip ([0x457d19d483b04d88])) (.tip ([0x457d05d483b18d88]))))
    (.fork (.fork (.tip ([0x487d15d463b04d88])) (.tip ([0x417d15d483b18d88]))) (.tip
    ([0x487d15d463b04d88])))) (.fork (.fork (.fork (.tip ([0x457d21d413b18d88])) (.tip
    ([0x457d05d463b20d88]))) (.tip ([0x417d19d483b14d88]))) (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x417d21d453b18d88]))) (.tip ([0x457d21d463b04d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x417d19d483b14d88])) (.tip ([0x417d21d463b14d88]))) (.fork (.tip
    ([0x417d21d463b14d88])) (.tip ([0x417d21d453b18d88])))) (.fork (.fork (.tip
    ([0x457d05d463b20d88])) (.tip ([0x417d15d483b18d88]))) (.tip ([0x417d19d483b14d88])))) (.fork
    (.fork (.fork (.tip ([0x417d15d483b18d88])) (.tip ([0x457d05d463b20d88]))) (.tip
    ([0x457d21d463b04d88]))) (.fork (.fork (.tip ([0x487d15d463b04d88])) (.tip
    ([0x417d15d483b18d88]))) (.tip ([0x457d21d463b04d88])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x417d19d483b14d88])) (.tip ([0x417d15d483b18d88]))) (.fork (.tip
    ([0x417d21d463b14d88])) (.tip ([0x487d15d413b18d88])))) (.fork (.fork (.tip
    ([0x467d21d453b04d88])) (.tip ([0x457d05d483b18d88]))) (.tip ([0x457d19d483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x417d21d463b14d88])) (.tip ([0x457d21d413b18d88]))) (.tip
    ([0x417d21d453b18d88]))) (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip
    ([0x417d15d483b18d88]))) (.tip ([0x457d19d483b04d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x457d05d463b20d88]))) (.tip ([0x457d21d463b04d88]))) (.fork
    (.fork (.tip ([0x417d15d463b20d88])) (.tip ([0x417d15d483b18d88]))) (.tip
    ([0x467d15d483b04d88])))) (.fork (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip
    ([0x417d21d453b18d88]))) (.tip ([0x457d21d463b04d88]))) (.fork (.fork (.tip
    ([0x417d19d483b14d88])) (.tip ([0x457d05d483b18d88]))) (.tip ([0x417d15d483b18d88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x487d15d463b04d88])) (.tip ([0x417d15d463b20d88])))
    (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x487d15d413b18d88])))) (.fork (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x417d15d483b18d88]))) (.tip ([0x467d21d453b04d88])))) (.fork
    (.fork (.fork (.tip ([0x417d15d463b20d88])) (.tip ([0x417d15d463b20d88]))) (.tip
    ([0x417d19d483b14d88]))) (.fork (.fork (.tip ([0x457d05d483b18d88])) (.tip
    ([0x417d21d453b18d88]))) (.tip ([0x417d15d463b20d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x467d21d453b04d88])) (.tip ([0x417d15d463b20d88]))) (.tip ([0x457d21d463b04d88]))) (.fork
    (.fork (.tip ([0x417d15d463b20d88])) (.tip ([0x457d21d413b18d88]))) (.tip
    ([0x457d19d483b04d88])))) (.fork (.fork (.fork (.tip ([0x417d21d463b14d88])) (.tip
    ([0x457d21d463b04d88]))) (.tip ([0x457d21d463b04d88]))) (.fork (.fork (.tip
    ([0x417d21d463b14d88])) (.tip ([0x457d05d483b18d88]))) (.tip ([0x457d21d463b04d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x487d15d413b18d88])) (.tip ([0x417d15d463b20d88]))) (.fork
    (.tip ([0x457d21d463b04d88])) (.tip ([0x457d21d413b18d88])))) (.fork (.fork (.tip
    ([0x417d15d463b20d88])) (.tip ([0x487d15d413b18d88]))) (.tip ([0x417d19d483b14d88])))) (.fork
    (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x417d15d483b18d88]))) (.tip
    ([0x457d21d413b18d88]))) (.fork (.fork (.tip ([0x457d05d483b18d88])) (.tip
    ([0x417d15d483b18d88]))) (.tip ([0x457d19d483b04d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x487d15d413b18d88])) (.tip ([0x417d15d463b20d88]))) (.tip ([0x457d05d463b20d88]))) (.fork
    (.fork (.tip ([0x457d19d483b04d88])) (.tip ([0x457d05d483b18d88]))) (.tip
    ([0x457d19d483b04d88])))) (.fork (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip
    ([0x417d15d483b18d88]))) (.tip ([0x457d21d463b04d88]))) (.fork (.fork (.tip
    ([0x457d05d483b18d88])) (.tip ([0x487d15d413b18d88]))) (.tip ([0x417d15d483b18d88])))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x457d19d483b04d88])) (.tip ([0x457d05d483b18d88]))) (.tip ([0x457d19d483b04d88])))
    (.fork (.tip ([0x457d21d413b18d88])) (.tip ([0x457d05d483b18d88])))) (.fork (.fork (.tip
    ([0x457d05d483b18d88])) (.tip ([0x457d05d463b20d88]))) (.fork (.tip ([0x457d05d463b20d88]))
    (.tip ([0x457d05d463b20d88]))))) (.fork (.fork (.fork (.tip ([0x457d19d483b04d88])) (.tip
    ([0x457d05d463b20d88]))) (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d19d483b04d88]))))
    (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x457d05d463b20d88]))) (.fork (.tip
    ([0x457d05d483b18d88])) (.tip ([0x457d21d463b04d88])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d483b18d88]))) (.tip ([0x457d05d483b18d88])))
    (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d21d463b04d88])))) (.fork (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d21d463b04d88]))) (.fork (.tip ([0x457d21d463b04d88]))
    (.tip ([0x457d05d483b18d88]))))) (.fork (.fork (.fork (.tip ([0x457d21d413b18d88])) (.tip
    ([0x457d21d413b18d88]))) (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d483b18d88]))))
    (.fork (.fork (.tip ([0x457d05d483b18d88])) (.tip ([0x457d05d483b18d88]))) (.fork (.tip
    ([0x457d05d483b18d88])) (.tip ([0x457d21d413b18d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d483b18d88]))) (.tip
    ([0x457d19d483b04d88]))) (.fork (.tip ([0x457d19d483b04d88])) (.tip ([0x457d19d483b04d88]))))
    (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x457d21d463b04d88]))) (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x457d21d463b04d88]))))) (.fork (.fork (.fork (.tip
    ([0x457d05d483b18d88])) (.tip ([0x457d21d413b18d88]))) (.fork (.tip ([0x457d21d413b18d88]))
    (.tip ([0x457d05d463b20d88])))) (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip
    ([0x457d21d463b04d88]))) (.fork (.tip ([0x457d19d483b04d88])) (.tip ([0x457d05d463b20d88]))))))
    (.fork (.fork (.fork (.fork (.tip ([0x457d21d413b18d88])) (.tip ([0x457d21d413b18d88]))) (.fork
    (.tip ([0x457d05d483b18d88])) (.tip ([0x457d05d463b20d88])))) (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x457d05d483b18d88]))) (.fork (.tip ([0x457d05d483b18d88]))
    (.tip ([0x457d21d463b04d88]))))) (.fork (.fork (.fork (.tip ([0x457d19d483b04d88])) (.tip
    ([0x457d19d483b04d88]))) (.fork (.tip ([0x457d05d483b18d88])) (.tip ([0x457d05d483b18d88]))))
    (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x457d05d483b18d88]))) (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d21d463b04d88])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x457d21d413b18d88])) (.tip ([0x457d21d463b04d88]))) (.tip
    ([0x457d21d463b04d88]))) (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d19d483b04d88]))))
    (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d483b18d88]))) (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x457d05d463b20d88]))))) (.fork (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x457d21d413b18d88]))) (.fork (.tip ([0x457d21d463b04d88]))
    (.tip ([0x457d21d413b18d88])))) (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip
    ([0x457d21d463b04d88]))) (.fork (.tip ([0x457d19d483b04d88])) (.tip ([0x457d21d413b18d88]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d463b20d88])))
    (.tip ([0x457d19d483b04d88]))) (.fork (.tip ([0x457d05d483b18d88])) (.tip
    ([0x457d21d413b18d88])))) (.fork (.fork (.tip ([0x457d21d413b18d88])) (.tip
    ([0x457d05d483b18d88]))) (.fork (.tip ([0x457d19d483b04d88])) (.tip ([0x457d05d463b20d88])))))
    (.fork (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d483b18d88]))) (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d05d463b20d88])))) (.fork (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d05d463b20d88]))) (.fork (.tip ([0x457d05d463b20d88]))
    (.tip ([0x457d19d483b04d88]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x457d21d413b18d88])) (.tip ([0x457d21d463b04d88]))) (.tip ([0x457d21d463b04d88]))) (.fork
    (.tip ([0x457d05d463b20d88])) (.tip ([0x457d05d483b18d88])))) (.fork (.fork (.tip
    ([0x457d05d483b18d88])) (.tip ([0x457d21d463b04d88]))) (.fork (.tip ([0x457d05d483b18d88]))
    (.tip ([0x457d21d463b04d88]))))) (.fork (.fork (.fork (.tip ([0x457d05d483b18d88])) (.tip
    ([0x457d21d413b18d88]))) (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x457d21d463b04d88]))))
    (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x457d05d463b20d88]))) (.fork (.tip
    ([0x457d05d483b18d88])) (.tip ([0x457d21d463b04d88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d21d463b04d88]))) (.fork (.tip ([0x457d21d413b18d88]))
    (.tip ([0x457d21d413b18d88])))) (.fork (.fork (.tip ([0x457d21d413b18d88])) (.tip
    ([0x457d05d463b20d88]))) (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d463b20d88])))))
    (.fork (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d19d483b04d88]))) (.fork (.tip
    ([0x457d05d483b18d88])) (.tip ([0x457d05d483b18d88])))) (.fork (.fork (.tip
    ([0x457d05d483b18d88])) (.tip ([0x457d21d413b18d88]))) (.fork (.tip ([0x457d21d413b18d88]))
    (.tip ([0x457d05d483b18d88]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x457d21d463b04d88])) (.tip ([0x457d21d413b18d88]))) (.tip ([0x457d19d483b04d88])))
    (.fork (.tip ([0x457d19d483b04d88])) (.tip ([0x457d19d483b04d88])))) (.fork (.fork (.tip
    ([0x457d21d413b18d88])) (.tip ([0x457d21d413b18d88]))) (.fork (.tip ([0x457d05d463b20d88]))
    (.tip ([0x457d05d483b18d88]))))) (.fork (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip
    ([0x457d21d413b18d88]))) (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d463b20d88]))))
    (.fork (.fork (.tip ([0x457d19d483b04d88])) (.tip ([0x457d21d413b18d88]))) (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d05d463b20d88])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x457d19d483b04d88])) (.tip ([0x457d05d463b20d88]))) (.tip ([0x457d21d413b18d88])))
    (.fork (.tip ([0x457d05d483b18d88])) (.tip ([0x457d05d483b18d88])))) (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x457d21d413b18d88]))) (.fork (.tip ([0x457d19d483b04d88]))
    (.tip ([0x457d19d483b04d88]))))) (.fork (.fork (.fork (.tip ([0x457d05d483b18d88])) (.tip
    ([0x457d21d463b04d88]))) (.fork (.tip ([0x457d19d483b04d88])) (.tip ([0x457d05d483b18d88]))))
    (.fork (.fork (.tip ([0x457d21d413b18d88])) (.tip ([0x457d19d483b04d88]))) (.fork (.tip
    ([0x457d21d413b18d88])) (.tip ([0x457d21d413b18d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x457d21d413b18d88])) (.tip ([0x457d21d463b04d88]))) (.tip
    ([0x457d21d463b04d88]))) (.fork (.tip ([0x457d21d413b18d88])) (.tip ([0x457d05d463b20d88]))))
    (.fork (.fork (.tip ([0x457d05d483b18d88])) (.tip ([0x457d19d483b04d88]))) (.fork (.tip
    ([0x457d05d483b18d88])) (.tip ([0x457d05d463b20d88]))))) (.fork (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x457d19d483b04d88]))) (.fork (.tip ([0x457d21d413b18d88]))
    (.tip ([0x457d21d413b18d88])))) (.fork (.fork (.tip ([0x457d05d483b18d88])) (.tip
    ([0x457d05d483b18d88]))) (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d463b20d88]))))))
    (.fork (.fork (.fork (.fork (.tip ([0x457d05d483b18d88])) (.tip ([0x457d19d483b04d88]))) (.fork
    (.tip ([0x457d05d483b18d88])) (.tip ([0x457d21d463b04d88])))) (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x457d19d483b04d88]))) (.fork (.tip ([0x457d21d413b18d88]))
    (.tip ([0x457d21d463b04d88]))))) (.fork (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip
    ([0x457d05d483b18d88]))) (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x457d05d463b20d88]))))
    (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x457d21d413b18d88]))) (.fork (.tip
    ([0x457d05d463b20d88])) (.tip ([0x457d05d463b20d88])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d463b20d88]))) (.tip
    ([0x457d05d463b20d88]))) (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x457d19d483b04d88]))))
    (.fork (.fork (.tip ([0x457d21d413b18d88])) (.tip ([0x457d21d463b04d88]))) (.fork (.tip
    ([0x457d05d463b20d88])) (.tip ([0x457d05d483b18d88]))))) (.fork (.fork (.fork (.tip
    ([0x457d21d413b18d88])) (.tip ([0x457d19d483b04d88]))) (.fork (.tip ([0x457d21d463b04d88]))
    (.tip ([0x457d19d483b04d88])))) (.fork (.fork (.tip ([0x457d05d483b18d88])) (.tip
    ([0x457d21d413b18d88]))) (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d463b20d88]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x457d19d483b04d88])) (.tip ([0x457d21d463b04d88])))
    (.tip ([0x457d05d463b20d88]))) (.fork (.tip ([0x457d19d483b04d88])) (.tip
    ([0x457d05d463b20d88])))) (.fork (.fork (.tip ([0x457d21d413b18d88])) (.tip
    ([0x457d21d463b04d88]))) (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d21d463b04d88])))))
    (.fork (.fork (.fork (.tip ([0x457d21d413b18d88])) (.tip ([0x457d19d483b04d88]))) (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x457d21d413b18d88])))) (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x457d05d483b18d88]))) (.fork (.tip ([0x457d05d463b20d88]))
    (.tip ([0x457d21d463b04d88]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x457d19d483b04d88])) (.tip ([0x457d21d463b04d88]))) (.tip ([0x457d21d463b04d88]))) (.fork
    (.tip ([0x457d05d463b20d88])) (.tip ([0x457d21d463b04d88])))) (.fork (.fork (.tip
    ([0x457d05d483b18d88])) (.tip ([0x457d21d413b18d88]))) (.fork (.tip ([0x457d05d463b20d88]))
    (.tip ([0x457d21d463b04d88]))))) (.fork (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip
    ([0x457d05d483b18d88]))) (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d19d483b04d88]))))
    (.fork (.fork (.tip ([0x457d05d463b20d88])) (.tip ([0x457d21d463b04d88]))) (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d05d483b18d88])))))) (.fork (.fork (.fork (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d05d483b18d88]))) (.fork (.tip ([0x457d21d463b04d88]))
    (.tip ([0x457d05d483b18d88])))) (.fork (.fork (.tip ([0x457d21d463b04d88])) (.tip
    ([0x457d21d463b04d88]))) (.fork (.tip ([0x457d21d463b04d88])) (.tip ([0x457d05d463b20d88])))))
    (.fork (.fork (.fork (.tip ([0x457d19d483b04d88])) (.tip ([0x457d21d463b04d88]))) (.fork (.tip
    ([0x457d21d463b04d88])) (.tip ([0x457d21d463b04d88])))) (.fork (.fork (.tip
    ([0x457d05d483b18d88])) (.tip ([0x457d21d463b04d88]))) (.fork (.tip ([0x457d21d463b04d88]))
    (.tip ([0x457d21d463b04d88])))))))))) i)

/-- The stage with 32 crossings scanned. -/
noncomputable def stage32 : Stage :=
  readStage 32 404 4 [60, 63, 56, 61, 42, 59, 52, 57, 46, 54, 55, 40, 53, 49,
  50, 51, 21, 48, 44, 47, 14, 45, 36, 43, 38, 41, 34, 39, 32, 37, 0, 35, 30, 33, 9, 31, 24, 28, 23,
  26, 17, 25, 20, 22, 19, 3, 18, 5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1, 2, 7] [(1, 7), (2, 6), (7,
  5), (4, 8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15, 3), (5, 17), (16, 14), (3,
  19), (18, 14), (19, 21), (20, 22), (22, 14), (17, 25), (25, 23), (23, 27), (26, 14), (24, 28),
  (28, 0), (9, 31), (31, 29), (30, 32), (33, 29), (0, 34), (35, 29), (32, 36), (37, 29), (34, 38),
  (39, 27), (38, 40), (41, 29), (36, 42), (43, 29), (14, 44), (45, 27), (44, 46), (47, 21), (21,
  48), (49, 50), (51, 46), (40, 52), (53, 27), (46, 54), (55, 27), (52, 56), (57, 29), (42, 58),
  (59, 29), (56, 60), (61, 27), (60, 62), (63, 29)] (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [] 0 125
  [0x1100be3608080ca6c0c4020000501100be3a08080040220174741010004004])) (.tip (readGen
  [0xe8e82] 7 134
  [0x2f8e9b060410700f80be360808208e80c43a0620200081807005d3e3a0c081e6022017ce81010334007,
  0x2401747413e360810276022017c741010428042]))) (.fork (.tip (readGen [0xe8e82] 9 136
  [0x23c03c02f9d0202041807805f1b04040817c0641b03201000129f0198740c836062037474101005c00d,
  0x880c001dcf80bc3a0621b02e0180033803c02e8e827c6c10202a803802f9d1b06040a701100ba7c74181,
  0x7804ebe360c082a0022013af8d83020a7807805d1d04f8d82040a6007805f1d040411e7c0641d0310d81, 0x0]))
  (.tip (readGen [0x75d3a7cf8d86] 14 144
  [0x4802f8e82020c8008805f3a0404181011009d36080816c022013a6c1010154004])))) (.fork (.fork (.tip
  (readGen [0xf8e9d74e8d86] 16 146
  [0x30803c02f8d820205d007805d1b04040b900f00ba7c6c1810179f0188e80bc3a05e1b02f02000104009,
  0xf00be7408e9b040819100e009d3608082dae80c4360620200093007804ebe360c081b6024017c6c101])) (.tip
  (readGen [0x3a3af8d84] 11 139
  [0x40805201080ba3a09f1b040804b3a0621b031010000d4e81846c0c2040003300f80ba7c6c1810048011,
  0x2049808404e9b040409200f809d36080811a01f01746c10101f004202e9f1d060407601080be7408e9b,
  0xa4ba0308e8184080028601f017ce810105040420274d82020909d02f0d8188080015c021013ae8d83,
  0x8405f1d040417e3a0611b0308100054dd0188740be3605f03]))) (.tip (readGen [0x3e3a74d84] 15 145
  [0x440274d8202087007805f1b04040c101100ba3608080b602201746c1010100004])))) (.fork (.fork (.fork
  (.tip (readGen [] 17 147 [0x1100be7474181018803c02e9f1d06040437c05e1b03101000084003]))
  (.tip (readGen [0xf8e82] 16 146
  [0xe4024017ce8d8302093009005d1d04f8d820406f3e02e0e81900800178e80b83a0701b03601800178006,
  0x7005f3a0474d82040c7009005d1d360c082]))) (.tip (readGen [0x3e3ae8d84] 12 141
  [0x1100ba360808166022017ce81010161d01886c0c4040005300e009d36080806c01e013a6c10100d0009,
  0xf009d3608082dc024017ce8101047404202e8d820208a807805d1b0404112]))) (.fork (.fork (.tip
  (readGen [0xe8e82] 16 146 [0x4402f8e82020613a0310d818808000c20220174741010080003])) (.tip
  (readGen [0x3a3af8d84] 12 141
  [0x3e0310e8178080029401e017ce811d3608100a602201746c101004c003]))) (.tip (readGen
  [0x3e74e8e84] 5 131
  [0x1f017ce810103f9f01846c0c204000e100f80ba3608080fc01f01747410100a4004]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0xf8e82] 4 130
  [0x7805d1b04040e87c05e1d031010000ec03c02f9d023a6c102009004402e8e827c6c102002c004])) (.tip
  (readGen [0xf8e9d74e8d86] 10 138
  [0x7805f1b04040a100f00be74080813e0220174f8d830204b807805f1b040409100f009d7c6c181004400f,
  0x11009d360808262f80bc3a0620200094007004e9b040410b00f009d3608081f0022017474d830205580,
  0x7ce811d3608102c2022017c74d83020a8808805d1d360c0828401e017ce810104cdf0178740c40400132, 0x2201])))
  (.fork (.tip (readGen [0xf8e82] 11 140
  [0x5201f017ce8101025003e02f8d8202049808404e9b040407601100be3a080809601f0174741010048008,
  0x420274d82020a9008805d1b040413400f00ba3a08081])) (.tip (readGen [0x3a3af8d84] 15 145
  [0x1100ba3a08082ce01e017c6c1010368002])))) (.fork (.fork (.tip (readGen [0xf8e9d74e8d86] 14
  144 [0x3c02f8d820205b007805f1b040405501100be7408080a201e017c6c10100f4004])) (.tip
  (readGen [0x75d3a7cf8d86] 10 138
  [0x1100be3a09d1b04080a801200be7408e9b040809700f00be7408e9b040809001200be3a6c181004400a,
  0x310d817808002a2022017ce8e83020a1007804ebe360c08264022017c7410104c403c0275f1b0604128,
  0x220174f8e83020b0ba]))) (.tip (readGen [0xe8e82] 15 144
  [0x2063009005d3e3a0c08182f80983a0641b0280180018003c02f8e9b060405b01100be3a6c181010000e,
  0x2e8e827c6c1020439f0188e80bc3a05e1b03102000359f0188e80c43a0621b0310200033003c02e8e82,
  0x20c59d02f0d817809f1b040417101200ba7c6c18105b004402e9f1b060416901100be3a6c1810494048,
  0x7804ebe360c08318022013af8d83])))) (.fork (.fork (.fork (.tip (readGen [0x3e3ae8d84] 9 137
  [0x480274d82020a4007005f3a0404127740641d0320100046c003])) (.tip (readGen [0xe8e9d7cf8d86]
  10 138 [0x40413101100be7408e9b040812800f009d746c181025c0380275d1b060409000f00be746c181004400a,
  0x400161740621b0310100057c04402f9d1d060415101100ba7c7418105080440274d8202099808805f3a,
  0x1f0188e80c4]))) (.tip (readGen [0xf9d3a3a74d86] 13 142
  [0x3c02f8d820206c007805d1b04040d57c0621d02f0100033c003]))) (.fork (.fork (.tip (readGen
  [0xf8e82] 11 138
  [0xecf80be3a0610200038ba02f0e817809f1d040404b00f00be7474d840201a807c05f3a3a6c20100cc018,
  0x24021017ce8d8302046ba0308d818409f1b040408601080ba3a09f1b040807c7c0613a030811d3608080,
  0x20549d02f0d817809d1b04040a03a062017ce81010261d017c6c0be04f8d8202049807805f3a360c081,
  0x360c08242f80be3605f020008a3e0309d01840800222e80c436062023a6c10102b0e81786c0bc04e8e82,
  0x2f9d1d36100829201f017ce8e9b080414301080ba3a6c1810504e81786c0bc04e8d820209a007c05f3a,
  0x1f017ce811d3608102b201f017ce811d3608102aae80c236061023a6c1010548042])) (.tip (readGen
  [0x3a3af8d84] 15 145
  [0x9005f1d040418b7c05c3a0320e81906c0c8080017100a00ba3a08082ce022013a6c101015c004]))) (.tip
  (readGen [0x3a3af8d84] 11 139
  [0x3608081e401e017ce810103c403e0275f1b060409800f809d7c6c181025004602e8e827c6c102012c009,
  0x8808002c0740be3605f02000a9be02f8e817c6c0bc06001497c05f3a0308e81846c0c2080014301080ba,
  0x1d0310d81])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xf8e82] 2 128
  [0x4402f8d8202071007804e9b040400e01100ba3a0808012022017ce8101001c004])) (.tip (readGen
  [0x1d7cf8d84] 10 137
  [0x360810122e80bc3605e023a6c101024003c02e8e8202041008804e9b040407001200be3a6c1810060015,
  0x3605e027c7410102ac03c02e8ebe36100815001e013ae8d830204f1b02e009d36080812e01e017ce811d,
  0x746c20104a004402f9d0202084808805f3a3a0c081e0022017474d8302077be0310e8188080015e740c4,
  0x7408082a26c0b8020014d01100be747418105000440275d1b0604133011009d7ce8d8402099008804ebe,
  0xe81786c0bc04e8e82020b09d0310d818809d1d040415f3a0621b031013e]))) (.fork (.tip (readGen
  [0xf8e82] 14 144
  [0x201e017474101034804402e8e8202059008805f3a040405501200be3608080a801e0174741010138007,
  0x7804e9b040418a011009d3608083])) (.tip (readGen [0x3a3af8d84] 15 145
  [0x4402f8e82020c5807c05f3a040418900f00ba3608081a6021013a6c101015c004])))) (.fork (.fork (.tip
  (readGen [] 9 137
  [0x2055008805f1d040408f00f00ba3a080809401e017c741010125f0188e80c43a0621b02f0200005c008,
  0x7005f1b040414c01100ba3a08081dc01e017474101033803c02f8d82])) (.tip (readGen
  [0xe8e9d7cf8d86] 10 138
  [0x78e80c43a0621b0310200057c03c02e9f1d060414200f00be7408e9b040813200f009d746c181025c005,
  0x7405e1d02f01000585f01]))) (.tip (readGen [0x3a3af8d84] 8 135
  [0x2051807005d3e360c08144028013a6c101027003802e8e827c6c102012005002e8e827c6c102005800f,
  0x40811a00e009d36080821ee80b83a05c0200082806004ebe360c081ea022017ce8101032403802e8d82,
  0x40414e7406c1d02e0100051c03802e9f1d060413c7c0503a02e0e81606c098080012f00f00be7408e9b,
  0xf80c87406402000ba809005f1d])))) (.fork (.fork (.fork (.tip (readGen [0xf8e9d74e8d86] 7 134
  [0xf009d3608082080140174f8d8302079807004e9b04040ed011009d360808190024017ce810100bc008,
  0xc009d36080825a01e017ce81010461f01886c0c40400107])) (.tip (readGen [0xf8e9d74e8d86] 11 140
  [0x440274d82020b0007c04e9b040414900f80be36080813002101746c1010218004]))) (.tip (readGen
  [0xf9d3a3a74d86] 11 140
  [0x9201f01746c101050c03c02f8d8202054808405d1d040409300f80ba3a080810c02101746c10100d4007,
  0x7c05d1b040416000f80ba3608082]))) (.fork (.fork (.tip (readGen [0x3e3a74d84] 2 127
  [0xe818804001c402201747410101e004402e8d8202035008805f1b040406900f00be3a6c1810038005])) (.tip
  (readGen [0x3a3af8d84] 15 145
  [0xd201e013a6c101049403c02e8e8202087007805f1b04040d601400be3608080c0022013a6c101016c006,
  0xf00be7408082]))) (.tip (readGen [0x3e3ae8d84] 5 131
  [0x3a6c18104adf0178740c404000e9011009d746c181038404402e9f1b060403c01100be746c1810098007,
  0xf00be7408e9b040813f00f00be7408e9b040813e00f00ba]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [] 11 139
  [0x1080ba7c74181026004202f8e9b0604086010809d7c6c18101d9f0184e80be3a05f1b0318200012c008,
  0x21013af8d83020a9008405d1d04f8d82040a4808405d1d04f8d82040a1808405f1d0404111])) (.tip
  (readGen [0x3e3ae8d84] 8 135
  [0x9004eba360c0814401c017c7413a360810090e80bc3a0681b033018000c005002f8e82746c102005800d,
  0x2f0200046403802f9d023a6c102041403802f9d1b06040f500e00ba7c6c18103d00480274d820206480,
  0x3a6c10205d40300274d82020ad005005d1d360c08278e80bc3a05c1b02d01800469f0188e80bc3a05e1b,
  0x5002f9d02]))) (.tip (readGen [0x3a7cf8e84] 12 141
  [0xf009d3608082fe022017c74d83020a5008405f3a04040b301100be74080810e01f017ce81010070005]))) (.fork
  (.fork (.tip (readGen [0xf8e9d74e8d86] 13 142
  [0x360c081a2021013ae8d8302058ba02f0e81786c0b8060005d01080be36080807002101746c10100dc008,
  0x10809d3608082de021013a6c10105a804202f8d820208b008804ebe])) (.tip (readGen [0xf8d82] 14 142
  [0xc0e80b036068033a6c10101500380275f3a3610080a201e013ae9f1b080403d011009d7c6c18100e4019,
  0x205a807805d1d7c6c20102c80380275f1b060409b008009d74f8d840202c80c004eba7c6c2010155f01,
  0x3af8d8402069007804ebe360c0818af80b074058023a6c10103000480275d3e36100816ce80b00274d82,
  0x7009d1d040416b740641d02c0d81700c002cc01e013ae8d830208b9d02c0d816009f1d040410d00c00ba,
  0xa0740d836064037c741010605d01b0740d03605c03000bd3e0310e81906c0c406e8e82020b81d02e0d81,
  0x3605c027c741010628e81506c0b804e8e82020c41d02e0d817009d1d040418401100be7474181060dd01,
  0xf80983a0501b03201ba3a0808320740b8]))) (.tip (readGen [0x3e74e8e84] 14 143
  [0xb201e01747413e360810180e80c43606202000593e0311d0190740c4060005f740621b03101000138008,
  0x3c02f9d1b060416b00f80ba3a6c181049003c0275d1b060410d01100be7408081])))) (.fork (.fork (.fork
  (.tip (readGen [0x3a7cf8e84] 14 143
  [0x60405f3a0701b03801000164e81706c0b80400055740621d0350d81a00c0007a022017ce810100e400f,
  0xd001e017c6c101045c04802f9d023a6c102043403802f9d1b06040c07c0641d032010002d804802e9f1d,
  0x2f9d023a6c102062803802f8e9b0604188012009d36080830e01c017c74d83020b5809005f1d360c082,
  0xc00be3a6c1810640038])) (.tip (readGen [0xf8e9d74e8d86] 7 134
  [0x786c0bc040010700e009d7c6c181040c04802e9f1b06040f300f009d3608081da01e017ce810100bc005,
  0x1f01]))) (.tip (readGen [0x3a7cf8e84] 14 143
  [0x7c7418102c804802e9f1d060405f7405c1b02e0100016404402e9f1d060404e7405e1d02f010000f400a,
  0x360c082d601e017c74d83020b4007c05d3e360c08248022017c74101036403c02f9d1b06040c001100ba,
  0x7805f1d]))) (.fork (.fork (.tip (readGen [0xf9d3a3a74d86] 3 128
  [0x2201746c10103e803c02e8e827c6c102038df0188e80bc3a05e030003c9b03100800028004])) (.tip
  (readGen [0x75d3a7cf8d86] 13 142
  [0x3a6c181034403e02f8e82746c10202c40420274d820204d007804ebe360c080ba01e013a6c1010074008,
  0x3a05c1b02e0100060003e02f9d02020bc808405f1d040416f01100be]))) (.tip (readGen [0x3a3af8d84]
  11 139 [0x7408e9b040805200f00ba3a09f1b040804b3a05e1b02f010000d5f017ce80c23a05f1b02f820000cc014,
  0x360c0812601e013a6c10102480420275d1b060408600f80ba7c7418101d803c0275d1b060407500f80be,
  0x86740c4360620200057007c05f3a0474d8204050008404ebe360c0813001f013af8d830204a007804eba,
  0x40415900f80be3a08082aa740c43606202000a9be02f1d0184740bc3605f04000a4be02f8e817c08002,
  0x21017c7410105f9d0188740c63606103000b0007805f1d]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x3e74e8e84] 2 127
  [0x1100be3608080f001e01747410101a403c02e8d82020339b03100800024004])) (.tip (readGen
  [0x3a3af8d84] 8 135
  [0x7004e9b040410f7c0641b02e0100041403c02f9d0202064809005d1b04040a300e00ba7c6c181028800c,
  0x74f8e830209e3e0321d0190740b0360580400097808805f3a0474d820408d008805f3a0474d820408c80,
  0xe80b83606402000ba807005f1d040414e7405c1d0320d81a00c0028e02401]))) (.fork (.tip (readGen
  [0xf9d3a3a74d86] 11 138
  [0x3a6c20101480480275d3e361008096f80c43a0631b03081ba36080806a740c43606202746c10100cc01e,
  0x7c10000f8e80bc3a05f1b02f818001edf0188740c404e8e820203a808405d1d04f8d8204038807005f3a,
  0x40409301180ba3a6c181024803e02e8e9b060408d3a05f1b030813a3a080810cf80c27405f1d02f8d81,
  0x7c6c181029803e02f9d1d361008140021017475f1b080409800f80ba3af8d840204a1d0308d818409d1d,
  0x740611b030810003c803c02f9d1b06040f13a05e1b02f013a36080815c022017c75d1b08040ac00f80ba,
  0x846c0c406e8d82020a4be02f8e818c6c0d006e8d82020a1807805f3a3a6c20104d004402e8e9b0604121,
  0x4e8d82040ac808405f1d04e8d82040aa9d02f0d817809d1b040415301080be3ae8d84020a93e02f8e81,
  0xf809d746c18105f4e817c6c0c604e8d82020b0008405f1d])) (.tip (readGen [0x3a3af8d84] 15 145
  [0xb801e017c6c101035804402e8d8202069809005f1b040406000f009d3608080b601e013a6c101015c00a,
  0x7805f1d040418c00f00be3a080831601e017ce81010614e81706c0b8040017100f00ba3608081])))) (.fork (.fork
  (.tip (readGen [0xf8e82] 19 150 [0x7405e1b03101000118001])) (.tip (readGen
  [0xe8e9d7cf8d86] 13 142
  [0x360c081680210174f8d8302058808804eba360c0811001e017ce811d3608100ba02201746c101006c00d,
  0x595d0188740c83606203000a5807c04e9b040412a01100ba3608081b0022017ce8d8302068808404eba,
  0x3e02e8e82020bc808405f3a040416f01080be7408082d4021017474101]))) (.tip (readGen
  [0x3e3a74d84] 14 143
  [0x6a01c01747413e3608100be0280174f8d830202c807005d3e360c080aae80c83a07c1b03401800150010,
  0x2f8e9b060410d01200ba3a08081a8022017c6c1010315d01706c0c804000c0740621d0350d81a00c001,
  0x9005d1d360c0830801c013a6c10105e803802e8e9b060416b00e009d3608082cc01e01746c101045c050,
  0xb005d1d360c08320024017474d83020c400])))) (.fork (.fork (.fork (.tip (readGen
  [0x75d3a7cf8d86] 5 132 [0x8805f1d040413f01100be74080825601e013a6c1010098003])) (.tip
  (readGen [0x3e3ae8d84] 15 145
  [0xd8024013a6c10105a403802f9d0202092809005d1b04040c101200ba3608080b401c017ce81010100006,
  0x12009d3608082]))) (.tip (readGen [0xf9d3a3a74d86] 10 138
  [0x3a0621b032018002a004402f8d8202052807805d1d040408b01100ba3a080810a01e017c6c10101e800d,
  0x9005d1b040413100f00ba3a080822602201746c10103e004402e8d8202078008804eba360c08156e80c4,
  0x7805d1b040415c00f00ba360808280024017474d830209900]))) (.fork (.fork (.tip (readGen
  [0x3e74e8e84] 19 151 [0x220174741010118001])) (.tip (readGen [0xf8d82] 14 144
  [0x4402f8e82020c5008805d1d040418800f009d36080816a018013a6c1010150004]))) (.tip (readGen
  [0x3e3a74d84] 5 131 [0x1080ba3608081cc6c0c4020003c01080be360808052021013a6c1010094004])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [] 8 135
  [0x2f0e81786c0c8060004800f00be3a080808ef80bc740621d0310d8168100002c022017c6c1010054007,
  0x1e01747413e36081025e022017c74101022404402e8e82020403a])) (.tip (readGen [0xf8e82] 12 140
  [0x2e8e9b060403601200ba3a6c18100d004402f9d023a6c1020079f0174e80c43a0631b03102000070014,
  0x741000166f80c47405e1d02f0d8178100010e740c83606402746c101014c03c02e8e827c6c1020130048,
  0x89008805f3a0474d820407c808805d1d04f8d82040653e02f0e8188080016ef80c27405d1d02f8d81,
  0x36100829401e017ce8d8302091007805f3a360c0823af80c27405f1d02f8d817c100022ae80c43606202,
  0xf00be7408e9b040817f00f00ba3a6c18105d004602e8e9b060416e00f00ba3a6c181055003c02f9d1d]))) (.tip
  (readGen [0x3a7cf8e84] 12 141
  [0xf00be3a6c181052804202f9d0202059808805f1b040409500f00be3a080807401f017ce81010070006,
  0x7004e9b040417f]))) (.fork (.fork (.tip (readGen [0x3e3a74d84] 15 145
  [0x22013a6c101059c04102f8d8202090007c05d1d04040d301040ba3608080ae021017c6c1010158005])) (.tip
  (readGen [0xe8e9d7cf8d86] 13 142
  [0x746c18102d003c0274d820204b008804eba360c08110022017ce811d3608100a001e01746c101006c007,
  0x7c0621d031010005ddd01886c0c4040014b010809d]))) (.tip (readGen [0xf9d3a3a74d86] 15 144
  [0x4080c101400ba7c6c181018004802e8e9b060405b00f80ba3a6c181015c04202e8e827c6c10200fc00e,
  0x740621d0310d818810001b801e0174f8d830206b3a0320080034c03802e9f1b06040cc01100ba3a09f1b,
  0x40c6007805f1d04e8d82040c5808805f3a360c082d801e017ce8d83020b4806004eba360c082cef80bc,
  0x8805f1d04e8d82])))) (.fork (.fork (.fork (.tip (readGen [0xe8e9d7cf8d86] 13 142
  [0x7c6c18102c403c0275d1b060408800f00be7408e9b040805d00f80ba36080809a02401746c101006c00e,
  0x2e0180052c04402e8d820206c008805f3a360c081a202201746c101032c03e0275d1b06040b401080ba,
  0x1f01747410105e404202f9d02020b7808405f3a040416a01080ba3a08082cae80bc3a0621b])) (.tip
  (readGen [0x3e3ae8d84] 12 141
  [0xf80be74080823ae80be3a05f0200029808405f3a040404f010809d36080806c01f01746c1010070006,
  0x8404e9b0404154]))) (.tip (readGen [0xf8e82] 14 144
  [0x14018013a6c101060404802e8e8202069009005f3a04040b601200be36080816a0240174741010138006,
  0x12009d3608083]))) (.fork (.fork (.tip (readGen [0xf8e82] 14 142
  [0x740641d02e013e7408080aae80d03a058027c6c1010150e81606c0b804e8e82020271d02e008000e4014,
  0x7c6c10102d4e81786c0c404e8e82020593a0310e81906c0c4060009b7c05c1d02c0d81700dd1d040405f,
  0x3a08081a4740c4360620200062ba02e0d817009f1b04040c0740641b032013e74080816ce80c83606402,
  0x3610082d001e017ce8d830208bba0320d819008e9b040410d01200ba3a09f1b04080d43a06c1b032013a,
  0x361008320e80b836064023a6c1010629d01706c0b80474d82020c0807005f3a3a6c20105ac03802f9d1d,
  0x5002f9d1d])) (.tip (readGen [0xe8e9d7cf8d86] 13 142
  [0x2f9d020206a807805d3e360c0819e0220174f8d8302058807805f3a3a0c0803e02201746c101006c007,
  0xf809d36080824602201746c1010360044]))) (.tip (readGen [0x3e3a74d84] 9 137
  [0xf00be3608081ee02201746c10103d803c02e8e8202053807805f1b040408f011009d7c6c181005c005]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x1d7cf8d84] 2 127
  [0x7c6c181038803c0274d8202034807805d1d04040677c0621d0310d81880c0001c022017ce81010034005,
  0xf009d])) (.tip (readGen [0x3a3af8d84] 18 149
  [0x1c017474101064c04402e9f1b060406400f009d7c6c1810114003]))) (.fork (.tip (readGen
  [0x3a7cf8e84] 11 139
  [0x36063030004c1d02f8d817c080012801f017c6c101023404202e9f1b060405200f80be7474181012c00c,
  0x3608082aa01f017c74d83020a4807c05f3a040413601080be740808222021017c741010299f018c740c8,
  0x440274d82020bf007804e9b040415900f009d])) (.tip (readGen [0x75d3a7cf8d86] 16 146
  [0x1100be74080831a01c017c7410105b403c02f8e9b06040db00e009d36080818401e013a6c10102e8006,
  0x1f0178740c4040018e])))) (.fork (.fork (.tip (readGen [0xf9d3a3a74d86] 13 142
  [0x2f0d8184100016201e017474101026403802e8e9b060405000f80be36080809a02101747410100dc00c,
  0x5a80380275d1b060416400f00ba3608081aa0220174f8d8302068be0310e8178080019ef80c4740611d,
  0x1100be3a09d1b040818000f80ba3608082de02101746c101])) (.tip (readGen [0xf8d82] 10 138
  [0x7805d1d040410b01100ba3a08081e001e017474d8302054008804ebe360c0812e022013a6c1010214008,
  0x4402f8e82020a69d0310d81880800284022013ae8d830209900]))) (.tip (readGen [0xe8e82] 16 146
  [0xb601e017474101031c04402e9f1d06040bc7c0643a0310e81906c0cc080006101100ba7c741810178007,
  0x8804ebe360c0831c01e017c74d83020933e0310e818808001])))) (.fork (.fork (.fork (.tip (readGen
  [0xf8e82] 7 134
  [0x7601e017ce8d8302083807005f3a3a0c08206f80c8740641d0320d819010001e601e01746c10100bc005,
  0x7005f1d360c082])) (.tip (readGen [0xf8d82] 7 134
  [0xf80c836064020009d807004ebe360c081e601e01747410103b4003]))) (.tip (readGen [0x1d7cf8d84]
  12 141 [0x7c05d1d0404174010809d36080816e021017ce81010078003]))) (.fork (.fork (.tip
  (readGen [0x3e3ae8d84] 5 131
  [0x3608081fae80c43a0641b031018003a403c0274d820203f008805f3a040402701200be746c1810098005,
  0xf009d])) (.tip (readGen [0xe8e9d7cf8d86] 16 146
  [0x3a02f0d81880800322024017ce8d8302030808804eba360c080bc01e013a6c1010170004]))) (.tip
  (readGen [0xe8e82] 7 134
  [0x7601f017c74d8302083be02f1d0178740bc3605e0400081808805d3e3a0c081e601f017c6c10103b4006,
  0x7c05d3e360c0828c01e01747413e3608102]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0xf8e82] 13 142 [0xf00ba3a09f1b04080b100f00be74080803a01e017474101006c003])) (.tip
  (readGen [0xf8e9d74e8d86] 12 140
  [0x3101000161d01706c0b8040004f01100be3a6c181007804a02e9f1b060401c011009d746c181004c011,
  0x7c6c18102cdd01886c0c4040009500f00ba7c6c181021c03c02f8d8202039807c05d1b04040727c0621b,
  0xacf80bc3605e023a6c1010529d0190740b8040011d01100ba7c6c18104480440275d1b06040ca00f00ba,
  0x1200be3a6c18105fc03c02f8e9b060417800f009d3608082]))) (.tip (readGen [0xf8e9d74e8d86] 9 136
  [0x746c181029003c02f9d020204e807805d3e360c0811e01a013af8d8302025007005d1d7c6c201005c011,
  0x2000f600e009d7c6c18103b80440275f1b06040ce01100ba3a6c18102a80440275d1b06040a7012009d,
  0x360c0829e022017474d83020a63a0310e8188080026ae80bc3a05e0200088007805d3e360c081ee740b8,
  0xf009d3608082b6026017c74d83020a8007005f1d]))) (.fork (.fork (.tip (readGen [0x3e3ae8d84] 17
  147 [0x1100be746c181030c0440275d1b06040637405e1b0310100010803802f8e82746c1020084004])) (.tip
  (readGen [0x3a3af8d84] 11 139
  [0x3608100a401f01747413e360810096f80c47405f1d02e0d8174100006af80be3a05d1b02f018000cc016,
  0x2049807c04e9b0404092011009d746c181021804202e8d820203e007004eba360c080ea01c017ce811d,
  0x3c8e81986c0c404000ae00f80be36080814c021013af8d830204c007404ebe360c0812801d013ae8d83,
  0x7c05e3a0310e817c6c0be08001497c05e3a0308e817c6c0c4080014300f809d36080823802101746c101,
  0x7c05d1d040417d740611d0310d818c0c002c001f017ce8101057403c02f8e82020ac807c05f1d0404155, 0x0])))
  (.tip (readGen [0xf9d3a3a74d86] 16 146
  [0x2e8e9b0604126740621b02f0100037804402f8d820206e807805d1d04040b900f00ba3a6c1810104006,
  0x1c01746c10105b4044])))) (.fork (.fork (.fork (.tip (readGen [0x3e3a74d84] 6 133
  [0x8805d1b040413800f009d36080825801e017c6c10100b0003])) (.tip (readGen [0x1d7cf8d84] 9 137
  [0x1100be7408082a001e01747410104c00440274d820207b808804e9b040408f00f00be3a6c181005c005])))
  (.tip (readGen [0xf8e82] 17 148
  [0xbe024017ce8101030c03c02f9d020205f007805f1b04040bd00e00ba3a08080c6024017c741010084007,
  0x8804e9b040418f00f00ba3a08081]))) (.fork (.fork (.tip (readGen [0xf9d3a3a74d86] 12 140
  [0x60404f7c05e3a0310100013003802e9f1b060403a01280ba3a09f1b040801c00d00ba7c6c1810068014,
  0x204a808405f1b040407d00f80ba3a08080e401e017474d830202c006005f3a3a6c201014c03c02e8e9b,
  0x7405e0200065008805d1d04f8d820405b808405d1d04f8d8204059ba02f0d8178080016001e017474d83,
  0x3a05a1b02d013a360808294022017474d8302094807805d1d360c0823a01e017c7413a3608101f2f80c4,
  0x1e017ce8d83020ba007805d1b0404156])) (.tip (readGen [0x1d7cf8d84] 11 139
  [0x6040a97405c1d02e8d81840c000ec01b013ae8d8302029007005f1d360c0809601f01747410100c8010,
  0x40413600f009d746c18104d003e0274d820208a007805d1d04040f13a0621b02f010002b004402e8e9b,
  0x40417d01080be7408082aae80c23606102000a9007005f3a3a0c0829201f017ce8e83020a1807c04e9b,
  0x3e02f9d02020bf007c05f1d]))) (.tip (readGen [0x3a3af8d84] 5 131
  [0x2e9f1b06040e1010809d746c18100f003e0274d8202013808404ebe360c0804c021017474101009400a,
  0x2f0d81780c0027e01f0174f8e8302095807c05f1b04040fe00f80be7408081fa01f013a6c101039803e,
  0x7c05e1d])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xf8e82]
  1 126 [0x8805f1b0404068011009d3608080186c0c4020000800f00ba3a080800801e017ce8101000c005])) (.tip
  (readGen [0x3a3af8d84] 10 137
  [0x3ae9f1b080409700d009d7c6c181024403c02e8e827c6c1020061d0170740b83605c037c6c1010044017,
  0x3606602747410102ace81906c0c804e8d8202054007004ebe360c0814201c017ce811d36081013e02801,
  0x7c05c3a02f0e81586c0b0080010b00f00be3a0808212740b83605c020007c007805d3e3a0c0815e740c4,
  0x3a6c10104c8e81986c0cc04001317c0581b032011d36080825001e013a6c101047c03c0275d1b0604113,
  0x20a69d0330d818809d1d04041427405e1d02f0100050003402f9d023a6c10204cdf0168e80c83606603,
  0x740621d0340d81980df3a04041613a0641b032013e3a08082a20220174f8e83]))) (.fork (.tip (readGen
  [0xe8e9d7cf8d86] 11 138
  [0x10809d746c18101c5f017c6c0ce0474d82020291d0308d81840800064740c43606202746c1010048014,
  0x2e8d816c08e9b04040a000f80be7408e9b0408092010809d74f8d84020431d0318d818c09d1d0404076,
  0x275d1b06041117405e1d0320d81780c001e2740c43606202747410102b0e81686c0ac04e8d8202054ba,
  0x84740c23606203000a0ba02f0d817808e9b040413401080be7408e9b0408121010809d746c1810450042,
  0x3606102000ae9d0308d818409f3a04041533a0611b030813a3a08082a4740c636063027ce81010525d01, 0xe80c2]))
  (.tip (readGen [0x3a3af8d84] 14 143
  [0x746c18102d40200275f1b060405900a009d7c6c18101540100275d1b060405400c009d7c6c18100f4013,
  0x36080822e01c01746c101035003802e9f1b06040d2012009d746c18103000180275f1b06040b600c009d,
  0x700800308022017ce8101060ce81706c0b804001703a0641b032010005add0190740b80400168011009d,
  0xe80bf3605f82008c83e0240e81200800320f80d87405c1d0340180062003802f8e82020c3be0320d81])))) (.fork
  (.fork (.tip (readGen [0x3e3ae8d84] 18 149 [0x2401746c1010110001])) (.tip (readGen
  [0xf8d82] 11 140 [0x7c05d1d040414900f809d36080810c01f017c7410101d8003]))) (.tip (readGen
  [0x3a7cf8e84] 17 147
  [0x1d01786c0bc04000c300f00ba7c741810189d0188740c4040004301100be74741810084004])))) (.fork (.fork
  (.fork (.tip (readGen [0x75d3a7cf8d86] 4 130
  [0x3a6c101039403e02f9d023a6c10200edd01880400048022017ce8101008c04402f8e82746c102002c007,
  0x8805f1d040413d01100be3a08081f801f01])) (.tip (readGen [0xf8e9d74e8d86] 13 142
  [0x1080be740808246022013a6c10103540440275d1b06040cf01100be360808170022017c6c1010074005]))) (.tip
  (readGen [0x3e74e8e84] 9 137
  [0x7805d1d360c0823601e01747410103dc04402f8d8202053807805d1d040408f00e00ba7c74181005c007,
  0x1e01746c101052004402e8d820209800]))) (.fork (.fork (.tip (readGen [0x3e74e8e84] 18 149
  [0x3a0310d817808000c80220174741010110002])) (.tip (readGen [0xf8d82] 13 142
  [0x7c04e9b04040c400f80ba3a6c18102c40440274d820204c809004eba360c080ba01f013a6c10100dc009,
  0xf80be3a080830c01f0174741010609d0188740c83605e03000b2006805d1d04f8d820406880]))) (.tip
  (readGen [0x3e3a74d84] 3 129
  [0x3c02e8d8202073808805d1d040407900f00be3608080200220174741010028004]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x3e74e8e84] 12 141
  [0x1080ba3a0808166022017474101021c03802e8e9b060405300f80ba3a0808038022017c6c101004c006,
  0x4402f9d1b060414a])) (.tip (readGen [0xf8e82] 13 142
  [0x7c05f1b040409901200ba36080812ce80b8360640200044008805f3a360c080ba024017474101006c00a,
  0xf809d3608082f201e017474d83020bb808405d1d04040cb7405f1b031810002d003e02f9d020204d00]))) (.fork
  (.tip (readGen [0xf8e9d74e8d86] 12 140
  [0x2f0100013c0440275f1b060403a01100ba7c6c18100700420275f1b060401a012009d746c181004c00f,
  0x40011d01100ba7c6c18104480440275d1b06040ca00f80ba7c6c18102cdd0188740bc04000957405e1b,
  0x7c74d83020bc008805d1d360c082c6022017ce811d3608102a8f80c836064023a6c1010529f0178740bc,
  0x8805f1d360c082fe01e01])) (.tip (readGen [0xf8d82] 18 148
  [0x1d0188740bc0400193011009d7c6c1810110002])))) (.fork (.fork (.tip (readGen [0x3e3ae8d84]
  12 141 [0x40a5008405d1b04040b301100ba36080810ef80c47405e1d02f0d817810000a601f01746c1010070005,
  0x8805f3a0474d82])) (.tip (readGen [0x1d7cf8d84] 12 141
  [0x3c02f9d02020bf807805f1d040416300f00ba3a08082a8022013a6c101021c004]))) (.tip (readGen
  [0x3e74e8e84] 15 145
  [0x1f01746c101062403e02e8e8202090007805f1b04040d301100ba3a08080ac02201747410100f8005])))) (.fork
  (.fork (.fork (.tip (readGen [0xe8e9d7cf8d86] 12 140
  [0x2e010000d004402f9d1d060401e00f009d746c181007004c02f9d1b060401a00d00ba7c6c181004c018,
  0x3608100b0f80d4740701b033019d3608080a6024017ce8d830201d3a0320e81606c0b806000363a05c1b,
  0x44804402f9d1d06040f9010809d746c18102cc04402e9f1b06040b0011009d36080811c022017ce811d,
  0x310100051003c02f9d023a6c10204a404c02f9d023a6c10204740420275d1b060411500e009d746c181,
  0x786c0c404001743a05d1b02e810005b8e81786c0bc04001547405a1d0360d81980df3a040414a7c0621d,
  0x3c02f9d1d060417f00f00be747418105e0e81])) (.tip (readGen [0xf8e9d74e8d86] 11 140
  [0x3e0274d82020b0008404e9b040414901080be36080813001f017ce81010148004]))) (.tip (readGen
  [0x3e74e8e84] 15 145 [0xe00be7408081b40220174741010158002]))) (.fork (.fork (.tip
  (readGen [0x3e3a74d84] 13 141
  [0x20283e0310e8178080006e01c0174f8e9b080401f01100ba7c6c181007403c02e8e827c6c102006c019,
  0x3606c027c6c101022004402f8d820203a3e0320e81506c0b006e8d820202ebe02e0e81906c0d006e8d82,
  0x3301be360808168f80b83a05e1b02d01ba3a080816201e0174f8d830204d3e02f0e81880800132740d8,
  0xa005f3a3a6c201052c03802e8e9b06040d501400ba3af8d8402068be02f0e81880800188e80c43a0641b,
  0x2e8e9b060417301200ba3a6c18105bc03802f8e9b060416536068013a6c101059003c0274d82020ac00,
  0x1100ba3a6c181060804802e9f1d36100830001e017c74d83020bc80a005f3a3a6c20105dc044])) (.tip
  (readGen [0xe8e9d7cf8d86] 17 148
  [0x3c02e8e82020c7808805f3a040410c01100ba3608081be01e01746c101018c004]))) (.tip (readGen
  [0xf9d3a3a74d86] 12 140
  [0x9e0220174f8d830201d008c05d1d04f8d820400e008805d3e360c08034e80c83a0621b0310180004c00d,
  0x310200032803e02e8e827c6c10202cc04402e8e9b060409501200be7474d8402029807005d1d360c080,
  0x11009d746c181058df0188740c43606403746c101052804402e8e827c6c1020449f0178e80c43a0621b,
  0xf00be3a09d1b0408178])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0xf9d3a3a74d86] 4 130
  [0xf00be3608081c002201747413e360810076022017c7413a360810048f80c47405e1d02f0180002c007,
  0x1e01746c10104f404402e8d820207d807805d1d04040e4])) (.tip (readGen [0x3a7cf8e84] 8 135
  [0x2f8d8202087be02f0e818808001ea022017ce8101022403802f9d1d060404801300be74741810058008,
  0x7804e9b040414e00e00be7408e9b040813c00f00be3a6c18104bc03c]))) (.fork (.tip (readGen
  [0xf8e82] 10 138
  [0x1100be740808118022017c6c101022c04402e8e820203d009005f1d040401800d00be74741810044013,
  0x40409f00f00ba36080813cf80b87405c1d02e0d8170100012e01c017ce81010244e81786c0bc0400090,
  0x7ce8d8302094007805f1b040411300f00ba3a08081de022017474101029404402f9d0202050807805d1b,
  0x22013a6c10105f004402e8e9b060416101200be7408e9b040815100f009d36080829a02201])) (.tip
  (readGen [0x1d7cf8d84] 15 145
  [0x3c02f9d02020c5808405d1d0404189010809d360808240024013a6c1010158004])))) (.fork (.fork (.tip
  (readGen [0xe8e82] 10 138
  [0x7805f1b04040ad00f00be3a08081420220174f8e830204b807805f3a040407a740621b02f01000044005, 0x0]))
  (.tip (readGen [0x3a3af8d84] 13 143
  [0x4402f8e82020c0007805f3a040414b00f00ba360808162022013a6c1010174004]))) (.tip (readGen
  [0xf9d3a3a74d86] 13 142
  [0x275d1b060416400f80be360808196e80c2360610200058807c05d1d040409900f00ba3a6c1810140006,
  0x1f01746c10105bc03c])))) (.fork (.fork (.fork (.tip (readGen [0xf8e82] 7 134
  [0x209d009005f3a040410a3a0580100079809005d1d04040cd00f00ba36080805c01c017c6c10100ac008,
  0x3c02e8e9b060414601200be3a6c18104ec0440274d82])) (.tip (readGen [0x3e3ae8d84] 14 143
  [0x3ae8d8302059007005f3a360c080aa0180174f8d830202a007804eba360c0809c01e01746c10100e400b,
  0x3a6c181062805002e8e9b06041817405e1b02f010004900480275d1b06040d201100ba36080818a01c01,
  0x1400be7408e9b040819001200ba]))) (.tip (readGen [0xf8d82] 10 138
  [0x3a080815af80c43605e0200055808805d1d360c0815001e013a6c101021404402e8e827c6c102004400b,
  0x275d1b0604132011009d360808226022017474101042c03c02e8e8202078008805f1d04040af01100ba,
  0x3a05e1b02f0100050803c]))) (.fork (.fork (.tip (readGen [0xf8e9d74e8d86] 3 128
  [0x74f8d8302071808804eba360c080f201e017ce810101ac03c02f8e9b060400f00f009d746c1810028007,
  0x1e013a6c10103e8e818804001ce02201])) (.tip (readGen [0x3a3af8d84] 14 143
  [0x7c6c18101640280275f1b0604055008009d746c181015003c02e9f1b060404e00d009d7c6c18100f4011,
  0x6040c000a009d7c6c18102d80380275d1b06040b500f00ba7c6c18102c803802e9f1b060405f00c009d,
  0x8001707c0641b032010005ac03802e8e82020b3007005f1b04040d900e00ba7c6c18103480480275d1b,
  0x1f0150e80b83a04c1b02a02000641f01906c0c804001887c05e3a02f0e81786c0bc]))) (.tip (readGen
  [0xe8e82] 13 142
  [0x2f8e9b060405d00f00be3a6c181014003c02f8e820201c007804ebe360c0803e023017c74101007400c,
  0x208b007c05f3a04040eb7c0623a0310e81886c0bc08000d101100be3a0808170022017c741010268044,
  0x7c05f1b040418200d009d7c6c181060003e02f8e82]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0xe8e82] 13 142 [0x3c02f9d1b06040b100f00be3a080803a01e017ce8101006c003])) (.tip
  (readGen [0x3e3ae8d84] 9 137
  [0x7ce811d3608102ec028013a6c1010521f0170e80c83a0641b0320200046c04802f8e82746c102005c004,
  0x2401]))) (.tip (readGen [0x3a7cf8e84] 14 143
  [0x6000b601100be740808136f80b03a0641b0320180015403002f9d1b06040547c05a1b031010000f4008,
  0x24017c74d83020c8009005f1d360c0831001e017c74d83020b83e02c0e81906c0c8]))) (.fork (.fork (.tip
  (readGen [0xf8e82] 16 146
  [0x35c02802f9d1d06040617c05c3a02f0e81706c0bc080005e00f00ba3608080b801c017c741010080006,
  0x7005f3a3a0c081b6022017474101])) (.tip (readGen [0xe8e9d7cf8d86] 9 136
  [0x74f8e8302055007005d3e360c0814e022013a6c10102740380275d1b060408a011009d746c181012400c,
  0x3a0c08298e80bc3a0620200098008804eba360c081ee022017ce8d8302077007005f3a360c0819c01e01,
  0x740621b0310100057803c02f9d02020ad808805d3e]))) (.tip (readGen [0xe8e82] 16 146
  [0x7405e1d02f0100036dd0178740bc040006100f00ba7c741810178003])))) (.fork (.fork (.fork (.tip
  (readGen [0xe8e82] 13 142
  [0x74f8e830205a008805f3a360c0816201e0174f8e8302044006805f1d360c080ba022017ce8101006c008,
  0x1a013af8d83020c0008805d1d04f8d82040b23a0310e818808001a201e01])) (.tip (readGen
  [0x1d7cf8d84] 8 135
  [0x7ce8e8302097809004ebe360c081e8024013a6c101022404802f8e9b060404800a00be3a6c1810058008,
  0x4802e8e82020ad009005f3a040414e7c0681d0320d81700c0027801401]))) (.tip (readGen
  [0x3a7cf8e84] 17 147 [0xf80c43605e020005f007805f3a04040bb7c0641b02e0100010c003]))) (.fork
  (.fork (.tip (readGen [0x3e74e8e84] 11 139
  [0x40808600f80be3608080f601e013ae8d830203b007c05d1d360c080a4e80c23a0611b0310180004800b,
  0x4d004202e8e820208a008805d1b04040f100f009d746c18102b004402e8e9b06040a000f80ba3a09f1b,
  0x3c02f9d1b060414901200ba3a6c181])) (.tip (readGen [0xf8d82] 15 144
  [0x3605c02747410105c5f0190e80c83a05c1b02e0200059c03e0275d1b060405700f009d7c6c18100f8005,
  0x7c05f3a3a0c08312740b8]))) (.tip (readGen [0x3a3af8d84] 4 129
  [0x6040e5012009d746c181039004202f9d023a6c10201b0d817805f1d040402401100ba7c74181008c008,
  0xe80c4020013d740621b02f010003f1f0188e80bc3a05e1b02f020003ec0420275f1b]))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0xe8e82] 2 128
  [0x8805f1b040406e00f00be74080801201e017c74101001c003])) (.tip (readGen [0xf8e9d74e8d86] 7
  134 [0x8805f3a0474d82040a33e0311d0178740c436062040008380a004ebe360c08206024013a6c10103b4004,
  0x0]))) (.fork (.tip (readGen [0x3e3a74d84] 12 141
  [0x1100ba3a6c181052804202f8d8202059808805f1b040408700f80be36080803801e017474101004c005])) (.tip
  (readGen [0x1d7cf8d84] 14 143
  [0x360c080be024017ce811d3608100aa028013af8d830202a009805d1d360c0809c022013a6c10100e4010,
  0x360c081a401c013a6c10103140380275f1b06040c000f00ba3a6c18102c80380274d820204d80a005d1d,
  0x600c00314024017ce8101061c03802f9d1d060418400f00ba3a0808306740a8360540200086805005d1d,
  0x7002f9d1d0604190740641d0320d81])))) (.fork (.fork (.tip (readGen [0xf8e82] 20 152 []))
  (.tip (readGen [0xe8e9d7cf8d86] 8 136
  [0x4802f9d02020ba807005f3a040412f00f009d360808234024013a6c10100c0004]))) (.tip (readGen []
  16 145 [0x7c74d830205cbe0350e81a809d1d0404061740621d02d0d81600df1d040405e740641b02e0100008000b,
  0x2f0d81700dd1d04040db00f00be7474181035df0178740b83605e03000639d03200be3a080817801e01,
  0x12009d74f8d84020c7007804ebe360c0831a01e017475f1b08041727c0621d])))) (.fork (.fork (.fork (.tip
  (readGen [0x3a7cf8e84] 6 133
  [0x3c02f8d820209c007805f1b040410600e00be3a08081d8022017ce810100b0004])) (.tip (readGen
  [0xf8e9d74e8d86] 17 148
  [0x440274d8202086008805f1b04040c300f00be36080817c01e01746c10102f4004]))) (.tip (readGen
  [0xe8e82] 12 140
  [0x1d007804ebe360c0803c0260174f8e830200e3e02c1d01786c0b4060001a01200be746c181004c019,
  0xf00ba7c74181021c03402f8e9b060405800a00ba7c74d8402029807805f1d360c0809ef80bc7405e02,
  0x88740c404000ea00e00be746c181032804402e9f1d06040b700f80ba7c7418102cc03c02f8e9b0604095,
  0x7c7418104dc04402f8e9b060412200f00be3a6c181047403e02e9f1d060411500d009d7c6c18103e5d01,
  0x74f8d83020b7009005d1d04f8d82040b1807805d1d04f8d82040b11d02c0d81a009f1b040414a01080ba,
  0x26013af8d83020bf808804ebe360c082f002201]))) (.fork (.fork (.tip (readGen [0x3a3af8d84] 2
  127 [0x7805d1b04040787c05e0100037007804e9b040406a01100be7408080ce01e017c741010034005])) (.tip
  (readGen [0xf8d82] 15 144
  [0x746c181016c0440275f1b060405a00f009d746c181015c0440275d1b0604040011009d7c6c18100f800b,
  0x3a0621b0310100043803c02e8e827c6c102035804402e8e9b06040d301200ba3a09f1b0408060011009d,
  0x1e0174f8e83020c59d02e0d817009d1d0404171]))) (.tip (readGen [0xf8e9d74e8d86] 6 132
  [0x3608081fe024013af8d8302076008805f3a0474d820403f808805f3a040402d740621d031010000a0007,
  0x1b02e008004e00480275f1b0604100011009d]))))) (.fork (.fork (.fork (.fork (.tip (readGen []
  9 137 [0x20a6008805d1d04040ee00f00ba3a080819c022017c74101023df0188e80c43a0621b02f0200005c005,
  0x3c02f8d82])) (.tip (readGen [0x3a7cf8e84] 14 143
  [0x740641d0340d81b00c000aa028017ce8d830202a008805d3e3a0c0809cf80b87405e1d02d018000f4010,
  0x7c74181034803c02f9d0202062be02c0d81a0080016c0240174f8e830202fba02c0e81606c0a00600059,
  0x40418700e00be3a6c18105a004402f8d820208b806005f3a0474d8204086809005f1d04040d900e00ba,
  0xc005f1d360c08320024017c74d83020c4007004e9b]))) (.tip (readGen [0x3e3ae8d84] 14 143
  [0x740621b02f01000144001]))) (.fork (.fork (.tip (readGen [0xf8e82] 16 146
  [0xe00be7474181036c03802f9d1d06040617c05c1d02e01000178003])) (.tip (readGen [0x3a3af8d84] 13
  141 [0x202e808404ebe360c08070021013ae8d830201b9d0310d818809f1d040401f00f809d7c6c1810074014,
  0x2062007804eba7c6c20102d0e81886c0c404e8d8202058807004eba7c6c2010221d01906c0c80474d82,
  0x2f0e817809f3a040414b7c0623a0310e81886c0c408000d57405a1d02d013e3608081a201f013ae8d83,
  0x2f9d017c740be3605f04000b9ba02e8e817c6c0c4060016f01080ba7c74181059404202e8e82020ac3a,
  0xe80be3a05f02000c11d02f0d817809f1d040418001080ba7c7418105e5d0178740bc04f9d02020bbbe]))) (.tip
  (readGen [0xe8e82] 16 146
  [0x320d819008001b6022017ce8101035c05002f8e82020613e02c0d81a008000c20240174741010080005, 0x1d]))))
  (.fork (.fork (.fork (.tip (readGen [0xe8e9d7cf8d86] 13 142
  [0x3a0310d817808002ee022013a6c1010258002])) (.tip (readGen [0xf8e82] 12 140
  [0x7408e9b040801e7c0633a0310e81846c0bc080001c00f80be7474181006804802e8e827c6c102004c019,
  0x2f0d817809d1b040405300f00be746c181013c03c02e8e827c6c102013003c02f9d1d060403a00e00be,
  0x2ddf017ce80c23a0611b030820002cc04402f9d1b060409500f00ba36080811cf80bc7406202000439d,
  0x89007005f3a0474d820407c808805f3a3a0c081d402201747413e360810194e80c43a05e1b02e0180,
  0x2f8e9b060416201100ba3a6c1810551f0184740c204001377405f1d0308d81880c0022ae80c43a05e02,
  0xf00be7408e9b040817801100ba3a6c18105d003e02e8e9b060416e01100be3a6c181058c03c]))) (.tip
  (readGen [0x3a7cf8e84] 15 145 [0x8804e9b040418b01080be740808240021017c6c101015c003])))
  (.fork (.fork (.tip (readGen [0x1d7cf8d84] 12 141
  [0x7805f3a3a0c0829401f013a6c10102cc03c0274d8202043809004eba360c080a6021013a6c1010070006,
  0x3c02f9d02020bf80])) (.tip (readGen [0x3a3af8d84] 10 139
  [0x22017ce8101058404402e8e82020a1009004e9b0404132011009d36080825001e017c6c1010044005]))) (.tip
  (readGen [0xf8e9d74e8d86] 10 138
  [0x2098be0321d01886c0c4060012800e009d746c18102a003802e9f1b060409700e009d7c6c181004400a,
  0x40b0808805f1d360c082a2022017474d83020a1008805f3a04041337c0621b031010004c803c0274d82,
  0x7805f3a0474d82])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x1d7cf8d84] 3
  129 [0x3c02e8e8202037808805f3a040402200f009d36080802001e017ce8101003c004])) (.tip
  (readGen [0xf8d82] 16 146 [0x22017ce8e83020c8808804eba360c08082024017c6c1010080003])))
  (.fork (.tip (readGen [0x3e3ae8d84] 13 141
  [0x3a05e1b02f013e7408080ba740c436062027ce8101014003e0275d1b060404d011009d746c181006c010,
  0x746c18103600440275f3a3610081a2022013ae8d8302065808404eba7c6c20102c5d01886c0c40400096,
  0x8405f3a0474d82040b5008405d1d360c082cae80c43605e023a6c101052dd017c6c0c2040012a011009d,
  0xf80ba3a6c18105e5f0188e80c40474d82020bb808405f3a0474d82040b780])) (.tip (readGen
  [0x75d3a7cf8d86] 17 148
  [0x3c02f9d02020c7808805f1d040410c00e009d36080818601e013a6c10102f8004])))) (.fork (.fork (.tip
  (readGen [0x3e74e8e84] 15 145 [0xf00ba3a08080ac01e01747410100f8002])) (.tip
  (readGen [0x75d3a7cf8d86] 9 136
  [0x1e022017ce811d360810114026017c74d8302025008805f3a0474d820402480a005f3a3a6c201005c011,
  0x2067008805f3a3a0c0815401e017c7413a36081014e01e017c7413a360810148022017ce811d3608101,
  0x7805d3e3a0c0826001e017ce811d3608101ee024013af8d830207b009005f1d360c081dc01e017c74d83,
  0x8805f1d040415b740621d02f0d81700c002a0f80c47405e1d0310d8188100029e01e017ce8e83020a600, 0x0])))
  (.tip (readGen [0xe8e82] 10 138
  [0x7804ebe360c082a2022017c6c101042c04402f8e8202048807805d1d0404018740621b03101000044005, 0x0]))))
  (.fork (.fork (.fork (.tip (readGen [0x3e3ae8d84] 8 135
  [0x74080821e01e013a6c10103240380275d1b06040a201200be740808138e80c43a05c1b02f018000c000b,
  0x56804802e8e9b060413c00c00be7408e9b040812f3a0621b03101000469d0188740c4040011900e00be,
  0x1c017ce811d3608102ea024013a6c101])) (.tip (readGen [0xe8e9d7cf8d86] 7 134
  [0x7408e9b040810701200be746c181040c0380275d1b06040f301100be7408081da022013a6c10100bc006,
  0x1d0188740bc040014601100be]))) (.tip (readGen [0x3a3af8d84] 12 141
  [0x1f017ce810105d003e0274d8202091007c05d1b04040b001080be3a080803c01f017c6c1010068005]))) (.fork
  (.fork (.tip (readGen [0x3a3af8d84] 3 129
  [0xce01e01746c10101e403c02f9d0202037808805f1d040402200f00be3a080801e01e01746c1010028006,
  0x11009d3608081])) (.tip (readGen [0xe8e9d7cf8d86] 13 142
  [0x320d8190080029601e01746c101032c0380274d820204b009004eba360c0811001a01746c101006c008,
  0x8805d1d04041793a0641b032010005dc03c02f9d02020b7ba]))) (.tip (readGen [0xe8e82] 10 138
  [0x3c004402f9d0202077808805d3e3a0c0812e01e0174741010061f0190e80c43a0621b03202000044009,
  0x7805d3e360c082c201e013af8d83020a8807805d1d04f8d82040a1007805f1d360c08250022017c6c101, 0x0])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [0x75d3a7cf8d86] 13 142
  [0x4402f8e820206a808804e9b04040b87405e1d02f0100007c003])) (.tip (readGen [0x3a7cf8e84] 10
  137 [0x7809f3a04040977c0621d0320d81880c0012201e017ce810101c1d0188740c436064037c74101004400a,
  0x36081029a022017c6c101047c04402f9d1b060411301200be3a6c181042c0440274d8202084ba0310e81,
  0x7c05e1b02d011d3608082a201e017ce811d]))) (.tip (readGen [0x3e3ae8d84] 11 139
  [0x1d9f0184740ba3605c0300029008805f1d04e8d8204025807c04e9b040403200f809d746c181004800e,
  0x7c05d1b040411400f80ba360808222026013ae8d8302054ba02f8e818c6c0c406000a000f00ba3a6c181,
  0x7c04e9b040415d00e80be7408e9b040814900f809d36080828201f017ce8101048404202f9d020208e00, 0x0])))
  (.fork (.fork (.tip (readGen [0xf8e82] 17 148 [0xf00be740808186022017474101018c002]))
  (.tip (readGen [0xe8e9d7cf8d86] 10 138
  [0x2e8e8202057807804e9b040409f00e009d746c181025c03c0275d1b060409001100be746c1810044009,
  0x1f01886c0c404001617c05e3a0330e81886c0bc080015f01200be740808216022017ce810103e0044]))) (.tip
  (readGen [0xf9d3a3a74d86] 17 148
  [0x3c02e8d8202086007805f1b04040df01100ba3a080817a01c017c6c101018c004])))) (.fork (.fork (.fork
  (.tip (readGen [0xf8e82] 16 146
  [0x1200be7474181036c04802f9d1d06040617c0641d03201000178003])) (.tip (readGen [0x3a3af8d84] 6
  133 [0x4402f9d02020a2808804e9b040413800f00ba3a080825801c017c6c10103b0004]))) (.tip
  (readGen [0x3a7cf8e84] 18 149 [0x8805f3a04040bf7c0621b02d01000114002]))) (.fork (.fork
  (.tip (readGen [0xe8e9d7cf8d86] 6 132
  [0x2f9d1b060410000f00be7408081fe014017ce8d83020763e02f0e818808000fe022013a6c10100b4007,
  0x7c0623a0310100051404802f9d023a6c10204e0038])) (.tip (readGen [0x75d3a7cf8d86] 12 140
  [0xe9d01786c0bc040001e01080be7408e9b040801c01180be3a6c181006804402f8e82746c102004c018,
  0x3af8d830202c009804eba7c6c201014c0440275f1b060404f00f00be3a09d1b040804c01100be3a6c181,
  0x2f0e81886c0c408000f901100be3a09d1b04080ca01080be7408e9b04080b3011009d3608080e602201,
  0xf009d7c6c18104880480275f1b060411d01080be7408e9b040811500f00be7408e9b04081127c0623a,
  0x74f8e83020b7007805f3a3a0c082c6022017ce8101055c04402f8e82020ab1d0310d818809f1d040414a,
  0x1d0178740bc3605c03000bf807805d3e3a0c082e801f01]))) (.tip (readGen [0xe8e82] 6 132
  [0x22017c6c10103fdf01a0e80c83a0641b034020003b004402e9f1b060407f00f00ba7c7418100a8008,
  0x7805d1d04f8d820409c807005f1d360c0827002201747413e360810258f80c8740641d0320d819010002,
  0x0]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0xe8e82] 1 126 [0x1100be3608080cc6c0c4020000601100be740808008022017c74101000c004])) (.tip
  (readGen [0xe8e82] 9 136
  [0x4080aa00f00ba7c74181023df01886c0c4040004a00f00ba3a0808032f80b83a05c027474101005c00e,
  0x40410200f00ba7c7418103ddf01886c0c404000ee7c05e3a02f0e81886c0bc08000ce00f00ba3a09f1b,
  0x60417b011009d7c6c181054004402f8e9b060413500d00be3a6c181049c03c02f8e820208f007805f1b,
  0x3c02e9f1b]))) (.fork (.tip (readGen [0x3a3af8d84] 10 137
  [0x401e0174f8d830203d1d0310d8188080006202201747413e360810030740c43605e027c6c1010044018,
  0x2e01a013af8d8302048808804ebe360c08118022013ae8d8302042807805d1b040408401100be7408081,
  0x310d819808001e06c0b802000ad01100ba7c6c181029403c02f9d023a6c102027c03c0275d3e3610081,
  0x2094007804e9b040411f00f009d746c181044df0170e80c43a05e1b02e0200042c03c02f8e82020849d,
  0x7ce811d360810266f80bc740621b034019d360808264e80c83a05e1b031018004c5f01786c0bc0474d82,
  0xe81786c0bc04e8e82020a13e02f0d8188080028001e01])) (.tip (readGen [0x1d7cf8d84] 15 145
  [0xe00be3a08082ce022013a6c1010158002])))) (.fork (.fork (.tip (readGen [0xf8e9d74e8d86] 17
  148 [0x1200be36080808601e017ce81010108002])) (.tip (readGen [0xe8e9d7cf8d86] 12 140
  [0x746c18100e8e81906c0c804000363a0621b031010000d003c02f9d1d060401e01200be746c1810068013,
  0x2e8d820203e808805f3a0474d820402c3a0360d81b008e9b040405301100be7408e9b040804f01200be,
  0x780800288022017ce811d36081023a01d013ae8d8302059807804e9b040408e00e009d746c181021c03e,
  0x3a0c082f001e0174f8e83020b1808805d1d040415701100be7408082ac740c83606402000aa1d02f0d81,
  0x8805f3a]))) (.tip (readGen [0xf8e82] 16 146
  [0x24017ce81010309d01786c0bc040005e01100ba3608080b8024017c741010080004])))) (.fork (.fork (.fork
  (.tip (readGen [] 18 149 [0x4402f9d1d060406401100ba7c741810114002])) (.tip (readGen
  [0xf8e9d74e8d86] 12 140
  [0x746c18101300380275f1b060403a01180ba7c6c18100700340275f1b060401a00f009d746c181004c018,
  0x7c05d1b04040723a05e1b02f01000161d0178740b436058037ce8101014dd01786c0bc040004f011009d,
  0x2f8e9b06040f900f009d746c181032804402e9f1b06040b700f009d746c18102c003c02f8d820203980,
  0x740621d0310d81881000252f80c43606202000913a0310e81706c0bc060011d00f80ba7c6c1810454038,
  0x60417800f00ba3a6c181058c03c0274d82020ab1b028009d36080829401e017ce811d360810288f80bc,
  0x1100be3a6c18105fc04402f8e9b]))) (.tip (readGen [0x3a7cf8e84] 11 139
  [0x3a6c10201d804402f9d1b060407500f80ba7c6c181014804402f8e9b060403501100be3a6c18100cc010,
  0x208a007805f1d360c0815c021017ce8d8302049808405f1b040409201080be746c181021804402f9d02,
  0x20ac808404e9b040415500f00be3a6c181054c04402f8e9b060414901080be3a6c181050c03e02f9d02,
  0x1f013a6c10105f80420274d82]))) (.fork (.fork (.tip (readGen [0xe8e82] 17 148
  [0x1100be3a080818601e0174741010084002])) (.tip (readGen [0xe8e9d7cf8d86] 11 140
  [0x4202f9d02020a4808405d1d0404076011009d3608080a401f01746c1010048004]))) (.tip (readGen
  [0x3e74e8e84] 6 133 [0x8805d1b040414500e00be7408081d802201747410100b0003]))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [0xe8e82] 11 140
  [0x8405f1b040414901080be3a080813001f017ce81010048003])) (.tip (readGen [0xf8e82] 12 140
  [0xe01e017ce8d8302027be0310e817c6c0c6060001c01100be7474181006804402e8e827c6c102004c00f,
  0x2e8e827c6c1020329f0178e80be3a0610300059808805f3a360c0812af80bc7405e1d02f0d817810001,
  0x360c082dc022017c74d83020b1808805d1d360c082a801e017ce8e9b080414a7c0621d02f01000448044,
  0x9005f3a0474d82040bf807805f3a0474d82040bc007c05d1d]))) (.fork (.tip (readGen [0x3a7cf8e84]
  11 139 [0x7c080012801f017c6c101024804202f9d1b060408601100be7408e9b040807600f00be7474181012c009,
  0x3e0274d82020ac808805f1d360c08292021017ce81010445f0184740c836063030004c1d02f8d81])) (.tip
  (readGen [0xe8e9d7cf8d86] 17 148 [0xe00ba3608080c4022013a6c1010108002])))) (.fork (.fork
  (.tip (readGen [0x3e3ae8d84] 15 145 [0xf00ba3608080ac01e01746c10100f8002])) (.tip
  (readGen [0x75d3a7cf8d86] 11 140
  [0xa601f017ce8101054804202f8e82020a4808804e9b040409800f809d360808128021017ce810101d8006,
  0xf80be3a08082]))) (.tip (readGen [0xe8e82] 14 144
  [0x1e017c6c101062004402f9d0202069009005f1d04040b601100be3a08080aa022017c7410100f4005])))) (.fork
  (.fork (.fork (.tip (readGen [0x3a3af8d84] 11 139
  [0x40804b7c0621d02e0d81780c0006a740bc3605e0200019807c05f3a040403201080ba7c6c1810048017,
  0x7c05d1b040407b00e80ba7c7418101d803c0275d1b060407500d80be7408e9b040805200f80ba3a09f1b,
  0x7c04ebe360c0812801f013ae8d8302049807c04e9b0404092010809d36080811a01f013ae8d830204300,
  0x6c740c23605f04000a49d02f8d817c0800286740c802000ae00f80be36080814c01f013af8d830204c00,
  0x7c05f1d040417e00f80ba3a08082fa021017c74101056404202f8e82020aabe02e9d01])) (.tip (readGen
  [0x3a3af8d84] 11 139
  [0x7c7418101d803a02f9d023a6c102014804402e8e827c6c102012df0184e80be3a05f1b02f820000d400d,
  0x50c04402f9d023a6c10204d003e0275f1b060409400f009d746c181024c0420275d1b060408600f80ba,
  0x3606203000b03a0308d817c08002a60210174f8e83020a93e02f00800525f017ce80c23a0611b0308200,
  0x1d0184740c2]))) (.tip (readGen [0xf9d3a3a74d86] 14 144
  [0x3802e8d82020c8007805d1d04040b501100be36080816401c0174741010150004]))) (.fork (.fork (.tip
  (readGen [0xf8e82] 12 140
  [0x7474d830201b006805d1d360c0806801e017ce811d36081003c6c0b8020001c00e80be74741810068018,
  0x2039808405f1b04040723a05a1b02f013a3608080a6022017ce8d8302027807805f3a3a0c0807401801,
  0x6ee80ca3a0621b031818002cc04402e8d82020473a0310d8178080010e02101747410101f404402f9d02,
  0x3a6c181051004402f9d1b060411d740621d0308d81840c0022ae80b83605c02000891d02f0d817808001,
  0x3608102f0022017474d83020ba007005d1d360c082dc024017c74d83020b1807804e9b040415701100ba,
  0x1e017ce811d])) (.tip (readGen [0x3a3af8d84] 16 147
  [0x1c022017ce810105c80440274d8202093008805d1b04040de00d00be3608081b601a017c6c1010184006,
  0xf00be3a08083]))) (.tip (readGen [0xe8e9d7cf8d86] 12 140
  [0x40405300f80be7408e9b040804f01080be746c18100e80420275d1b060401c01080be746c181006800a,
  0x2f8d817c08002a8021013ae8d8302089007a04eba360c0816601f013ae8d8302043ba0320d819008e9b,
  0x740c13606082000b71d])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x3e74e8e84]
  3 129 [0x3c02f8d820203c807805d1b040406f00f00ba3a080802001e017c6c1010028004])) (.tip
  (readGen [0x75d3a7cf8d86] 11 138
  [0x7c04ebe746c2010218e817c6c0be04f9d020203b008405f3a0474d8204038808805f3a3a6c201012c012,
  0x74080815801c0174f8e9b08040a900f009d74f8d84020501b02f009d36080813001f013af8d830204900,
  0x2e9f1d0604141010809d7c6c181047003e02f9d023a6c102044404402e9f1d06040f1740621d031013e,
  0x3606102000aa9d0308d818409f1d04041533a05f1b02f813e3a0808292e80be3a05f027c74101050c042,
  0xd818804002b2e80be]))) (.fork (.tip (readGen [0xf8e82] 9 136
  [0x3a0621b0310200022803802f9d1d060404a7405c1d02f0d81880c00092e80b83a05c027c74101005c010,
  0x3a09f1b04080a701100ba3a09f1b04080a400f00ba36080813ae80bc3a0621b0320180023df0178e80c4,
  0x60414c00f00ba3a6c18104c003c02f9d1d06040ee01100be7474181033804402f8e9b06040aa01100ba,
  0xf00ba3a6c181057804c02f9d023a6c102054003c02f9d023a6c102053c03c02f8e9b])) (.tip (readGen
  [0xe8e9d7cf8d86] 16 146
  [0x40017201200be7408e9b040812600e009d746c18102f003002f9d1b060406100a009d746c1810178005,
  0xe81706c0b8])))) (.fork (.fork (.tip (readGen [0xf8e82] 10 138
  [0x2bc04402f9d0202050be02f1d0178740bc3605e040004b808805d1d040407a00f00be74741810044007,
  0x7804e9b040414d00f00be36080822601e013a6c101])) (.tip (readGen [0x3a3af8d84] 12 141
  [0x1100be3a08082fef80c4740621d02f0d8178100029401c017ce811d3608100a602201746c101004c004]))) (.tip
  (readGen [0xe8e9d7cf8d86] 9 136
  [0x74f8e8302055006005d3e360c0814e024013a6c10102740480275d1b060408f00c009d746c1810228012,
  0x408800b004eba360c081ee01c017ce811d3608101ec024017ce8d8302077006005f3a360c0819c01801,
  0x6001487405c1d032010004c003802f9d023a6c102049dd01906c0c80474d820208d807005f3a0474d82,
  0x7405c1d02e010005edf0190740b8040015e00e00be7408082b60240174f8e83020a63a0340e81906c0c8])))) (.fork
  (.fork (.fork (.tip (readGen [0xf8e82] 6 132
  [0x7ce8e8302076007805d1d360c080fe01e01746c10100b5f01886c0c4040002c7c0621d031010000a8008,
  0x8805f1d360c0827201e017c74d8302096007005f3a3a0c0820001c01])) (.tip (readGen
  [0xf8e9d74e8d86] 13 142
  [0x275d1b06040b13a0621b0310100017403e02f8d820201c007805f1d360c0803e022017c6c1010074009,
  0x24017c74d83020c0007c05f3a040412a00f80be36080822c022017c6c10102e003c]))) (.tip (readGen
  [0x3e74e8e84] 12 141
  [0xf80ba3a080810e023017474d8302029808405f3a040403a01080ba36080806c021017ce81010068006,
  0x7c05d1d04040b3]))) (.fork (.fork (.tip (readGen [0xf8e82] 3 128
  [0x3a09f1b040807900f00ba3a6c18101bc04402e8d8202035808805f3a0474d82040111b02f00800040006,
  0x1f0178740c404000e300f00ba])) (.tip (readGen [0xe8e9d7cf8d86] 16 146
  [0x3608081ae028017ce8d8302030808804eba360c080bc022013a6c101017003c02f9d023a6c1020104006,
  0x1f0178740bc040019100f00ba]))) (.tip (readGen [0x3e3ae8d84] 6 133
  [0x7804e9b0404145011009d36080825c01e017ce81010418003]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [] 10 137
  [0x6040af3a0621b02f013e36080815601e0174f8e8302048808805f1d04040707c0621b03101000060007,
  0x8804eba7c6c201054404402e8e827c6c10205000440275f1b])) (.tip (readGen [0x3e3ae8d84] 9 137
  [0x3a6c10104c1d01706c0b8040011b00e00ba36080811e01c01746c101012403002f8e82746c102005c008,
  0x380274d82020bd806004e9b040415e00e00be74080826a02801]))) (.tip (readGen [0x3e3a74d84] 14
  143 [0xa0080016a01e017c6c101026ce81c06c0e0040005401200ba3a09f1b040804e01100ba7c6c18100f4009,
  0xe00ba3a6c18106400380274d82020bd007805d1d360c082e00240174f8d830205b1d0340d81]))) (.fork (.fork
  (.tip (readGen [0x3a7cf8e84] 15 145
  [0x4a022017c74101036804202f8e820206b007005f1d040406000f80be3608080b601f017ce81010168006,
  0x1080be3608082])) (.tip (readGen [0x75d3a7cf8d86] 12 140
  [0xf00be7408e9b040811201100be7408e9b04080b301100be7408e9b040808700f80be3a6c1810068009,
  0x7808002fee80bc3606202000bc007c05d3e3a0c082dc740c436062027c7410105280440275f1b060411d,
  0x1d02f0d81]))) (.tip (readGen [0xe8e82] 15 144
  [0x6d3e02f1d018808001ac01c0174f8e8302060be0380e81906c0c8060006000f00be3a6c1810100008,
  0x1c0174f8d83020b6007805f1d360c0824a01e01747413e36081021ce80c83606402])))) (.fork (.fork (.fork
  (.tip (readGen [0xf8e82] 15 144
  [0x2d007805f3a360c080ae740c836064020002b3e0310e8178080007ee80c43a06e1b036018000f8012,
  0xb8024017ce8e830206d3a02e0d81900800182028017ce8e8302030009005f3a360c080b6740d83606c02,
  0x7474d83020b4806005f1d360c082cee80bc3a05e020009000a005f1d360c0821c02401747413e3608101,
  0x24017ce811d36081031801c017ce811d360810316024017474d83020c2807005d1d360c082d802801])) (.tip
  (readGen [0xf8d82] 7 134
  [0xf00be3a080827402401747410104b40380275f1b06040f300f00ba3a08081da024013a6c10100ac006,
  0x3e0340e81906c0b8060013b]))) (.tip (readGen [0x3e3a74d84] 17 147
  [0x2e9f1b06040be3605c010005e808805f1b04040bb00e00ba3a09f1b0408062011009d7c6c1810084007,
  0x9004e9b040419201100ba3a6c181043003c]))) (.fork (.fork (.tip (readGen [0xf9d3a3a74d86] 4
  130 [0xf00ba3608081f6022017474101039004402f8d82020701b02f0080002c004])) (.tip (readGen
  [0x1d7cf8d84] 14 143
  [0x360c081a4022017474d8302059008804e9b040409b01100ba3a6c181013803802f9d023a6c10200f400a,
  0x60419000e00be74741810620e81606c0b0040018101200be3a08082f4022017ce8e83020b8009005d1d,
  0x4802f9d1d]))) (.tip (readGen [0x75d3a7cf8d86] 13 142
  [0xf809d36080822c021013a6c10102680440275f1b060405d00f809d360808070022013a6c1010074008,
  0x7c05e1d02f0100060003e02f8e82020b5007c05f3a0404165]))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [] 1 127 [0x8805f1b040406d00f00be3a080801001e0174741010018003]))
  (.tip (readGen [0x3a3af8d84] 9 137
  [0x4e01c013a6c101044004402f8d8202077007805f1b04040ce00f00ba3a0808154022017c6c1010128009,
  0xf00be7408082f6e80bc3a05e02000bb008804e9b040413500e009d3608082]))) (.fork (.tip (readGen
  [0x3e3a74d84] 11 139
  [0x746c1010249f017ce80be040008601080be746c181014803c0275f1b060404b01080ba3a6c18100d400e,
  0x7c6c101044403e02e8e8202079007c05d3e360c081300210174f8d830204a3a0308d8184080012602101,
  0x1e017474d83020b0007c05f1d360c082a401e017474d83020a1807805f3a360c0826801f01])) (.tip
  (readGen [0xe8e9d7cf8d86] 16 146
  [0x3608081ae028017ce8d8302030809004eba360c080bc01e013a6c101017004402f9d023a6c1020104009,
  0x3e0311d0178080032201e017474101063404802f9d02020b6807805d1b04040dd00f00ba])))) (.fork (.fork
  (.tip (readGen [0x3a7cf8e84] 19 151 [0x1e017ce81010118001])) (.tip (readGen
  [0xe8e9d7cf8d86] 7 134
  [0x786c0bc040014600e00be746c181040c0380275d1b06040f300f00be7408081da022013a6c10100bc005,
  0x1f01]))) (.tip (readGen [0xf8e82] 15 144
  [0x202bba02d0e81486c0b0060005600e00be746c1810101f0188740bc040003f3a0681b034010000f8013,
  0xb46c0d002000c101400be7474181018004802f9d1b060405b740641d0360d81c00c000b401e017ce8d83,
  0x7ce8d8302092ba02f0e81780800240028017c74d8302087009005d1d04f8d820406e00b005f3a3a0c081,
  0x40c6007005f3a0474d82040c5809005d1d360c0830a02c017474d83020b480a005f1d360c082ce01c01,
  0x9005f3a0474d82])))) (.fork (.fork (.fork (.tip (readGen [0xf8d82] 6 132
  [0x4001397c0621d0320d81880c0025801e01747410103fc03c0275f1b060402a00f009d746c18100a0005,
  0x1f01786c0bc])) (.tip (readGen [0xf8e9d74e8d86] 16 146
  [0x786c0bc040012600f009d7c6c181036c04402f8d820205d008805d1b04040b900f00ba7c6c1810178006,
  0x24013a6c10105b5d01]))) (.tip (readGen [0x3e74e8e84] 11 139
  [0x7c6c10101ec0440275d1b060407601180ba3a6c181014803e02e9f1d060404b7405f1b03081000048010,
  0x60413401200ba3608081e2e80c43a0621b032018002a403e02f9d0202053008805d1d360c0814001f01,
  0x60415201180be746c181052404402f9d1b060414300f80ba36080828202101747410104d804402e8e9b,
  0x1f01746c101057403e0275d1b]))) (.fork (.fork (.tip (readGen [0xf8d82] 1 126
  [0x7c05e0100036807804e9b040406800f00ba3a08080cc01e017c741010030004])) (.tip (readGen
  [0x1d7cf8d84] 14 143
  [0x3608100aa018013af8d830202a007005d1d360c0809c024017ce811d36081007a01e013a6c10100e4011,
  0xf00ba3a6c18102c80440274d820204d807005d1d360c080be028017ce811d3608100b201c017ce811d,
  0x1100be747418105c004802f8e82020b31d0320d8190080021a028017474d8302069008804e9b04040c5,
  0x4802f9d1d06041903a0641b03201000629d0170740b80400181]))) (.tip (readGen [0x3a7cf8e84] 5 131
  [0x7c6c18103a403c02f8d8202073007805f3a040402900f00be36080804ef80bc3a05e1b02e01800098007,
  0x8805f3a0474d8204095807805f1d04040fe00f00ba]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0xf8d82] 9 136
  [0x88080015401e017474d8302052008805d1d0404081011009d3608080ee740c436062027c6c101005c00a,
  0x53004402f8e8202084007804ebe360c081ee022013ae8d830207b008805d1d04f8d82040671d02f0d81,
  0x7c05e1d02f0100])) (.tip (readGen [0xf8e82] 13 142
  [0x2e0d81700c0011001c017ce8d830202e807805d1d040404d00f00be74080807001e017c6c10100dc00e,
  0x4040d801100ba3a0808196e80b43a05e1b02e018002d004402f9d020204d008805f1b0404099740581d,
  0x24017474d83020bb808804e9b040416500c00ba3a6c181052c03c02f9d020208b009005d1d]))) (.tip
  (readGen [0xf8e9d74e8d86] 13 142 [0x7805f3a04040967c0621b02f01000140002]))) (.fork (.fork
  (.tip (readGen [0x3a7cf8e84] 15 145
  [0x1e013a6c101062c03e02f9d0202090009005f1d04040da00f80be3608080ae01e017ce81010158005])) (.tip
  (readGen [0x75d3a7cf8d86] 12 140
  [0x40407300f009d7c6c1810160e81786c0bc040001e01100be7408e9b040801c01100be3a6c181006800c,
  0x20ba007805f3a3a0c082c6022017ce8101055c04402f8e82020ab008805f3a0474d820405b808804e9b,
  0x740bc3605e02000bfba0310d817808002f001e0174f8e83]))) (.tip (readGen [0x3a3af8d84] 14 143
  [0x7c6c10103640440275d1b06040c000f00ba7c6c18102c803802e9f1b060405f00f00ba7c6c1810138009,
  0x1d0310d818808002d6e80bc3606202000b4008405f3a0474d8204092008805d3e3a0c0821a01e01])))) (.fork
  (.fork (.fork (.tip (readGen [0x3a3af8d84] 12 141
  [0x3a01e01746c101032804402f8d820201d008805f3a040403600f80be36080803402201746c101004c00b,
  0x20bf808805f1d040417801080be7408082dc022017474101058df01906c0c8040014a011009d3608082,
  0x4402f8e82])) (.tip (readGen [0xf8e9d74e8d86] 10 138
  [0x2e9f1b060409700f00be36080812201e0174f8d8302048007805d1b040408500d009d7c6c1810044012,
  0x7804e9b04040f0011009d36080815a022017474d8302055808804eba360c0815001e017c6c1010284044,
  0x64024013a6c10104c4e81886c0c4040012801100ba36080822601a013a6c101042c0380274d820207c00,
  0x22017ce811d3608102c2024017c74d83020a8ba02f0d817808002]))) (.tip (readGen [0x3e3a74d84] 15
  145 [0x300274d82020b3807c05f1b040412001100ba3a08081a601f01746c101015c004]))) (.fork (.fork
  (.tip (readGen [0x3e3a74d84] 12 141
  [0x3e02e8d8202091007c05f1b04040b700f80ba3a080816001f017c6c1010070004])) (.tip (readGen
  [0x3a3af8d84] 9 137
  [0x40412700f00be7408e9b040811b011009d3608081ec01e01746c101029c04402e8e827c6c102005c008,
  0xf80bc740621d0310d818810002ec022017c74101054003c02f9d0202098009004e9b]))) (.tip (readGen
  [0x3a7cf8e84] 9 137
  [0x1100be36080824e022017ce810103dc03c02f8d820207b008805f3a040408f01200be7474181005c006,
  0x7804e9b0404150])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x75d3a7cf8d86] 3
  128 [0x2e9f1d060406f7c05e3a02f0e81780c00044f80c43a0621b0310180003c04402f8e82746c1020028007,
  0x8805f1d04040fa00f009d7c6c181039c03c02f9d023a6c102038c044])) (.tip (readGen [0x1d7cf8d84]
  15 145 [0x3c02e8e82020b4807805f1d040410e00f009d3608080b401e013a6c10100f8004]))) (.fork (.tip
  (readGen [0xf8e9d74e8d86] 12 140
  [0x746c181013004c0275f1b060403a01100be3a6c181007803c0275f1b060401a012009d746c181004c015,
  0x1c0220174f8d83020439d0310d818808000b0740c836064027ce8101014ce81886c0c4040004f00f009d,
  0x3a05e1b02f01000488e81886c0c4040011d01100be3a6c18103e4e81706c0b8040009501100be7408081,
  0x1100be7408e9b040816e01200ba3a6c181058df01b0e80bc3606e033a6c1010529f01786c0c40400129,
  0x1100be3a6c18105fc04402f8e9b060417800f00be7408e9b0408174])) (.tip (readGen [0x1d7cf8d84] 17
  147 [0x36081018601e013a6c10102ec03c02e8e9b060406301200be7408e9b040804301300be3a6c1810084007,
  0x3802f8e82020c93a02f0e8188080031e01c017ce811d])))) (.fork (.fork (.tip (readGen
  [0x3e74e8e84] 14 143
  [0xa8018017474d8302028be02e1d0178740b4360680400027009005f3a3a0c0807a01e01747410100e4010,
  0x36081016ae80c83a05c1b034018002c804802e8e820204d807005f3a3a0c080aa01001747413e3608100,
  0x60403802f9d1b060417000f00ba3a6c1810491d0190740c804000d201100ba3a080818a01c01747413e,
  0x800be746c18106400380275d1b060418a012009d746c181])) (.tip (readGen [0x1d7cf8d84] 11 139
  [0x275d1b0604134010809d36080822202201747410103c403c02e8e9b06040a901100be3a6c181012c008,
  0x21017ce81010564e81846c0c2040015201080be7474181050c044]))) (.tip (readGen [0x3e74e8e84] 8
  135 [0x3605e0200051007805d1d040408901200ba7c74181012004402e8e9b060403000d00ba7c74181005800b,
  0x7ce8d8302097808405d1d360c08232022017ce8e830207a807c05d1b04040c901100be360808146740c4,
  0x9804eba360c0827802201])))) (.fork (.fork (.fork (.tip (readGen [0x3e3ae8d84] 7 133
  [0x7408e9b04080ed00f00be7408e9b04080c87c05e3a02f010000bdf0178e80c43a0621b031020000b800b,
  0x4001187405e1b02f013e74080820e018013af9d1b08041037c0681d0340d81a00dd1b04040f301100be,
  0x1d01786c0bc0474d82020a3007005d3e3a6c20104ec04802f9d023a6c10204b5d0188740c4])) (.tip
  (readGen [0x3a3af8d84] 8 135
  [0x7ce8101056804402f8e82020a73e02e1d01786c0bc060012f00f00ba360808146022013a6c1010270005,
  0x2201]))) (.tip (readGen [0x3a3af8d84] 11 139
  [0x60407501100be7408e9b04080523a05e1b02f010000d4e81786c0bc040003300f80ba7c6c1810048016,
  0x60409300f809d360808124021013ae8d8302043008405d1b040407b01080ba7c7418101d803c0275d1b,
  0x3a0621b032018002b804402e9f1d06040ac00f00be7408e9b04080a000f809d7c6c181026003e0275d1b,
  0xa6e80c63a05e1b02f81800524e817c6c0be040014300e00be7408e9b040813400f00be7408081e2f80bc,
  0x1080be3a08082fc01f017c74101056403e02f8e82020aa9d0310d818808002]))) (.fork (.fork (.tip
  (readGen [0xf8d82] 2 128 [0x8804e9b04040e201100ba3a08080dc01e017c741010038003])) (.tip
  (readGen [0x3a3af8d84] 17 147 [0x7805d1d040419201100ba7c6c1810188002]))) (.tip
  (readGen [0x3a3af8d84] 8 135
  [0x4001477c05c1b02e010004bc0380275f1b06040f500e00ba7c6c181028803c02f9d023a6c10200c0005,
  0x1d0190740b8]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x3a7cf8e84] 14 143
  [0xf00ba7c7418102c803c02e9f1d060404e740621d031010000f4003])) (.tip (readGen [0xf8e9d74e8d86]
  13 142 [0x8404eba360c0816201f017c6c101026803e02e8d820204cbe0310d818808000ba021017c6c101007400a,
  0x2f8e9b060418000f809d3608082de01e017474d83020b2007804ebe360c081a20210174f8d830205a00, 0x48])))
  (.tip (readGen [0x3e3ae8d84] 10 137
  [0x2e022013ae8d830203d007805f3a0474d8204018809005f1d04e8d820400c007004ebe746c2010044018,
  0x12009d746c1810295f01886c0bc040009f7c0623a02f0e81786c0bc080009e3a0621b031013a3608081,
  0x4080f000d009d746c18103bc04802f9d023a6c10202b404402e9f1d36100815602a013ae9f1b08040a8,
  0x2099009805f3a0474d8204098ba02f0e817809f3a040412801100be7408e9b040810b00e00be7408e9b,
  0x3608102b8026017ce8e9b080415100f00be7408e9b04081403a05e1b02f010004cce81706c0b804f9d02,
  0x24017474d83020be3a0330d819808e9b04041617405a1b02d011d3608082be01e017ce811d]))) (.fork (.fork
  (.tip (readGen [0xf8e9d74e8d86] 14 144
  [0x1c013a6c101064003c02f8d820205b007805d1b04040b500f00be3608080aa01c01746c1010150005])) (.tip
  (readGen [0xe8e9d7cf8d86] 12 140
  [0x1100be746c18100e9d0188740b03605a030001b3a02f0e81686c0b8060003401100be746c1810068014,
  0x21c04202e8d820203e809005f3a0474d820402c3a0360d81b008e9b040405300f00be7408e9b040804f,
  0x88740c4040014401200be7408e9b040811d011809d746c181045403c0275d1b06040b700f009d746c181,
  0x746c0ba040016e01100ba7c74181058c03c02e8e82020ab807805f3a04041563a05e1b02f01000551d01,
  0x3c02f9d1d0604178740621d031010005d0e81]))) (.tip (readGen [0x3e74e8e84] 17 147
  [0x31be02e0e81706c0d0060006201200be7474181010c03c02e8e9b060404201100ba7c741810084008,
  0x740621b02f0100037c03c02f9d1d06040c301100ba3a0808176e80c83605c02])))) (.fork (.fork (.fork (.tip
  (readGen [0x3a7cf8e84] 15 145 [0xe00be3a08081b401e017ce810100f8002])) (.tip
  (readGen [0x3a3af8d84] 5 131
  [0x78e80c43a0621b031020004f804402f9d023a6c10203a40380275d1b060403c00e009d7c6c1810098005,
  0x1f0188e80bc3a0621b031020004fdf01]))) (.tip (readGen [0x3e3a74d84] 18 149
  [0x380274d82020c9807805f1b04040bf01200ba3a09f1b040806401100ba7c6c1810114004]))) (.fork (.fork
  (.tip (readGen [0x3e74e8e84] 13 141
  [0x80405d740621b02f0100013404802f9d1d060403801200ba3a09f1b0408037740621d0310100006c015,
  0x747413e360810132018017474d830204b1d0360d819009d1d040408801100ba3a08080e8028017ce8e9b,
  0x7405e1b0310100032c03c02e8e827c6c1020310e81a06c0c804e8e820205a007005f3a3a0c0813401c01,
  0x360c08254022017ce8e830208b3a02e0e817008001b0024017ce8d830206aba02e0e817009f3a04040d1,
  0x3c02f9d1b060417300e009d746c1810594e81906c0c804e8d82020a5808805d1d])) (.tip (readGen
  [0xf8d82] 12 140
  [0x13003802e8e827c6c10200e804a0275f1b060401c00c80ba3a09f1b040801a00d00ba3a6c181004c01a,
  0x7805d1d360c0816001a013ae8d830202c005804ebe746c201014c03c0275d1b060404f01300ba3a6c181,
  0x3a0c081f201e01747413e3608101d401c017474d8302065009004ebe360c0816e01f013af8d830205980,
  0x2094809004eba360c0824401a013ae8d830208e807804ebe360c0822a022013af8d8302089007805d3e,
  0x886c0c404001623a0561b02b013a3a080829401e017ce8e83020a2007c04ebe360c0826e022013ae8d83,
  0x220174f8e83020bf808805d3e3a0c082f0e80bc3a05e1b02e0180058df01]))) (.tip (readGen
  [0xe8e9d7cf8d86] 6 132
  [0x746c181040003c02f9d020207fba02f0d817808000fe01e013a6c10100b403c02f9d023a6c10200a000a,
  0x7ce811d360810270e80c43a0621b032018004b804402e9f1d060412c00f00be7408e9b040810600e00be,
  0x7405e1d02f0d81700c0028a02201])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x3a7cf8e84] 2 127
  [0x1100be3608080d4022017ce810101a40440274d82020069b0310080001c004])) (.tip (readGen
  [0xe8e82] 8 136
  [0x1e017c6c10105d403c02f8d82020a3809005f1b040412f01100be3a08081ea022017ce81010288005]))) (.fork
  (.tip (readGen [0x3e74e8e84] 10 137
  [0x4040827405e1b02f010001e804402e8e8202038007005d3e3a0c08030e80bc3605e027ce81010044017,
  0x906c0c804e8e820204b808805f3a3a0c08122740bc3605e027474101024004402f8d8202042007805d1b,
  0x746c181042dd01886c0c404000ef00f00be746c18102b5d01786c0bc04000a501100ba3a6c181027ce81,
  0x1100be3ae8d84020a1008805d1d360c08266022017ce8e9b080412800f00ba3a09f1b040811300f00be,
  0xf8f80c43a05e02746c1010585f01886c0cc04e8d82020af807804ebe746c20105440440275d1b060414d,
  0x7804eba360c082])) (.tip (readGen [0xe8e9d7cf8d86] 15 144
  [0x60405a01200be7408e9b0408057012009d746c18101580440275d1b060403f00e009d746c18100f800f,
  0x1200be7408e9b0408125012009d746c181048003f02f9d1b06050da00c00be746c18103300300275d1b,
  0x70080030a740d036068027ce810105c5d01906c0c8040016c3a05c1b02e010005a407002e9f1d0604167,
  0x1d0188740c83605e03000c49d02e0d81])))) (.fork (.fork (.tip (readGen [0x3a7cf8e84] 18 149
  [0x3e02f0d8188080008a022017ce81010110002])) (.tip (readGen [0x3a3af8d84] 12 141
  [0xdc01e01746c101032803c0274d820204a808804e9b040404f00e80be36080803401e01746c101004c007,
  0x8805f1d040417801080be7408082]))) (.tip (readGen [0x3a7cf8e84] 18 149
  [0x4402e9f1d0604064740621d03101000114002])))) (.fork (.fork (.fork (.tip (readGen
  [0x1d7cf8d84] 5 131
  [0x747410103f403c0275d1b06040e900f809d360808052021017ce811d36081004c01f017c741010094006,
  0x3a02f8e8184080025602101])) (.tip (readGen [0x3e3ae8d84] 14 143
  [0x7c6c18103000480275d1b06040b2012009d746c181017c05002f9d1b0604059012009d746c1810138009,
  0x1200be7408e9b040816b01200be7408e9b04081687c0621d02f0100049003802e8e9b060410d01200ba]))) (.tip
  (readGen [0xf9d3a3a74d86] 9 136
  [0x88740c4360620400052007805d1d04f8d8204045009005d1d04f8d8204024809004eba7c6c201005c011,
  0x207b008805d3e360c081dc01c0174f8d8302067008804eba360c08154f80bc360620200053be02f1d01,
  0x8805d1d360c0826a022017ce8d8302098007805d1d360c0822001e01747413e3608101ee01e017474d83,
  0x4402f9d1b060415e00f00ba3608082b601e017c7413a36081029e022013ae8d83020a600]))) (.fork (.fork (.tip
  (readGen [0x3e74e8e84] 18 149 [0x1f0188740c4040006401100be74741810114002])) (.tip
  (readGen [0xf8d82] 13 142
  [0x7c6c18102d004402e8e9b06040b100e009d7c6c181022003c0275d1b060405d00f009d746c181014000a,
  0x60003c02f9d1d06041777c05e1b02f0100059003c02f9d1d060414b00f00ba3a09f1b04080d100f809d,
  0x1100ba7c74181]))) (.tip (readGen [0xf8e82] 4 130
  [0x1100be3608081c801e017474101038004202e8d82020363e0308d81840800076022013a6c101008c006,
  0x8405f3a04040e5]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0xf9d3a3a74d86] 13 142
  [0x52c04202e8e827c6c10202d1f0188740bc04000b101100ba3a09f1b040808801100ba3a6c1810174005,
  0x1100be746c181])) (.tip (readGen [0x3e3a74d84] 11 139
  [0x747410101edf0188e80c4040007500f80be746c181014804402e8e9b060403501100ba3a6c18100cc00d,
  0x3a6c18102b804202e9f1b0604098740611b0308100024c04202e8d82020493a02f8e817c080010c01f01,
  0x7805d1d360c082a6021017474d83020a1807c05f1b040411400f00ba]))) (.fork (.tip (readGen
  [0x3e3a74d84] 12 141
  [0x3a01f017c6c10102cc03c02e8d820204a808805d1b040404f00f80be36080803801e017474101004c008,
  0x1e013a6c101058c03c02e8e9b060414a00f00ba3608082])) (.tip (readGen [0xf8d82] 19 150
  [0x11009d7c6c1810118001])))) (.fork (.fork (.tip (readGen [0x3e3ae8d84] 13 143
  [0x440274d82020a5808405d1b04040b401100ba360808110022017ce81010174004])) (.tip (readGen
  [0x3a3af8d84] 12 141
  [0x1100be7408082a8f80c83606402000a5007804e9b040409501100be36080807402201746c101004c007,
  0x4402f8e82020bf808805d1d0404163]))) (.tip (readGen [0xf9d3a3a74d86] 16 146
  [0x2e8e9b06041267c0623a02f0e81786c0bc08000de01100ba3a09f1b04080bc01200ba7c6c1810184005,
  0x4402f8e82746c1020638038])))) (.fork (.fork (.fork (.tip (readGen [0x3a3af8d84] 12 141
  [0x2f9d023a6c102014c03c02e8d8202026008805f3a040403401100be3a080803c022017c6c101006800d,
  0x7c05c1d0320100052803c0274d8202091008805f1d04040f901200ba360808194022013a6c1010160048,
  0x1e017c7410105fc03c02f8e82020bc007805f3a0404174])) (.tip (readGen [0x3e3ae8d84] 11 139
  [0x1d9f0184740be040005201100be3a09d1b040804b01080be7408e9b040803500f809d746c181004800d,
  0x4081437c05e3a0310e81886c0c4080013400e009d746c18102a403e02f9d1b060409801100ba3a6c181,
  0x3a6c102058004202f9d023a6c102054c04402e8e9b060415201080be7408e9b040814900f80be7408e9b,
  0x3a02f9d02]))) (.tip (readGen [0xf8e82] 13 142
  [0x7c6c10202c404802e8d820204b3a02e0e81906c0d0060008800f00be74080803a022017474101006c00a,
  0x9005f1d360c082c8024017474d83020a5809005f3a3a0c081a2f80bc7405e1b032018002d003c02e8e82,
  0x6005f3a0474d82040c000]))) (.fork (.fork (.tip (readGen [0x3a7cf8e84] 13 141
  [0x7405e1d02f0d81700df1b040405d3a05f1b030810000e0d817004e9b040401f7c0611d0308100007400f,
  0x2f9d1b06040c43a0621b031010002e004602f8eba361008162f80c23a061020004d007c05f3a0404074,
  0x1080be7408e9b040816500f00be7474d84020b23e0308d8184080022c740cc36062027c741010344042,
  0x1080be3a6c18105cc04202f8e9b060416a])) (.tip (readGen [0x3a3af8d84] 14 143
  [0x7c6c181017c0500275f1b060405900c009d7c6c18101540200275d1b060405400e00ba7c6c1810138015,
  0x4040d900e009d746c18103000300275f1b06040b600c009d746c18102d403802e9f1b06040b200c00ba,
  0xb4009005d1d040416601100be7408e9b040812400f009d36080822e0240174f8e8302086807005f1b,
  0xc4009005f1d04041877405c1d02e0100061004802e8e82020bd1d0320d819008002e0e80b83606402,
  0x3e02c0e81600800320f80b83a05c02]))) (.tip (readGen [0xf8e82] 8 136
  [0x22013a6c10104f004402f9d020207a808805f1b04040f401100ba3a080814402101746c10100c0005])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0xf9d3a3a74d86] 5 132
  [0x7805d1b040413e01100be3608081c202201747410100f0003])) (.tip (readGen [0x3a3af8d84] 11 139
  [0x84080028601e013af8d830204c008404e9b040409201180ba3a09f1b040804b01080ba7c6c1810048008,
  0x4202f8e82020ac9d02f8d817c08002a6f80be3605f02000a4ba0308e81]))) (.fork (.tip (readGen
  [0x3e3a74d84] 11 139
  [0x400075012009d7c6c181012c03c02e8e9b060403500f80ba3a6c18100cc03e02e8e827c6c1020048014,
  0x261d017c740be3605e0300049807805d1b040409201080ba36080811a02101747410101edf0178e80bc,
  0x47003e02f8d8202088807c05d1d04040f201100ba3a6c18102b803e02f9d1b06040a000f80ba7c6c181,
  0x20be808805d1d360c082a601e017474d83020a1808405f1b040413600f80ba36080824202101746c101,
  0x420274d82])) (.tip (readGen [0x75d3a7cf8d86] 16 146
  [0x37803002f8e9b06040db00f00be7408e9b04080bc00a00be3a6c181018403002f9d023a6c1020178007,
  0x7c05e3a0310e81786c0bc080018e012009d7c6c181049804402f8e82746c102])))) (.fork (.fork (.tip
  (readGen [] 12 141 [0xf80be3a08080380210174741010068002])) (.tip (readGen
  [0xe8e9d7cf8d86] 14 144 [0x9005f3a040419001100ba3a080830201e01746c10102c8003]))) (.tip
  (readGen [0x3e74e8e84] 14 143
  [0x1200be7474181015403802e8e9b06040517c05c3a02f0e81706c0cc080004e01200be747418100f400a,
  0x7004eba360c0831401e017ce8d83020b8009005f3a3a0c0816ce80c4360620200059008805d1d040409b,
  0x1c017ce8d83020c800])))) (.fork (.fork (.fork (.tip (readGen [0x3e3a74d84] 8 135
  [0x8805d1d04040a300f00ba360808138022017c6c10102240440275f1b060404800d009d7c6c1810058008,
  0x1100be3a6c18104f003c02e8e9b060412f36064010007a00])) (.tip (readGen [0x1d7cf8d84] 6 133
  [0x8805d1d040412e01100be3a0808258022013a6c10100b0003]))) (.tip (readGen [0xf8d82] 11 140
  [0x4402e8e8202057007805f1d04040ac00f009d3608080ea022017c6c101012c004]))) (.fork (.fork (.tip
  (readGen [0x3e3ae8d84] 4 129
  [0xd8740be3605f02746c10100ec03c02f9d1d36100804801e017474d8302011807804eba7c6c201002c00b,
  0x3ece818804001d0021017ce8d8302072808805d3e360c081c8022013ae8d83020703e0308e817c08000,
  0x3c02f9d023a6c10203f003c02f9d023a6c102])) (.tip (readGen [0x3a3af8d84] 15 145
  [0x1e017ce810105b003c02e8e8202087009005f1b040406000f009d3608080b601e013a6c1010100005]))) (.tip
  (readGen [0x3e74e8e84] 14 143
  [0x4f8d820402a007005d1d360c080a2f80b83a05c0200027009005f3a3a0c0807a01c01747410100e4014,
  0x2d804802e8e827c6c10202d5d0178740bc04000b201200ba3a0808136f80b83a05c020002f806005d1d,
  0x4900380275d1b060410d01200be3608081a8e80e03a0680200069008805d1d04040c501400be7474181,
  0x20028013ae8d83020c5007805d1b040418300a009d746c181060403802f9d1b060416800f00ba3a6c181,
  0x8205f3a360c0a3]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x3e74e8e84] 14 143
  [0x4080b53a0621b02f010002c804802e8e827c6c1020151f0188740c4040004e00f00be747418100f4006,
  0x4802f9d1b060419001100ba3a09f1b])) (.tip (readGen [0x3e3ae8d84] 10 139
  [0x440274d82020b0807004e9b040415f00f00be74080825002201746c101025c004]))) (.tip (readGen
  [0xf8e82] 15 144
  [0x20b3ba0310d81880800240022017ce8d830202bba02e0e81906c0d006000567405a1b031010000f8007,
  0x1100ba3a6c181062404802f9d1d3610082e2018017c74d83]))) (.fork (.fork (.tip (readGen
  [0xf8e9d74e8d86] 16 146
  [0x8804ebe360c081b6022017c6c10102e804402e8d820205c808805f3a040405c7c05e1b03101000104007,
  0x12009d3608082dae80bc3605e020009300])) (.tip (readGen [0x3a3af8d84] 10 137
  [0x215f0178e80c43a05e1b02f020000c403c02e8e827c6c1020061d0170740cc3606a037c6c101004401e,
  0x8804ebe360c0812201c013ae9f1b080409000e009d7c6c18102300380275d1b060408b011009d746c181,
  0x2a003c0275f1b06040a101100be7408e9b040809f01100be7408e9b040809e014009d74f8d840204b80,
  0x6040ef00f00ba7c7418102bdf0178740c43606403000569b03200ba3a0808156740d43606a02746c101,
  0x2e019d360808250e80b83a05e1b0310180042dd01886c0c404000f8740661b02f010003c004402e9f1b,
  0x2f0e81786c0bc08001407c05c3a0340d81700ce9b0404132740621d0340d81a80c00262f80b47405e1b,
  0x786c0bc080015c3a0621b031013e3a08082a20220174f8e83020a69d02f0d817809d1d04041427c0623a,
  0x3a0310e81886c0c806f9d02020b0ba0310d818809f3a040415f7c0623a02f0e81]))) (.tip (readGen
  [0xe8e82] 17 148 [0xf00be7408080c60220174741010084002])))) (.fork (.fork (.fork (.tip
  (readGen [0xf8e82] 5 132
  [0x1e013a6c10104ac04402e8d8202074808805d1d04040e100f00be36080807801e017ce81010098005])) (.tip
  (readGen [0xf8d82] 8 136 [0x8805f1d040413c00f00ba3a080825e022013a6c10103d0003]))) (.tip
  (readGen [0xf8e82] 18 148 [0x1d01886c0bc04000bf740641b02e01000110002]))) (.fork (.fork
  (.tip (readGen [0xf9d3a3a74d86] 12 140
  [0x3605e0400026008805d3e360c0807401e01747413e3608100380220174f8d830200d1d0320080004c011,
  0x786c0c404000b001200ba3a6c181016004c02f9d1d3610080a6022017474d8302027be0311d0178740bc,
  0x7c6c102045404402f8e82746c10203e5f0178e80c43a0621b0310200032803c02e8e827c6c10202ddf01,
  0x746c10205fdf0178740c83606203746c101052803c02e8e9b060412201100ba3a6c181047404202e8e82,
  0x3c02f8e82])) (.tip (readGen [0xe8e9d7cf8d86] 10 138
  [0x274d820204f808804eba360c0812e01e013ae8d8302048007805d1b040407a01100be746c1810044010,
  0x1100be7408081e002201746c10103bc03c02e8e8202057807805f3a04040ad00f00ba7c7418102ac048,
  0x906c0c8080015f00f00ba7c7418105080480274d8202099808805f3a0474d8204094007805f3a040410b,
  0x7c05e3a02f0e81706c0b808001617c0643a02e0e81]))) (.tip (readGen [0x3a3af8d84] 5 131
  [0x3a031008004f803e02f8d820207f008404e9b04040e600f80be7408080fc0210174741010094005]))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x3a7cf8e84] 3 129
  [0x4402f8d8202073808804e9b040402201100be74080802001e013a6c101003c004])) (.tip (readGen
  [0xf8e9d74e8d86] 8 136 [0x480274d82020ba80a004e9b040414700e009d36080825e022017ce81010468004])))
  (.fork (.tip (readGen [0xf8e82] 13 142
  [0x5a008805d1d04f8d8204058807805d1b04040967c05e3a0320d81780c0011001e017474101006c009,
  0x7408e9b040818000f00be3a6c181059004402e8e9b060414b00f00be74741810345d0188740c23605f03,
  0x1100be])) (.tip (readGen [0x75d3a7cf8d86] 15 144
  [0x604060011009d7c6c181016c0420275f1b060405700f009d7c6c181010004202f9d023a6c10200fc00e,
  0x2f8e9b06040d600f00be3a09d1b04080d300e00be3a6c181033003c02f9d023a6c102030406002f8e9b,
  0x3101000630d8170040031601e0174f8e83020c29d0320d819009f1d040417100f009d7c6c181049403c,
  0x7405e1b])))) (.fork (.fork (.tip (readGen [0xf8e82] 9 136
  [0x88080011401e017474101020c04402f8d820203bba02f0d81780800092740c436062027c74101005c00e,
  0x4041083a05e1b02f010003dc04802f9d1d06040ce00f00ba36080813a740c4360620200047ba0310d81,
  0x3c02e8e9b060415e01100be7408e9b040815000e00be3a6c181053003c02f9d020208f008804e9b])) (.tip
  (readGen [0x3a3af8d84] 9 137
  [0x1d0178740bc040017600f00be74080829001e013a6c101049c03c02e8e827c6c102005c004]))) (.tip
  (readGen [] 17 147
  [0x7474181037c04802e9f1d06040c300f00ba7c7418102f803802f9d1d06040637c0621b02d01000084005,
  0xf00be])))) (.fork (.fork (.fork (.tip (readGen [0xf8e9d74e8d86] 6 132
  [0x275f1b06040ec00f00be7408e9b040807f00e00ba7c6c18100b1f0188e80bc3a05e1b02f020000a000a,
  0x70022017474d83020963e0321d0188740c4360640400083006004ebe360c0820001c013a6c10103fc038,
  0x1100be7408e9b04081457c0641d0330d81a80c002])) (.tip (readGen [0xf8e9d74e8d86] 10 138
  [0x2f9d023a6c102057c03c02e8e9b06041427c0623a02f0e81786c0bc08001327405e1d02f010004a0004, 0x3c])))
  (.tip (readGen [0xf9d3a3a74d86] 10 138
  [0x2f0e81786c0bc08000a801100ba3a09f1b040809701100ba3a09f1b040809001100ba7c6c1810044008,
  0x1e017ce8d83020b0807805f3a360c082be022013ae8d83020a1007805d1b04041317c0623a]))) (.fork (.fork
  (.tip (readGen [0xe8e9d7cf8d86] 3 128
  [0x22017ce810103e803c0275d1b06040e33a0620100037807804e9b040406b00f00be74741810088005])) (.tip
  (readGen [0xf8d82] 16 146
  [0xf00ba3a09f1b04080db00f00ba3a09f1b040806100f009d7c6c1810178003]))) (.tip (readGen
  [0xf8e9d74e8d86] 4 130
  [0x274d820209e808805f3a04040e801100ba7c6c18100ec04802f8e9b060402400e009d746c181002c005, 0x3c])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [] 10 139
  [0x8805f1b040414201100be3a080812e0220174741010044003])) (.tip (readGen [0xf8e9d74e8d86] 15
  144 [0x20301d0320d819008000b6e80bc3a0641b0310180015df0170e80b8040004001100ba7c6c18100fc00c,
  0xd8010017474d83020b3809004eba360c081b8018013af8d8302066009005d3e360c08182028013af8d83,
  0x24017c74d83020c61b038009d3608082e2024017ce811d3608102]))) (.tip (readGen [0xf8e82] 11 140
  [0x3e02f9d020204c008405f1b0404086010809d3608080ec0210174741010048004]))) (.fork (.fork (.tip
  (readGen [0xf8e9d74e8d86] 16 146
  [0x746c18103780600275f1b06040db01200ba7c6c18102f00700275f1b060406101200ba7c6c1810178008,
  0x5002f8e9b060418e00e00be7408e9b04081727c05c3a02e0e81606c0b0080012600c009d])) (.tip (readGen
  [0x1d7cf8d84] 13 141
  [0x3af9d1b08040507405e1d02e0d81780df3a040401f01200be7408e9b040801d01200ba3a6c181006c014,
  0x2058807c05f3a0474d820404d1b032009d360808110021013a6c10101d00380275f3a3610080ba01e01,
  0x40414b01100be7474d8402068808805f3a0474d820405c3a0308d818c08e9b04040b401100ba3af8d84,
  0x7ce8e83020b9808805f3a3a0c082def80be3a05e1b02f8180059403e02f8e82020ac1d0310d818809d1d,
  0x21017ce8e83020c13a0310e81906c0c406f9d02020c01d02f8d817c08002f202101]))) (.tip (readGen
  [0x3e74e8e84] 17 147
  [0x7474181030ce81906c0c804000637c0641d0320100018803802f9d1d060404300a00ba7c741810084005,
  0x1400be])))) (.fork (.fork (.fork (.tip (readGen [0x3e3a74d84] 14 143
  [0x16403002e9f1b06040557c0583a02c0e81c00c000a802201747413e36081009c01e017c6c10100e4010,
  0x70080018001c0174f8d830205b3a02e0e81a06c0c806000b500e00ba3a09f1b040805f01400ba7c6c181,
  0x20bd009004e9b040416601200be3a6c181043404802e8e827c6c102034804402f8d8202062be0320e81,
  0x4802f8e9b060418a01200ba3a6c18106200380274d82])) (.tip (readGen [0xf8e82] 13 142
  [0x1200be746c181017403c02e8e8202026808805f3a040403801100be36080806e026017474101006c012,
  0x78740bc36068030005a007805f3a040409a00f00be36080813202401746c1010259d01706c0d80400088,
  0x9005d1d360c0829602201747410103ac03802f9d1d06040d101100ba3a080819601e017c6c1010311d01,
  0xf009d36080830c01e013a6c10105e40380274d82020b280]))) (.tip (readGen [0xf8e82] 13 142
  [0x4040d800f00ba3a09f1b04080cf00f00be74080817002201747413e360810162022017474101006c006,
  0x3e02e8d8202091808805d1d]))) (.fork (.fork (.tip (readGen [0x3e3a74d84] 10 137
  [0x7474101021003c02f8d8202038007805d1d360c0806201c013af8d830200c008805d1d7c6c201004401a,
  0x320e81886c0cc06f8d820204b809005d3e360c0812201e0174f8d83020463a02f0d8178080011602201,
  0x5ae80c436062023a6c10102ace81a06c0d004e8e8202054008805f3a360c0813e022017ce8d830204f3a,
  0x2f0d81880800226022017474d830207c007805d1d360c081e001e017c74d8302057808805d1d360c081,
  0x500e81786c0bc04e8d8202099009005d1d360c08262f80bc3605e02746c10104a004402e8d820208f9d,
  0x22017ce8e9b080416100f00ba3a6c181057004402f8e9b060414d00e00ba3a6c181])) (.tip (readGen
  [0xe8e9d7cf8d86] 14 144 [0xf009d3608080a202201746c1010138002]))) (.tip (readGen [0xf8e82]
  10 138 [0x786c0b8060009700f00be740808122e80bc3605e0200048007805f1b040408501100be7474181004400c,
  0x3a6c102054403c0274d82020a6808805d1b040413301100be746c18104a004402e8e8202077be0311d01,
  0x3c02e8e9b060416101100ba3a6c181057c04402f9d02])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x75d3a7cf8d86] 4 130
  [0x207e007c04e9b04040e501080be7408e9b040803b7c0621d0310d81880c00048022017ce8101008c005,
  0x4402f8e82])) (.tip (readGen [0xf8e9d74e8d86] 9 136
  [0x746c181029003c02f9d020204e807805d3e360c0811e01a013af8d8302025006805d1d7c6c201005c013,
  0x4000f600e009d7c6c18103b80440275f1b06040ce01200ba3a6c18102a804c0275d1b06040a7012009d,
  0x1300be7408e9b04081307c05e1d0310100049df01786c0c4040011000f00ba7c6c18103dce81606c0b8,
  0x7ce811d3608102bc01e013a6c101056c04402f8e9b060415000e00be3a6c181053c04402e8e9b060414c, 0x1e01])))
  (.fork (.tip (readGen [0xf8e82] 10 138
  [0x706c0c8060009701100be740808122f80c43a05e0200048008805f1b040408500d00be7474181004400c,
  0x50804402f9d1b060413201100be746c18104a003c02e8e8202077807805d1d04f8d82040543e02e1d01,
  0x22017474d83020b0808804e9b040414d01100be3a6c181])) (.tip (readGen [0x1d7cf8d84] 18 149
  [0x3802f8e82020c9807804e9b04040bf00f00ba3a6c181019003802f9d023a6c1020114004])))) (.fork (.fork
  (.tip (readGen [0xf8e9d74e8d86] 13 142
  [0x360808132f80c4740621d0310d818810000baf80c47405e1d02f0d817810000a001f017c6c101007400c,
  0x360c082c801e013af8d8302068808405d3e360c0816801f013ae8d8302058807c05f1b040409a00f80ba,
  0x1200be3a6c181060003c02f9d023a6c10205dc03e0274d82020b7807805d1d])) (.tip (readGen
  [0x75d3a7cf8d86] 10 138
  [0x1100be3a080815a024013a6c10102840440274d8202046008805f1d040403101100be3a6c1810044009,
  0x7805f3a040417c7c05e1d02f0d81700c002a2022017ce8e83020a1008805f3a04040af]))) (.tip (readGen
  [0xf9d3a3a74d86] 14 144 [0x7805d1b040416b00f00ba3a080818001e017c6c101017c003])))) (.fork (.fork
  (.fork (.tip (readGen [0x3e3ae8d84] 8 135
  [0x8d009005f3a360c081ea0240174f8d830207a009004eba360c08144f80c43a0621b032018000c0007,
  0x7005f3a0474d82040a3809005d1d360c08278f80bc3605e02])) (.tip (readGen [0x3a3af8d84] 9 137
  [0x4402f8e82020a8007805f3a0404130011009d3608081ec01e01746c101029c004]))) (.tip (readGen
  [0x1d7cf8d84] 11 139
  [0x7c0613a02f8e81746c0be080007600f809d746c181014803c02f8e9b060404b01080ba3a6c1810048010,
  0x7c04e9b04041117405e1b02f010002b004402e8e9b06040a9011009d746c181028003e0275f1b0604086,
  0x7c6c0be040015200f80be7474181052403e02f9d1d0604143011009d746c18104d00420274d820208a00,
  0xf80be7408082fc021017ce81010554e81]))) (.fork (.fork (.tip (readGen [0xe8e9d7cf8d86] 4 130
  [0x4402f9d020209e808804e9b04040e800f009d746c18100ec003])) (.tip (readGen [0x3a3af8d84] 14
  143 [0x7c6c18102d80340275d1b06040b500e009d746c181015003c02e9f1b060404e00f009d7c6c18100f4009,
  0x320e81900800320e80b83a05c02000c4009005d1d040417a7c0623a0310e81886c0c4080017000e009d, 0x3e])))
  (.tip (readGen [0x3e74e8e84] 11 139
  [0x747418102600420275d1b060407601100ba3a6c181014803c02e9f1d060404b740611b03081000048008,
  0x21017474101044403e02f8d8202079008805d1b04040f101080be]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x75d3a7cf8d86] 14 144
  [0x3c02f8e82020b4008805f3a040410d00e009d3608080b201e013a6c10100f4004])) (.tip (readGen
  [0xf8e9d74e8d86] 11 138
  [0x30813e7408080a401c017475f1b080404b7405c1b02e011d36080806ae80ba3605d023a6c10100cc015,
  0xc021013ae8d830203e008404eba360c080f6f80bc3605e02746c10101d403e02e9f1b0604071740611b,
  0x204c1b02e00ba360808126e80ba3a0611b02f01800249d01846c0c2040008d3a0611b030813a3608081,
  0x7c0800242f80be3a05f020008e008405d3e360c08222e80c436062023a6c10102b9d017c6c0be04f8d82,
  0xf80be3a6c181056403e02f8e9b060415574062013a6c101054dd01786c0bc0474d82020a1ba02f8d81]))) (.tip
  (readGen [0x3e3ae8d84] 11 139
  [0x1d803c02e9f1b0604075740611b0308100014803c02f9d023a6c10200d403e02f9d023a6c10200cc010,
  0x6040a97c05f3a0308e81846c0c208000a000f80ba7c6c181024c03c02e9f1b060408600e00ba3a6c181,
  0x52404202e8d820208a007c05d1b040411101100be7408e9b04080ae00f00ba3a6c18102b00480275d1b,
  0x1100be7408e9b040816000f00ba3a6c181054803c02f9d023a6c102]))) (.fork (.fork (.tip (readGen
  [0x3e74e8e84] 15 145 [0x8805d1b040416c01100ba3a080818201c017ce81010180003])) (.tip
  (readGen [0xe8e9d7cf8d86] 11 140
  [0x3e02f9d02020b0008405f3a040414901080ba3a08080ec021013a6c1010148004]))) (.tip (readGen
  [0x3e74e8e84] 18 149 [0x7805d1d04040bf740621b02d01000190002])))) (.fork (.fork (.fork (.tip
  (readGen [0xf8e82] 16 146
  [0x205d007005f1b04040b97c05c3a0320e81306c0a8080005e00e00ba3608080b8010017c74101008000d,
  0x7474d83020b9007005d1d04040dd00e00be7474181036c03002f8e8202063be034008002f003802f9d02,
  0x3802e8e9b060419101400be7408e9b040818e00e009d36080831a01c01])) (.tip (readGen [0x3a3af8d84]
  6 133 [0x1e013a6c10104e003c02f9d0202097007805d1d040412c00f009d36080820c01c017c6c10103b0005])))
  (.tip (readGen [0xf8e82] 19 150 [0x740621b02d01000118001]))) (.fork (.fork (.tip
  (readGen [0xe8e9d7cf8d86] 7 134
  [0x8805f3a040410401400be746c181040c0380275d1b06040f301100be74080819001c013a6c10100b8007,
  0x740621b0310100051803c0274d820208c00])) (.tip (readGen [0x75d3a7cf8d86] 13 142
  [0x60004402e9f1d060414b01080be7408e9b04080b401100be7408e9b0408088011009d7c6c1810174005,
  0x7405e1b0310100]))) (.tip (readGen [0x3a3af8d84] 7 133
  [0x3b403802e9f1b06040cd7405e1b02f0100032003802f9d023a6c10200bc04402f9d023a6c10200b800c,
  0x20853e02f0d817808e9b04041073a0621b031010004100580275d3e3610081e6e80c43a05e1b0320180,
  0x740621b031013e74080828cf80b8740641d0320d8190100025a022017ce811d36081023001c013af8d83]))))))))))

/-- The kept slots of step 32. -/
noncomputable def step32Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 1 1 [])) (.tip (readKept 598 1 []))) (.fork (.tip (readKept 301 1
  [0x205180820603e04e8e820404f807e05f40740c0813601f817d01d0302047008205f407474201022c00b,
  0x7c080817e021817d00e830205a007c05f40740c08164f80c3740611d03041c07c080814e01f017d00e83,
  0x21017d01d0302069807e0603e04040cf01040c0])) (.tip (readKept 791 2
  [0x7c05d403a0c0817601f0180e810102d803f02ea01d06040ad00f80c074080812c0210180e81010220005, 0x0]))))
  (.fork (.fork (.tip (readKept 137 1 [])) (.tip (readKept 705 1 [0x208180e8101029c001]))) (.fork
  (.tip (readKept 429 1 [])) (.tip (readKept 873 1 [0xfc0be80e818100a8001]))))) (.fork (.fork (.fork
  (.tip (readKept 92 1 [0xfc08000e8001])) (.tip (readKept 645 1
  [0x208174f8e830204f3e02fc080005c002]))) (.fork (.tip (readKept 361 1
  [0x205a008405f3a04040b28005f8100050007e05d1d040409f00fc0be74080813601f8174741010264006,
  0x3f02f8e82])) (.tip (readKept 834 2 [0xf80ba3a080813c0208174741010254002])))) (.fork (.fork (.tip
  (readKept 233 3
  [0x7c0603e040407c010c0be807418101100430301f020201a007e05f40740c080660218180f8101009c006,
  0x3f0301f020206f80])) (.tip (readKept 749 1
  [0xfc0ba8074181029c03e02ea01d06040a000fc0c07ce8181022c003]))) (.fork (.tip (readKept 520 1 []))
  (.tip (readKept 916 1
  [0x3a08080d0021017474101019803c02e8e820202f9d03100800135d0178040008e018017ce810100c0007,
  0x3c02f9d1d060407e01100ba])))))) (.fork (.fork (.fork (.fork (.tip (readKept 37 1 [])) (.tip
  (readKept 623 1
  [0x4040b28005f3e0305d017e0c0014f000bf7405f8200050008205f3a040409b01040be7474181022c006,
  0x3f02f9d0202069808205f3a]))) (.fork (.tip (readKept 328 1
  [0x8005fbe0304e81840dd1d040408d8005fba0304100021403f02f9d1d060405e01040be7474181017400e,
  0x3101ba3a080815d000bf740611d03041be740808155000c1740629d03181be74080812f000bf0200093,
  0x7474101033600178f80bd3a060837474101032804202f9d1d06040ba01040ba3a0808171000be7c0611d,
  0x800613a0310e818c0df3a04040d6800613a02f810003520017af80c23a06283])) (.tip (readKept 813 1
  [0x1080c03a080818801f81807410102c803f0300e820204d80820601d040408e01040c07c74181022c005])))) (.fork
  (.fork (.tip (readKept 183 1
  [0x404093740609d0304100023404102e8e8202042c00305d018208000f3000bf3a05f827c7410101cc00c,
  0x80060ba0314e81880c00194e80c23a0610200057008205f3a3a0c0815401f817ce8e830204b808205d1d,
  0x7c05f3a3a0c081ac01f0174741010351d0186740c304000cd])) (.tip (readKept 731 1 []))) (.fork (.tip
  (readKept 470 1
  [0x1f017ce810100bc03e02f8e8202016808405d1d040402501040be7408080480208174741010074005])) (.tip
  (readKept 895 2
  [0xfc0c03a080818601f81807410103080410300e8202058807c0603e3a0c081140210180741010164005]))))) (.fork
  (.fork (.fork (.tip (readKept 120 1 [0x1f017ce81010108001])) (.tip (readKept 670 1
  [0x3f02fa01d060400a01040be80e81810024002]))) (.fork (.tip (readKept 397 1
  [0x82040018e020810005f807e05f1d04040b400fc0be740808164020817474101027c005])) (.tip (readKept 853 1
  [0x4202fa01d06040bb01040be807418102b4002])))) (.fork (.fork (.tip (readKept 269 1 [])) (.tip
  (readKept 772 1 [0x1f817c7410100d4001]))) (.fork (.tip (readKept 571 1 [])) (.tip (readKept 943 1
  [0x208180f810100e4001]))))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 13 1
  [0x1f8174741010068001])) (.tip (readKept 610 2
  [0xf80c07c09d1d04080cc01080c07c09d1d04080c0010c0c07c09d1d040808c01080be80e81810218006,
  0x3f0301f027474102037404202fa03a06040d2]))) (.fork (.tip (readKept 317 1 [])) (.tip (readKept 802
  1 [])))) (.fork (.fork (.tip (readKept 162 3
  [0xe80be740808068f80c2740610200019806805f1d040402b00d00ba3a080805001d017ce8101009c00c,
  0x404058800573e02e9d018c740a2080005000e80be7474181011002802f8e8202020008c05d1d0404038,
  0x21017ce8101037c04402f9d020203e007405d1d])) (.tip (readKept 718 1
  [0x2062808205f3a04040af01100be7408081380240174f8e830203e808204000f0021017ce810101ac009,
  0x7a05f3a04040d801100be7408081aa01e017c74101032404202f8e82]))) (.fork (.tip (readKept 439 1
  [0x208180f81010154001])) (.tip (readKept 883 1 [0x1040c074080804a01f8180e81010074002]))))) (.fork
  (.fork (.fork (.tip (readKept 104 1 [0xf80be80e81810150001])) (.tip (readKept 659 1 []))) (.fork
  (.tip (readKept 376 1 [])) (.tip (readKept 844 1 [])))) (.fork (.fork (.tip (readKept 259 1 []))
  (.tip (readKept 759 1
  [0x301f0202059008205f40740c0814e01f817d01d030205000820603e040409b00f40be8074181022c007,
  0xfc0c07c08081a601f8180f81010310041]))) (.fork (.tip (readKept 532 1
  [0x2f9d1d060407e00fc0be7408080ee020817474101019404102f9d1d060405c7c05fba02fc100011c005, 0x3e]))
  (.tip (readKept 927 1 [])))))) (.fork (.fork (.fork (.fork (.tip (readKept 57 1
  [0xf80bf3a05f8280f810101cc001])) (.tip (readKept 632 2
  [0x8605f1d040404101040ba7c7418100dc03f02f8e8202014807c0400042021017ce81010058005]))) (.fork (.tip
  (readKept 347 1
  [0x2fce817e0800140020817ce8101026c04202e8e820204c808205f3a040408e00f40be7474181022c00c,
  0x4040b401040be740808165000be7c05f3a02f8e817c100014e020817474101029804202f8e8202051c0,
  0x1f017ce8101034c04102f9d0202062007a05f1d])) (.tip (readKept 825 2
  [0x807410102b004202f9d028074102023003e0300e820204480840603e3a0c0810c01f01807410100c4007,
  0x1f817ce81403a08101a201f017ce81403a081018002101])))) (.fork (.fork (.tip (readKept 213 2
  [0xf80c074080817601f8180e810102b4002])) (.tip (readKept 741 1 []))) (.fork (.tip (readKept 502 1
  [0x3e0301f02747410202040440301f0274741020188002])) (.tip (readKept 906 1
  [0x2068008205f1d04040c900fc0be3a080818a01f817ce8101027003c02e9f1d060407d00fc08001e0008,
  0x1040be7408081b001f017ce8101035403f02f9d02]))))) (.fork (.fork (.fork (.tip (readKept 128 1
  [0x1180be74080819201f017ce8101031403f02e8e820204e3a02f0e818808000fa01e81747410101ac008,
  0x20817474101036003d02e8e820206a807e05d1d04040d0])) (.tip (readKept 692 1
  [0xfc0ba3a080814a020817474101026803e02e8e820204b007c05f3a3a0c08114020817474101022000d,
  0x840c0017602081747410102dc04102f9d0202058c00305f0182e80c33a0608400056808205f3a04040a9,
  0x20817ce8101032c03f02f9d0202061808605f3a04040c2800613a0310e81]))) (.fork (.tip (readKept 413 2
  [0x7ee80c1040009d010c0ba3a0808138e80c83a064020003e808205d1d040406b01040ba7c74181019c00b,
  0xb0022817474101035404202e8e8202068008205f3a04040ce00e80be74080819201f8174741010322001,
  0xf40ba3a08081])) (.tip (readKept 861 1
  [0xfc0be8074181014003f0301f027474102012803f0301f0274741020110003])))) (.fork (.fork (.tip
  (readKept 280 1 [0x208174741010044001])) (.tip (readKept 782 2
  [0xfc0ba3a080816801f017ce81010264002]))) (.tip (readKept 583 1 []))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 7 1 [])) (.tip (readKept 604 2
  [0x2f9d1d06040b08005fba02fc100027403f02e8e820204e007a05d1d040406b01080ba7c74181019c007,
  0xfc0ba3a08081b801e817474101035403f]))) (.fork (.tip (readKept 309 1
  [0x1080be74080819201f817ce8101031403e02e8e820204e3a02f0e817808000fa01f01747410101ac008,
  0x21017474101036003c02e8e820206a807e05d1d04040d0])) (.tip (readKept 797 1
  [0x410301f02747410201cc001])))) (.fork (.fork (.tip (readKept 150 1
  [0x7e05f3a04040417c05fba02fce817e0c0006e01f8174741010080003])) (.tip (readKept 709 2
  [0x1040c07c08081860208180f8101030803f0301f0202058808405f403a0c0811401f8180f81010164005]))) (.fork
  (.tip (readKept 434 1 [0x104080031c04102000bf00fc0be7408081640208174741010264004])) (.tip
  (readKept 877 1 [0x3f02fa03a060406000fc0be8074181014c002]))))) (.fork (.fork (.fork (.tip
  (readKept 97 1 [])) (.tip (readKept 653 1 []))) (.fork (.tip (readKept 368 1
  [0x4102000d800f8080035403f020009c00f808001ac004])) (.tip (readKept 839 2
  [0x7c080819c01d0180f8101032403f02fa01d06040b0010c0be807418102080410301f027474102019c005,
  0x1040c0])))) (.fork (.fork (.tip (readKept 239 3
  [0x37c04102f9d020203e008205d1d040407b8005e8100028008205d1d04040387c05f9d030410000cc006,
  0x1f817ce8101])) (.tip (readKept 755 2
  [0x410301f3a06040b001040ba8074181027403e0301d027c74102019c003]))) (.fork (.tip (readKept 528 1
  [0x1f81747410101a004102e8e82020333a02fc0800134003])) (.tip (readKept 920 2
  [0xfc0ba3a0808100021017474101016803e020004b0108080003c004])))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 51 1 [0x1f8174741010300001])) (.tip (readKept 627 2
  [0x807410102c404102f9d02807410202b40410300e8202054807c0603e3a0c0811401f0180741010164008,
  0x410300e8202065807e0601d04040c3010c0c03a080818402081]))) (.fork (.tip (readKept 334 1
  [0xfc0800360001])) (.tip (readKept 819 1 [])))) (.fork (.fork (.tip (readKept 205 2
  [0x1040c07c08081860208180f8101030803f0301f0202058808405f403a0c081140208180f81010164005])) (.tip
  (readKept 735 2
  [0x1040be80e818102b40410301f0202054807c0603e040409401080c07c080811e01f0180f81010164008,
  0x208180f8101032c0420301f0202061007c0603e04040b1]))) (.fork (.tip (readKept 491 1
  [0x7c05f40740c08142022017d01d030203f00780603e040406601100c07c08080ca0240180f8101017c006,
  0x410301f020206d00])) (.tip (readKept 901 1
  [0x2ea01d06040a700fc0c074080814c01f817500e8302050007c0603a040409901040c07ce8181022c005, 0x41])))))
  (.fork (.fork (.fork (.tip (readKept 124 1 [0x1080be7408080d40210174741010118002])) (.tip
  (readKept 678 1
  [0x7e0603e04040c401040c07c0808164020817d01d030205380820603e040409b00fc0be8074181022c006,
  0x3f0301f020206980]))) (.fork (.tip (readKept 406 1 [0x1080ba7c7418101cc001])) (.tip (readKept 857
  1 [0x40405600fc0c07474181015404202f9d028074102014c0420301d1d060404d00f80c07474181011c010,
  0x203300840601d040406500f80c0747418101800420300e820202f807c05f3a0500e820402e007e0601d,
  0x1040c03a080815001f017ce81403a0810142022017ce81403a08100fc02101807410101a003d0300e82,
  0x410300e820206d007e0601d04040d9])))) (.fork (.fork (.tip (readKept 275 1 [])) (.tip (readKept 777
  1 []))) (.fork (.tip (readKept 579 1 [0x4102f8e8202032008405f1d040405b00f80ba7c74181006c003]))
  (.tip (readKept 948 1 []))))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 31 1 [])) (.tip
  (readKept 617 1 [0x3f02f9d020204f3e02fc08001a8002]))) (.fork (.tip (readKept 323 1
  [0x2fce81760c0012e01f8174f8e8302046807e05f3a040408501040be3a08080bc01f817c74101017400b,
  0x33404102e9f1d06040ca00f80be3a080817401f8174f8e83020573e02f9d0182740bf06000aa7c05f3a,
  0x3e02f1d0182740bd06000d600fc0ba7c74181])) (.tip (readKept 807 1 [0x1040be8074181029c001]))))
  (.fork (.fork (.tip (readKept 168 1 [0x210180e8101002c001])) (.tip (readKept 724 1
  [0x1100be7408080fc01f0100033008404000ca021010002f807c04000ac01f017474101011c006]))) (.fork (.tip
  (readKept 453 2 [0x1f817ce8101021c001])) (.tip (readKept 888 1 [0x1f017c7410101a8001]))))) (.fork
  (.fork (.fork (.tip (readKept 111 1 [0x1d02fc0800054001])) (.tip (readKept 665 1
  [0xfc0be7408080aef80bf020004274061017ce810100d4003]))) (.fork (.tip (readKept 393 1
  [0x3a05e8200057008205f3a3a0c08154021017ce8e830204bba02f8e817c080011a01f0174741010214009,
  0x4502f9d1d06040d6010c0ba3a08081a8e80bb3a05d8200066ba02d0e81680800194e80bd])) (.tip (readKept 849
  2 [0x208180e81010274001])))) (.fork (.fork (.tip (readKept 263 1
  [0xfc0ba3a080803e0208174741010070002])) (.tip (readKept 767 1 []))) (.fork (.tip (readKept 560 1
  [0x1080c07c080804a0208180f81010074002])) (.tip (readKept 935 1
  [0x80f8e8302022007c0601d040403c00fc0c03a0808068020817ce81403a081006601f818074101009c006,
  0x1040c03a08081be01f81])))))) (.fork (.fork (.fork (.fork (.tip (readKept 68 1
  [0x7474101025dd0182740c104f8e8202046807e05d3e3a0c080bc0208174f8e830202ec002fc080004800c,
  0x7c7418102e804102f8e820205c3a0308e818409f1d04040ae7c0609d030413a3a0808154f80c63a06302,
  0xf80c63a0630274741010359d0184740c204f8e8202066ba02f8e817809f1d04040ca01080ba])) (.tip (readKept
  639 1 [0x7c0611d030810000ec001]))) (.fork (.tip (readKept 355 2
  [0x84740be04000c07405f1d02f810002f003e02e8e8202048808805d1d0404070740611d0308100008c008,
  0x7405f9d02fc1000344e8178040019801f0174741010319d01])) (.tip (readKept 830 1
  [0x2056807a05f3a3a0c0813401e0174f8e8302047be02f8e817409d1d040408a01140be74741810220009,
  0x1040ba7c74181030804102f8e820205f007c05f1d04040b9010c0ba7c7418102c5d017e740c104f8e82])))) (.fork
  (.fork (.tip (readKept 222 3 [0x24017c741010304001])) (.tip (readKept 745 1 []))) (.fork (.tip
  (readKept 511 3 [0xf80c13a0608200060c002f4080018c002])) (.tip (readKept 911 1
  [0x1040c03a08081420208180741010170002]))))) (.fork (.fork (.fork (.tip (readKept 132 2
  [0x4040cc00f0080031803e02e8e820205e007c04001220220100038007c0400064022017474101008c008,
  0x3f02e8e8202068807805d1d])) (.tip (readKept 699 1
  [0x3e0301d027c7410202040440301d027c741020188002]))) (.fork (.tip (readKept 423 2
  [0x1f817474101037404102f9d0202069007c05d1d04040cc01080ba3a0808180020817ce81010218005])) (.tip
  (readKept 867 1
  [0x7d00e830202e007e05f40740c080aa01e817d00e8302029807c05f40740c0808e01e0180f810100c000a,
  0x7d00e830205080840603e040409200f80c07c08080fe01e017d00e830203f007e05f40740c080c001d01,
  0x1d01])))) (.fork (.fork (.tip (readKept 289 1
  [0x2056807c0603e04e8e820404d008405f40740c0811e022017d01d1d080408a00fc0be80e8181016400c,
  0x7af80ba3a05d0280f810102ec03f0301f020205c80820603e04e8e820405b3e02f5d017e740be0701f02,
  0x820603e04040d701040be80e8181030c03e02fa03a06040c200fc0c07c08081])) (.tip (readKept 787 1 [])))
  (.tip (readKept 589 2
  [0x2cc03902f8e820204c008405f1d04040898005f0100034808a05f1d040403100e40ba7c74181008c00a,
  0x208174f8e8302068809005d3e3a0c081980210174f8e8302060008805d3e3a0c0817801e017c74101]))))))))
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 4 1 [])) (.tip (readKept 601 2
  [0x4302e8e820205a008405d3e3a0c0814e01f017474101028e00188f80c4740611d0308200022c004]))) (.fork
  (.tip (readKept 303 1 [])) (.tip (readKept 794 1 [])))) (.fork (.fork (.tip (readKept 141 1
  [0x204d3e02f9d017c080011ee80be3a05f027c74101022804102e9f1d060408801100ba7c7418101c800b,
  0x30804102f9d020205f3a030ce817e0800162e80bf3a05f827ce810102b4e817e040015201f0174f8e83,
  0xfc0be7408081aef80c2740619d0304180])) (.tip (readKept 707 2
  [0x8c05f40740c0818001f0180f810102b004502fa03a060408c01080c07c08081120210180f810100c4008,
  0x1f017d01d030206e808205f40740c081a201e017d01d030206600]))) (.fork (.tip (readKept 431 2
  [0x4102fa01d06040b001040be80e81810274002])) (.tip (readKept 875 1
  [0xf80ba807418102ec0430301d020205b00820603a04040a500f80c074080813401e8180e81010220005]))))) (.fork
  (.fork (.fork (.tip (readKept 94 2 [0x1040be740808082f80c2020003701080800060003])) (.tip (readKept
  648 2 [0x74fa01d08040a700f80c07c09d1d04080a301180be8074181026df0178e80bc3a05e0380f8101022c008,
  0x7405f403a0c081a601e017d00e830206200860603e04e8e820405a008c05f403a0c0816402401]))) (.fork (.tip
  (readKept 366 1
  [0xb0020817ce8101035404102f8e8202064807e05f1d04040c500fc0be740808138020817ce810101ac006,
  0x1040be7408081])) (.tip (readKept 836 1
  [0x6040ae7c060ba02f410002a9f018ae80c23a063830004b808405d3e3a0c0811a021017c741010174009,
  0x7c065ba02e8e81920c001ac0218174f8e8302066807e05d3e3a0c08194021817c7410102e804202e9f1d])))) (.fork
  (.fork (.tip (readKept 236 1 [0x10408002c4001])) (.tip (readKept 751 2
  [0x1040be8074181020803e0301f027474102019c002]))) (.fork (.tip (readKept 525 1
  [0x20817c74101030803f02f8e8202058be02fc0800228003])) (.tip (readKept 918 1
  [0x82040012401f017c7410101f803f020007701040be3a08080b8020817ce8101011c005])))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 41 1 [])) (.tip (readKept 625 2
  [0x3f02fa01d06040b001040be807418102080420301f027474102019c003]))) (.fork (.tip (readKept 331 2
  [0x2067007405f40740c0819201f817d01d1d08040b001040be80e8e8402041007805d3e8074201019c005,
  0x20817d01d03])) (.tip (readKept 815 1
  [0x1080be740a01d04080a700fc0be740a01d04080a001080c07c74181022c003])))) (.fork (.fork (.tip
  (readKept 197 2 [0x820603e04040b701040c07c09d1d04080ad01100c07c080813401e0180f81010220004])) (.tip
  (readKept 733 2 [0x208180f810102c0001]))) (.fork (.tip (readKept 480 1 [])) (.tip (readKept 898 1
  [0x3f02f8e8202033007e05f1d040405600fc0be74741810134003]))))) (.fork (.fork (.fork (.tip (readKept
  122 1 [0x3e02f9d1d06040367c05f3a02f810000d4002])) (.tip (readKept 674 1 [0x210180f81010100001])))
  (.fork (.tip (readKept 400 1 [0x820603a04040dd01080c074080819801f0180e81010300003])) (.tip
  (readKept 855 1 [])))) (.fork (.fork (.tip (readKept 271 1 [])) (.tip (readKept 775 1
  [0x1040c07c7418101cc001]))) (.fork (.tip (readKept 574 1 [])) (.tip (readKept 946 2
  [0x1f817c741010030001]))))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 20 1
  [0xfc0be3a080802801f817ce8101004c002])) (.tip (readKept 613 1 []))) (.fork (.tip (readKept 319 1
  [])) (.tip (readKept 805 1 [0x1f8180e81010154001])))) (.fork (.fork (.tip (readKept 164 3
  [0x7a05f403a0c080880230180f810100f003d0301f020201a007e05f40740c0806601e8180f8101009c008,
  0x7e0603e04040df01100c07c08080f801e817d01d030202800])) (.tip (readKept 721 1
  [0x1f8180f8101030803f0301f0202058807e0603e040409401040c07c080811e01f8180f81010164005]))) (.fork
  (.tip (readKept 448 1 [0x210174741010180001])) (.tip (readKept 885 1
  [0x7d01d0302030007805f403a0c080b801f017d01d030202a807c05f40740c0808e01e0180f810100c0009,
  0x7805f403a0c081420210180f8101024803e0301f020203f807805f403a0c080fc01f01]))))) (.fork (.fork
  (.fork (.tip (readKept 106 1 [])) (.tip (readKept 662 1
  [0x4102f9d0202063807c05f3a3a0c08168740c202000b200f40ba7c74181027c004]))) (.fork (.tip (readKept
  391 1 [0x4302f8e8202052008205f3a040409e7c0631d031810001a8003])) (.tip (readKept 846 1 []))))
  (.fork (.fork (.tip (readKept 261 1 [0x3e0304080001c001])) (.tip (readKept 765 1
  [0xfc0ba3a080814a023017474101026804202f9d1d060408a00fc0ba3a080811001f81747410101d000c,
  0x74e80c204000bb01040ba3a080816e01e81747410102d803f02f9d0202058c002f5d0186740c206000ad,
  0x1040be740808186020817ce8101030a001]))) (.fork (.tip (readKept 535 1
  [0x7d00e830203f007e05f40740c080c001f817d01d030202a807e05f40740c0808e01f0180f810100c0007,
  0x820603e040409200fc0c07c08080fe01f01])) (.tip (readKept 931 2
  [0xfc0c03a080810e01e0180741010144002])))))) (.fork (.fork (.fork (.fork (.tip (readKept 62 1
  [0x20817474101035803f02f8e82020654002fc08001cc003])) (.tip (readKept 634 1
  [0xfc0ba3a080809802081747410100b003f02f9d1d0604022740619d0304100006c004]))) (.fork (.tip (readKept
  353 1 [0x7c05f1d04040c900f40be3a080818a01f817ce81010270003])) (.tip (readKept 827 2
  [0x4402e9f403a10081760210174fa01d08040ad01040be80741810164003])))) (.fork (.fork (.tip (readKept
  215 4 [0xfc0c07c080810e01f0180f81010144002])) (.tip (readKept 743 1 []))) (.fork (.tip (readKept
  504 1 [])) (.tip (readKept 908 1 [0x1f817ce81010300001]))))) (.fork (.fork (.fork (.tip (readKept
  130 1 [0x1080800324001])) (.tip (readKept 697 1 [0x3c02fa01d060406d01100be8074181018c002])))
  (.fork (.tip (readKept 418 1 [0x1040c07c09d1d04080a701040c07c09d1d04080a001040be80e8181022c003]))
  (.tip (readKept 865 3
  [0x2ea01d060405001300c07ce8181012803d0301d0202024807c0603a040403800f80ba807418100cc006,
  0x1f0180e810101ec043])))) (.fork (.fork (.tip (readKept 286 1
  [0x27004102e8e82020423e02f0e816809d1d040407d00fc0be7408080f0f80c17405f1d02fc18001ac00b,
  0x7405f1d02fc180034003f02f9d1d06040c900fc0be74741810315f017e040015ef80be7405f9d02fc180,
  0x3e0305d0184740c306000d87c060ba02f0e817a0c001aaf80c1])) (.tip (readKept 785 2
  [0x9405d403a0c0818001f8180e810102d40420301d020204880880603e740c0810c01f0180e810101c0009,
  0x7a05d403a0c081ba0220180f9d0302069007e05d403a0c081a201f017500e830206600]))) (.tip (readKept 586 1
  [0xfc0be740808044020817474101006c002]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 10 1 [0x20817ce81010068001])) (.tip (readKept 607 2
  [0xb001f817474101035404202f9d0202064807e05f3a04040c500f80ba3a080813801f81747410101ac006,
  0x10c0ba3a08081]))) (.fork (.tip (readKept 311 1
  [0x4040d800fc0ba3a08081a001f017ce8101032404102e8e8202057808405d1d040409c01040800210006,
  0x8205d1d])) (.tip (readKept 800 1 [])))) (.fork (.fork (.tip (readKept 153 1
  [0x1f8180f81010150001])) (.tip (readKept 712 1
  [0x4f9d0202053808205d3e3a0c0813f000bf7c05f9d02f8180026e00184e80c13a060837c74101022c008,
  0x82740c206000d300fc0be74080819e020817ce810102fe0017ef80be7405f9d02f820002c9d0182740bf,
  0x400305f01]))) (.fork (.tip (readKept 437 1
  [0x820603e040409a01040c07c080812c01f8180f81010220003])) (.tip (readKept 879 1 []))))) (.fork
  (.fork (.fork (.tip (readKept 99 1 [])) (.tip (readKept 657 1 []))) (.fork (.tip (readKept 373 1
  [0xfc0be74080819801f817ce81010300002])) (.tip (readKept 842 1
  [0x7e05f3a04040d601080ba3a080819401f017ce8101025c003])))) (.fork (.fork (.tip (readKept 248 3
  [0x8205f1d04040df00fc0be3a08080f9000bd020004a01040ba7c7418100cc004])) (.tip (readKept 757 2
  [0x1f8180e81010230001]))) (.fork (.tip (readKept 530 1 [])) (.tip (readKept 923 1
  [0x300e820202f80880601d040405600fc0c07474181015403c0301d1d060404d01080c07474181011c00e,
  0x7ce81403a08100fc01e01807410101a00460300e820203300740601d0404065010c0c074741810180036,
  0x3e0300e820206d00820601d04040d900f80c03a0808150021017ce81403a081014201c01])))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 54 1 [0xfc0be3a08080ae740c202f8e820201abe02fc0800020003])) (.tip
  (readKept 629 1 []))) (.fork (.tip (readKept 338 2
  [0x200184f80c27405e030005d808405d1d04040b680060be0305d017c0c0015a01f0174741010268004])) (.tip
  (readKept 822 1 [0x7e05d1d04040cc0104080031803e02e8e82020600082040006401f817474101008c005]))))
  (.fork (.fork (.tip (readKept 209 1 [0x1040c07408080a20208180e81010120002])) (.tip (readKept 739 1
  [0x208180741010150001]))) (.fork (.tip (readKept 499 3
  [0x7c74181037c03c02e9f1d060407c00f40be747418100e1d0182740c104f8e8202019c002f408000ac005,
  0x1040ba])) (.tip (readKept 904 1
  [0xe40ba3a0808192021017474101031404302f8e820204e009005f3a3a0c080fa022017c7410101ac008,
  0x1e817c74101036004802f8e820206a808405f1d04040d0]))))) (.fork (.fork (.fork (.tip (readKept 126 1
  [0x44021017ce8101027c04202f8e820204d808205f3a040409901040be74080810601f817ce810101bc007,
  0x3e02f8e8202059007e04001])) (.tip (readKept 684 2
  [0x304e817e0c0015a01f817474101029404302e8e820204d008405f3a3a0c08114021817474101022000a,
  0x2f9d0202061808205f3a04040c28005e3a031010002ec03c02e8e820205b007e05f3a04040b18005f3a, 0x41])))
  (.fork (.tip (readKept 408 1 [0x7c0603e04e8e8204065007c0603e04e8e820403c807c05d3e807420101cc003]))
  (.tip (readKept 859 3
  [0x40807500f40be807418101b803a0301f02747410201b403d02fa01d060405a00f40be80741810120006,
  0x1080c07c09d1d04080c1010c0c07c09d1d])))) (.fork (.fork (.tip (readKept 277 1 [])) (.tip (readKept
  780 1 [0x3f020005b00fc0be3a0808044020817ce8101006c003]))) (.tip (readKept 581 1 [])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 35 1 [])) (.tip (readKept 619 1
  [0x3e02f8e820206b007e05f3a04040cd01080be74080819401f817ce810102b8004]))) (.fork (.tip (readKept
  325 1 [0x2fc04102e9f1d06040b400fc0be747418102c8e817c040013ee80c43a061020004cba0308080020c007,
  0xfc0ba3a080818e020817474101])) (.tip (readKept 810 2
  [0x1d017c74101029004202f9d020204f008205f3a04040957c05a1d02d010001a8004])))) (.fork (.fork (.tip
  (readKept 179 1 [0x4002fc0800000001])) (.tip (readKept 727 3
  [0x2fa03a060405000f40be807418101100430301f020201a007e05f40740c080660218180f8101009c007,
  0xfc0c07c08081be01f0180f810101f003d]))) (.fork (.tip (readKept 461 1
  [0x807418100b40420301f02747410200a804102fa03a060402400fc0c07c080803c01f8180f81010030006,
  0x820603e04040de00fc0be])) (.tip (readKept 891 1 [0x1f8180f8101022c001]))))) (.fork (.fork (.fork
  (.tip (readKept 114 2 [0x1080c07c08081560208180f8101025404202fa01d060408100e80be80741810188004]))
  (.tip (readKept 668 2 [0x4202fa01d06040b000fc0be80e8181027403d0301f027474102019c003]))) (.fork
  (.tip (readKept 395 1
  [0x2000c700fc08002fc03e02f8e820205a008205f3a04040b200f80ba3a080813201f817474101020c006, 0x41]))
  (.tip (readKept 851 1 [])))) (.fork (.fork (.tip (readKept 265 1 [0x1040800068001])) (.tip
  (readKept 769 1 []))) (.fork (.tip (readKept 569 1 [0x208174741010150001])) (.tip (readKept 939 1
  [0x1080c03a080805e0208180741010090002])))))) (.fork (.fork (.fork (.fork (.tip (readKept 85 1
  [0x1f818074101014c001])) (.tip (readKept 642 1 [0xe80c13a060820003b3e02fc08000ec002]))) (.fork
  (.tip (readKept 358 1 [0x7a05f3a3a0c081acf80c47406102000653e02fc08002b8003])) (.tip (readKept 832
  1 [0x1f017ce8101036004202f9d020206a807e05f1d04040c901040be740808138021017ce810101ac005])))) (.fork
  (.fork (.tip (readKept 225 2
  [0x1f8180f8101032c03c0301f0202061007e05f40740c0815a01f8180f810102a4004])) (.tip (readKept 747 1
  []))) (.fork (.tip (readKept 517 1 [0xf80bf74060820006b3e02fc080025c002])) (.tip (readKept 914 1
  [0x25017c7410102c404102e9f1d06040ad01040be3a0808152f80c47405f1d03081800228004]))))) (.fork (.fork
  (.fork (.tip (readKept 134 1 [0x1f8100064807e040018a01f017ce810101f4003])) (.tip (readKept 702 1
  [0x220174741010118001]))) (.fork (.tip (readKept 425 1 [0x410301f027474102022c001])) (.tip
  (readKept 871 1 [0x4102ea01d060405001080c07ce81810128002])))) (.fork (.fork (.tip (readKept 298 1
  [0x1040800360001])) (.tip (readKept 789 2 [0x1e8180f81010218001]))) (.tip (readKept 596 1
  []))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 2 1
  [0x4003040800010001])) (.tip (readKept 600 1
  [0x3a0304e818208001ac01f8174f8e83020653e02fc08002a8003]))) (.fork (.tip (readKept 302 1 [])) (.tip
  (readKept 793 1 [])))) (.fork (.fork (.tip (readKept 139 1
  [0x747410201800420301f020202f807805f40740c080b80210180f8101015803e0301f027474102011c00b,
  0x4040d900f00be80e8181028404402fa03a060407e00f00c07c08080cc0210180f810101940410301f02,
  0x410301f020206d007e0603e])) (.tip (readKept 706 1
  [0x2064808205f3a04040af01040be7408081380220174f8e830203e808204000f0021017ce810101ac009,
  0x8205f3a04040d801080be7408081aa01f817ce8101034004202f8e82]))) (.fork (.tip (readKept 430 1
  [0x1040be3a080816401f817ce81010264002])) (.tip (readKept 874 1
  [0x980218100063007805d1d04040c001080ba3a080817801f01000380086040006401e817474101008c007,
  0x1080ba3a08081]))))) (.fork (.fork (.fork (.tip (readKept 93 1 [])) (.tip (readKept 646 1
  [0x80060be03041000359f0184740c204e8e8202039c002fdf017e08000d80208174741010048004]))) (.fork (.tip
  (readKept 364 1
  [0x2063808405f3a3a0c08169000c17c05f9d02f818002c804102e9f1d060409f800609d02fc100026c006,
  0x4002fc080034c03f02f9d02])) (.tip (readKept 835 1 [0x3f02ea01d06040ca00fc0ba807418101e4002]))))
  (.fork (.fork (.tip (readKept 235 1
  [0x3f0301f3a060402f01080c07409f1d040802d00fc0ba80741810094003])) (.tip (readKept 750 1
  [0x7e05d1d04040b401080be3a080816401f817c74101026c003]))) (.fork (.tip (readKept 522 1
  [0x3b808405d3e3a0c080cb000c13a05f827c741010171d0186740c104f9d0202023c002fc0800064007,
  0x20017cf80c3740611d03042000249d017c740be04f8e820203f4002fdf0182e80bf3a05f84])) (.tip (readKept
  917 1 [0x7ce8181018c04402ea01d060405a00f80ba8074181014404202ea01d060404801400c07ce818100e4007,
  0xf80ba8074181021c04402ea01d060406e01100c0])))))) (.fork (.fork (.fork (.fork (.tip (readKept 39 1
  [])) (.tip (readKept 624 1 [0x8205d1d04040b401040be3a080816401f817c74101026c003]))) (.fork (.tip
  (readKept 330 2
  [0x7ce81010289f0188e80c4040009f01100be7474181026df0184e80c204000997c0613a0308100020c007,
  0x1d8174f8e830205a007005f3a3a0c0816401f01])) (.tip (readKept 814 1
  [0x1080be3a08081ac01f017ce81010328002])))) (.fork (.fork (.tip (readKept 185 2
  [0x8405d1d04040a400fc0be3a080812b000be020008101100ba7c7418101a8004])) (.tip (readKept 732 1
  [0x10408002c8001]))) (.fork (.tip (readKept 472 1
  [0x7e0603e040400e01040be80e818100280420301f0274741020024003])) (.tip (readKept 897 1
  [0x3a0c080c001e81807410101580410301d1d060405500f80be740a01d040805301080c074741810134008,
  0x1040c03a080815002101807410101a00410300e820203300820603a]))))) (.fork (.fork (.fork (.tip
  (readKept 121 1 [])) (.tip (readKept 672 1
  [0x820601d040406e01040c03a08080b40208180741010120003]))) (.fork (.tip (readKept 398 2
  [0xb601f8180e810103600420301d020206a807e0603a04040d001040c07408081380210180e810101ac007,
  0x820603a04040dc00fc0c07408081])) (.tip (readKept 854 2 [0xfc0be3a080815a0210174741010228002]))))
  (.fork (.fork (.tip (readKept 270 1 [0xfc0be74080803e020817ce81010070002])) (.tip (readKept 773 1
  []))) (.fork (.tip (readKept 573 1 [0x20817ce810100e9d017e040004c0208174741010040003])) (.tip
  (readKept 945 1 [0x210180e810100a8001]))))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept
  14 1 [0x400304080004c001])) (.tip (readKept 612 1 [0x3e02fc08000d4001]))) (.fork (.tip (readKept
  318 1 [0x1100be7408080ec021017ce810100ec002])) (.tip (readKept 803 1 [])))) (.fork (.fork (.tip
  (readKept 163 2 [0x1040be74080810001f017ce81010168042020004f011008000fc004])) (.tip (readKept 719
  2 [0x7c0603e04040ac010c0be80e818102300420301f0202044807405f403a0c0810c0210180f810100c4008,
  0x1e017d00e8302069008205f40740c081a2021017d01d030206000]))) (.fork (.tip (readKept 447 1
  [0x1f017ce810102c4e817e040015a01f0174741010220003])) (.tip (readKept 884 1
  [0x2061008405f1d04040b100fc0ba7c7418102b403f02f8e8202054807c05f1d040408f00f808001e8006,
  0x3e02f8e82]))))) (.fork (.fork (.fork (.tip (readKept 105 1 [0x1f017c7410100ec001])) (.tip
  (readKept 661 1
  [0x4e0210180f8e8302051ba02fce817e0a01d04040a000fc0c07474181027c04102f9d028074102026c00a,
  0x820601d04040cf00fc0c03a080817e01e8180f8e830205a008405f3a0500e82040591d02f80c03a08081,
  0x7e05f3a0500e820406980]))) (.fork (.tip (readKept 384 1
  [0x203300840603e04e8e820403000860603e040405601040be80e8181014c03e0301f0274741020134007,
  0xfc0c07c080815001f0180f810101a003f0301f02])) (.tip (readKept 845 1 [])))) (.fork (.fork (.tip
  (readKept 260 1 [])) (.tip (readKept 764 1
  [0x8405d1d04040703a05f8100029007a05d1d040403200f80be740808062f80c2740629d030c180008c00d,
  0x7c0613a03081000301f017ce80be04000bc01080be740808166021017ce8101026003e02e8e820204880,
  0xf80c17405f9d02f81800345f0178e80be3a05f0300066007a05d1d04040c6]))) (.fork (.tip (readKept 533 3
  [0x4202fa03a06040c1010c0be80e818101d403402fa03a060406d01180be80e8181018c004])) (.tip (readKept 929
  1 [0x3a02ea01d060405000f00c07ce81810128002])))))) (.fork (.fork (.fork (.fork (.tip (readKept 59 1
  [0x4002fc0800188001])) (.tip (readKept 633 2
  [0x410301f020203200840603e040405b00f80be80e8181006c003]))) (.fork (.tip (readKept 349 2
  [0x747410202740440301f020204e00900603e04e8e820403e80880603e040406b00f00be8074181019c00b,
  0x7c08081b00240180f810103540420301f0202068007e0603e04040c801040be80e818102c00410301f02,
  0x820603e04040dc00f40c0])) (.tip (readKept 826 2
  [0x2e9f1d06040c001080ba7c7418102f004102f8e820204c007e05f1d040403101040ba7c74181008c007,
  0x4102e9f1d06040d101100ba7c741810330046])))) (.fork (.fork (.tip (readKept 214 2
  [0x41020006800fc0800158002])) (.tip (readKept 742 1 []))) (.fork (.tip (readKept 503 1
  [0x1d017474101027804202f9d1d060406a740631d03081000118003])) (.tip (readKept 907 2
  [0x807410102b004102f9d028074102023003e0300e820204480860603e3a0c0810c01f01807410100c400a,
  0x840603e3a0c081a401f817ce81403a08101a2021017ce81403a081019801e017ce81403a081018002101,
  0x8205f3a0500e820406e80]))))) (.fork (.fork (.fork (.tip (readKept 129 2
  [0x7ce8181034804202ea01d06040cc00f80ba8074181030003e02ea01d060408c01180c07ce81810218006,
  0x4102ea01d06040dd01100c0])) (.tip (readKept 696 1
  [0x3e02f8e8202049008405f3a040406500f00ba7c74181011c003]))) (.fork (.tip (readKept 417 1
  [0x1040be7408081ac01f8174741010328002])) (.tip (readKept 863 3
  [0x840603e04040c1010c0c07c08080ea01a0180f810101b4003])))) (.fork (.fork (.tip (readKept 281 1 []))
  (.tip (readKept 783 2 [0x1040be80e8181027403f0301f027474102019c002]))) (.tip (readKept 585 1
  []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 8 1 [0x4002fc0800034001]))
  (.tip (readKept 606 2 [0x4102fa01d06040b001040be8074181020803d0301f027474102019c003]))) (.fork
  (.tip (readKept 310 1 [0x4102fa03a06040d200fc0c07c09d1d040808c01040be80e81810218003])) (.tip
  (readKept 799 1 [0xfc0ba8074181029c001])))) (.fork (.fork (.tip (readKept 151 1 [])) (.tip
  (readKept 711 1
  [0x7c7410102a9d0174740ba04f8e820204bba02f80be74080811ae80c1020005e7c05fba02fc100017400b,
  0x310e818409f3a04040ca7c05f3a02f810002e803f02f9d020205c3a02f00be74080815ce80bf3a05f82,
  0x7405d9d02e413e3a08081ace80bc02f9d0202066ba]))) (.fork (.tip (readKept 435 2
  [0x7e0601d04040d000fc0c0747418102740410300e820204e00840601d040406b01080c07c74181019c009,
  0x820601d04040dc00fc0c03a08081b601f81807410103600420300e820206a80])) (.tip (readKept 878 1
  [0x1f017c741010170001]))))) (.fork (.fork (.fork (.tip (readKept 98 1 [])) (.tip (readKept 655 1
  [0x1040c07c08081ac01f8180f810101b0002]))) (.fork (.tip (readKept 369 2
  [0x3f0301f020206e807c0603e04040cc01080c07c080818001f8180f81010230004])) (.tip (readKept 841 2
  [0x7805d403a0c081800208180e810102d403e0301d020204880840603e740c0810c0210180e810101c0008,
  0x210180f9d0302069008205d403a0c081a201e017500e830206600])))) (.fork (.fork (.tip (readKept 243 1
  [0x21017ce810101b4001])) (.tip (readKept 756 1 [0x1f810006a807e05d1d040407d00fc08001ac003])))
  (.fork (.tip (readKept 529 2 [0x8205d1d040408700f80ba3a08080a201f0174741010120003])) (.tip
  (readKept 921 3
  [0x980603e740c0809401e8180e810101240410301d020201c007c05d403a0c0806601d0180e810100a0008,
  0x7c0603a040407b00f40c07408080b0023017500e830202800])))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 52 2 [0x3e0301f02747410202ec03f0301f02747410202b4002])) (.tip (readKept 628 1
  [0x8205f1d040403a00fc0ba7c741810098002]))) (.fork (.tip (readKept 335 2
  [0x410301f020206e80840603e04040cc00f80c07c080818001f8180f81010230004])) (.tip (readKept 821 1
  [0x208180f81010348001])))) (.fork (.fork (.tip (readKept 207 1
  [0x7e0603e04040a100fc0c07c08080b801f8180f8101014c003])) (.tip (readKept 737 1
  [0x301d020202f807c0603e740c080b80210180e8101015803e02ea01d060405500f80ba8074181011c00c,
  0x301f3a06040a101100c07ce818101f803c0301d020203300840603a040406500fc0ba80741810180042,
  0x1040c07408081b401f8180e8101036403e]))) (.fork (.tip (readKept 496 6
  [0x7c7410102020018ce80c604f8e820202d007405f3a3a0c08097000ba7405d020001f4002e808000f4006,
  0x1000c47c0611d02f81ba3a0808183000c33a05e82])) (.tip (readKept 903 2
  [0x7e0601d04040d001040c03a080819001e81807410102700380301d1d060407d01100c07c74181019c008,
  0x1040c03a08081b6022018074101036003c0300e820206a80]))))) (.fork (.fork (.fork (.tip (readKept 125
  1 [])) (.tip (readKept 683 1
  [0x7ce8101026004102e8e8202038007c05d1d040403200fc0be740808062f80c1740619d0308180008c00a,
  0x3a05f0200066007c05d1d04040c67406201000603e02fdd017e740bf06000bc01040be74080816602081,
  0xf80be]))) (.fork (.tip (readKept 407 1 [0x1040ba3a080813c0208174741010254002])) (.tip (readKept
  858 1 [0x2e9f1d060407e00fc0ba3a08080ee020817c74101017c04102e9f1d060405c01040be7474181011c006,
  0x20817474101024803e])))) (.fork (.fork (.tip (readKept 276 1 [0x1f817474101001c001])) (.tip
  (readKept 779 1 []))) (.fork (.tip (readKept 580 1
  [0x20817c74101016c04102f9d0202026007e05f3a040402c00fc0ba7c74181006c004])) (.tip (readKept 949 1
  [0xfc0be80741810000001]))))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 33 1 [])) (.tip
  (readKept 618 1 [0xf80be747418101cc001]))) (.fork (.tip (readKept 324 2
  [0x4051808805f403a0c0813601e017d01d030204c808405f403a0c0811cf80be3a0610280f8101022c00a,
  0x7c09d1d04080b401100be807418102c803e02e9f403a100814e01f017d01d030205300840603e04e8e82,
  0x3a02fa01d06040d300f40c0])) (.tip (readKept 809 2
  [0xfc0c03a08081b801e818074101035403f0300e820204e007a0601d040406b00f80c07c74181019c005])))) (.fork
  (.fork (.tip (readKept 176 1 [0x4002fc0800028001])) (.tip (readKept 725 1
  [0xf80c07408080dc01f0180e81010168002]))) (.fork (.tip (readKept 456 1
  [0x6c020817ce810102c403f02e8e820204b008205f3a040409400fc0be74080811e0208174741010220007,
  0x8205f3a04040c200fc0ba3a08081])) (.tip (readKept 889 1 [0x3f0301f02747410201cc001]))))) (.fork
  (.fork (.fork (.tip (readKept 112 1 [0x1f0174741010184001])) (.tip (readKept 666 2
  [0x1080be740808156020817ce8101025403c02f9d1d060408101180be74741810188004]))) (.fork (.tip
  (readKept 394 1
  [0x2053808205d403a0c0814c0210180e813e3a0810146021017500e830204c807c05f3a8074201022c006,
  0x3d0301d027c7410202d1d0182740c10501d02])) (.tip (readKept 850 2
  [0x3e02f8e8202068808405f1d04040cc01080be3a080817801f817c741010148004])))) (.fork (.fork (.tip
  (readKept 264 1 [])) (.tip (readKept 768 1 [0x20817c741010054001]))) (.fork (.tip (readKept 566 2
  [0x4102f9d0202032008405f3a040405b7c05f3a02f8100006c003])) (.tip (readKept 937 1
  [0x740a01d040802e00f40c07c7418100b40410301d1d060402501040c03a080803c0208180741010030007,
  0x7e0601d04040de01080be740a01d040802f00f80be])))))) (.fork (.fork (.fork (.fork (.tip (readKept 83
  1 [0x3f0300e8202061007e0601d04040b100fc0c03a0808128020818074101023c004])) (.tip (readKept 640 1
  [0x1080be80e81810184001]))) (.fork (.tip (readKept 356 2
  [0x80e810102b403e02ea01d06040a501080ba8074181026803e02ea01d060409601100ba80741810220007,
  0x20817500e830205b807c05d403a0c0816ce80bf3a05f82])) (.tip (readKept 831 1
  [0x15803f02fa03a3a10080aa01f8174fa01d080405300f00be80e8e8402026808405f407474201011c00f,
  0x8405f403a0c080cc01f017d00e8302032807c05f403a0c080be0240174fa01d080405c01100be8074181,
  0x3a0c081b201f017d00e8302054009005d3e8074201028403c02e9f403a10080fc01e017d00e830203400,
  0x1f817d00e830206d008205f40])))) (.fork (.fork (.tip (readKept 223 1
  [0x1080be80e8181014004c02fa01d060404a01200be80741810110003])) (.tip (readKept 746 1 []))) (.fork
  (.tip (readKept 514 1 [0x8005f8100030808205d1d04040577c05f01747410100d4003])) (.tip (readKept 913
  1 [0x1f8180741010144001]))))) (.fork (.fork (.fork (.tip (readKept 133 2
  [0x6e01e0180e810102d803e0301d020205280880603a040409a00f80c074080812c0220180e81010220007,
  0x4202ea01d06040bb01040c07408081])) (.tip (readKept 701 1
  [0x1080c07408081940210180e810101e40440301d027c7410201cc003]))) (.fork (.tip (readKept 424 1
  [0x21017474101035803e02f8e8202065008205f1d04040ae01040ba3a080815401f817474101025c005])) (.tip
  (readKept 869 1 [0x1f0180f810101b4001])))) (.fork (.fork (.tip (readKept 297 2
  [0x1f8180f81010230001])) (.tip (readKept 788 1 [0xf40800324001]))) (.tip (readKept 592 1
  [0x740611d030813e740808114f80c27405d1d02f018002220017e04000e8f80be7405f1d02f018001c800c,
  0x3a080817201d017ce8e8302058c00308e818409d1d04040ad740619d030c100026804202f9d1d060408f,
  0x1040ba3a08081ae021017ce8e8302061007c05d1d04040be01080ba])))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 5 1 [])) (.tip (readKept 603 1
  [0x8405d3e3a0c0816801f817ce8e83020593a0304e8182080013ef80bf74060820004cbe02fc08001bc006,
  0x3f02e8e820206380]))) (.fork (.tip (readKept 305 1 [])) (.tip (readKept 795 1 [])))) (.fork
  (.fork (.tip (readKept 142 1
  [0x7cf80c2740611d02f8200017003e02f9d020202b400311d0182740c5060005301080ba7c74181011c008,
  0x20817ce810103660017c740be04000a101080be7408080ca023017ce8101017e001])) (.tip (readKept 708 2
  [0x1e017ce8101033003e02f9d020205e00840400166020810004c007e0400062020817ce8101008c006]))) (.fork
  (.tip (readKept 433 2 [0x1f8180f81010218001])) (.tip (readKept 876 1
  [0x1f817c74101030804102f8e8202058ba02f8e817c0800114020817ce81010220004]))))) (.fork (.fork (.fork
  (.tip (readKept 95 1 [])) (.tip (readKept 651 1 []))) (.fork (.tip (readKept 367 2
  [0x8074181034803e02fa03a06040cc01080be80e8181030004202fa03a060408c01040be80741810218006,
  0x3f02fa03a06040dd01080be])) (.tip (readKept 837 2
  [0x7805d3e8074201028004202fa01d060409b00f00be80741810239f0194e80bc3a0630380f8101022c00a,
  0x3100430301f02747410202d004202fa01d06040b201200ba7d00e8402053807c0603e04e8e820405180,
  0x4202fa01d06040d300f80be8074181])))) (.fork (.fork (.tip (readKept 237 1
  [0xfc0c07c080814201f8180f81010170002])) (.tip (readKept 753 2 [0x1f8180f810102c0001]))) (.fork
  (.tip (readKept 526 1 [0x8205f1d04040a101040be3a08080b8020817c74101014c003])) (.tip (readKept 919
  3 [0x840603e04040c1010c0c07c08080ea01d0180f810101b4003])))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 44 1 [])) (.tip (readKept 626 2
  [0x4040c001080be74080817801f01000598078040013002101000448088040006201e017ce8101008c009,
  0x20817ce8101034404402f9d0202066008405f3a]))) (.fork (.tip (readKept 333 2
  [0x2fa03a06040b001040c07c080813801f817d01d030204100860603e040406b01080be8074181019c007,
  0x1040c07c08081b80218180f81010354041])) (.tip (readKept 817 2
  [0xf80c03a08081600208180741010208002])))) (.fork (.fork (.tip (readKept 204 2
  [0x1e017ce8101033003e02f9d020205e00840400166021810004c007a0400062021817ce8101008c006])) (.tip
  (readKept 734 2 [0x8205f3a04040d101080be74080818001f010004c0084040011201f017ce8101008c005])))
  (.fork (.tip (readKept 483 3
  [0x8405f3a040407c8005eba02f4100014004602f8e8202020008c05f3a040403c7c05f3a02f810000cc006,
  0x3e02f9d020206f80])) (.tip (readKept 899 1 [0x1040be80741810120001]))))) (.fork (.fork (.fork
  (.tip (readKept 123 1 [])) (.tip (readKept 676 1
  [0x7a05f403a0c081ac021817d01d1d0804073010c0be807418101b0003]))) (.fork (.tip (readKept 405 1
  [0x4102e8e820204f3a02fc0800118002])) (.tip (readKept 856 1
  [0x740609d02fc10002b404102e8e820204d008405f3a040408f00fc0ba3a080811001f01747410101c8009,
  0x4102f9d0202061007e040017c020810005c807e05f3a04040b1])))) (.fork (.fork (.tip (readKept 273 1
  [])) (.tip (readKept 776 1 [0x7c05f1d040404100f80ba7c7418100dc002]))) (.fork (.tip (readKept 576 1
  [])) (.tip (readKept 947 1 [0x1040be8074181002c001]))))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 30 1 [0x1040800040001])) (.tip (readKept 615 1 [0xfc0be807418101cc001]))) (.fork
  (.tip (readKept 321 1 [0x800613e02f8100029200188740bc04f8e82020354002fc0800114003])) (.tip
  (readKept 806 1
  [0x1f817474101035804102f8e8202065007e05f1d04040ae00fc0ba3a0808154020817474101025c005])))) (.fork
  (.fork (.tip (readKept 166 1 [0x1f0180f810100b8001])) (.tip (readKept 723 1
  [0x4202ea01d060406001080ba80741810154002]))) (.fork (.tip (readKept 450 2 [0x208180f8101021c001]))
  (.tip (readKept 887 1 [0x7e0603a04040b600fc0c074080812c0208180e81010220003]))))) (.fork (.fork
  (.fork (.tip (readKept 109 1 [0x80060be03041000150001])) (.tip (readKept 663 2
  [0xaa740c20300e8202058008205f3a0500e820404e008605f3a0500e8204035807c0603e7474201019c006,
  0x20817ce81403a08101b8021817ce81403a08101]))) (.fork (.tip (readKept 392 1
  [0x7a05f403a0c081ac021017d01d1d0804073010c0be807418101b0003])) (.tip (readKept 847 1 [])))) (.fork
  (.fork (.tip (readKept 262 1 [])) (.tip (readKept 766 1 [0x1f017c7410101d8001]))) (.fork (.tip
  (readKept 555 1 [0x820603e040405800fc0c07c08080700210180f810100a0003])) (.tip (readKept 933 1
  [0x3c02f9d028074102014003a0301f1d060404a00f00c07c741810110003])))))) (.fork (.fork (.fork (.fork
  (.tip (readKept 65 2
  [0x2063c0030df0182e80c13a061840005a007c05d3e3a0c08165000be02000a301080be7474181027c005,
  0x3e02f8e82])) (.tip (readKept 635 1 []))) (.fork (.tip (readKept 354 1
  [0x4302fa01d06040d200fc0be80741810218002])) (.tip (readKept 829 2
  [0x7c05f3a0500e820404a008805f3a0500e820404780880603e7474201022803c02f9d028074102016400e,
  0x2e403c0301d1d06040b600f80be740a01d04080b17405f9d02fc1403a080815a0218180e8e830204d00,
  0x2f9d028074102030c03c02f9d028074102030803f0300e820205e9d02f00c03a080817601f818074101,
  0x20818074101035c041])))) (.fork (.fork (.tip (readKept 217 1
  [0x20017e040014201f817ce810101a20017e740c1040005c01040be7408080ac021017c7410100c0005])) (.tip
  (readKept 744 1 [0x21017ce810101d8001]))) (.fork (.tip (readKept 506 2
  [0x820603e04e8e820405680820603e04040a501040c07c080813401e8180f81010220004])) (.tip (readKept 909 2
  [0x3e02f9d02807410202ec03f02f9d02807410202b4002]))))) (.fork (.fork (.fork (.tip (readKept 131 1
  [0x208180f81010218001])) (.tip (readKept 698 1 [0x7c0613a030810000d4001]))) (.fork (.tip (readKept
  420 1 [])) (.tip (readKept 866 1
  [0x7ce8101026803e02f8e8202047be0310080022803f02f9d0202044007c04000f4021017ce810101c8008,
  0x7e05f1d04040c201140be3a080816202081])))) (.fork (.fork (.tip (readKept 287 2
  [0x24600178040011801f017ce8101022403d02f9d1d060408601080ba3a08080e001f017ce810100c400d,
  0x7406302000664002e9f017ce80b03a05c0400060008205d1d04040b501080be74080815801f017474101,
  0x80061ba0314e81840c001ba01f017ce8e83020693e02fce818208001a3000c6])) (.tip (readKept 786 1 [])))
  (.tip (readKept 587 1 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 11 1
  [0x4003040800050001])) (.tip (readKept 608 4
  [0x7ce8181034803a02ea01d06040cc01180ba8074181030004202ea01d060408c01080c07ce81810218006,
  0x3d02ea01d06040dd01080c0]))) (.fork (.tip (readKept 312 2
  [0x80f810102d403e0301f0202048808a0603e04e8e8204046007405f40740c0810c0210180f810101c000a,
  0x7805f40740c081a40208180f813a3a08101a201f0180f813a3a081019801d0180f813a3a081018002081,
  0x820603e04e8e820406e80])) (.tip (readKept 801 1 [])))) (.fork (.fork (.tip (readKept 161 1
  [0xe817e0400100f80be3a05f020002d008405f3a040403f01100be3a080807c021017474101003c005])) (.tip
  (readKept 714 2
  [0x355f0182e80c10501f0202058007e05f40740c0813801e817d01d0302035808805f407474201019c006,
  0x3f02fa03a06040dc00f40be80e8181]))) (.fork (.tip (readKept 438 1 [0x1040800268001])) (.tip
  (readKept 881 1 [0xf40c07c080809401e8180f81010110002]))))) (.fork (.fork (.fork (.tip (readKept
  102 1 [0x20817ce81010150001])) (.tip (readKept 658 1 [0x22017c7410100d8001]))) (.fork (.tip
  (readKept 374 1 [])) (.tip (readKept 843 1
  [0xf80ba8074181029c03f02ea01d06040a001040c07ce8181022c003])))) (.fork (.fork (.tip (readKept 257 1
  [0x4002fc0800024001])) (.tip (readKept 758 1
  [0x4040d600fc0be74080819a01f017ce8101032803f02000ba01040be3a0808154020817c74101025c006,
  0x8205f1d]))) (.fork (.tip (readKept 531 1 [0x1080be80e81810128001])) (.tip (readKept 925 3
  [0x420301f1d06040c1010c0c07c7418101d40280301f1d060406d01180c07c74181018c004])))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 55 2
  [0x88e80be3a05f0300040807005d3e3a0c080d5000ba7c05f3a0308e818410000c40210174741010114007,
  0x8405f1d04040ab00f00ba3a0808148020817c741010256001])) (.tip (readKept 631 2
  [0x410301f020203200840603e040405b00f80be80e8181006c003]))) (.fork (.tip (readKept 346 1
  [0x7a0c0015c01f817ce8e83020553e02fdd017e740bf060008d00fc0ba3a080810a01f817ce8101017400a,
  0x3a08081a8f80bf7405d9d02f01800335f0182e80bd3a05e0300065007e05f3a04040ba7c05fba02f0e81,
  0x3d02f9d1d06040d601080ba])) (.tip (readKept 823 2
  [0xf80ba807418102ec0420301d020205b007e05d403a0c0815a01f0180e81010268004])))) (.fork (.fork (.tip
  (readKept 211 2 [0x410301d020206e80840603a04040cc00f80c074080818001f8180e81010230004])) (.tip
  (readKept 740 1 []))) (.fork (.tip (readKept 501 1 [0x7c05f1d0404042740631d02f810000d8002])) (.tip
  (readKept 905 2
  [0x33004202fa01d06040c001140be807418102300390301f027474102021803e0301f02747410201a4007,
  0x3f02fa01d06040dd00f00c07c09d1d04080d200f80be8074181]))))) (.fork (.fork (.fork (.tip (readKept
  127 2 [0x4040c901040be807418102c003f02fa03a060409d01040be807418102080410301f027474102019c006,
  0x410301f020206700740603e])) (.tip (readKept 686 2
  [0x1040c07c08081b00208180f810103540410301f0202068007e05f40740c081600208180f810101ac006,
  0x820603e04040db]))) (.fork (.tip (readKept 410 1 [0xfc0c07c080814c01f0180f81010264002])) (.tip
  (readKept 860 3 [0x1f8174741010304001])))) (.fork (.fork (.tip (readKept 279 1 [])) (.tip
  (readKept 781 1 []))) (.tip (readKept 582 1 [0x20817ce81010044001])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 36 1 [])) (.tip (readKept 620 1
  [0x3e02fa03a06040a700f80be8074181022c002]))) (.fork (.tip (readKept 326 2
  [0x206a807e05d403a0c081a0e80be3a05f0280e8101027403f02ea01d060409c00f00ba807418101ac008,
  0x7e05d403a0c081b801f817500e830206d807e05d403a0c081b001e017500e83])) (.tip (readKept 811 1
  [0xac01f817ce81403a081019401f817ce81403a08100f201e0180f9d1d080407300f40c07c7418101b0005,
  0x860603e3a0c081])))) (.fork (.fork (.tip (readKept 182 2 [0xe80bf3a060820004a9d02f80800138002]))
  (.tip (readKept 729 1 [0xfc0c07c080805e0208180f81010090002]))) (.fork (.tip (readKept 469 3
  [0x4102f9d020206f807805f3a040407c00f40ba3a0808070f80c1740609d02f418000cc004])) (.tip (readKept 893
  1 [0x208180e81010180001]))))) (.fork (.fork (.fork (.tip (readKept 119 1 [])) (.tip (readKept 669
  1 []))) (.fork (.tip (readKept 396 2
  [0x80e8101034004102ea01d060409d01040c07408081380220180e810101ac03e0301d027c74102019c009,
  0x208180e810103700410301d020206d80820603a04040d801100c07408081aa02081])) (.tip (readKept 852 1
  [0x21017c741010300001])))) (.fork (.fork (.tip (readKept 266 1 [])) (.tip (readKept 771 1
  [0x1080c03a080815602081807410102540420301f1d060408100e80c07c741810188004]))) (.fork (.tip
  (readKept 570 1 [0xfc080007c001])) (.tip (readKept 941 1
  [0x7e0601d040400e00f80be740a01d040800a00fc0c074741810024003])))))) (.fork (.fork (.fork (.fork
  (.tip (readKept 90 1 [0x4002fc08000b4001])) (.tip (readKept 643 1 [0x1f817ce81010184001]))) (.fork
  (.tip (readKept 359 1
  [0x4040b2800613e02f9d017c0c0014ef80c13a05f8200050007e05f3a040409b00f40be7474181022c006,
  0x4102f9d0202069807e05f3a])) (.tip (readKept 833 2
  [0x1080be740a01d04080dd01100be740a01d04080cc00f00be740a01d04080c000fc0c07c741810218004])))) (.fork
  (.fork (.tip (readKept 228 6
  [0x8201e817c7410101d404302f9d0202037009805f1d040406d010c0be7408080b401d017c7410100e4006,
  0xf80be3a08081])) (.tip (readKept 748 1
  [0x3f02f9d020206b007e05d1d04040cd01040ba3a080819401f81747410102b8004]))) (.fork (.tip (readKept
  518 2 [0x10c0ba3a080816801f017c7410102c803e02e8e8202051807c05f1d040409b800613a0308100022c006,
  0x8405f1d04040d3])) (.tip (readKept 915 1
  [0xe80be8074181028403a02fa01d060405c00f00be8074181014c003]))))) (.fork (.fork (.fork (.tip
  (readKept 135 2 [0x1080c07c08081a401f8180f81010218002])) (.tip (readKept 703 1
  [0x3e0301d027c7410201cc001]))) (.fork (.tip (readKept 427 1 [0x1f8180f8101019c001])) (.tip
  (readKept 872 2 [0x20817ce810100a0001])))) (.fork (.fork (.tip (readKept 299 2
  [0x3f0300e820206e807c0601d04040cc01080c03a08081800208180741010230004])) (.tip (readKept 790 1
  [0xf80ba3a080819801f8100063007e05d1d04040c000fc0ba3a0808178020817474101008c005]))) (.tip (readKept
  597 1 [0x740611d02f810000d8001]))))))))))

/-- The pivots of step 32. -/
noncomputable def step32Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 178 180 1 4 [] [])) (.tip (readPivot 160 936 1 (-8) [0x1080800168001]
  [0x3802e8e820211600a005f3a04041e400e00be74080839c018017c741010158004]))) (.fork (.tip (readPivot
  86 88 1 (-4) [] [0x4402f9d1d06040fa00f00ba7c7418102a4002])) (.tip (readPivot 212 340 1 4 []
  [0x3a0310080054c001])))) (.fork (.fork (.tip (readPivot 32 568 1 4 [] [0x3e031008008dc001])) (.tip
  (readPivot 360 362 1 (-4) [] [0x7805d1d04041a500f80be7408082e401f01747410100c0003]))) (.tip
  (readPivot 201 203 1 (-4) [] [0x1e017474101036c001])))) (.fork (.fork (.fork (.tip (readPivot 304
  565 1 4 [] [0x3e031008008d0001])) (.tip (readPivot 828 294 1 2 [0x1f817ce810100c4001]
  [0x1d03080800494001]))) (.fork (.tip (readPivot 238 240 1 (-4) [] [])) (.tip (readPivot 399 691 1
  2 [0x2201747410101f4001]
  [0xe80c202002b27405c1d02e0100054004802f9d1d060409201200be74741810118004])))) (.fork (.fork (.tip
  (readPivot 942 549 1 (-4) [] [0x3e02f00800890001])) (.tip (readPivot 380 382 1 4 []
  [0x22017ce81010540001]))) (.tip (readPivot 505 508 1 (-2) [] [0x3e02f808007ec001]))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 53 56 1 4 [] [])) (.tip (readPivot 892 202 1 4 []
  [0x3a03100800324001]))) (.fork (.tip (readPivot 157 159 1 4 [] [])) (.tip (readPivot 760 762 1 4
  [0x11008001ac001] [0x740621d03101000719f0178e80c4040015000f00be74741810248003])))) (.fork (.fork
  (.tip (readPivot 944 251 1 (-8) [] [0x3a02e008003e8001])) (.tip (readPivot 388 390 1 (-4)
  [0x8404000d00208100033007a04000ac0210174741010134004]
  [0x7c05e1d02f01000b2dd0178740c404000db7405c1d03201000274003]))) (.tip (readPivot 449 716 1 (-2) []
  [0x3e02f80800b2c001])))) (.fork (.fork (.fork (.tip (readPivot 575 108 1 2 []
  [0x3e030808001ac001])) (.tip (readPivot 720 80 1 4 [0x7e0400062020817ce8101008c002]
  [0x8805d3e3a0c0843ce80bc3a05e02000e4be0310080013c003]))) (.fork (.tip (readPivot 556 558 1 (-4)
  [0x3f0200038010808000a0002]
  [0x7c0623a031010008c404402e8e82020e8be02e1d0160740b806000fa01200be747418102a4004])) (.tip
  (readPivot 210 444 1 2 [0xfc080035403f020009c00fc08001ac003]
  [0xf80c23a05f02000e33a030808006edd0188740bc04001507c0613a02f81000130004])))) (.fork (.fork (.tip
  (readPivot 559 562 1 (-4) [] [0x3e02f008008c4001])) (.tip (readPivot 300 283 1 (-4)
  [0x2f9d1d06040aa01080be7474181025df0182e80c1040008d00fc0be7408080bc020817ce81010174005, 0x41]
  [0xf80c43a062027474101066dd0188740c404f9d02020af3a03100800468003]))) (.tip (readPivot 824 291 1 4
  [0x1f017ce810101ac001] [0x1d03100800488001])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 15 17 1 (-4) [] [0xf00be3a080803001e0174741010048002])) (.tip (readPivot 784 314 1 (-2)
  [0x7405e1d02f010001f4001] [0x3a02f808004e4001]))) (.fork (.tip (readPivot 551 553 1 (-4) [] []))
  (.tip (readPivot 401 403 1 (-4) [] [0x1f017ce81010abc001])))) (.fork (.fork (.tip (readPivot 473
  475 1 4 [] [0x22017ce81010770001])) (.tip (readPivot 654 191 1 4 [0x21017c7410101a8001]
  [0x240174f8e8302136be031008002f8002]))) (.tip (readPivot 636 638 1 4
  [0x8404000b601f017ce8101006c002] [0x3e0341d01b0740c8060025200e00ba7c7418101cc002])))) (.fork
  (.fork (.fork (.tip (readPivot 21 23 1 (-4) [] [])) (.tip (readPivot 457 459 1 4 [0xfc080023c001]
  [0x8805f1d040422101200ba7c7418103c5d0170740c804000e201100ba7c741810324004]))) (.fork (.tip
  (readPivot 115 117 1 (-4) [] [])) (.tip (readPivot 900 307 1 (-4)
  [0x1f017474101033403f02e8e8202065007c05d1d04040ae00fc0be740808154020817ce8101025c005]
  [0x1f0188740d404e8e82020bcba02f008004c8002])))) (.fork (.fork (.tip (readPivot 462 474 1 (-4)
  [0x104080009c001] [0x7c06201000ecbe034008002a4002])) (.tip (readPivot 426 194 1 4 []
  [0x3e03100800304001]))) (.tip (readPivot 591 593 1 4 [] [0x7c05c1d02e010003c4001]))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 167 173 1 8 [] [0x3a032008002b0001])) (.tip (readPivot 76 78
  1 (-4) [] []))) (.fork (.tip (readPivot 107 118 1 (-4) [0xfc08000b0001]
  [0x7c0621d02f010001cc001])) (.tip (readPivot 336 375 1 (-4) [0x1040800300001]
  [0x3e02f1d019808002a601e0174741010124002])))) (.fork (.fork (.tip (readPivot 738 116 1 4 []
  [0x1d031008001cc001])) (.tip (readPivot 290 292 1 (-4) [0x3f020008900fc08000c4002]
  [0x7c05f3a04041257c0611d0308100013c002]))) (.tip (readPivot 190 192 1 4 [] [])))) (.fork (.fork
  (.fork (.tip (readPivot 267 272 1 4 [] [])) (.tip (readPivot 818 337 1 4 []
  [0x1d03100800540001]))) (.fork (.tip (readPivot 451 932 1 4 [] [])) (.tip (readPivot 679 681 1 4
  [0x10c0800354041020009c010c08001ac003]
  [0xe33e02f1d017c740c206001bb7c05e3a02f01000541f017c740be040004c01100be74741810118005,
  0xf80ba3a06302])))) (.fork (.fork (.tip (readPivot 484 486 1 (-4) []
  [0x3c02e9f1d06040fa740621d031010002a4002])) (.tip (readPivot 682 896 1 (-2) []
  [0x1080ba3a08083f601f017ce81010604002]))) (.tip (readPivot 728 488 1 4 [0x3f020003400fc080009c002]
  [0x7c06201000f3be02e0080076404402f9d02020e8be02c008002a4004]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 3 19 1 4 [] [])) (.tip (readPivot 370 372 1 4 [] []))) (.fork (.tip
  (readPivot 664 675 1 (-4) [] [])) (.tip (readPivot 206 155 1 (-4) [0x10408002c4001]
  [0xf80bc3a06202000e1be02f00800268002])))) (.fork (.fork (.tip (readPivot 100 656 1 (-4) [] []))
  (.tip (readPivot 838 415 1 (-2)
  [0x3e02f9d020204f807a05f1d040409b00fc0be740808106020817ce810101bc004]
  [0x3e02e9f1d06042f8740621d02f013e74080834ae80c2020019e74062017ce810100c0004]))) (.tip (readPivot
  58 60 1 (-4) [] [])))) (.fork (.fork (.fork (.tip (readPivot 67 69 1 4 [] [])) (.tip (readPivot
  868 245 1 8 [0x20817ce8101011c001] [0x220174f8e83020f0ba02e008003d0002]))) (.fork (.tip (readPivot
  763 922 1 (-4) [] [])) (.tip (readPivot 146 148 1 (-4) []
  [0x7805d3e3a0c082a6022017ce81010124002])))) (.fork (.fork (.tip (readPivot 436 543 1 (-4) []
  [0x3e02f00800878001])) (.tip (readPivot 752 381 1 2 [] [0x3e030808005f0001]))) (.tip (readPivot
  519 242 1 (-4) [] [0x3e02f008003c4001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 175 177 1
  (-4) [] [])) (.tip (readPivot 524 926 1 (-4) [] []))) (.fork (.tip (readPivot 247 249 1 (-4) []
  [])) (.tip (readPivot 704 378 1 4 [] [0x3a031008005e4001])))) (.fork (.fork (.tip (readPivot 250
  252 1 4 [] [0x2201747410102b0001])) (.tip (readPivot 599 605 1 4 [] []))) (.tip (readPivot 616 730
  1 4 [] [])))) (.fork (.fork (.fork (.tip (readPivot 34 268 1 (-4) [] [0x1d02f0080042c001])) (.tip
  (readPivot 804 441 1 (-4) [] [0x3a02f008006e0001]))) (.fork (.tip (readPivot 481 234 1 4 []
  [0x1200be7408083c8024017c741010158002])) (.tip (readPivot 492 494 1 (-4)
  [0x4402f9d020203f007804000cc0220100032809004000be021017ce81010170005]
  [0x2c0080078403002f9d1d06040f47c05c1d02e01000395d0188740a404000db740681d02c01000274008,
  0xf80c43a05e020016580d005f3a3a0c08448024017ce8e830210c3e])))) (.fork (.fork (.tip (readPivot 40
  578 1 (-2) [] [0x1d02f80800904001])) (.tip (readPivot 677 402 1 (-4) [0x21017c74101025c001]
  [0x3e02f00800644001]))) (.tip (readPivot 534 546 1 (-4) [0x1f017ce810101c8001]
  [0x3e02f00800884001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 9 22 1 4 [] []))
  (.tip (readPivot 70 72 1 (-4) [] []))) (.fork (.tip (readPivot 404 798 1 (-4) [] [])) (.tip
  (readPivot 886 74 1 4 [0x82040006401f817474101008c002]
  [0x3e02f0e8178080043c022017ce8e83020e49d02f00800124003])))) (.fork (.fork (.tip (readPivot 572 274
  1 2 [] [0x1e01747410108d0001])) (.tip (readPivot 306 308 1 (-4) [0x1080800264001]
  [0x7405f1d030810000c0001]))) (.tip (readPivot 208 158 1 (-4) [0x1040800158001]
  [0xe80bc3a062020006dba02f00800274002])))) (.fork (.fork (.fork (.tip (readPivot 564 316 1 (-2) []
  [])) (.tip (readPivot 542 544 1 4 [0xfc0800220001]
  [0x1100be740808442f80c4740641d031018003c4002]))) (.fork (.tip (readPivot 912 220 1 4 []
  [0x1d0310080036c001])) (.tip (readPivot 890 46 1 (-4) [] [0x3e02f008000b4001])))) (.fork (.fork
  (.tip (readPivot 649 796 1 (-4) [] [])) (.tip (readPivot 73 75 1 4 [0xfc0800268001]
  [0x1d0188740c404001b87c0621d03101000324002]))) (.tip (readPivot 594 650 1 (-4) []
  [0xf80bc7405e1d02f01800a24001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 476 478 1 (-4) []
  [])) (.tip (readPivot 350 352 1 (-4) [] [0x1f017ce81010be0001]))) (.fork (.tip (readPivot 181 660
  1 4 [] [])) (.tip (readPivot 414 416 1 4 [0xe80800324001]
  [0x4402e9f1d06041c600f00ba7c741810541f0178e80bc04000927c05e3a02f01000118004])))) (.fork (.fork
  (.tip (readPivot 169 171 1 4 [] [0x22017ce810102b0001])) (.tip (readPivot 357 332 1 4 [] [])))
  (.tip (readPivot 229 231 1 4 [0x1040800168001] [0x1100ba3a0808436024017ce81010790002])))) (.fork
  (.fork (.fork (.tip (readPivot 465 477 1 (-4) [0x1040800030001] [0x7406201000ee3a034008002b0002]))
  (.tip (readPivot 774 622 1 4 [] [0x1d031008009b4001]))) (.fork (.tip (readPivot 710 713 1 4 []
  [])) (.tip (readPivot 471 467 1 (-4) [0x3f020001e00fc0800030002]
  [0xf80bc7405e02000ee3a02c008002b0002])))) (.fork (.fork (.tip (readPivot 673 87 1 8 []
  [0x3e03200800158001])) (.tip (readPivot 736 144 1 (-4)
  [0x1d017e740bf04000ad00f80ba3a08081340208174741010220003]
  [0x7405c1d02e013e740808386740b002e8e8202064ba02f0080023c003]))) (.tip (readPivot 226 726 1 2 []
  [0x8805f1d040422401080be3a080843001f017ce81010394003])))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 0 16 1 4 [] [])) (.tip (readPivot 184 186 1 (-4) [] []))) (.fork
  (.tip (readPivot 96 101 1 (-4) [] [0x1d02f00800190001])) (.tip (readPivot 880 552 1 (-12) []
  [0x3e02d0080089c001])))) (.fork (.fork (.tip (readPivot 630 637 2 (-4)
  [0x1040be74080804001f017ce81010058002] [0xe80c4020027c01100ba7c7418101ac002])) (.tip (readPivot
  216 218 1 (-4) [0x1040800170001] [0x1200be3a080844801e017ce8101036c002]))) (.tip (readPivot 513
  515 1 4 [] [0x1e0174741010558001])))) (.fork (.fork (.fork (.tip (readPivot 42 584 1 (-4) [] []))
  (.tip (readPivot 196 199 1 (-2) [] [0x3e02f80800318001]))) (.fork (.tip (readPivot 219 221 1 4 []
  [])) (.tip (readPivot 690 138 1 (-4) [0x1080800300001]
  [0x1200ba3a080843c02201747410107ec04402f9d02020c0ba02e0e817008002a601e0174741010318006,
  0x7805f3a04042b5])))) (.fork (.fork (.tip (readPivot 82 458 1 4 [] [0x1d03100800724001])) (.tip
  (readPivot 910 452 1 4 [] [0x1d0310080070c001]))) (.tip (readPivot 902 761 1 (-2) []
  [0x1d02f80800be0001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 256 258 1 (-4) [] []))
  (.tip (readPivot 224 694 1 2 [] [0x3e03080800ad4001]))) (.fork (.tip (readPivot 539 541 1 (-4) []
  [0x1f0190740c804000fa00e00be747418102a4002])) (.tip (readPivot 432 71 1 (-2) []
  [0x3e02f80800118001])))) (.fork (.fork (.tip (readPivot 577 103 1 (-4) []
  [0xf00be3a08084f801e017ce810101ac002])) (.tip (readPivot 140 924 1 8
  [0x88040011e01f017c741010228002] [0x1200ba7c7418103c4001]))) (.tip (readPivot 588 590 1 (-4) []
  [0x22017c741010724001])))) (.fork (.fork (.fork (.tip (readPivot 521 523 1 (-4) [] [])) (.tip
  (readPivot 848 49 1 (-2) [] [0x3a02f808000c0001]))) (.fork (.tip (readPivot 79 81 1 4 [] []))
  (.tip (readPivot 143 145 1 (-4)
  [0x4202000650118080017c04202f9d020202e007c04000ac021017474101011c005]
  [0x1f0188740bc04002cb01200be74741810891f0170740c804001e1740621d03101000274004])))) (.fork (.fork
  (.tip (readPivot 548 550 1 4 [] [])) (.tip (readPivot 383 389 1 (-4)
  [0xf80be74080816201f0174741010220002]
  [0xe80c83a05c027ce8101070df01780400308f80c83a05c0274741010324003]))) (.tip (readPivot 187 189 1 4
  [] [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 12 28 1 4 [] [])) (.tip (readPivot
  409 412 1 4 [] [0x3e0310080066c001]))) (.fork (.tip (readPivot 320 322 1 (-4) [] [])) (.tip
  (readPivot 820 147 1 4 [] [0x3e03100800248001])))) (.fork (.fork (.tip (readPivot 253 255 1 4 []
  [])) (.tip (readPivot 507 509 1 4 [0x41020009a00f40800220002] [0xf80b8740581d02e01800324001])))
  (.tip (readPivot 479 482 1 (-4) [] [0x3e02f00800784001])))) (.fork (.fork (.fork (.tip (readPivot
  110 770 1 4 [] [])) (.tip (readPivot 700 188 1 (-8) [] [0x3a02e008002ec001]))) (.fork (.tip
  (readPivot 440 442 1 (-4) [] [0x1c017ce81010890001])) (.tip (readPivot 296 77 1 (-2)
  [0x10408001ac001] [0xf80be3a06102000e33e02f80800130002])))) (.fork (.fork (.tip (readPivot 611 614
  1 4 [] [])) (.tip (readPivot 313 315 1 (-4) [0x3e0200091010808001c0002]
  [0x3a05c020010f3e02f1d017808003f601c017ce8e83020c0808805d1d04041257c0623a03101000318006,
  0x8805f3a3a0c0856ae80b8]))) (.tip (readPivot 536 538 1 4 []
  [0x8805f3a040421b01400be3a08083c80240174741010158003]))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 24 26 1 4 [] [0x1100ba3a0808036022017ce81010054002])) (.tip (readPivot 345 348 1 4 []
  [0x1100ba3a0808336022017ce81010578002]))) (.fork (.tip (readPivot 527 928 1 (-2) [] [])) (.tip
  (readPivot 621 754 1 4 [0x10408002b8001] [0x7c05e3a02d010005e4001])))) (.fork (.fork (.tip
  (readPivot 89 91 1 4 [] [])) (.tip (readPivot 446 930 1 8 [] [0x240174741010324001]))) (.tip
  (readPivot 244 246 1 4 [] [0x1100be3a08083c80220174741010158002])))) (.fork (.fork (.fork (.tip
  (readPivot 561 563 1 4 [] [])) (.tip (readPivot 48 50 1 4 [] [0x220174741010540001]))) (.fork
  (.tip (readPivot 812 351 1 4 [] [0x1d03100800578001])) (.tip (readPivot 443 445 1 (-4)
  [0x4202000cc00f80800300002] [0x1f0170740c8040015300f00be74080809e01e0174741010124003])))) (.fork
  (.fork (.tip (readPivot 495 497 1 4 [] [])) (.tip (readPivot 293 295 1 4
  [0x82040017201e017ce810102c5d0182740bf04000ad01040ba3a080813401f01747410101c8005]
  [0x3a05c01747410106e1f0178e80c43a06403000c21d02c00ba3a08081e2f80c83a0580274741010324005,
  0x3a0360e815009f3a04041c3]))) (.tip (readPivot 421 136 1 2 [] []))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.tip (readPivot 6 25 1 4 [] [])) (.tip (readPivot 411 840 1 (-2) []
  [0x210174741010be0001]))) (.fork (.tip (readPivot 460 466 1 4
  [0x7e05f3a040403400fc0ba3a080805001f817ce8101009c003]
  [0x3a02e00be7408083b2f80c87406202000e8be02e0e819009d1d04040fa74058017ce810102a4004])) (.tip
  (readPivot 385 387 1 4 [0x208100061007e0400162021017c741010228003]
  [0xf80bc3a06a02000e1808805f3a04041847c05c1d03201000268003])))) (.fork (.fork (.tip (readPivot 454
  722 1 (-2) [] [])) (.tip (readPivot 64 66 1 (-4) [] []))) (.tip (readPivot 510 512 1 4 [] []))))
  (.fork (.fork (.fork (.tip (readPivot 27 29 1 (-4) [] [])) (.tip (readPivot 327 329 1 4
  [0x8205d1d040408d01040800214002] [0x1f0188740c4040019b01100be74741810578002]))) (.fork (.tip
  (readPivot 154 156 1 (-4) [] [0x1c017c741010890001])) (.tip (readPivot 363 365 1 (-4)
  [0x3f02000b200fc080026c002] [0x1080be74080854e740c4020017c00f00be74741810304003])))) (.fork (.fork
  (.tip (readPivot 468 940 1 4 [] [])) (.tip (readPivot 894 386 1 2
  [0x20810004c007e0400062020817ce8101008c003]
  [0x220174f8e830210f3a02f0e81780800392740c202001817c0621d02f0100013c004]))) (.tip (readPivot 61 63
  1 4 [] []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 172 174 1 (-4) [] [])) (.tip
  (readPivot 45 47 1 (-4) [] []))) (.fork (.tip (readPivot 864 540 1 (-4) [] [0x3a02f0080086c001]))
  (.tip (readPivot 693 695 1 4 [0x220100061008205f3a04040ad010408002a4003]
  [0x74f8e8302078ba02c0e81a008001c40260174f8e8302064be02a0e81900800134022017ce8101023c007,
  0x9005f1d04042217c0583a0320e81900c0038602801])))) (.fork (.fork (.tip (readPivot 498 500 1 (-4) []
  [])) (.tip (readPivot 342 344 2 (-8) [0x1040800254001]
  [0x3002f9d1d06040be740541d02e010002ec002]))) (.tip (readPivot 428 455 1 2 []
  [0x1d03080800718001])))) (.fork (.fork (.fork (.tip (readPivot 567 792 1 4 [] [])) (.tip
  (readPivot 816 371 1 (-2) [] [0x1d02f808005c8001]))) (.fork (.tip (readPivot 778 595 1 (-8)
  [0x1f817ce8101006c001] [0xe80c8020025200f00ba7c7418101cc002])) (.tip (readPivot 687 689 1 4
  [0x4102000d80104080035404102000d0010408001ac004]
  [0x1593e02e8e818c080038cf80c23a05f02000ddbe0310e817808002a0f80b8740611d03181800130005,
  0xf80c23a05f02])))) (.fork (.fork (.tip (readPivot 641 652 1 (-2) [] [])) (.tip (readPivot 339 341
  2 8 [0x10408002b4001] [0x1200be74080838602401747410106e0002]))) (.tip (readPivot 882 254 1 (-12)
  [0x82040007002081747410100cc002]
  [0xf80bc3a05e0200118807805f3a3a0c083b2f80b87405a1d02e018003f4003])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 18 278 1 4 [] [0xf00be74080803601e017c741010054002])) (.tip
  (readPivot 715 717 1 4 [] []))) (.fork (.tip (readPivot 241 870 1 4 [] [])) (.tip (readPivot 808
  680 1 2 [0xfc0be3a080816801f817474101027c002] [0xe8184040054ef80c43a05e0274741010694002]))))
  (.fork (.fork (.tip (readPivot 165 170 1 8 [] [0x3e032008002a4001])) (.tip (readPivot 377 379 1
  (-4) [] [0x2101747410100c0001]))) (.tip (readPivot 193 195 1 4 [] [])))) (.fork (.fork (.fork
  (.tip (readPivot 644 647 1 (-4) [] [])) (.tip (readPivot 516 667 1 4 [] []))) (.fork (.tip
  (readPivot 113 343 1 4 [0x3e02f808000d4001] [0x3e03100800558001])) (.tip (readPivot 490 493 1 4
  [0xf80be74080818401f017ce810102c404202f9d0202047808405f3a3a0c0811401f01747410101c8005]
  [0x3e031008007b1d01b0740c804f9d02020e1ba0340e816009f3a04040e274068017ce81010268004])))) (.fork
  (.fork (.tip (readPivot 149 152 1 (-4) [] [0x2201747410108dc001])) (.tip (readPivot 198 200 1 4
  [0x2081747410102b4044020009a00f00800220003]
  [0x24017ce8e83020e1ba02e0e81700800370f80b87405a1d02f01800324003]))) (.tip (readPivot 862 537 1
  (-4) [] [0x3e02f00800860001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 554 557 1 4 []
  [0x3e031008008b0001])) (.tip (readPivot 84 227 1 (-8) [] [0x1d02e00800388001]))) (.fork (.tip
  (readPivot 934 485 1 (-8) [0x10408000fc001] [0x740b802001e47c0621d02f01000738002])) (.tip
  (readPivot 282 284 1 (-4) [0x3f02000bf01040be74080816401f817474101027c003]
  [0x7c0613a03081000a9df0188740bc04e8e82020d29d03100be7408082f8e80bc3a05e027c741010304004]))))
  (.fork (.fork (.tip (readPivot 487 489 1 4 [] [])) (.tip (readPivot 285 288 1 2
  [0x20810004e009005d1d040407d010808001ac003]
  [0x1d0168740b4040015001080ba3a0808272022017ce81010488003]))) (.tip (readPivot 602 609 1 (-2) []
  [])))) (.fork (.fork (.fork (.tip (readPivot 38 43 1 (-4) [] [0x1d02f008000a8001])) (.tip
  (readPivot 419 422 1 (-4) [] [0x3e02f00800694001]))) (.fork (.tip (readPivot 671 230 1 (-4) []
  [0x1d02f00800394001])) (.tip (readPivot 938 464 1 12
  [0x8404000f801e810001a008205f3a040403300f4080009c004]
  [0x3a05c03000f3be02a1d0178740bc06001d901300be7408083a201c0174f8e830207ebe024008002a4006,
  0xf00ba7c7418108c5f01a0e80c8])))) (.fork (.fork (.tip (readPivot 232 463 1 4 []
  [0x3e03100800738001])) (.tip (readPivot 685 688 1 (-2) [0x1f817ce810102c8001]
  [0x3e02f80800abc001]))) (.tip (readPivot 545 547 1 (-4)
  [0x4202f8e820203f008405f3a0404047010808000c0003]
  [0x740641d03201000891d0188740c4040021800f00ba7c741810394003])))))))))

end KnightMoveScan

end Knot
