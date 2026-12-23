/-
Data of the scan of the diagram with 38 crossings, part 18.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data17

/-!
# Data of the scan of the counterexample, part 18

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 30 to 31 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 30. -/
noncomputable def step30 : Step where
  points := [56, 61]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1b7af1c04]))) (.fork (.tip ([0x1d7af1c04])) (.tip
    ([0x3c7af1c04])))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3a7af1c04]))) (.tip
    ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x3a7af1c04]))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x3c7af1c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04])))
    (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3c7af1c04])))) (.fork (.fork (.tip ([0x3c7af1c04]))
    (.tip ([0x1d7af1c04]))) (.tip ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip ([0x1b7af1c04]))
    (.tip ([0x3a7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork (.fork (.tip ([0x3c7af1c04])) (.tip
    ([0x3a7af1c04]))) (.tip ([0x3c7af1c04])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.fork (.tip ([0x3c7af1c04])) (.tip ([0x1d7af1c04]))))
    (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1b7af1c04]))) (.tip ([0x3c7af1c04])))) (.fork
    (.fork (.fork (.tip ([0x1d7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04]))) (.fork
    (.fork (.tip ([0x3a7af1c04])) (.tip ([0x1d7af1c04]))) (.tip ([0x3c7af1c04]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x3c7af1c04])))) (.fork (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x3c7af1c04]))) (.fork (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3a7af1c04]))) (.tip
    ([0x1b7af1c04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x3c7af1c04]))) (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3a7af1c04])))) (.fork (.fork (.tip
    ([0x3a7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x3c7af1c04]))) (.fork (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x1d7af1c04]))) (.tip ([0x3c7af1c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x1d7af1c04])))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x3c7af1c04])))) (.fork (.fork (.fork (.tip ([0x3a7af1c04])) (.tip ([0x3a7af1c04]))) (.tip
    ([0x1b7af1c04]))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1d7af1c04]))) (.tip
    ([0x1b7af1c04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d7af1c04])) (.tip
    ([0x1b7af1c04]))) (.fork (.tip ([0x3a7af1c04])) (.tip ([0x3c7af1c04])))) (.fork (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04])))) (.fork (.fork (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x1b7af1c04]))) (.tip ([0x3c7af1c04]))) (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x1b7af1c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x1d7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x1d7af1c04])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1b7af1c04]))) (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x3c7af1c04])))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x3c7af1c04]))) (.tip ([0x3c7af1c04])))) (.fork (.fork (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x3a7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork (.fork (.tip ([0x3c7af1c04])) (.tip
    ([0x3c7af1c04]))) (.tip ([0x1b7af1c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7af1c04]))
    (.tip ([0x3c7af1c04]))) (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1d7af1c04])))) (.fork (.fork
    (.tip ([0x3c7af1c04])) (.tip ([0x1d7af1c04]))) (.tip ([0x1b7af1c04])))) (.fork (.fork (.fork
    (.tip ([0x3a7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork (.fork (.tip
    ([0x3a7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x1b7af1c04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3c7af1c04])) (.tip ([0x1d7af1c04]))) (.fork (.tip ([0x3c7af1c04])) (.tip
    ([0x1d7af1c04])))) (.fork (.fork (.tip ([0x3a7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x3c7af1c04])))) (.fork (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x3c7af1c04]))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1d7af1c04]))) (.tip
    ([0x3a7af1c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04])))
    (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1d7af1c04])))) (.fork (.fork (.tip ([0x1b7af1c04]))
    (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04])))) (.fork (.fork (.fork (.tip ([0x3c7af1c04]))
    (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04]))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x3a7af1c04]))) (.tip ([0x1b7af1c04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3a7af1c04]))) (.fork (.tip ([0x3c7af1c04])) (.tip ([0x1d7af1c04]))))
    (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x3c7af1c04])))) (.fork
    (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork
    (.fork (.tip ([0x3c7af1c04])) (.tip ([0x1d7af1c04]))) (.tip ([0x1b7af1c04]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1d7af1c04]))) (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x3c7af1c04])))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x1b7af1c04]))) (.fork (.fork (.tip ([0x3a7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x1b7af1c04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d7af1c04])) (.tip
    ([0x1d7af1c04]))) (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1d7af1c04])))) (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x1b7af1c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d7af1c04])) (.tip ([0x1b7af1c04]))) (.tip ([0x3c7af1c04]))) (.fork (.fork (.tip
    ([0x3a7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04]))) (.fork (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x3c7af1c04]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1b7af1c04]))) (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x3a7af1c04])))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x3a7af1c04]))) (.tip ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip ([0x3c7af1c04])) (.tip
    ([0x3c7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x3c7af1c04]))) (.tip ([0x1b7af1c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7af1c04]))
    (.tip ([0x3c7af1c04]))) (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3c7af1c04])))) (.fork (.fork
    (.tip ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x1b7af1c04])))) (.fork (.fork (.fork
    (.tip ([0x3a7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x3a7af1c04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x1d7af1c04])))) (.fork (.fork (.tip ([0x3a7af1c04])) (.tip ([0x3a7af1c04]))) (.tip
    ([0x3c7af1c04])))) (.fork (.fork (.fork (.tip ([0x1d7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x3c7af1c04]))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1d7af1c04]))) (.tip
    ([0x3c7af1c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3c7af1c04])))
    (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3a7af1c04])))) (.fork (.fork (.tip ([0x3c7af1c04]))
    (.tip ([0x3a7af1c04]))) (.tip ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip ([0x3c7af1c04]))
    (.tip ([0x3a7af1c04]))) (.tip ([0x3c7af1c04]))) (.fork (.fork (.tip ([0x3c7af1c04])) (.tip
    ([0x3c7af1c04]))) (.tip ([0x1b7af1c04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.fork (.tip ([0x3c7af1c04])) (.tip ([0x1d7af1c04]))))
    (.fork (.fork (.tip ([0x3a7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x1b7af1c04])))) (.fork
    (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork
    (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1d7af1c04]))) (.tip ([0x3c7af1c04]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3a7af1c04]))) (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x1d7af1c04])))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x1b7af1c04]))) (.fork (.fork (.tip ([0x3c7af1c04])) (.tip ([0x1d7af1c04]))) (.tip
    ([0x1b7af1c04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d7af1c04])) (.tip
    ([0x3c7af1c04]))) (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04])))) (.fork (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip
    ([0x3a7af1c04])) (.tip ([0x1b7af1c04]))) (.tip ([0x3c7af1c04]))) (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d7af1c04])) (.tip ([0x1b7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork (.fork (.tip
    ([0x3a7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x3c7af1c04])))) (.fork (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1b7af1c04]))) (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x3c7af1c04])))) (.fork (.fork (.tip ([0x3a7af1c04])) (.tip
    ([0x3c7af1c04]))) (.tip ([0x3c7af1c04])))) (.fork (.fork (.fork (.tip ([0x3c7af1c04])) (.tip
    ([0x3a7af1c04]))) (.tip ([0x3c7af1c04]))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x1d7af1c04]))) (.tip ([0x3c7af1c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7af1c04]))
    (.tip ([0x3c7af1c04]))) (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1d7af1c04])))) (.fork (.fork
    (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x3a7af1c04])))) (.fork (.fork (.fork
    (.tip ([0x3a7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3c7af1c04])) (.tip ([0x1d7af1c04]))) (.fork (.tip ([0x3a7af1c04])) (.tip
    ([0x1d7af1c04])))) (.fork (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x3c7af1c04])))) (.fork (.fork (.fork (.tip ([0x3c7af1c04])) (.tip ([0x1b7af1c04]))) (.tip
    ([0x1d7af1c04]))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x1b7af1c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1b7af1c04])))
    (.fork (.tip ([0x1b7af1c04])) (.tip ([0x1d7af1c04])))) (.fork (.fork (.tip ([0x3c7af1c04]))
    (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04])))) (.fork (.fork (.fork (.tip ([0x3c7af1c04]))
    (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04]))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x3a7af1c04]))) (.tip ([0x3c7af1c04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3a7af1c04]))))
    (.fork (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04])))) (.fork
    (.fork (.fork (.tip ([0x1d7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04]))) (.fork
    (.fork (.tip ([0x3c7af1c04])) (.tip ([0x1d7af1c04]))) (.tip ([0x1b7af1c04]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.fork (.tip ([0x1b7af1c04])) (.tip
    ([0x3c7af1c04])))) (.fork (.fork (.tip ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip ([0x3c7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x1b7af1c04]))) (.fork (.fork (.tip ([0x3a7af1c04])) (.tip ([0x3c7af1c04]))) (.tip
    ([0x3c7af1c04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d7af1c04])) (.tip
    ([0x3c7af1c04]))) (.fork (.tip ([0x3c7af1c04])) (.tip ([0x1d7af1c04])))) (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04])))) (.fork (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x1b7af1c04]))) (.fork (.fork (.tip
    ([0x3c7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x1b7af1c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3c7af1c04])) (.tip ([0x1b7af1c04]))) (.tip ([0x3a7af1c04]))) (.fork (.fork (.tip
    ([0x3a7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x1b7af1c04])))) (.fork (.fork (.fork (.tip
    ([0x1b7af1c04])) (.tip ([0x3c7af1c04]))) (.tip ([0x3c7af1c04]))) (.fork (.fork (.tip
    ([0x1d7af1c04])) (.tip ([0x3a7af1c04]))) (.tip ([0x1b7af1c04])))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1b7af5c04]))) (.fork
    (.tip ([0x1d7af5c04])) (.tip ([0x3d7af5c04])))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x3a7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork (.fork (.fork (.tip ([0x3d7af5c04])) (.tip
    ([0x3d7af5c04]))) (.tip ([0x3a7af5c04]))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x3d7af5c04]))) (.tip ([0x3d7af5c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7af5c04]))
    (.tip ([0x3d7af5c04]))) (.fork (.tip ([0x3d7af5c04])) (.tip ([0x3d7af5c04])))) (.fork (.fork
    (.tip ([0x3d7af5c04])) (.tip ([0x1d7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork (.fork (.fork
    (.tip ([0x1b7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x3d7af5c04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.fork (.tip ([0x3d7af5c04])) (.tip
    ([0x1d7af5c04])))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1b7af5c04]))) (.tip
    ([0x3d7af5c04])))) (.fork (.fork (.fork (.tip ([0x1d7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x3d7af5c04]))) (.fork (.fork (.tip ([0x3a7af5c04])) (.tip ([0x1d7af5c04]))) (.tip
    ([0x3d7af5c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04])))
    (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04])))) (.fork (.fork (.tip ([0x3d7af5c04]))
    (.tip ([0x3d7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork (.fork (.fork (.tip ([0x3d7af5c04]))
    (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04]))) (.fork (.fork (.tip ([0x3d7af5c04])) (.tip
    ([0x3a7af5c04]))) (.tip ([0x1b7af5c04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3a7af5c04]))))
    (.fork (.fork (.tip ([0x3a7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork
    (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x3d7af5c04]))) (.fork
    (.fork (.tip ([0x3d7af5c04])) (.tip ([0x1d7af5c04]))) (.tip ([0x3d7af5c04]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x1d7af5c04])))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x3d7af5c04])))) (.fork (.fork (.fork (.tip ([0x3a7af5c04])) (.tip ([0x3a7af5c04]))) (.tip
    ([0x1b7af5c04]))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1d7af5c04]))) (.tip
    ([0x1b7af5c04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d7af5c04])) (.tip
    ([0x1b7af5c04]))) (.fork (.tip ([0x3a7af5c04])) (.tip ([0x3d7af5c04])))) (.fork (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04])))) (.fork (.fork (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x1b7af5c04]))) (.tip ([0x3d7af5c04]))) (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x1b7af5c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork (.fork (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x1d7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x1d7af5c04])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1b7af5c04]))) (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x3d7af5c04])))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x3d7af5c04]))) (.tip ([0x3d7af5c04])))) (.fork (.fork (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x3a7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork (.fork (.tip ([0x3d7af5c04])) (.tip
    ([0x3d7af5c04]))) (.tip ([0x1b7af5c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7af5c04]))
    (.tip ([0x3d7af5c04]))) (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1d7af5c04])))) (.fork (.fork
    (.tip ([0x3d7af5c04])) (.tip ([0x1d7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork (.fork (.fork
    (.tip ([0x3a7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork (.fork (.tip
    ([0x3a7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x1b7af5c04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3d7af5c04])) (.tip ([0x1d7af5c04]))) (.fork (.tip ([0x3d7af5c04])) (.tip
    ([0x1d7af5c04])))) (.fork (.fork (.tip ([0x3a7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x3d7af5c04])))) (.fork (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x3d7af5c04]))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1d7af5c04]))) (.tip
    ([0x3a7af5c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04])))
    (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1d7af5c04])))) (.fork (.fork (.tip ([0x1b7af5c04]))
    (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04])))) (.fork (.fork (.fork (.tip ([0x3d7af5c04]))
    (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04]))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x3a7af5c04]))) (.tip ([0x1b7af5c04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3a7af5c04]))) (.fork (.tip ([0x3d7af5c04])) (.tip ([0x1d7af5c04]))))
    (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x3d7af5c04])))) (.fork
    (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork
    (.fork (.tip ([0x3d7af5c04])) (.tip ([0x1d7af5c04]))) (.tip ([0x1b7af5c04]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1d7af5c04]))) (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x3d7af5c04])))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x1b7af5c04])))) (.fork (.fork (.fork (.tip ([0x3d7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x1b7af5c04]))) (.fork (.fork (.tip ([0x3a7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x1b7af5c04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d7af5c04])) (.tip
    ([0x1d7af5c04]))) (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1d7af5c04])))) (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x1b7af5c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d7af5c04])) (.tip ([0x1b7af5c04]))) (.tip ([0x3d7af5c04]))) (.fork (.fork (.tip
    ([0x3a7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04]))) (.fork (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x3d7af5c04]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1b7af5c04]))) (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x3a7af5c04])))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x3a7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork (.fork (.fork (.tip ([0x3d7af5c04])) (.tip
    ([0x3d7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x3d7af5c04]))) (.tip ([0x1b7af5c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7af5c04]))
    (.tip ([0x3d7af5c04]))) (.fork (.tip ([0x3d7af5c04])) (.tip ([0x3d7af5c04])))) (.fork (.fork
    (.tip ([0x3d7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork (.fork (.fork
    (.tip ([0x3a7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x3a7af5c04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x1d7af5c04])))) (.fork (.fork (.tip ([0x3a7af5c04])) (.tip ([0x3a7af5c04]))) (.tip
    ([0x3d7af5c04])))) (.fork (.fork (.fork (.tip ([0x1d7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x3d7af5c04]))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1d7af5c04]))) (.tip
    ([0x3d7af5c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x3d7af5c04])) (.tip ([0x3d7af5c04])))
    (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3a7af5c04])))) (.fork (.fork (.tip ([0x3d7af5c04]))
    (.tip ([0x3a7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork (.fork (.fork (.tip ([0x3d7af5c04]))
    (.tip ([0x3a7af5c04]))) (.tip ([0x3d7af5c04]))) (.fork (.fork (.tip ([0x3d7af5c04])) (.tip
    ([0x3d7af5c04]))) (.tip ([0x1b7af5c04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.fork (.tip ([0x3d7af5c04])) (.tip ([0x1d7af5c04]))))
    (.fork (.fork (.tip ([0x3a7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork
    (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork
    (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1d7af5c04]))) (.tip ([0x3d7af5c04]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3a7af5c04]))) (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x1d7af5c04])))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x1b7af5c04])))) (.fork (.fork (.fork (.tip ([0x3d7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x1b7af5c04]))) (.fork (.fork (.tip ([0x3d7af5c04])) (.tip ([0x1d7af5c04]))) (.tip
    ([0x1b7af5c04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d7af5c04])) (.tip
    ([0x3d7af5c04]))) (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04])))) (.fork (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork (.fork (.fork (.tip
    ([0x3a7af5c04])) (.tip ([0x1b7af5c04]))) (.tip ([0x3d7af5c04]))) (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x1d7af5c04])) (.tip ([0x1b7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork (.fork (.tip
    ([0x3a7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x3d7af5c04])))) (.fork (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1b7af5c04]))) (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x3d7af5c04])))) (.fork (.fork (.tip ([0x3a7af5c04])) (.tip
    ([0x3d7af5c04]))) (.tip ([0x3d7af5c04])))) (.fork (.fork (.fork (.tip ([0x3d7af5c04])) (.tip
    ([0x3a7af5c04]))) (.tip ([0x3d7af5c04]))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x1d7af5c04]))) (.tip ([0x3d7af5c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7af5c04]))
    (.tip ([0x3d7af5c04]))) (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1d7af5c04])))) (.fork (.fork
    (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x3a7af5c04])))) (.fork (.fork (.fork
    (.tip ([0x3a7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3d7af5c04])) (.tip ([0x1d7af5c04]))) (.fork (.tip ([0x3a7af5c04])) (.tip
    ([0x1d7af5c04])))) (.fork (.fork (.tip ([0x3d7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x3d7af5c04])))) (.fork (.fork (.fork (.tip ([0x3d7af5c04])) (.tip ([0x1b7af5c04]))) (.tip
    ([0x1d7af5c04]))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x1b7af5c04]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1b7af5c04])))
    (.fork (.tip ([0x1b7af5c04])) (.tip ([0x1d7af5c04])))) (.fork (.fork (.tip ([0x3d7af5c04]))
    (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04])))) (.fork (.fork (.fork (.tip ([0x3d7af5c04]))
    (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04]))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x3a7af5c04]))) (.tip ([0x3d7af5c04]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.fork (.tip ([0x3d7af5c04])) (.tip ([0x3a7af5c04]))))
    (.fork (.fork (.tip ([0x3d7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04])))) (.fork
    (.fork (.fork (.tip ([0x1d7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04]))) (.fork
    (.fork (.tip ([0x3d7af5c04])) (.tip ([0x1d7af5c04]))) (.tip ([0x1b7af5c04]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x3d7af5c04])) (.tip ([0x3d7af5c04]))) (.fork (.tip ([0x1b7af5c04])) (.tip
    ([0x3d7af5c04])))) (.fork (.fork (.tip ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x1b7af5c04])))) (.fork (.fork (.fork (.tip ([0x3d7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x1b7af5c04]))) (.fork (.fork (.tip ([0x3a7af5c04])) (.tip ([0x3d7af5c04]))) (.tip
    ([0x3d7af5c04])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d7af5c04])) (.tip
    ([0x3d7af5c04]))) (.fork (.tip ([0x3d7af5c04])) (.tip ([0x1d7af5c04])))) (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04])))) (.fork (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x1b7af5c04]))) (.fork (.fork (.tip
    ([0x3d7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x1b7af5c04]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x3d7af5c04])) (.tip ([0x1b7af5c04]))) (.tip ([0x3a7af5c04]))) (.fork (.fork (.tip
    ([0x3a7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x1b7af5c04])))) (.fork (.fork (.fork (.tip
    ([0x1b7af5c04])) (.tip ([0x3d7af5c04]))) (.tip ([0x3d7af5c04]))) (.fork (.fork (.tip
    ([0x1d7af5c04])) (.tip ([0x3a7af5c04]))) (.tip ([0x1b7af5c04]))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 608)) (.fork (.tip 299) (.tip 930))) (.fork (.fork (.tip 146) (.tip 771)) (.tip 453)))
    (.fork (.fork (.fork (.tip 69) (.tip 689)) (.tip 375)) (.fork (.fork (.tip 221) (.tip 855))
    (.tip 531)))) (.fork (.fork (.fork (.fork (.tip 34) (.tip 647)) (.fork (.tip 340) (.tip 967)))
    (.fork (.fork (.tip 182) (.tip 813)) (.tip 495))) (.fork (.fork (.fork (.tip 106) (.tip 729))
    (.tip 415)) (.fork (.fork (.tip 259) (.tip 892)) (.tip 570))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 16) (.tip 627)) (.fork (.tip 321) (.tip 949))) (.fork (.fork (.tip 163) (.tip 791))
    (.tip 473))) (.fork (.fork (.fork (.tip 88) (.tip 708)) (.tip 394)) (.fork (.fork (.tip 241)
    (.tip 874)) (.tip 551)))) (.fork (.fork (.fork (.fork (.tip 51) (.tip 669)) (.fork (.tip 358)
    (.tip 987))) (.fork (.fork (.tip 201) (.tip 835)) (.tip 512))) (.fork (.fork (.fork (.tip 125)
    (.tip 749)) (.tip 431)) (.fork (.fork (.tip 279) (.tip 912)) (.tip 589)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 8) (.tip 616)) (.fork (.tip 310) (.tip 941))) (.fork (.fork
    (.tip 154) (.tip 781)) (.tip 463))) (.fork (.fork (.fork (.tip 80) (.tip 699)) (.tip 384))
    (.fork (.fork (.tip 230) (.tip 866)) (.tip 541)))) (.fork (.fork (.fork (.fork (.tip 42) (.tip
    659)) (.fork (.tip 350) (.tip 977))) (.fork (.fork (.tip 193) (.tip 823)) (.tip 503))) (.fork
    (.fork (.fork (.tip 114) (.tip 738)) (.tip 423)) (.fork (.fork (.tip 270) (.tip 902)) (.tip
    580))))) (.fork (.fork (.fork (.fork (.fork (.tip 26) (.tip 637)) (.fork (.tip 331) (.tip 957)))
    (.fork (.fork (.tip 172) (.tip 801)) (.tip 485))) (.fork (.fork (.fork (.tip 97) (.tip 719))
    (.tip 405)) (.fork (.fork (.tip 249) (.tip 883)) (.tip 561)))) (.fork (.fork (.fork (.fork (.tip
    60) (.tip 680)) (.tip 366)) (.fork (.fork (.tip 212) (.tip 846)) (.tip 522))) (.fork (.fork
    (.fork (.tip 137) (.tip 760)) (.tip 443)) (.fork (.fork (.tip 289) (.tip 921)) (.tip 598)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip 612)) (.fork (.tip 304) (.tip
    935))) (.fork (.fork (.tip 150) (.tip 775)) (.tip 457))) (.fork (.fork (.fork (.tip 75) (.tip
    695)) (.tip 379)) (.fork (.fork (.tip 225) (.tip 861)) (.tip 536)))) (.fork (.fork (.fork (.fork
    (.tip 38) (.tip 653)) (.fork (.tip 346) (.tip 973))) (.fork (.fork (.tip 188) (.tip 818)) (.tip
    499))) (.fork (.fork (.fork (.tip 110) (.tip 733)) (.tip 419)) (.fork (.fork (.tip 265) (.tip
    896)) (.tip 575))))) (.fork (.fork (.fork (.fork (.fork (.tip 20) (.tip 633)) (.fork (.tip 326)
    (.tip 953))) (.fork (.fork (.tip 167) (.tip 795)) (.tip 479))) (.fork (.fork (.fork (.tip 92)
    (.tip 714)) (.tip 400)) (.fork (.fork (.tip 245) (.tip 878)) (.tip 557)))) (.fork (.fork (.fork
    (.fork (.tip 56) (.tip 675)) (.fork (.tip 362) (.tip 992))) (.fork (.fork (.tip 207) (.tip 840))
    (.tip 516))) (.fork (.fork (.fork (.tip 131) (.tip 754)) (.tip 437)) (.fork (.fork (.tip 285)
    (.tip 917)) (.tip 593)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 622))
    (.fork (.tip 315) (.tip 945))) (.fork (.fork (.tip 158) (.tip 786)) (.tip 467))) (.fork (.fork
    (.fork (.tip 84) (.tip 703)) (.tip 389)) (.fork (.fork (.tip 235) (.tip 870)) (.tip 547))))
    (.fork (.fork (.fork (.fork (.tip 46) (.tip 664)) (.fork (.tip 354) (.tip 981))) (.fork (.fork
    (.tip 197) (.tip 829)) (.tip 508))) (.fork (.fork (.fork (.tip 119) (.tip 743)) (.tip 427))
    (.fork (.fork (.tip 275) (.tip 906)) (.tip 584))))) (.fork (.fork (.fork (.fork (.fork (.tip 30)
    (.tip 642)) (.fork (.tip 335) (.tip 963))) (.fork (.fork (.tip 178) (.tip 807)) (.tip 490)))
    (.fork (.fork (.fork (.tip 102) (.tip 723)) (.tip 411)) (.fork (.fork (.tip 253) (.tip 888))
    (.tip 566)))) (.fork (.fork (.fork (.fork (.tip 64) (.tip 685)) (.tip 370)) (.fork (.fork (.tip
    217) (.tip 850)) (.tip 527))) (.fork (.fork (.fork (.tip 142) (.tip 765)) (.tip 447)) (.fork
    (.fork (.tip 294) (.tip 926)) (.tip 603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 2) (.tip 610)) (.fork (.tip 301) (.tip 933))) (.fork (.fork (.tip 148) (.tip 773))
    (.tip 455))) (.fork (.fork (.fork (.tip 72) (.tip 692)) (.tip 377)) (.fork (.fork (.tip 223)
    (.tip 858)) (.tip 534)))) (.fork (.fork (.fork (.fork (.tip 36) (.tip 650)) (.fork (.tip 343)
    (.tip 970))) (.fork (.fork (.tip 185) (.tip 815)) (.tip 497))) (.fork (.fork (.fork (.tip 108)
    (.tip 731)) (.tip 417)) (.fork (.fork (.tip 262) (.tip 894)) (.tip 573))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 18) (.tip 630)) (.fork (.tip 324) (.tip 951))) (.fork (.fork (.tip 165)
    (.tip 793)) (.tip 476))) (.fork (.fork (.fork (.tip 90) (.tip 711)) (.tip 397)) (.fork (.fork
    (.tip 243) (.tip 876)) (.tip 554)))) (.fork (.fork (.fork (.fork (.tip 53) (.tip 672)) (.fork
    (.tip 360) (.tip 990))) (.fork (.fork (.tip 204) (.tip 838)) (.tip 514))) (.fork (.fork (.fork
    (.tip 128) (.tip 752)) (.tip 434)) (.fork (.fork (.tip 282) (.tip 914)) (.tip 591)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip 619)) (.fork (.tip 312) (.tip 943))) (.fork
    (.fork (.tip 156) (.tip 783)) (.tip 465))) (.fork (.fork (.fork (.tip 82) (.tip 701)) (.tip
    387)) (.fork (.fork (.tip 233) (.tip 868)) (.tip 544)))) (.fork (.fork (.fork (.fork (.tip 44)
    (.tip 662)) (.fork (.tip 352) (.tip 979))) (.fork (.fork (.tip 195) (.tip 826)) (.tip 506)))
    (.fork (.fork (.fork (.tip 116) (.tip 740)) (.tip 425)) (.fork (.fork (.tip 272) (.tip 904))
    (.tip 582))))) (.fork (.fork (.fork (.fork (.fork (.tip 28) (.tip 639)) (.fork (.tip 333) (.tip
    960))) (.fork (.fork (.tip 175) (.tip 804)) (.tip 488))) (.fork (.fork (.fork (.tip 100) (.tip
    721)) (.tip 408)) (.fork (.fork (.tip 251) (.tip 885)) (.tip 563)))) (.fork (.fork (.fork (.fork
    (.tip 62) (.tip 683)) (.tip 368)) (.fork (.fork (.tip 215) (.tip 848)) (.tip 524))) (.fork
    (.fork (.fork (.tip 140) (.tip 762)) (.tip 445)) (.fork (.fork (.tip 291) (.tip 923)) (.tip
    600))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 614)) (.fork (.tip
    307) (.tip 938))) (.fork (.fork (.tip 152) (.tip 778)) (.tip 460))) (.fork (.fork (.fork (.tip
    77) (.tip 697)) (.tip 381)) (.fork (.fork (.tip 228) (.tip 864)) (.tip 538)))) (.fork (.fork
    (.fork (.fork (.tip 40) (.tip 656)) (.fork (.tip 348) (.tip 975))) (.fork (.fork (.tip 191)
    (.tip 820)) (.tip 501))) (.fork (.fork (.fork (.tip 112) (.tip 736)) (.tip 421)) (.fork (.fork
    (.tip 267) (.tip 899)) (.tip 577))))) (.fork (.fork (.fork (.fork (.fork (.tip 23) (.tip 635))
    (.fork (.tip 329) (.tip 955))) (.fork (.fork (.tip 169) (.tip 798)) (.tip 482))) (.fork (.fork
    (.fork (.tip 94) (.tip 717)) (.tip 403)) (.fork (.fork (.tip 247) (.tip 880)) (.tip 559))))
    (.fork (.fork (.fork (.fork (.tip 58) (.tip 678)) (.fork (.tip 364) (.tip 994))) (.fork (.fork
    (.tip 209) (.tip 843)) (.tip 519))) (.fork (.fork (.fork (.tip 134) (.tip 757)) (.tip 440))
    (.fork (.fork (.tip 287) (.tip 919)) (.tip 595)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 14) (.tip 624)) (.fork (.tip 318) (.tip 947))) (.fork (.fork (.tip 160) (.tip 788)) (.tip
    470))) (.fork (.fork (.fork (.tip 86) (.tip 705)) (.tip 391)) (.fork (.fork (.tip 238) (.tip
    872)) (.tip 549)))) (.fork (.fork (.fork (.fork (.tip 48) (.tip 666)) (.fork (.tip 356) (.tip
    984))) (.fork (.fork (.tip 199) (.tip 832)) (.tip 510))) (.fork (.fork (.fork (.tip 122) (.tip
    746)) (.tip 429)) (.fork (.fork (.tip 277) (.tip 909)) (.tip 586))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 32) (.tip 644)) (.fork (.tip 337) (.tip 965))) (.fork (.fork (.tip 180)
    (.tip 810)) (.tip 492))) (.fork (.fork (.fork (.tip 104) (.tip 726)) (.tip 413)) (.fork (.fork
    (.tip 256) (.tip 890)) (.tip 568)))) (.fork (.fork (.fork (.fork (.tip 66) (.tip 687)) (.tip
    373)) (.fork (.fork (.tip 219) (.tip 853)) (.tip 529))) (.fork (.fork (.fork (.tip 144) (.tip
    768)) (.tip 450)) (.fork (.fork (.tip 297) (.tip 928)) (.tip 606))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip 609)) (.fork (.tip 300) (.tip 931)))
    (.fork (.fork (.tip 147) (.tip 772)) (.tip 454))) (.fork (.fork (.fork (.tip 70) (.tip 690))
    (.tip 376)) (.fork (.fork (.tip 222) (.tip 856)) (.tip 532)))) (.fork (.fork (.fork (.fork (.tip
    35) (.tip 648)) (.fork (.tip 341) (.tip 968))) (.fork (.fork (.tip 183) (.tip 814)) (.tip 496)))
    (.fork (.fork (.fork (.tip 107) (.tip 730)) (.tip 416)) (.fork (.fork (.tip 260) (.tip 893))
    (.tip 571))))) (.fork (.fork (.fork (.fork (.fork (.tip 17) (.tip 628)) (.fork (.tip 322) (.tip
    950))) (.fork (.fork (.tip 164) (.tip 792)) (.tip 474))) (.fork (.fork (.fork (.tip 89) (.tip
    709)) (.tip 395)) (.fork (.fork (.tip 242) (.tip 875)) (.tip 552)))) (.fork (.fork (.fork (.fork
    (.tip 52) (.tip 670)) (.fork (.tip 359) (.tip 988))) (.fork (.fork (.tip 202) (.tip 836)) (.tip
    513))) (.fork (.fork (.fork (.tip 126) (.tip 750)) (.tip 432)) (.fork (.fork (.tip 280) (.tip
    913)) (.tip 590)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 617)) (.fork
    (.tip 311) (.tip 942))) (.fork (.fork (.tip 155) (.tip 782)) (.tip 464))) (.fork (.fork (.fork
    (.tip 81) (.tip 700)) (.tip 385)) (.fork (.fork (.tip 231) (.tip 867)) (.tip 542)))) (.fork
    (.fork (.fork (.fork (.tip 43) (.tip 660)) (.fork (.tip 351) (.tip 978))) (.fork (.fork (.tip
    194) (.tip 824)) (.tip 504))) (.fork (.fork (.fork (.tip 115) (.tip 739)) (.tip 424)) (.fork
    (.fork (.tip 271) (.tip 903)) (.tip 581))))) (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip
    638)) (.fork (.tip 332) (.tip 958))) (.fork (.fork (.tip 173) (.tip 802)) (.tip 486))) (.fork
    (.fork (.fork (.tip 98) (.tip 720)) (.tip 406)) (.fork (.fork (.tip 250) (.tip 884)) (.tip
    562)))) (.fork (.fork (.fork (.fork (.tip 61) (.tip 681)) (.tip 367)) (.fork (.fork (.tip 213)
    (.tip 847)) (.tip 523))) (.fork (.fork (.fork (.tip 138) (.tip 761)) (.tip 444)) (.fork (.fork
    (.tip 290) (.tip 922)) (.tip 599))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    5) (.tip 613)) (.fork (.tip 305) (.tip 936))) (.fork (.fork (.tip 151) (.tip 776)) (.tip 458)))
    (.fork (.fork (.fork (.tip 76) (.tip 696)) (.tip 380)) (.fork (.fork (.tip 226) (.tip 862))
    (.tip 537)))) (.fork (.fork (.fork (.fork (.tip 39) (.tip 654)) (.fork (.tip 347) (.tip 974)))
    (.fork (.fork (.tip 189) (.tip 819)) (.tip 500))) (.fork (.fork (.fork (.tip 111) (.tip 734))
    (.tip 420)) (.fork (.fork (.tip 266) (.tip 897)) (.tip 576))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 21) (.tip 634)) (.fork (.tip 327) (.tip 954))) (.fork (.fork (.tip 168) (.tip 796))
    (.tip 480))) (.fork (.fork (.fork (.tip 93) (.tip 715)) (.tip 401)) (.fork (.fork (.tip 246)
    (.tip 879)) (.tip 558)))) (.fork (.fork (.fork (.fork (.tip 57) (.tip 676)) (.fork (.tip 363)
    (.tip 993))) (.fork (.fork (.tip 208) (.tip 841)) (.tip 517))) (.fork (.fork (.fork (.tip 132)
    (.tip 755)) (.tip 438)) (.fork (.fork (.tip 286) (.tip 918)) (.tip 594)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 13) (.tip 623)) (.fork (.tip 316) (.tip 946))) (.fork (.fork
    (.tip 159) (.tip 787)) (.tip 468))) (.fork (.fork (.fork (.tip 85) (.tip 704)) (.tip 390))
    (.fork (.fork (.tip 236) (.tip 871)) (.tip 548)))) (.fork (.fork (.fork (.fork (.tip 47) (.tip
    665)) (.fork (.tip 355) (.tip 982))) (.fork (.fork (.tip 198) (.tip 830)) (.tip 509))) (.fork
    (.fork (.fork (.tip 120) (.tip 744)) (.tip 428)) (.fork (.fork (.tip 276) (.tip 907)) (.tip
    585))))) (.fork (.fork (.fork (.fork (.fork (.tip 31) (.tip 643)) (.fork (.tip 336) (.tip 964)))
    (.fork (.fork (.tip 179) (.tip 808)) (.tip 491))) (.fork (.fork (.fork (.tip 103) (.tip 724))
    (.tip 412)) (.fork (.fork (.tip 254) (.tip 889)) (.tip 567)))) (.fork (.fork (.fork (.fork (.tip
    65) (.tip 686)) (.tip 371)) (.fork (.fork (.tip 218) (.tip 851)) (.tip 528))) (.fork (.fork
    (.fork (.tip 143) (.tip 766)) (.tip 448)) (.fork (.fork (.tip 295) (.tip 927)) (.tip 604))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 611)) (.fork (.tip 302)
    (.tip 934))) (.fork (.fork (.tip 149) (.tip 774)) (.tip 456))) (.fork (.fork (.fork (.tip 73)
    (.tip 693)) (.tip 378)) (.fork (.fork (.tip 224) (.tip 859)) (.tip 535)))) (.fork (.fork (.fork
    (.fork (.tip 37) (.tip 651)) (.fork (.tip 344) (.tip 971))) (.fork (.fork (.tip 186) (.tip 816))
    (.tip 498))) (.fork (.fork (.fork (.tip 109) (.tip 732)) (.tip 418)) (.fork (.fork (.tip 263)
    (.tip 895)) (.tip 574))))) (.fork (.fork (.fork (.fork (.fork (.tip 19) (.tip 631)) (.fork (.tip
    325) (.tip 952))) (.fork (.fork (.tip 166) (.tip 794)) (.tip 477))) (.fork (.fork (.fork (.tip
    91) (.tip 712)) (.tip 398)) (.fork (.fork (.tip 244) (.tip 877)) (.tip 555)))) (.fork (.fork
    (.fork (.fork (.tip 54) (.tip 673)) (.fork (.tip 361) (.tip 991))) (.fork (.fork (.tip 205)
    (.tip 839)) (.tip 515))) (.fork (.fork (.fork (.tip 129) (.tip 753)) (.tip 435)) (.fork (.fork
    (.tip 283) (.tip 915)) (.tip 592)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 11) (.tip
    620)) (.fork (.tip 313) (.tip 944))) (.fork (.fork (.tip 157) (.tip 784)) (.tip 466))) (.fork
    (.fork (.fork (.tip 83) (.tip 702)) (.tip 388)) (.fork (.fork (.tip 234) (.tip 869)) (.tip
    545)))) (.fork (.fork (.fork (.fork (.tip 45) (.tip 663)) (.fork (.tip 353) (.tip 980))) (.fork
    (.fork (.tip 196) (.tip 827)) (.tip 507))) (.fork (.fork (.fork (.tip 117) (.tip 741)) (.tip
    426)) (.fork (.fork (.tip 273) (.tip 905)) (.tip 583))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 29) (.tip 640)) (.fork (.tip 334) (.tip 961))) (.fork (.fork (.tip 176) (.tip 805)) (.tip
    489))) (.fork (.fork (.fork (.tip 101) (.tip 722)) (.tip 409)) (.fork (.fork (.tip 252) (.tip
    886)) (.tip 564)))) (.fork (.fork (.fork (.fork (.tip 63) (.tip 684)) (.tip 369)) (.fork (.fork
    (.tip 216) (.tip 849)) (.tip 525))) (.fork (.fork (.fork (.tip 141) (.tip 763)) (.tip 446))
    (.fork (.fork (.tip 292) (.tip 924)) (.tip 601))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 7) (.tip 615)) (.fork (.tip 308) (.tip 939))) (.fork (.fork (.tip 153) (.tip 779))
    (.tip 461))) (.fork (.fork (.fork (.tip 78) (.tip 698)) (.tip 382)) (.fork (.fork (.tip 229)
    (.tip 865)) (.tip 539)))) (.fork (.fork (.fork (.fork (.tip 41) (.tip 657)) (.fork (.tip 349)
    (.tip 976))) (.fork (.fork (.tip 192) (.tip 821)) (.tip 502))) (.fork (.fork (.fork (.tip 113)
    (.tip 737)) (.tip 422)) (.fork (.fork (.tip 268) (.tip 900)) (.tip 578))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 24) (.tip 636)) (.fork (.tip 330) (.tip 956))) (.fork (.fork (.tip 170)
    (.tip 799)) (.tip 483))) (.fork (.fork (.fork (.tip 95) (.tip 718)) (.tip 404)) (.fork (.fork
    (.tip 248) (.tip 881)) (.tip 560)))) (.fork (.fork (.fork (.fork (.tip 59) (.tip 679)) (.fork
    (.tip 365) (.tip 995))) (.fork (.fork (.tip 210) (.tip 844)) (.tip 520))) (.fork (.fork (.fork
    (.tip 135) (.tip 758)) (.tip 441)) (.fork (.fork (.tip 288) (.tip 920)) (.tip 596)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 625)) (.fork (.tip 319) (.tip 948))) (.fork
    (.fork (.tip 161) (.tip 789)) (.tip 471))) (.fork (.fork (.fork (.tip 87) (.tip 706)) (.tip
    392)) (.fork (.fork (.tip 239) (.tip 873)) (.tip 550)))) (.fork (.fork (.fork (.fork (.tip 49)
    (.tip 667)) (.fork (.tip 357) (.tip 985))) (.fork (.fork (.tip 200) (.tip 833)) (.tip 511)))
    (.fork (.fork (.fork (.tip 123) (.tip 747)) (.tip 430)) (.fork (.fork (.tip 278) (.tip 910))
    (.tip 587))))) (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 645)) (.fork (.tip 338) (.tip
    966))) (.fork (.fork (.tip 181) (.tip 811)) (.tip 493))) (.fork (.fork (.fork (.tip 105) (.tip
    727)) (.tip 414)) (.fork (.fork (.tip 257) (.tip 891)) (.tip 569)))) (.fork (.fork (.fork (.fork
    (.tip 67) (.tip 688)) (.tip 374)) (.fork (.fork (.tip 220) (.tip 854)) (.tip 530))) (.fork
    (.fork (.fork (.tip 145) (.tip 769)) (.tip 451)) (.fork (.fork (.tip 298) (.tip 929)) (.tip
    607)))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 6912)) (.fork (.tip 3552) (.tip 10208))) (.fork (.fork (.tip 1824) (.tip
    8624)) (.fork (.tip 5248) (.tip 11840)))) (.fork (.fork (.fork (.tip 960) (.tip 7760)) (.fork
    (.tip 4337) (.tip 10976))) (.fork (.fork (.tip 2672) (.tip 9424)) (.fork (.tip 6096) (.tip
    12704))))) (.fork (.fork (.fork (.fork (.tip 480) (.tip 7328)) (.fork (.tip 3952) (.tip 10609)))
    (.fork (.fork (.tip 2272) (.tip 8992)) (.fork (.tip 5648) (.tip 12256)))) (.fork (.fork (.fork
    (.tip 1393) (.tip 8192)) (.fork (.tip 4768) (.tip 11360))) (.fork (.fork (.tip 3120) (.tip
    9824)) (.fork (.tip 6480) (.tip 13120)))))) (.fork (.fork (.fork (.fork (.fork (.tip 256) (.tip
    7120)) (.fork (.tip 3744) (.tip 10416))) (.fork (.fork (.tip 2016) (.tip 8800)) (.fork (.tip
    5440) (.tip 12032)))) (.fork (.fork (.fork (.tip 1152) (.tip 7984)) (.fork (.tip 4560) (.tip
    11168))) (.fork (.fork (.tip 2896) (.tip 9616)) (.fork (.tip 6288) (.tip 12912))))) (.fork
    (.fork (.fork (.fork (.tip 736) (.tip 7536)) (.fork (.tip 4160) (.tip 10800))) (.fork (.fork
    (.tip 2480) (.tip 9200)) (.fork (.tip 5904) (.tip 12464)))) (.fork (.fork (.fork (.tip 1632)
    (.tip 8416)) (.fork (.tip 5024) (.tip 11616))) (.fork (.fork (.tip 3313) (.tip 10016)) (.tip
    6672)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 128) (.tip 7024)) (.fork (.tip 3633)
    (.tip 10320))) (.fork (.fork (.tip 1905) (.tip 8720)) (.fork (.tip 5360) (.tip 11936)))) (.fork
    (.fork (.fork (.tip 1056) (.tip 7872)) (.fork (.tip 4433) (.tip 11072))) (.fork (.fork (.tip
    2800) (.tip 9520)) (.fork (.tip 6192) (.tip 12816))))) (.fork (.fork (.fork (.fork (.tip 608)
    (.tip 7440)) (.fork (.tip 4049) (.tip 10704))) (.fork (.fork (.tip 2384) (.tip 9088)) (.fork
    (.tip 5776) (.tip 12368)))) (.fork (.fork (.fork (.tip 1504) (.tip 8320)) (.fork (.tip 4896)
    (.tip 11488))) (.fork (.fork (.tip 3217) (.tip 9936)) (.tip 6560))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 368) (.tip 7232)) (.fork (.tip 3856) (.tip 10512))) (.fork (.fork (.tip
    2144) (.tip 8896)) (.fork (.tip 5536) (.tip 12144)))) (.fork (.fork (.fork (.tip 1280) (.tip
    8096)) (.fork (.tip 4656) (.tip 11280))) (.fork (.fork (.tip 2992) (.tip 9713)) (.fork (.tip
    6385) (.tip 13024))))) (.fork (.fork (.fork (.fork (.tip 832) (.tip 7648)) (.fork (.tip 4256)
    (.tip 10896))) (.fork (.fork (.tip 2577) (.tip 9296)) (.fork (.tip 5984) (.tip 12592)))) (.fork
    (.fork (.fork (.tip 1744) (.tip 8497)) (.fork (.tip 5136) (.tip 11712))) (.fork (.fork (.tip
    3440) (.tip 10112)) (.tip 6800))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 64)
    (.tip 6976)) (.fork (.tip 3600) (.tip 10256))) (.fork (.fork (.tip 1872) (.tip 8672)) (.fork
    (.tip 5296) (.tip 11888)))) (.fork (.fork (.fork (.tip 1009) (.tip 7808)) (.fork (.tip 4384)
    (.tip 11024))) (.fork (.fork (.tip 2736) (.tip 9472)) (.fork (.tip 6129) (.tip 12752))))) (.fork
    (.fork (.fork (.fork (.tip 544) (.tip 7376)) (.fork (.tip 4016) (.tip 10656))) (.fork (.fork
    (.tip 2320) (.tip 9040)) (.fork (.tip 5712) (.tip 12305)))) (.fork (.fork (.fork (.tip 1440)
    (.tip 8256)) (.fork (.tip 4832) (.tip 11424))) (.fork (.fork (.tip 3168) (.tip 9888)) (.tip
    6513))))) (.fork (.fork (.fork (.fork (.fork (.tip 320) (.tip 7184)) (.fork (.tip 3792) (.tip
    10464))) (.fork (.fork (.tip 2080) (.tip 8848)) (.fork (.tip 5488) (.tip 12081)))) (.fork (.fork
    (.fork (.tip 1216) (.tip 8048)) (.fork (.tip 4608) (.tip 11217))) (.fork (.fork (.tip 2944)
    (.tip 9680)) (.fork (.tip 6352) (.tip 12976))))) (.fork (.fork (.fork (.fork (.tip 784) (.tip
    7600)) (.fork (.tip 4208) (.tip 10848))) (.fork (.fork (.tip 2528) (.tip 9248)) (.fork (.tip
    5937) (.tip 12528)))) (.fork (.fork (.fork (.tip 1696) (.tip 8464)) (.fork (.tip 5073) (.tip
    11664))) (.fork (.fork (.tip 3376) (.tip 10065)) (.tip 6736)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 192) (.tip 7072)) (.fork (.tip 3696) (.tip 10353))) (.fork (.fork (.tip
    1952) (.tip 8753)) (.fork (.tip 5393) (.tip 11985)))) (.fork (.fork (.fork (.tip 1104) (.tip
    7921)) (.fork (.tip 4496) (.tip 11120))) (.fork (.fork (.tip 2848) (.tip 9553)) (.fork (.tip
    6240) (.tip 12849))))) (.fork (.fork (.fork (.fork (.tip 672) (.tip 7473)) (.fork (.tip 4112)
    (.tip 10737))) (.fork (.fork (.tip 2432) (.tip 9136)) (.fork (.tip 5840) (.tip 12401)))) (.fork
    (.fork (.fork (.tip 1568) (.tip 8368)) (.fork (.tip 4960) (.tip 11552))) (.fork (.fork (.tip
    3280) (.tip 9969)) (.tip 6624))))) (.fork (.fork (.fork (.fork (.fork (.tip 416) (.tip 7281))
    (.fork (.tip 3889) (.tip 10576))) (.fork (.fork (.tip 2208) (.tip 8945)) (.fork (.tip 5584)
    (.tip 12208)))) (.fork (.fork (.fork (.tip 1344) (.tip 8144)) (.fork (.tip 4704) (.tip 11313)))
    (.fork (.fork (.tip 3056) (.tip 9776)) (.fork (.tip 6432) (.tip 13072))))) (.fork (.fork (.fork
    (.fork (.tip 896) (.tip 7697)) (.fork (.tip 4304) (.tip 10929))) (.fork (.fork (.tip 2624) (.tip
    9360)) (.fork (.tip 6032) (.tip 12656)))) (.fork (.fork (.fork (.tip 1777) (.tip 8560)) (.fork
    (.tip 5200) (.tip 11776))) (.fork (.fork (.tip 3504) (.tip 10161)) (.tip 6848)))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip 6944)) (.fork (.tip 3569) (.tip
    10225))) (.fork (.fork (.tip 1841) (.tip 8640)) (.fork (.tip 5265) (.tip 11857)))) (.fork (.fork
    (.fork (.tip 992) (.tip 7792)) (.fork (.tip 4368) (.tip 10993))) (.fork (.fork (.tip 2704) (.tip
    9456)) (.fork (.tip 6112) (.tip 12721))))) (.fork (.fork (.fork (.fork (.tip 512) (.tip 7345))
    (.fork (.tip 3984) (.tip 10640))) (.fork (.fork (.tip 2289) (.tip 9009)) (.fork (.tip 5680)
    (.tip 12288)))) (.fork (.fork (.fork (.tip 1424) (.tip 8224)) (.fork (.tip 4800) (.tip 11392)))
    (.fork (.fork (.tip 3152) (.tip 9856)) (.fork (.tip 6496) (.tip 13152)))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 288) (.tip 7152)) (.fork (.tip 3761) (.tip 10432))) (.fork (.fork (.tip
    2048) (.tip 8817)) (.fork (.tip 5457) (.tip 12064)))) (.fork (.fork (.fork (.tip 1184) (.tip
    8016)) (.fork (.tip 4592) (.tip 11200))) (.fork (.fork (.tip 2928) (.tip 9648)) (.fork (.tip
    6320) (.tip 12944))))) (.fork (.fork (.fork (.fork (.tip 753) (.tip 7568)) (.fork (.tip 4177)
    (.tip 10816))) (.fork (.fork (.tip 2496) (.tip 9232)) (.fork (.tip 5920) (.tip 12496)))) (.fork
    (.fork (.fork (.tip 1664) (.tip 8433)) (.fork (.tip 5056) (.tip 11633))) (.fork (.fork (.tip
    3344) (.tip 10048)) (.tip 6704)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip
    7040)) (.fork (.tip 3664) (.tip 10336))) (.fork (.fork (.tip 1936) (.tip 8736)) (.fork (.tip
    5376) (.tip 11968)))) (.fork (.fork (.fork (.tip 1073) (.tip 7904)) (.fork (.tip 4464) (.tip
    11089))) (.fork (.fork (.tip 2832) (.tip 9536)) (.fork (.tip 6224) (.tip 12832))))) (.fork
    (.fork (.fork (.fork (.tip 640) (.tip 7456)) (.fork (.tip 4080) (.tip 10720))) (.fork (.fork
    (.tip 2416) (.tip 9105)) (.fork (.tip 5808) (.tip 12384)))) (.fork (.fork (.fork (.tip 1536)
    (.tip 8337)) (.fork (.tip 4928) (.tip 11520))) (.fork (.fork (.tip 3248) (.tip 9952)) (.tip
    6592))))) (.fork (.fork (.fork (.fork (.fork (.tip 384) (.tip 7264)) (.fork (.tip 3872) (.tip
    10544))) (.fork (.fork (.tip 2176) (.tip 8928)) (.fork (.tip 5553) (.tip 12176)))) (.fork (.fork
    (.fork (.tip 1312) (.tip 8113)) (.fork (.tip 4672) (.tip 11296))) (.fork (.fork (.tip 3024)
    (.tip 9744)) (.fork (.tip 6416) (.tip 13041))))) (.fork (.fork (.fork (.fork (.tip 864) (.tip
    7680)) (.fork (.tip 4273) (.tip 10912))) (.fork (.fork (.tip 2608) (.tip 9328)) (.fork (.tip
    6001) (.tip 12624)))) (.fork (.fork (.fork (.tip 1760) (.tip 8528)) (.fork (.tip 5168) (.tip
    11744))) (.fork (.fork (.tip 3472) (.tip 10144)) (.tip 6816))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 96) (.tip 6993)) (.fork (.tip 3616) (.tip 10288))) (.fork (.fork
    (.tip 1888) (.tip 8689)) (.fork (.tip 5328) (.tip 11904)))) (.fork (.fork (.fork (.tip 1040)
    (.tip 7840)) (.fork (.tip 4416) (.tip 11040))) (.fork (.fork (.tip 2768) (.tip 9489)) (.fork
    (.tip 6160) (.tip 12784))))) (.fork (.fork (.fork (.fork (.tip 576) (.tip 7408)) (.fork (.tip
    4032) (.tip 10673))) (.fork (.fork (.tip 2352) (.tip 9056)) (.fork (.tip 5744) (.tip 12336))))
    (.fork (.fork (.fork (.tip 1472) (.tip 8288)) (.fork (.tip 4864) (.tip 11456))) (.fork (.fork
    (.tip 3200) (.tip 9905)) (.tip 6544))))) (.fork (.fork (.fork (.fork (.fork (.tip 337) (.tip
    7200)) (.fork (.tip 3824) (.tip 10481))) (.fork (.fork (.tip 2112) (.tip 8864)) (.fork (.tip
    5520) (.tip 12112)))) (.fork (.fork (.fork (.tip 1248) (.tip 8064)) (.fork (.tip 4625) (.tip
    11248))) (.fork (.fork (.tip 2961) (.tip 9696)) (.fork (.tip 6368) (.tip 13008))))) (.fork
    (.fork (.fork (.fork (.tip 816) (.tip 7616)) (.fork (.tip 4224) (.tip 10865))) (.fork (.fork
    (.tip 2560) (.tip 9265)) (.fork (.tip 5968) (.tip 12560)))) (.fork (.fork (.fork (.tip 1713)
    (.tip 8480)) (.fork (.tip 5104) (.tip 11696))) (.fork (.fork (.tip 3408) (.tip 10096)) (.tip
    6768)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip 7089)) (.fork (.tip 3712)
    (.tip 10384))) (.fork (.fork (.tip 1984) (.tip 8784)) (.fork (.tip 5424) (.tip 12016)))) (.fork
    (.fork (.fork (.tip 1136) (.tip 7952)) (.fork (.tip 4528) (.tip 11136))) (.fork (.fork (.tip
    2865) (.tip 9584)) (.fork (.tip 6257) (.tip 12880))))) (.fork (.fork (.fork (.fork (.tip 704)
    (.tip 7504)) (.fork (.tip 4144) (.tip 10768))) (.fork (.fork (.tip 2449) (.tip 9168)) (.fork
    (.tip 5872) (.tip 12432)))) (.fork (.fork (.fork (.tip 1600) (.tip 8384)) (.fork (.tip 4992)
    (.tip 11584))) (.fork (.fork (.tip 3296) (.tip 10000)) (.tip 6641))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 448) (.tip 7312)) (.fork (.tip 3920) (.tip 10592))) (.fork (.fork (.tip
    2240) (.tip 8976)) (.fork (.tip 5616) (.tip 12224)))) (.fork (.fork (.fork (.tip 1376) (.tip
    8160)) (.fork (.tip 4736) (.tip 11344))) (.fork (.fork (.tip 3088) (.tip 9808)) (.fork (.tip
    6449) (.tip 13088))))) (.fork (.fork (.fork (.fork (.tip 928) (.tip 7728)) (.fork (.tip 4320)
    (.tip 10960))) (.fork (.fork (.tip 2641) (.tip 9392)) (.fork (.tip 6064) (.tip 12688)))) (.fork
    (.fork (.fork (.tip 1808) (.tip 8592)) (.fork (.tip 5232) (.tip 11808))) (.fork (.fork (.tip
    3536) (.tip 10192)) (.tip 6880))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 16) (.tip 6928)) (.fork (.tip 3568) (.tip 10224))) (.fork (.fork (.tip 1840) (.tip
    8625)) (.fork (.tip 5264) (.tip 11856)))) (.fork (.fork (.fork (.tip 976) (.tip 7776)) (.fork
    (.tip 4352) (.tip 10992))) (.fork (.fork (.tip 2688) (.tip 9440)) (.fork (.tip 6097) (.tip
    12720))))) (.fork (.fork (.fork (.fork (.tip 496) (.tip 7344)) (.fork (.tip 3968) (.tip 10624)))
    (.fork (.fork (.tip 2288) (.tip 9008)) (.fork (.tip 5664) (.tip 12272)))) (.fork (.fork (.fork
    (.tip 1408) (.tip 8208)) (.fork (.tip 4784) (.tip 11376))) (.fork (.fork (.tip 3136) (.tip
    9840)) (.fork (.tip 6481) (.tip 13136)))))) (.fork (.fork (.fork (.fork (.fork (.tip 272) (.tip
    7136)) (.fork (.tip 3760) (.tip 10417))) (.fork (.fork (.tip 2032) (.tip 8816)) (.fork (.tip
    5456) (.tip 12048)))) (.fork (.fork (.fork (.tip 1168) (.tip 8000)) (.fork (.tip 4576) (.tip
    11184))) (.fork (.fork (.tip 2912) (.tip 9632)) (.fork (.tip 6304) (.tip 12928))))) (.fork
    (.fork (.fork (.fork (.tip 752) (.tip 7552)) (.fork (.tip 4176) (.tip 10801))) (.fork (.fork
    (.tip 2481) (.tip 9216)) (.fork (.tip 5905) (.tip 12480)))) (.fork (.fork (.fork (.tip 1648)
    (.tip 8432)) (.fork (.tip 5040) (.tip 11632))) (.fork (.fork (.tip 3328) (.tip 10032)) (.tip
    6688)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 144) (.tip 7025)) (.fork (.tip 3648)
    (.tip 10321))) (.fork (.fork (.tip 1920) (.tip 8721)) (.fork (.tip 5361) (.tip 11952)))) (.fork
    (.fork (.fork (.tip 1072) (.tip 7888)) (.fork (.tip 4448) (.tip 11088))) (.fork (.fork (.tip
    2816) (.tip 9521)) (.fork (.tip 6208) (.tip 12817))))) (.fork (.fork (.fork (.fork (.tip 624)
    (.tip 7441)) (.fork (.tip 4064) (.tip 10705))) (.fork (.fork (.tip 2400) (.tip 9104)) (.fork
    (.tip 5792) (.tip 12369)))) (.fork (.fork (.fork (.tip 1520) (.tip 8336)) (.fork (.tip 4912)
    (.tip 11504))) (.fork (.fork (.tip 3232) (.tip 9937)) (.tip 6576))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 369) (.tip 7248)) (.fork (.tip 3857) (.tip 10528))) (.fork (.fork (.tip
    2160) (.tip 8912)) (.fork (.tip 5552) (.tip 12160)))) (.fork (.fork (.fork (.tip 1296) (.tip
    8112)) (.fork (.tip 4657) (.tip 11281))) (.fork (.fork (.tip 3008) (.tip 9728)) (.fork (.tip
    6400) (.tip 13040))))) (.fork (.fork (.fork (.fork (.tip 848) (.tip 7664)) (.fork (.tip 4272)
    (.tip 10897))) (.fork (.fork (.tip 2592) (.tip 9312)) (.fork (.tip 6000) (.tip 12608)))) (.fork
    (.fork (.fork (.tip 1745) (.tip 8512)) (.fork (.tip 5152) (.tip 11728))) (.fork (.fork (.tip
    3456) (.tip 10128)) (.tip 6801))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80)
    (.tip 6992)) (.fork (.tip 3601) (.tip 10272))) (.fork (.fork (.tip 1873) (.tip 8688)) (.fork
    (.tip 5312) (.tip 11889)))) (.fork (.fork (.fork (.tip 1024) (.tip 7824)) (.fork (.tip 4400)
    (.tip 11025))) (.fork (.fork (.tip 2752) (.tip 9488)) (.fork (.tip 6144) (.tip 12768))))) (.fork
    (.fork (.fork (.fork (.tip 560) (.tip 7392)) (.fork (.tip 4017) (.tip 10672))) (.fork (.fork
    (.tip 2336) (.tip 9041)) (.fork (.tip 5728) (.tip 12320)))) (.fork (.fork (.fork (.tip 1456)
    (.tip 8272)) (.fork (.tip 4848) (.tip 11440))) (.fork (.fork (.tip 3184) (.tip 9904)) (.tip
    6528))))) (.fork (.fork (.fork (.fork (.fork (.tip 336) (.tip 7185)) (.fork (.tip 3808) (.tip
    10480))) (.fork (.fork (.tip 2096) (.tip 8849)) (.fork (.tip 5504) (.tip 12096)))) (.fork (.fork
    (.fork (.tip 1232) (.tip 8049)) (.fork (.tip 4624) (.tip 11232))) (.fork (.fork (.tip 2960)
    (.tip 9681)) (.fork (.tip 6353) (.tip 12992))))) (.fork (.fork (.fork (.fork (.tip 800) (.tip
    7601)) (.fork (.tip 4209) (.tip 10864))) (.fork (.fork (.tip 2544) (.tip 9264)) (.fork (.tip
    5952) (.tip 12544)))) (.fork (.fork (.fork (.tip 1712) (.tip 8465)) (.fork (.tip 5088) (.tip
    11680))) (.fork (.fork (.tip 3392) (.tip 10080)) (.tip 6752)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 208) (.tip 7088)) (.fork (.tip 3697) (.tip 10368))) (.fork (.fork (.tip
    1968) (.tip 8768)) (.fork (.tip 5408) (.tip 12000)))) (.fork (.fork (.fork (.tip 1120) (.tip
    7936)) (.fork (.tip 4512) (.tip 11121))) (.fork (.fork (.tip 2864) (.tip 9568)) (.fork (.tip
    6256) (.tip 12864))))) (.fork (.fork (.fork (.fork (.tip 688) (.tip 7488)) (.fork (.tip 4128)
    (.tip 10752))) (.fork (.fork (.tip 2448) (.tip 9152)) (.fork (.tip 5856) (.tip 12416)))) (.fork
    (.fork (.fork (.tip 1584) (.tip 8369)) (.fork (.tip 4976) (.tip 11568))) (.fork (.fork (.tip
    3281) (.tip 9984)) (.tip 6640))))) (.fork (.fork (.fork (.fork (.fork (.tip 432) (.tip 7296))
    (.fork (.tip 3904) (.tip 10577))) (.fork (.fork (.tip 2224) (.tip 8960)) (.fork (.tip 5600)
    (.tip 12209)))) (.fork (.fork (.fork (.tip 1360) (.tip 8145)) (.fork (.tip 4720) (.tip 11328)))
    (.fork (.fork (.tip 3072) (.tip 9792)) (.fork (.tip 6448) (.tip 13073))))) (.fork (.fork (.fork
    (.fork (.tip 912) (.tip 7712)) (.fork (.tip 4305) (.tip 10944))) (.fork (.fork (.tip 2640) (.tip
    9376)) (.fork (.tip 6048) (.tip 12672)))) (.fork (.fork (.fork (.tip 1792) (.tip 8576)) (.fork
    (.tip 5216) (.tip 11792))) (.fork (.fork (.tip 3520) (.tip 10176)) (.tip 6864)))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip 6960)) (.fork (.tip 3584) (.tip
    10240))) (.fork (.fork (.tip 1856) (.tip 8656)) (.fork (.tip 5280) (.tip 11872)))) (.fork (.fork
    (.fork (.tip 1008) (.tip 7793)) (.fork (.tip 4369) (.tip 11008))) (.fork (.fork (.tip 2720)
    (.tip 9457)) (.fork (.tip 6128) (.tip 12736))))) (.fork (.fork (.fork (.fork (.tip 528) (.tip
    7360)) (.fork (.tip 4000) (.tip 10641))) (.fork (.fork (.tip 2304) (.tip 9024)) (.fork (.tip
    5696) (.tip 12304)))) (.fork (.fork (.fork (.tip 1425) (.tip 8240)) (.fork (.tip 4816) (.tip
    11408))) (.fork (.fork (.tip 3153) (.tip 9872)) (.fork (.tip 6512) (.tip 13168)))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 304) (.tip 7168)) (.fork (.tip 3776) (.tip 10448))) (.fork
    (.fork (.tip 2064) (.tip 8832)) (.fork (.tip 5472) (.tip 12080)))) (.fork (.fork (.fork (.tip
    1200) (.tip 8032)) (.fork (.tip 4593) (.tip 11216))) (.fork (.fork (.tip 2929) (.tip 9664))
    (.fork (.tip 6336) (.tip 12960))))) (.fork (.fork (.fork (.fork (.tip 768) (.tip 7584)) (.fork
    (.tip 4192) (.tip 10832))) (.fork (.fork (.tip 2512) (.tip 9233)) (.fork (.tip 5936) (.tip
    12512)))) (.fork (.fork (.fork (.tip 1680) (.tip 8448)) (.fork (.tip 5072) (.tip 11648))) (.fork
    (.fork (.tip 3360) (.tip 10064)) (.tip 6720)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 176) (.tip 7056)) (.fork (.tip 3680) (.tip 10352))) (.fork (.fork (.tip 1937) (.tip 8752))
    (.fork (.tip 5392) (.tip 11984)))) (.fork (.fork (.fork (.tip 1088) (.tip 7920)) (.fork (.tip
    4480) (.tip 11104))) (.fork (.fork (.tip 2833) (.tip 9552)) (.fork (.tip 6225) (.tip 12848)))))
    (.fork (.fork (.fork (.fork (.tip 656) (.tip 7472)) (.fork (.tip 4096) (.tip 10736))) (.fork
    (.fork (.tip 2417) (.tip 9120)) (.fork (.tip 5824) (.tip 12400)))) (.fork (.fork (.fork (.tip
    1552) (.tip 8352)) (.fork (.tip 4944) (.tip 11536))) (.fork (.fork (.tip 3264) (.tip 9968))
    (.tip 6608))))) (.fork (.fork (.fork (.fork (.fork (.tip 400) (.tip 7280)) (.fork (.tip 3888)
    (.tip 10560))) (.fork (.fork (.tip 2192) (.tip 8944)) (.fork (.tip 5568) (.tip 12192)))) (.fork
    (.fork (.fork (.tip 1328) (.tip 8128)) (.fork (.tip 4688) (.tip 11312))) (.fork (.fork (.tip
    3040) (.tip 9760)) (.fork (.tip 6417) (.tip 13056))))) (.fork (.fork (.fork (.fork (.tip 880)
    (.tip 7696)) (.fork (.tip 4288) (.tip 10928))) (.fork (.fork (.tip 2609) (.tip 9344)) (.fork
    (.tip 6016) (.tip 12640)))) (.fork (.fork (.fork (.tip 1776) (.tip 8544)) (.fork (.tip 5184)
    (.tip 11760))) (.fork (.fork (.tip 3488) (.tip 10160)) (.tip 6832))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 112) (.tip 7008)) (.fork (.tip 3632) (.tip 10304))) (.fork
    (.fork (.tip 1904) (.tip 8704)) (.fork (.tip 5344) (.tip 11920)))) (.fork (.fork (.fork (.tip
    1041) (.tip 7856)) (.fork (.tip 4432) (.tip 11056))) (.fork (.fork (.tip 2784) (.tip 9504))
    (.fork (.tip 6176) (.tip 12800))))) (.fork (.fork (.fork (.fork (.tip 592) (.tip 7424)) (.fork
    (.tip 4048) (.tip 10688))) (.fork (.fork (.tip 2368) (.tip 9072)) (.fork (.tip 5760) (.tip
    12352)))) (.fork (.fork (.fork (.tip 1488) (.tip 8304)) (.fork (.tip 4880) (.tip 11472))) (.fork
    (.fork (.tip 3216) (.tip 9920)) (.tip 6545))))) (.fork (.fork (.fork (.fork (.fork (.tip 352)
    (.tip 7216)) (.fork (.tip 3840) (.tip 10496))) (.fork (.fork (.tip 2128) (.tip 8880)) (.fork
    (.tip 5521) (.tip 12128)))) (.fork (.fork (.fork (.tip 1264) (.tip 8080)) (.fork (.tip 4640)
    (.tip 11264))) (.fork (.fork (.tip 2976) (.tip 9712)) (.fork (.tip 6384) (.tip 13009))))) (.fork
    (.fork (.fork (.fork (.tip 817) (.tip 7632)) (.fork (.tip 4240) (.tip 10880))) (.fork (.fork
    (.tip 2576) (.tip 9280)) (.fork (.tip 5969) (.tip 12576)))) (.fork (.fork (.fork (.tip 1728)
    (.tip 8496)) (.fork (.tip 5120) (.tip 11697))) (.fork (.fork (.tip 3424) (.tip 10097)) (.tip
    6784)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 240) (.tip 7104)) (.fork (.tip 3728)
    (.tip 10400))) (.fork (.fork (.tip 2000) (.tip 8785)) (.fork (.tip 5425) (.tip 12017)))) (.fork
    (.fork (.fork (.tip 1137) (.tip 7968)) (.fork (.tip 4544) (.tip 11152))) (.fork (.fork (.tip
    2880) (.tip 9600)) (.fork (.tip 6272) (.tip 12896))))) (.fork (.fork (.fork (.fork (.tip 720)
    (.tip 7520)) (.fork (.tip 4145) (.tip 10784))) (.fork (.fork (.tip 2464) (.tip 9184)) (.fork
    (.tip 5888) (.tip 12448)))) (.fork (.fork (.fork (.tip 1616) (.tip 8400)) (.fork (.tip 5008)
    (.tip 11600))) (.fork (.fork (.tip 3312) (.tip 10001)) (.tip 6656))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 464) (.tip 7313)) (.fork (.tip 3936) (.tip 10608))) (.fork (.fork (.tip
    2256) (.tip 8977)) (.fork (.tip 5632) (.tip 12240)))) (.fork (.fork (.fork (.tip 1392) (.tip
    8176)) (.fork (.tip 4752) (.tip 11345))) (.fork (.fork (.tip 3104) (.tip 9809)) (.fork (.tip
    6464) (.tip 13104))))) (.fork (.fork (.fork (.fork (.tip 944) (.tip 7744)) (.fork (.tip 4336)
    (.tip 10961))) (.fork (.fork (.tip 2656) (.tip 9408)) (.fork (.tip 6080) (.tip 12689)))) (.fork
    (.fork (.fork (.tip 1809) (.tip 8608)) (.fork (.tip 5233) (.tip 11824))) (.fork (.fork (.tip
    3537) (.tip 10193)) (.tip 6896)))))))))) σ)
  numSlots := 996
  kept := Store.get step30Kept
  numPivots := 301
  pivot := Store.get step30Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 603)) (.fork (.tip 127) (.tip 421))) (.fork (.fork (.tip 805) (.tip 262))
    (.fork (.tip 505) (.tip 823)))) (.fork (.fork (.fork (.tip 90) (.tip 544)) (.fork (.tip 194)
    (.tip 948))) (.fork (.fork (.tip 169) (.tip 577)) (.fork (.tip 160) (.tip 1137))))) (.fork
    (.fork (.fork (.fork (.tip 45) (.tip 460)) (.fork (.tip 336) (.tip 164))) (.fork (.fork (.tip
    670) (.tip 789)) (.fork (.tip 488) (.tip 1092)))) (.fork (.fork (.fork (.tip 176) (.tip 732))
    (.fork (.tip 408) (.tip 978))) (.fork (.fork (.tip 264) (.tip 861)) (.fork (.tip 570) (.tip
    1170)))))) (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 662)) (.fork (.tip 315) (.tip
    906))) (.fork (.fork (.tip 171) (.tip 283)) (.fork (.tip 489) (.tip 1059)))) (.fork (.fork
    (.fork (.tip 96) (.tip 705)) (.fork (.tip 387) (.tip 960))) (.fork (.fork (.tip 245) (.tip 840))
    (.fork (.tip 173) (.tip 641))))) (.fork (.fork (.fork (.fork (.tip 631) (.tip 98)) (.fork (.tip
    550) (.tip 331))) (.fork (.fork (.tip 1) (.tip 810)) (.fork (.tip 543) (.tip 266)))) (.fork
    (.fork (.fork (.tip 147) (.tip 756)) (.fork (.tip 447) (.tip 433))) (.fork (.fork (.tip 518)
    (.tip 876)) (.tip 89)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 115))
    (.fork (.tip 29) (.tip 760))) (.fork (.fork (.tip 470) (.tip 304)) (.fork (.tip 480) (.tip
    1050)))) (.fork (.fork (.fork (.tip 259) (.tip 690)) (.fork (.tip 659) (.tip 751))) (.fork
    (.fork (.tip 458) (.tip 586)) (.fork (.tip 20) (.tip 559))))) (.fork (.fork (.fork (.fork (.tip
    60) (.tip 639)) (.fork (.tip 698) (.tip 340))) (.fork (.fork (.tip 207) (.tip 798)) (.fork (.tip
    299) (.tip 1104)))) (.fork (.fork (.fork (.tip 132) (.tip 747)) (.fork (.tip 429) (.tip 993)))
    (.fork (.fork (.tip 521) (.tip 853)) (.tip 573))))) (.fork (.fork (.fork (.fork (.fork (.tip 37)
    (.tip 630)) (.fork (.tip 55) (.tip 413))) (.fork (.fork (.tip 186) (.tip 783)) (.fork (.tip 808)
    (.tip 1077)))) (.fork (.fork (.fork (.tip 108) (.tip 717)) (.fork (.tip 730) (.tip 784))) (.fork
    (.fork (.tip 499) (.tip 599)) (.fork (.tip 350) (.tip 427))))) (.fork (.fork (.fork (.fork (.tip
    78) (.tip 663)) (.fork (.tip 406) (.tip 199))) (.fork (.fork (.tip 53) (.tip 236)) (.fork (.tip
    154) (.tip 869)))) (.fork (.fork (.fork (.tip 156) (.tip 377)) (.fork (.tip 647) (.tip 1020)))
    (.fork (.fork (.tip 74) (.tip 882)) (.tip 591))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 6) (.tip 615)) (.fork (.tip 10) (.tip 248))) (.fork (.fork (.tip 736) (.tip 529))
    (.fork (.tip 308) (.tip 1041)))) (.fork (.fork (.fork (.tip 215) (.tip 678)) (.fork (.tip 363)
    (.tip 951))) (.fork (.fork (.tip 511) (.tip 802)) (.fork (.tip 320) (.tip 485))))) (.fork (.fork
    (.fork (.fork (.tip 51) (.tip 437)) (.fork (.tip 342) (.tip 250))) (.fork (.fork (.tip 848)
    (.tip 646)) (.fork (.tip 899) (.tip 338)))) (.fork (.fork (.fork (.tip 126) (.tip 738)) (.fork
    (.tip 417) (.tip 984))) (.fork (.fork (.tip 270) (.tip 271)) (.tip 704))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 30) (.tip 454)) (.fork (.tip 185) (.tip 912))) (.fork (.fork (.tip 177)
    (.tip 217)) (.fork (.tip 533) (.tip 665)))) (.fork (.fork (.fork (.tip 102) (.tip 889)) (.fork
    (.tip 390) (.tip 329))) (.fork (.fork (.tip 243) (.tip 849)) (.fork (.tip 88) (.tip 257)))))
    (.fork (.fork (.fork (.fork (.tip 902) (.tip 94)) (.fork (.tip 343) (.tip 936))) (.fork (.fork
    (.tip 216) (.tip 277)) (.fork (.tip 311) (.tip 443)))) (.fork (.fork (.fork (.tip 153) (.tip
    334)) (.fork (.tip 629) (.tip 757))) (.fork (.fork (.tip 554) (.tip 563)) (.tip 523)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 799)) (.fork (.tip 112) (.tip 761))) (.fork
    (.fork (.tip 162) (.tip 524)) (.fork (.tip 677) (.tip 755)))) (.fork (.fork (.fork (.tip 179)
    (.tip 134)) (.fork (.tip 379) (.tip 145))) (.fork (.fork (.tip 478) (.tip 791)) (.fork (.tip
    382) (.tip 680))))) (.fork (.fork (.fork (.fork (.tip 69) (.tip 425)) (.fork (.tip 398) (.tip
    152))) (.fork (.fork (.tip 70) (.tip 605)) (.fork (.tip 537) (.tip 602)))) (.fork (.fork (.fork
    (.tip 141) (.tip 442)) (.fork (.tip 438) (.tip 1002))) (.fork (.fork (.tip 724) (.tip 611))
    (.tip 865))))) (.fork (.fork (.fork (.fork (.fork (.tip 39) (.tip 746)) (.fork (.tip 35) (.tip
    208))) (.fork (.fork (.tip 192) (.tip 431)) (.fork (.tip 692) (.tip 1086)))) (.fork (.fork
    (.fork (.tip 117) (.tip 247)) (.fork (.tip 399) (.tip 737))) (.fork (.fork (.tip 520) (.tip
    202)) (.fork (.tip 613) (.tip 73))))) (.fork (.fork (.fork (.fork (.tip 84) (.tip 110)) (.fork
    (.tip 193) (.tip 845))) (.fork (.fork (.tip 901) (.tip 574)) (.fork (.tip 140) (.tip 464))))
    (.fork (.fork (.fork (.tip 821) (.tip 269)) (.fork (.tip 787) (.tip 1026))) (.fork (.fork (.tip
    26) (.tip 224)) (.tip 597)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    3) (.tip 609)) (.fork (.tip 128) (.tip 422))) (.fork (.fork (.tip 806) (.tip 771)) (.fork (.tip
    506) (.tip 824)))) (.fork (.fork (.fork (.tip 214) (.tip 391)) (.fork (.tip 82) (.tip 617)))
    (.fork (.fork (.tip 748) (.tip 727)) (.fork (.tip 319) (.tip 545))))) (.fork (.fork (.fork
    (.fork (.tip 48) (.tip 461)) (.fork (.tip 728) (.tip 49))) (.fork (.fork (.tip 671) (.tip 503))
    (.fork (.tip 449) (.tip 1095)))) (.fork (.fork (.fork (.tip 292) (.tip 735)) (.fork (.tip 414)
    (.tip 981))) (.fork (.fork (.tip 493) (.tip 864)) (.fork (.tip 703) (.tip 1176)))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 27) (.tip 794)) (.fork (.tip 59) (.tip 909))) (.fork (.fork
    (.tip 174) (.tip 284)) (.fork (.tip 512) (.tip 1062)))) (.fork (.fork (.fork (.tip 99) (.tip
    565)) (.fork (.tip 649) (.tip 963))) (.fork (.fork (.tip 898) (.tip 389)) (.fork (.tip 218)
    (.tip 686))))) (.fork (.fork (.fork (.fork (.tip 632) (.tip 38)) (.fork (.tip 551) (.tip 933)))
    (.fork (.fork (.tip 213) (.tip 46)) (.fork (.tip 310) (.tip 1116)))) (.fork (.fork (.fork (.tip
    150) (.tip 77)) (.fork (.tip 450) (.tip 434))) (.fork (.fork (.tip 466) (.tip 562)) (.tip
    131)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 618)) (.fork (.tip 118)
    (.tip 897))) (.fork (.fork (.tip 691) (.tip 774)) (.fork (.tip 676) (.tip 754)))) (.fork (.fork
    (.fork (.tip 260) (.tip 133)) (.fork (.tip 83) (.tip 752))) (.fork (.fork (.tip 234) (.tip 790))
    (.fork (.tip 847) (.tip 1149))))) (.fork (.fork (.fork (.fork (.tip 66) (.tip 424)) (.fork (.tip
    719) (.tip 924))) (.fork (.fork (.tip 210) (.tip 638)) (.fork (.tip 149) (.tip 601)))) (.fork
    (.fork (.fork (.tip 138) (.tip 482)) (.fork (.tip 435) (.tip 996))) (.fork (.fork (.tip 557)
    (.tip 610)) (.tip 576))))) (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip 745)) (.fork (.tip
    327) (.tip 739))) (.fork (.fork (.tip 189) (.tip 430)) (.fork (.tip 809) (.tip 1083)))) (.fork
    (.fork (.fork (.tip 111) (.tip 119)) (.fork (.tip 396) (.tip 972))) (.fork (.fork (.tip 896)
    (.tip 542)) (.fork (.tip 709) (.tip 428))))) (.fork (.fork (.fork (.fork (.tip 81) (.tip 669))
    (.fork (.tip 407) (.tip 844))) (.fork (.fork (.tip 43) (.tip 293)) (.fork (.tip 155) (.tip
    785)))) (.fork (.fork (.fork (.tip 820) (.tip 374)) (.fork (.tip 881) (.tip 1023))) (.fork
    (.fork (.tip 65) (.tip 885)) (.tip 594))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 9) (.tip 416)) (.fork (.tip 303) (.tip 200))) (.fork (.fork (.tip 469) (.tip 530)) (.fork
    (.tip 890) (.tip 1044)))) (.fork (.fork (.fork (.tip 289) (.tip 684)) (.fork (.tip 658) (.tip
    954))) (.fork (.fork (.tip 637) (.tip 803)) (.fork (.tip 161) (.tip 818))))) (.fork (.fork
    (.fork (.fork (.tip 54) (.tip 167)) (.fork (.tip 697) (.tip 251))) (.fork (.fork (.tip 281)
    (.tip 795)) (.fork (.tip 525) (.tip 410)))) (.fork (.fork (.fork (.tip 129) (.tip 744)) (.fork
    (.tip 423) (.tip 987))) (.fork (.fork (.tip 276) (.tip 272)) (.tip 589))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 197) (.tip 627)) (.fork (.tip 175) (.tip 575))) (.fork (.fork (.tip 183)
    (.tip 777)) (.fork (.tip 498) (.tip 1071)))) (.fork (.fork (.fork (.tip 105) (.tip 714)) (.fork
    (.tip 566) (.tip 371))) (.fork (.fork (.tip 209) (.tip 598)) (.fork (.tip 349) (.tip 322)))))
    (.fork (.fork (.fork (.fork (.tip 655) (.tip 657)) (.fork (.tip 354) (.tip 104))) (.fork (.fork
    (.tip 52) (.tip 278)) (.fork (.tip 139) (.tip 1125)))) (.fork (.fork (.fork (.tip 695) (.tip
    376)) (.fork (.tip 842) (.tip 1017))) (.fork (.fork (.tip 230) (.tip 151)) (.tip 317))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 800)) (.fork (.tip 312) (.tip 903)))
    (.fork (.fork (.tip 168) (.tip 265)) (.fork (.tip 486) (.tip 685)))) (.fork (.fork (.fork (.tip
    22) (.tip 699)) (.fork (.tip 381) (.tip 957))) (.fork (.fork (.tip 479) (.tip 47)) (.fork (.tip
    383) (.tip 560))))) (.fork (.fork (.fork (.fork (.tip 72) (.tip 103)) (.fork (.tip 829) (.tip
    125))) (.fork (.fork (.tip 71) (.tip 547)) (.fork (.tip 107) (.tip 593)))) (.fork (.fork (.fork
    (.tip 144) (.tip 753)) (.fork (.tip 441) (.tip 1008))) (.fork (.fork (.tip 517) (.tip 895))
    (.tip 866))))) (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip 553)) (.fork (.tip 830) (.tip
    163))) (.fork (.fork (.tip 195) (.tip 286)) (.fork (.tip 510) (.tip 1089)))) (.fork (.fork
    (.fork (.tip 120) (.tip 726)) (.fork (.tip 402) (.tip 712))) (.fork (.fork (.tip 258) (.tip
    298)) (.fork (.tip 614) (.tip 1167))))) (.fork (.fork (.fork (.fork (.tip 87) (.tip 122)) (.fork
    (.tip 360) (.tip 868))) (.fork (.fork (.tip 44) (.tip 335)) (.fork (.tip 32) (.tip 484))))
    (.fork (.fork (.fork (.tip 159) (.tip 502)) (.fork (.tip 468) (.tip 1032))) (.fork (.fork (.tip
    64) (.tip 888)) (.tip 600))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 7) (.tip 606)) (.fork (.tip 25) (.tip 367))) (.fork (.fork (.tip 592) (.tip 569))
    (.fork (.tip 307) (.tip 1035)))) (.fork (.fork (.fork (.tip 772) (.tip 835)) (.fork (.tip 211)
    (.tip 718))) (.fork (.fork (.tip 222) (.tip 828)) (.fork (.tip 572) (.tip 1140))))) (.fork
    (.fork (.fork (.fork (.tip 187) (.tip 229)) (.fork (.tip 339) (.tip 274))) (.fork (.fork (.tip
    280) (.tip 792)) (.fork (.tip 516) (.tip 337)))) (.fork (.fork (.fork (.tip 508) (.tip 481))
    (.fork (.tip 411) (.tip 368))) (.fork (.fork (.tip 267) (.tip 668)) (.fork (.tip 779) (.tip
    1173)))))) (.fork (.fork (.fork (.fork (.fork (.tip 91) (.tip 624)) (.fork (.tip 184) (.tip
    857))) (.fork (.fork (.tip 764) (.tip 172)) (.fork (.tip 492) (.tip 839)))) (.fork (.fork (.fork
    (.tip 23) (.tip 708)) (.fork (.tip 346) (.tip 475))) (.fork (.fork (.tip 240) (.tip 843)) (.fork
    (.tip 564) (.tip 1158))))) (.fork (.fork (.fork (.fork (.tip 457) (.tip 651)) (.fork (.tip 448)
    (.tip 254))) (.fork (.fork (.tip 62) (.tip 79)) (.fork (.tip 395) (.tip 1113)))) (.fork (.fork
    (.fork (.tip 341) (.tip 358)) (.fork (.tip 587) (.tip 535))) (.fork (.fork (.tip 282) (.tip
    832)) (.tip 582)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 67) (.tip 473)) (.fork
    (.tip 306) (.tip 626))) (.fork (.fork (.tip 688) (.tip 620)) (.fork (.tip 788) (.tip 1053))))
    (.fork (.fork (.fork (.tip 16) (.tip 693)) (.fork (.tip 372) (.tip 409))) (.fork (.fork (.tip
    877) (.tip 491)) (.fork (.tip 558) (.tip 674))))) (.fork (.fork (.fork (.fork (.tip 63) (.tip
    356)) (.fork (.tip 345) (.tip 353))) (.fork (.fork (.tip 385) (.tip 604)) (.fork (.tip 531)
    (.tip 476)))) (.fork (.fork (.fork (.tip 135) (.tip 750)) (.fork (.tip 432) (.tip 400))) (.fork
    (.fork (.tip 279) (.tip 314)) (.tip 590))))) (.fork (.fork (.fork (.fork (.fork (.tip 221) (.tip
    323)) (.fork (.tip 11) (.tip 918))) (.fork (.fork (.tip 287) (.tip 786)) (.fork (.tip 501) (.tip
    1080)))) (.fork (.fork (.fork (.tip 100) (.tip 720)) (.fork (.tip 776) (.tip 797))) (.fork
    (.fork (.tip 249) (.tip 852)) (.fork (.tip 567) (.tip 166))))) (.fork (.fork (.fork (.fork (.tip
    656) (.tip 666)) (.fork (.tip 148) (.tip 101))) (.fork (.fork (.tip 13) (.tip 816)) (.fork (.tip
    31) (.tip 1131)))) (.fork (.fork (.fork (.tip 851) (.tip 762)) (.fork (.tip 459) (.tip 536)))
    (.fork (.fork (.tip 294) (.tip 223)) (.tip 701))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 40) (.tip 706)) (.fork (.tip 8) (.tip 894))) (.fork (.fork (.tip 827) (.tip 268))
    (.fork (.tip 474) (.tip 401)))) (.fork (.fork (.fork (.tip 403) (.tip 681)) (.fork (.tip 366)
    (.tip 887))) (.fork (.fork (.tip 228) (.tip 541)) (.fork (.tip 552) (.tip 1146))))) (.fork
    (.fork (.fork (.fork (.tip 796) (.tip 636)) (.fork (.tip 875) (.tip 295))) (.fork (.fork (.tip
    201) (.tip 782)) (.fork (.tip 522) (.tip 1098)))) (.fork (.fork (.fork (.tip 76) (.tip 741))
    (.fork (.tip 420) (.tip 497))) (.fork (.fork (.tip 273) (.tip 106)) (.tip 733))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 33) (.tip 770)) (.fork (.tip 321) (.tip 880))) (.fork (.fork (.tip
    180) (.tip 419)) (.fork (.tip 595) (.tip 1068)))) (.fork (.fork (.fork (.tip 17) (.tip 515))
    (.fork (.tip 871) (.tip 966))) (.fork (.fork (.tip 634) (.tip 833)) (.fork (.tip 206) (.tip
    1164))))) (.fork (.fork (.fork (.fork (.tip 721) (.tip 92)) (.fork (.tip 302) (.tip 939)))
    (.fork (.fork (.tip 5) (.tip 235)) (.fork (.tip 325) (.tip 1122)))) (.fork (.fork (.fork (.tip
    652) (.tip 359)) (.fork (.tip 453) (.tip 1014))) (.fork (.fork (.tip 288) (.tip 142)) (.tip
    588)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 34) (.tip 661)) (.fork (.tip 41) (.tip
    900))) (.fork (.fork (.tip 165) (.tip 766)) (.fork (.tip 483) (.tip 1056)))) (.fork (.fork
    (.fork (.tip 181) (.tip 696)) (.fork (.tip 378) (.tip 239))) (.fork (.fork (.tip 244) (.tip
    834)) (.fork (.tip 388) (.tip 1152))))) (.fork (.fork (.fork (.fork (.tip 616) (.tip 645))
    (.fork (.tip 351) (.tip 927))) (.fork (.fork (.tip 4) (.tip 804)) (.fork (.tip 540) (.tip
    1107)))) (.fork (.fork (.fork (.tip 296) (.tip 365)) (.fork (.tip 581) (.tip 1005))) (.fork
    (.fork (.tip 863) (.tip 873)) (.tip 715))))) (.fork (.fork (.fork (.fork (.fork (.tip 86) (.tip
    538)) (.fork (.tip 330) (.tip 227))) (.fork (.fork (.tip 607) (.tip 583)) (.fork (.tip 507)
    (.tip 623)))) (.fork (.fork (.fork (.tip 352) (.tip 188)) (.fork (.tip 362) (.tip 975))) (.fork
    (.fork (.tip 255) (.tip 858)) (.fork (.tip 316) (.tip 527))))) (.fork (.fork (.fork (.fork (.tip
    860) (.tip 672)) (.fork (.tip 68) (.tip 883))) (.fork (.fork (.tip 532) (.tip 822)) (.fork (.tip
    549) (.tip 682)))) (.fork (.fork (.fork (.tip 814) (.tip 768)) (.fork (.tip 465) (.tip 1029)))
    (.fork (.fork (.tip 190) (.tip 451)) (.tip 707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 28) (.tip 612)) (.fork (.tip 300) (.tip 891))) (.fork (.fork (.tip 826)
    (.tip 713)) (.fork (.tip 471) (.tip 1038)))) (.fork (.fork (.fork (.tip 178) (.tip 836)) (.fork
    (.tip 212) (.tip 886))) (.fork (.fork (.tip 225) (.tip 608)) (.fork (.tip 19) (.tip 1143)))))
    (.fork (.fork (.fork (.fork (.tip 95) (.tip 633)) (.fork (.tip 874) (.tip 275))) (.fork (.fork
    (.tip 198) (.tip 781)) (.fork (.tip 519) (.tip 817)))) (.fork (.fork (.fork (.tip 509) (.tip
    439)) (.fork (.tip 650) (.tip 694))) (.fork (.fork (.tip 500) (.tip 867)) (.fork (.tip 241)
    (.tip 1179)))))) (.fork (.fork (.fork (.fork (.fork (.tip 196) (.tip 769)) (.fork (.tip 318)
    (.tip 854))) (.fork (.fork (.tip 392) (.tip 418)) (.fork (.tip 495) (.tip 1065)))) (.fork (.fork
    (.fork (.tip 290) (.tip 711)) (.fork (.tip 347) (.tip 370))) (.fork (.fork (.tip 740) (.tip
    846)) (.fork (.tip 205) (.tip 1161))))) (.fork (.fork (.fork (.fork (.tip 75) (.tip 654)) (.fork
    (.tip 301) (.tip 332))) (.fork (.fork (.tip 2) (.tip 80)) (.fork (.tip 556) (.tip 1119))))
    (.fork (.fork (.fork (.tip 313) (.tip 759)) (.fork (.tip 841) (.tip 1011))) (.fork (.fork (.tip
    285) (.tip 879)) (.tip 585)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 892) (.tip
    716)) (.fork (.tip 309) (.tip 496))) (.fork (.fork (.tip 689) (.tip 811)) (.fork (.tip 763)
    (.tip 793)))) (.fork (.fork (.fork (.tip 93) (.tip 361)) (.fork (.tip 375) (.tip 238))) (.fork
    (.fork (.tip 878) (.tip 667)) (.fork (.tip 548) (.tip 640))))) (.fork (.fork (.fork (.fork (.tip
    445) (.tip 642)) (.fork (.tip 348) (.tip 124))) (.fork (.fork (.tip 386) (.tip 801)) (.fork
    (.tip 534) (.tip 742)))) (.fork (.fork (.fork (.tip 50) (.tip 364)) (.fork (.tip 775) (.tip
    999))) (.fork (.fork (.tip 862) (.tip 580)) (.tip 725))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 893) (.tip 436)) (.fork (.tip 232) (.tip 226))) (.fork (.fork (.tip 490) (.tip 157))
    (.fork (.tip 504) (.tip 622)))) (.fork (.fork (.fork (.tip 114) (.tip 723)) (.fork (.tip 731)
    (.tip 463))) (.fork (.fork (.tip 252) (.tip 855)) (.fork (.tip 380) (.tip 526))))) (.fork (.fork
    (.fork (.fork (.tip 644) (.tip 121)) (.fork (.tip 357) (.tip 945))) (.fork (.fork (.tip 14)
    (.tip 819)) (.fork (.tip 546) (.tip 1134)))) (.fork (.fork (.fork (.tip 838) (.tip 765)) (.fork
    (.tip 462) (.tip 514))) (.fork (.fork (.tip 297) (.tip 253)) (.tip 242))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 58) (.tip 472)) (.fork (.tip 85) (.tip 625))) (.fork
    (.fork (.tip 412) (.tip 619)) (.fork (.tip 477) (.tip 1047)))) (.fork (.fork (.fork (.tip 404)
    (.tip 687)) (.fork (.tip 369) (.tip 653))) (.fork (.fork (.tip 231) (.tip 831)) (.fork (.tip
    555) (.tip 673))))) (.fork (.fork (.fork (.fork (.tip 57) (.tip 355)) (.fork (.tip 643) (.tip
    921))) (.fork (.fork (.tip 204) (.tip 872)) (.fork (.tip 528) (.tip 1101)))) (.fork (.fork
    (.fork (.tip 137) (.tip 328)) (.fork (.tip 426) (.tip 990))) (.fork (.fork (.tip 487) (.tip
    870)) (.tip 734))))) (.fork (.fork (.fork (.fork (.fork (.tip 220) (.tip 455)) (.fork (.tip 324)
    (.tip 915))) (.fork (.fork (.tip 158) (.tip 780)) (.fork (.tip 596) (.tip 1074)))) (.fork (.fork
    (.fork (.tip 233) (.tip 664)) (.fork (.tip 393) (.tip 969))) (.fork (.fork (.tip 246) (.tip
    859)) (.fork (.tip 130) (.tip 467))))) (.fork (.fork (.fork (.fork (.tip 722) (.tip 660)) (.fork
    (.tip 344) (.tip 942))) (.fork (.fork (.tip 397) (.tip 813)) (.fork (.tip 326) (.tip 1128))))
    (.fork (.fork (.fork (.tip 850) (.tip 373)) (.fork (.tip 456) (.tip 758))) (.fork (.fork (.tip
    291) (.tip 143)) (.tip 700)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 109) (.tip
    621)) (.fork (.tip 113) (.tip 856))) (.fork (.fork (.tip 494) (.tip 767)) (.fork (.tip 749)
    (.tip 773)))) (.fork (.fork (.fork (.tip 182) (.tip 702)) (.fork (.tip 384) (.tip 146))) (.fork
    (.fork (.tip 237) (.tip 837)) (.fork (.tip 561) (.tip 1155))))) (.fork (.fork (.fork (.fork
    (.tip 263) (.tip 648)) (.fork (.tip 170) (.tip 930))) (.fork (.fork (.tip 61) (.tip 807)) (.fork
    (.tip 394) (.tip 1110)))) (.fork (.fork (.fork (.tip 628) (.tip 710)) (.fork (.tip 444) (.tip
    812))) (.fork (.fork (.tip 256) (.tip 578)) (.tip 579))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 56) (.tip 539)) (.fork (.tip 333) (.tip 136))) (.fork (.fork (.tip 635) (.tip 584)) (.fork
    (.tip 513) (.tip 305)))) (.fork (.fork (.fork (.tip 123) (.tip 729)) (.fork (.tip 405) (.tip
    446))) (.fork (.fork (.tip 261) (.tip 203)) (.fork (.tip 778) (.tip 116))))) (.fork (.fork
    (.fork (.fork (.tip 415) (.tip 675)) (.fork (.tip 97) (.tip 884))) (.fork (.fork (.tip 219)
    (.tip 825)) (.fork (.tip 571) (.tip 683)))) (.fork (.fork (.fork (.tip 815) (.tip 568)) (.fork
    (.tip 440) (.tip 743))) (.fork (.fork (.tip 191) (.tip 452)) (.tip 679)))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x417ae1e487519c3f3af4d8c])) (.tip ([0x417ae1e3f7519c483af4d8c]))) (.fork (.tip
    ([0x417ae1e4874fdc3d3b18d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3f7519c483af4d8c])) (.tip ([0x417ae1e3d74fdc483b18d8c]))) (.tip
    ([0x417ae1e4874fdc463af4d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e4874f5c463afcd8c])) (.tip
    ([0x417ae1e4874f5c463afcd8c]))) (.tip ([0x417ae1e3d74fdc463b20d8c]))) (.fork (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e4674f5c483afcd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.fork (.tip
    ([0x417ae1e4874f5c463afcd8c])) (.tip ([0x417ae1e4874f5c3f3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e4874f5c3f3b18d8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c]))) (.tip
    ([0x417ae1e4674fdc483af4d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e4874fdc463af4d8c])) (.tip
    ([0x417ae1e3d74fdc463b20d8c]))) (.tip ([0x417ae1e3f7521c463af4d8c]))) (.fork (.fork (.tip
    ([0x417ae1e4874f5c3f3b18d8c])) (.tip ([0x417ae1e3d74fdc483b18d8c]))) (.tip
    ([0x417ae1e3f74f5c463b20d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3f74f5c463b20d8c]))) (.fork (.tip
    ([0x417ae1e3f74f5c483b18d8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e4874fdc463af4d8c]))) (.tip
    ([0x417ae1e3f74f5c483b18d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3f7521c3d3b18d8c])) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.tip ([0x417ae1e4674f5c483afcd8c]))) (.fork (.fork (.tip
    ([0x417ae1e3d74fdc483b18d8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c]))) (.tip
    ([0x417ae1e4674f5c483afcd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e487519c3f3af4d8c])) (.tip ([0x417ae1e3f74f5c463b20d8c]))) (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e4674f5c483afcd8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e4674fdc483af4d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3f74f5c483b18d8c])) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.tip ([0x417ae1e4874f5c463afcd8c]))) (.fork (.fork (.tip
    ([0x417ae1e4874f5c3f3b18d8c])) (.tip ([0x417ae1e3d74fdc483b18d8c]))) (.tip
    ([0x417ae1e4874fdc463af4d8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e4674fdc483af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3d74fdc483b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3d74fdc463b20d8c])) (.tip ([0x417ae1e3d74fdc483b18d8c]))) (.tip
    ([0x417ae1e487519c3f3af4d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e487519c3f3af4d8c])) (.tip
    ([0x417ae1e3d74fdc463b20d8c]))) (.tip ([0x417ae1e4674f5c483afcd8c]))) (.fork (.fork (.tip
    ([0x417ae1e3f74f5c463b20d8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c]))) (.tip
    ([0x417ae1e4674f5c483afcd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e487519c3f3af4d8c])) (.tip ([0x417ae1e4874f5c3f3b18d8c]))) (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e487519c3f3af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e4674f5c483afcd8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3d74fdc463b20d8c])) (.tip
    ([0x417ae1e3d74fdc463b20d8c]))) (.tip ([0x417ae1e3f7521c463af4d8c]))) (.fork (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c]))) (.tip
    ([0x417ae1e3f7519c483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e4874fdc3d3b18d8c])) (.tip ([0x417ae1e3f7521c463af4d8c]))) (.fork (.tip
    ([0x417ae1e3d74fdc483b18d8c])) (.tip ([0x417ae1e4874f5c3f3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3f74f5c463b20d8c])) (.tip ([0x417ae1e4874f5c463afcd8c]))) (.tip
    ([0x417ae1e4674f5c483afcd8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3f74f5c463b20d8c])) (.tip
    ([0x417ae1e3f7521c463af4d8c]))) (.tip ([0x417ae1e4674f5c483afcd8c]))) (.fork (.fork (.tip
    ([0x417ae1e4674fdc483af4d8c])) (.tip ([0x417ae1e3d74fdc483b18d8c]))) (.tip
    ([0x417ae1e4674fdc483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e3f7521c463af4d8c])) (.tip ([0x417ae1e4874f5c463afcd8c]))) (.tip
    ([0x417ae1e4874fdc463af4d8c]))) (.fork (.fork (.tip ([0x417ae1e3f74f5c463b20d8c])) (.tip
    ([0x417ae1e3d74fdc483b18d8c]))) (.tip ([0x417ae1e3f7519c483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x417ae1e4874f5c463afcd8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c]))) (.tip
    ([0x417ae1e4874fdc463af4d8c]))) (.fork (.fork (.tip ([0x417ae1e3f7521c463af4d8c])) (.tip
    ([0x417ae1e3d74fdc483b18d8c]))) (.tip ([0x417ae1e3f7521c3d3b18d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x417ae1e4874fdc463af4d8c])) (.tip
    ([0x417ae1e3f7519c483af4d8c]))) (.fork (.tip ([0x417ae1e4874f5c463afcd8c])) (.tip
    ([0x417ae1e3f74f5c483b18d8c])))) (.fork (.fork (.tip ([0x417ae1e4874fdc463af4d8c])) (.tip
    ([0x417ae1e3f74f5c483b18d8c]))) (.tip ([0x417ae1e4874f5c463afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3d74fdc463b20d8c]))) (.tip
    ([0x417ae1e4674fdc483af4d8c]))) (.fork (.fork (.tip ([0x417ae1e3f74f5c463b20d8c])) (.tip
    ([0x417ae1e4874f5c3f3b18d8c]))) (.tip ([0x417ae1e3f7519c483af4d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x417ae1e4674fdc483af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e4874f5c3f3b18d8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c]))) (.tip
    ([0x417ae1e3f7519c483af4d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3d74fdc463b20d8c])) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.tip ([0x417ae1e3f7521c463af4d8c]))) (.fork (.fork (.tip
    ([0x417ae1e3d74fdc483b18d8c])) (.tip ([0x417ae1e4874f5c3f3b18d8c]))) (.tip
    ([0x417ae1e3f7519c483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e4674f5c483afcd8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c]))) (.fork (.tip
    ([0x417ae1e4674f5c483afcd8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3d74fdc463b20d8c])) (.tip ([0x417ae1e3f74f5c463b20d8c]))) (.tip
    ([0x417ae1e4674f5c483afcd8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3f7521c463af4d8c])) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.fork (.fork (.tip
    ([0x417ae1e3f7519c483af4d8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c]))) (.tip
    ([0x417ae1e3d74fdc483b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e3f7519c483af4d8c])) (.tip ([0x417ae1e3f74f5c463b20d8c]))) (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e4674fdc483af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e3f74f5c483b18d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3f74f5c483b18d8c])) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.tip ([0x417ae1e4874f5c463afcd8c]))) (.fork (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3d74fdc483b18d8c]))) (.tip
    ([0x417ae1e4874fdc463af4d8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e3f7519c483af4d8c])) (.tip ([0x417ae1e3d74fdc483b18d8c]))) (.fork (.tip
    ([0x417ae1e4674f5c483afcd8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3f7521c463af4d8c])) (.tip ([0x417ae1e3d74fdc463b20d8c]))) (.tip
    ([0x417ae1e4674f5c483afcd8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e487519c3f3af4d8c])) (.tip
    ([0x417ae1e3d74fdc463b20d8c]))) (.tip ([0x417ae1e3f7519c483af4d8c]))) (.fork (.fork (.tip
    ([0x417ae1e3f74f5c483b18d8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c]))) (.tip
    ([0x417ae1e4674fdc483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e487519c3f3af4d8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c]))) (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e3f7519c483af4d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3f74f5c483b18d8c])) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.tip ([0x417ae1e4874fdc463af4d8c]))) (.fork (.fork (.tip
    ([0x417ae1e3d74fdc463b20d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e4674fdc483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e4874fdc3d3b18d8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c]))) (.fork (.tip
    ([0x417ae1e4674fdc483af4d8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3f7521c463af4d8c])) (.tip ([0x417ae1e3f74f5c463b20d8c]))) (.tip
    ([0x417ae1e3f7519c483af4d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e4874fdc463af4d8c])) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.tip ([0x417ae1e4874fdc463af4d8c]))) (.fork (.fork (.tip
    ([0x417ae1e4674f5c483afcd8c])) (.tip ([0x417ae1e3d74fdc483b18d8c]))) (.tip
    ([0x417ae1e4874fdc463af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e3f7521c3d3b18d8c])) (.tip ([0x417ae1e4874fdc463af4d8c]))) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.fork (.fork (.tip ([0x417ae1e3d74fdc463b20d8c])) (.tip
    ([0x417ae1e3f74f5c483b18d8c]))) (.tip ([0x417ae1e4674fdc483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x417ae1e3f7521c463af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e4874f5c463afcd8c]))) (.fork (.fork (.tip ([0x417ae1e4874f5c463afcd8c])) (.tip
    ([0x417ae1e3d74fdc483b18d8c]))) (.tip ([0x417ae1e3f74f5c483b18d8c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x417ae1e3f7519c483af4d8c])) (.tip
    ([0x417ae1e4674fdc483af4d8c]))) (.fork (.tip ([0x417ae1e4874f5c463afcd8c])) (.tip
    ([0x417ae1e3d74fdc483b18d8c])))) (.fork (.fork (.tip ([0x417ae1e4874fdc463af4d8c])) (.tip
    ([0x417ae1e3d74fdc483b18d8c]))) (.tip ([0x417ae1e3f7521c463af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x417ae1e4874f5c3f3b18d8c])) (.tip ([0x417ae1e3f74f5c463b20d8c]))) (.tip
    ([0x417ae1e3f7521c463af4d8c]))) (.fork (.fork (.tip ([0x417ae1e3f7521c463af4d8c])) (.tip
    ([0x417ae1e3f74f5c483b18d8c]))) (.tip ([0x417ae1e4674fdc483af4d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x417ae1e3f7519c483af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.fork (.tip
    ([0x417ae1e4874f5c463afcd8c])) (.tip ([0x417ae1e3f74f5c483b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e4874f5c3f3b18d8c])) (.tip ([0x417ae1e4874f5c3f3b18d8c]))) (.tip
    ([0x417ae1e4674fdc483af4d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3d74fdc463b20d8c])) (.tip
    ([0x417ae1e3d74fdc463b20d8c]))) (.tip ([0x417ae1e4874fdc463af4d8c]))) (.fork (.fork (.tip
    ([0x417ae1e3f74f5c483b18d8c])) (.tip ([0x417ae1e3d74fdc483b18d8c]))) (.tip
    ([0x417ae1e3d74fdc463b20d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e4674fdc483af4d8c])) (.tip ([0x417ae1e4874f5c3f3b18d8c]))) (.fork (.tip
    ([0x417ae1e4674fdc483af4d8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3d74fdc463b20d8c])) (.tip ([0x417ae1e3d74fdc463b20d8c]))) (.tip
    ([0x417ae1e3f74f5c483b18d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e4874fdc3d3b18d8c])) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.tip ([0x417ae1e4874f5c3f3b18d8c]))) (.fork (.fork (.tip
    ([0x417ae1e4674fdc483af4d8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c]))) (.tip
    ([0x417ae1e4674f5c483afcd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e3f74f5c483b18d8c])) (.tip ([0x417ae1e3f74f5c463b20d8c]))) (.fork (.tip
    ([0x417ae1e3f7521c463af4d8c])) (.tip ([0x417ae1e3d74fdc483b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e4674f5c483afcd8c])) (.tip ([0x417ae1e3d74fdc483b18d8c]))) (.tip
    ([0x417ae1e4674fdc483af4d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3f74f5c483b18d8c])) (.tip
    ([0x417ae1e3d74fdc463b20d8c]))) (.tip ([0x417ae1e4874f5c463afcd8c]))) (.fork (.fork (.tip
    ([0x417ae1e3f74f5c483b18d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e3f7521c463af4d8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e487519c3f3af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.fork (.tip
    ([0x417ae1e4874f5c463afcd8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3d74fdc463b20d8c])) (.tip ([0x417ae1e3f74f5c463b20d8c]))) (.tip
    ([0x417ae1e487519c3f3af4d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e4874fdc463af4d8c])) (.tip
    ([0x417ae1e3d74fdc463b20d8c]))) (.tip ([0x417ae1e4674fdc483af4d8c]))) (.fork (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c]))) (.tip
    ([0x417ae1e3f74f5c483b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e487519c3f3af4d8c])) (.tip ([0x417ae1e3d74fdc483b18d8c]))) (.fork (.tip
    ([0x417ae1e3f7521c463af4d8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3f7519c483af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e4674fdc483af4d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3f74f5c483b18d8c])) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.tip ([0x417ae1e4874fdc463af4d8c]))) (.fork (.fork (.tip
    ([0x417ae1e3f74f5c463b20d8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c]))) (.tip
    ([0x417ae1e3f7519c483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e3f7521c3d3b18d8c])) (.tip ([0x417ae1e4874f5c3f3b18d8c]))) (.fork (.tip
    ([0x417ae1e3f7519c483af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3f74f5c463b20d8c])) (.tip ([0x417ae1e3f74f5c463b20d8c]))) (.tip
    ([0x417ae1e4674fdc483af4d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3d74fdc463b20d8c])) (.tip
    ([0x417ae1e4874fdc463af4d8c]))) (.tip ([0x417ae1e4674f5c483afcd8c]))) (.fork (.fork (.tip
    ([0x417ae1e4674fdc483af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e4874f5c463afcd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e3f7521c3d3b18d8c])) (.tip ([0x417ae1e4874fdc463af4d8c]))) (.tip
    ([0x417ae1e3f7521c463af4d8c]))) (.fork (.fork (.tip ([0x417ae1e3d74fdc463b20d8c])) (.tip
    ([0x417ae1e3d74fdc483b18d8c]))) (.tip ([0x417ae1e4674f5c483afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e4874f5c3f3b18d8c]))) (.tip
    ([0x417ae1e3f7521c463af4d8c]))) (.fork (.fork (.tip ([0x417ae1e4874f5c463afcd8c])) (.tip
    ([0x417ae1e3f74f5c483b18d8c]))) (.tip ([0x417ae1e3f74f5c483b18d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x417ae1e3f7521c463af4d8c])) (.tip
    ([0x417ae1e3f7519c483af4d8c]))) (.fork (.tip ([0x417ae1e4874f5c463afcd8c])) (.tip
    ([0x417ae1e3f74f5c483b18d8c])))) (.fork (.fork (.tip ([0x417ae1e3d74fdc463b20d8c])) (.tip
    ([0x417ae1e3f74f5c483b18d8c]))) (.tip ([0x417ae1e4874f5c463afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x417ae1e4874f5c3f3b18d8c])) (.tip ([0x417ae1e3d74fdc463b20d8c]))) (.tip
    ([0x417ae1e4674f5c483afcd8c]))) (.fork (.fork (.tip ([0x417ae1e3f7521c463af4d8c])) (.tip
    ([0x417ae1e3f7521c3d3b18d8c]))) (.tip ([0x417ae1e4674f5c483afcd8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x417ae1e487519c3f3af4d8c])) (.tip ([0x417ae1e4874f5c3f3b18d8c]))) (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e3d74fdc483b18d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3d74fdc463b20d8c])) (.tip
    ([0x417ae1e3d74fdc463b20d8c]))) (.tip ([0x417ae1e4874fdc463af4d8c]))) (.fork (.fork (.tip
    ([0x417ae1e4874f5c463afcd8c])) (.tip ([0x417ae1e4874f5c3f3b18d8c]))) (.tip
    ([0x417ae1e3f74f5c483b18d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e4674f5c483afcd8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c]))) (.fork (.tip
    ([0x417ae1e3d74fdc483b18d8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3f74f5c463b20d8c])) (.tip ([0x417ae1e4874f5c463afcd8c]))) (.tip
    ([0x417ae1e4674f5c483afcd8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3f74f5c463b20d8c])) (.tip
    ([0x417ae1e4874fdc463af4d8c]))) (.tip ([0x417ae1e4874fdc3d3b18d8c]))) (.fork (.fork (.tip
    ([0x417ae1e3f7519c483af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e4674fdc483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e4874fdc463af4d8c]))) (.fork (.tip
    ([0x417ae1e3f7521c463af4d8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3f74f5c463b20d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e3f74f5c483b18d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e4874f5c463afcd8c])) (.tip
    ([0x417ae1e4874f5c3f3b18d8c]))) (.tip ([0x417ae1e3f74f5c463b20d8c]))) (.fork (.fork (.tip
    ([0x417ae1e4874fdc463af4d8c])) (.tip ([0x417ae1e3d74fdc483b18d8c]))) (.tip
    ([0x417ae1e3f74f5c483b18d8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e3f7521c463af4d8c])) (.tip ([0x417ae1e3f74f5c463b20d8c]))) (.fork (.tip
    ([0x417ae1e4674f5c483afcd8c])) (.tip ([0x417ae1e3d74fdc483b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3f74f5c463b20d8c])) (.tip ([0x417ae1e3f74f5c463b20d8c]))) (.tip
    ([0x417ae1e4674f5c483afcd8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3f7521c3d3b18d8c])) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.tip ([0x417ae1e4674f5c483afcd8c]))) (.fork (.fork (.tip
    ([0x417ae1e3f74f5c483b18d8c])) (.tip ([0x417ae1e4874fdc3d3b18d8c]))) (.tip
    ([0x417ae1e3f7519c483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e4874f5c3f3b18d8c])) (.tip ([0x417ae1e4874f5c463afcd8c]))) (.fork (.tip
    ([0x417ae1e3f7521c463af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e487519c3f3af4d8c])) (.tip ([0x417ae1e4874f5c3f3b18d8c]))) (.tip
    ([0x417ae1e3f7519c483af4d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e3f74f5c483b18d8c])) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.tip ([0x417ae1e3f7521c463af4d8c]))) (.fork (.fork (.tip
    ([0x417ae1e3d74fdc463b20d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e4874f5c463afcd8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e3f7521c3d3b18d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.fork (.tip
    ([0x417ae1e4874f5c463afcd8c])) (.tip ([0x417ae1e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x417ae1e3f7521c463af4d8c])) (.tip ([0x417ae1e4874f5c3f3b18d8c]))) (.tip
    ([0x417ae1e3f74f5c483b18d8c])))) (.fork (.fork (.fork (.tip ([0x417ae1e4874fdc463af4d8c])) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.tip ([0x417ae1e4874fdc463af4d8c]))) (.fork (.fork (.tip
    ([0x417ae1e4674f5c483afcd8c])) (.tip ([0x417ae1e3d74fdc483b18d8c]))) (.tip
    ([0x417ae1e3f7521c463af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417ae1e4874f5c463afcd8c])) (.tip ([0x417ae1e3f7521c463af4d8c]))) (.tip
    ([0x417ae1e3d74fdc463b20d8c]))) (.fork (.fork (.tip ([0x417ae1e3d74fdc463b20d8c])) (.tip
    ([0x417ae1e3d74fdc483b18d8c]))) (.tip ([0x417ae1e3f7519c483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x417ae1e4674fdc483af4d8c])) (.tip ([0x417ae1e3f74f5c483b18d8c]))) (.tip
    ([0x417ae1e3f74f5c463b20d8c]))) (.fork (.fork (.tip ([0x417ae1e4874fdc3d3b18d8c])) (.tip
    ([0x417ae1e3d74fdc483b18d8c]))) (.tip ([0x417ae1e3f7519c483af4d8c])))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x387b05e487519c3f3af4d8c])) (.tip
    ([0x387b05e3f7519c483af4d8c]))) (.fork (.tip ([0x387b05e4874fdc3d3b18d8c])) (.tip
    ([0x387b05e3f74f5c483b18d8c])))) (.fork (.fork (.tip ([0x387b05e3f7519c483af4d8c])) (.tip
    ([0x387b05e3d74fdc483b18d8c]))) (.tip ([0x387b05e4874fdc463af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x387b05e4874f5c463afcd8c])) (.tip ([0x387b05e4874f5c463afcd8c]))) (.tip
    ([0x387b05e3d74fdc463b20d8c]))) (.fork (.fork (.tip ([0x387b05e4874fdc463af4d8c])) (.tip
    ([0x387b05e3f74f5c483b18d8c]))) (.tip ([0x387b05e4674f5c483afcd8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.fork (.tip
    ([0x387b05e4874f5c463afcd8c])) (.tip ([0x387b05e4874f5c3f3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e4874f5c3f3b18d8c])) (.tip ([0x387b05e4874fdc3d3b18d8c]))) (.tip
    ([0x387b05e4674fdc483af4d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e4874fdc463af4d8c])) (.tip
    ([0x387b05e3d74fdc463b20d8c]))) (.tip ([0x387b05e3f7521c463af4d8c]))) (.fork (.fork (.tip
    ([0x387b05e4874f5c3f3b18d8c])) (.tip ([0x387b05e3d74fdc483b18d8c]))) (.tip
    ([0x387b05e3f74f5c463b20d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e3f74f5c463b20d8c]))) (.fork (.tip
    ([0x387b05e3f74f5c483b18d8c])) (.tip ([0x387b05e4874fdc3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e4874fdc463af4d8c]))) (.tip
    ([0x387b05e3f74f5c483b18d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3f7521c3d3b18d8c])) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.tip ([0x387b05e4674f5c483afcd8c]))) (.fork (.fork (.tip
    ([0x387b05e3d74fdc483b18d8c])) (.tip ([0x387b05e3f7521c3d3b18d8c]))) (.tip
    ([0x387b05e4674f5c483afcd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e487519c3f3af4d8c])) (.tip ([0x387b05e3f74f5c463b20d8c]))) (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e4674f5c483afcd8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e4674fdc483af4d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3f74f5c483b18d8c])) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.tip ([0x387b05e4874f5c463afcd8c]))) (.fork (.fork (.tip
    ([0x387b05e4874f5c3f3b18d8c])) (.tip ([0x387b05e3d74fdc483b18d8c]))) (.tip
    ([0x387b05e4874fdc463af4d8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e4674fdc483af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e3d74fdc483b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e3d74fdc463b20d8c])) (.tip ([0x387b05e3d74fdc483b18d8c]))) (.tip
    ([0x387b05e487519c3f3af4d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e487519c3f3af4d8c])) (.tip
    ([0x387b05e3d74fdc463b20d8c]))) (.tip ([0x387b05e4674f5c483afcd8c]))) (.fork (.fork (.tip
    ([0x387b05e3f74f5c463b20d8c])) (.tip ([0x387b05e3f7521c3d3b18d8c]))) (.tip
    ([0x387b05e4674f5c483afcd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e487519c3f3af4d8c])) (.tip ([0x387b05e4874f5c3f3b18d8c]))) (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e487519c3f3af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e4674f5c483afcd8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3d74fdc463b20d8c])) (.tip
    ([0x387b05e3d74fdc463b20d8c]))) (.tip ([0x387b05e3f7521c463af4d8c]))) (.fork (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e4874fdc3d3b18d8c]))) (.tip
    ([0x387b05e3f7519c483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e4874fdc3d3b18d8c])) (.tip ([0x387b05e3f7521c463af4d8c]))) (.fork (.tip
    ([0x387b05e3d74fdc483b18d8c])) (.tip ([0x387b05e4874f5c3f3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e3f74f5c463b20d8c])) (.tip ([0x387b05e4874f5c463afcd8c]))) (.tip
    ([0x387b05e4674f5c483afcd8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3f74f5c463b20d8c])) (.tip
    ([0x387b05e3f7521c463af4d8c]))) (.tip ([0x387b05e4674f5c483afcd8c]))) (.fork (.fork (.tip
    ([0x387b05e4674fdc483af4d8c])) (.tip ([0x387b05e3d74fdc483b18d8c]))) (.tip
    ([0x387b05e4674fdc483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e3f7521c463af4d8c])) (.tip ([0x387b05e4874f5c463afcd8c]))) (.tip
    ([0x387b05e4874fdc463af4d8c]))) (.fork (.fork (.tip ([0x387b05e3f74f5c463b20d8c])) (.tip
    ([0x387b05e3d74fdc483b18d8c]))) (.tip ([0x387b05e3f7519c483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x387b05e4874f5c463afcd8c])) (.tip ([0x387b05e4874fdc3d3b18d8c]))) (.tip
    ([0x387b05e4874fdc463af4d8c]))) (.fork (.fork (.tip ([0x387b05e3f7521c463af4d8c])) (.tip
    ([0x387b05e3d74fdc483b18d8c]))) (.tip ([0x387b05e3f7521c3d3b18d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x387b05e4874fdc463af4d8c])) (.tip
    ([0x387b05e3f7519c483af4d8c]))) (.fork (.tip ([0x387b05e4874f5c463afcd8c])) (.tip
    ([0x387b05e3f74f5c483b18d8c])))) (.fork (.fork (.tip ([0x387b05e4874fdc463af4d8c])) (.tip
    ([0x387b05e3f74f5c483b18d8c]))) (.tip ([0x387b05e4874f5c463afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e3d74fdc463b20d8c]))) (.tip
    ([0x387b05e4674fdc483af4d8c]))) (.fork (.fork (.tip ([0x387b05e3f74f5c463b20d8c])) (.tip
    ([0x387b05e4874f5c3f3b18d8c]))) (.tip ([0x387b05e3f7519c483af4d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x387b05e4674fdc483af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e4874fdc3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e4874f5c3f3b18d8c])) (.tip ([0x387b05e4874fdc3d3b18d8c]))) (.tip
    ([0x387b05e3f7519c483af4d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3d74fdc463b20d8c])) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.tip ([0x387b05e3f7521c463af4d8c]))) (.fork (.fork (.tip
    ([0x387b05e3d74fdc483b18d8c])) (.tip ([0x387b05e4874f5c3f3b18d8c]))) (.tip
    ([0x387b05e3f7519c483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e4674f5c483afcd8c])) (.tip ([0x387b05e4874fdc3d3b18d8c]))) (.fork (.tip
    ([0x387b05e4674f5c483afcd8c])) (.tip ([0x387b05e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e3d74fdc463b20d8c])) (.tip ([0x387b05e3f74f5c463b20d8c]))) (.tip
    ([0x387b05e4674f5c483afcd8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3f7521c463af4d8c])) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.fork (.fork (.tip
    ([0x387b05e3f7519c483af4d8c])) (.tip ([0x387b05e3f7521c3d3b18d8c]))) (.tip
    ([0x387b05e3d74fdc483b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e3f7519c483af4d8c])) (.tip ([0x387b05e3f74f5c463b20d8c]))) (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e4874fdc3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e4674fdc483af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e3f74f5c483b18d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3f74f5c483b18d8c])) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.tip ([0x387b05e4874f5c463afcd8c]))) (.fork (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e3d74fdc483b18d8c]))) (.tip
    ([0x387b05e4874fdc463af4d8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e3f7519c483af4d8c])) (.tip ([0x387b05e3d74fdc483b18d8c]))) (.fork (.tip
    ([0x387b05e4674f5c483afcd8c])) (.tip ([0x387b05e4874fdc3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e3f7521c463af4d8c])) (.tip ([0x387b05e3d74fdc463b20d8c]))) (.tip
    ([0x387b05e4674f5c483afcd8c])))) (.fork (.fork (.fork (.tip ([0x387b05e487519c3f3af4d8c])) (.tip
    ([0x387b05e3d74fdc463b20d8c]))) (.tip ([0x387b05e3f7519c483af4d8c]))) (.fork (.fork (.tip
    ([0x387b05e3f74f5c483b18d8c])) (.tip ([0x387b05e3f7521c3d3b18d8c]))) (.tip
    ([0x387b05e4674fdc483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e487519c3f3af4d8c])) (.tip ([0x387b05e4874fdc3d3b18d8c]))) (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e3f7519c483af4d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3f74f5c483b18d8c])) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.tip ([0x387b05e4874fdc463af4d8c]))) (.fork (.fork (.tip
    ([0x387b05e3d74fdc463b20d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e4674fdc483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e4874fdc3d3b18d8c])) (.tip ([0x387b05e4874fdc3d3b18d8c]))) (.fork (.tip
    ([0x387b05e4674fdc483af4d8c])) (.tip ([0x387b05e4874fdc3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e3f7521c463af4d8c])) (.tip ([0x387b05e3f74f5c463b20d8c]))) (.tip
    ([0x387b05e3f7519c483af4d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e4874fdc463af4d8c])) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.tip ([0x387b05e4874fdc463af4d8c]))) (.fork (.fork (.tip
    ([0x387b05e4674f5c483afcd8c])) (.tip ([0x387b05e3d74fdc483b18d8c]))) (.tip
    ([0x387b05e4874fdc463af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e3f7521c3d3b18d8c])) (.tip ([0x387b05e4874fdc463af4d8c]))) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.fork (.fork (.tip ([0x387b05e3d74fdc463b20d8c])) (.tip
    ([0x387b05e3f74f5c483b18d8c]))) (.tip ([0x387b05e4674fdc483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x387b05e3f7521c463af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e4874f5c463afcd8c]))) (.fork (.fork (.tip ([0x387b05e4874f5c463afcd8c])) (.tip
    ([0x387b05e3d74fdc483b18d8c]))) (.tip ([0x387b05e3f74f5c483b18d8c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x387b05e3f7519c483af4d8c])) (.tip
    ([0x387b05e4674fdc483af4d8c]))) (.fork (.tip ([0x387b05e4874f5c463afcd8c])) (.tip
    ([0x387b05e3d74fdc483b18d8c])))) (.fork (.fork (.tip ([0x387b05e4874fdc463af4d8c])) (.tip
    ([0x387b05e3d74fdc483b18d8c]))) (.tip ([0x387b05e3f7521c463af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x387b05e4874f5c3f3b18d8c])) (.tip ([0x387b05e3f74f5c463b20d8c]))) (.tip
    ([0x387b05e3f7521c463af4d8c]))) (.fork (.fork (.tip ([0x387b05e3f7521c463af4d8c])) (.tip
    ([0x387b05e3f74f5c483b18d8c]))) (.tip ([0x387b05e4674fdc483af4d8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x387b05e3f7519c483af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.fork (.tip
    ([0x387b05e4874f5c463afcd8c])) (.tip ([0x387b05e3f74f5c483b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e4874f5c3f3b18d8c])) (.tip ([0x387b05e4874f5c3f3b18d8c]))) (.tip
    ([0x387b05e4674fdc483af4d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3d74fdc463b20d8c])) (.tip
    ([0x387b05e3d74fdc463b20d8c]))) (.tip ([0x387b05e4874fdc463af4d8c]))) (.fork (.fork (.tip
    ([0x387b05e3f74f5c483b18d8c])) (.tip ([0x387b05e3d74fdc483b18d8c]))) (.tip
    ([0x387b05e3d74fdc463b20d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e4674fdc483af4d8c])) (.tip ([0x387b05e4874f5c3f3b18d8c]))) (.fork (.tip
    ([0x387b05e4674fdc483af4d8c])) (.tip ([0x387b05e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e3d74fdc463b20d8c])) (.tip ([0x387b05e3d74fdc463b20d8c]))) (.tip
    ([0x387b05e3f74f5c483b18d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e4874fdc3d3b18d8c])) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.tip ([0x387b05e4874f5c3f3b18d8c]))) (.fork (.fork (.tip
    ([0x387b05e4674fdc483af4d8c])) (.tip ([0x387b05e4874fdc3d3b18d8c]))) (.tip
    ([0x387b05e4674f5c483afcd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e3f74f5c483b18d8c])) (.tip ([0x387b05e3f74f5c463b20d8c]))) (.fork (.tip
    ([0x387b05e3f7521c463af4d8c])) (.tip ([0x387b05e3d74fdc483b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e4674f5c483afcd8c])) (.tip ([0x387b05e3d74fdc483b18d8c]))) (.tip
    ([0x387b05e4674fdc483af4d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3f74f5c483b18d8c])) (.tip
    ([0x387b05e3d74fdc463b20d8c]))) (.tip ([0x387b05e4874f5c463afcd8c]))) (.fork (.fork (.tip
    ([0x387b05e3f74f5c483b18d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e3f7521c463af4d8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e487519c3f3af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.fork (.tip
    ([0x387b05e4874f5c463afcd8c])) (.tip ([0x387b05e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e3d74fdc463b20d8c])) (.tip ([0x387b05e3f74f5c463b20d8c]))) (.tip
    ([0x387b05e487519c3f3af4d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e4874fdc463af4d8c])) (.tip
    ([0x387b05e3d74fdc463b20d8c]))) (.tip ([0x387b05e4674fdc483af4d8c]))) (.fork (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e3f7521c3d3b18d8c]))) (.tip
    ([0x387b05e3f74f5c483b18d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e487519c3f3af4d8c])) (.tip ([0x387b05e3d74fdc483b18d8c]))) (.fork (.tip
    ([0x387b05e3f7521c463af4d8c])) (.tip ([0x387b05e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e3f7519c483af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e4674fdc483af4d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3f74f5c483b18d8c])) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.tip ([0x387b05e4874fdc463af4d8c]))) (.fork (.fork (.tip
    ([0x387b05e3f74f5c463b20d8c])) (.tip ([0x387b05e4874fdc3d3b18d8c]))) (.tip
    ([0x387b05e3f7519c483af4d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e3f7521c3d3b18d8c])) (.tip ([0x387b05e4874f5c3f3b18d8c]))) (.fork (.tip
    ([0x387b05e3f7519c483af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e3f74f5c463b20d8c])) (.tip ([0x387b05e3f74f5c463b20d8c]))) (.tip
    ([0x387b05e4674fdc483af4d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3d74fdc463b20d8c])) (.tip
    ([0x387b05e4874fdc463af4d8c]))) (.tip ([0x387b05e4674f5c483afcd8c]))) (.fork (.fork (.tip
    ([0x387b05e4674fdc483af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e4874f5c463afcd8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e3f7521c3d3b18d8c])) (.tip ([0x387b05e4874fdc463af4d8c]))) (.tip
    ([0x387b05e3f7521c463af4d8c]))) (.fork (.fork (.tip ([0x387b05e3d74fdc463b20d8c])) (.tip
    ([0x387b05e3d74fdc483b18d8c]))) (.tip ([0x387b05e4674f5c483afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e4874f5c3f3b18d8c]))) (.tip
    ([0x387b05e3f7521c463af4d8c]))) (.fork (.fork (.tip ([0x387b05e4874f5c463afcd8c])) (.tip
    ([0x387b05e3f74f5c483b18d8c]))) (.tip ([0x387b05e3f74f5c483b18d8c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x387b05e3f7521c463af4d8c])) (.tip
    ([0x387b05e3f7519c483af4d8c]))) (.fork (.tip ([0x387b05e4874f5c463afcd8c])) (.tip
    ([0x387b05e3f74f5c483b18d8c])))) (.fork (.fork (.tip ([0x387b05e3d74fdc463b20d8c])) (.tip
    ([0x387b05e3f74f5c483b18d8c]))) (.tip ([0x387b05e4874f5c463afcd8c])))) (.fork (.fork (.fork
    (.tip ([0x387b05e4874f5c3f3b18d8c])) (.tip ([0x387b05e3d74fdc463b20d8c]))) (.tip
    ([0x387b05e4674f5c483afcd8c]))) (.fork (.fork (.tip ([0x387b05e3f7521c463af4d8c])) (.tip
    ([0x387b05e3f7521c3d3b18d8c]))) (.tip ([0x387b05e4674f5c483afcd8c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x387b05e487519c3f3af4d8c])) (.tip ([0x387b05e4874f5c3f3b18d8c]))) (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e3d74fdc483b18d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3d74fdc463b20d8c])) (.tip
    ([0x387b05e3d74fdc463b20d8c]))) (.tip ([0x387b05e4874fdc463af4d8c]))) (.fork (.fork (.tip
    ([0x387b05e4874f5c463afcd8c])) (.tip ([0x387b05e4874f5c3f3b18d8c]))) (.tip
    ([0x387b05e3f74f5c483b18d8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e4674f5c483afcd8c])) (.tip ([0x387b05e3f7521c3d3b18d8c]))) (.fork (.tip
    ([0x387b05e3d74fdc483b18d8c])) (.tip ([0x387b05e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e3f74f5c463b20d8c])) (.tip ([0x387b05e4874f5c463afcd8c]))) (.tip
    ([0x387b05e4674f5c483afcd8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3f74f5c463b20d8c])) (.tip
    ([0x387b05e4874fdc463af4d8c]))) (.tip ([0x387b05e4874fdc3d3b18d8c]))) (.fork (.fork (.tip
    ([0x387b05e3f7519c483af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e4674fdc483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e4874fdc463af4d8c]))) (.fork (.tip
    ([0x387b05e3f7521c463af4d8c])) (.tip ([0x387b05e4874fdc3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e3f74f5c463b20d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e3f74f5c483b18d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e4874f5c463afcd8c])) (.tip
    ([0x387b05e4874f5c3f3b18d8c]))) (.tip ([0x387b05e3f74f5c463b20d8c]))) (.fork (.fork (.tip
    ([0x387b05e4874fdc463af4d8c])) (.tip ([0x387b05e3d74fdc483b18d8c]))) (.tip
    ([0x387b05e3f74f5c483b18d8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e3f7521c463af4d8c])) (.tip ([0x387b05e3f74f5c463b20d8c]))) (.fork (.tip
    ([0x387b05e4674f5c483afcd8c])) (.tip ([0x387b05e3d74fdc483b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e3f74f5c463b20d8c])) (.tip ([0x387b05e3f74f5c463b20d8c]))) (.tip
    ([0x387b05e4674f5c483afcd8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3f7521c3d3b18d8c])) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.tip ([0x387b05e4674f5c483afcd8c]))) (.fork (.fork (.tip
    ([0x387b05e3f74f5c483b18d8c])) (.tip ([0x387b05e4874fdc3d3b18d8c]))) (.tip
    ([0x387b05e3f7519c483af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e4874f5c3f3b18d8c])) (.tip ([0x387b05e4874f5c463afcd8c]))) (.fork (.tip
    ([0x387b05e3f7521c463af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e487519c3f3af4d8c])) (.tip ([0x387b05e4874f5c3f3b18d8c]))) (.tip
    ([0x387b05e3f7519c483af4d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e3f74f5c483b18d8c])) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.tip ([0x387b05e3f7521c463af4d8c]))) (.fork (.fork (.tip
    ([0x387b05e3d74fdc463b20d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e4874f5c463afcd8c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e3f7521c3d3b18d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.fork (.tip
    ([0x387b05e4874f5c463afcd8c])) (.tip ([0x387b05e3f7521c3d3b18d8c])))) (.fork (.fork (.tip
    ([0x387b05e3f7521c463af4d8c])) (.tip ([0x387b05e4874f5c3f3b18d8c]))) (.tip
    ([0x387b05e3f74f5c483b18d8c])))) (.fork (.fork (.fork (.tip ([0x387b05e4874fdc463af4d8c])) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.tip ([0x387b05e4874fdc463af4d8c]))) (.fork (.fork (.tip
    ([0x387b05e4674f5c483afcd8c])) (.tip ([0x387b05e3d74fdc483b18d8c]))) (.tip
    ([0x387b05e3f7521c463af4d8c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x387b05e4874f5c463afcd8c])) (.tip ([0x387b05e3f7521c463af4d8c]))) (.tip
    ([0x387b05e3d74fdc463b20d8c]))) (.fork (.fork (.tip ([0x387b05e3d74fdc463b20d8c])) (.tip
    ([0x387b05e3d74fdc483b18d8c]))) (.tip ([0x387b05e3f7519c483af4d8c])))) (.fork (.fork (.fork
    (.tip ([0x387b05e4674fdc483af4d8c])) (.tip ([0x387b05e3f74f5c483b18d8c]))) (.tip
    ([0x387b05e3f74f5c463b20d8c]))) (.fork (.fork (.tip ([0x387b05e4874fdc3d3b18d8c])) (.tip
    ([0x387b05e3d74fdc483b18d8c]))) (.tip ([0x387b05e3f7519c483af4d8c]))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x467921d3f3b04d88])) (.tip ([0x4878fdd463b04d88]))) (.fork (.tip
    ([0x3f7919d483b04d88])) (.tip ([0x3f7921d413b18d88])))) (.fork (.fork (.tip
    ([0x3f7905d463b20d88])) (.tip ([0x3f7905d483b18d88]))) (.tip ([0x4678fdd483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x467921d3f3b04d88])) (.tip ([0x3f7905d463b20d88]))) (.tip
    ([0x417919d483afcd88]))) (.fork (.fork (.tip ([0x4678fdd483b04d88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x3f7905d463b20d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f7921d463b04d88])) (.tip ([0x3f7905d463b20d88]))) (.tip ([0x4178fdd463b20d88]))) (.fork
    (.fork (.tip ([0x4178fdd463b20d88])) (.tip ([0x4878fdd413b18d88]))) (.tip
    ([0x4678fdd483b04d88])))) (.fork (.fork (.fork (.tip ([0x3f7905d463b20d88])) (.tip
    ([0x4178fdd463b20d88]))) (.tip ([0x4878fdd463b04d88]))) (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd483b18d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3f7921d463b04d88])) (.tip ([0x4178fdd463b20d88]))) (.fork
    (.tip ([0x4878fdd463b04d88])) (.tip ([0x3f7921d413b18d88])))) (.fork (.fork (.tip
    ([0x4878fdd463b04d88])) (.tip ([0x4878fdd413b18d88]))) (.tip ([0x4678fdd483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x4178fdd463b20d88])) (.tip ([0x4178fdd483b18d88]))) (.tip
    ([0x3f7921d463b04d88]))) (.fork (.fork (.tip ([0x3f7921d463b04d88])) (.tip
    ([0x3f7905d483b18d88]))) (.tip ([0x3f7921d463b04d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x467921d3f3b04d88])) (.tip ([0x4178fdd463b20d88]))) (.tip ([0x3f7905d463b20d88]))) (.fork
    (.fork (.tip ([0x4178fdd463b20d88])) (.tip ([0x3f7905d483b18d88]))) (.tip
    ([0x3f7919d483b04d88])))) (.fork (.fork (.fork (.tip ([0x4878fdd463b04d88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x3f7921d463b04d88]))) (.fork (.fork (.tip
    ([0x417919d483afcd88])) (.tip ([0x4878fdd413b18d88]))) (.tip ([0x4678fdd483b04d88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3f7919d483b04d88])) (.tip ([0x4178fdd483b18d88])))
    (.fork (.tip ([0x3f7921d463b04d88])) (.tip ([0x4178fdd483b18d88])))) (.fork (.fork (.tip
    ([0x3f7905d463b20d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x3f7905d483b18d88])))) (.fork
    (.fork (.fork (.tip ([0x4878fdd413b18d88])) (.tip ([0x3f7905d463b20d88]))) (.tip
    ([0x4178fdd483b18d88]))) (.fork (.fork (.tip ([0x417921d3f3b18d88])) (.tip
    ([0x3f7905d483b18d88]))) (.tip ([0x4678fdd483b04d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x467921d3f3b04d88])) (.tip ([0x4178fdd463b20d88]))) (.tip ([0x417921d463afcd88]))) (.fork
    (.fork (.tip ([0x3f7905d463b20d88])) (.tip ([0x3f7905d483b18d88]))) (.tip
    ([0x4678fdd483b04d88])))) (.fork (.fork (.fork (.tip ([0x4178fdd483b18d88])) (.tip
    ([0x417921d3f3b18d88]))) (.tip ([0x4878fdd463b04d88]))) (.fork (.fork (.tip
    ([0x3f7921d413b18d88])) (.tip ([0x417921d3f3b18d88]))) (.tip ([0x4678fdd483b04d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3f7921d413b18d88])) (.tip ([0x3f7921d463b04d88]))) (.tip
    ([0x4178fdd463b20d88]))) (.fork (.fork (.tip ([0x3f7921d463b04d88])) (.tip
    ([0x4878fdd413b18d88]))) (.tip ([0x417919d483afcd88])))) (.fork (.fork (.fork (.tip
    ([0x3f7921d463b04d88])) (.tip ([0x3f7905d483b18d88]))) (.tip ([0x3f7921d463b04d88]))) (.fork
    (.fork (.tip ([0x417921d3f3b18d88])) (.tip ([0x3f7905d483b18d88]))) (.tip
    ([0x3f7921d463b04d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x4878fdd463b04d88])) (.tip
    ([0x3f7905d463b20d88]))) (.tip ([0x417919d483afcd88]))) (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x3f7921d413b18d88]))) (.tip ([0x417921d463afcd88])))) (.fork
    (.fork (.fork (.tip ([0x417921d463afcd88])) (.tip ([0x417921d3f3b18d88]))) (.tip
    ([0x467921d3f3b04d88]))) (.fork (.fork (.tip ([0x3f7905d483b18d88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd463b20d88])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3f7921d463b04d88])) (.tip ([0x4178fdd483b18d88]))) (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x4878fdd413b18d88])))) (.fork (.fork (.tip
    ([0x3f7921d463b04d88])) (.tip ([0x3f7905d483b18d88]))) (.tip ([0x3f7919d483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x467921d3f3b04d88])) (.tip ([0x4178fdd463b20d88]))) (.tip
    ([0x417921d3f3b18d88]))) (.fork (.fork (.tip ([0x3f7919d483b04d88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x4678fdd483b04d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3f7919d483b04d88])) (.tip ([0x3f7905d463b20d88]))) (.tip ([0x4878fdd463b04d88]))) (.fork
    (.fork (.tip ([0x3f7905d463b20d88])) (.tip ([0x4178fdd483b18d88]))) (.tip
    ([0x4678fdd483b04d88])))) (.fork (.fork (.fork (.tip ([0x3f7905d463b20d88])) (.tip
    ([0x3f7905d463b20d88]))) (.tip ([0x3f7921d463b04d88]))) (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x4878fdd413b18d88]))) (.tip ([0x4678fdd483b04d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x417919d483afcd88])) (.tip ([0x417921d463afcd88]))) (.tip
    ([0x3f7921d463b04d88]))) (.fork (.fork (.tip ([0x467921d3f3b04d88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x417919d483afcd88])))) (.fork (.fork (.fork (.tip
    ([0x3f7905d463b20d88])) (.tip ([0x3f7905d483b18d88]))) (.tip ([0x417921d463afcd88]))) (.fork
    (.fork (.tip ([0x3f7905d463b20d88])) (.tip ([0x4178fdd483b18d88]))) (.tip
    ([0x4878fdd463b04d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x4678fdd483b04d88])) (.tip
    ([0x4178fdd463b20d88]))) (.tip ([0x3f7919d483b04d88]))) (.fork (.fork (.tip
    ([0x4878fdd463b04d88])) (.tip ([0x417921d3f3b18d88]))) (.tip ([0x417921d463afcd88])))) (.fork
    (.fork (.fork (.tip ([0x4678fdd483b04d88])) (.tip ([0x4178fdd483b18d88]))) (.tip
    ([0x417921d463afcd88]))) (.fork (.fork (.tip ([0x417919d483afcd88])) (.tip
    ([0x4878fdd413b18d88]))) (.tip ([0x4178fdd483b18d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4678fdd483b04d88])) (.tip ([0x417921d3f3b18d88]))) (.fork (.tip
    ([0x3f7921d463b04d88])) (.tip ([0x3f7921d413b18d88])))) (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x4878fdd413b18d88]))) (.tip ([0x3f7919d483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x417921d3f3b18d88])) (.tip ([0x3f7921d413b18d88]))) (.tip
    ([0x417919d483afcd88]))) (.fork (.fork (.tip ([0x3f7905d483b18d88])) (.tip
    ([0x3f7905d483b18d88]))) (.tip ([0x3f7919d483b04d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x467921d3f3b04d88])) (.tip ([0x3f7921d463b04d88]))) (.tip ([0x4178fdd463b20d88]))) (.fork
    (.fork (.tip ([0x417921d463afcd88])) (.tip ([0x3f7905d483b18d88]))) (.tip
    ([0x417919d483afcd88])))) (.fork (.fork (.fork (.tip ([0x3f7921d463b04d88])) (.tip
    ([0x417921d3f3b18d88]))) (.tip ([0x3f7921d463b04d88]))) (.fork (.fork (.tip
    ([0x3f7921d463b04d88])) (.tip ([0x3f7921d413b18d88]))) (.tip ([0x4678fdd483b04d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3f7921d413b18d88])) (.tip ([0x4178fdd463b20d88]))) (.tip
    ([0x417921d463afcd88]))) (.fork (.fork (.tip ([0x417919d483afcd88])) (.tip
    ([0x3f7921d413b18d88]))) (.tip ([0x4678fdd483b04d88])))) (.fork (.fork (.fork (.tip
    ([0x3f7921d463b04d88])) (.tip ([0x4178fdd463b20d88]))) (.tip ([0x3f7921d463b04d88]))) (.fork
    (.fork (.tip ([0x3f7921d463b04d88])) (.tip ([0x3f7905d483b18d88]))) (.tip
    ([0x4878fdd413b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x4878fdd413b18d88])) (.tip
    ([0x4178fdd463b20d88]))) (.tip ([0x4678fdd483b04d88]))) (.fork (.fork (.tip
    ([0x3f7905d483b18d88])) (.tip ([0x3f7921d413b18d88]))) (.tip ([0x4178fdd463b20d88])))) (.fork
    (.fork (.fork (.tip ([0x3f7905d463b20d88])) (.tip ([0x3f7905d483b18d88]))) (.tip
    ([0x417919d483afcd88]))) (.fork (.fork (.tip ([0x4678fdd483b04d88])) (.tip
    ([0x4878fdd413b18d88]))) (.tip ([0x3f7921d413b18d88]))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x4678fdd483b04d88])) (.tip ([0x3f7921d413b18d88]))) (.fork (.tip
    ([0x417919d483afcd88])) (.tip ([0x4878fdd413b18d88])))) (.fork (.fork (.tip
    ([0x4878fdd463b04d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x3f7919d483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x3f7921d463b04d88])) (.tip ([0x4178fdd463b20d88]))) (.tip
    ([0x417921d3f3b18d88]))) (.fork (.fork (.tip ([0x4678fdd483b04d88])) (.tip
    ([0x3f7905d483b18d88]))) (.tip ([0x4678fdd483b04d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4678fdd483b04d88])) (.tip ([0x3f7905d463b20d88]))) (.tip ([0x3f7921d463b04d88]))) (.fork
    (.fork (.tip ([0x4178fdd463b20d88])) (.tip ([0x3f7905d483b18d88]))) (.tip
    ([0x3f7919d483b04d88])))) (.fork (.fork (.fork (.tip ([0x3f7905d463b20d88])) (.tip
    ([0x3f7921d463b04d88]))) (.tip ([0x3f7921d463b04d88]))) (.fork (.fork (.tip
    ([0x4878fdd463b04d88])) (.tip ([0x3f7905d483b18d88]))) (.tip ([0x4178fdd483b18d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3f7919d483b04d88])) (.tip ([0x3f7921d463b04d88]))) (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x417921d3f3b18d88])))) (.fork (.fork (.tip
    ([0x3f7921d463b04d88])) (.tip ([0x4878fdd413b18d88]))) (.tip ([0x3f7919d483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x4178fdd463b20d88])) (.tip ([0x3f7905d483b18d88]))) (.tip
    ([0x3f7921d463b04d88]))) (.fork (.fork (.tip ([0x4178fdd463b20d88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x417921d463afcd88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x467921d3f3b04d88])) (.tip ([0x3f7921d463b04d88]))) (.tip ([0x4878fdd463b04d88]))) (.fork
    (.fork (.tip ([0x4178fdd463b20d88])) (.tip ([0x417921d3f3b18d88]))) (.tip
    ([0x3f7919d483b04d88])))) (.fork (.fork (.fork (.tip ([0x3f7919d483b04d88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x4878fdd463b04d88]))) (.fork (.fork (.tip
    ([0x3f7919d483b04d88])) (.tip ([0x4878fdd413b18d88]))) (.tip ([0x4178fdd483b18d88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x467921d3f3b04d88])) (.tip ([0x3f7921d413b18d88])))
    (.fork (.tip ([0x3f7921d463b04d88])) (.tip ([0x3f7905d483b18d88])))) (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x417921d3f3b18d88]))) (.tip ([0x417919d483afcd88])))) (.fork
    (.fork (.fork (.tip ([0x3f7921d413b18d88])) (.tip ([0x4178fdd463b20d88]))) (.tip
    ([0x3f7921d413b18d88]))) (.fork (.fork (.tip ([0x4178fdd483b18d88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x4178fdd463b20d88]))) (.tip ([0x4878fdd463b04d88]))) (.fork
    (.fork (.tip ([0x3f7921d463b04d88])) (.tip ([0x3f7905d483b18d88]))) (.tip
    ([0x417919d483afcd88])))) (.fork (.fork (.fork (.tip ([0x4178fdd483b18d88])) (.tip
    ([0x3f7921d413b18d88]))) (.tip ([0x417921d463afcd88]))) (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x3f7905d483b18d88]))) (.tip ([0x3f7919d483b04d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x4878fdd413b18d88])) (.tip ([0x4878fdd463b04d88]))) (.tip
    ([0x3f7921d463b04d88]))) (.fork (.fork (.tip ([0x467921d3f3b04d88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd483b18d88])))) (.fork (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4878fdd463b04d88]))) (.fork
    (.fork (.tip ([0x4178fdd483b18d88])) (.tip ([0x4178fdd483b18d88]))) (.tip
    ([0x4178fdd483b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x4878fdd413b18d88])) (.tip
    ([0x3f7905d463b20d88]))) (.tip ([0x3f7919d483b04d88]))) (.fork (.fork (.tip
    ([0x3f7921d463b04d88])) (.tip ([0x417921d3f3b18d88]))) (.tip ([0x4878fdd463b04d88])))) (.fork
    (.fork (.fork (.tip ([0x3f7921d463b04d88])) (.tip ([0x4178fdd483b18d88]))) (.tip
    ([0x4178fdd483b18d88]))) (.fork (.fork (.tip ([0x3f7905d483b18d88])) (.tip
    ([0x3f7921d413b18d88]))) (.tip ([0x4178fdd463b20d88])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4878fdd463b04d88])) (.tip ([0x3f7905d483b18d88]))) (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x4878fdd413b18d88])))) (.fork (.fork (.tip
    ([0x3f7905d463b20d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4678fdd483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x4878fdd413b18d88])) (.tip ([0x4178fdd463b20d88]))) (.tip
    ([0x4178fdd483b18d88]))) (.fork (.fork (.tip ([0x3f7919d483b04d88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417919d483afcd88])) (.tip ([0x3f7905d463b20d88]))) (.tip ([0x3f7921d463b04d88]))) (.fork
    (.fork (.tip ([0x3f7905d463b20d88])) (.tip ([0x4178fdd483b18d88]))) (.tip
    ([0x3f7919d483b04d88])))) (.fork (.fork (.fork (.tip ([0x4178fdd483b18d88])) (.tip
    ([0x4178fdd463b20d88]))) (.tip ([0x417921d463afcd88]))) (.fork (.fork (.tip
    ([0x3f7921d413b18d88])) (.tip ([0x3f7921d413b18d88]))) (.tip ([0x4178fdd483b18d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x417919d483afcd88])) (.tip ([0x3f7921d463b04d88]))) (.tip
    ([0x4878fdd463b04d88]))) (.fork (.fork (.tip ([0x4678fdd483b04d88])) (.tip
    ([0x3f7921d413b18d88]))) (.tip ([0x3f7919d483b04d88])))) (.fork (.fork (.fork (.tip
    ([0x3f7921d463b04d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4878fdd463b04d88]))) (.fork
    (.fork (.tip ([0x3f7905d463b20d88])) (.tip ([0x3f7905d483b18d88]))) (.tip
    ([0x4178fdd463b20d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7921d463b04d88])) (.tip
    ([0x4178fdd463b20d88]))) (.tip ([0x417919d483afcd88]))) (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x417921d3f3b18d88]))) (.tip ([0x3f7921d463b04d88])))) (.fork
    (.fork (.fork (.tip ([0x3f7921d463b04d88])) (.tip ([0x4178fdd483b18d88]))) (.tip
    ([0x467921d3f3b04d88]))) (.fork (.fork (.tip ([0x417919d483afcd88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x3f7905d483b18d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4878fdd463b04d88])) (.tip ([0x4178fdd463b20d88]))) (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x417921d3f3b18d88])))) (.fork (.fork (.tip
    ([0x4878fdd463b04d88])) (.tip ([0x4878fdd413b18d88]))) (.tip ([0x4678fdd483b04d88])))) (.fork
    (.fork (.fork (.tip ([0x4878fdd463b04d88])) (.tip ([0x417921d3f3b18d88]))) (.tip
    ([0x417919d483afcd88]))) (.fork (.fork (.tip ([0x417921d463afcd88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x417919d483afcd88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x467921d3f3b04d88])) (.tip ([0x4878fdd463b04d88]))) (.tip ([0x3f7905d463b20d88]))) (.fork
    (.fork (.tip ([0x4878fdd463b04d88])) (.tip ([0x4178fdd483b18d88]))) (.tip
    ([0x3f7905d483b18d88])))) (.fork (.fork (.fork (.tip ([0x417921d463afcd88])) (.tip
    ([0x3f7921d413b18d88]))) (.tip ([0x4878fdd463b04d88]))) (.fork (.fork (.tip
    ([0x417919d483afcd88])) (.tip ([0x417921d3f3b18d88]))) (.tip ([0x4178fdd483b18d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x4878fdd413b18d88])) (.tip ([0x3f7905d463b20d88]))) (.tip
    ([0x4878fdd463b04d88]))) (.fork (.fork (.tip ([0x3f7919d483b04d88])) (.tip
    ([0x417921d3f3b18d88]))) (.tip ([0x3f7919d483b04d88])))) (.fork (.fork (.fork (.tip
    ([0x3f7905d463b20d88])) (.tip ([0x3f7905d463b20d88]))) (.tip ([0x417921d463afcd88]))) (.fork
    (.fork (.tip ([0x3f7921d463b04d88])) (.tip ([0x4178fdd483b18d88]))) (.tip
    ([0x4178fdd483b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3f7921d463b04d88])) (.tip
    ([0x3f7905d463b20d88]))) (.tip ([0x417919d483afcd88]))) (.fork (.fork (.tip
    ([0x3f7919d483b04d88])) (.tip ([0x417921d3f3b18d88]))) (.tip ([0x4178fdd463b20d88])))) (.fork
    (.fork (.fork (.tip ([0x3f7905d463b20d88])) (.tip ([0x3f7905d483b18d88]))) (.tip
    ([0x3f7919d483b04d88]))) (.fork (.fork (.tip ([0x4178fdd483b18d88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x4878fdd413b18d88])))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x417919d483afcd88]))) (.tip ([0x4178fdd463b20d88])))
    (.fork (.tip ([0x417919d483afcd88])) (.tip ([0x4178fdd463b20d88])))) (.fork (.fork (.fork (.tip
    ([0x417919d483afcd88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x417921d463afcd88])) (.tip ([0x417921d3f3b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x417919d483afcd88])) (.tip ([0x4178fdd483b18d88])))) (.fork (.fork (.tip
    ([0x4178fdd483b18d88])) (.tip ([0x4178fdd483b18d88]))) (.fork (.tip ([0x4178fdd483b18d88]))
    (.tip ([0x4178fdd483b18d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417919d483afcd88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x417921d3f3b18d88])) (.tip ([0x4178fdd483b18d88])))) (.fork (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x417919d483afcd88]))) (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x417921d463afcd88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4178fdd483b18d88])) (.tip ([0x4178fdd463b20d88]))) (.tip ([0x417921d3f3b18d88]))) (.fork
    (.tip ([0x4178fdd483b18d88])) (.tip ([0x417921d463afcd88])))) (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x417919d483afcd88]))) (.fork (.tip ([0x417921d463afcd88]))
    (.tip ([0x417919d483afcd88]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x4178fdd463b20d88]))) (.tip ([0x417921d3f3b18d88]))) (.fork
    (.tip ([0x417919d483afcd88])) (.tip ([0x417919d483afcd88])))) (.fork (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x417919d483afcd88]))) (.tip ([0x4178fdd463b20d88]))) (.fork
    (.tip ([0x417921d463afcd88])) (.tip ([0x4178fdd483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x417921d463afcd88]))) (.tip ([0x417921d3f3b18d88]))) (.fork
    (.tip ([0x417921d3f3b18d88])) (.tip ([0x417921d463afcd88])))) (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x4178fdd463b20d88]))) (.fork (.tip ([0x417919d483afcd88]))
    (.tip ([0x417919d483afcd88])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417919d483afcd88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x4178fdd483b18d88])) (.tip ([0x4178fdd483b18d88])))) (.fork (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x417921d3f3b18d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x417921d463afcd88])) (.tip ([0x4178fdd483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4178fdd483b18d88])) (.tip ([0x4178fdd463b20d88]))) (.tip ([0x417921d463afcd88]))) (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x417919d483afcd88])))) (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x417921d463afcd88]))) (.fork (.tip ([0x417921d3f3b18d88]))
    (.tip ([0x4178fdd483b18d88])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x417921d463afcd88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x4178fdd483b18d88])) (.tip ([0x4178fdd463b20d88])))) (.fork (.fork (.fork (.tip
    ([0x4178fdd483b18d88])) (.tip ([0x417921d463afcd88]))) (.tip ([0x4178fdd463b20d88]))) (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x4178fdd483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x417921d3f3b18d88]))) (.tip ([0x417919d483afcd88]))) (.fork
    (.tip ([0x4178fdd483b18d88])) (.tip ([0x417921d3f3b18d88])))) (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x4178fdd483b18d88]))) (.fork (.tip ([0x417921d463afcd88]))
    (.tip ([0x4178fdd463b20d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x417919d483afcd88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x417921d3f3b18d88])) (.tip ([0x4178fdd463b20d88])))) (.fork (.fork (.fork (.tip
    ([0x417919d483afcd88])) (.tip ([0x4178fdd463b20d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x417919d483afcd88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x417921d463afcd88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x4178fdd483b18d88])))) (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x417921d3f3b18d88]))) (.fork (.tip ([0x4178fdd483b18d88]))
    (.tip ([0x4178fdd483b18d88]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x417919d483afcd88]))) (.tip ([0x417921d463afcd88]))) (.fork
    (.tip ([0x4178fdd483b18d88])) (.tip ([0x417919d483afcd88])))) (.fork (.fork (.fork (.tip
    ([0x4178fdd483b18d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd463b20d88]))) (.fork
    (.tip ([0x417919d483afcd88])) (.tip ([0x417921d463afcd88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417919d483afcd88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x417921d3f3b18d88])) (.tip ([0x417921d463afcd88])))) (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x417921d463afcd88]))) (.fork (.tip ([0x417919d483afcd88]))
    (.tip ([0x4178fdd463b20d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x4178fdd483b18d88])))) (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x4178fdd483b18d88]))) (.fork (.tip ([0x417921d3f3b18d88]))
    (.tip ([0x4178fdd483b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x417921d463afcd88])) (.tip
    ([0x4178fdd463b20d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork (.tip ([0x417921d3f3b18d88]))
    (.tip ([0x4178fdd463b20d88])))) (.fork (.fork (.tip ([0x4178fdd483b18d88])) (.tip
    ([0x417921d463afcd88]))) (.fork (.tip ([0x4178fdd483b18d88])) (.tip
    ([0x417919d483afcd88]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x417921d463afcd88]))) (.fork
    (.tip ([0x417919d483afcd88])) (.tip ([0x4178fdd463b20d88])))) (.fork (.fork (.fork (.tip
    ([0x4178fdd483b18d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x417921d3f3b18d88]))) (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x417919d483afcd88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x417919d483afcd88]))) (.fork
    (.tip ([0x417919d483afcd88])) (.tip ([0x4178fdd463b20d88])))) (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x417921d3f3b18d88]))) (.fork (.tip ([0x4178fdd463b20d88]))
    (.tip ([0x4178fdd483b18d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4178fdd483b18d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x417921d463afcd88]))) (.fork
    (.tip ([0x417919d483afcd88])) (.tip ([0x417921d463afcd88])))) (.fork (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x417921d3f3b18d88]))) (.tip ([0x4178fdd463b20d88]))) (.fork
    (.tip ([0x4178fdd483b18d88])) (.tip ([0x417919d483afcd88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x4178fdd483b18d88])) (.tip ([0x4178fdd483b18d88])))) (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x417921d463afcd88]))) (.fork (.tip ([0x4178fdd483b18d88]))
    (.tip ([0x417921d3f3b18d88]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x417921d3f3b18d88]))) (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x4178fdd483b18d88])))) (.fork (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x4178fdd463b20d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x4178fdd483b18d88])) (.tip ([0x417921d463afcd88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x417919d483afcd88])) (.tip ([0x4178fdd463b20d88]))) (.tip ([0x417921d463afcd88]))) (.fork
    (.tip ([0x4178fdd483b18d88])) (.tip ([0x4178fdd483b18d88])))) (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x4178fdd483b18d88]))) (.fork (.tip ([0x4178fdd463b20d88]))
    (.tip ([0x4178fdd483b18d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x417919d483afcd88]))) (.tip ([0x417919d483afcd88]))) (.fork
    (.tip ([0x4178fdd483b18d88])) (.tip ([0x417921d3f3b18d88])))) (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x4178fdd463b20d88]))) (.fork (.tip ([0x4178fdd483b18d88]))
    (.tip ([0x417921d3f3b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x417919d483afcd88])) (.tip
    ([0x4178fdd463b20d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork (.tip ([0x4178fdd463b20d88]))
    (.tip ([0x4178fdd483b18d88])))) (.fork (.fork (.tip ([0x4178fdd463b20d88])) (.tip
    ([0x417921d3f3b18d88]))) (.fork (.tip ([0x417921d3f3b18d88])) (.tip
    ([0x4178fdd483b18d88])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x417919d483afcd88]))) (.tip ([0x417921d463afcd88]))) (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x4178fdd463b20d88])))) (.fork (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x417921d463afcd88]))) (.tip ([0x4178fdd463b20d88]))) (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x417921d3f3b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x4178fdd463b20d88])))) (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x417919d483afcd88]))) (.fork (.tip ([0x417921d463afcd88]))
    (.tip ([0x417921d463afcd88])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x4178fdd483b18d88])) (.tip ([0x4178fdd463b20d88]))) (.tip ([0x417921d3f3b18d88]))) (.fork
    (.tip ([0x4178fdd463b20d88])) (.tip ([0x4178fdd463b20d88])))) (.fork (.fork (.fork (.tip
    ([0x417919d483afcd88])) (.tip ([0x4178fdd463b20d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x4178fdd483b18d88])) (.tip ([0x4178fdd483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4178fdd483b18d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd483b18d88]))) (.fork
    (.tip ([0x417921d463afcd88])) (.tip ([0x417919d483afcd88])))) (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x4178fdd463b20d88]))) (.fork (.tip ([0x4178fdd483b18d88]))
    (.tip ([0x4178fdd483b18d88]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x4178fdd463b20d88]))) (.tip ([0x417921d463afcd88]))) (.fork
    (.tip ([0x417921d463afcd88])) (.tip ([0x4178fdd463b20d88])))) (.fork (.fork (.fork (.tip
    ([0x4178fdd483b18d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x4178fdd463b20d88]))) (.fork
    (.tip ([0x417921d463afcd88])) (.tip ([0x4178fdd483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4178fdd463b20d88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x417919d483afcd88]))) (.fork
    (.tip ([0x417921d3f3b18d88])) (.tip ([0x4178fdd463b20d88])))) (.fork (.fork (.tip
    ([0x4178fdd483b18d88])) (.tip ([0x417921d463afcd88]))) (.fork (.tip ([0x4178fdd463b20d88]))
    (.tip ([0x4178fdd483b18d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x417921d463afcd88])) (.tip ([0x4178fdd483b18d88]))) (.tip ([0x417921d463afcd88]))) (.fork
    (.tip ([0x4178fdd483b18d88])) (.tip ([0x4178fdd483b18d88])))) (.fork (.fork (.tip
    ([0x417921d3f3b18d88])) (.tip ([0x4178fdd483b18d88]))) (.fork (.tip ([0x4178fdd463b20d88]))
    (.tip ([0x417921d3f3b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x417921d463afcd88])) (.tip
    ([0x4178fdd483b18d88]))) (.tip ([0x417919d483afcd88]))) (.fork (.tip ([0x4178fdd463b20d88]))
    (.tip ([0x4178fdd463b20d88])))) (.fork (.fork (.tip ([0x417919d483afcd88])) (.tip
    ([0x4178fdd463b20d88]))) (.fork (.tip ([0x417921d463afcd88])) (.tip
    ([0x4178fdd483b18d88])))))))))) i)

/-- The stage with 31 crossings scanned. -/
noncomputable def stage31 : Stage :=
  readStage 31 394 4 [56, 61, 42, 59, 52, 57, 46, 54, 55, 40, 53, 49, 50, 51,
  21, 48, 44, 47, 14, 45, 36, 43, 38, 41, 34, 39, 32, 37, 0, 35, 30, 33, 9, 31, 24, 28, 23, 26, 17,
  25, 20, 22, 19, 3, 18, 5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1, 2, 7] [(1, 7), (2, 6), (7, 5), (4,
  8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15, 3), (5, 17), (16, 14), (3, 19),
  (18, 14), (19, 21), (20, 22), (22, 14), (17, 25), (25, 23), (23, 27), (26, 14), (24, 28), (28, 0),
  (9, 31), (31, 29), (30, 32), (33, 29), (0, 34), (35, 29), (32, 36), (37, 29), (34, 38), (39, 27),
  (38, 40), (41, 29), (36, 42), (43, 29), (14, 44), (45, 27), (44, 46), (47, 21), (21, 48), (49,
  50), (51, 46), (40, 52), (53, 27), (46, 54), (55, 27), (52, 56), (57, 29), (42, 58), (59, 29),
  (56, 60), (61, 27)] (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [] 0 125 [0x1100bc3608080c86c0c4020000501100bc3a08080040220174741010004004]))
  (.tip (readGen [0x3a78f0e84] 8 135
  [0x3a0620200075009005d3c3a0c081840220178e8101021403802f1d1d060404a01300bc7474181005800a,
  0x36080828c01c0178e811d36081026e01e017874d8302095808805e3a040411600f00bc36080820ef00bc,
  0xf009d]))) (.fork (.tip (readGen [0x3c74e8e84] 10 137
  [0x3a0c0811602201786c1010205d01786c0bc040007901100ba3a08080dce80bc3605e0278e81010044015,
  0xf00bc746c181028dd01786c0bc040009d01100ba3a6c1810260e81786c0bc04e8e8202046807805e3a,
  0x3a6c201048c03c02e8e82786c102042803c02f1d1b060410200f009d746c1810405d01886c0c404000e6,
  0xac022013af1d1b080414901100bc3ae8d840209e008805d1d360c0825e01e017474d8302092008805e3a,
  0x1e013ae8d83020bb3c0310e817809d1b0404158780621b033013a3608082])) (.tip (readGen
  [0x1d78f0d84] 15 145
  [0x8804eba360c08240021013a6c101046404802e8e9b06040d300f809d36080816201c013a6c1010174006,
  0x3e02f1d02020c080])))) (.fork (.fork (.tip (readGen [0x3c3ae8d84] 11 139
  [0x360808212022017474d830203a007c05d1b040406f00e80bc3a09d1b040804d3a05e1b02f010000fc008,
  0xf809d3608082d601f017474d83020a5807c05e3a040411401080ba])) (.tip (readGen [0xe8e9d78f0d86]
  8 136 [0x4402f1d02020b7807805e3a040412b00f009d360808224024013a6c10100c8004]))) (.tip
  (readGen [0xe8e82] 16 146
  [0x1400ba787418102e004802e9e1d06040b27806a3a0340e81906c0cc080006100f00ba78741810084008,
  0x22013af0d83020c1807805e1d360c08242f00c43a062020006a007805d1d04040bc])))) (.fork (.fork (.fork
  (.tip (readGen [] 17 147 [0x3c02e9e1d06040477805e1b03101000088002])) (.tip (readGen
  [0x3c3ae8d84] 16 147
  [0x220178e810104840440274d8202081808805d1b04040b800e00ba36080816401e01746c1010084005]))) (.tip
  (readGen [0xf1d3a3a74d86] 11 140
  [0x8601f01746c10104f404202e8e8202047007c05d1d040408300f00bc36080807202101746c10100d4007,
  0x7c05d1b040415700f80ba3608082]))) (.fork (.fork (.tip (readGen [0xe8e82] 16 146
  [0x4402f0e820205bbc02f0d818808000c20220174741010080003])) (.tip (readGen [0x3a3af0d84] 15
  145 [0xc801e013a6c101047803c02e8e8202083007805e1b04040ce01400bc3608080c0022013a6c101016c007,
  0x8805e3a040418500e00bc7408082]))) (.tip (readGen [0x3c3ae8d84] 5 131
  [0x3a6c18104980480275d1b06040d901100ba786c18100f1e0178740c4040002a01100bc746c181009c007,
  0xf00bc7408e9b040813a00f00bc7408e9b040813900e00ba]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0xf0e82] 4 130
  [0x7805d1b04040e07805e1d031010000ec03c02f1d023a6c102009004402e8e82786c102002c004])) (.tip
  (readGen [0x3c3ae8d84] 8 135
  [0x360c0813401c01787413a360810094740c102010327405c1b03e010000c805002f0e82746c1020058010,
  0xf601c0178e811d3608101f401c0178e8d8302075007005d3c360c081d202c013ae8d8302061009004eba,
  0xa2014017474d830209bba02e0e81606c0a80600112780643a02e0e81906c0c8080011100c009d3608081,
  0xa005e3a0474d82040b7806004e9b040415400c009d3608082]))) (.tip (readGen [0xf0e9d74e8d86] 13
  142 [0x780621b02f01000144001]))) (.fork (.fork (.tip (readGen [0xf0e9d74e8d86] 13 142
  [0x360808128f00c4740621d0310d818810000b8f00c47405e1d02f0d817810000a201f01786c101007000c,
  0x360c082b601e013af0d8302064008805d3c360c0815201f013ae8d8302053807c05e1b040409500f80ba,
  0x1200bc3a6c18105e803c02f1d023a6c10205a003e0274d82020b3807805d1d])) (.tip (readGen
  [0x75d3a78f0d86] 12 140
  [0x1100bc7408e9b04080a800f00bc7408e9b040809301100bc7408e9b040808400f80bc3a6c1810068009,
  0x7808002f2e80bc3606202000b9007c05d3c3a0c082cc740c43606202787410105100440275e1b0604115,
  0x1d02f0d81]))) (.tip (readGen [0xe8e82] 15 144
  [0x67006005d3c3a0c0816cf00e03a0641b0320180018003802e9e1d060405d00f00bc3a6c1810114008,
  0x1e017874d830208f007805d1d04f0d82040833c02e0d819008001a4f00bc7406202])))) (.fork (.fork (.fork
  (.tip (readGen [0x3c3ae8d84] 8 135
  [0x4040fb00f009d746c181030803c0275d1b060409a01100bc74080812ce80c43a0581b02d018000c800d,
  0x4dc03802f1d023a6c10204ace81886c0c40400112740621b02f0100044403c02f1d0202083808804e9b,
  0x3c02f1d023a6c10205bc0440274d82020aa008804e9b040415101100ba3a6c181])) (.tip (readGen
  [0xf0e9d74e8d86] 10 138
  [0x2e9e1b060409100f00ba786c181023403c02f0d8202045807805d1b040408200d009d786c1810044012,
  0x7804e9b04040e5011009d360808146022017474d8302051008804eba360c0814001e01786c1010264044,
  0x5c024013a6c10104b4e81886c0c4040012301100ba36080821401a013a6c10104080380274d820207680,
  0x220178e811d3608102b0024017874d83020a4ba02f0d817808002]))) (.tip (readGen [0x3a78f0e84] 17
  147 [0x1e01886c0bc04000b4780641b02e0100011c002]))) (.fork (.fork (.tip (readGen
  [0x3c3a74d84] 13 141
  [0x360c0808601f0174f0d830201c1d02f8d817c080006e01e0174f0e9b080401e01080ba786c1810070018,
  0x171d0170740b804f0d820202abc02f0e81886c0c806e8d8202028807805d1d04f0d8204027807c05e3a,
  0x7805e1d02f8d81740dd1d04040a73a0611b0308100025003002f1d1d3610080bc740b43605a02746c101,
  0x40414f00f00ba3a6c181033404c02e8ebc361008190740c236061020005d3a02f0e817809e1b04040a9,
  0x5e804202e8e9b060416d00f00bc7474d84020b4008805d1d360c082ce6c0c80274d82020ad807804e9b,
  0x8805e1d360c082fa021017474d83020bd808805d3c3a6c201])) (.tip (readGen [0x3a3af0d84] 10 139
  [0x220178e8101056004402e8e820209e009004e9b040412e011009d36080824601e01786c1010044005]))) (.tip
  (readGen [0x3a3af0d84] 5 131
  [0x3a031008004e403e02f0d8202079008404e9b04040de00f00bc7408080f80220174741010098005])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0xf0e82] 2 128
  [0x4402f0d820206d007804e9b040400e01100ba3a08080120220178e8101001c004])) (.tip (readGen
  [0xf0e9d74e8d86] 10 138
  [0x7805e3a040409801100ba786c181024403c02f0d8202045807805e3a040403e00f009d786c1810044010,
  0x7805e1d0310100048c0380274d8202081007804e9b04040ed01100ba3a6c181028803c02f0d820204c80,
  0x1100bc3a6c181052404402e8e9b060413c00f00bc74080825ef00bc3a0620200097008804e9b040412d,
  0x1100bc7408e9b0408158]))) (.fork (.tip (readGen [0x3a78f0e84] 11 139
  [0x7c080011e01f01786c101022404402f1d023a6c10201d004202e9e1b060405300f80bc7474181013400e,
  0x20a1807c05e3a040413101080bc7408082120210178741010279e018c740c83606303000491d02f8d81,
  0x440274d82020bc007804e9b040415000f009d36080829801f0178e811d36081029601f017874d83])) (.tip
  (readGen [0x1d78f0d84] 18 149 [0x22017874101062404402f1d023a6c1020120002])))) (.fork
  (.fork (.tip (readGen [0x3a78f0e84] 19 151 [])) (.tip (readGen [0x75d3a78f0d86] 10
  138 [0x1100bc3a09d1b04080a001200bc7408e9b040809100f00bc7408e9b040808d01200bc3a6c181004400a,
  0x310d817808002920220178e8e830209e007804ebc360c0825c02201787410104b403c0275e1b0604123,
  0x220174f0e83020ac3a]))) (.tip (readGen [0xe8e82] 14 144
  [0xfe0240178e8101034404802f1d0202064809005e1d04040ab01100bc3a08080ae0220178741010104006,
  0xf00bc3608082])))) (.fork (.fork (.fork (.tip (readGen [0xf0e9d74e8d86] 6 132
  [0x275e1b06040e200e00bc7408e9b040807d00c00ba786c18100b9e0188e80bc3a05e1b02f020000a400b,
  0x40812a01100ba3a6c181049dd0178740c436064030007e006004ebc360c081e801c013a6c10103cc038,
  0x7005e3a0474d820409fbc0320e81986c0d4060013301200bc7408e9b])) (.tip (readGen [0x3a3af0d84] 8
  135 [0x78e8101054404402f0e82020a33c02e1d01786c0bc060012b00f00ba360808136022013a6c1010258005,
  0x2201]))) (.tip (readGen [0xf0e82] 13 142
  [0x36081014e014017474d830202f3a02e0e81b06c0e0060005501100ba3a080809e01e0178e81010070009,
  0x3608102f4024017874d83020ad809005e3a3a0c08190f00b87405e1d0310d81a0100015201e01747413c,
  0x180178e811d]))) (.fork (.fork (.tip (readGen [0xf0e82] 3 128
  [0x310100036c03c02e8e82786c10201e004402e8d8202035008805e3a0474d82040119b02f00800040005,
  0x7805e1d])) (.tip (readGen [0xe8e9d78f0d86] 14 144
  [0x8024017474101060004202f1d02020b4807005d1d040415e00f809d36080823e01e01746c1010344006,
  0x1100bc7408083]))) (.tip (readGen [0xf0e82] 8 136
  [0x6e0220178e810103a804402f0d8202074807805d1d04040c201100ba3a080813402201746c10100c8006,
  0x11009d3608082]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 11 139
  [0x2f0e9b0604083010809d786c18101cde0184e80be3a05f1b0318200013403c02f0e82746c10200fc009,
  0x20a5808405d1d04f0d82040a1808405d1d04f0d820409e808405e1d040410901080ba78741810248042,
  0x1f013af0d83])) (.tip (readGen [0xf0e9d74e8d86] 11 138
  [0x2e8ebc36100809a022013ae9e1b08040397405c1b02e011d36080806ae80ba3605d023a6c10100d0016,
  0x8404eba360c080f40220174f0e9b08040747805e1b02f013a3608080e4e80c2360610278e8101014c03e,
  0x1ce80ba3a0611b02f01800231d01846c0c204000893a0611b030813a360808106021013ae8d830203d80,
  0x8d3a0308e817c0800228e80c436062023a6c1010291d017c6c0be04f0d82020491b02e00ba3608081,
  0x2f0e9b060415000f80bc3a6c1810531d018804e9b040414a7405e1b02f011d36080827ae80be3605f02,
  0x4202f1d023a6c10205ac03e]))) (.tip (readGen [0x3c3ae8d84] 11 139
  [0xfc0440275d1b060403900f00bc7408e9b040803500f80bc7408e9b0408034010809d746c1810048014,
  0x60407300f00ba786c18101c9d01846c0c204000537805f3a0308e81846c0c208000527405e1b02f0100,
  0x120220178e811d36081014801f0178e8d8302047807805d3c360c0811c01e0178e8101023003e02e8e9b,
  0x78e811d36081029401e0178e811d360810286e80c4360620200099008405d1b040410b01080ba3608082,
  0x8805e3a0474d82040ab807c05d1d360c0829602201]))) (.fork (.fork (.tip (readGen
  [0xf0e9d74e8d86] 16 146
  [0x3a6c102040c0380275d1b06040d6014009d786c18103500580275e1b060406101200ba786c1810084007,
  0x4802f0e9b06041833a05c1b02e0100048404802f1d02])) (.tip (readGen [0xe8e9d78f0d86] 11 140
  [0x210178e8101050c04202e8e8202039808804e9b040405301100ba36080807201f01746c1010048005]))) (.tip
  (readGen [0x3c74e8e84] 5 131
  [0x1f0178e810103c9e01886c0c404000d900f00ba3608080f801f01747410100ac004])))) (.fork (.fork (.fork
  (.tip (readGen [0x3a78f0e84] 14 143
  [0x60405f3a0701b03801000168e81706c0b8040005700f00bc740808084e80c43a06a1b03401800104014,
  0x2068807005d3c3a0c0817e01c0178e8d830205abc0320e819008001560240178e810101d805002e9e1d,
  0x2f1d023a6c102057803c02e9e1b060411f00f00bc36080821c0280178e811d36081020a0180174f0e83,
  0x474d82040c0007005e1d360c082fe024013a6c10105f803802f0e9b060416301200bc3a6c1810580048,
  0x18017874d83020c2006005e3a])) (.tip (readGen [0x3a3af0d84] 5 131
  [0x78e80c43a0621b031020004e40380275d1b060403c01100bc7408e9b040802a00e009d786c181009c005,
  0x1e0188e80bc3a0621b031020004e9e01]))) (.tip (readGen [0xf0e82] 17 148
  [0xf00bc7408081720220178741010088002]))) (.fork (.fork (.tip (readGen [0xf1d3a3a74d86] 4 130
  [0xf00ba3608081e0022017474101037004402f0d820206c1b02f0080002c004])) (.tip (readGen
  [0x75d3a78f0d86] 12 140
  [0xd9e01886c0bc040001d01080bc7408e9b040801b01180bc3a6c181006804402f0e82746c102004c01c,
  0x786c20101500440275e1b060405000f00bc3a09d1b040804e01100bc3a6c18100e804202f1d023a6c102,
  0xe00bc7408e9b040809300f00bc7408e9b0408084011009d3608080e2022013af0d830202c809804eba,
  0x2f0e81886c0c408000ee01100bc3a09d1b04080be01100bc7408e9b04080ac01080bc7408e9b04080a8,
  0x310d818809e1d040414400f009d786c181046c0480275e1b060411501080bc7408e9b040810c780623a,
  0x7005d3c3a0c082dc01f0174f0e83020b3007005d3c3a0c082c20220178e8101053804402f0e82020a69d,
  0x780621d02f0d81700c002f201e0174f0e83020b880]))) (.tip (readGen [0xe8e82] 8 136
  [0xde01e01786c101050404802f0d8202095808805e1d04040ea00f00bc7408081840220178e81010268006,
  0xf00bc3608082]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x3c74e8e84] 2 127 [0x1100bc3608080ee01e01747410101a003c02e8d82020331b03100800024004])) (.tip
  (readGen [0x3a3af0d84] 18 149 [0x7005d1d040418900f009d786c1810120002]))) (.fork (.tip
  (readGen [0xf0e82] 13 142
  [0x310d8178080015202201747413c36081014ef00b8740641d02e0d817010000aa01e017474101013c007,
  0x8805e3a0474d82040bd007805e1d360c082b601e0178e8e83020643a])) (.tip (readGen [0x3a3af0d84]
  15 145 [0x4402e8e82020af808805d3c360c081a601e01786c1010348003])))) (.fork (.fork (.tip
  (readGen [0x3c3ae8d84] 15 145
  [0x4002401746c10102d803c02e8d8202057007805d1b040405d00f00bc74080808a02401746c101007c007,
  0x3c0274d82020c2ba0310d818808002])) (.tip (readGen [0x3a3af0d84] 13 143
  [0x4402f0e82020bd007805d1b04040a701200bc7408080bc022013a6c1010170004]))) (.tip (readGen
  [0xe8e9d78f0d86] 10 138
  [0x8805e3a040410201100ba3a080820201e013ae8d8302048807804e9b040403e01100bc746c1810044005, 0x0]))))
  (.fork (.fork (.fork (.tip (readGen [0x75d3a78f0d86] 5 132
  [0x8805e1d040413a01200bc74080824c01e013a6c101009c003])) (.tip (readGen [0x3c3ae8d84] 11 139
  [0xa6f00be3a05e1b02f8180014804202f0e82746c10201340440275d1b0604039010809d746c181004800e,
  0x8405e3a040411a01080ba360808216022017474d8302039808405d1b040406f7805f1d0318d81900c000,
  0x3a6c10105ac03c02e8e9b060414b01180bc7408e9b0408143010809d36080827c740bc3605e020009900, 0x2101])))
  (.tip (readGen [0x3a3af0d84] 12 141
  [0x1f0178e810105b803e0274d820208d807c05d1b04040a601080bc3a080803a01f01786c1010068005]))) (.fork
  (.fork (.tip (readGen [0xf0d82] 1 126
  [0x7805e0100036007804e9b040406700f00ba3a08080ca01e0178741010030004])) (.tip (readGen
  [0xe8e9d78f0d86] 16 146 [0x7805d1d040418601100bc7408082ca02201746c1010188003]))) (.tip
  (readGen [0xe8e82] 10 138
  [0x39804402f0d8202072808805d3c3a0c0812201e0174741010061e0190e80c43a0621b03202000044009,
  0x7805d3c360c082b001e013af0d83020a4807805d1d04f0d820409e007805e1d360c082460220178e8101, 0x0])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [] 8 135
  [0x2f0e81786c0c8060004a00f00bc3a0808092f00bc740621d0310d8168100002c02201786c1010054007,
  0x1e01747413c360810256022017874101021404402e8e820203f3a])) (.tip (readGen [0xf0e9d74e8d86]
  12 140 [0x2e0100014004202e9e1b060403601100bc3a6c181007404a02e9e1b060401b011009d746c181004c012,
  0x310100024003c02e9e1b060408400f00bc3608080e201e01746c10101c1e01886c0c404000597405c1b,
  0x9af00bc3605e023a6c1010511d0190740b80400115011009d746c18102f803c02e9e1b06040a8740621b,
  0x1200bc3a6c18105e403c02f0e9b060417200f00bc7408e9b040816c00f009d3608082]))) (.tip (readGen
  [0x3c3a74d84] 14 143
  [0x746c181047c04802e9e1b06040ab3a0681b034010002a8e81c06c0e0040005601100ba786c1810104008,
  0x7005d1d360c0830801c013a6c10105d003c02e8e9b060416900f00bc]))) (.fork (.fork (.tip (readGen
  [0x3c3ae8d84] 13 143 [0x4402e8d8202054807004e9b040405e01100bc7408080b802401746c1010154004]))
  (.tip (readGen [0xe8e9d78f0d86] 9 136
  [0x36080812e01e013ae8d8302045009004eba360c0810c0220178e8d8302025807805e1d746c201005c015,
  0x88e80c43a05e1b02f0200031004402f1d1b06040c301100ba7874181028404802e9e1b060409f00f009d,
  0x3a6c101044c04402f1d023a6c102042003c02e8e820207f007805e3a04040f700e009d746c18103b1e01,
  0x60014201100bc7408e9b0408130740621d02e0d81780c0025801a0178e811d360810244e80c43606202,
  0x1e0178740c404001757805e1d0310100055404402f1d02020a93a02e0e81886c0c4]))) (.tip (readGen
  [0xe8e82] 17 148 [0xf00bc7408080c60220174741010088002])))) (.fork (.fork (.fork (.tip
  (readGen [0x3a3af0d84] 12 141
  [0x274d820202c809005e3a0474d820402a007805d1b040404e01100bc3a080803a02201786c101006800d,
  0xf00bc7408082c2f00b83a06402000a2007804e9b040411b01100bc3a08081dc02401746c10102f8044,
  0x1e01787410105e403c02f0e82020b9007805e3a040416e])) (.tip (readGen [0xf0d82] 7 134
  [0xe00bc3a080826a02401747410104a00380275e1b06040e800f00ba3a08081c6024013a6c10100b4006,
  0x3c0340e81906c0b80600136]))) (.tip (readGen [0x3a78f0e84] 18 149
  [0x780621b02d01000120001]))) (.fork (.fork (.tip (readGen [0x1d78f0d84] 12 141
  [0x7c05d1d040416e010809d3608081580210178e81010074003])) (.tip (readGen [0xf0d82] 15 144
  [0x5a9d0190740b03605c03000af809005d1d786c201034c0300275e1b060405d00f009d746c1810160005,
  0x740b83605c027474101]))) (.tip (readGen [0xe8e82] 7 134
  [0x7c05e1b04040f9740621d031010003e003c02f1d020207a807005d3c3a0c081d00220178e81010304008,
  0x1200ba3a09e1b040813601100bc3a0808200021017874d830207e80])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0x1d78f0d84] 2 127
  [0x786c181036803c0274d8202034007805d1d0404066780621d0310d81880c0001c0220178e81010034005,
  0xf009d])) (.tip (readGen [0xf0e82] 13 142
  [0x88740d4360680300054805005d1d360c080bcf00b0740641d03e0d81c010000aa022017474101013c00c,
  0xf00bc74080821a024017474101033c04802e8e8202065807005e3a3a0c0819001e01786c10102e9d01,
  0x1c013a6c10105f40300274d82020b9807004e9b040415c]))) (.tip (readGen [0xf0e9d74e8d86] 12 140
  [0x2f010001400440275e1b060403a01100ba786c181006c0420275e1b060401a012009d746c181004c00e,
  0xb4f00c836064023a6c1010511d0188740bc0400115011009d746c18102f9d0188740bc04000907405e1b,
  0x360c082f201e017874d83020b9007805e3a0474d82040b8807c05e3a0474d82040b3008805d1d360c082,
  0x8805e1d]))) (.fork (.fork (.tip (readGen [0xf0e82] 10 138
  [0x29404402f1d020204cbc02f1d0178740bc3605e0400048808805d1d040407900f00bc74741810044006,
  0xf00bc36080821401e013a6c101])) (.tip (readGen [0x75d3a78f0d86] 12 140
  [0x40407100f009d786c1810164e81786c0bc040001d01100bc7408e9b040801b01100bc3a6c181006800d,
  0x20b0807805e3a3a0c082b40220178e8101053804402f0e82020a6808805e3a0474d8204056008804e9b,
  0x1d02f0d817808002f2e80c43605e02000b9007805d3c3a0c082dc01c0174f0e83]))) (.tip (readGen
  [0xf1d3a3a74d86] 15 144
  [0x18003c02e8e82786c102017404802e8e9b060405b00f00ba3a6c181016005002e8e82786c102007c013,
  0x6040c001200ba3a09e1b04080b601200ba3a09e1b04080b100f00ba3a09e1b04080ae01400ba786c181,
  0x310d818810001aae80b03a0681b02801bc3608081a601e0174f0d83020673a0320080032803802e9e1b,
  0x2f0e82746c102060403802f1d1b060416400c009d746c181057c04402f1d1d361008240f00bc740621d,
  0x1100bc746c181061404402f0e82746c102060803c])))) (.fork (.fork (.fork (.tip (readGen
  [0xf0e82] 7 134
  [0x2080007805d1d04040f53a05c0100074008805d1d04040c100f00ba36080806001e01786c10100b4009,
  0x1e017474d83020a0008805e1d360c0826c022013a6c10104d404402f1d02])) (.tip (readGen
  [0xe8e9d78f0d86] 10 138
  [0x7408e9b040812300f00bc74080820401e017474101040403c0275d1b060408d00e00bc746c181004400b,
  0x310100055804402f1d1d060414901100ba787418104f00440274d8202097808805e3a040412d01100bc,
  0x1e0188e80c40400158740621b]))) (.tip (readGen [0xf0e82] 13 142
  [0x3a09e1b04080a700e00ba3a6c1810179d0190740c8040005501100ba3a080809e01f01746c101010c00a,
  0x40411c01100ba3a080819e01e01747413c36081018a01e0178e810102b5d0188740c404000a901100ba,
  0x7c05d1b]))) (.fork (.fork (.tip (readGen [0xf0d82] 2 128
  [0x8804e9b04040da01100ba3a08080da01e0178741010038003])) (.tip (readGen [0xe8e9d78f0d86] 13
  142 [0x8805d1d040415c01100bc74080819a01c013ae8d8302054806004eba360c080aa01f013a6c101010c009,
  0x4402e8e82020be809005d1d040417300f80bc7408082da740c43606202000b400]))) (.tip (readGen
  [0xf0e82] 10 138
  [0x399e0188e80bc3a0621b02f0200024403c02f0d8202041007805e1d040401801100bc74741810044009,
  0x3c02e8e9b060415801100ba3a6c181055804402e8d8202097808805e3a360c08246022017474101]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x3a78f0e84] 14 143
  [0x3802e9e1d06040d1740621d03101000104002])) (.tip (readGen [0x3c3ae8d84] 14 143
  [0x275d1b06040bf01200ba3608080ec0280178e8d830202d3a0320d8190080008801e01746c101010800e,
  0x3a062020008fbc0320e8170080023a01e0178e8101043805002e8e9b0604105014009d746c1810344048,
  0x7005e3a0474d82040c2008805e3a0474d82040b4809005e3a0474d82040b0007005d1d360c082bce80bc, 0x0])))
  (.tip (readGen [0xf1d3a3a74d86] 10 138
  [0x3a0621b0320180028004402f0d820204e807805d1d040408701100ba3a080810401e01786c10101e400d,
  0x9005d1b040412d00f00ba3a080821402201746c10103b404402e8d8202072808804eba360c08144e80c4,
  0x7805d1b040415300f00ba360808276024017474d830209700]))) (.fork (.fork (.tip (readGen
  [0xf0e9d74e8d86] 14 144
  [0x1c013a6c101061003c02f0d8202055807805d1b04040aa00f00bc3608080ae01c01746c1010158005])) (.tip
  (readGen [0x1d78f0d84] 14 143
  [0x32403802e8e9b060405f01200bc7408e9b040805a011009d746c181011004402f1d023a6c102010400b,
  0x11009d746c181047c0440275d1b060411d3a0641b0320100041404802e8e9b06040d101200ba3a6c181,
  0xe80b83a05c02000c0008805e1d040415d]))) (.tip (readGen [0x3c3a74d84] 5 131
  [0x1080ba3608081bc6c0c4020003c01080bc360808056022013a6c1010098004])))) (.fork (.fork (.fork (.tip
  (readGen [0x3c3a74d84] 6 133 [0x8805d1b040413300f009d36080824e01c01786c10100b8003]))
  (.tip (readGen [0xf0d82] 11 140 [0x7c05d1d040414300f809d36080810601f01787410101cc003])))
  (.tip (readGen [] 17 147
  [0x1e0174f0e830205a009005e3a3a0c080c6f00bc3a05c1b02d01800088003]))) (.fork (.fork (.tip
  (readGen [0xe8e9d78f0d86] 6 132
  [0x2f1d1b06040f400f80bc7408081e601a0178e8d83020713c02f0e818808000fa021013a6c10100bc007,
  0x780623a031010004fc04402f1d023a6c10204cc03c])) (.tip (readGen [0x3a3af0d84] 15 145
  [0xa601e01786c101033804402e8d8202065009005e1b040406000f009d3608080b601c013a6c101016000c,
  0x7805e1d04041813a05c1b02e010005a804802f1d023a6c102048003c02e8d820206a809005d3c360c081,
  0x1e0178e8101061403c02f0e82020c100]))) (.tip (readGen [0xf0e9d74e8d86] 7 134
  [0x9005e3a0474d82040a03c0311d0178740c436062040007e80a004ebc360c081f0024013a6c101038c004,
  0x0])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xf0e82] 1 126
  [0x8805e1b0404067011009d3608080186c0c4020000800f00ba3a080800801e0178e8101000c005])) (.tip
  (readGen [0x3a3af0d84] 11 139
  [0x23004602e8e82786c102013403c02f1d023a6c10200fc03c02e9e1b060403901080ba786c181004800a,
  0xa0740be3605f02000a53c02f8d817c0800286e80c23a061020009e807804ebc360c08124021013a6c101,
  0x1080bc3a08082]))) (.fork (.tip (readGen [0x3c3a74d84] 11 139
  [0x2f8100020c04202f1d1b060405300f009d786c181013404402f1d1b060403f01080ba3a6c18100d400f,
  0x3a08081ce01f0174f0d8302049008405d3c360c0811ee80c2360610200047008405d1b040408c7805f3a,
  0x360c082ae021017874d83020a5807805d1d360c0827a01e0178e8d8302099007c05e1b040410900f80ba,
  0x7805d1d])) (.tip (readGen [0x75d3a78f0d86] 16 146
  [0x7874101059403c02f0e9b06040d400e009d36080816e01e013a6c10102c004402f1d023a6c1020084007,
  0x4802f1d02020c33c02f0e8188080030601c01])))) (.fork (.fork (.tip (readGen [0xf0e82] 15 144
  [0x780641b0320100017403802f1d1b060405b00e00bc746c1810115e0140e80d03a0581b0280200007c011,
  0x9005e3a3a0c0819c02401787410102edd01a06c0d004000b67405c1d02e010002b802002f1d1d0604060,
  0x6005e1d360c0820c01c01747413c3608101aaf00b03a0541b02e01ba3a08081a60240178e8e830206900,
  0xc00ba3a6c181059004802f0e9b060415f3a0641b032013a360808240740c83605c020008c80])) (.tip
  (readGen [0xe8e9d78f0d86] 10 138
  [0x78e80c43a0621b0310200055803c02e9e1d060413c00f00bc7408e9b040812e00f009d746c1810244005,
  0x7405e1d02f01000561e01]))) (.tip (readGen [0x3c74e8e84] 9 137
  [0x7805d1b04040c401100bc74080818602201747410100f4003])))) (.fork (.fork (.fork (.tip
  (readGen [] 18 149 [0x1100ba78741810120001])) (.tip (readGen [0xf0e9d74e8d86] 10
  138 [0x2f1d023a6c102055803c02e8e9b060413c780623a02f0e81786c0bc080012e7405e1d02f0100048c004,
  0x3c]))) (.tip (readGen [0xf0d82] 11 140
  [0x4402e8e8202052007805e1d040407400f009d3608080e402201786c1010134004]))) (.fork (.fork (.tip
  (readGen [0x3c74e8e84] 17 147 [0x1d01886c0bc040006301100bc7474181011c002])) (.tip
  (readGen [0x3a3af0d84] 14 143
  [0x786c181017c0300275e1b060405a00a009d786c181015c0200275d1b060405600d009d786c1810104012,
  0x4040d000c00ba786c18103240480275d1b06040b500a009d786c18102ac0380275d1b06040aa00c00ba,
  0x5a5e01906c0c8040016300800ba7874181057803802e8e82020ae807805e3a0474d820408f807005e1b,
  0x780503a02c0e81306c0a8080018401400ba78741810601e01906c0c8040017f3a05e1b02f0100]))) (.tip
  (readGen [0xe8e82] 7 134
  [0x6c01f017874d830207ebc02f1d0178740bc3605e040007c008805d3c3a0c081d001f01786c101038c006,
  0x7805d3c360c0828001e01747413c3608102]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x3c74e8e84] 12 141
  [0x1100ba3a6c181015004402f1d020201d007c05d1d040401b01100bc74080803402201786c101004c007,
  0x220178e8d83020a2007c05d1d04040a8])) (.tip (readGen [0x3c3ae8d84] 9 137
  [0x78e811d3608102e0024013a6c1010509e0178e80c43a0621b0310200044c04402f0e82746c102005c004,
  0x2201]))) (.tip (readGen [0x3a78f0e84] 12 141
  [0xf009d3608082f2022017874d83020a2008405e3a04040a801100bc74080810801f0178e8101006c005]))) (.fork
  (.fork (.tip (readGen [0x3c3ae8d84] 12 141
  [0x11009d3608082c202101746c101043004402f1d020202cba0310d818808000a802101746c10100d8005])) (.tip
  (readGen [0x3a3af0d84] 10 137
  [0xf9e0178e80c43a05e1b02f020000cc03c02e8e82786c1020061d0168740cc3606803786c1010044020,
  0x786c18102200380275d1b0604087011009d746c181020803c02f1d023a6c102010004c02f1d023a6c102,
  0x1100bc7408e9b0408098015009d74f0d8402048806804eba786c20102340440275e1b060408b00e009d,
  0x295e0178740c43606403000519b03200ba3a0808144740d43606a02746c101028003c0275e1b0604099,
  0xd00ba78741810405d01886c0c404000ed01100ba786c1810399d01986c0bc04000e500f00ba7874181,
  0x60012d00f00bc7408e9b04081247805a3a02f0d81700ce9b04041237805e3a02d0e81786c0c40800102,
  0x4e8e820209e3c0311d0178740bc3605e040009dbc02e1d01a06c0b80674d82020973a0310e81a06c0d4,
  0x740621b031013c7408082acf00c47405e1d02f0d817810002a6740c4360620278741010524e81786c0bc,
  0x740621d0310d81900de3a0404158]))) (.tip (readGen [0xe8e82] 16 146
  [0x3a02f0e817808001a801c0174f0e830205c3c02f1d0170740bc060006101100ba78741810084004])))) (.fork
  (.fork (.fork (.tip (readGen [0x3c3ae8d84] 9 137
  [0x440274d82020a1007805e3a0404122740621d0310100044c003])) (.tip (readGen [0x3c3ae8d84] 12
  141 [0x1040ba36080815001f01746c101024dd017c740be040005401080bc7408080a001f01746c101006c007,
  0x3e0274d82020b8807e04e9b0404166]))) (.tip (readGen [0xf0e82] 17 148
  [0x3c0274d82020c4007c05e3a04040b400f80bc360808166022017474101018c004]))) (.fork (.fork (.tip
  (readGen [0x3c3a74d84] 12 141
  [0x3e02e8d820208d807c05e1b04040ac00f80ba3a080814c01f01786c101006c004])) (.tip (readGen
  [0x75d3a78f0d86] 13 142
  [0x3a09d1b04080a7010809d36080812a0240174f0e830202f007804ebc360c080b801e013a6c1010070009,
  0xe81706c0b8040017a00e00bc7408082e6021017874101059c04402f0e9b06040c800f80bc]))) (.tip
  (readGen [0xe8e82] 6 132
  [0xe802201786c10103cde01a0e80c83a0641b0340200038804802e9e1b060407d00e00ba787418100b0008,
  0x7805d1d04f0d820409a007005e1d360c0826602201747413c36081024ef00c8740641d0320d819010001, 0x0]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xf1d3a3a74d86] 4 130
  [0xf00bc3608081b002201747413c36081007602201787413a360810048f00c47405e1d02f0180002c007,
  0x1e01746c10104e004402e8d8202078007805d1d04040dc])) (.tip (readGen [0x3c3a74d84] 11 139
  [0x40007200f80bc746c181014c03c02e8e82786c10200e404402e8e9b060403501100ba3a6c18100d000f,
  0x40008e01080ba360808118e80be3a05f0200041807c05d1d040407a00f00bc3a6c18101d1e0188e80c4,
  0x20a5008405d1d360c0827a01f01786c101042c03c02e8e9b06040a401080ba786c1810249d01846c0c2,
  0x1e017474d83]))) (.tip (readGen [0xf0e82] 10 138
  [0x706c0c80600091780621d02f0100023404402f1d0202045808805e1b040408200d00bc7474181004400c,
  0x2097008805e3a360c0824601e013a6c101040403c02e8e8202073007805d1d04f0d82040503c02e1d01,
  0x22017474d83020ac008805e1d360c082780220178e8d83]))) (.fork (.fork (.tip (readGen [] 9 137
  [0x2050808805e1d040408a00f00bc3a080809801e017474101012de0188e80c43a0621b02f0200005c008,
  0x7005e1b040414501100ba3a08081c801e017474101030c03c02f0d82])) (.tip (readGen [0x3a3af0d84]
  12 141 [0x1100ba3a08082b4f00c83606402000a2007804e9b040409001100bc36080807402201746c101004c007,
  0x4402f0e82020bc807805e3a0404171]))) (.tip (readGen [0xf1d3a3a74d86] 16 146
  [0xe00ba3a09e1b04080b801200ba3a09e1b04080b201200ba786c181018405002e8e82786c1020084007,
  0x4402f0e82746c102060c03802e8e9b0604121780623a02f0e81786c0bc08000d6])))) (.fork (.fork (.fork
  (.tip (readGen [0x3c3ae8d84] 6 133
  [0x7004e9b040413f011009d36080825401e0178e810103f0003])) (.tip (readGen [0xe8e9d78f0d86] 7
  134 [0x7408e9b04080fd01200bc746c18103e00380275d1b06040e801100bc7408081c6022013a6c10100c4006,
  0x1d0190740b8040014001100bc]))) (.tip (readGen [0x3c3a74d84] 15 145
  [0x2f0d820208c809005d1d04f0d8204069808805d1d04040ca01100bc36080816201e01746c1010160006,
  0x18013a6c101057c03c]))) (.fork (.fork (.tip (readGen [0x3c3ae8d84] 4 129
  [0xd6740c23606102746c10100ec03c02e8e9b060402500f00bc7474d8402012007804eba786c201002c00c,
  0x3c0d817804001c00210178e8d830206e808805d3c360c081b8022013ae8d830206c3c0308e817c08000,
  0x3c02f1d023a6c10204e003c02f1d023a6c10203c403c02f1d023a6c102])) (.tip (readGen [0x3a3af0d84]
  16 147 [0x6022013a6c101048403c02f1d0202081808805d1b04040d600d00bc3608081a801a01786c1010184006,
  0xf00bc3a08083]))) (.tip (readGen [0x3a78f0e84] 9 137
  [0x1100bc7408081d801e01786c10103ac04402f1d0202045008805e3a040403d01200bc7474181005c007,
  0x3c0274d82020a4008805e1b0404122]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0xe8e82]
  13 142 [0x2f1d1b06040a701200ba786c181017803802e9e1d060405500f00bc74080809e01e0178741010070006,
  0xf00ba787418102a403c])) (.tip (readGen [0xf0e9d74e8d86] 12 140
  [0x786c18100e804202e9e1b060403601180ba786c181006c0340275e1b060401a00f009d746c181004c019,
  0x88740bc3605e040002c9d02d0d816809e3a04040547405e1b02f010001400440275d1b060404e00e009d,
  0x360c0817c0220174f0d8302056007804eba360c0814c01e01786c10101c403c02e8d82020383c0311d01,
  0x3a0621b03102000495e01886c0c4040011b740621d02e0d81780c0022a01c017874d8302077007804eba,
  0xd80240178e811d3608102c201e017474d83020ad007804e9b040414d36050013a6c1010511e0178e80c4,
  0x22017874d83020bc808805e1d360c082e401e0178e811d3608102]))) (.tip (readGen [0x3c74e8e84] 9
  137 [0xf00ba3a08081d80220178e8101030c04402f0d820204f807805d1d040408a00e00ba7874181005c008,
  0xf00ba36080828402201746c10104b003c02e8e9b0604113]))) (.fork (.fork (.tip (readGen
  [0x3a78f0e84] 15 145
  [0xa4021017874101033803802f0e8202030008805e3a040405d00f80bc3608080b601e0178e8101007c008,
  0x2101786c101047803802e9e1d06040d301100bc3a08081])) (.tip (readGen [0xf0d82] 13 142
  [0x3a6c181029c04802f1d1d060405e00f009d746c18101700300275e1b060405500f009d746c1810144009,
  0x4402e9e1d060417a7805e1b02f0100056c03c02e8e82786c102032003c0275e1b06040a901100ba]))) (.tip
  (readGen [0x3c3a74d84] 3 129
  [0x3c02e8d820206f808805d1d040407800f00bc3608080200220174741010028004])))) (.fork (.fork (.fork
  (.tip (readGen [0xe8e82] 13 142
  [0x74f0e8302054808805e3a360c0814e01c0174f0d830202f006805e1d360c080b80220178e8101013c008,
  0x1a013af0d83020bd008805d1d04f0d82040adba0310e8188080019001e01])) (.tip (readGen
  [0x3a3af0d84] 6 133
  [0x1e013a6c10104cc03c02f1d0202095007805d1d040412700f009d3608081f801c01786c1010388005]))) (.tip
  (readGen [0x3c3a74d84] 14 143
  [0x60405a00e00ba786c181015dd0190740f836068030002b009005e3a360c0808801e01786c1010108017,
  0x706c0c804000b5740621d0350d81a00c0015402401786c10101d803002e8e82786c102017c05002e9e1b,
  0x208700c005e1d360c0820a01001747413c3608101a2024017474101033003802e8e82786c10202fdd01,
  0x20b1807005e1d360c082bc01c013a6c101057403c02f1d1b060411f01200bc746c181047403c02e8d82,
  0x5802e8e9b060418401200ba3a6c18105fc04802e8e9b060417c00e009d3608082e801c017474d83]))) (.fork
  (.fork (.tip (readGen [0xf1d3a3a74d86] 12 140
  [0x360c0807402101747413c36081006c01e01747413c3608100360220174f0d830200d1d0320080004c013,
  0x3a6c181016404c02f1d1d3610080a8022017474d83020283c0311d0178740bc3605e0400027008805d3c,
  0x3a0621b031020002f803c02e8e82786c10202b1e01786c0c404000a600f00ba3a09e1b040809301200ba,
  0x2e8e9b060411b01100ba3a6c181045404202e8e82786c102043004402f0e82746c10203b9e0178e80c4,
  0x3c02f0e82746c10205e5e0178740c83606203746c101051003c])) (.tip (readGen [0x75d3a78f0d86] 14
  144 [0x4802f0e82020c2009005e3a040415e011009d360808156022013a6c101015c004]))) (.tip
  (readGen [0x3a3af0d84] 9 137
  [0x1002201786c101039004402f1d0202062007805e1b04040c300f00ba3a080814202201786c101012c00a,
  0x7805e3a04041757405e1d02f010005c00440274d8202098007004e9b040412200e009d3608082]))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xe8e82] 2 128
  [0x8805e1b040406d00f00bc74080801201e017874101001c003])) (.tip (readGen [0xf0d82] 16 146
  [0x8804eba360c0808c02401786c1010080002]))) (.fork (.tip (readGen [0xf0e82] 10 138
  [0x1100bc74080811002201786c101021c04402e8e820203c808805d1b040404000d00bc74741810044010,
  0xcc022017474101027404402f1d020204c807805d1b04040987805c3a02e01000245d0188740bc040008d,
  0x5d804402e8e9b060415801100ba3608082480220178e8d8302091807805e1b040410a00f00ba3a08081,
  0x22013a6c101])) (.tip (readGen [0x1d78f0d84] 17 147
  [0x3a0310e8178080031001e017874101061c04402f1d023a6c102011c003])))) (.fork (.fork (.tip
  (readGen [0xf0e9d74e8d86] 17 148 [0x2401786c101011c001])) (.tip (readGen
  [0x75d3a78f0d86] 9 136
  [0xc0220178e811d360810098026017874d8302025808805e3a0474d820401e80a005e3a3a6c201005c012,
  0x4201e01787413a36081013e01e01787413a3608101380220178e811d3608101140220178e811d3608101,
  0x78e811d3608101d8024013af0d8302075809005e1d360c081c801e017874d8302061808805e3a3a0c081,
  0x2f0d81700c00290f00c47405e1d0310d8188100028e01e0178e8e83020a2807805d3c3a0c0825801e01,
  0x8805e1d0404152740621d]))) (.tip (readGen [0x3c74e8e84] 14 143
  [0x310d8178100017e02201747413c36081016af00b0740581d02e0d817010000be021017474101010800d,
  0x208eba0340e81886c0bc06000d101100bc360808198e80d002000c901100bc74080818ef00bc7405e1d,
  0x220178e8d83020c2008805e3a360c082c601c013ae8d83020af008405d1d360c0823e022017474d83])))) (.fork
  (.fork (.fork (.tip (readGen [0xf0d82] 6 132
  [0x400134780611d0310d81840c0024e01f01747410103cc03c0275e1b060402c00f809d746c18100a4005,
  0x1e017c6c0be])) (.tip (readGen [0x1d78f0d84] 6 133
  [0x8405d1d040412a01080bc3a080824e022013a6c10100b8003]))) (.tip (readGen [0xf1d3a3a74d86] 13
  142 [0x3c02f0d8202067807805d1b04040cd780621d02f01000314003]))) (.fork (.fork (.tip
  (readGen [0xe8e9d78f0d86] 3 128
  [0x220178e810103bc03c0275d1b06040db3605e010006b807804e9b040406a00f00bc7474181008c005])) (.tip
  (readGen [0xe8e9d78f0d86] 13 142
  [0x40416700d009d746c18102a5d0170740b036064030002f007004eba360c080aa01e01746c101013c007,
  0x5002e8e82020b9bc02e1d0190740c83606404000b4007805e3a]))) (.tip (readGen [0x3c74e8e84] 11
  139 [0x746c18101cc04402e8e9b060405300f00ba7874181013403c02e8e9b060403f740611b0308100004800a,
  0x746c181052c03c02e8e9b060413201080ba3a080821201f01786c101039c04202f1d1d0604092010809d,
  0xf009d]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 9 137
  [0x20a2808805d1d04040e400f00ba3a08081860220178741010229e0188e80c43a0621b02f0200005c005,
  0x3c02f0d82])) (.tip (readGen [0xf0e82] 9 136
  [0xf00bc74080822e01e01746c101043c0440274d820207f1d0310d8188080011401e0178741010064007,
  0x4402f1d023a6c102052003c02f0e9b0604145]))) (.tip (readGen [0xf0e9d74e8d86] 9 136
  [0x74080812e01e0174f0d8302045006804ebc360c0809601a0174f0d830201e807005d1d786c201005c014,
  0x4080c4011009d786c181030c04402e8e9b06040a1011009d746c181027c0480275d1b060409c00f00bc,
  0x2087ba02f0e8178080021001e0174f0d83020761d02e008003ac0380275e1b06040e400f00bc7408e9b,
  0x54804c02f0e9b060414800e00bc3a6c181051c04402e8e9b0604145740621d031010004c003c02f1d02,
  0x1e013a6c101]))) (.fork (.fork (.tip (readGen [0x3c3a74d84] 15 145
  [0xbe02101786c101046403e02e8e8202065007c05e1b04040b100f00bc3608080ba02101746c1010160006,
  0x11009d3608082])) (.tip (readGen [0xe8e9d78f0d86] 11 140
  [0x3e02f1d02020ab808405e3a040414301080ba3a08080e6021013a6c101014c004]))) (.tip (readGen
  [0xf1d3a3a74d86] 17 148 [0x7805d1b040410401100ba3a080816601c01786c101018c003])))) (.fork (.fork
  (.fork (.tip (readGen [0xf0e82] 13 142
  [0x202f3c0341d0150740a836058040002a808805d1d040404f00f00bc74080807001e01786c10100dc00b,
  0xe00ba3a08081960240178e8e8302064008805e1b04040ba7405a1d02f0d81700c0015202c017474d83,
  0x480274d82020be80a004e9b040415c])) (.tip (readGen [0xf0d82] 8 136
  [0x8805e1d040413700f00ba3a0808256022013a6c10103a4003]))) (.tip (readGen [0xf0e82] 16 146
  [0x1e01886c0bc04000b801100bc74080816e0220178741010080003]))) (.fork (.fork (.tip (readGen
  [0xf0e82] 15 144
  [0x205dba02e0d8190080016cf00c8740621b02f018002c5e01786c0c404000ae00e00bc7474181018000c,
  0x9005d1d360c082c8f00b83a05c027474101034c04402f1d1d06040ce00f00bc7474181030004402f0e82,
  0x1100bc7408e9b040818200f00bc7408e9b040818101100bc7474d84020b500])) (.tip (readGen
  [0x1d78f0d84] 11 139
  [0x746c181014c0440275d1b060405200f00bc3a6c181013403c0275d1b060403f00f00ba3a6c18100e4012,
  0x2098807c04e9b040410b010809d360808212740c436062020003a3a02e0e81746c0c2060007300d809d,
  0x20a63a0308d817c080029601c0178e8e83020a1807c05d1d040413e011009d746c18104c803e0274d82,
  0x7c05e3a040417800f80bc3a08082ee0210178e8101054004202f1d02]))) (.tip (readGen [0xe8e82] 9
  136 [0x4080a100f00ba78741810229e01886c0c4040004b00f00ba3a0808032f00b83a05c027474101005c00e,
  0x2e01e01786c10103dc03c02e9e1d06040ec780621b03101000390e81886c0bc04000c300f00ba3a09e1b,
  0xf00ba786c18105d40440275e1b060414801100bc3a6c18104c003402f0e9b060412200f00bc3a08082])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x1d78f0d84] 3 129
  [0x3c02e8e820206b808805e3a040402300f009d36080802001e0178e8101003c004])) (.tip (readGen
  [0xf0e9d74e8d86] 15 144
  [0x205880a004ebc360c080c0740c836064020002dba02e0e81a06c0c8060005801400ba786c181007c00d,
  0x360580278e810104800480275d1b06040d5004009d74f0d8402069806004ebc360c081800280174f0d83,
  0x9005e3a0474d82040c2809005e1d360c083046c0e00274d82020b5004005d1d360c082be740b0]))) (.tip
  (readGen [0x3c3a74d84] 12 141
  [0x2a01f01786c10102a003c02e8d8202048008805d1b040405000f80bc36080803601e017474101004c008,
  0x1e013a6c101056803c02e8e9b060414400f00ba3608082]))) (.fork (.fork (.tip (readGen
  [0xf1d3a3a74d86] 13 142
  [0x746c181017804802e8e82786c102015403802e8e9b060405101100bc36080809e02101747410100dc00f,
  0x3a05e0200062808805d1d04f0d8204054bc0311d0184740bc360610400053807805d1d040409400c00bc,
  0x2e8d82020b3808405d1b040416200e009d746c181056c03c02e8d8202066808805d3c360c08190f00c4,
  0x4402f0e82746c10205e803e])) (.tip (readGen [0x1d78f0d84] 13 141
  [0x3af1d1b080405100f009d746c181010dd0178740b83605e0378e8101007804802f1d023a6c1020070015,
  0x5201f0178e811d36081012af00b83a0581b02e01ba3a08080bcf00b8740541b02c019d3608080aa01e01,
  0x7474181033404402e8e9b06040cb00f00bc7474d8402064008805e3a0474d8204056ba02e009d3608081,
  0x7805e3a3a0c082c4f00bc7405e1d02d0d817810002b801e017874101053c03802e8e9b06040cf01100bc,
  0x3a0c082f6e80c43a0641b03101bc7408082f4e80d83a0681b02e018005cce81706c0b804e8e82020b400,
  0xe80c43a06202000be808405e3a]))) (.tip (readGen [0xe8e82] 16 146
  [0xa005e1d04040b700e00bc7408080c4f00b0360680200030807005d3c3a0c080420240174741010080006,
  0x740c836064020006a00])))) (.fork (.fork (.fork (.tip (readGen [0xf0e82] 7 134
  [0x6c01f0178e8d830207e807805e3a3a0c081f0f00c4740621d0310d818810001d001f01746c10100c4005,
  0x7805e1d360c082])) (.tip (readGen [0xf0e9d74e8d86] 11 140
  [0x3e0274d82020ab808404e9b040414301080bc36080812401f0178e8101014c004]))) (.tip (readGen
  [0xf0e82] 16 146
  [0x40cd816004001640220178e810102c004402f0d8202057807005d1d04040623a05e1b02f01000084007,
  0x9004e9b040418601100ba3a6c181]))) (.fork (.fork (.tip (readGen [0xf0e82] 11 138
  [0x706c0bc06f0e82020269d0310d818809d1b040403f00f00bc7474d840201a807c05e3a3a6c20100d0016,
  0x40807b780623a0310d81700ce9b0404074780613a030811d3608080e6f00be3a0610200037ba02f0e81,
  0x4f0d8202047007805e3a360c081180210178e8d8302044ba0308d818409e1b040408301080ba3a09e1b,
  0x746c1810469e017c6c0be040010b780613a0308e817c6c0be08001093a0620178e81010249d017c6c0be,
  0x3a6c1020531e017ce80be36062033a6c101052c04202f1d1d36100828601e0178e8e9b080413d00f80bc,
  0x1080ba3a6c18105ac03c02f1d023a6c102054003e02f1d02])) (.tip (readGen [0xe8e9d78f0d86] 13 142
  [0x706c0b8040005e012009d746c181015404402e8d8202027807c04e9b040404300f00bc7474181007800b,
  0x2e8d8202067808805e3a04040cd00f00ba786c18103140440275d1b06040a901100ba786c181029dd01,
  0x1f013a6c1010470044]))) (.tip (readGen [0x75d3a78f0d86] 13 142
  [0x8404e9b040409501200ba787418101780440275e1b060405c00f809d360808070022013a6c1010070009,
  0x1e0178740bc040017a00f80bc3a08082c401e0178e8101057003e0274d820208680]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x75d3a78f0d86] 14 144
  [0x3c02f0e82020b0009005e3a040410500e009d3608080b401e013a6c1010104004])) (.tip (readGen
  [0xf0e9d74e8d86] 16 146
  [0x275e1b06040d400f00ba786c18102e004402f0d8202058008805d1b04040af01100ba786c1810084007,
  0x9004e9b04041657405e1b02f0100048403c]))) (.tip (readGen [0xe8e82] 12 140
  [0x787418100d803c0275e1b060401d01300ba7874181006de01686c0b4040001a01200bc746c181004c019,
  0x2048007005d3c3a0c0810801a017874d830202c806805d3c3a6c201015003c02f0e9b060405000f00ba,
  0xc201c0178e8d830205f008805d3c3a0c0815801d0174f0e8302054009005d3c3a0c0812601e017874d83,
  0x8805e1d360c0823601e017874d830208a807c05d3c3a0c0821801a013af0d83020773a0310e818808001,
  0x1100ba786c181059804802e8e82786c102056803c02e8e82786c1020564e81606c0d004f0d82020a200,
  0x13009d786c18105e40440275e1b0604172]))) (.fork (.fork (.tip (readGen [0xe8e9d78f0d86] 14
  144 [0x7805e3a040418400f00ba3a08082bc02201746c1010344003])) (.tip (readGen [0x1d78f0d84]
  15 145 [0x3c02f0e82020af808805d1d360c081a601e013a6c1010174003]))) (.tip (readGen
  [0xf0e9d74e8d86] 6 132
  [0x3608081e6024013af0d8302071009005e3a0474d820403e808805e3a040402f740621d031010000a4007,
  0x1b02e008004cc0480275e1b06040f4011009d])))) (.fork (.fork (.fork (.tip (readGen
  [0x3c3ae8d84] 11 139
  [0x2f0e82746c1020135e0178e80c43a0621b031020000fc0440275d1b060403900f809d746c181004800a,
  0x7408e9b040814a00f80ba3608082120210178e8101023003e02e9e1b060408300f80ba3a6c18101cc042,
  0x4202e8e9b060414b00f80bc])) (.tip (readGen [0xe8e9d78f0d86] 12 140
  [0x746c18100e80460275d1b060403600e009d746c181006c04802f1d1b060401a00d00ba786c181004c019,
  0x60408401300bc7408e9b04080597806a3a0360d81880ce9b040405401100bc7408e9b040805001100bc,
  0x3b803c0275d1b06040ac011009d746c18102a004402e9e1b06040a600e009d746c181024c0480275d1b,
  0x78e8101051003c02f1d023a6c102049404402f1d023a6c10204540460275d1b060410c01100bc7474181,
  0x8808002dc740bc3605e02000b33c02f0e81906c0cc060016100f00ba78741810569d0168740d83606603,
  0x1c0178e8e83020bc807805e3a3a0c082e4e80c43605e02000b8ba0310d81]))) (.tip (readGen
  [0xf1d3a3a74d86] 13 142
  [0x275d1b060415b740611b0308100029c03e02e8e820204a007805d1d360c080a202201786c101013c006,
  0x1f01746c101059c03c]))) (.fork (.fork (.tip (readGen [0xe8e82] 9 136
  [0x1e01786c10101fde01906c0c8040004b01200ba787418100f5e0198740c836062037474101005c00e,
  0x886c0b806000c300f00ba3a09e1b04080a100e00bc746c181027c04402e9e1d060408a00f00bc7408081,
  0x8804ebc360c0828e01e01747413c36081028a01e017874101045de0190740c43606203000723c02f0e81,
  0x1e013af0d83020a400])) (.tip (readGen [0x75d3a78f0d86] 15 144
  [0x40805d011009d786c181016c0440275e1b060405800f009d786c181011405002f1d023a6c102007c013,
  0x3a6c10202d804802f1d023a6c10202c403c02f1d023a6c10202b806002f0e9b060406000f00bc7408e9b,
  0x5005d3c3a6c201034c03c02f0e9b06040ce00f00bc3a09d1b04080ca00e00bc3a6c181030003802f1d02,
  0x3101000608d81700400302740c83606402787410105a803c0275d3c36100824001e013af0d830208f00,
  0x3c02e9e1d06041857405e1b]))) (.tip (readGen [0x1d78f0d84] 10 137
  [0x3a6c10102440440274d8202037008804eba360c08080022017874d830200c008805e3a3a6c2010044013,
  0x78e8e8302072bc0310e8188080014a740c43605e027874101028803c02e8ebc361008140e80bc3605e02,
  0x746c201048c04402f1d1d0604102780623a0310100040404402f1d020207f808805d1d360c081cc02201,
  0x310d818809d1d040415601100bc747418104ec0440275d1b060412f011009d78e8d8402097008804ebc,
  0xe81786c0bc04e8e82020ac1d]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0xe8e82] 1 126
  [0x1100bc3608080ca6c0c4020000601100bc740808008022017874101000c004])) (.tip (readGen
  [0x1d78f0d84] 11 139
  [0x3606102000a5807c05e3a3a0c0827a01f013a6c101042403c02f0e9b060404d012009d746c18100fc006,
  0xf80bc7408082a0740c2]))) (.fork (.tip (readGen [0xf1d3a3a74d86] 11 138
  [0x80403f7405e1d02f013c360808072f00c43a0631b03081ba36080806a740c43606202746c10100d001e,
  0x3a09e1b040806f00e00bc7474d8402029807805e3a3a6c20101480480275d3c36100809a01c0178e8e9b,
  0x3605f040003dba02f0e817c6c0be060007a00e00bc3ae8d840203a3c0310e818809d1d040407201080ba,
  0x7474101023804602e8e9b060408c00f80ba3a6c1810224e817c6c0c204e8e8202041bc0309d017c740be,
  0x2f013a36080814801f0174f0d830204f008405d1d786c201024803e02e8ebc36100811e740c23606102,
  0x880dd1b04041437805f1d0318d81a00dd1b040413d01100ba3a6c1810469d01846c0c204000e73a05e1b,
  0x40815001080bc3a09d1b040814c01080bc3ae8d84020a59d02f0d817809d1b040414a7805f1d0308d81,
  0x1f013ae8d83020bb9d02f8d818c09d1b040415701080bc3a09d1b])) (.tip (readGen [0x75d3a78f0d86]
  16 146 [0x35803002f0e9b06040d400e00bc7408e9b04080b800e00bc7408e9b04080b200a00bc3a6c1810184007,
  0x7805e3a0310e81786c0bc0800183012009d786c181048404402f0e82746c102])))) (.fork (.fork (.tip
  (readGen [0x3a78f0e84] 15 145 [0x5002e9e1d06040d300e00bc3a08081a401c0178e81010174003]))
  (.tip (readGen [0x3a3af0d84] 9 137
  [0x1d0178740bc040017000f00bc74080828401e013a6c101048803c02e8e82786c102005c004]))) (.tip
  (readGen [0x3c74e8e84] 8 135
  [0xf60220178e810103d804402f1d1d06040ea7805e3a02f0e81786c0bc08000c200e00ba3a6c18100c800b,
  0x6e0220178e8d8302095807805d1d040411601100ba3a6c181044803c02e8e9b060411101100ba3608081,
  0x1e0178e8d83020b7808804eba360c082])))) (.fork (.fork (.fork (.tip (readGen [0xf0e82] 17 148
  [0xf00ba3a08080c60220178741010088002])) (.tip (readGen [0xf0e9d74e8d86] 17 148
  [0x440274d8202082008805e1b04040b900f00bc36080816801e01746c10102cc004]))) (.tip (readGen
  [0xf0d82] 10 138
  [0x3a0808146f00c43605e0200051008805d1d360c0814001e013a6c101020804402e8e82786c102004400c,
  0x8804e9b040410a01100ba3a0808204022017874101040403c02e8e8202072808805e1d04040a501100ba,
  0x1d02f0d8178080027801e013ae8d830209700]))) (.fork (.fork (.tip (readGen [0xe8e82] 17 148
  [0x1100bc3a080817201e0174741010088002])) (.tip (readGen [0xe8e9d78f0d86] 13 142
  [0x29de0190e80d036064030002f008805e3a0474d820402e006004eba360c080aa01e01746c101013c00c,
  0x58803c02e8e82020ae007805d1b04040cf00f00bc746c18103200380275d1b06040a900f80ba786c181,
  0x9005d1d040417300f80bc7408082ce01f0178e8101]))) (.tip (readGen [0xe8e82] 13 142
  [0x7805e1d360c080a20220178e8101013c03c02f0e820201c007804ebc360c0803c023017874101007000f,
  0x8805e1d04040ad00f00ba787418102a404402f0e820204a80b005d3c360c080bc022017874d830202e00,
  0x20bd806804ebc360c082f401f017874101043403c02f1d0202065bc0311d0188740c43605e040006400,
  0x3e02f0d82]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0xe8e82] 11 140
  [0x4202f0d82020a1808405e1d040409201100bc74080807201f0178e81010048004])) (.tip (readGen
  [0x3c3ae8d84] 9 137
  [0x3605e0200089808804e9b04040c400f00ba36080811401e01746c101013003802f0e82746c102005c009,
  0x1e013a6c10105d40380274d82020aa807805e3a0404130012009d360808258e80bc]))) (.tip (readGen
  [0xf0e82] 11 140
  [0x1f0178e8101024804202f0d8202041808404e9b040407300f00ba3a08080720210174741010048005]))) (.fork
  (.fork (.tip (readGen [0xf0e9d74e8d86] 14 144
  [0x7805e1b04040ab00f00bc3608080ae01e01786c1010104003])) (.tip (readGen [0xe8e9d78f0d86] 9
  136 [0x74f0e8302050807005d3c360c0813e022013a6c101025c0380275d1b0604086011009d746c181013000e,
  0x43c0440275d1b06040ec01100bc746c1810391e0178e80b83a0620300062007805e3a360c0818601e01,
  0x1d01886c0c4040015500f00bc7408082a40220174f0e83020a2ba02f0e81880800258022013a6c101]))) (.tip
  (readGen [0x3c74e8e84] 15 145
  [0x3c0311d0190740c406000d300f00bc7408081a401e0174741010174003])))) (.fork (.fork (.fork (.tip
  (readGen [0x3c3ae8d84] 8 135
  [0x2075009005d3c360c081d201c013ae8d8302061009004eba360c08134f00c83a0641b034018000c8008,
  0x1c0178e811d360810282024017474d830209bbc02e0d817008002240240178e8d83])) (.tip (readGen
  [0xf0e82] 12 140
  [0x7408e9b040801d780633a0310e81846c0bc080001b01080bc7474181006804802e8e82786c102004c01a,
  0x32013a3608080a801e0178e8d8302028007805d1d04f0d82040273c02f9d017c6c0c4060003601100bc,
  0x880c00150f00c4740621d02f0d816810001260220178e8d83020483c02f0e81706c0bc06000843a0641b,
  0x3608101dc0220178e8e8302070808805d1d04f0d820405f3a0310e81906c0c406000ac7805f1d02f8d81,
  0x2f0e9b060415a00f00bc3a6c181056404402f1d1b06041157405f1d0308d81880c0021801c0178e811d,
  0x3a6c10205c803c02e8e9b060417100e00ba3a6c18105b803c02e8e9b060416601100ba3a6c1810584048,
  0x4402f1d023a6c10205e403c02f1d02]))) (.tip (readGen [0xf0e82] 16 146
  [0x787410102f1d01906c0b804000b8780641b02e010002c804802f1d1d06040613a05e1b02f01000084007,
  0x8805e3a0474d82040c1808805d1d360c0820601e01]))) (.fork (.fork (.tip (readGen [0x3a78f0e84]
  13 141 [0x786c101017004202e9e1b06040433a05f1b030810000e0d817004e9b040401e780611d03081000070012,
  0x4000ad7405e1b02f013c740808152023017875d1b08040a7780611d03081000255d0178740bc3605c03,
  0x308d8184080021a01e0174f0e83020659d0330d818809e1d04040c801080bc746c18102e8e81886c0c4,
  0x20b6808805d3c3a6c20105a004202f0e9b060416201100bc7408e9b040815c00f00bc7474d84020adbc,
  0x21017874d83])) (.tip (readGen [0xe8e9d78f0d86] 13 142
  [0x1e0178e811d3608100a202201746c101013c002]))) (.tip (readGen [0x3a3af0d84] 5 131
  [0x2e9e1b06040d9010809d746c18100f003e0274d8202014008404ebc360c0804e022017474101009800a,
  0x2f0d81780c0027401e0178e810104a403c02e9e1d060412600f80bc3608081e401f013a6c101037803c,
  0x7805e1d])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x3c74e8e84] 3 129
  [0x3c02e8d820206b807805e1b040407800f00ba3a080802001e01786c1010028004])) (.tip (readGen
  [0xf0e82] 12 140
  [0x801e0178e8d83020283c0310e817c6c0c6060001b01100bc7474181006804402e8e82786c102004c00f,
  0x3606103000543c0311d0178740bc3605e0400049808805e3a360c08120f00bc7405e1d0310d818810001,
  0x7805e1d360c082b401e0178e8e9b080414401100bc746c181045404402e8e82786c10202f9e0178740c2,
  0x7805e3a0474d82040b9008805d1d360c082e201e017474d83020b300]))) (.fork (.tip (readGen
  [0xf0e9d74e8d86] 12 140
  [0x746c181013804c0275e1b060403a01100bc3a6c181007403c0275e1b060401a012009d746c181004c016,
  0x200220174f0d83020421d0310d818808000b2740c8360640278e81010150e81886c0c4040005000f009d,
  0x2f0d8188080024a740bc3605e020008d9d0310d8188080022a022017874d83020771d02e0d817008001,
  0x78e811d3608102cc01e0178e811d3608102c2024017474d83020ad3c0361d01786c0dc0674d82020a23c,
  0x22017874d83020bc808805e1d360c082e401e0178e811d3608102e201e0178e811d3608102dc02201])) (.tip
  (readGen [0xf0d82] 19 150 [])))) (.fork (.fork (.tip (readGen [0xf0e82] 9 136
  [0x3a080810002201786c10101d5d01786c0bc040004c01100bc3a0808032740c436062027874101005c00a,
  0x360c082aa01e017874d83020a29d02f0d817808001d801e01746c101025dd01886c0c4040008600f00ba,
  0x7805d1d])) (.tip (readGen [0x75d3a78f0d86] 11 140
  [0x9601f017874101052804202f0e82020a1808804e9b040409200f809d36080811e0210178e810101cc006,
  0xf80bc7408082]))) (.tip (readGen [0x3c74e8e84] 15 145
  [0x7405c1b02f0180034c04402f1d0202069007c05e1b04040ca01080ba3a08081620220174741010174007,
  0x3c02e8e9b060412000f80ba3a0808232f00bc])))) (.fork (.fork (.fork (.tip (readGen
  [0xf0e9d74e8d86] 7 134
  [0xf009d3608081f20140174f0d8302074007004e9b04040e3011009d36080817a0240178e810100c4008,
  0xc009d36080825001e0178e81010441e01886c0c404000fd])) (.tip (readGen [0xe8e9d78f0d86] 6 132
  [0x746c18103d003e02f1d0202079ba02f0d817808000fa01f013a6c10100bc03e02f1d023a6c10200a400a,
  0x1080bc7408e9b0408133740611d02f810004a804202e9e1d060412701080bc7408e9b04080fc00f00bc,
  0x1d0178740c4040013f]))) (.tip (readGen [0xf0e82] 14 144
  [0x18013a6c101057804802e8e8202068809005d1d04040c901100bc74080815602201786c10102a8006,
  0x12009d3608083]))) (.fork (.fork (.tip (readGen [0xf0e9d74e8d86] 3 128
  [0x474d820406b808804eba360c080f001e0178e810101a803c02f0e9b060400f00f009d746c1810028008,
  0x1e013a6c10103bce818804001be0220174f0d830206d807805e3a])) (.tip (readGen [0x3a3af0d84] 15
  145 [0x7805c3a0320e81906c0c8080016a00a00ba3a08082be01c0178e811d360810240024013a6c1010160005,
  0x9005e1d0404181]))) (.tip (readGen [0x3c3a74d84] 9 137
  [0x1100ba3608081d601e017474101027c03c02f0d8202045007805e1b040403d011009d786c181005c006,
  0x7805e1b04040ec]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 10 137
  [0x6040a53a0621b02f013c36080814401e0174f0e8302045808805e1d040406e780621b03101000060007,
  0x8804eba786c201052404402e8e82786c10204ec0440275e1b])) (.tip (readGen [0xf0e82] 16 146
  [0xac01e01787410102f1e0190e80b804000b8740641d032010002c9e0160e80c83a05e1b02d02000084006,
  0x7805d1d360c0820602201747413c3608101]))) (.tip (readGen [0x3a78f0e84] 11 139
  [0x746c18101c803e02e9e1b060405300f00ba787418100e404402f0e9b060403501100bc3a6c18100d0012,
  0x2052008405e3a360c0811c02101786c101023004202f1d1b060408301100bc7408e9b040807301100bc,
  0x52c03c02f0e9b060414a01100bc3a6c181050c04202f0e9b060413d00f80bc74080821601e017874d83,
  0x7c04e9b0404178010809d3608082a0021013a6c101053003e02f1d023a6c102]))) (.fork (.fork (.tip
  (readGen [0xf0e9d74e8d86] 13 142
  [0x2053807005e3a0474d820402f3a02f0e81786c0b8060005c01080bc36080807002101746c10100dc009,
  0x10809d3608082ce021013a6c101058804202f0d8202086808804ebc360c08190021013ae8d83])) (.tip
  (readGen [0xf0d82] 13 142
  [0x2e8e9b06040a7011009d36080812802c0178e8e830202f009004eba360c080b801f013a6c10100dc00a,
  0x20be807c05d1d040417b740621d0320d81780c002b601a01747413c36081019001f013a6c10102e803e,
  0x3c02f0e82]))) (.tip (readGen [0x3c74e8e84] 6 133
  [0x8805d1b040413f00f00bc7408081c402201747410100b8003])))) (.fork (.fork (.fork (.tip
  (readGen [0x3c74e8e84] 12 141
  [0xf80ba3a080815001f017474101021004602e8e9b060405401080bc7408080740210178e81010068005])) (.tip
  (readGen [0x3a3af0d84] 6 133
  [0x4802f1d020209f808804e9b040413300f00ba3a080824e01c01786c1010388004]))) (.tip (readGen
  [0x3a78f0e84] 18 149 [0x740621d03101000120001]))) (.fork (.fork (.tip (readGen
  [0x3c74e8e84] 11 139
  [0x2029808805d1d360c080a4022017474d830201fba0310d81780800072e80c23a0611b0310180004800b,
  0x64021017474101042c03e02e8e82786c102020c03e02f0d820203d007804eba360c080e601f017474d83,
  0x1e0178e8d83020a1808805d1d360c082])) (.tip (readGen [0x75d3a78f0d86] 13 142
  [0x5e804402f1d023a6c10202a403802e9e1d060405e011009d786c181017004802f1d023a6c1020154005,
  0x7405e1b0310100]))) (.tip (readGen [0x3a3af0d84] 8 135
  [0x7008001f401c0174f0d8302061009005d1b040409b00e00ba786c181026803002f1d023a6c10200c800e,
  0x740641d02c0d816010002560240178e811d36081022401c013a6c101041c04802f1d020207dbc0320d81,
  0x40016f01200bc7408082a801c0178741010519d0170740c83606803000a0809005d3c3a0c0826ef00c8,
  0x1d01706c0c8]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 1 127
  [0x8805e1b040406c00f00bc3a080801001e0174741010018003])) (.tip (readGen [0x1d78f0d84] 15 145
  [0x4202e8e82020c2807805d1d040416400f80bc3a080820c01e013a6c101007c004]))) (.fork (.tip
  (readGen [0xf0e82] 9 136
  [0x60004c00e00bc7474181012de0170e80b8040003d01100bc3a0808032e80b83a05c027874101005c013,
  0x40809c00f00ba36080812ee80bc3606202000453c02f1d0188740c43606204000433a02e0e81786c0c4,
  0x2f1d1d06040e400f00bc7474181030c04402f0e9b06040a101100ba3a09e1b040809f01100ba3a09e1b,
  0x3a6c102052003c02f1d023a6c102051c03c02e8e9b060412c01100bc74080822e01e013a6c10103f803c,
  0xf00ba3a6c181055404802f1d02])) (.tip (readGen [0xe8e9d78f0d86] 16 146
  [0xe00ba3a080830c0240178e8101059404402f1d023a6c1020118003])))) (.fork (.fork (.tip (readGen
  [0xf0e9d74e8d86] 16 146
  [0x2dc03c02f0d8202058007805d1b04040af780623a02f0e81786c0bc080004601100ba786c1810084009,
  0x380274d82020b2ba0310d8188080024201e013af0d830206a008805d3c360c0817002401786c101])) (.tip
  (readGen [0xf0d82] 10 138
  [0x7805e1d040410101100ba3a08081ca01e017474d8302050008804ebc360c08122022013a6c1010208008,
  0xe81886c0c4040013c011009d746c18104b803c02e8e820208100]))) (.tip (readGen [0xf1d3a3a74d86]
  14 144 [0x7805d1b040416300f00ba3a080816a01c01786c101017c003])))) (.fork (.fork (.fork (.tip
  (readGen [0x1d78f0d84] 5 131
  [0x747410104a5d0178740c4040012600f809d3608080560210178e811d36081004e01e0178741010098005, 0x2201]))
  (.tip (readGen [0xf0e9d74e8d86] 13 142
  [0x7408e9b040805e3a0621b0310100017003e02f0d820201c007805e1d360c0803c02201786c1010070009,
  0x4802f0e9b060417a00f80bc36080821a02201786c10102b403c0275d1b06040a701200bc]))) (.tip
  (readGen [0x1d78f0d84] 11 139
  [0x746c181014c0440275d1b0604052011009d746c18100fc04402e8e9b060403901080ba3a6c181004800f,
  0x8404e9b040410b00f809d786c181020de0188740c40400074780613a02f8e81746c0be080007300f809d,
  0x8405e3a040415001080bc740808298f00be7405f02000a5807c05e3a3a0c08286022013ae8d830209900,
  0x3e02f1d02020bc00]))) (.fork (.fork (.tip (readGen [0x3a3af0d84] 2 127
  [0x7805d1b04040777805e0100036807804e9b040406901100bc7408080cc01e0178741010034005])) (.tip
  (readGen [0x3a3af0d84] 17 147 [0x1e017474101061c001]))) (.tip (readGen
  [0x3a3af0d84] 11 139
  [0x4040e700f809d786c181024803e0275e1b060408f01180ba3a09e1b040804d00f00ba786c18100e400a,
  0x529e017c740be3605e03000a1bc02f9d0184740c236061040009e808805e3a0474d8204099008405d1b,
  0xe81886c0c404001573a05f1b02f8100]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0xf0d82]
  9 136 [0x88080014201e017474d830204e008805d1d040407f011009d3608080ea740c43606202786c101005c00b,
  0xfc01e013af0d8302076008804eba360c081d601e0178e8e8302062008805d1d04f0d82040619d02f0d81,
  0x1e0178740bc040014501100bc3a08081])) (.tip (readGen [0xf0e9d74e8d86] 13 142
  [0x8404eba360c0814e01f01786c101025403e02e8d820204a3c0310d818808000b802101786c101007000b,
  0x7408e9b040816800f809d3608082ce01e017474d83020ad807804ebc360c081900220174f0d830205480,
  0x4802f0e9b060417a00f00bc]))) (.tip (readGen [0x3a78f0e84] 14 143
  [0x780581d0320d81900c00156f00b03a0641b0320180015c03002f1d1b06040567805a1b03101000104009,
  0x3a6c181061004802f0e9b060417f00f00bc3a6c18105a405002f1d023a6c102057804402e9e1b060411f,
  0x1200bc]))) (.fork (.fork (.tip (readGen [0xf0e82] 14 144
  [0x1e013a6c10106000440274d82020af007805d1d04040c901080bc7408080ae02201786c1010158005])) (.tip
  (readGen [0xe8e9d78f0d86] 10 138
  [0x1100bc7408081da022017474101029403c0274d820204c007804eba360c0812201e013a6c10100f8008,
  0xf00c43606202000ac3c02f1d0198740c43605e04000ab008805e3a0404102]))) (.tip (readGen
  [0xf1d3a3a74d86] 16 146
  [0x2f0100035804402e8e82786c10202e003c02e8e8202057809005e1b040406200f00ba3a6c1810118007,
  0x1c01746c101059404402e8e9b0604121740621b])))) (.fork (.fork (.fork (.tip (readGen
  [0x3a3af0d84] 12 141
  [0x88022013a6c101045403c02e8d820205f008805e1b040403a00f80bc36080803402201746c101004c00a,
  0x8805e1d040417901100bc3a08082e40210178e8101059804402e8e82020ad3c0320d819008002])) (.tip
  (readGen [0x1d78f0d84] 8 135
  [0x3af0d8302074808805d1d360c08184022013a6c101021404402f0e9b060404a00d00bc3a6c181005800a,
  0x40415101100bc74080828cf00c83a0621b02f018004dc03402f1d1d060412b011009d36080822c02201,
  0x8805d1d]))) (.tip (readGen [0x3c3a74d84] 15 145
  [0x440274d8202083007005e1b04040b601100ba3608080b602201746c1010114004]))) (.fork (.fork (.tip
  (readGen [0x3c3a74d84] 10 137
  [0x3608080dc0240178e8d830201f007805d1d360c0806601c013af0d830200c008805d1d786c201004401c,
  0x36080811a0240174f0d8302045807805d3c360c08110e80bc3605e0200043808805d1d040408100f00bc,
  0x44740d036068027474101028004402f1d1b0604098740641d0310d81980de1b04040917405e1b02f013c,
  0x3a6c18103b403c02e8e9b06040e500f00bc3a6c181029404402e8e9b06040a3740621b031011d3608081,
  0x491e01786c0bc04e8d8202091808805d1b04041183a05e1b0310100042803c02f0e9b060410101100ba,
  0x7474d83020a9807005d1d360c08276740bc3605e02746c10104b804802e8e9b060412d00f00bc746c181,
  0x4402f1d1d3610082b001e01])) (.tip (readGen [0xe8e9d78f0d86] 10 138
  [0x9004e9b040409800f009d746c181023403c02e8d820203c808804e9b040403e01200bc746c181004400f,
  0x4602201746c101039804402f1d0202072807805d1d04040a500f00bc74080814601e0174f0e830205100,
  0x561e0190e80b83a0641b0320200055803c02e9e1d060413c012009d36080825e0220178e811d3608102,
  0x1e0178e80bc3a05c1b02e0200]))) (.tip (readGen [0x3c74e8e84] 8 135
  [0x36062020004d008805d1d040408500e00ba7874181012803802e8e9b060403201300ba7874181005800d,
  0x7474d8302089007805d1d360c082220220178e810103d9d0190740c804000c200f00bc360808136740bc,
  0xf00bc746c18105bc03c02e8d82020aa007004eba360c0826e02201])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x75d3a78f0d86] 3 128
  [0x2e9e1d06040d77805e3a02f0e81780c00046f00c43a0621b0310180003c04402f0e82746c1020028007,
  0x8805e1d04040ef00f009d786c181037c03c02f1d023a6c102036c044])) (.tip (readGen [0x3a78f0e84]
  14 143 [0xb4f00b83a0681b0360180015c03802e9e1b060404401100bc740808084f00b87405e1d02d01800104014,
  0x74f0e830205fbc02c0d81a0080015601c0178e810101d805002e9e1d060405f740581d02c0d81400c000,
  0x360c0823e01c0174f0d830208e808805e1b040410e00800bc7408e9b040810501200bc3a08081a002401,
  0x60004802f0e9b060417f00e009d3608082fc01c017874d83020b0009005e3a0474d82040af008805d3c,
  0x1800bc3a6c181061005002f1d023a6c102]))) (.tip (readGen [0xf0e82] 11 140
  [0x1e01f01786c10102380420274d8202039808805e1d040404d00f00ba36080807e01f0174741010048008,
  0x420274d82020a5808805d1b040413200f80bc7408081]))) (.fork (.fork (.tip (readGen [] 12 141
  [0xf80bc3a08080360210174741010068002])) (.tip (readGen [0x3a3af0d84] 13 141
  [0x4021808404ebc360c08070021013ae8d830201b9d0310d818809e1d040401e00f809d786c1810070012,
  0x3a0621b031013a36080814ee80d83a06c0278e81010179d01906c0c80474d820202e008405e3a0474d82,
  0x310180059c04402e8e82020a79d0310d8188080019ae80b43a05a02786c101032003e0275d1b06040ba,
  0x7c08002f6740bc3605e02787410105e8e817c6c0be040016d3a0621b031013c7408082d0e80ba3a05f1b,
  0x1e0174f0e83020beba02f8e81]))) (.tip (readGen [0x3a3af0d84] 14 143
  [0x3a0c0820a01e01786c10103400440275d1b06040b500c00ba786c181017c04402f1d023a6c1020110008,
  0x1d0310d818808002c6e80bc3606202000b0008805e3a0474d820408e809005d3c])))) (.fork (.fork (.fork
  (.tip (readGen [0x3c3a74d84] 8 135
  [0x8805d1d040409b00f00ba36080812c02201786c10102140440275e1b060404a00d009d786c181005800a,
  0x8805e1d360c0826e01e017474d8302095808805e1b0404116360640100074808805d1d04f0d820406100, 0x0]))
  (.tip (readGen [0x3a3af0d84] 11 139
  [0x3a6c102014c04402e8e82786c102013403c02f1d023a6c10200fde0184e80be3a05f1b02f820000d400e,
  0x4c803e0275e1b060408f00f009d746c18102380420275d1b060408300f80ba787418101cc03a02f1d02,
  0x3a0c08296e80c23605f02000a53c02f0080050de017ce80c23a0611b030820004f404402f1d023a6c102,
  0x1d0184740c23606203000ab808405d3c]))) (.tip (readGen [0x3a78f0e84] 14 143
  [0x746c18102d405002e9e1d060405f7405c1b02e0100016803c02e9e1b06040447405e1d02f01000104009,
  0x1e017874d83020b1807805e1d360c082c001e0174f0d830208e808805e1d04040d000f00bc]))) (.fork (.fork
  (.tip (readGen [0x3a3af0d84] 3 129
  [0xbe01e0178e8101035c03c02e8d820203c008805e1d040402300f00bc3a080801e01e01746c1010028006,
  0x11009d3608081])) (.tip (readGen [0x3a3af0d84] 14 143
  [0x746c18102a802002e9e1b060405f014009d786c18101680300275e1b0604057008009d746c1810158014,
  0x36080821c0280174f0e8302082807005e1b04040d000e009d746c18102d40300275e1b06040ab00c009d,
  0xb4ba02e0d819008002c00180174f0e83020af009005d1d040415d01200bc7408e9b040811d00f009d,
  0xc23c02e0e817008002fe02401787410105f9d0170740b8040017c01200ba3a08082e8740c83606402,
  0xf00b03a05802]))) (.tip (readGen [0x3a3af0d84] 11 139
  [0x7408e9b040805200f00ba3a09e1b040804d3a05e1b02f010000d5e017ce80c23a05f1b02f820000d0016,
  0x20c03c02e9e1d060407400f80ba787418101cc03c0275d1b060407200f80bc7408e9b040805300f80bc,
  0x48021013af0d8302049007c04ebc360c0811e01e013ae8d8302047007804e9b040408c010809d746c181,
  0x20a59d0310d81880800294f00bc740611d02f0d817c1000286f00be3a05f020009e9d0310d818808001,
  0x2101787410105e1d0188740c63606103000ab807805e1d040415000f80bc3a08082980210174f0e83]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x75d3a78f0d86] 13 142
  [0x4402f0e8202066808804e9b04040ad7405e1d02f01000078003])) (.tip (readGen [0x3c3ae8d84] 15
  145 [0x12009d3608082c8e80bc3605e0200090007805e3a040411e01100ba36080815c01e01746c1010174005])))
  (.tip (readGen [0x3c74e8e84] 11 139
  [0x3a6c181014803e02e9e1d060404d00f00ba3a6c18100fde0188e80c404000397405f1b0308100004800e,
  0x74080813c01f01786c10101e80380275d1b0604074011009d746c18101cc04602e8e9b060405300f80ba,
  0x230178e8d83020a1808805e3a360c0827a01e017474d8302099008405d1d040413100f80bc]))) (.fork (.fork
  (.tip (readGen [0xf0e82] 16 146
  [0x1100bc74741810351e0188e80bc04000b87805e1d02f01000084003])) (.tip (readGen [0xf0d82] 15
  144 [0x786c10201800440275d1b060405b00e009d746c18101600440275d1b0604045012009d786c181007c00c,
  0x310d8188080020c024017475e1b08040d300f00ba3a09e1b04080ce01100ba3a6c181032804802e8e82,
  0x1e0174f0e83020c09d02e0d817009d1d040416a012009d78e8d84020901d]))) (.tip (readGen
  [0x3a78f0e84] 5 131
  [0x3608081bc01e0178e810100ac04402e9e1b060402a00f00bc360808050f00bc3a05e1b02e0180009c007,
  0x9005e3a0474d8204093007805e1d04040f200f00bc])))) (.fork (.fork (.fork (.tip (readGen
  [0xf0e82] 10 138
  [0x11009d360808202740bc3605e0200048807805e3a040408b00f00ba36080807c0220178741010060006,
  0x1100bc7408e9b0408149])) (.tip (readGen [0x3a3af0d84] 12 141
  [0xcc01e01746c10102f803c0274d8202048008804e9b040405000e80bc36080803401e01746c101004c007,
  0x8805e1d040417201080bc7408082]))) (.tip (readGen [0x3a3af0d84] 8 135
  [0x34028013a6c101025803802e8e82786c102012805002f1d023a6c10200c805002e8e82786c1020058013,
  0x7405c1d02e010003e80300275e1b06040ea01600ba786c181030803802e8d820204d807005d3c360c081,
  0x26020004ac03802f1d023a6c102044804802f1d023a6c10204440380274d8202083807005e3a04040fb,
  0xe00bc7408082a80240178741010519d01b0740b8040014100e00ba787418104dde0140e80b83a0581b,
  0x1e0190e80c8040016f]))) (.fork (.fork (.tip (readGen [0xe8e9d78f0d86] 7 134
  [0x8405e3a04040f901200bc746c18103e003c0275d1b06040e801080bc74080817a01c013a6c10100c0007,
  0x740621b0310100050003e0274d820208800])) (.tip (readGen [0x1d78f0d84] 14 143
  [0x275e1b06040b500f009d3608080ec028017474d830202f806804eba360c08088021013a6c101010800f,
  0x746c1810474e81506c0a8040010500d00ba3a6c181034403002e8e9b06040c900f00ba3a6c18102fc03c,
  0x700c003000220178e810105f803c02f1d1d060417c3a0621b0310100057803a0275d1b060411f00f009d,
  0x740641d0340d81]))) (.tip (readGen [0xf0e9d74e8d86] 8 136
  [0x480274d82020b780a004e9b040414100e009d3608082560240178e81010448004])))))))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x3a78f0e84] 2 127
  [0x1100bc3608080d20220178e810101a00440274d82020069b0310080001c004])) (.tip (readGen
  [0xe8e9d78f0d86] 17 148 [0x7005d1d040418800f00bc74080820802201746c101018c003]))) (.fork (.tip
  (readGen [0x3c3a74d84] 12 141
  [0x1100ba3a6c181051004202f0d8202054008805e1b040408400f80bc36080803601e017474101004c005])) (.tip
  (readGen [0x75d3a78f0d86] 17 148
  [0x4802f1d02020c4008805e1d040410400e009d36080817201e013a6c10102d0004])))) (.fork (.fork (.tip
  (readGen [0x3c3ae8d84] 14 143
  [0x2d403802e8d820203b00a004eba360c080bef00c87405c1d02e0d8170100008802201746c101010800d,
  0xbce80c43a05e020008f808805e3a040410e00800ba3a6c18104140380275d1b06040bf01200ba786c181,
  0x9005e3a0474d82040c2007805e3a0474d82040b4809005e3a0474d82040b1809005d1d360c082])) (.tip
  (readGen [0x3a3af0d84] 12 141
  [0x1100bc3a08082f2f00c4740621d02f0d8178100028801c0178e811d3608100a802201746c101004c004]))) (.tip
  (readGen [0xe8e82] 10 138
  [0x7804ebc360c0829202201786c101040804402f0e8202045807805d1d0404018740621b03101000044005, 0x0]))))
  (.fork (.fork (.fork (.tip (readGen [0x75d3a78f0d86] 4 130
  [0x3a6c101037403e02f1d023a6c10200ec04402f1d0202012ba0310080009004402f0e82746c102002c007,
  0x8805e1d040413801100bc3a08081e201f01])) (.tip (readGen [0xf0e9d74e8d86] 11 140
  [0x440274d82020ab807c04e9b040414300f80bc36080812402101746c101020c004]))) (.tip (readGen
  [0x3a3af0d84] 11 139
  [0x40805200f00bc7408e9b040803f3a05e1b02f010000d4e81786c0bc040003400f80ba786c1810048016,
  0x8405d1b040407a01080ba787418101cc03c0275d1b060407201100bc7408e9b040805300f00bc7408e9b,
  0x886c0c806000a400f809d786c181024803e0275d1b060408e00f809d360808118021013ae8d830204180,
  0x886c0c4040014a740631d02f0d817c0c00286740be3605f020009e807805e3a0474d82040993c02f0e81,
  0x2101787410105e003e02f0e82020a8007c05e1d040414c01080ba7874181052ce81]))) (.fork (.fork (.tip
  (readGen [0x3c74e8e84] 18 149 [0x1100bc74741810120001])) (.tip (readGen
  [0x3a3af0d84] 15 145 [0x3c02e8e8202083009005e1b040406000f009d3608080b601e013a6c1010114004])))
  (.tip (readGen [0x3a3af0d84] 8 135
  [0x40012b00e009d786c18103a804802e9e1b06040c200e00ba786c181026803802f1d023a6c10200c8006,
  0x740641d02e01000505e01706c0b8]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0xf1d3a3a74d86] 13 142
  [0x4080a9780621d02f0100029c03802f1d1b060405e01100ba3a6c181017004802e8e82786c1020154005,
  0x1100ba3a09e1b])) (.tip (readGen [0x3c3ae8d84] 10 139
  [0x440274d82020ac007004e9b040415600f00bc74080824602201746c1010244004]))) (.tip (readGen
  [0xf0e82] 13 142
  [0x2f0d820204a007005d1d360c080bc0220178e8d830202e1d0340d81a008000aa022017474101013c009,
  0x1c013a6c10105cc03802e8e9b0604168740621d0320d81980c0015201f0178e8101025403e]))) (.fork (.fork
  (.tip (readGen [0x3c3ae8d84] 12 141
  [0x40a2008405d1b04040a801100ba360808108f00c47405e1d02f0d817810000a801f01746c101006c005,
  0x8805e3a0474d82])) (.tip (readGen [0x3a3af0d84] 11 139
  [0x36081009a01c0178e811d36081007ef00c47405f1d02e0d8174100006af00be3a05d1b02f018000d001a,
  0x2e8d820203d807004eba360c080e401c0178e811d3608100a601e0178e811d3608100a401f01747413c,
  0x3af0d8302049007404ebc360c0811e01d013ae8d8302047007c04e9b040408c011009d746c181020c042,
  0x7408e9b040813200f809d36080822802101746c101039ce81986c0c404000a400f80bc36080813c02101,
  0x53004202e9e1d060414b7805e3a0310e817c6c0be08001437805e3a0308e817c6c0c4080013d01100bc,
  0x1f01747410105dc04202f1d02020b5ba0308e81886c0c6060015700f00bc3a08082a001f017874101]))) (.tip
  (readGen [0x3c74e8e84] 16 147 [0xf00ba3a080817001e0178e81010184002])))) (.fork (.fork
  (.fork (.tip (readGen [0x3a3af0d84] 11 139
  [0x401f807805d3c360c08072f00c43a05c1b02f018000d4e81786c0bc040003401080ba786c181004801d,
  0x2039006c05e3a0474d8204029808805e3a0474d8204029007c05d1d04f0d8204026807805e3a0474d82,
  0x22403e0275d1b060408300f80ba3608080f401e0174f0e830203a007405d3c3a0c080e601e013ae8d83,
  0x27803e0275e1b060409200f809d786c181023c03e0275d1b060408e00f809d360808118021013a6c101,
  0xa1807c05e3a040413e3a05f1b02f810004f404402f1d023a6c10204c8e8190040014801f01786c101,
  0x2e8e82020bb808405e1d040415001080bc3a08082980210174f0e83020a5bc02e9d016c740c23605f04,
  0x1f01787410105e003e])) (.tip (readGen [0xf0e9d74e8d86] 7 134
  [0x786c0bc04000fd00e009d786c18103e004802e9e1b06040e800f009d3608081c601e0178e810100c4005,
  0x1e01]))) (.tip (readGen [0x3c3a74d84] 18 149 [0x7004e9b040418901100ba786c1810120002])))
  (.fork (.fork (.tip (readGen [0x1d78f0d84] 12 141
  [0x7805e3a3a0c0828801f013a6c10102a003c0274d8202042009004eba360c080a8021013a6c101006c006,
  0x3c02f1d02020bc80])) (.tip (readGen [0x1d78f0d84] 14 143
  [0x60015e010809d746c181047c04c02e8e9b06040d101100ba3a6c181032403e02f1d023a6c1020104009,
  0xf00bc74741810611d0178740bc040018000f80bc747418105fc04202f0e82020ba3c02f0e81706c0bc]))) (.tip
  (readGen [0x3a3af0d84] 7 133
  [0x38c03802e9e1b06040c17405e1b02f010002f403802f1d023a6c10200c404802f1d023a6c10200c000d,
  0x3a6c10103f4e81886c0c404000f901200ba786c18103d40580275d3c3610081d0e80c43a05e1b0320180,
  0x20a03c02e1d0190740c8360640400094008805e3a0474d8204088007004ebc360c08200f00bc3605e02,
  0x1d01906c0c804f1d02])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0xf1d3a3a74d86] 5 132 [0x7805d1b040413901200bc3608081b202201747410100f0003])) (.tip
  (readGen [0xf0e82] 12 140
  [0x60403a780613a02f8e817c6c0be08000367805d3a0310e818c6c0c4080001b00f00bc74741810068013,
  0x360620400049bc0310d81780800108740bc3605e02746c101015003c02e8e82786c102013803c02f1d1d,
  0x4080ee01100ba3a09e1b04080be7805e1b02f010002b1e0184740c23605e03000543c02f1d0188740c4,
  0x20b0807805e3a3a6c201051003c02f1d1b060411b780613a02f8e817c6c0be080010c01100bc7408e9b,
  0x1e0178e811d3608102f2022017474d83020b8808805d1d360c082cc01c017474d83]))) (.tip (readGen
  [0x3a78f0e84] 11 139
  [0x7c080011e01f01786c101023004202f1d1b060408301100bc7408e9b040807300f00bc7474181013400a,
  0x7805e3a0474d82040a5808805e1d360c082860210178e81010425e0184740c83606303000491d02f8d81,
  0x3e0274d82020a800]))) (.fork (.fork (.tip (readGen [0xe8e82] 10 138
  [0x7805e1b04040a300f00bc3a08081320220174f0e8302048807805e3a0404079740621b02f01000044005, 0x0]))
  (.tip (readGen [0x1d78f0d84] 12 141
  [0x3c02f1d02020bc808805d1d040417100f00bc3a08082b4022013a6c1010210004]))) (.tip (readGen
  [0x3c74e8e84] 14 143
  [0x886c0b806000bf00f00ba3a08080ecf00b83a05c020002f807805d1d360c08088021017474101010800e,
  0x60411d00e009d746c1810415d0198740c43605c0300068808805e1b04040cc740680100064ba02f0e81,
  0x4802f1d1b060418400f00bc746c181058003c0275d1b060415e01080ba3a6c181047c04402e8e9b])))) (.fork
  (.fork (.fork (.tip (readGen [0xf0e82] 6 132
  [0x78e8e8302071007005d1d360c080fa01e01746c10100bde01906c0c8040002e780641d032010000b0008,
  0x8805e1d360c0826801e017874d8302093807005e3a3a0c081e801c01])) (.tip (readGen [0x3a3af0d84] 9
  137 [0x22017874101052003c02f1d0202096008804e9b04040eb00f00bc74080818801e01746c101027c005])))
  (.tip (readGen [0x3a78f0e84] 15 145
  [0x11009d3608083020220178e8101046403802e9e1d06040d300f00bc74080816202201786c1010160005]))) (.fork
  (.fork (.tip (readGen [0x3c3ae8d84] 5 131
  [0x36080825201c013a6c10101f1e0170e80bc3605e0300015008805e3a040402801200bc746c181009c005,
  0xe009d])) (.tip (readGen [0xe8e9d78f0d86] 12 140
  [0x3a6c102045403c0275d1b0604093010809d746c18100d803c02f1d1d060401d011009d746c181006c00c,
  0x4001667405c1d02e0100058403c02e9e1d060415a01100ba3a080829c0220178e8101053404402f1d02,
  0x1100bc747418105c9e0188e80bc3a05e1b02f020005b0e81846c0c2]))) (.tip (readGen
  [0xf0e9d74e8d86] 10 138
  [0x3ae8d8302050007005d3c360c081220220174f0d8302046807805e3a040403e00e009d786c181004400c,
  0x60413c01100bc74080825ef00c4360620200097007804e9b040412d780643a0310d81880c0024601c01,
  0xf00bc7408e9b040815801100bc3a6c181052404402e8e9b]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0xf0e82] 13 142
  [0x3a09e1b04080a701200ba3a6c1810179d0170740b8040005500f00ba3a080809e01e0178e81010070006,
  0x1d0178740bc04000a900f00ba])) (.tip (readGen [0xf0e9d74e8d86] 13 142
  [0x11009d36080819a022013ae8d8302062808805e1b04040ad01080bc74080808602201786c1010070006,
  0x8405e3a040411c]))) (.tip (readGen [0xf1d3a3a74d86] 9 136
  [0x7805d1d04f0d8204043009005d1d04f0d8204026007005d1d04f0d820401e809004eba786c201005c012,
  0xc801e0174f0d8302061808804eba360c08142f00bc36062020004fbc02f1d0188740c436062040004e00,
  0x78e8d8302096007805d1d360c0821001e01747413c3608101d801e017474d8302075808805d3c360c081,
  0x60415500f00ba3608082a401e01787413a36081028e022013ae8d83020a2808805d1d360c0826002201,
  0x4402f1d1b]))) (.fork (.fork (.tip (readGen [0xf0e9d74e8d86] 16 146
  [0x2e9e1b06040b801100bc36080816002201746c10102bde01786c0c4040004600f00ba786c1810084008,
  0x24013a6c1010595d01786c0bc0400121011009d786c181035003c])) (.tip (readGen [0xf0d82] 14 144
  [0x4802f0e82020c0008805d1d040417f00f009d360808154018013a6c1010158004]))) (.tip (readGen
  [0xf0e82] 4 130
  [0x1100bc3608081b801e017474101036004202e8d8202035bc0308d81840800076022013a6c1010094006,
  0x8405e3a04040dd])))) (.fork (.fork (.fork (.tip (readGen [0xf0e82] 5 132
  [0x1c013a6c101049804802e8e820206c807805e1b040403c01100ba36080805401e0178e8101009c005])) (.tip
  (readGen [0x3a3af0d84] 11 139
  [0x3a6c10200fc03c02e9e1b06040393a0621b031010000d4e81846c0c2040003400f80ba786c1810048017,
  0x787418101cc04202f1d023a6c102014c03c02f1d023a6c102014804202e8e82786c102013403c02f1d02,
  0x3ae8d8302047008404e9b040408c00f809d36080811201f01746c10101ec03c02e9e1d060407401080ba,
  0x600143740611d030810004f403c02f1d023a6c10204c80420274d820208d1d02f0d8188080014802101,
  0x2101787410105e003e02f1d02020b5808405d3c3a0c08296740c23606102000a53a0310e817c6c0be]))) (.tip
  (readGen [] 16 145
  [0x206a3c0310d817808001780220174f0e83020583a0310e818809e1d0404021740641b02e01000080005,
  0x3c0310e81786c0b806e8e82]))) (.fork (.fork (.tip (readGen [0xf1d3a3a74d86] 12 140
  [0x13803802e9e1b060403a00f80ba3a09e1b040803601280ba3a09e1b040801b00d00ba786c1810068016,
  0xf00ba3a08080e001e017474d830202c806005e3a3a6c201015003c02e8e9b06040507805e3a0310100,
  0x4080ac01080ba3a09e1b04080a87405e1b02f0100029804402e8e82786c102024c03c02e8e9b0604090,
  0x3a6c181045403e02e8e82786c102043003c02f0e82746c10203b9e0188e80bc04000be01100ba3a09e1b,
  0x3c02f1d1b060416e00f00ba36080829a740b43605a02746c101051004402e8e9b060412500f00ba])) (.tip
  (readGen [0x3a3af0d84] 14 143
  [0x60405a00a009d786c181015c0100275d1b060405601200bc7408e9b040804400c009d786c1810104018,
  0x32405002e9e1b06040bf012009d746c18102d40180275e1b06040ab00c009d746c18102a80200275e1b,
  0xe00bc7408e9b040811d011009d36080821c0380174f0d8302068807005d1b04040cc00c00ba786c181,
  0x2e010005a4e81906c0c80400163740641d02e0100058001002e9e1d060415e01200bc7408e9b040811f,
  0x4611e01207409004001847806c3a02e0e81a00c002fe01c01787410105f9e01906c0b8040017c3a05c1b,
  0x7405f9b02fc100]))) (.tip (readGen [0xe8e9d78f0d86] 9 136
  [0x3a0c0814201e013ae8d8302045007804eba360c0809801e0178e8d8302025807805e1d746c201005c014,
  0x474d8204075807805e3a360c081c8f00bc7405e1d0310d818810001880240178e8d8302061808805d3c,
  0x3a6c101044c03c0274d8202087808805d1d04040fe01100bc7408081ee01e013ae8d8302076008805e3a,
  0x74f0e83020a2807005e3a0474d82040981d0330d819808002580240178e811d360810244e80bc3605e02,
  0x3c0311d0188740bc3605e04000ba9d02e0d817008002aa01e01]))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0x3a78f0e84] 3 129
  [0x4402f0d820206f808804e9b040402301100bc74080802001e013a6c101003c004])) (.tip (readGen
  [0xf0e9d74e8d86] 9 136
  [0x74080812e01e0174f0d8302045006804ebc360c0809601a0174f0d830201e806805d1d786c201005c016,
  0x4080c4011009d786c181030c04802e8e9b06040a1013009d746c181027c0480275d1b060409c00f00bc,
  0x7805e1b0310100042003c02e9e1b06040ec3a0581b02e010003ac0380275e1b06040e401100bc7408e9b,
  0x7874d83020a3808805d1d360c0828a0260178e811d360810258f00bc3a0620200091007805e3a040410f,
  0x3c02f1d023a6c102055403c0274d82020a9008805e1d360c0829001c01]))) (.fork (.tip (readGen
  [0x3c3a74d84] 11 139
  [0x400072012009d786c181013403c02e8e9b060403500f80ba3a6c18100d003e02e8e82786c1020048015,
  0x780c0011c01e01746c101023004202e8d8202044808405d1d040407a00e00bc3a6c18101d1e0178e80bc,
  0x45003e02f0d8202084807c05d1d04040e701100ba3a6c181029003e02e9e1b06040927405f1d02f8d81,
  0x20a5808805d1d360c0829401e017474d830209e808405e1b040413100f80ba36080823402101746c101,
  0x10809d3608082ee022017874d83])) (.tip (readGen [0xf0d82] 18 148
  [0x740621d02f01000624001])))) (.fork (.fork (.tip (readGen [0x3a78f0e84] 18 149
  [0x7805e1b03101000120001])) (.tip (readGen [0x75d3a78f0d86] 10 138
  [0x1100bc3a0808146024013a6c10102640440274d8202044008805e1d040403301100bc3a6c1810044009,
  0x7805e3a04041767805e1d02f0d81700c002920220178e8e830209e008805e3a04040a5]))) (.tip (readGen
  [0xe8e82] 15 144
  [0x20573c0260e81906c0a0060006001100ba7874181017403c02f0e9b060405b01100bc3a6c1810114013,
  0x338e81886c0c404000c000f00ba3a08081760280174f0e830205b007805d3c3a0c081620220174f0e83,
  0x8805e1d360c0823c02401747413c36081020ce80c83a0640278e8101034de0188e80bc3a05e1b0310200,
  0x20c1008804ebc360c08302740bc3605e02786c10105a804802e9e1b060416400f00ba7874d840209000,
  0x7805d3c360c0830a01e013af0d83])))) (.fork (.fork (.fork (.tip (readGen [0x3a78f0e84] 6 133
  [0x3c02f0d8202099807805e1b04040fc00e00bc3a08081c40240178e810100b8004])) (.tip (readGen
  [0xf0d82] 7 134 [0xf00c836064020009b007004ebc360c081d001e017474101038c003]))) (.tip
  (readGen [0xf1d3a3a74d86] 14 144
  [0x3802e8d82020c2009005e1b04040d100f00ba3a080815401c0174741010158004]))) (.fork (.fork (.tip
  (readGen [0x3c3a74d84] 2 127
  [0xe818804001b402201747410101dc04402e8d8202034808805e1b040406800f00bc3a6c1810038005])) (.tip
  (readGen [0x3a3af0d84] 14 143
  [0x786c18103440380275e1b06040ab00d009d746c18102a80380275d1b060405600f009d786c181010400b,
  0x20c03a02e0e817008002fe02401747410105d0e81886c0c4040016901100bc7408e9b040811f01200ba,
  0x3a02e0e819008003080180174f0e83]))) (.tip (readGen [0xf1d3a3a74d86] 12 140
  [0xa00220174f0d830201d008c05d1d04f0d820400d808805d3c360c08034e80c83a0621b0310180004c00d,
  0x786c10202a004402e8e82786c102024c04402e8e9b060409001200bc7474d840202a007005d1d360c080,
  0x11009d746c1810569e0188740c43606403746c1010511e0178e80c43a0621b031020002f803e02e8e82,
  0xf00bc3a09d1b0408172]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 10 139
  [0x8805e1b040413c01100bc3a08081220220174741010044003])) (.tip (readGen [0x3a78f0e84] 10 137
  [0x88740c8360620300045807805e3a040406e01100ba786c1810101d0188740c436064037874101004400b,
  0x42804802f0e9b060410201200bc7408e9b0408101011009d3608081fee80c43a05e0278e81010245e01,
  0x1e01786c0b40474d82020a4808805e1b040411801100bc746c181]))) (.tip (readGen [0x3c3ae8d84] 10
  137 [0x7805d1b040406e740621b03101000101e0190e80c83a0621b031020000f803c02f1d023a6c10200cc01e,
  0x88740cc3606803746c1010245e01786c0c404e8d8202046809005e3a360c08116022013ae8d830203c80,
  0x4080a301100ba7874d840205100a804eba786c20102800480275d1b060409d780621b02f01000261e01,
  0x7408e9b040810201100ba3a6c18104040340275d1b06040e600e00bc7408e9b04080e501200bc7408e9b,
  0x310d81881000248e80bc3a05c1b02f01bc7408082460220178e8101046004402e9e1b060410a01100bc,
  0x3a6c10204ece81706c0b8040012f3a05c1b02e013c74080825c0240178e811d36081025af00bc740621d,
  0x3a6c1010561d01606c0b00474d82020ab007805e3a0474d82040a9807805d3c3a6c20104f003c02f1d02,
  0x1200ba3a6c18105d9e0178e80c83606603]))) (.fork (.fork (.tip (readGen [0x3a78f0e84] 15 145
  [0xe00ba7874181034c04802f0e8202069008805e3a04040b101200bc7408080ba01e01786c1010160007,
  0x3c0274d82020c0807805e3a0404119])) (.tip (readGen [0x3a3af0d84] 12 141
  [0x3c0310e8178080028801e0178e811d3608100a802201746c101004c003]))) (.tip (readGen
  [0xe8e9d78f0d86] 4 130 [0x4402f1d020209c008804e9b04040e000f009d746c18100ec003])))) (.fork
  (.fork (.fork (.tip (readGen [0x3c3a74d84] 14 143
  [0x402f80a005d3c360c080b401c0174f0d830202bba02c0e81c06c0d0060005601200bc746c181011000d,
  0x3a6c1810415e0190740b804000b500e00ba786c18102add0170740d0360640300055006005d1d04f0d82,
  0x4802e8e9b060417f00e009d3608082e8024013a6c101057404802f1d1b060411d01400bc])) (.tip (readGen
  [0x1d78f0d84] 9 137
  [0x11009d3608081d801e01747410103100440274d8202045008804e9b040403d00f00bc3a6c181005c007,
  0x4402f1d02020a4007805d1d040412c]))) (.tip (readGen [0x3a78f0e84] 17 147
  [0x1e01886c0bc04000b9740621d0310100011c002]))) (.fork (.fork (.tip (readGen [0xf1d3a3a74d86]
  3 128 [0x2201746c10103bc03c02e8e82786c102036de0188e80bc3a05e030003c1b03100800028004])) (.tip
  (readGen [0xf0d82] 12 140
  [0x60403600f00ba7874181007404a0275e1b060401b00c80ba3a09e1b040801a00d00ba3a6c181004c01d,
  0x5804ebc746c201015003c0275d1b060405001300ba3a6c181013803802e8e82786c10200e803e0275e1b,
  0x3af0d8302054007805d1d360c0814c024013af0d8302049808804ebc360c0810801a013ae8d830202c80,
  0x2086007805d3c3a0c081dc01e01747413c3608101c201c017474d830205f008804ebc360c0815801f01,
  0x586c0ac04e8e82020a2008804eba360c0824a024013ae8d830208d806804eba360c0822a01e013af0d83,
  0x1100bc747418105b804402f1d1d06041617805e3a02f0e81706c0b8080015a780621b03101000564e81,
  0x1100ba787418105c804402f1d1d0604171]))) (.tip (readGen [0x3a3af0d84] 10 137
  [0x3a6c102010003c02f1d023a6c10200f803c02e8e82786c1020061d0170740b83605c03786c101004401a,
  0x2f1d023a6c10202600500275d3c36100812201e013ae9e1b080408d00d009d786c181022c03c02f1d02,
  0xf00ba78741810294e81886c0cc04e8e82020511d0320d819009d1b04040a000e009d786c1810264038,
  0x20853c02e1d0178740ac360580400081007005d3c3a0c0820201e01787410103fce81706c0b804000ed,
  0x33019d36080825c740cc360660200096bc02c0d819008e9b040412300f009d36080823001e013ae8d83,
  0x78741010524e81986c0c404e8e820209e3a02f0e8178080027601a0178e811d36081025ef00b4740641b,
  0xe80c43a0681b03301bc7408082b0740c83606402])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x75d3a78f0d86] 4 130
  [0x2078807c04e9b04040dd01080bc7408e9b040803b01100bc74080804af00c43a0621b03101800090005,
  0x4402f0e82])) (.tip (readGen [0x3c3ae8d84] 10 137
  [0x20489d02f0d817809d1b040408d01100ba3608080dcf00bc3a0620200020007004ebc746c201004400f,
  0x31013c74080824601e0178e8101046003c02e9e1b060410a00f00ba3a6c1810405e01786c0bc04e8d82,
  0x1100bc7474d84020a4808805d3c3a6c20104f0e81886c0c4040012f01100bc7408e9b040812d3a0621b,
  0x1e0188e80c40474d82020ac3a0310d818808e9b0404156]))) (.tip (readGen [0x3a78f0e84] 12 141
  [0xf00bc3a6c181051004202f1d0202054008805e1b040409000f00bc3a080807401f0178e8101006c006,
  0x7004e9b0404179]))) (.fork (.fork (.tip (readGen [0x3c74e8e84] 14 143
  [0xf00bc747418102ac03c02f1d1d060405700f00bc74741810104003])) (.tip (readGen [0xf0d82] 14 142
  [0x12009d74f0d840202bba02e0d817008e9b040405600e009d78e8d8402022007c04eba786c2010104015,
  0x205fbc02e1d017008e9b04040b5011009d74f0d8402055ba02e009d360808154018013ae9e1b080405a,
  0x746c201047c0380275e3a36100823a01f013ae8d83020871d02c0d816009e1d040410501200ba3af0d84,
  0x6001743a0611b030813a3a08082d2740bc3605e027474101058dd0188740b83605e03000ae808404ebc,
  0x7405c1b032013c3a0808300740b43605e02747410105fce81786c0bc04e8e82020be3a0330e81906c0bc,
  0x1d0310d818809d1d0404184]))) (.tip (readGen [0x3c74e8e84] 14 143
  [0x34404402f1d0202068007805d1d04f0d820405abc0321d01a0740c8060005f00f00ba3a6c1810110008,
  0x3c02f1d1b060416300f00ba3a6c18104740380275d1b06041057805c1b0320100])))) (.fork (.fork (.fork
  (.tip (readGen [0x3c3ae8d84] 7 133
  [0x7408e9b04080e300f00bc7408e9b04080bd7805e3a02f010000c5e0170e80c83a0641b032020000c000b,
  0x4001107405e1b02f013c7408081fa018013af1d1b08040f8780681d0340d81a00dd1b04040e801100bc,
  0x1d01706c0b80474d82020a0007005d3c3a6c20104d804802f1d023a6c10204a1d0188740c4])) (.tip
  (readGen [0x3c3ae8d84] 11 139
  [0x14c04202f0e82746c1020135d01886c0c4040003f01080bc7408e9b040803500f809d746c1810048010,
  0x240210178e8d8302047808405d3c360c0811c0210178e8101023003e02e9e1b0604083780611d02f8100,
  0x7408e9b040814300f80bc7408e9b040813d7805e1d031010004c803e02e8d8202084807c05e3a360c081,
  0x3a02f1d023a6c102055c04402e8e9b060414b01080bc]))) (.tip (readGen [0x3c3a74d84] 17 147
  [0x12009d36080830e022017474d8302082007805d3c360c081686c0b802000b3011009d786c1810088005]))) (.fork
  (.fork (.tip (readGen [0xf0e82] 12 140
  [0xa0f00be7405f1d02f8d817c100006c0220178e811d36081003a6c0b8020001b00f80bc74741810068014,
  0x50f00c43a0620200049808805e3a040407101100bc3608080e001e0178e8d830202c808805e3a360c080,
  0x1100bc3a6c181056803c0274d82020a7007805e3a360c0822a740c43606202000563a0308d818408001,
  0x7408e9b040817200f00ba3a6c18105b804802e8e9b060416c00f00ba3a6c181059804802e8e9b0604161,
  0xf00bc7408e9b040817900f00bc])) (.tip (readGen [0x3a3af0d84] 9 137
  [0x474d8204089808804e9b04040eb00f00bc74080818801e01746c101027c04402e8e82786c102005c009,
  0x7805e3a0310e81886c0c4080017001100bc3a080829001e0178e810104b00480274d8202091007805e3a]))) (.tip
  (readGen [0x3a3af0d84] 4 129
  [0x6040dd012009d746c181037004202f1d023a6c10201ac04402e9e1d06040253605e0178741010090008,
  0xe80c40200138740621b02f010003c5e0188e80bc3a05e1b02f020003c00420275e1b]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0xf0e82] 16 146
  [0x3c02e8e82020311d02f0d8188080004201e0178741010080003])) (.tip (readGen [0x3c3ae8d84] 15
  145 [0x1200ba360808232024013ae8d8302069807005d1b04040b100e00ba3608080ba0240178e81010160007,
  0x1200bc7408e9b040816a7805c3a0320e81906c0c80800120]))) (.tip (readGen [0xf1d3a3a74d86] 10
  138 [0x2f0e81786c0bc08000a001100ba3a09e1b040809101100ba3a09e1b040808d01100ba786c1810044008,
  0x1e0178e8d83020ac007805e3a360c082ac022013ae8d830209e007805d1b040412d780623a]))) (.fork (.fork
  (.tip (readGen [0x3c74e8e84] 15 145
  [0x1e01886c0bc04000d301100ba3a080816c01e0178e81010180003])) (.tip (readGen [0xf0d82] 16 146
  [0x3c02e8e82786c102035003c0275e1b06040b800f00ba3a09e1b0408061011009d786c1810084004]))) (.tip
  (readGen [0xf0e9d74e8d86] 4 130
  [0x274d820209c008805e3a04040e001100ba786c18100ec04802f0e9b060402400e009d746c181002c005, 0x3c]))))
  (.fork (.fork (.fork (.tip (readGen [0x3c3ae8d84] 12 141
  [0x3f0274d82020b3008405e3a040411501040ba36080815001f01746c101024c004])) (.tip (readGen
  [0xe8e9d78f0d86] 7 134
  [0x786c0bc040014000f00bc746c18103e003c0275d1b06040e800f80bc7408081c6021013a6c10100c4005,
  0x1e01]))) (.tip (readGen [0x3c74e8e84] 15 145
  [0x3a6c1810481e0168e80b03605a0300069807805e3a04040c001100ba3a08081620220174741010174005,
  0xf00ba]))) (.fork (.fork (.tip (readGen [0x3a3af0d84] 10 137
  [0x7005e3a0474d820401f1d0310d8188080006602201747413c360810030740c43605e02786c101004401a,
  0x786c18102200440275d1b060408200f00ba36080810201e0174f0d830203c807805e3a0474d820402000,
  0x460220174f0d830204e807805e3a0474d820404c007804eba786c20102440340275e1b060408b011009d,
  0x3ae8d83020853c02e1d0188740bc3605c0400081007805e1d04040ff3a0621b03301000394d817004001,
  0x90740bc360620300096808805e3a0474d82040923c02f0d817808e9b040412300f009d36080823001e01,
  0x7809d1d040413c7805e1b031010004ec03c02f1d023a6c10204bde0178e80c436068033a6c10104b9d01,
  0x1d02f0d81])) (.tip (readGen [0x3a3af0d84] 15 145
  [0x7874101060403802f1d023a6c102048003802e9e1b06040d300f00ba360808194022013a6c1010160005,
  0x2201]))) (.tip (readGen [0x75d3a78f0d86] 11 138
  [0x3605c0378e810101d0e817c6c0be04f1d0202039808405e3a0474d8204037808805e3a3a6c2010134010,
  0x7c05e3a0474d82040849b02f009d36080812401f013af0d8302046007c04ebc746c201020dd0188740bc,
  0x846c0c204f0e82020a51d02f8d817c09e1d04041437405f1d02f813c3a080827a021013af0d830208a00,
  0x4202e9e1d060416b3606201000a83a02f8d81840800298740c2360610278e8101052ce81]))))))))))

/-- The kept slots of step 31. -/
noncomputable def step31Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 0 1 [])) (.tip (readKept 581 1 []))) (.fork (.tip (readKept 306 1 [])) (.tip (readKept
  903 1 [])))) (.fork (.fork (.tip (readKept 168 1 [0x20817ce810101ec001])) (.tip (readKept 753 1
  []))) (.tip (readKept 435 1 [])))) (.fork (.fork (.fork (.tip (readKept 74 1
  [0x1f817c741010068001])) (.tip (readKept 670 2
  [0x2000e401040ba3608081a202101746c101033003c02e8e8202061807804e9b040409100f808001c4006, 0x3e])))
  (.tip (readKept 368 2 [0x44020010a00f80ba3608081cc022010006e80820400174022013a6c1010198005])))
  (.fork (.fork (.tip (readKept 232 1 [0xfc0be740808186020817ce810101a8002])) (.tip (readKept 819 1
  [0xf80be7408081fc021017ce81010198002]))) (.tip (readKept 518 1 [0x1040800070001]))))) (.fork
  (.fork (.fork (.fork (.tip (readKept 38 1 [0x8205d1d040402c010408000a0002])) (.tip (readKept 627 1
  []))) (.fork (.tip (readKept 335 1
  [0x20810007e0082040019a02101746c101032c04102000c701040800218005])) (.tip (readKept 925 1
  [0x1f817ce810101c0001])))) (.fork (.fork (.tip (readKept 195 1 [])) (.tip (readKept 783 1
  [0x1f817ce810102f8001]))) (.tip (readKept 478 1
  [0xfc0be74080817201f817ce8101023403f02f9d020203a007e05d3e360c080e0020817ce810100ec005])))) (.fork
  (.fork (.fork (.tip (readKept 117 1 [0xf80ba3608080dc0210100030007c04e9b040405e01040800174004]))
  (.tip (readKept 717 1
  [0x8205d1b04040d70104080031803f02e8e820205f0082040013a01f81746c1010188005]))) (.tip (readKept 399
  1 []))) (.fork (.fork (.tip (readKept 266 1
  [0x3605f82746c101032ce81826c0c104000c700f80ba3a6c181030004102e8e9b06040bc010408001ac00a,
  0x7474d8302084007e04e9b04040f900fc0ba3a6c18103dc03f0274d820206d9d02fcd817e080019a740bf, 0x1f81]))
  (.tip (readKept 862 1 [0x1080be74080811e021017ce810101c0002]))) (.tip (readKept 548 1 []))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readKept 18 1 [0x1040800010001])) (.tip (readKept 603 1
  [0x2c80410274d8202055807e0400112021017474d8302031008204e9b040403a00fc09d746c18100c8009,
  0x1f813a6c10103ac03f02e8e82020631d02fcd817e080017c020813a6c101]))) (.fork (.tip (readKept 320 1
  [0x10808003d8001])) (.tip (readKept 914 1 [])))) (.fork (.fork (.tip (readKept 179 1 [])) (.tip
  (readKept 770 1 [0x7e04e9b04040320104080009c002]))) (.tip (readKept 453 1 [])))) (.fork (.fork
  (.fork (.tip (readKept 94 1 [])) (.tip (readKept 695 1 [0x1f817ce8101032c001]))) (.tip (readKept
  386 1 []))) (.fork (.fork (.tip (readKept 249 1 [0x1f817c6c101003c001])) (.tip (readKept 840 1
  []))) (.tip (readKept 537 1 [0x4102e8d820202b8082040006e020813a6c1010064003]))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 56 1 [0x20817c741010218001])) (.tip (readKept 647 1
  [0x8405d1b04040a4011009d3608081100210100033808204000ac021013a6c1010128005]))) (.tip (readKept 353
  1 [0x21017ce8101037c001]))) (.fork (.fork (.tip (readKept 215 1 [0x20817ce8101020c001])) (.tip
  (readKept 799 2
  [0x7c6c18102dc0420275f1b06040b400f80be3a0808162021017ce8e830204b808804ebe746c201022c00c,
  0x3a0c081c601f017ce8e8302067808405f1d04040ca010809d7c6c18102fc04102f9d1d06040b8010409d,
  0x9004ebe360c081ec01f017ce8e8302074009805f3a]))) (.tip (readKept 496 1
  [0x8205d1b04040e80104080007c002])))) (.fork (.fork (.fork (.tip (readKept 133 1 [])) (.tip
  (readKept 735 1 []))) (.tip (readKept 416 1 [0x20817ce810102d0001]))) (.fork (.fork (.tip
  (readKept 289 1 [0x20817c6c101002c001])) (.tip (readKept 884 1 []))) (.tip (readKept 567 1
  [0x2f9d020207b807e05f3a0474d8204065807e05f3a04040c000fc0be740808178020817ce81010268005,
  0x3f]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 9 1 [0xfc080001c001]))
  (.tip (readKept 592 1 [0x1f017ce81010128001]))) (.fork (.tip (readKept 313 1
  [0x746c18103dc03e02f9d1d361008196020817c6c101031003f02f9d1b06040c001040be746c18102f0006,
  0x3f02f9d1b060410800f80be])) (.tip (readKept 907 1 [])))) (.fork (.fork (.tip (readKept 173 1 []))
  (.tip (readKept 760 1
  [0xe201d813a6c101038003802e8d8202056807c04e9b04040a000fc0ba3a080811801e813a6c101020c009,
  0xfc080040004302e8d820207d007e05d1d04040f200f809d3608081]))) (.tip (readKept 447 1 [])))) (.fork
  (.fork (.fork (.tip (readKept 83 1 [])) (.tip (readKept 678 1
  [0x10408003b804202000e501080800314003]))) (.tip (readKept 377 1 []))) (.fork (.fork (.tip
  (readKept 240 1 [])) (.tip (readKept 828 1 []))) (.tip (readKept 529 1 []))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 48 1 [])) (.tip (readKept 634 1
  [0xf80ba3608081ba01f01746c101035003e02e8e8202069808404e9b040409201080ba3a6c1810198009,
  0x3e02e8d8202085008404001fe01e017474d830207f008405d1d04040e9]))) (.tip (readKept 346 1
  [0x21017ce81010398001]))) (.fork (.fork (.tip (readKept 209 1 [0x20817c6c10101d4001])) (.tip
  (readKept 788 1 [0x3f02e8d820207d008205d1d040408c00fc0800130003]))) (.tip (readKept 490 1
  [0x4102f8d820205c807e05f1b040407401080be746c18101c0003])))) (.fork (.fork (.fork (.tip (readKept
  125 1 [0x7e040020001f81747410103c803e0274d8202070007e04e9b040408300f808001e0005])) (.tip (readKept
  725 1 [0x14021013a6c10103f804102000f501040ba3608081cc01f810006e808204001a801e013a6c1010198007,
  0x7e04002]))) (.tip (readKept 404 1 [0x42020010200fc08002fc002]))) (.fork (.fork (.tip (readKept
  275 2 [0x274d8202058808405d1d04040a500f80ba3a6c181025cd818805d1b040408b01080ba3a6c181017000d,
  0x6040e300fc0ba3608081c4e80c13a0619b030818002fdd0182740bf04000b73a0611b030810002d0042,
  0x740611b03081000409d0188740bc04000f600f80ba3a6c18103a003c02e8e9b])) (.tip (readKept 874 1
  [0x7c04000f00210174741010138002]))) (.tip (readKept 558 1 [0x20817c6c10101b8001])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 28 1 [0x8204e9b040400f01040800014002])) (.tip
  (readKept 618 1 [0x20817ce81010034001]))) (.fork (.tip (readKept 330 1 [])) (.tip (readKept 921 1
  [])))) (.fork (.fork (.tip (readKept 188 1 [])) (.tip (readKept 777 1 []))) (.tip (readKept 460 1
  [0x10c0be740808186020817ce81010164002])))) (.fork (.fork (.fork (.tip (readKept 107 2
  [0x7c04e9b040403900fc08000bc002])) (.tip (readKept 705 1 [0x21017c7410100e4001]))) (.tip (readKept
  391 1 [0x1040800248001]))) (.fork (.fork (.tip (readKept 257 2
  [0x1f01746c101017c03f02e8d820202b8082040006c021013a6c1010064004])) (.tip (readKept 848 1
  [0x3e02e8d8202061807e04e9b040407b01080ba3608080d401f0174741010114004]))) (.tip (readKept 542 1
  [0x1f817ce810100c4001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 62 1 [0xf808001f0001]))
  (.tip (readKept 659 1 [0x21017ce81010184001]))) (.tip (readKept 362 1 []))) (.fork (.fork (.tip
  (readKept 220 1
  [0xfc0ba3608080ee01f81746c10101bdd01826c0c1040006300fc0ba3608080a201f013a6c1010080005])) (.tip
  (readKept 808 1 []))) (.tip (readKept 511 1 [])))) (.fork (.fork (.fork (.tip (readKept 143 1 []))
  (.tip (readKept 744 1 [0x7e04e9b040406e01040800150002]))) (.tip (readKept 426 1
  [0x22010003b807c04000de01f810002d008404000b00210174741010040005]))) (.fork (.fork (.tip (readKept
  298 1 [])) (.tip (readKept 894 1
  [0x6040cb00fc09d36080818e01f81747410102f003f0274d8202043008404e9b040407f00fc0800154009,
  0x20810007c808204001b6021813a6c101033403f0275d1b]))) (.tip (readKept 575 1 [])))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 4 1 [0x1040800004001])) (.tip (readKept
  588 1 [0x3f02f9d020206c008205f3a0474d8204057007e05f3a04040aa01040ba7c6c1810188004]))) (.fork (.tip
  (readKept 309 1
  [0x36062030005e007e04eba360c0815ee80c13a05f820004d007e05d1b040409500fc09d746c1810218013,
  0x3605d023a6c101032c0410275d1b06040c701040ba360808188e80bc3a05f9b02ec1800301d0182740c3,
  0x7e04e9b04040f300fc09d3608081de020813a6c101036804102e8e8202069007c04eba360c0819ae80bc,
  0x425d017c740bf3605e83000841d030cd8186080020801f81747410103e5d0178740bf3605d830007b80,
  0x1f813a6c101])) (.tip (readKept 905 1 [])))) (.fork (.fork (.tip (readKept 171 1 [])) (.tip
  (readKept 755 1 []))) (.tip (readKept 440 1
  [0x8205f3a040406f01040be74080803c020817ce81010068003])))) (.fork (.fork (.fork (.tip (readKept 81
  1 [])) (.tip (readKept 675 1 []))) (.tip (readKept 372 1
  [0x208100040807e04000e402081746c1010178003]))) (.fork (.fork (.tip (readKept 237 1 [])) (.tip
  (readKept 824 1 []))) (.tip (readKept 524 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 43
  1 [0xf80ba3608081fc01f0100074808405d1d04040df01080800308004])) (.tip (readKept 630 1
  [0x2e8e820207d008805d1b04040f1010408003c004202e8e8202056807805d1b04040a0010808001f0008,
  0x3f020010b0104080041803f]))) (.fork (.tip (readKept 339 1 [0xf80be74080821401f017ce81010374002]))
  (.tip (readKept 933 1 [0x20817c741010018001])))) (.fork (.fork (.tip (readKept 200 1
  [0x4202e8d820206f808404001a801f013a6c1010198003])) (.tip (readKept 786 2
  [0x10408003e003e0274d8202073008804e9b04040df010808002cc004]))) (.tip (readKept 482 2
  [0x41020009e01080800270002])))) (.fork (.fork (.fork (.tip (readKept 123 2
  [0x2060807c04e9b04040ba00e80ba3a08081660208100056008405d1d04040923a0651b03281000198011,
  0x746c181037c0440274d820206e807c05d1d04040d500d809d3608081a802101746c101030803e02e8d82,
  0x36063030007f007e05d1d04040f800f809d3608081ea02101746c10103a403e0275d1b06040e600d809d,
  0x21013a6c1010429d018c740b0])) (.tip (readKept 722 1 []))) (.tip (readKept 402 1
  [0x21010004e008205d1d040408701080ba3a08080ea01f01746c10101c0004]))) (.fork (.fork (.tip (readKept
  272 2 [0x7c6c101035804402f9d1b06040a001080be3a6c181023004202f9d1b060408300f00be3a6c1810138009,
  0x7e05f1b040410701080be36080820c01e017c74d8302079007805f3a360c081e202101])) (.tip (readKept 865 1
  [0x3f0274d8202031807e040006a01e81746c1010040003]))) (.tip (readKept 553 1
  [0x2101747413e3608101be021017c6c1010210002])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 24 1 [0x20817c6c10100b0001])) (.tip (readKept 608 1 []))) (.fork (.tip (readKept 323 1
  [0x208100073807e05d1d04040d700f409d36080817c0210100055808405d1d04040620104080013c006])) (.tip
  (readKept 916 2 [0x410274d8202043808804e9b0404075010408001b4003])))) (.fork (.fork (.tip (readKept
  181 1 [])) (.tip (readKept 775 1 []))) (.tip (readKept 455 1 [])))) (.fork (.fork (.fork (.tip
  (readKept 102 2 [0x104080014c0440274d820201c807c05d1d0404031010408000bc004])) (.tip (readKept 701
  2 [0xf009d3608081c602101746c10102fc03f02e8d820205b808405d1b04040b43a05f1b02f8100022c006,
  0x7805d1b04040f6]))) (.tip (readKept 388 1 []))) (.fork (.fork (.tip (readKept 254 1 [])) (.tip
  (readKept 845 1
  [0x2f9d0202071808405f3a04040cf00fc0be74080817001f017ce8101025c03e02f9d023a6c102022c005, 0x3c])))
  (.tip (readKept 540 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 60 1 [])) (.tip
  (readKept 653 2 [0x7c04e9b040405e01040800174002]))) (.tip (readKept 360 1 []))) (.fork (.fork
  (.tip (readKept 218 2
  [0x2e8e8202061807c040014c01e01747410101a8042020005001080ba3a080809602081746c10100f0006, 0x46]))
  (.tip (readKept 803 1
  [0x203f007e05d1b040407200fc09d746c18101b804102e8d8202032008405d1d040405401040800098007,
  0x1f81746c101026c03f02e8e82]))) (.tip (readKept 504 1 [0xfc0be740808186020817ce8101012c002]))))
  (.fork (.fork (.fork (.tip (readKept 138 1 [0x21017ce810102b4001])) (.tip (readKept 739 2
  [0x21013a6c101029004102e8e8202044008404e9b040403401040800060004]))) (.tip (readKept 423 1 [])))
  (.fork (.fork (.tip (readKept 293 1
  [0x2084008205d1b04040f701080ba3a6c181032c04202e8d8202060007e05d1d040407f00fc08001a4006,
  0x4102e8d82])) (.tip (readKept 889 1 [0x3e02f8e8202053808405f1d04040a100f80be747418101c0003])))
  (.tip (readKept 571 1 [0x1f817ce81010094001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 14 1 [])) (.tip (readKept 599 1 [0x1f817ce81010044001]))) (.fork (.tip (readKept
  317 1 [])) (.tip (readKept 909 2
  [0x207b006805d1d04040e3010808002a403f0274d8202054008804e9b040408e00e009d746c181022c006,
  0x440274d82])))) (.fork (.fork (.tip (readKept 175 1 [])) (.tip (readKept 763 2
  [0x41020008801080800194002]))) (.tip (readKept 449 1
  [0x2f8e820204c808404ebe360c0812201f817c74101020804202f9d1d060406a01040be74741810164007,
  0x8405f1d04040e400fc0be7474181030c03f])))) (.fork (.fork (.fork (.tip (readKept 90 1
  [0x20817ce810101a0001])) (.tip (readKept 691 1 [0x20817ce8101018c001]))) (.tip (readKept 382 1
  [0x1b0174f8d830207f007c05f3a04040e900f80be7408081a6021017ce81010304004]))) (.fork (.fork (.tip
  (readKept 244 1 [])) (.tip (readKept 833 1 [0x20817c741010260001]))) (.tip (readKept 533 1 [])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 52 1 [])) (.tip (readKept 640 1
  [0x1100be7408081ec020817ce810102dc002]))) (.tip (readKept 349 1 []))) (.fork (.fork (.tip
  (readKept 212 1 [0x1080ba3a080818601f0100053008204000e2021017474101012c004])) (.tip (readKept 794
  1 [0x74080817601f017ce811d36081014001f8174f8e8302046008205f3a040406c01080ba7c741810138006,
  0x4102e9f1d06040f201040be]))) (.tip (readKept 494 1 [])))) (.fork (.fork (.fork (.tip (readKept
  127 1 [0x4040fa010809d3608081e201f810006e008405d1b04040ad00f809d3608081400208174741010230006,
  0x7c05d1b])) (.tip (readKept 729 1
  [0x2069808404e9b04040ce01080ba3a08081820210100051807404e9b040409200f80ba3a6c181019800e,
  0x3608081f001f01747410103a5d018c6c0c204000df00f80ba3608081ba02101746c101035003e02e8e82,
  0xf80ba36080821401f0100082808804e9b0404101010409d]))) (.tip (readKept 411 1 []))) (.fork (.fork
  (.tip (readKept 278 1 [0x8405d1d04040fe010808002cc002])) (.tip (readKept 879 1 []))) (.tip
  (readKept 562 1 [])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 33 1
  [0xfc080004c001])) (.tip (readKept 623 1 [0x21017c741010114001]))) (.fork (.tip (readKept 333 1
  [0x8605d1d360c08118740bf3605f8200041808405d1b040407c00f809d3608080f001f813a6c101013000f,
  0x3608081e0740be3605f0200070007c04e9b04040dc011809d746c18102b5d017c740be3605e030005000,
  0x42c03f0274d8202080007404eba360c081f401f017474d83020793a0308e81846c0c406000f100fc0ba,
  0x1f81746c101])) (.tip (readKept 923 1 [])))) (.fork (.fork (.tip (readKept 191 1 [])) (.tip
  (readKept 779 1 [0x1040be7408080fc020817ce811d3608100dc01f017ce81010150003]))) (.tip (readKept 468
  1 [0x1f817ce81010188001])))) (.fork (.fork (.fork (.tip (readKept 113 2
  [0xf80ba3608081480208100048007c04e9b040408800fc080019c004])) (.tip (readKept 712 1
  [0x1f01747410100e403f020003801080ba360808062020813a6c1010044004]))) (.tip (readKept 394 1 [])))
  (.fork (.fork (.tip (readKept 264 1 [])) (.tip (readKept 854 1
  [0x2101746c10103e803c0274d8202078808404001b801e01746c10102b4004]))) (.tip (readKept 546 1 [])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 67 1 [0x21017ce81010138001])) (.tip (readKept 666 1
  [0x1f817ce811d36081017c020817ce8101013c002]))) (.tip (readKept 365 1
  [0x6000cb010c09d36080818001e813a6c10102f003f02000b6010409d36080813402081746c10101fc00e,
  0x208200820400206022013a6c10103dc04102000f300fc080036804202e8d8202066ba0304e81866c0c4,
  0x820400212021013a6c101042003d0274d82]))) (.fork (.fork (.tip (readKept 224 1
  [0x3f0200077010408001bc002])) (.tip (readKept 811 1
  [0xc2020810006c0082040018c020810005a807e04e9b04040ae00f80ba3608080c401f813a6c10100c8007,
  0x8204001]))) (.tip (readKept 513 1 [])))) (.fork (.fork (.fork (.tip (readKept 158 1
  [0x3e02e8e82020618084040014c01f017474101012c003])) (.tip (readKept 749 1 []))) (.tip (readKept 433
  1 []))) (.fork (.fork (.tip (readKept 300 2
  [0x8204eba360c080d001f01746c10100b404202e8e8202015808205d1b040402901080800058005])) (.tip
  (readKept 899 1
  [0x1100ba7c7418103f804102f9d020207c008405f3a04040ce01080be74080816601f017ce81010248006,
  0x8405f3a0404101]))) (.tip (readKept 577 1 [0x1080be74080805a01f817ce810100a4002]))))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 2 1 [])) (.tip (readKept 586 1
  [0x3f02f9d0202039008205f3a040406401040ba7c6c1810178003]))) (.fork (.tip (readKept 308 1 [])) (.tip
  (readKept 904 1 [0x84040014e02101747410101c0002])))) (.fork (.fork (.tip (readKept 170 1 []))
  (.tip (readKept 754 2
  [0x20670082040019201f01746c10103080410274d820205d008805d1d04040b33a05e1b02f0100019800e,
  0x3608081ea01f013a6c10103a804402e8d8202074808404eba360c081be022013a6c101035004202e8e82,
  0x1f013a6c101042804202e8e8202080ba0310e819c6c0ca06000fe010809d]))) (.tip (readKept 436 1
  [0x4102e8d820203d808404000a4021013a6c1010114003])))) (.fork (.fork (.fork (.tip (readKept 79 1
  [0x1f817c741010028001])) (.tip (readKept 673 1
  [0x7ce810103a804202e9f1b06040df01080be7408081a801f817ce810102e803e02f9d023a6c1020198006,
  0x23017ce811d3608101fc01f01]))) (.tip (readKept 370 1 [0x1040be74080819a020817ce810101fc002])))
  (.fork (.fork (.tip (readKept 234 1 [0x1f817ce81010040001])) (.tip (readKept 821 1
  [0x8204001ee020813a6c101032c002]))) (.tip (readKept 521 2 [0xfc08000a4001]))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 41 1 [])) (.tip (readKept 629 1
  [0x3081000399d017c740b83605d030006f807c05d1b04040dd010809d36080819c01e013a6c10102cc008,
  0xf80ba36080821401f0100082807c04e9b04040f83a0611b]))) (.fork (.tip (readKept 337 1 [])) (.tip
  (readKept 928 1 [0xf80800080001])))) (.fork (.fork (.tip (readKept 196 1 [])) (.tip (readKept 785
  1 []))) (.tip (readKept 480 1 [])))) (.fork (.fork (.fork (.tip (readKept 122 1 [])) (.tip
  (readKept 720 1 [0x8205f3a040410400fc0be7408081ee020817ce810102f0003]))) (.tip (readKept 401 1
  []))) (.fork (.fork (.tip (readKept 267 2
  [0xba021017474101034c03e0274d8202067008205d1b04040ba00f809d36080816601e013a6c1010248010,
  0x8405d1b04040ea00f80ba3a08081d2740c23606102000733a02f0e81786c0b806000df01100ba3608081,
  0x2201746c101042803e020010500f808003fc03e02e8e9b06040fe00fc09d3608081f0020810007600])) (.tip
  (readKept 864 1 []))) (.tip (readKept 549 1
  [0x7e04e9b04040f501040ba3608081d201f813ae8d8302073008205d1b04040843a0611b03081000198006,
  0xe80c13a05f820007f00])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 21 1
  [0x7e05d1d040400e00fc0800024002])) (.tip (readKept 606 1
  [0x207b808205f3a04040d200fc0be7408e9b04080cd01040be7408e9b04080c700f80ba7c741810300007,
  0x3f02e9f1d060410800fc0be7408081f201f8174f8e83]))) (.fork (.tip (readKept 322 1
  [0x1f803f02e8d820203d008405d1d04040723a05f9b02fc10001b803f02e8e9b060405e01040800120007,
  0x82040010a020813a6c101])) (.tip (readKept 915 2
  [0xa2021013a6c101033004402e8d8202061808805d1d040409100f00ba36080811401e01746c101012c006,
  0xfc09d3608081])))) (.fork (.fork (.tip (readKept 180 1 [0x3f02000b2010408001cc002])) (.tip
  (readKept 773 1 [0x1f017ce810103f8001]))) (.tip (readKept 454 1
  [0x746c10101900440274d82020303a02f8e81786c0be060005e010409d3608080ba023017474101015000e,
  0x7c05d1d040407e010809d3608080fa01f013a6c10101e804202e8d8202039007804eba360c080dc02101,
  0x1f010006f007c04001b201f01746c101026c04202e8d820204080])))) (.fork (.fork (.fork (.tip (readKept
  99 1 [0x740bf3605f8200034007c04e9b040402b00f80800088003])) (.tip (readKept 700 1 []))) (.tip
  (readKept 387 1 [0x4202e8d820207f008204001d201f81746c1010198003]))) (.fork (.fork (.tip (readKept
  251 1 [0x7e04e9b04040230104080005c03f0274d82020099b02fc0800038004])) (.tip (readKept 841 1
  [0x2e8d8202061808805d1b040406a00fc080012403e02e8e82020228084040007c01f813a6c10100f0006, 0x3c])))
  (.tip (readKept 538 1 [0x8205d1b0404068010408000f4002]))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 58 1 [])) (.tip (readKept 648 1 [0x42020007d01080ba3608080dc01e013a6c1010178003])))
  (.tip (readKept 358 1 [0x8405f1b040408e00f80be746c181022c002]))) (.fork (.fork (.tip (readKept 217
  1 [])) (.tip (readKept 801 1 [0x21017ce81010338001]))) (.tip (readKept 499 1
  [0x7c05f3a040409c01040be740808100020817ce810101d0003])))) (.fork (.fork (.fork (.tip (readKept 134
  1 [0x308d8184080010e01f013a6c10101e4e81906c0c8040007501080ba3a08080e8021013a6c10101b400f,
  0x9001f013a6c10102f40420274d8202053807805d1d040409c01080ba3a6c181023c03e02e8e82020469d,
  0x3f02000fb00fc0ba3608081e802081746c10103b804202e8d8202072808404001])) (.tip (readKept 737 1 [])))
  (.tip (readKept 421 1 [0x20817c6c1010144001]))) (.fork (.fork (.tip (readKept 291 1 [])) (.tip
  (readKept 885 2
  [0x2071807c04e9b04040bf01040ba3a0808170021017474101025c0440200096010809d746c181022c006,
  0x3c02e8e82]))) (.tip (readKept 569 1 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 12 1 [])) (.tip (readKept 594 1 []))) (.fork (.tip (readKept 315 1
  [0x20817c6c101033403f02f9d1b06040cb00fc0be36080818e01f817c6c1010218004])) (.tip (readKept 908 1
  [0x4040c300f80ba3a080812202101746c101022804202e8d8202035008405d1b040404b01040800124007,
  0x410274d8202068807805d1b])))) (.fork (.fork (.tip (readKept 174 1 [])) (.tip (readKept 762 2
  [0x41020003f01080ba3a080807201f01746c10100c4003]))) (.tip (readKept 448 1
  [0x1ae80bf3a05d9b02f0180021c03c0274d820203cba02f8e81646c0bc060007501080ba3a6c18101c0011,
  0x2053808804e9b04040a100e00ba3a0808138021013a6c101026004202e8e9b060408f00f80ba3a08081,
  0x1040ba3608081dc02201746c101039404202000c801080ba36080818a01f01747410102e403a0274d82,
  0x1f810007d807e05d1b04040f4])))) (.fork (.fork (.fork (.tip (readKept 88 2
  [0x8204ebe360c080d0021017c7410100ac002])) (.tip (readKept 683 1 [0x20817ce810100f0001]))) (.tip
  (readKept 379 1
  [0x2e8e8202057807e05d1b040409a0104080025404102e8e8202043007c05d1d040407f00fc08001a400d,
  0x1100ba3608081ee022817474d8302065808205d1d04040c7010c0ba36080818001f81746c10102f0041,
  0x4102e8d8202084007c05d1b0404104]))) (.fork (.fork (.tip (readKept 242 1 [])) (.tip (readKept 830
  2 [0x4040cf010809d36080817e02081747410102e003f0274d820205b80840400162021017474101025c007,
  0x3c0274d820207b007c05d1d]))) (.tip (readKept 531 1 [0x1080be7408080be020817ce8101015c002])))))
  (.fork (.fork (.fork (.fork (.tip (readKept 50 1 [])) (.tip (readKept 635 2
  [0xc01f01747410103e803e0274d8202079007c04001e00208100076809005d1d04040ad00f0080027c008,
  0x208100083807c04002]))) (.tip (readKept 348 1 []))) (.fork (.fork (.tip (readKept 211 1 []))
  (.tip (readKept 792 1 []))) (.tip (readKept 492 1 [0x1f817ce810103a0001])))) (.fork (.fork (.fork
  (.tip (readKept 126 1 [])) (.tip (readKept 727 1 [0x20817ce810102b8001]))) (.tip (readKept 409 1
  [0x20817c6c101021c001]))) (.fork (.fork (.tip (readKept 276 1 [])) (.tip (readKept 877 1
  [0x20817ce81010178001]))) (.tip (readKept 560 1 [])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 31 1 [0x1040be740808046020817ce8101004c002])) (.tip (readKept 620 2 [0x10408001e4001])))
  (.fork (.tip (readKept 332 1 [])) (.tip (readKept 922 1
  [0x404077010809d3608080de02101747410100800420274d820200f00840400036021013a6c1010068006,
  0x8204e9b])))) (.fork (.fork (.tip (readKept 189 2
  [0x205c008205d1d04040a800f00ba36080812e01f0100049807805d1d040408e01080ba3a6c181022c00b,
  0x7474101040803802e8e820207b008405d1b04040e801100ba3608081c602101746c101033c03e02e8d82, 0x1f01]))
  (.tip (readKept 778 1
  [0xf809d36080819a020813ae8d8302065808204e9b04040c701040ba3a0808178020813a6c1010218006,
  0x3f02000db]))) (.tip (readKept 462 1
  [0xf80ba3a080814801f810002d807e05d1b040404a00fc0800104004])))) (.fork (.fork (.fork (.tip
  (readKept 110 1
  [0x420274d820203b0082040008e01f813a6c10100fc03e02e8e9b060403900f809d746c18100c4005])) (.tip
  (readKept 707 1 []))) (.tip (readKept 392 1
  [0x7e05f3a040410800fc0be7408081ee01f017ce811d36081019601f017ce81010300004]))) (.fork (.fork (.tip
  (readKept 262 1 [])) (.tip (readKept 852 1 [0x20817ce81010080001]))) (.tip (readKept 544 1
  [0x1f817ce81010220001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 65 1
  [0x20817ce810102fc001])) (.tip (readKept 661 1 [0x21017ce81010280001]))) (.tip (readKept 364 1
  [0x7c02081000583a0304e8182080015c02101746c10102ac0410275d1b0604062740609b030410000c800a,
  0x20810007e808205d1b04040eb00fc09d3608081c201e813ae8d830206b807c05d1d360c081]))) (.fork (.fork
  (.tip (readKept 221 1 [0x1f817ce8101022c001])) (.tip (readKept 809 2
  [0x747410102cc03e02e8e8202049008405d1b0404084740611d0330d819c0c000cc01f013a6c1010184014,
  0x206a008405d1b04040d300f00ba3a080819c01f8100064807c05d1b04040c1010809d36080817402101,
  0x4040e900e809d746c181039803c0275d1b06040df011809d3608081ba01f01747410103540380274d82,
  0x8404e9b040410a01080ba3a0808202e80c43a05d1b031818003f803e0274d820207a808405d1b]))) (.tip
  (readKept 512 1
  [0x8205d1d040406f00fc0ba3a6c181018c04102e8e8202028808405d1b040402001080800054005])))) (.fork
  (.fork (.fork (.tip (readKept 157 1 [])) (.tip (readKept 747 1 [0x20817ce81010064001]))) (.tip
  (readKept 431 1 [0x21017c6c1010074001]))) (.fork (.fork (.tip (readKept 299 2
  [0x8805d1d360c0810602201747410101f003c02e8d820203c008405d1b040406c011009d746c1810138012,
  0x360808176e80c43a05e1b032018002b404802e8e9b06040a001100ba3a080813e01f013ae8d830204600,
  0x30810003e803c02e8e9b06040f100fc0ba3a08081da024017474d8302070008405d1d04040d601080ba,
  0x21017474101042c03e02e8e8202083808805d1d0404106740611d])) (.tip (readKept 897 1
  [0x1100be747418103f803f02f8e820207c008405f1d04040d500f80be3a0808166021017c741010248006,
  0x7c05f1d0404101]))) (.tip (readKept 576 2
  [0x7a01f01746c10100b404202e8e8202015808205d1d040402a01080ba360808052020813a6c1010090008,
  0x10c09d746c18101a0042020004d010809d3608080])))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 7 1 [])) (.tip (readKept 590 1 []))) (.fork (.tip (readKept 310 1
  [0x205f007e05d1d04040b200f80ba3a0808156e80be3a05f0200031007e05d1d040404f01040800110007,
  0x3a0308d818408001ae021013ae8d83])) (.tip (readKept 906 1
  [0x40408d011009d746c181021c04c0275d1b060407500f80ba3608080e8e80a83a05a1b02d018001c000e,
  0x746c10102e403402e8e8202053808405d1b040409e01400ba360808138740c2360610200047808805d1b,
  0x21013a6c10103d003f0274d8202077007c04e9b04040c501080ba3a080817a02101])))) (.fork (.fork (.tip
  (readKept 172 1 [])) (.tip (readKept 757 1 []))) (.tip (readKept 445 1
  [0xfc0be740808014020817ce8101000c002])))) (.fork (.fork (.fork (.tip (readKept 82 1
  [0x410274d820202f8082040008001f8174741010064003])) (.tip (readKept 677 1
  [0x8404e9b04040e80104080038803e02e8d820205f807c05d1b04040b400f808000c0005]))) (.tip (readKept 375
  1 [0x7e05f1b040409b00fc0be3608080e4020817c6c1010190003]))) (.fork (.fork (.tip (readKept 239 1
  [0x82040002401f8174741010028002])) (.tip (readKept 826 1 [0x1040be3a08081e401f817c741010230002])))
  (.tip (readKept 526 1 [0x1040800108001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 46 1
  [0x1040be3608081f401f017c6c10102b4002])) (.tip (readKept 632 1 []))) (.fork (.tip (readKept 344 1
  [])) (.tip (readKept 938 1 [0x20817c741010008001])))) (.fork (.fork (.tip (readKept 203 1
  [0x1040800380001])) (.tip (readKept 787 1 []))) (.tip (readKept 485 1
  [0x1080be360808114021017c6c101012c002])))) (.fork (.fork (.fork (.tip (readKept 124 1 [])) (.tip
  (readKept 724 1
  [0x1040ba3608081f801f8100077808405d1b04040cd740619d0304d81840c00196020813a6c10102f0007,
  0x20813a6c10104100410200103]))) (.tip (readKept 403 1
  [0x4040f201100ba3608081e202201747410102b403c02e8d8202050008404e9b040408c010808001f0008,
  0xf8080042c03e02e8e820207d007c04e9b]))) (.fork (.fork (.tip (readKept 274 1 [])) (.tip (readKept
  872 1 [0xf80be7408081d0021017ce81010170002]))) (.tip (readKept 555 1 [0xfc0800290001])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 26 1 [])) (.tip (readKept 613 1
  [0x20817ce810102f0001]))) (.fork (.tip (readKept 328 1
  [0x20817c6c101033404102f9d1b06040cb01040be36080815e01f817c6c10101fc004])) (.tip (readKept 919 1
  [0x21017ce81010244001])))) (.fork (.fork (.tip (readKept 186 1 [])) (.tip (readKept 776 1
  [0x7c04001c601f813a6c101022c002]))) (.tip (readKept 456 2
  [0x7e05d1b04040b800f80ba36080812e01f0100049807c05d1d040408e01080ba3a6c181022c005])))) (.fork
  (.fork (.fork (.tip (readKept 105 1 [0x20817c6c10100d0001])) (.tip (readKept 702 2
  [0x8204e9b040406800fc08000a8002]))) (.tip (readKept 390 1 []))) (.fork (.fork (.tip (readKept 256
  1 [0x8205d1b0404042010409d36080806601f813ae8d8302016008204e9b040402500fc0ba3a6c1810084006,
  0x20810002180])) (.tip (readKept 847 1 []))) (.tip (readKept 541 2
  [0x747410102fc03f02e8e820205b808405d1d04040b40108080029403e020009300f80ba3a6c181022c009,
  0x4202e8e8202081007805d1d04040f600d00ba3608081c602181]))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 61 1 [0x1040ba3a080820402101747410103d803e02e8d8202071807e05d1d04040bf0104080024c005]))
  (.tip (readKept 656 1 [0x1040800118001]))) (.tip (readKept 361 1
  [0x2e8d820207a008804e9b04040a701080ba3a6c181023dd01886c0c4040007501100ba3a6c18101c0005, 0x41])))
  (.fork (.fork (.tip (readKept 219 1 [])) (.tip (readKept 806 1
  [0x1040be7408081c20210174f8d830206b808205f3a04040c600fc0ba7c6c1810188004]))) (.tip (readKept 509 1
  [])))) (.fork (.fork (.fork (.tip (readKept 140 1 [0xfc080015c001])) (.tip (readKept 742 1 [])))
  (.tip (readKept 424 1 []))) (.fork (.fork (.tip (readKept 296 1
  [0x8805f3a360c081fc021017c6c101034c002])) (.tip (readKept 891 1
  [0x7e040018c020813a6c10102b804102000aa01040ba3608080c401f013a6c10100c8005]))) (.tip (readKept 573
  1 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 16 1
  [0x20817ce81010038001])) (.tip (readKept 601 1 []))) (.fork (.tip (readKept 319 1
  [0x2e8d8202078808204001e001e01747410102b404202e8d8202050007e04e9b040408c00f808001f0009,
  0x41020010b01080ba3a08081f4020813a6c10103c803e])) (.tip (readKept 912 1 [0x20817ce810102f4001]))))
  (.fork (.fork (.tip (readKept 176 1
  [0x3608080f402101747410101c8e817e6c0bf040006e00fc0ba3a6c1810178041020004800fc0800020008,
  0x208100042808204e9b040407e00fc0ba])) (.tip (readKept 768 1 []))) (.tip (readKept 451 1
  [0x8805f1d040407700f80be3a08080de01f817c741010168003])))) (.fork (.fork (.fork (.tip (readKept 92
  1 [0x3e02e9f1b060406800f80be74080807a01f817ce81010090003])) (.tip (readKept 693 1
  [0x20817ce810100c8001]))) (.tip (readKept 384 1 [0xfc0be3608081ae020817c6c1010188002]))) (.fork
  (.fork (.tip (readKept 246 1 [0x20817474101008c041020001401040ba3a080802602081746c101002c004]))
  (.tip (readKept 838 1 [0x20817c7410100b8001]))) (.tip (readKept 535 1 []))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 54 1 [])) (.tip (readKept 642 1
  [0x1040be7408081dc021017ce8101039404202f9d023a6c102023c04402f9d023a6c10201c0004]))) (.tip
  (readKept 350 1 [0x1040800334001]))) (.fork (.fork (.tip (readKept 213 2
  [0xfc0be7408081a201f017ce81010330002])) (.tip (readKept 796 1
  [0x27c0410200094010409d746c181020c03e02e8e820203c007e05d1d040406c3a0611b0308100013800a,
  0x7c05d1d04041003a05f9b02fc10003c803f02e8e820205d808404eba360c08140021013a6c101]))) (.tip
  (readKept 495 1
  [0x203b807805d1d040406f00f00ba3a080803c01f017474101006803e02000157405e1b03101000040006,
  0x3e02e8e82])))) (.fork (.fork (.fork (.tip (readKept 131 1
  [0xf00be3608081ec020817c6c10102a0002])) (.tip (readKept 730 2
  [0x2000f001100ba3a080815a01e01746c10102800440274d8202046008804000f801e013a6c101013800b,
  0x7e040020e0210100083007c05d1d04040fa00f809d3608081e402201746c10103c4042]))) (.tip (readKept 413 1
  [0x3e020009f010808001f0002]))) (.fork (.fork (.tip (readKept 284 1 [0x1f817c6c10100e8001])) (.tip
  (readKept 882 1 []))) (.tip (readKept 564 1
  [0x1f8100075807e04e9b04040be010408002c804102000ab01040ba3a08080c401f81746c10100c8006])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readKept 36 1 [0x20817ce81010084001])) (.tip (readKept 625 1
  [0x1f817ce810101e803f02f9d023a6c1020178002]))) (.fork (.tip (readKept 334 1
  [0x7e040016401f8174741010188002])) (.tip (readKept 924 1
  [0x20817474101003403e020000c010809d36080801401f013a6c101000c004])))) (.fork (.fork (.tip (readKept
  193 1 [0x21017ce810103c4001])) (.tip (readKept 781 1 []))) (.tip (readKept 473 1 [])))) (.fork
  (.fork (.fork (.tip (readKept 116 1 [0x3e02e8d8202052008204e9b04040880104080019c003])) (.tip
  (readKept 715 1 []))) (.tip (readKept 396 1
  [0x10409d746c181032c03f0274d8202063808405d1d04040c000fc0ba3a080817801f813a6c101021800a,
  0x20817474101042004102000f901040ba3a08081ee020810006d808204e9b04040cd]))) (.fork (.fork (.tip
  (readKept 265 1 [0x41020003300fc0ba36080805801f8174741010084003])) (.tip (readKept 857 1
  [0x1040be740808170021017ce8101025c002]))) (.tip (readKept 547 1
  [0x2081746c10103dc04102000d000fc0ba3a080819a0208174741010218004]))))) (.fork (.fork (.fork (.fork
  (.tip (readKept 69 1 [])) (.tip (readKept 668 1
  [0x3a6c102041003f02f9d0202079807e05d3e360c0819a020817ce811d360810178020817ce810102d8005,
  0x4102f9d02]))) (.tip (readKept 367 1
  [0x2066ba02f8080032c0410274d8202060007e04e9b04040bc00fc09d36080813401f81746c10101fc00b,
  0x3f020010900fc080040c03f02e8d820207e008204e9b04040f7010808003bc03e02e8d82]))) (.fork (.fork (.tip
  (readKept 229 2 [0xfc08001d0001])) (.tip (readKept 816 1 [0xfc0800300001]))) (.tip (readKept 514 1
  [0x21017474101007403e020001200fc0ba36080801a0210174741010028004])))) (.fork (.fork (.fork (.tip
  (readKept 160 1
  [0x40406a01080ba3a08080b20240100028008405d1d040404b00e009d36080808a021013a6c10100b800d,
  0x2e8e8202061807c040014c01f010004c808804e9b040409100f8080020803e02e8d820203d807805d1d,
  0x1100800390048])) (.tip (readKept 751 1 []))) (.tip (readKept 434 1 []))) (.fork (.fork (.tip
  (readKept 303 2 [0x4202000a200f808001d8041020003f01100ba360808062020813a6c1010044005])) (.tip
  (readKept 901 1 [0x1f817ce810103c8001]))) (.tip (readKept 579 1
  [0x7c05f3a04040a201080ba7c7418100e403f02f9d023a6c1020044003]))))))))))

/-- The pivots of step 31. -/
noncomputable def step31Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 475 477 1 4 [] [0x3e03100800770001])) (.tip (readPivot 842 844 1 (-4) []
  [0x3e02f00800d2c001]))) (.tip (readPivot 497 500 1 4 [0x10408001d0001]
  [0x7004eba360c084dae80d03a0641b02e01800398002]))) (.fork (.tip (readPivot 85 87 1 (-4) []
  [0x3e02f00800158001])) (.tip (readPivot 771 818 1 (-4) [] [0xe80c43a0621b03101800cc4001]))))
  (.fork (.fork (.tip (readPivot 850 853 1 4 [] [0xf00ba3a080874602201746c10103b4002])) (.tip
  (readPivot 152 662 1 2 [] []))) (.fork (.tip (readPivot 119 121 1 (-4) [] [0x3e02f008001e0001]))
  (.tip (readPivot 201 205 1 4 [] [0x7405e1d02f0d81780c0019801f01746c10100fc002]))))) (.fork (.fork
  (.fork (.tip (readPivot 507 235 1 (-4) [] [])) (.tip (readPivot 111 115 1 (-8)
  [0x7c04e9b040408800fc080019c002]
  [0x740541b032011d3608085fce80c43a06202001441d02e0d817008000eae80c83a0641b032018001c8004]))) (.fork
  (.tip (readPivot 71 73 1 4 [] [0x3e03100800120001])) (.tip (readPivot 550 552 1 (-4) []
  [0x3e02f0080089c001])))) (.fork (.fork (.tip (readPivot 676 679 1 2 [] [0x3a03080800a98001]))
  (.tip (readPivot 644 646 1 4 [] [0x3e03100800a14001]))) (.fork (.tip (readPivot 227 926 1 (-4) []
  [])) (.tip (readPivot 318 321 1 4 [0xfc08001f0001] [0x6c0c402001403a0611b02f810000fc002]))))))
  (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 49 178 1 (-4) [] [0x1d02f008002c4001])) (.tip
  (readPivot 892 393 1 (-4) [0x20810007b808404e9b04040cb01080800300003]
  [0x1100ba36080844e01e017474101063403c0275d1b060415600f00ba36080824c022013a6c1010254007,
  0xe80b83a05c020019b009004e9b04042d5]))) (.tip (readPivot 713 545 1 4 []
  [0x3a0320e817008005fc022013a6c10101d4002]))) (.fork (.tip (readPivot 663 665 1 (-4) []
  [0x3e02f00800a60001])) (.tip (readPivot 286 288 1 (-4) [] [0x3e02f0080047c001])))) (.fork (.fork
  (.tip (readPivot 525 40 1 (-4) [] [0x1b02f0080009c001])) (.tip (readPivot 129 132 1 (-4) []
  [0xe00ba3a08083d002201747410102fc002]))) (.fork (.tip (readPivot 141 91 1 (-4) []
  [0x7004e9b04042bf01200ba3a080841402201746c1010184003])) (.tip (readPivot 875 493 1 4 []
  [0xf809d36080854c02201746c10107c5d01706c0b804000e301100ba36080817e01f013a6c101028c005]))))) (.fork
  (.fork (.fork (.tip (readPivot 738 741 1 (-8) [] [0x1d02e00800b90001])) (.tip (readPivot 831 834 1
  4 [] [0x7405c1d02e01000e54e81906c0c8040026d00e00ba3a6c1810398003]))) (.fork (.tip (readPivot 428
  430 1 (-4) [] [0x3e02f008006b4001])) (.tip (readPivot 597 589 1 4
  [0x3f0274d82020570082040015401f81746c1010188003]
  [0x886c0c404002ce00f009d36080850a0220174741010971d01886c0c404001d700f009d746c1810248005,
  0xe81])))) (.fork (.fork (.tip (readPivot 752 714 1 (-4) [0xf80ba36080806201f813a6c1010044002]
  [0x3a02f0e81786c0bc06002c900e009d746c18101b0002])) (.tip (readPivot 855 858 1 (-4)
  [0x108080025c001] [0x1400ba3a08086eef80c8740641d0320d819010006b801e01746c10102fc003]))) (.fork
  (.tip (readPivot 395 876 1 (-2) [0x1f8174741010138001] [0x1d03080800dac001])) (.tip (readPivot 789
  791 1 4 [] [0x3e03100800c58001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot
  13 20 1 (-4) [] [0x1d02f0080004c001])) (.tip (readPivot 718 721 1 4 [0x3f02000f7010408002f0002]
  [0x886c0c40400331011009d3608085aa01e013ae8d83020af807804eba360c082ac01e013a6c1010254005,
  0x1d01]))) (.tip (readPivot 551 554 1 (-2) [] []))) (.fork (.tip (readPivot 307 312 1 (-4) []
  [0x3a02f008004dc001])) (.tip (readPivot 311 314 1 4 [0x1040ba36080818002081746c10102f0002]
  [0x60437f3a0621b035013a360808662e80bc3605e02000be3a02f0d8178080024c022017474101042c005,
  0x3c0275d1b])))) (.fork (.fork (.tip (readPivot 260 93 1 4 [] [0x1c013a6c10104b4001])) (.tip
  (readPivot 108 557 1 4 [] [0x740621d0310d81880c0045801f01746c10101d4002]))) (.fork (.tip
  (readPivot 463 587 1 4 [0x2081746c1010178001] [0x8804eba360c085d201e0174741010a60002])) (.tip
  (readPivot 425 427 1 4 [] [0x3e031008006a8001]))))) (.fork (.fork (.fork (.tip (readPivot 245 248
  1 4 [0x2081746c101002c001] [0x6c0bc02000f73606201746c1010058002])) (.tip (readPivot 793 798 1 4
  [0x7e0800118020813ae8d8302041808404e9b040407c00f80ba3a08080f0e80c23a0621b03081800138005,
  0x3a02fce81]
  [0x1d02e00ba3a08086e4740b43605e0274741010dadd0188040063ae80c43605e023a6c10100fc004]))) (.fork
  (.tip (readPivot 743 746 1 4 [] [0x1d03100800ba4001])) (.tip (readPivot 723 202 1 (-2)
  [0x1f813a6c1010198001] [0x7c05d1d360c0822ee80be3a05f1b02f81800324002])))) (.fork (.fork (.tip
  (readPivot 103 106 1 (-4) [] [0x22013a6c1010b90001])) (.tip (readPivot 414 417 1 (-4) []
  [0x7c05d1b04042a601100ba3a08083e202201747410102fc003]))) (.fork (.tip (readPivot 474 231 1 (-8) []
  [0x1b02e00800398001])) (.tip (readPivot 685 687 1 (-4) [] [0x3e02f00800ab8001])))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 935 937 1 4 [] [0x3e03100800ea0001])) (.tip (readPivot 790 827 1
  (-4) [] [0x220174741010dc8001]))) (.fork (.tip (readPivot 881 883 1 (-4) [] [0x3e02f00800dc8001]))
  (.tip (readPivot 688 690 1 4 [] [0x3e03100800ac4001])))) (.fork (.fork (.tip (readPivot 22 25 1
  (-4) [] [0x1e017474101009c001])) (.tip (readPivot 759 761 1 4 [] [0x3e03100800be0001]))) (.fork
  (.tip (readPivot 869 871 1 (-4) [] [0x3e02f00800d98001])) (.tip (readPivot 269 271 1 4 []
  [0x3e03100800438001]))))) (.fork (.fork (.fork (.tip (readPivot 292 520 1 4 []
  [0x1b0310080081c001])) (.tip (readPivot 501 503 1 (-4) [] [0x3e02f008007d8001]))) (.fork (.tip
  (readPivot 870 873 1 (-2) [] [])) (.tip (readPivot 758 856 1 2 [] [0x3a03080800d5c001])))) (.fork
  (.fork (.tip (readPivot 681 684 1 (-4) [] [])) (.tip (readPivot 471 614 1 4 [] []))) (.fork (.tip
  (readPivot 187 64 1 (-2) [] [0x1d02f808000fc001])) (.tip (readPivot 341 343 1 (-4) []
  [0x3e02f00800558001])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 936
  939 1 4 [] [])) (.tip (readPivot 406 408 1 4 [] [0x3e0310080065c001]))) (.tip (readPivot 418 420 1
  4 [] [0x3e0310080068c001]))) (.fork (.tip (readPivot 252 528 1 (-4) []
  [0x3a06201001079b02f0080009c002])) (.tip (readPivot 42 45 1 (-2) [] [0x3a02f808000b0001]))))
  (.fork (.fork (.tip (readPivot 530 101 1 2 [] [0x1b03080800190001])) (.tip (readPivot 710 580 2
  (-4) [0xf80ba3a0808072020813a6c1010044002]
  [0x3605c020017d9d02f0d81880800592e80b83605c0200098007804e9b040406f00e009d746c18101b0005,
  0xe80b8]))) (.fork (.tip (readPivot 466 469 1 4 [] [])) (.tip (readPivot 162 164 1 4 []
  [0x3e0310080028c001]))))) (.fork (.fork (.fork (.tip (readPivot 510 241 1 (-4)
  [0x1f8174741010028001] [0x1d031008003c0001])) (.tip (readPivot 281 283 1 4 []
  [0x3e03100800468001]))) (.fork (.tip (readPivot 437 439 1 4 [] [0x3e031008006d8001])) (.tip
  (readPivot 604 607 1 4 [0x410275d1b06040cb00fc0ba3a080817801f813a6c1010218003]
  [0x40433101100ba3a6c181089dd01886c0cc0474d82020af808804e9b040410b011009d746c181026c005,
  0x1d02f0d817809d1d])))) (.fork (.fork (.tip (readPivot 120 694 1 (-4) [] [0x22013a6c1010c0c001]))
  (.tip (readPivot 53 336 1 4 [0x208174741010188001] [0x740c4020014f740621d03101000248002]))) (.fork
  (.tip (readPivot 465 467 1 (-4) [] [0x3e02f00800748001])) (.tip (readPivot 279 902 1 (-4) []
  [0x3c0274d82020a0009004eba360c08198021013a6c10100fc003])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readPivot 77 80 1 4 [] [])) (.tip (readPivot 149 340 1 2 [0x1040800374001]
  [0xf80ba3a6c181045df0188e80c43a0621b031020002600440275d1b060408800f809d746c18100b0006,
  0x21017474d830218b007c05d1b0404276]))) (.tip (readPivot 483 486 1 (-2) [0x104080012c001]
  [0x1f0174741010a7c001]))) (.fork (.tip (readPivot 304 593 1 2 [] [])) (.tip (readPivot 797 800 2
  (-8) [0x8404e9b04040bf010409d36080816e021013a6c10102d003e02000b1010809d746c181022c005]
  [0x74741010d70e81406c0b0040033f00f009d746c1810a9805002e8e9b06041e801100ba3a6c18102fc007,
  0x1d01906c0b8040038e740781d0340d81400c006ee740b03605802])))) (.fork (.fork (.tip (readPivot 84 704
  1 8 [] [0x3a03200800afc001])) (.tip (readPivot 595 893 1 (-4)
  [0x1040ba3608080c401f013a6c10100c8002]
  [0x7405e01001be1d02e0d81700800606e80b83605c023a6c1010a44003]))) (.fork (.tip (readPivot 230 233 1
  (-4) [] [0x2201747410106d8001])) (.tip (readPivot 698 674 2 4
  [0xf80ba3608081be01f010006a00820400174021013a6c1010198004]
  [0x1200ba3a6c181045dd0188740d03606a0300064be0310e81706c0bc06000c6014009d746c1810220006,
  0x440274d82021b1808804e9b04042f8]))))) (.fork (.fork (.fork (.tip (readPivot 72 75 1 (-4) []
  [0x1e01747410103b4001])) (.tip (readPivot 814 568 1 4 [] []))) (.fork (.tip (readPivot 671 452 1
  (-4) [] [0x3c02e8e9b0604268740641d032010006b4002])) (.tip (readPivot 697 699 1 (-4) []
  [0x3e02f00800ae8001])))) (.fork (.fork (.tip (readPivot 177 285 1 4 [] [])) (.tip (readPivot 197
  199 1 4 [] [0x3e03100800318001]))) (.fork (.tip (readPivot 114 626 1 (-4) [0x20813a6c1010178001]
  [0x11009d360808648022017474d8302174807804eba360c083a4e80c43a05c1b02f018001e0004])) (.tip
  (readPivot 44 47 1 4 [0xf808002b4001]
  [0x4402e8e82020a0007005d1d360c0819801f01747410100fc003]))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 931 934 1 (-4) [] [])) (.tip (readPivot 355 357 1 (-4) []
  [0x3e02f00800590001]))) (.tip (readPivot 146 57 1 4 [] []))) (.fork (.tip (readPivot 654 658 1
  (-4) [] [0x12009d360808606e80c43a0621b03101800a44002])) (.tip (readPivot 470 472 1 4 []
  [0x3e0310080075c001])))) (.fork (.fork (.tip (readPivot 708 805 1 4 [] [0x3a03100800c90001]))
  (.tip (readPivot 223 225 1 4 [] [0x3e03100800380001]))) (.fork (.tip (readPivot 817 820 1 (-2) []
  [])) (.tip (readPivot 342 347 1 (-2) [] [0x8404e9b040411700f00ba36080813001f01747410100b0003])))))
  (.fork (.fork (.fork (.tip (readPivot 574 302 1 (-4) [] [0x3a02f008004b4001])) (.tip (readPivot
  886 888 1 4 [] [0x3e03100800ddc001]))) (.fork (.tip (readPivot 95 649 1 (-4)
  [0x21013a6c1010128001] [0xe80bc3a05e1b02f01800a20001])) (.tip (readPivot 270 273 1 4
  [0x4202e8d8202050008204e9b040408c01040ba36080810601f013a6c1010138004]
  [0x4402e8e9b060437201200ba3a6c1810d9803c0274d820218e9b02e008000fc004])))) (.fork (.fork (.tip
  (readPivot 259 261 1 (-4) [] [0x3e02f00800410001])) (.tip (readPivot 154 156 1 (-4) []
  [0x3e02f0080026c001]))) (.fork (.tip (readPivot 301 305 2 (-8)
  [0x3f020003f00f80ba3a080807201e01746c10100c4003]
  [0x740581b02c01000bedd0178740bc04002c93a0640100098008804e9b040406f00a009d746c18101b0005])) (.tip
  (readPivot 206 208 1 4 [] [0x3e0310080033c001])))))) (.fork (.fork (.fork (.fork (.tip (readPivot
  19 17 1 4 [] [0x220174741010058001])) (.tip (readPivot 356 359 1 (-2) [0x1f81746c101022c001] [])))
  (.fork (.tip (readPivot 282 68 1 2 [] [])) (.tip (readPivot 611 802 1 (-2) [] [])))) (.fork (.fork
  (.tip (readPivot 836 839 1 (-4) [] [])) (.tip (readPivot 651 728 1 (-4) []
  [0x1e013a6c1010df00480274d82021673a02f0d8178080052201e01746c10102e0004]))) (.fork (.tip (readPivot
  556 559 1 4 [] [0x11009d3608085d202201746c10101e0002])) (.tip (readPivot 163 643 1 4
  [0x4202000e5010809d36080811e022013a6c10101c0003]
  [0xec01c013ae8d83020e5007005d1b040411f014009d746c1810399f0170e80b83a05c1b02e02000298008,
  0x28017474d83021ca805005d1d360c08688010017474d8302136809004eba360c083]))))) (.fork (.fork (.fork
  (.tip (readPivot 438 441 1 4 [0x1040800068001] [0x1e01747410103b4001])) (.tip (readPivot 481 484 1
  8 [0x1080800270001] [0xf80b87406402000fb3a0320080078c002]))) (.fork (.tip (readPivot 766 878 1 4
  [] [0x1e013a6c1010a38001])) (.tip (readPivot 810 812 1 (-4) [] [0x3e02f00800cac001])))) (.fork
  (.fork (.tip (readPivot 849 851 1 4 [] [0x3e03100800d48001])) (.tip (readPivot 745 784 1 4 []
  [0x7805d1d04042ce011009d36080829e022013a6c1010248003]))) (.fork (.tip (readPivot 740 780 1 4
  [0x8204e9b040406e00f80800150002] [0x4402e8e8202192008804e9b0404298011009d746c18101e0003])) (.tip
  (readPivot 822 774 1 2 []
  [0x4202e8e820208b808804e9b04040c901100ba36080811001f01746c10100b0004]))))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 1 6 1 4 [] [0x1d03100800014001])) (.tip
  (readPivot 397 900 2 (-4) [0x2201747410103f804102000f80108080033804202000b300f80800248005]
  [0x746c18103240480275d1b06040c6016009d746c181026005802e8e9b060408800f00ba3a6c18100b000a,
  0xc580480275d1b06042dd011009d3608084f6f80b83a064020008d3a0310e81706c0bc0600117013009d,
  0x1f0188e80bc3a0621b0310200]))) (.tip (readPivot 591 374 1 4 [0x7e04000e402081746c1010178002]
  [0x1e017474d83021473e0311d017808003a4e80c4020017501200ba3a6c18101e0004]))) (.fork (.tip (readPivot
  582 464 1 4 [] [0x3a0310080073c001])) (.tip (readPivot 380 383 1 (-2) []
  [0x8405d1d04042da00e009d746c18104680440275d1b060411700f80ba3a6c1810318004])))) (.fork (.fork (.tip
  (readPivot 34 37 1 (-4) [] [])) (.tip (readPivot 887 890 1 2 [0x1f81747410101c0001]
  [0x7405e1d02f01000e5404802e8e9b06041f601100ba3a6c181078c003]))) (.fork (.tip (readPivot 155 660 1
  (-2) [] [])) (.tip (readPivot 804 807 1 (-4) [0x4202e8d820206b8082040018c01f81746c1010188003]
  [0x7c0623a02f0e81886c0c408001d700e009d746c181053c0440275d1b06040b800f009d746c1810248009,
  0x1973a02e0d81700800606e80c43a0621b03201800b39d01706c0b80474d8202148808804e9b0404285,
  0xe80c43606202]))))) (.fork (.fork (.fork (.tip (readPivot 97 600 1 (-4) [] [])) (.tip (readPivot
  917 920 1 (-2) [] [0x21013a6c1010a7c001]))) (.fork (.tip (readPivot 419 422 1 4 []
  [0x480274d82021d1808805d1d360c084d001c01747410103b4003])) (.tip (readPivot 686 214 1 8
  [0x1080800330001]
  [0x1f0190e80c83a0641b03202000ac404802e8d820214f809004eba360c083f601c01746c1010380004])))) (.fork
  (.fork (.tip (readPivot 522 543 1 (-4) [] [0x2201747410101b0001])) (.tip (readPivot 570 832 1 (-4)
  [0xfc09d746c181022c001] [0x3a02f00800cfc001]))) (.fork (.tip (readPivot 412 672 1 4 []
  [0x3a03100800a7c001])) (.tip (readPivot 733 194 1 2 []
  [0x1f013a6c1010dc803f0274d82021abba02f8e817c080019801f01746c10100fc004])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 15 23 1 (-4) [] [0x3a02f00800058001])) (.tip (readPivot 628 369 1
  (-4) [0x2066ba0308080032c03f0274d8202060008204e9b04040bc010409d36080813402081746c10101fc00a,
  0x104080040c04102e8d820207e007e04e9b04040f700f808003bc04202e8d82]
  [0x2e8d82020afbe02f0d818809d1b0404156011009d746c1810499f0190e80b83a05c1b02e02000254008,
  0x32011d36080866ce80b83605c023a6c1010cc404402e8e9b06042637405e1d02f0d81780c002e06c0b8,
  0x740641b]))) (.tip (readPivot 51 605 1 4 [0x7e05d1d360c080c401f813a6c10100e8002]
  [0x3a062010012e008805d1d360c0826ee80c436062023a6c10102e0003]))) (.fork (.tip (readPivot 927 929 1
  4 [] [0x3e03100800e80001])) (.tip (readPivot 866 868 1 4 [] [0x3e03100800d8c001])))) (.fork (.fork
  (.tip (readPivot 27 523 1 8 [] [0x1b03200800828001])) (.tip (readPivot 825 911 2 (-8)
  [0x3f0274d8202054008804e9b040408e00e009d746c181022c003]
  [0x1c71d0280d814008006ee740a0360500274741010d7004802e8e9b06041e801300ba3a6c18102fc005,
  0x740b03605c02]))) (.fork (.tip (readPivot 182 295 1 (-4) [] [0x3a02f00800498001])) (.tip
  (readPivot 135 137 1 4 [] [0x3e03100800220001]))))) (.fork (.fork (.fork (.tip (readPivot 516 748
  1 4 [] [])) (.tip (readPivot 287 450 1 4
  [0x1f013a6c1010244041020008200f80ba3a08080d401f8174741010164004]
  [0x9005d1d360c086a4740bc3605e020014fba02c0e81706c0c806001b67c0621b0310100068c004]))) (.fork (.tip
  (readPivot 458 461 1 (-4) [] [])) (.tip (readPivot 596 598 1 (-4) [] [0x3e02f00800954001]))))
  (.fork (.fork (.tip (readPivot 703 706 1 2 [] [0x1080ba3a0808592022013a6c10101b0002])) (.tip
  (readPivot 488 491 1 4 [0x7e04000e802101746c10101c0002]
  [0x746c18109b5d01a8740c404001f67406801000f1ba02f0e81886c0b806001ca3a05c1b03201000398006,
  0x340275d1b060434400e009d]))) (.fork (.tip (readPivot 70 622 1 8 [] [0x3a032008009b4001])) (.tip
  (readPivot 389 398 1 4
  [0x10409d36080819a01f813ae8d8302065807e04e9b04040c700fc0ba3a080817801f813a6c1010218006,
  0x4102000db]
  [0x2f0200098c03c02e8e9b06042273a06201000c6ba0310d819808e9b040415f012009d746c1810254006,
  0x740c4360620274741010cc5f0178e80bc3a05e1b]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 243 30 1 (-4) [] [0x1d02f00800074001])) (.tip (readPivot 338 631 1 2
  [0x3608081f0740bf3605f82000733a0304e81886c0c306000df00fc09d36080819c021013a6c10102cc005, 0x10409d]
  [0x474d820208b9d02f0d817809d1b04040983a0561b02d013a3a0808110740cc3606402747410100b0007,
  0x7c0623a02f0d81700ce9b04043163a05e1b02f013a3608085bae80c23a0611b030818009d9d018c6c0c6]))) (.tip
  (readPivot 609 324 1 4
  [0x1f803f02e8d820203d008405d1d04040723a05f9b02fc10001b803f02e8e9b060405e01040800120006,
  0x20813a6c101]
  [0x8002987c05c1d0350d81980dd1d04041d2740621d0310d81880c00286740c43605e02746c10101e0005,
  0x3a02d0d816808e9b04042e97c05e3a0310e81886c0c4]))) (.fork (.tip (readPivot 621 624 1 (-2) []
  [0x1e0174741010d48001])) (.tip (readPivot 680 682 1 (-4) [] [0x3e02f00800aa4001])))) (.fork (.fork
  (.tip (readPivot 247 572 1 4 [] [])) (.tip (readPivot 487 489 1 4 [] [0x3e031008007a0001])))
  (.fork (.tip (readPivot 765 767 1 4 [] [0x3e03100800bf8001])) (.tip (readPivot 165 167 1 (-4) []
  [0x3e02f00800298001]))))) (.fork (.fork (.fork (.tip (readPivot 236 238 1 (-4) []
  [0x3e02f008003b4001])) (.tip (readPivot 378 381 1 4 [0x7e05d1d040407f00fc08001a4002]
  [0x6c0c4020017c3a05e1b02f01000498002]))) (.fork (.tip (readPivot 782 896 1 (-4) []
  [0x3a02f00800dfc001])) (.tip (readPivot 895 898 1 (-2) [0x1040800338001]
  [0x216d1d0310d81880800234e80b83a05d1b0308180045c0360275d1b06040c9011009d746c1810318006,
  0x1f0174741010be003e0274d82])))) (.fork (.fork (.tip (readPivot 615 617 1 (-4) []
  [0x3e02f008009a0001])) (.tip (readPivot 813 815 1 4 [] [0x3e03100800cb8001]))) (.fork (.tip
  (readPivot 207 210 1 4 [] [0x1e013a6c1010e54001])) (.tip (readPivot 732 734 1 4 []
  [0x3e03100800b74001])))))) (.fork (.fork (.fork (.fork (.tip (readPivot 616 619 1 (-4) []
  [0x1c0174741010ea0001])) (.tip (readPivot 457 459 1 (-4) [] [0x3e02f00800728001]))) (.fork (.tip
  (readPivot 709 711 1 4 [] [0x3e03100800b18001])) (.tip (readPivot 55 352 1 4 []
  [0x1d0310080057c001])))) (.fork (.fork (.tip (readPivot 519 578 2 (-4) [0xfc08000a4001]
  [0xe00ba36080825a01e0174741010190002])) (.tip (readPivot 136 139 1 2 [] []))) (.fork (.tip
  (readPivot 829 918 1 8 [] [0x1d03200800e54001])) (.tip (readPivot 637 639 1 (-4) []
  [0x3e02f008009f8001]))))) (.fork (.fork (.fork (.tip (readPivot 429 432 1 (-2) []
  [0xf009d36080875002201747410103c0002])) (.tip (readPivot 716 719 1 (-4) [] [0x3a02f00800b38001])))
  (.fork (.tip (readPivot 602 655 1 8 [] [0x3a03200800a38001])) (.tip (readPivot 151 153 1 4 []
  [0x3e03100800260001])))) (.fork (.fork (.tip (readPivot 96 98 1 4 [] [0x3e03100800184001])) (.tip
  (readPivot 910 913 1 4 []
  [0x2a010009b403402e8e9b06041f600c00ba3a6c181078c03c02e8e9b06041ca01400ba3a6c1810398007,
  0xe80c83a0681b02e01800e54e81886c0c404003443a0541b]))) (.fork (.tip (readPivot 650 652 1 (-4) []
  [0x3e02f00800a2c001])) (.tip (readPivot 363 366 1 (-4)
  [0x7c02081000583a0304e8182080015c02101746c10102ac0410275d1b0604062740609b030410000c8009,
  0x8205d1b04040eb00fc09d3608081c201e813ae8d830206b807c05d1d360c081]
  [0x60016d3a0641b032013a36080828c740b83605c02746c10102e1f0190740bc3605a03746c101024800b,
  0x3a6c14c01302000a45f0188e80bc3a05e1b02f02000a15d01986c0c40474d82020ebba02f0e81786c0bc,
  0x40437c7405a1b02d011d36080865ce80d036068023a6c1010c0dd019004e9b04042ce747414c746c14c,
  0x3a02f0d817808e9b])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 443
  446 1 (-4) [] [])) (.tip (readPivot 563 726 1 4
  [0x1040ba3608081f8020813a6c10103dc03f02000ef01080ba36080819ae80c33a0609b0308180032c005]
  [0x2198ba03100800b54e81986c0cc04e8d82020afbe02f0d818809d1b04041567c0623a02f01000254006,
  0xe80cc36066023a6c1010cd9d01506c0a80474d82]))) (.tip (readPivot 198 216 1 4 [] []))) (.fork (.tip
  (readPivot 255 258 1 (-4)
  [0x8205d1b0404042010409d36080806601f813ae8d8302016008204e9b040402500fc0ba3a6c1810084005, 0x0]
  [0x1f0188e80c436062033a6c1010810e81780400202740c83606202746c101009c003])) (.tip (readPivot 506 508
  1 4 [] [0x3e031008007ec001])))) (.fork (.fork (.tip (readPivot 29 32 1 4 [0x104080004c001]
  [0x1e013a6c10103f003c02e8e820207b9b03100800088003])) (.tip (readPivot 331 731 1 (-2)
  [0x1f813a6c1010248001] [0x1d017c04005b4f80bc74062023a6c1010468002]))) (.fork (.tip (readPivot 689
  692 1 4 [] [0x11009d3608084d001c01746c10106b4002])) (.tip (readPivot 226 228 1 4 []
  [0x3e0310080038c001]))))) (.fork (.fork (.fork (.tip (readPivot 263 35 1 (-4) []
  [0x1d02f00800088001])) (.tip (readPivot 190 192 1 4 [] [0x3e031008002fc001]))) (.fork (.tip
  (readPivot 100 104 1 8 [0x440274d820201c807c05d1d0404031010408000bc003]
  [0x7474d830217d809005d1d360c0859201e01746c10101bdd0170740c83606803000361d0320080019c005, 0x1c01]))
  (.tip (readPivot 294 297 1 (-2) []
  [0x1e013ae8d830208b808805d1d360c0818ce80c23a0611b031018000b0003])))) (.fork (.fork (.tip
  (readPivot 515 517 1 4 [] [0x3e03100800810001])) (.tip (readPivot 756 280 1 (-2) []
  [0x1d02f8080045c001]))) (.fork (.tip (readPivot 183 185 1 4 [] [0x3e031008002e0001])) (.tip
  (readPivot 645 669 1 (-4) [0x2081746c1010334e81826c0c104000cb00fc08002d8003]
  [0x474d8202198807805d1d360c084c6740c802e8d82020af808805d1b040410b7c0621d0310100026c005,
  0x1d01886c0b4])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 10 290 1 4 []
  [0x1b03100800058001])) (.tip (readPivot 345 405 1 (-2)
  [0x4040f200f80ba3608081e201f01747410102b404202e8d8202050007e04e9b040408c00fc08001f0007,
  0x4102e8e820207d008204e9b]
  [0x3605e02000ca3a0310e81786c0b806001403a0621b031013a360808198e80c23a0611b031018000fc004,
  0xe80c2]))) (.tip (readPivot 204 222 1 4 [] []))) (.fork (.tip (readPivot 502 505 1 (-4) [] []))
  (.tip (readPivot 657 696 1 (-4) [] [0x1c013a6c1010cc4001])))) (.fork (.fork (.tip (readPivot 86 89
  1 (-4) [] [0x3a02f0e8188080057e01f013a6c1010190002])) (.tip (readPivot 145 147 1 4 []
  [0x3e03100800248001]))) (.fork (.tip (readPivot 59 268 1 4 [] [0x1d0310080042c001])) (.tip
  (readPivot 561 566 1 4 [0x8204e9b04040be00fc08002c803f02000ab00fc0ba3a08080c402081746c10100c8005]
  [0x3a0621b031013a360808522e80c43a0621b031018008d5d01886c0c4040014f7c05e1b03101000248006,
  0x1100ba3a6c1810c0c03c02e8e9b06042ce]))))) (.fork (.fork (.fork (.tip (readPivot 930 932 1 (-4) []
  [0x3e02f00800e8c001])) (.tip (readPivot 584 376 1 (-4) [0x41020007200fc0800190002]
  [0xba404402e8e820214c3e02f1d0198740cc3606204000e91d02f0d818808002ea022017474101050c005,
  0xd009d746c181]))) (.fork (.tip (readPivot 583 585 1 4 [] [0x3e03100800920001])) (.tip (readPivot
  610 612 1 (-4) [] [0x3e02f0080098c001])))) (.fork (.fork (.tip (readPivot 476 479 1 4 [] []))
  (.tip (readPivot 867 795 1 4 [0x1f013a6c101028003f02e8e8202046008204000d80210174741010138004]
  [0xd6f80bc7405e1d02f0d817810006cc0220174741010c740440275d1b060419e011009d746c18100fc006,
  0xe80bc3a05e02001b93a02f0e817808006]))) (.fork (.tip (readPivot 166 169 1 (-4) []
  [0x7804e9b04043a001200ba36080836c02401746c1010120003])) (.tip (readPivot 159 161 1 (-4) []
  [0x3e02f00800280001]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 3 11 1 4 []
  [0x3a03100800028001])) (.tip (readPivot 128 130 1 (-4) [] [0x3e02f00800204001]))) (.tip (readPivot
  407 410 1 4 [] [0x24013a6c1010e54001]))) (.fork (.tip (readPivot 534 112 1 4
  [0x10809d746c18100c4001] [0xe80c836064023a6c1010bedd018804000de740c83606402746c10101b0003])) (.tip
  (readPivot 565 316 1 (-4) [0x1040800218001] [0x1100ba3a6c1810cc4001])))) (.fork (.fork (.tip
  (readPivot 769 772 1 (-4) [] [0x3a02f00800c0c001])) (.tip (readPivot 835 837 1 (-4) []
  [0x3e02f00800d10001]))) (.fork (.tip (readPivot 736 118 1 (-4) [] [0x3a02f008001d4001])) (.tip
  (readPivot 325 327 1 4 [] [0x3e03100800518001]))))) (.fork (.fork (.fork (.tip (readPivot 8 253 1
  4 [0x1b02fc0800038001] [0x3a031008003f0d818804e9b04040223605e0174741010058003])) (.tip (readPivot
  859 861 1 4 [] [0x3e03100800d70001]))) (.fork (.tip (readPivot 39 142 1 (-4) []
  [0x3c02e8d820210d1d03100800234002])) (.tip (readPivot 373 385 1 4 [0xfc0800188001]
  [0x1100ba36080859c01e017474d8302148808805d1b04041d700f00ba3a080829e01e0174741010248006,
  0x7805d1b0404303])))) (.fork (.fork (.tip (readPivot 536 539 1 4 [0x20813a6c1010064001]
  [0xe80c43a0621b03101800868001])) (.tip (readPivot 638 641 1 (-4) []
  [0x1c018013a6c1010ddc0380274d820219f809005d1d04041f101200ba3a08083d002201747410102fc006,
  0xe009d3608087]))) (.fork (.tip (readPivot 76 78 1 (-4) [] [0x3e02f00800134001])) (.tip (readPivot
  880 823 1 4 [0x20813a6c101032c001]
  [0xe80c43a0621b03101800cd8e81706c0b80400331011009d746c181057c003])))))) (.fork (.fork (.fork
  (.fork (.tip (readPivot 5 250 1 4 [] [0x22013a6c1010074d8188040002601e0174741010028003])) (.tip
  (readPivot 860 863 1 2 [0x10408001c0001] [0x240174741010e54001]))) (.fork (.tip (readPivot 664 667
  1 (-4) [] [])) (.tip (readPivot 843 846 2 (-4) [0x1f810005c007c040012e01f013a6c101022c003]
  [0x3e02e1d0170740b83605c04001ae007005d1d040433f00e00ba3608083e201e01746c10102fc004])))) (.fork
  (.fork (.tip (readPivot 144 109 1 (-8) [] [0x1b02e008001b0001])) (.tip (readPivot 326 329 1 4
  [0xfc08001fc001] [0x11009d3608086fe02201747410105f0002]))) (.fork (.tip (readPivot 442 444 1 (-4)
  [] [0x3e02f008006ec001])) (.tip (readPivot 148 150 1 (-4) [] [0x3e02f00800254001]))))) (.fork
  (.fork (.fork (.tip (readPivot 400 498 1 (-4) [] [0x1b02f008007c4001])) (.tip (readPivot 277 415 1
  (-2) [0xfc08001f0001] [0x6c0be020019e3a0611b02f810000fc002]))) (.fork (.tip (readPivot 527 532 2 4
  [0x104080015c001]
  [0xf00ba36080843401c017474101081c04402e8d82020821d0310d8188080011a024013a6c1010158005])) (.tip
  (readPivot 351 354 1 (-2) [] [0x10809d36080822e02101747410100b0002])))) (.fork (.fork (.tip
  (readPivot 750 764 1 8 [0x1080ba3a080807201f01746c10100c4002]
  [0x6c0b802002fb740621d03101000b24002])) (.tip (readPivot 63 66 1 (-4) [] [0x1e01747410102fc001])))
  (.fork (.tip (readPivot 184 371 1 4 [] [0x220174741010498001])) (.tip (readPivot 633 636 1 (-2)
  [0x1040ba3a08081d201f81746c101035003f02e8e8202069808204e9b040409201040ba3a6c1810198006,
  0x3e02e8e9b06040fe]
  [0x4040c93a05e1b02f013a36080818c740bc3605e02746c1010261f0188740b43605c0374741010220008,
  0x7405f1d02f8d817c0c004f6f80c43605e023a6c1010469d01846c0c20474d820208b9d02f0d817809d1b,
  0x1d02f0d817809d1b04042dd]))))))))))

end KnightMoveScan

end Knot
