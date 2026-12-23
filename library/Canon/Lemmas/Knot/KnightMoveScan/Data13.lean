/-
Data of the scan of the diagram with 38 crossings, part 13.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data12

/-!
# Data of the scan of the counterexample, part 13

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 26 to 26 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 26. -/
noncomputable def step26 : Step where
  points := [40, 53]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1b6ad1404])) (.tip ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork
    (.fork (.tip ([0x2e6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x2a6ad1404])))) (.fork (.fork
    (.fork (.tip ([0x2e6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork
    (.tip ([0x2e6ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x346ad1404]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2e6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork
    (.tip ([0x2e6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork
    (.tip ([0x346ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.tip
    ([0x2e6ad1404])) (.tip ([0x1d6ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2e6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip
    ([0x2e6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x2a6ad1404])))) (.fork (.fork (.fork (.tip
    ([0x1b6ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip
    ([0x2a6ad1404])) (.tip ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x346ad1404])) (.tip ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip
    ([0x2a6ad1404])) (.tip ([0x2a6ad1404]))) (.tip ([0x1d6ad1404])))) (.fork (.fork (.fork (.tip
    ([0x2e6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.tip ([0x346ad1404]))
    (.tip ([0x346ad1404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b6ad1404]))
    (.tip ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x1d6ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2a6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404]))
    (.tip ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2a6ad1404])))) (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x1d6ad1404]))) (.tip ([0x1b6ad1404])))) (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x1d6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404]))
    (.tip ([0x2a6ad1404]))) (.tip ([0x1d6ad1404]))) (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b6ad1404]))
    (.tip ([0x346ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.fork (.tip ([0x1b6ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404]))
    (.tip ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x1d6ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2a6ad1404]))) (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x1b6ad1404])))) (.fork (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x2a6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404]))
    (.tip ([0x1d6ad1404]))) (.tip ([0x2a6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2a6ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x1d6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad1404]))
    (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2a6ad1404]))) (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x346ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x1b6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2a6ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404]))
    (.tip ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x346ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.fork (.tip
    ([0x2a6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip
    ([0x346ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip
    ([0x2e6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2e6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip
    ([0x346ad1404])) (.tip ([0x2a6ad1404]))) (.tip ([0x1d6ad1404])))) (.fork (.fork (.fork (.tip
    ([0x1d6ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x2a6ad1404]))) (.fork (.tip ([0x1b6ad1404]))
    (.tip ([0x2e6ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404])))) (.fork (.fork (.fork (.tip ([0x1b6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.fork (.tip ([0x1b6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404]))
    (.tip ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad1404]))
    (.tip ([0x1b6ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x1b6ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2a6ad1404])))) (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404]))
    (.tip ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b6ad1404]))
    (.tip ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404]))
    (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2a6ad1404])))) (.fork (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404])))) (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad1404]))
    (.tip ([0x1d6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2a6ad1404]))) (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x1b6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404])))) (.fork (.fork (.fork (.tip ([0x1b6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad1404]))
    (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2a6ad1404]))) (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip ([0x346ad1404])))
    (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip ([0x2e6ad1404]))) (.tip
    ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2a6ad1404])) (.tip ([0x346ad1404]))) (.tip
    ([0x346ad1404]))) (.fork (.tip ([0x346ad1404])) (.tip ([0x2e6ad1404])))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b6ad1404])) (.tip ([0x2e6ad1404])))
    (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip ([0x2e6ad1404]))) (.tip
    ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip ([0x346ad1404]))) (.tip
    ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip ([0x346ad1404]))) (.tip
    ([0x346ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip ([0x2a6ad1404])))
    (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip ([0x2a6ad1404]))) (.tip
    ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x1d6ad1404])) (.tip ([0x346ad1404]))) (.tip
    ([0x2a6ad1404]))) (.fork (.tip ([0x2e6ad1404])) (.tip ([0x2e6ad1404])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1d6ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork
    (.fork (.tip ([0x2e6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x1b6ad1404])))) (.fork (.fork
    (.fork (.tip ([0x1b6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork
    (.tip ([0x346ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2e6ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.fork
    (.tip ([0x2a6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork
    (.tip ([0x2e6ad1404])) (.tip ([0x2a6ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.tip
    ([0x346ad1404])) (.tip ([0x346ad1404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2e6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip
    ([0x2e6ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip
    ([0x346ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip
    ([0x2a6ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x346ad1404]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2a6ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip
    ([0x346ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip
    ([0x2e6ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.tip ([0x2e6ad1404]))
    (.tip ([0x2e6ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2a6ad1404])))) (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x1d6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x1d6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404]))
    (.tip ([0x2a6ad1404]))) (.tip ([0x1d6ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b6ad1404]))
    (.tip ([0x2e6ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x1b6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x346ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b6ad1404]))
    (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x1d6ad1404])))) (.fork (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2a6ad1404]))) (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x1b6ad1404])))) (.fork (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2a6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2a6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad1404]))
    (.tip ([0x1d6ad1404]))) (.tip ([0x2a6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x1b6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404])))) (.fork (.fork (.fork (.tip ([0x1b6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x1d6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad1404]))
    (.tip ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x2e6ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2a6ad1404]))) (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x2e6ad1404])))) (.fork (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404]))
    (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.tip ([0x1b6ad1404])) (.tip
    ([0x2e6ad1404]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2e6ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip
    ([0x2a6ad1404])) (.tip ([0x2a6ad1404]))) (.tip ([0x1d6ad1404])))) (.fork (.fork (.fork (.tip
    ([0x2e6ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip
    ([0x2a6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2e6ad1404])) (.tip ([0x2e6ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip
    ([0x346ad1404])) (.tip ([0x2a6ad1404]))) (.tip ([0x1d6ad1404])))) (.fork (.fork (.fork (.tip
    ([0x2e6ad1404])) (.tip ([0x346ad1404]))) (.tip ([0x2a6ad1404]))) (.fork (.tip ([0x1b6ad1404]))
    (.tip ([0x2e6ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x1b6ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x2a6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404]))
    (.tip ([0x2a6ad1404]))) (.tip ([0x2a6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2a6ad1404])))) (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad1404]))
    (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x1b6ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2a6ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.fork (.tip ([0x1b6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404]))
    (.tip ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404])))) (.fork (.fork (.fork (.tip ([0x1b6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b6ad1404]))
    (.tip ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2a6ad1404])))) (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad1404]))
    (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2a6ad1404])))) (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x1b6ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x346ad1404]))) (.fork (.fork (.tip ([0x1d6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x2a6ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad1404]))
    (.tip ([0x1d6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2a6ad1404]))) (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x1b6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2a6ad1404]))) (.tip ([0x2e6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x346ad1404]))
    (.tip ([0x346ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x2e6ad1404])))) (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x346ad1404]))) (.tip ([0x1b6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x346ad1404])) (.tip
    ([0x2e6ad1404]))) (.tip ([0x2e6ad1404]))) (.fork (.tip ([0x2e6ad1404])) (.tip
    ([0x1d6ad1404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad1404])) (.tip ([0x2e6ad1404])))
    (.tip ([0x2e6ad1404]))) (.fork (.fork (.tip ([0x346ad1404])) (.tip ([0x2e6ad1404]))) (.tip
    ([0x346ad1404])))) (.fork (.fork (.fork (.tip ([0x2a6ad1404])) (.tip ([0x2e6ad1404]))) (.tip
    ([0x2a6ad1404]))) (.fork (.tip ([0x2e6ad1404])) (.tip ([0x2a6ad1404]))))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2a6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404]))
    (.tip ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x1d6ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2a6ad5404])))) (.fork (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x356ad5404]))
    (.tip ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x1d6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x1d6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2a6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404]))
    (.tip ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2a6ad5404])))) (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x1d6ad5404]))) (.tip ([0x1b6ad5404])))) (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x1d6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404]))
    (.tip ([0x2a6ad5404]))) (.tip ([0x1d6ad5404]))) (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b6ad5404]))
    (.tip ([0x356ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404]))
    (.tip ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x1d6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2a6ad5404]))) (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x1b6ad5404])))) (.fork (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x2a6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404]))
    (.tip ([0x1d6ad5404]))) (.tip ([0x2a6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2a6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x1d6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad5404]))
    (.tip ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2a6ad5404]))) (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x356ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2a6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404]))
    (.tip ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x356ad5404])) (.tip ([0x2e6ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.fork (.tip
    ([0x2a6ad5404])) (.tip ([0x2e6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip
    ([0x356ad5404])) (.tip ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip
    ([0x2e6ad5404])) (.tip ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2e6ad5404])) (.tip ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip
    ([0x356ad5404])) (.tip ([0x2a6ad5404]))) (.tip ([0x1d6ad5404])))) (.fork (.fork (.fork (.tip
    ([0x1d6ad5404])) (.tip ([0x356ad5404]))) (.tip ([0x2a6ad5404]))) (.fork (.tip ([0x1b6ad5404]))
    (.tip ([0x2e6ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404])))) (.fork (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404]))
    (.tip ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad5404]))
    (.tip ([0x1b6ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x1b6ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2a6ad5404])))) (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404]))
    (.tip ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b6ad5404]))
    (.tip ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404]))
    (.tip ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2a6ad5404])))) (.fork (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404])))) (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad5404]))
    (.tip ([0x1d6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2a6ad5404]))) (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404])))) (.fork (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad5404]))
    (.tip ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2a6ad5404]))) (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip ([0x356ad5404])))
    (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip ([0x2e6ad5404]))) (.tip
    ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2a6ad5404])) (.tip ([0x356ad5404]))) (.tip
    ([0x356ad5404]))) (.fork (.tip ([0x356ad5404])) (.tip ([0x2e6ad5404])))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b6ad5404])) (.tip ([0x2e6ad5404])))
    (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip ([0x2e6ad5404]))) (.tip
    ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip ([0x356ad5404]))) (.tip
    ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip ([0x356ad5404]))) (.tip
    ([0x356ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip ([0x2a6ad5404])))
    (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip ([0x2a6ad5404]))) (.tip
    ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x1d6ad5404])) (.tip ([0x356ad5404]))) (.tip
    ([0x2a6ad5404]))) (.fork (.tip ([0x2e6ad5404])) (.tip ([0x2e6ad5404])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1d6ad5404])) (.tip ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork
    (.fork (.tip ([0x2e6ad5404])) (.tip ([0x2e6ad5404]))) (.tip ([0x1b6ad5404])))) (.fork (.fork
    (.fork (.tip ([0x1b6ad5404])) (.tip ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork
    (.tip ([0x356ad5404])) (.tip ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2e6ad5404])) (.tip ([0x356ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.fork
    (.tip ([0x2a6ad5404])) (.tip ([0x2e6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork
    (.tip ([0x2e6ad5404])) (.tip ([0x2a6ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.tip
    ([0x356ad5404])) (.tip ([0x356ad5404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2e6ad5404])) (.tip ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip
    ([0x2e6ad5404])) (.tip ([0x356ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip
    ([0x356ad5404])) (.tip ([0x2e6ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip
    ([0x2a6ad5404])) (.tip ([0x356ad5404]))) (.tip ([0x356ad5404]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2a6ad5404])) (.tip ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip
    ([0x356ad5404])) (.tip ([0x356ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip
    ([0x2e6ad5404])) (.tip ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.tip ([0x2e6ad5404]))
    (.tip ([0x2e6ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2a6ad5404])))) (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x1d6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x1d6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404]))
    (.tip ([0x2a6ad5404]))) (.tip ([0x1d6ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b6ad5404]))
    (.tip ([0x2e6ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x356ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1b6ad5404]))
    (.tip ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x1d6ad5404])))) (.fork (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2a6ad5404]))) (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x1b6ad5404])))) (.fork (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2a6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2a6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad5404]))
    (.tip ([0x1d6ad5404]))) (.tip ([0x2a6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404])))) (.fork (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x1d6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad5404]))
    (.tip ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x2e6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2a6ad5404]))) (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x2e6ad5404])))) (.fork (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404]))
    (.tip ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x2e6ad5404]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2e6ad5404])) (.tip ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip
    ([0x2a6ad5404])) (.tip ([0x2a6ad5404]))) (.tip ([0x1d6ad5404])))) (.fork (.fork (.fork (.tip
    ([0x2e6ad5404])) (.tip ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip
    ([0x2a6ad5404])) (.tip ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2e6ad5404])) (.tip ([0x2e6ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip
    ([0x356ad5404])) (.tip ([0x2a6ad5404]))) (.tip ([0x1d6ad5404])))) (.fork (.fork (.fork (.tip
    ([0x2e6ad5404])) (.tip ([0x356ad5404]))) (.tip ([0x2a6ad5404]))) (.fork (.tip ([0x1b6ad5404]))
    (.tip ([0x2e6ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x1b6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x2a6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404]))
    (.tip ([0x2a6ad5404]))) (.tip ([0x2a6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2a6ad5404])))) (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad5404]))
    (.tip ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x1b6ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2a6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404]))
    (.tip ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404])))) (.fork (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b6ad5404]))
    (.tip ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2a6ad5404])))) (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d6ad5404]))
    (.tip ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2a6ad5404])))) (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x1b6ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x356ad5404]))) (.fork (.fork (.tip ([0x1d6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x2a6ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2a6ad5404]))
    (.tip ([0x1d6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2a6ad5404]))) (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x1b6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2a6ad5404]))) (.tip ([0x2e6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x356ad5404]))
    (.tip ([0x356ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x2e6ad5404])))) (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x356ad5404]))) (.tip ([0x1b6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x356ad5404])) (.tip
    ([0x2e6ad5404]))) (.tip ([0x2e6ad5404]))) (.fork (.tip ([0x2e6ad5404])) (.tip
    ([0x1d6ad5404]))))) (.fork (.fork (.fork (.fork (.tip ([0x2e6ad5404])) (.tip ([0x2e6ad5404])))
    (.tip ([0x2e6ad5404]))) (.fork (.fork (.tip ([0x356ad5404])) (.tip ([0x2e6ad5404]))) (.tip
    ([0x356ad5404])))) (.fork (.fork (.fork (.tip ([0x2a6ad5404])) (.tip ([0x2e6ad5404]))) (.tip
    ([0x2a6ad5404]))) (.fork (.tip ([0x2e6ad5404])) (.tip ([0x2a6ad5404])))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 0) (.tip 1163)) (.tip 582)) (.fork (.fork (.tip 278) (.tip 1479)) (.tip 862))) (.fork
    (.fork (.fork (.tip 136) (.tip 1321)) (.tip 722)) (.fork (.fork (.tip 433) (.tip 1630)) (.tip
    1017)))) (.fork (.fork (.fork (.fork (.tip 70) (.tip 1245)) (.tip 656)) (.fork (.fork (.tip 351)
    (.tip 1553)) (.tip 936))) (.fork (.fork (.fork (.tip 211) (.tip 1401)) (.tip 794)) (.fork (.tip
    505) (.tip 1089))))) (.fork (.fork (.fork (.fork (.fork (.tip 34) (.tip 1201)) (.tip 619))
    (.fork (.fork (.tip 315) (.tip 1519)) (.tip 902))) (.fork (.fork (.fork (.tip 174) (.tip 1360))
    (.tip 762)) (.fork (.fork (.tip 467) (.tip 1668)) (.tip 1054)))) (.fork (.fork (.fork (.fork
    (.tip 103) (.tip 1286)) (.tip 690)) (.fork (.fork (.tip 394) (.tip 1593)) (.tip 974))) (.fork
    (.fork (.fork (.tip 246) (.tip 1441)) (.tip 826)) (.fork (.tip 543) (.tip 1124)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 17) (.tip 1183)) (.tip 601)) (.fork (.fork (.tip 296)
    (.tip 1498)) (.tip 883))) (.fork (.fork (.fork (.tip 155) (.tip 1341)) (.tip 741)) (.fork (.fork
    (.tip 449) (.tip 1648)) (.tip 1036)))) (.fork (.fork (.fork (.fork (.tip 86) (.tip 1265)) (.tip
    674)) (.fork (.fork (.tip 373) (.tip 1573)) (.tip 954))) (.fork (.fork (.fork (.tip 229) (.tip
    1422)) (.tip 810)) (.fork (.tip 524) (.tip 1105))))) (.fork (.fork (.fork (.fork (.fork (.tip
    52) (.tip 1224)) (.tip 639)) (.fork (.fork (.tip 331) (.tip 1535)) (.tip 918))) (.fork (.fork
    (.fork (.tip 191) (.tip 1381)) (.tip 778)) (.fork (.fork (.tip 485) (.tip 1684)) (.tip 1070))))
    (.fork (.fork (.fork (.fork (.tip 120) (.tip 1303)) (.tip 706)) (.fork (.fork (.tip 415) (.tip
    1612)) (.tip 995))) (.fork (.fork (.fork (.tip 262) (.tip 1461)) (.tip 844)) (.fork (.tip 564)
    (.tip 1145))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 1172)) (.tip
    590)) (.fork (.fork (.tip 286) (.tip 1487)) (.tip 872))) (.fork (.fork (.fork (.tip 145) (.tip
    1332)) (.tip 731)) (.fork (.fork (.tip 441) (.tip 1640)) (.tip 1027)))) (.fork (.fork (.fork
    (.fork (.tip 78) (.tip 1253)) (.tip 665)) (.fork (.fork (.tip 362) (.tip 1561)) (.tip 946)))
    (.fork (.fork (.fork (.tip 220) (.tip 1413)) (.tip 802)) (.fork (.tip 513) (.tip 1097)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip 1212)) (.tip 627)) (.fork (.fork (.tip 323)
    (.tip 1527)) (.tip 910))) (.fork (.fork (.fork (.tip 182) (.tip 1371)) (.tip 770)) (.fork (.fork
    (.tip 477) (.tip 1676)) (.tip 1062)))) (.fork (.fork (.fork (.fork (.tip 112) (.tip 1295)) (.tip
    698)) (.fork (.fork (.tip 403) (.tip 1602)) (.tip 984))) (.fork (.fork (.fork (.tip 254) (.tip
    1450)) (.tip 834)) (.fork (.tip 553) (.tip 1135)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 25) (.tip 1193)) (.tip 609)) (.fork (.fork (.tip 306) (.tip 1510)) (.tip 893))) (.fork
    (.fork (.fork (.tip 166) (.tip 1350)) (.tip 752)) (.fork (.fork (.tip 457) (.tip 1659)) (.tip
    1045)))) (.fork (.fork (.fork (.fork (.tip 94) (.tip 1275)) (.tip 682)) (.fork (.fork (.tip 384)
    (.tip 1583)) (.tip 965))) (.fork (.fork (.fork (.tip 238) (.tip 1432)) (.tip 818)) (.fork (.tip
    532) (.tip 1113))))) (.fork (.fork (.fork (.fork (.fork (.tip 60) (.tip 1236)) (.tip 648))
    (.fork (.fork (.tip 340) (.tip 1545)) (.tip 926))) (.fork (.fork (.fork (.tip 202) (.tip 1391))
    (.tip 786)) (.fork (.fork (.tip 494) (.tip 1692)) (.tip 1080)))) (.fork (.fork (.fork (.fork
    (.tip 128) (.tip 1311)) (.tip 714)) (.fork (.fork (.tip 423) (.tip 1622)) (.tip 1005))) (.fork
    (.fork (.fork (.tip 270) (.tip 1469)) (.tip 852)) (.fork (.tip 573) (.tip 1155)))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip 1167)) (.tip 586)) (.fork (.fork
    (.tip 282) (.tip 1483)) (.tip 867))) (.fork (.fork (.fork (.tip 140) (.tip 1326)) (.tip 726))
    (.fork (.fork (.tip 437) (.tip 1636)) (.tip 1023)))) (.fork (.fork (.fork (.fork (.tip 74) (.tip
    1249)) (.tip 660)) (.fork (.fork (.tip 356) (.tip 1557)) (.tip 942))) (.fork (.fork (.fork (.tip
    216) (.tip 1407)) (.tip 798)) (.fork (.tip 509) (.tip 1093))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 38) (.tip 1206)) (.tip 623)) (.fork (.fork (.tip 319) (.tip 1523)) (.tip 906)))
    (.fork (.fork (.fork (.tip 178) (.tip 1365)) (.tip 766)) (.fork (.fork (.tip 472) (.tip 1672))
    (.tip 1058)))) (.fork (.fork (.fork (.fork (.tip 108) (.tip 1291)) (.tip 694)) (.fork (.fork
    (.tip 398) (.tip 1597)) (.tip 979))) (.fork (.fork (.fork (.tip 250) (.tip 1445)) (.tip 830))
    (.fork (.tip 549) (.tip 1130)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip
    1187)) (.tip 605)) (.fork (.fork (.tip 300) (.tip 1504)) (.tip 888))) (.fork (.fork (.fork (.tip
    160) (.tip 1345)) (.tip 746)) (.fork (.fork (.tip 453) (.tip 1653)) (.tip 1041)))) (.fork (.fork
    (.fork (.fork (.tip 90) (.tip 1270)) (.tip 678)) (.fork (.fork (.tip 378) (.tip 1579)) (.tip
    959))) (.fork (.fork (.fork (.tip 234) (.tip 1427)) (.tip 814)) (.fork (.tip 528) (.tip
    1109))))) (.fork (.fork (.fork (.fork (.fork (.tip 56) (.tip 1230)) (.tip 643)) (.fork (.fork
    (.tip 335) (.tip 1540)) (.tip 922))) (.fork (.fork (.fork (.tip 197) (.tip 1386)) (.tip 782))
    (.fork (.fork (.tip 489) (.tip 1688)) (.tip 1074)))) (.fork (.fork (.fork (.fork (.tip 124)
    (.tip 1307)) (.tip 710)) (.fork (.fork (.tip 419) (.tip 1618)) (.tip 1001))) (.fork (.fork
    (.fork (.tip 266) (.tip 1465)) (.tip 848)) (.fork (.tip 569) (.tip 1150))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 13) (.tip 1177)) (.tip 595)) (.fork (.fork (.tip 290)
    (.tip 1492)) (.tip 878))) (.fork (.fork (.fork (.tip 149) (.tip 1337)) (.tip 737)) (.fork (.fork
    (.tip 445) (.tip 1644)) (.tip 1032)))) (.fork (.fork (.fork (.fork (.tip 82) (.tip 1259)) (.tip
    670)) (.fork (.fork (.tip 368) (.tip 1567)) (.tip 950))) (.fork (.fork (.fork (.tip 224) (.tip
    1418)) (.tip 806)) (.fork (.tip 519) (.tip 1101))))) (.fork (.fork (.fork (.fork (.fork (.tip
    46) (.tip 1218)) (.tip 633)) (.fork (.fork (.tip 327) (.tip 1531)) (.tip 914))) (.fork (.fork
    (.fork (.tip 186) (.tip 1376)) (.tip 774)) (.fork (.fork (.tip 481) (.tip 1680)) (.tip 1066))))
    (.fork (.fork (.fork (.fork (.tip 116) (.tip 1299)) (.tip 702)) (.fork (.fork (.tip 409) (.tip
    1608)) (.tip 989))) (.fork (.fork (.fork (.tip 258) (.tip 1456)) (.tip 840)) (.fork (.tip 558)
    (.tip 1140)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 29) (.tip 1197)) (.tip 614))
    (.fork (.fork (.tip 311) (.tip 1515)) (.tip 897))) (.fork (.fork (.fork (.tip 170) (.tip 1355))
    (.tip 758)) (.fork (.fork (.tip 461) (.tip 1664)) (.tip 1049)))) (.fork (.fork (.fork (.fork
    (.tip 98) (.tip 1280)) (.tip 686)) (.fork (.fork (.tip 388) (.tip 1587)) (.tip 970))) (.fork
    (.fork (.fork (.tip 242) (.tip 1437)) (.tip 822)) (.fork (.tip 537) (.tip 1119))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 64) (.tip 1240)) (.tip 652)) (.fork (.fork (.tip 345) (.tip
    1549)) (.tip 930))) (.fork (.fork (.fork (.tip 206) (.tip 1396)) (.tip 790)) (.fork (.tip 500)
    (.tip 1085)))) (.fork (.fork (.fork (.fork (.tip 132) (.tip 1316)) (.tip 718)) (.fork (.fork
    (.tip 427) (.tip 1626)) (.tip 1011))) (.fork (.fork (.fork (.tip 274) (.tip 1474)) (.tip 857))
    (.fork (.tip 577) (.tip 1159))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 2) (.tip 1165)) (.tip 584)) (.fork (.fork (.tip 280) (.tip 1481)) (.tip 864)))
    (.fork (.fork (.fork (.tip 138) (.tip 1323)) (.tip 724)) (.fork (.fork (.tip 435) (.tip 1633))
    (.tip 1020)))) (.fork (.fork (.fork (.fork (.tip 72) (.tip 1247)) (.tip 658)) (.fork (.fork
    (.tip 353) (.tip 1555)) (.tip 939))) (.fork (.fork (.fork (.tip 214) (.tip 1404)) (.tip 796))
    (.fork (.tip 507) (.tip 1091))))) (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip 1203))
    (.tip 621)) (.fork (.fork (.tip 317) (.tip 1521)) (.tip 904))) (.fork (.fork (.fork (.tip 176)
    (.tip 1363)) (.tip 764)) (.fork (.fork (.tip 469) (.tip 1670)) (.tip 1056)))) (.fork (.fork
    (.fork (.fork (.tip 106) (.tip 1288)) (.tip 692)) (.fork (.fork (.tip 396) (.tip 1595)) (.tip
    976))) (.fork (.fork (.fork (.tip 248) (.tip 1443)) (.tip 828)) (.fork (.tip 546) (.tip
    1127)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 19) (.tip 1185)) (.tip 603)) (.fork
    (.fork (.tip 298) (.tip 1501)) (.tip 885))) (.fork (.fork (.fork (.tip 157) (.tip 1343)) (.tip
    743)) (.fork (.fork (.tip 451) (.tip 1650)) (.tip 1038)))) (.fork (.fork (.fork (.fork (.tip 88)
    (.tip 1267)) (.tip 676)) (.fork (.fork (.tip 375) (.tip 1576)) (.tip 956))) (.fork (.fork (.fork
    (.tip 232) (.tip 1424)) (.tip 812)) (.fork (.tip 526) (.tip 1107))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 54) (.tip 1227)) (.tip 641)) (.fork (.fork (.tip 333) (.tip 1537)) (.tip
    920))) (.fork (.fork (.fork (.tip 194) (.tip 1384)) (.tip 780)) (.fork (.fork (.tip 487) (.tip
    1686)) (.tip 1072)))) (.fork (.fork (.fork (.fork (.tip 122) (.tip 1305)) (.tip 708)) (.fork
    (.fork (.tip 417) (.tip 1615)) (.tip 998))) (.fork (.fork (.fork (.tip 264) (.tip 1463)) (.tip
    846)) (.fork (.tip 567) (.tip 1147))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    11) (.tip 1175)) (.tip 592)) (.fork (.fork (.tip 288) (.tip 1489)) (.tip 875))) (.fork (.fork
    (.fork (.tip 147) (.tip 1335)) (.tip 734)) (.fork (.fork (.tip 443) (.tip 1642)) (.tip 1029))))
    (.fork (.fork (.fork (.fork (.tip 80) (.tip 1256)) (.tip 668)) (.fork (.fork (.tip 365) (.tip
    1564)) (.tip 948))) (.fork (.fork (.fork (.tip 222) (.tip 1416)) (.tip 804)) (.fork (.tip 516)
    (.tip 1099))))) (.fork (.fork (.fork (.fork (.fork (.tip 44) (.tip 1215)) (.tip 630)) (.fork
    (.fork (.tip 325) (.tip 1529)) (.tip 912))) (.fork (.fork (.fork (.tip 184) (.tip 1374)) (.tip
    772)) (.fork (.fork (.tip 479) (.tip 1678)) (.tip 1064)))) (.fork (.fork (.fork (.fork (.tip
    114) (.tip 1297)) (.tip 700)) (.fork (.fork (.tip 406) (.tip 1605)) (.tip 986))) (.fork (.fork
    (.fork (.tip 256) (.tip 1453)) (.tip 837)) (.fork (.tip 555) (.tip 1137)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 27) (.tip 1195)) (.tip 611)) (.fork (.fork (.tip 309) (.tip
    1513)) (.tip 895))) (.fork (.fork (.fork (.tip 168) (.tip 1352)) (.tip 755)) (.fork (.fork (.tip
    459) (.tip 1662)) (.tip 1047)))) (.fork (.fork (.fork (.fork (.tip 96) (.tip 1278)) (.tip 684))
    (.fork (.fork (.tip 386) (.tip 1585)) (.tip 968))) (.fork (.fork (.fork (.tip 240) (.tip 1435))
    (.tip 820)) (.fork (.tip 534) (.tip 1116))))) (.fork (.fork (.fork (.fork (.fork (.tip 62) (.tip
    1238)) (.tip 650)) (.fork (.fork (.tip 342) (.tip 1547)) (.tip 928))) (.fork (.fork (.fork (.tip
    204) (.tip 1394)) (.tip 788)) (.fork (.fork (.tip 497) (.tip 1695)) (.tip 1083)))) (.fork (.fork
    (.fork (.fork (.tip 130) (.tip 1313)) (.tip 716)) (.fork (.fork (.tip 425) (.tip 1624)) (.tip
    1008))) (.fork (.fork (.fork (.tip 272) (.tip 1471)) (.tip 854)) (.fork (.tip 575) (.tip
    1157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7) (.tip 1169)) (.tip
    588)) (.fork (.fork (.tip 284) (.tip 1485)) (.tip 870))) (.fork (.fork (.fork (.tip 143) (.tip
    1329)) (.tip 728)) (.fork (.fork (.tip 439) (.tip 1638)) (.tip 1025)))) (.fork (.fork (.fork
    (.fork (.tip 76) (.tip 1251)) (.tip 662)) (.fork (.fork (.tip 359) (.tip 1559)) (.tip 944)))
    (.fork (.fork (.fork (.tip 218) (.tip 1410)) (.tip 800)) (.fork (.tip 511) (.tip 1095)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 40) (.tip 1209)) (.tip 625)) (.fork (.fork (.tip 321)
    (.tip 1525)) (.tip 908))) (.fork (.fork (.fork (.tip 180) (.tip 1368)) (.tip 768)) (.fork (.fork
    (.tip 474) (.tip 1674)) (.tip 1060)))) (.fork (.fork (.fork (.fork (.tip 110) (.tip 1293)) (.tip
    696)) (.fork (.fork (.tip 400) (.tip 1599)) (.tip 982))) (.fork (.fork (.fork (.tip 252) (.tip
    1447)) (.tip 832)) (.fork (.tip 551) (.tip 1133)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 23) (.tip 1190)) (.tip 607)) (.fork (.fork (.tip 303) (.tip 1507)) (.tip 891))) (.fork
    (.fork (.fork (.tip 163) (.tip 1347)) (.tip 749)) (.fork (.fork (.tip 455) (.tip 1656)) (.tip
    1043)))) (.fork (.fork (.fork (.fork (.tip 92) (.tip 1272)) (.tip 680)) (.fork (.fork (.tip 381)
    (.tip 1581)) (.tip 962))) (.fork (.fork (.fork (.tip 236) (.tip 1430)) (.tip 816)) (.fork (.tip
    530) (.tip 1111))))) (.fork (.fork (.fork (.fork (.fork (.tip 58) (.tip 1233)) (.tip 646))
    (.fork (.fork (.tip 338) (.tip 1543)) (.tip 924))) (.fork (.fork (.fork (.tip 200) (.tip 1388))
    (.tip 784)) (.fork (.fork (.tip 492) (.tip 1690)) (.tip 1077)))) (.fork (.fork (.fork (.fork
    (.tip 126) (.tip 1309)) (.tip 712)) (.fork (.fork (.tip 421) (.tip 1620)) (.tip 1003))) (.fork
    (.fork (.fork (.tip 268) (.tip 1467)) (.tip 850)) (.fork (.tip 571) (.tip 1153))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 1180)) (.tip 598)) (.fork (.fork (.tip
    293) (.tip 1495)) (.tip 881))) (.fork (.fork (.fork (.tip 152) (.tip 1339)) (.tip 739)) (.fork
    (.fork (.tip 447) (.tip 1646)) (.tip 1034)))) (.fork (.fork (.fork (.fork (.tip 84) (.tip 1262))
    (.tip 672)) (.fork (.fork (.tip 371) (.tip 1570)) (.tip 952))) (.fork (.fork (.fork (.tip 226)
    (.tip 1420)) (.tip 808)) (.fork (.tip 522) (.tip 1103))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 49) (.tip 1221)) (.tip 636)) (.fork (.fork (.tip 329) (.tip 1533)) (.tip 916))) (.fork
    (.fork (.fork (.tip 189) (.tip 1378)) (.tip 776)) (.fork (.fork (.tip 483) (.tip 1682)) (.tip
    1068)))) (.fork (.fork (.fork (.fork (.tip 118) (.tip 1301)) (.tip 704)) (.fork (.fork (.tip
    412) (.tip 1610)) (.tip 992))) (.fork (.fork (.fork (.tip 260) (.tip 1459)) (.tip 842)) (.fork
    (.tip 561) (.tip 1143)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip 1199))
    (.tip 617)) (.fork (.fork (.tip 313) (.tip 1517)) (.tip 899))) (.fork (.fork (.fork (.tip 172)
    (.tip 1357)) (.tip 760)) (.fork (.fork (.tip 464) (.tip 1666)) (.tip 1052)))) (.fork (.fork
    (.fork (.fork (.tip 100) (.tip 1283)) (.tip 688)) (.fork (.fork (.tip 391) (.tip 1590)) (.tip
    972))) (.fork (.fork (.fork (.tip 244) (.tip 1439)) (.tip 824)) (.fork (.tip 540) (.tip
    1122))))) (.fork (.fork (.fork (.fork (.fork (.tip 67) (.tip 1242)) (.tip 654)) (.fork (.fork
    (.tip 348) (.tip 1551)) (.tip 933))) (.fork (.fork (.fork (.tip 208) (.tip 1399)) (.tip 792))
    (.fork (.tip 503) (.tip 1087)))) (.fork (.fork (.fork (.fork (.tip 134) (.tip 1319)) (.tip 720))
    (.fork (.fork (.tip 430) (.tip 1628)) (.tip 1014))) (.fork (.fork (.fork (.tip 276) (.tip 1477))
    (.tip 860)) (.fork (.tip 580) (.tip 1161)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 1) (.tip 1164)) (.tip 583)) (.fork (.fork (.tip 279) (.tip
    1480)) (.tip 863))) (.fork (.fork (.fork (.tip 137) (.tip 1322)) (.tip 723)) (.fork (.fork (.tip
    434) (.tip 1631)) (.tip 1018)))) (.fork (.fork (.fork (.fork (.tip 71) (.tip 1246)) (.tip 657))
    (.fork (.fork (.tip 352) (.tip 1554)) (.tip 937))) (.fork (.fork (.fork (.tip 212) (.tip 1402))
    (.tip 795)) (.fork (.tip 506) (.tip 1090))))) (.fork (.fork (.fork (.fork (.fork (.tip 35) (.tip
    1202)) (.tip 620)) (.fork (.fork (.tip 316) (.tip 1520)) (.tip 903))) (.fork (.fork (.fork (.tip
    175) (.tip 1361)) (.tip 763)) (.fork (.fork (.tip 468) (.tip 1669)) (.tip 1055)))) (.fork (.fork
    (.fork (.fork (.tip 104) (.tip 1287)) (.tip 691)) (.fork (.fork (.tip 395) (.tip 1594)) (.tip
    975))) (.fork (.fork (.fork (.tip 247) (.tip 1442)) (.tip 827)) (.fork (.tip 544) (.tip
    1125)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 1184)) (.tip 602)) (.fork
    (.fork (.tip 297) (.tip 1499)) (.tip 884))) (.fork (.fork (.fork (.tip 156) (.tip 1342)) (.tip
    742)) (.fork (.fork (.tip 450) (.tip 1649)) (.tip 1037)))) (.fork (.fork (.fork (.fork (.tip 87)
    (.tip 1266)) (.tip 675)) (.fork (.fork (.tip 374) (.tip 1574)) (.tip 955))) (.fork (.fork (.fork
    (.tip 230) (.tip 1423)) (.tip 811)) (.fork (.tip 525) (.tip 1106))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 53) (.tip 1225)) (.tip 640)) (.fork (.fork (.tip 332) (.tip 1536)) (.tip
    919))) (.fork (.fork (.fork (.tip 192) (.tip 1382)) (.tip 779)) (.fork (.fork (.tip 486) (.tip
    1685)) (.tip 1071)))) (.fork (.fork (.fork (.fork (.tip 121) (.tip 1304)) (.tip 707)) (.fork
    (.fork (.tip 416) (.tip 1613)) (.tip 996))) (.fork (.fork (.fork (.tip 263) (.tip 1462)) (.tip
    845)) (.fork (.tip 565) (.tip 1146))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    10) (.tip 1173)) (.tip 591)) (.fork (.fork (.tip 287) (.tip 1488)) (.tip 873))) (.fork (.fork
    (.fork (.tip 146) (.tip 1333)) (.tip 732)) (.fork (.fork (.tip 442) (.tip 1641)) (.tip 1028))))
    (.fork (.fork (.fork (.fork (.tip 79) (.tip 1254)) (.tip 666)) (.fork (.fork (.tip 363) (.tip
    1562)) (.tip 947))) (.fork (.fork (.fork (.tip 221) (.tip 1414)) (.tip 803)) (.fork (.tip 514)
    (.tip 1098))))) (.fork (.fork (.fork (.fork (.fork (.tip 43) (.tip 1213)) (.tip 628)) (.fork
    (.fork (.tip 324) (.tip 1528)) (.tip 911))) (.fork (.fork (.fork (.tip 183) (.tip 1372)) (.tip
    771)) (.fork (.fork (.tip 478) (.tip 1677)) (.tip 1063)))) (.fork (.fork (.fork (.fork (.tip
    113) (.tip 1296)) (.tip 699)) (.fork (.fork (.tip 404) (.tip 1603)) (.tip 985))) (.fork (.fork
    (.fork (.tip 255) (.tip 1451)) (.tip 835)) (.fork (.tip 554) (.tip 1136)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 26) (.tip 1194)) (.tip 610)) (.fork (.fork (.tip 307) (.tip
    1511)) (.tip 894))) (.fork (.fork (.fork (.tip 167) (.tip 1351)) (.tip 753)) (.fork (.fork (.tip
    458) (.tip 1660)) (.tip 1046)))) (.fork (.fork (.fork (.fork (.tip 95) (.tip 1276)) (.tip 683))
    (.fork (.fork (.tip 385) (.tip 1584)) (.tip 966))) (.fork (.fork (.fork (.tip 239) (.tip 1433))
    (.tip 819)) (.fork (.tip 533) (.tip 1114))))) (.fork (.fork (.fork (.fork (.fork (.tip 61) (.tip
    1237)) (.tip 649)) (.fork (.fork (.tip 341) (.tip 1546)) (.tip 927))) (.fork (.fork (.fork (.tip
    203) (.tip 1392)) (.tip 787)) (.fork (.fork (.tip 495) (.tip 1693)) (.tip 1081)))) (.fork (.fork
    (.fork (.fork (.tip 129) (.tip 1312)) (.tip 715)) (.fork (.fork (.tip 424) (.tip 1623)) (.tip
    1006))) (.fork (.fork (.fork (.tip 271) (.tip 1470)) (.tip 853)) (.fork (.tip 574) (.tip
    1156)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip 1168)) (.tip
    587)) (.fork (.fork (.tip 283) (.tip 1484)) (.tip 868))) (.fork (.fork (.fork (.tip 141) (.tip
    1327)) (.tip 727)) (.fork (.fork (.tip 438) (.tip 1637)) (.tip 1024)))) (.fork (.fork (.fork
    (.fork (.tip 75) (.tip 1250)) (.tip 661)) (.fork (.fork (.tip 357) (.tip 1558)) (.tip 943)))
    (.fork (.fork (.fork (.tip 217) (.tip 1408)) (.tip 799)) (.fork (.tip 510) (.tip 1094)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 39) (.tip 1207)) (.tip 624)) (.fork (.fork (.tip 320)
    (.tip 1524)) (.tip 907))) (.fork (.fork (.fork (.tip 179) (.tip 1366)) (.tip 767)) (.fork (.fork
    (.tip 473) (.tip 1673)) (.tip 1059)))) (.fork (.fork (.fork (.fork (.tip 109) (.tip 1292)) (.tip
    695)) (.fork (.fork (.tip 399) (.tip 1598)) (.tip 980))) (.fork (.fork (.fork (.tip 251) (.tip
    1446)) (.tip 831)) (.fork (.tip 550) (.tip 1131)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 22) (.tip 1188)) (.tip 606)) (.fork (.fork (.tip 301) (.tip 1505)) (.tip 889))) (.fork
    (.fork (.fork (.tip 161) (.tip 1346)) (.tip 747)) (.fork (.fork (.tip 454) (.tip 1654)) (.tip
    1042)))) (.fork (.fork (.fork (.fork (.tip 91) (.tip 1271)) (.tip 679)) (.fork (.fork (.tip 379)
    (.tip 1580)) (.tip 960))) (.fork (.fork (.fork (.tip 235) (.tip 1428)) (.tip 815)) (.fork (.tip
    529) (.tip 1110))))) (.fork (.fork (.fork (.fork (.fork (.tip 57) (.tip 1231)) (.tip 644))
    (.fork (.fork (.tip 336) (.tip 1541)) (.tip 923))) (.fork (.fork (.fork (.tip 198) (.tip 1387))
    (.tip 783)) (.fork (.fork (.tip 490) (.tip 1689)) (.tip 1075)))) (.fork (.fork (.fork (.fork
    (.tip 125) (.tip 1308)) (.tip 711)) (.fork (.fork (.tip 420) (.tip 1619)) (.tip 1002))) (.fork
    (.fork (.fork (.tip 267) (.tip 1466)) (.tip 849)) (.fork (.tip 570) (.tip 1151))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip 1178)) (.tip 596)) (.fork (.fork (.tip
    291) (.tip 1493)) (.tip 879))) (.fork (.fork (.fork (.tip 150) (.tip 1338)) (.tip 738)) (.fork
    (.fork (.tip 446) (.tip 1645)) (.tip 1033)))) (.fork (.fork (.fork (.fork (.tip 83) (.tip 1260))
    (.tip 671)) (.fork (.fork (.tip 369) (.tip 1568)) (.tip 951))) (.fork (.fork (.fork (.tip 225)
    (.tip 1419)) (.tip 807)) (.fork (.tip 520) (.tip 1102))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 47) (.tip 1219)) (.tip 634)) (.fork (.fork (.tip 328) (.tip 1532)) (.tip 915))) (.fork
    (.fork (.fork (.tip 187) (.tip 1377)) (.tip 775)) (.fork (.fork (.tip 482) (.tip 1681)) (.tip
    1067)))) (.fork (.fork (.fork (.fork (.tip 117) (.tip 1300)) (.tip 703)) (.fork (.fork (.tip
    410) (.tip 1609)) (.tip 990))) (.fork (.fork (.fork (.tip 259) (.tip 1457)) (.tip 841)) (.fork
    (.tip 559) (.tip 1141)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip 1198))
    (.tip 615)) (.fork (.fork (.tip 312) (.tip 1516)) (.tip 898))) (.fork (.fork (.fork (.tip 171)
    (.tip 1356)) (.tip 759)) (.fork (.fork (.tip 462) (.tip 1665)) (.tip 1050)))) (.fork (.fork
    (.fork (.fork (.tip 99) (.tip 1281)) (.tip 687)) (.fork (.fork (.tip 389) (.tip 1588)) (.tip
    971))) (.fork (.fork (.fork (.tip 243) (.tip 1438)) (.tip 823)) (.fork (.tip 538) (.tip
    1120))))) (.fork (.fork (.fork (.fork (.fork (.tip 65) (.tip 1241)) (.tip 653)) (.fork (.fork
    (.tip 346) (.tip 1550)) (.tip 931))) (.fork (.fork (.fork (.tip 207) (.tip 1397)) (.tip 791))
    (.fork (.tip 501) (.tip 1086)))) (.fork (.fork (.fork (.fork (.tip 133) (.tip 1317)) (.tip 719))
    (.fork (.fork (.tip 428) (.tip 1627)) (.tip 1012))) (.fork (.fork (.fork (.tip 275) (.tip 1475))
    (.tip 858)) (.fork (.tip 578) (.tip 1160))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 3) (.tip 1166)) (.tip 585)) (.fork (.fork (.tip 281) (.tip 1482))
    (.tip 865))) (.fork (.fork (.fork (.tip 139) (.tip 1324)) (.tip 725)) (.fork (.fork (.tip 436)
    (.tip 1634)) (.tip 1021)))) (.fork (.fork (.fork (.fork (.tip 73) (.tip 1248)) (.tip 659))
    (.fork (.fork (.tip 354) (.tip 1556)) (.tip 940))) (.fork (.fork (.fork (.tip 215) (.tip 1405))
    (.tip 797)) (.fork (.tip 508) (.tip 1092))))) (.fork (.fork (.fork (.fork (.fork (.tip 37) (.tip
    1204)) (.tip 622)) (.fork (.fork (.tip 318) (.tip 1522)) (.tip 905))) (.fork (.fork (.fork (.tip
    177) (.tip 1364)) (.tip 765)) (.fork (.fork (.tip 470) (.tip 1671)) (.tip 1057)))) (.fork (.fork
    (.fork (.fork (.tip 107) (.tip 1289)) (.tip 693)) (.fork (.fork (.tip 397) (.tip 1596)) (.tip
    977))) (.fork (.fork (.fork (.tip 249) (.tip 1444)) (.tip 829)) (.fork (.tip 547) (.tip
    1128)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 20) (.tip 1186)) (.tip 604)) (.fork
    (.fork (.tip 299) (.tip 1502)) (.tip 886))) (.fork (.fork (.fork (.tip 158) (.tip 1344)) (.tip
    744)) (.fork (.fork (.tip 452) (.tip 1651)) (.tip 1039)))) (.fork (.fork (.fork (.fork (.tip 89)
    (.tip 1268)) (.tip 677)) (.fork (.fork (.tip 376) (.tip 1577)) (.tip 957))) (.fork (.fork (.fork
    (.tip 233) (.tip 1425)) (.tip 813)) (.fork (.tip 527) (.tip 1108))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 55) (.tip 1228)) (.tip 642)) (.fork (.fork (.tip 334) (.tip 1538)) (.tip
    921))) (.fork (.fork (.fork (.tip 195) (.tip 1385)) (.tip 781)) (.fork (.fork (.tip 488) (.tip
    1687)) (.tip 1073)))) (.fork (.fork (.fork (.fork (.tip 123) (.tip 1306)) (.tip 709)) (.fork
    (.fork (.tip 418) (.tip 1616)) (.tip 999))) (.fork (.fork (.fork (.tip 265) (.tip 1464)) (.tip
    847)) (.fork (.tip 568) (.tip 1148))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    12) (.tip 1176)) (.tip 593)) (.fork (.fork (.tip 289) (.tip 1490)) (.tip 876))) (.fork (.fork
    (.fork (.tip 148) (.tip 1336)) (.tip 735)) (.fork (.fork (.tip 444) (.tip 1643)) (.tip 1030))))
    (.fork (.fork (.fork (.fork (.tip 81) (.tip 1257)) (.tip 669)) (.fork (.fork (.tip 366) (.tip
    1565)) (.tip 949))) (.fork (.fork (.fork (.tip 223) (.tip 1417)) (.tip 805)) (.fork (.tip 517)
    (.tip 1100))))) (.fork (.fork (.fork (.fork (.fork (.tip 45) (.tip 1216)) (.tip 631)) (.fork
    (.fork (.tip 326) (.tip 1530)) (.tip 913))) (.fork (.fork (.fork (.tip 185) (.tip 1375)) (.tip
    773)) (.fork (.fork (.tip 480) (.tip 1679)) (.tip 1065)))) (.fork (.fork (.fork (.fork (.tip
    115) (.tip 1298)) (.tip 701)) (.fork (.fork (.tip 407) (.tip 1606)) (.tip 987))) (.fork (.fork
    (.fork (.tip 257) (.tip 1454)) (.tip 838)) (.fork (.tip 556) (.tip 1138)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 28) (.tip 1196)) (.tip 612)) (.fork (.fork (.tip 310) (.tip
    1514)) (.tip 896))) (.fork (.fork (.fork (.tip 169) (.tip 1353)) (.tip 756)) (.fork (.fork (.tip
    460) (.tip 1663)) (.tip 1048)))) (.fork (.fork (.fork (.fork (.tip 97) (.tip 1279)) (.tip 685))
    (.fork (.fork (.tip 387) (.tip 1586)) (.tip 969))) (.fork (.fork (.fork (.tip 241) (.tip 1436))
    (.tip 821)) (.fork (.tip 535) (.tip 1117))))) (.fork (.fork (.fork (.fork (.fork (.tip 63) (.tip
    1239)) (.tip 651)) (.fork (.fork (.tip 343) (.tip 1548)) (.tip 929))) (.fork (.fork (.fork (.tip
    205) (.tip 1395)) (.tip 789)) (.fork (.fork (.tip 498) (.tip 1696)) (.tip 1084)))) (.fork (.fork
    (.fork (.fork (.tip 131) (.tip 1314)) (.tip 717)) (.fork (.fork (.tip 426) (.tip 1625)) (.tip
    1009))) (.fork (.fork (.fork (.tip 273) (.tip 1472)) (.tip 855)) (.fork (.tip 576) (.tip
    1158)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 8) (.tip 1170)) (.tip
    589)) (.fork (.fork (.tip 285) (.tip 1486)) (.tip 871))) (.fork (.fork (.fork (.tip 144) (.tip
    1330)) (.tip 729)) (.fork (.fork (.tip 440) (.tip 1639)) (.tip 1026)))) (.fork (.fork (.fork
    (.fork (.tip 77) (.tip 1252)) (.tip 663)) (.fork (.fork (.tip 360) (.tip 1560)) (.tip 945)))
    (.fork (.fork (.fork (.tip 219) (.tip 1411)) (.tip 801)) (.fork (.tip 512) (.tip 1096)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 41) (.tip 1210)) (.tip 626)) (.fork (.fork (.tip 322)
    (.tip 1526)) (.tip 909))) (.fork (.fork (.fork (.tip 181) (.tip 1369)) (.tip 769)) (.fork (.fork
    (.tip 475) (.tip 1675)) (.tip 1061)))) (.fork (.fork (.fork (.fork (.tip 111) (.tip 1294)) (.tip
    697)) (.fork (.fork (.tip 401) (.tip 1600)) (.tip 983))) (.fork (.fork (.fork (.tip 253) (.tip
    1448)) (.tip 833)) (.fork (.tip 552) (.tip 1134)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 24) (.tip 1191)) (.tip 608)) (.fork (.fork (.tip 304) (.tip 1508)) (.tip 892))) (.fork
    (.fork (.fork (.tip 164) (.tip 1348)) (.tip 750)) (.fork (.fork (.tip 456) (.tip 1657)) (.tip
    1044)))) (.fork (.fork (.fork (.fork (.tip 93) (.tip 1273)) (.tip 681)) (.fork (.fork (.tip 382)
    (.tip 1582)) (.tip 963))) (.fork (.fork (.fork (.tip 237) (.tip 1431)) (.tip 817)) (.fork (.tip
    531) (.tip 1112))))) (.fork (.fork (.fork (.fork (.fork (.tip 59) (.tip 1234)) (.tip 647))
    (.fork (.fork (.tip 339) (.tip 1544)) (.tip 925))) (.fork (.fork (.fork (.tip 201) (.tip 1389))
    (.tip 785)) (.fork (.fork (.tip 493) (.tip 1691)) (.tip 1078)))) (.fork (.fork (.fork (.fork
    (.tip 127) (.tip 1310)) (.tip 713)) (.fork (.fork (.tip 422) (.tip 1621)) (.tip 1004))) (.fork
    (.fork (.fork (.tip 269) (.tip 1468)) (.tip 851)) (.fork (.tip 572) (.tip 1154))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 1181)) (.tip 599)) (.fork (.fork (.tip
    294) (.tip 1496)) (.tip 882))) (.fork (.fork (.fork (.tip 153) (.tip 1340)) (.tip 740)) (.fork
    (.fork (.tip 448) (.tip 1647)) (.tip 1035)))) (.fork (.fork (.fork (.fork (.tip 85) (.tip 1263))
    (.tip 673)) (.fork (.fork (.tip 372) (.tip 1571)) (.tip 953))) (.fork (.fork (.fork (.tip 227)
    (.tip 1421)) (.tip 809)) (.fork (.tip 523) (.tip 1104))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 50) (.tip 1222)) (.tip 637)) (.fork (.fork (.tip 330) (.tip 1534)) (.tip 917))) (.fork
    (.fork (.fork (.tip 190) (.tip 1379)) (.tip 777)) (.fork (.fork (.tip 484) (.tip 1683)) (.tip
    1069)))) (.fork (.fork (.fork (.fork (.tip 119) (.tip 1302)) (.tip 705)) (.fork (.fork (.tip
    413) (.tip 1611)) (.tip 993))) (.fork (.fork (.fork (.tip 261) (.tip 1460)) (.tip 843)) (.fork
    (.tip 562) (.tip 1144)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 1200))
    (.tip 618)) (.fork (.fork (.tip 314) (.tip 1518)) (.tip 900))) (.fork (.fork (.fork (.tip 173)
    (.tip 1358)) (.tip 761)) (.fork (.fork (.tip 465) (.tip 1667)) (.tip 1053)))) (.fork (.fork
    (.fork (.fork (.tip 101) (.tip 1284)) (.tip 689)) (.fork (.fork (.tip 392) (.tip 1591)) (.tip
    973))) (.fork (.fork (.fork (.tip 245) (.tip 1440)) (.tip 825)) (.fork (.tip 541) (.tip
    1123))))) (.fork (.fork (.fork (.fork (.fork (.tip 68) (.tip 1243)) (.tip 655)) (.fork (.fork
    (.tip 349) (.tip 1552)) (.tip 934))) (.fork (.fork (.fork (.tip 209) (.tip 1400)) (.tip 793))
    (.fork (.tip 504) (.tip 1088)))) (.fork (.fork (.fork (.fork (.tip 135) (.tip 1320)) (.tip 721))
    (.fork (.fork (.tip 431) (.tip 1629)) (.tip 1015))) (.fork (.fork (.fork (.tip 277) (.tip 1478))
    (.tip 861)) (.fork (.tip 581) (.tip 1162))))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 0) (.tip 14416)) (.fork (.tip 7280) (.tip 21264))) (.fork (.fork (.tip 3744)
    (.tip 17856)) (.tip 10848))) (.fork (.fork (.fork (.tip 1920) (.tip 16209)) (.fork (.tip 8976)
    (.tip 22976))) (.fork (.fork (.tip 5504) (.tip 19536)) (.tip 12720)))) (.fork (.fork (.fork
    (.fork (.tip 960) (.tip 15344)) (.fork (.tip 8112) (.tip 22128))) (.fork (.fork (.tip 4688)
    (.tip 18736)) (.tip 11872))) (.fork (.fork (.fork (.tip 2832) (.tip 17072)) (.tip 9952)) (.fork
    (.fork (.tip 6384) (.tip 20400)) (.tip 13648))))) (.fork (.fork (.fork (.fork (.fork (.tip 480)
    (.tip 14880)) (.fork (.tip 7696) (.tip 21712))) (.fork (.fork (.tip 4256) (.tip 18320)) (.tip
    11360))) (.fork (.fork (.fork (.tip 2368) (.tip 16656)) (.fork (.tip 9440) (.tip 23472))) (.fork
    (.fork (.tip 5904) (.tip 19952)) (.tip 13216)))) (.fork (.fork (.fork (.fork (.tip 1440) (.tip
    15824)) (.fork (.tip 8560) (.tip 22545))) (.fork (.fork (.tip 5136) (.tip 19136)) (.tip 12320)))
    (.fork (.fork (.fork (.tip 3264) (.tip 17456)) (.tip 10417)) (.fork (.fork (.tip 6832) (.tip
    20800)) (.tip 14048)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 240) (.tip 14641))
    (.fork (.tip 7488) (.tip 21488))) (.fork (.fork (.tip 4000) (.tip 18064)) (.tip 11104))) (.fork
    (.fork (.fork (.tip 2160) (.tip 16464)) (.fork (.tip 9216) (.tip 23232))) (.fork (.fork (.tip
    5728) (.tip 19744)) (.tip 12960)))) (.fork (.fork (.fork (.fork (.tip 1184) (.tip 15600)) (.fork
    (.tip 8352) (.tip 22320))) (.fork (.fork (.tip 4944) (.tip 18944)) (.tip 12096))) (.fork (.fork
    (.fork (.tip 3040) (.tip 17233)) (.tip 10208)) (.fork (.fork (.tip 6624) (.tip 20624)) (.tip
    13856))))) (.fork (.fork (.fork (.fork (.fork (.tip 721) (.tip 15136)) (.fork (.tip 7889) (.tip
    21904))) (.fork (.fork (.tip 4464) (.tip 18513)) (.tip 11616))) (.fork (.fork (.fork (.tip 2592)
    (.tip 16880)) (.tip 9696)) (.fork (.fork (.tip 6129) (.tip 20160)) (.tip 13408)))) (.fork (.fork
    (.fork (.fork (.tip 1664) (.tip 16016)) (.fork (.tip 8784) (.tip 22784))) (.fork (.fork (.tip
    5312) (.tip 19344)) (.tip 12497))) (.fork (.fork (.fork (.tip 3488) (.tip 17649)) (.tip 10624))
    (.fork (.fork (.tip 7057) (.tip 21008)) (.tip 14240))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 112) (.tip 14528)) (.fork (.tip 7376) (.tip 21360))) (.fork (.fork (.tip
    3872) (.tip 17952)) (.tip 10976))) (.fork (.fork (.fork (.tip 2048) (.tip 16336)) (.fork (.tip
    9088) (.tip 23104))) (.fork (.fork (.tip 5616) (.tip 19616)) (.tip 12832)))) (.fork (.fork
    (.fork (.fork (.tip 1056) (.tip 15472)) (.fork (.tip 8224) (.tip 22208))) (.fork (.fork (.tip
    4816) (.tip 18848)) (.tip 11968))) (.fork (.fork (.fork (.tip 2912) (.tip 17152)) (.tip 10080))
    (.fork (.fork (.tip 6512) (.tip 20496)) (.tip 13728))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 608) (.tip 15008)) (.fork (.tip 7792) (.tip 21792))) (.fork (.fork (.tip 4352) (.tip
    18416)) (.tip 11488))) (.fork (.fork (.fork (.tip 2464) (.tip 16753)) (.tip 9568)) (.fork (.fork
    (.tip 6032) (.tip 20080)) (.tip 13312)))) (.fork (.fork (.fork (.fork (.tip 1552) (.tip 15920))
    (.fork (.tip 8657) (.tip 22656))) (.fork (.fork (.tip 5232) (.tip 19232)) (.tip 12416))) (.fork
    (.fork (.fork (.tip 3360) (.tip 17568)) (.tip 10544)) (.fork (.fork (.tip 6960) (.tip 20881))
    (.tip 14129)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 368) (.tip 14768)) (.fork
    (.tip 7601) (.tip 21616))) (.fork (.fork (.tip 4128) (.tip 18192)) (.tip 11232))) (.fork (.fork
    (.fork (.tip 2272) (.tip 16560)) (.fork (.tip 9329) (.tip 23360))) (.fork (.fork (.tip 5809)
    (.tip 19840)) (.tip 13088)))) (.fork (.fork (.fork (.fork (.tip 1312) (.tip 15728)) (.fork (.tip
    8433) (.tip 22432))) (.fork (.fork (.tip 5041) (.tip 19040)) (.tip 12209))) (.fork (.fork (.fork
    (.tip 3136) (.tip 17344)) (.tip 10336)) (.fork (.fork (.tip 6720) (.tip 20720)) (.tip 13952)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 832) (.tip 15232)) (.fork (.tip 7984) (.tip 22001)))
    (.fork (.fork (.tip 4560) (.tip 18608)) (.tip 11744))) (.fork (.fork (.fork (.tip 2720) (.tip
    16977)) (.tip 9824)) (.fork (.fork (.tip 6256) (.tip 20272)) (.tip 13536)))) (.fork (.fork
    (.fork (.fork (.tip 1792) (.tip 16112)) (.fork (.tip 8881) (.tip 22880))) (.fork (.fork (.tip
    5424) (.tip 19440)) (.tip 12608))) (.fork (.fork (.fork (.tip 3616) (.tip 17760)) (.tip 10720))
    (.fork (.fork (.tip 7152) (.tip 21136)) (.tip 14321)))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 64) (.tip 14480)) (.fork (.tip 7328) (.tip 21312))) (.fork (.fork
    (.tip 3808) (.tip 17904)) (.tip 10912))) (.fork (.fork (.fork (.tip 1984) (.tip 16272)) (.fork
    (.tip 9040) (.tip 23040))) (.fork (.fork (.tip 5568) (.tip 19569)) (.tip 12784)))) (.fork (.fork
    (.fork (.fork (.tip 1008) (.tip 15408)) (.fork (.tip 8160) (.tip 22161))) (.fork (.fork (.tip
    4752) (.tip 18800)) (.tip 11921))) (.fork (.fork (.fork (.tip 2865) (.tip 17105)) (.tip 10016))
    (.fork (.fork (.tip 6448) (.tip 20433)) (.tip 13681))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 544) (.tip 14944)) (.fork (.tip 7729) (.tip 21745))) (.fork (.fork (.tip 4305) (.tip
    18368)) (.tip 11424))) (.fork (.fork (.fork (.tip 2416) (.tip 16720)) (.tip 9504)) (.fork (.fork
    (.tip 5968) (.tip 20016)) (.tip 13265)))) (.fork (.fork (.fork (.fork (.tip 1504) (.tip 15872))
    (.fork (.tip 8624) (.tip 22592))) (.fork (.fork (.tip 5184) (.tip 19185)) (.tip 12368))) (.fork
    (.fork (.fork (.tip 3313) (.tip 17520)) (.tip 10480)) (.fork (.fork (.tip 6896) (.tip 20848))
    (.tip 14096)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 304) (.tip 14704)) (.fork
    (.tip 7552) (.tip 21552))) (.fork (.fork (.tip 4064) (.tip 18128)) (.tip 11168))) (.fork (.fork
    (.fork (.tip 2224) (.tip 16512)) (.fork (.tip 9280) (.tip 23296))) (.fork (.fork (.tip 5776)
    (.tip 19792)) (.tip 13024)))) (.fork (.fork (.fork (.fork (.tip 1248) (.tip 15664)) (.fork (.tip
    8400) (.tip 22368))) (.fork (.fork (.tip 4992) (.tip 18992)) (.tip 12160))) (.fork (.fork (.fork
    (.tip 3088) (.tip 17280)) (.tip 10272)) (.fork (.fork (.tip 6672) (.tip 20672)) (.tip 13904)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 768) (.tip 15185)) (.fork (.tip 7936) (.tip 21968)))
    (.fork (.fork (.tip 4497) (.tip 18560)) (.tip 11680))) (.fork (.fork (.fork (.tip 2656) (.tip
    16944)) (.tip 9760)) (.fork (.fork (.tip 6192) (.tip 20208)) (.tip 13472)))) (.fork (.fork
    (.fork (.fork (.tip 1728) (.tip 16064)) (.fork (.tip 8848) (.tip 22833))) (.fork (.fork (.tip
    5360) (.tip 19392)) (.tip 12560))) (.fork (.fork (.fork (.tip 3552) (.tip 17712)) (.tip 10672))
    (.fork (.fork (.tip 7104) (.tip 21072)) (.tip 14288))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 176) (.tip 14592)) (.fork (.tip 7424) (.tip 21424))) (.fork (.fork (.tip
    3936) (.tip 18000)) (.tip 11040))) (.fork (.fork (.fork (.tip 2112) (.tip 16400)) (.fork (.tip
    9152) (.tip 23168))) (.fork (.fork (.tip 5664) (.tip 19680)) (.tip 12896)))) (.fork (.fork
    (.fork (.fork (.tip 1120) (.tip 15536)) (.fork (.tip 8288) (.tip 22272))) (.fork (.fork (.tip
    4880) (.tip 18896)) (.tip 12032))) (.fork (.fork (.fork (.tip 2976) (.tip 17200)) (.tip 10144))
    (.fork (.fork (.tip 6576) (.tip 20560)) (.tip 13792))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 672) (.tip 15072)) (.fork (.tip 7856) (.tip 21840))) (.fork (.fork (.tip 4416) (.tip
    18480)) (.tip 11552))) (.fork (.fork (.fork (.tip 2528) (.tip 16816)) (.tip 9632)) (.fork (.fork
    (.tip 6096) (.tip 20113)) (.tip 13360)))) (.fork (.fork (.fork (.fork (.tip 1600) (.tip 15953))
    (.fork (.tip 8720) (.tip 22720))) (.fork (.fork (.tip 5265) (.tip 19296)) (.tip 12464))) (.fork
    (.fork (.fork (.tip 3424) (.tip 17616)) (.tip 10577)) (.fork (.fork (.tip 7008) (.tip 20944))
    (.tip 14192)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 432) (.tip 14816)) (.fork
    (.tip 7648) (.tip 21664))) (.fork (.fork (.tip 4192) (.tip 18256)) (.tip 11296))) (.fork (.fork
    (.fork (.tip 2320) (.tip 16608)) (.fork (.tip 9376) (.tip 23424))) (.fork (.fork (.tip 5856)
    (.tip 19888)) (.tip 13152)))) (.fork (.fork (.fork (.fork (.tip 1376) (.tip 15776)) (.fork (.tip
    8496) (.tip 22496))) (.fork (.fork (.tip 5088) (.tip 19088)) (.tip 12256))) (.fork (.fork (.fork
    (.tip 3200) (.tip 17393)) (.tip 10384)) (.fork (.fork (.tip 6769) (.tip 20753)) (.tip 14001)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 896) (.tip 15280)) (.fork (.tip 8048) (.tip 22064)))
    (.fork (.fork (.tip 4624) (.tip 18672)) (.tip 11808))) (.fork (.fork (.fork (.tip 2769) (.tip
    17024)) (.tip 9888)) (.fork (.fork (.tip 6320) (.tip 20336)) (.tip 13600)))) (.fork (.fork
    (.fork (.fork (.tip 1856) (.tip 16176)) (.fork (.tip 8928) (.tip 22928))) (.fork (.fork (.tip
    5457) (.tip 19488)) (.tip 12656))) (.fork (.fork (.fork (.tip 3680) (.tip 17808)) (.tip 10784))
    (.fork (.fork (.tip 7216) (.tip 21200)) (.tip 14368))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 32) (.tip 14448)) (.fork (.tip 7312) (.tip 21296))) (.fork
    (.fork (.tip 3776) (.tip 17873)) (.tip 10880))) (.fork (.fork (.fork (.tip 1952) (.tip 16240))
    (.fork (.tip 9008) (.tip 23008))) (.fork (.fork (.tip 5536) (.tip 19552)) (.tip 12752)))) (.fork
    (.fork (.fork (.fork (.tip 977) (.tip 15376)) (.fork (.tip 8144) (.tip 22144))) (.fork (.fork
    (.tip 4720) (.tip 18768)) (.tip 11904))) (.fork (.fork (.fork (.tip 2848) (.tip 17088)) (.tip
    9984)) (.fork (.fork (.tip 6416) (.tip 20416)) (.tip 13664))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 512) (.tip 14912)) (.fork (.tip 7712) (.tip 21728))) (.fork (.fork (.tip 4288)
    (.tip 18352)) (.tip 11392))) (.fork (.fork (.fork (.tip 2385) (.tip 16688)) (.tip 9472)) (.fork
    (.fork (.tip 5936) (.tip 19984)) (.tip 13248)))) (.fork (.fork (.fork (.fork (.tip 1472) (.tip
    15840)) (.fork (.tip 8592) (.tip 22576))) (.fork (.fork (.tip 5168) (.tip 19168)) (.tip 12337)))
    (.fork (.fork (.fork (.tip 3296) (.tip 17488)) (.tip 10448)) (.fork (.fork (.tip 6864) (.tip
    20817)) (.tip 14065)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 272) (.tip 14672))
    (.fork (.tip 7520) (.tip 21520))) (.fork (.fork (.tip 4032) (.tip 18096)) (.tip 11136))) (.fork
    (.fork (.fork (.tip 2192) (.tip 16496)) (.fork (.tip 9248) (.tip 23264))) (.fork (.fork (.tip
    5745) (.tip 19761)) (.tip 12992)))) (.fork (.fork (.fork (.fork (.tip 1216) (.tip 15632)) (.fork
    (.tip 8369) (.tip 22336))) (.fork (.fork (.tip 4960) (.tip 18961)) (.tip 12128))) (.fork (.fork
    (.fork (.tip 3057) (.tip 17264)) (.tip 10240)) (.fork (.fork (.tip 6641) (.tip 20656)) (.tip
    13873))))) (.fork (.fork (.fork (.fork (.fork (.tip 752) (.tip 15168)) (.fork (.tip 7920) (.tip
    21936))) (.fork (.fork (.tip 4480) (.tip 18544)) (.tip 11648))) (.fork (.fork (.fork (.tip 2624)
    (.tip 16912)) (.tip 9728)) (.fork (.fork (.tip 6160) (.tip 20177)) (.tip 13440)))) (.fork (.fork
    (.fork (.fork (.tip 1696) (.tip 16048)) (.fork (.tip 8816) (.tip 22816))) (.fork (.fork (.tip
    5329) (.tip 19360)) (.tip 12528))) (.fork (.fork (.fork (.tip 3520) (.tip 17680)) (.tip 10641))
    (.fork (.fork (.tip 7088) (.tip 21040)) (.tip 14257))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 144) (.tip 14560)) (.fork (.tip 7392) (.tip 21392))) (.fork (.fork (.tip
    3904) (.tip 17969)) (.tip 11008))) (.fork (.fork (.fork (.tip 2080) (.tip 16368)) (.fork (.tip
    9120) (.tip 23136))) (.fork (.fork (.tip 5632) (.tip 19648)) (.tip 12864)))) (.fork (.fork
    (.fork (.fork (.tip 1088) (.tip 15504)) (.fork (.tip 8256) (.tip 22240))) (.fork (.fork (.tip
    4848) (.tip 18865)) (.tip 12000))) (.fork (.fork (.fork (.tip 2944) (.tip 17169)) (.tip 10112))
    (.fork (.fork (.tip 6544) (.tip 20528)) (.tip 13760))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 640) (.tip 15040)) (.fork (.tip 7824) (.tip 21809))) (.fork (.fork (.tip 4384) (.tip
    18448)) (.tip 11520))) (.fork (.fork (.fork (.tip 2496) (.tip 16784)) (.tip 9600)) (.fork (.fork
    (.tip 6064) (.tip 20096)) (.tip 13329)))) (.fork (.fork (.fork (.fork (.tip 1568) (.tip 15936))
    (.fork (.tip 8688) (.tip 22688))) (.fork (.fork (.tip 5248) (.tip 19264)) (.tip 12433))) (.fork
    (.fork (.fork (.tip 3392) (.tip 17585)) (.tip 10560)) (.fork (.fork (.tip 6992) (.tip 20912))
    (.tip 14160)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 400) (.tip 14800)) (.fork
    (.tip 7632) (.tip 21648))) (.fork (.fork (.tip 4160) (.tip 18224)) (.tip 11264))) (.fork (.fork
    (.fork (.tip 2289) (.tip 16592)) (.fork (.tip 9360) (.tip 23392))) (.fork (.fork (.tip 5840)
    (.tip 19857)) (.tip 13120)))) (.fork (.fork (.fork (.fork (.tip 1344) (.tip 15760)) (.fork (.tip
    8464) (.tip 22464))) (.fork (.fork (.tip 5072) (.tip 19057)) (.tip 12240))) (.fork (.fork (.fork
    (.tip 3168) (.tip 17376)) (.tip 10353)) (.fork (.fork (.tip 6752) (.tip 20736)) (.tip 13984)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 864) (.tip 15249)) (.fork (.tip 8016) (.tip 22032)))
    (.fork (.fork (.tip 4592) (.tip 18640)) (.tip 11776))) (.fork (.fork (.fork (.tip 2752) (.tip
    17008)) (.tip 9856)) (.fork (.fork (.tip 6288) (.tip 20304)) (.tip 13568)))) (.fork (.fork
    (.fork (.fork (.tip 1824) (.tip 16144)) (.fork (.tip 8912) (.tip 22897))) (.fork (.fork (.tip
    5440) (.tip 19472)) (.tip 12625))) (.fork (.fork (.fork (.tip 3648) (.tip 17777)) (.tip 10752))
    (.fork (.fork (.tip 7184) (.tip 21168)) (.tip 14352)))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 81) (.tip 14512)) (.fork (.tip 7345) (.tip 21329))) (.fork (.fork
    (.tip 3840) (.tip 17920)) (.tip 10944))) (.fork (.fork (.fork (.tip 2016) (.tip 16304)) (.fork
    (.tip 9056) (.tip 23072))) (.fork (.fork (.tip 5585) (.tip 19600)) (.tip 12800)))) (.fork (.fork
    (.fork (.fork (.tip 1024) (.tip 15440)) (.fork (.tip 8192) (.tip 22192))) (.fork (.fork (.tip
    4784) (.tip 18816)) (.tip 11952))) (.fork (.fork (.fork (.tip 2896) (.tip 17136)) (.tip 10048))
    (.fork (.fork (.tip 6480) (.tip 20464)) (.tip 13712))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 576) (.tip 14976)) (.fork (.tip 7760) (.tip 21776))) (.fork (.fork (.tip 4336) (.tip
    18385)) (.tip 11456))) (.fork (.fork (.fork (.tip 2432) (.tip 16736)) (.tip 9536)) (.fork (.fork
    (.tip 6000) (.tip 20048)) (.tip 13296)))) (.fork (.fork (.fork (.fork (.tip 1521) (.tip 15889))
    (.fork (.tip 8640) (.tip 22624))) (.fork (.fork (.tip 5201) (.tip 19216)) (.tip 12384))) (.fork
    (.fork (.fork (.tip 3344) (.tip 17552)) (.tip 10512)) (.fork (.fork (.tip 6928) (.tip 20864))
    (.tip 14112)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 336) (.tip 14736)) (.fork
    (.tip 7584) (.tip 21584))) (.fork (.fork (.tip 4096) (.tip 18160)) (.tip 11200))) (.fork (.fork
    (.fork (.tip 2256) (.tip 16529)) (.fork (.tip 9312) (.tip 23328))) (.fork (.fork (.tip 5792)
    (.tip 19808)) (.tip 13056)))) (.fork (.fork (.fork (.fork (.tip 1280) (.tip 15696)) (.fork (.tip
    8416) (.tip 22400))) (.fork (.fork (.tip 5024) (.tip 19024)) (.tip 12192))) (.fork (.fork (.fork
    (.tip 3104) (.tip 17312)) (.tip 10304)) (.fork (.fork (.tip 6704) (.tip 20689)) (.tip 13920)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 800) (.tip 15216)) (.fork (.tip 7953) (.tip 21984)))
    (.fork (.fork (.tip 4528) (.tip 18577)) (.tip 11712))) (.fork (.fork (.fork (.tip 2688) (.tip
    16960)) (.tip 9792)) (.fork (.fork (.tip 6224) (.tip 20240)) (.tip 13504)))) (.fork (.fork
    (.fork (.fork (.tip 1760) (.tip 16081)) (.fork (.tip 8864) (.tip 22864))) (.fork (.fork (.tip
    5392) (.tip 19409)) (.tip 12592))) (.fork (.fork (.fork (.tip 3584) (.tip 17728)) (.tip 10688))
    (.fork (.fork (.tip 7121) (.tip 21104)) (.tip 14304))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 208) (.tip 14624)) (.fork (.tip 7456) (.tip 21456))) (.fork (.fork (.tip
    3968) (.tip 18032)) (.tip 11072))) (.fork (.fork (.fork (.tip 2129) (.tip 16432)) (.fork (.tip
    9184) (.tip 23200))) (.fork (.fork (.tip 5696) (.tip 19712)) (.tip 12928)))) (.fork (.fork
    (.fork (.fork (.tip 1152) (.tip 15568)) (.fork (.tip 8320) (.tip 22289))) (.fork (.fork (.tip
    4912) (.tip 18928)) (.tip 12064))) (.fork (.fork (.fork (.tip 3008) (.tip 17216)) (.tip 10176))
    (.fork (.fork (.tip 6608) (.tip 20592)) (.tip 13824))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 704) (.tip 15104)) (.fork (.tip 7872) (.tip 21872))) (.fork (.fork (.tip 4433) (.tip
    18496)) (.tip 11584))) (.fork (.fork (.fork (.tip 2560) (.tip 16848)) (.tip 9664)) (.fork (.fork
    (.tip 6112) (.tip 20144)) (.tip 13376)))) (.fork (.fork (.fork (.fork (.tip 1632) (.tip 15984))
    (.fork (.tip 8752) (.tip 22752))) (.fork (.fork (.tip 5296) (.tip 19313)) (.tip 12480))) (.fork
    (.fork (.fork (.tip 3456) (.tip 17632)) (.tip 10608)) (.fork (.fork (.tip 7040) (.tip 20976))
    (.tip 14224)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 464) (.tip 14848)) (.fork
    (.tip 7665) (.tip 21681))) (.fork (.fork (.tip 4224) (.tip 18288)) (.tip 11328))) (.fork (.fork
    (.fork (.tip 2352) (.tip 16625)) (.fork (.tip 9408) (.tip 23441))) (.fork (.fork (.tip 5873)
    (.tip 19920)) (.tip 13184)))) (.fork (.fork (.fork (.fork (.tip 1408) (.tip 15793)) (.fork (.tip
    8528) (.tip 22528))) (.fork (.fork (.tip 5105) (.tip 19104)) (.tip 12288))) (.fork (.fork (.fork
    (.tip 3232) (.tip 17424)) (.tip 10400)) (.fork (.fork (.tip 6800) (.tip 20784)) (.tip 14032)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 928) (.tip 15312)) (.fork (.tip 8080) (.tip 22096)))
    (.fork (.fork (.tip 4656) (.tip 18704)) (.tip 11840))) (.fork (.fork (.fork (.tip 2800) (.tip
    17041)) (.tip 9920)) (.fork (.fork (.tip 6352) (.tip 20368)) (.tip 13617)))) (.fork (.fork
    (.fork (.fork (.tip 1888) (.tip 16192)) (.fork (.tip 8945) (.tip 22944))) (.fork (.fork (.tip
    5488) (.tip 19505)) (.tip 12688))) (.fork (.fork (.fork (.tip 3712) (.tip 17824)) (.tip 10816))
    (.fork (.fork (.tip 7248) (.tip 21232)) (.tip 14385)))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 14432)) (.fork (.tip 7296) (.tip 21280)))
    (.fork (.fork (.tip 3760) (.tip 17872)) (.tip 10864))) (.fork (.fork (.fork (.tip 1936) (.tip
    16224)) (.fork (.tip 8992) (.tip 22992))) (.fork (.fork (.tip 5520) (.tip 19537)) (.tip
    12736)))) (.fork (.fork (.fork (.fork (.tip 976) (.tip 15360)) (.fork (.tip 8128) (.tip 22129)))
    (.fork (.fork (.tip 4704) (.tip 18752)) (.tip 11888))) (.fork (.fork (.fork (.tip 2833) (.tip
    17073)) (.tip 9968)) (.fork (.fork (.tip 6400) (.tip 20401)) (.tip 13649))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 496) (.tip 14896)) (.fork (.tip 7697) (.tip 21713))) (.fork (.fork
    (.tip 4272) (.tip 18336)) (.tip 11376))) (.fork (.fork (.fork (.tip 2384) (.tip 16672)) (.fork
    (.tip 9456) (.tip 23473))) (.fork (.fork (.tip 5920) (.tip 19968)) (.tip 13232)))) (.fork (.fork
    (.fork (.fork (.tip 1456) (.tip 15825)) (.fork (.tip 8576) (.tip 22560))) (.fork (.fork (.tip
    5152) (.tip 19152)) (.tip 12336))) (.fork (.fork (.fork (.tip 3280) (.tip 17472)) (.tip 10432))
    (.fork (.fork (.tip 6848) (.tip 20816)) (.tip 14064)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 256) (.tip 14656)) (.fork (.tip 7504) (.tip 21504))) (.fork (.fork (.tip 4016)
    (.tip 18080)) (.tip 11120))) (.fork (.fork (.fork (.tip 2176) (.tip 16480)) (.fork (.tip 9232)
    (.tip 23248))) (.fork (.fork (.tip 5744) (.tip 19760)) (.tip 12976)))) (.fork (.fork (.fork
    (.fork (.tip 1200) (.tip 15616)) (.fork (.tip 8368) (.tip 22321))) (.fork (.fork (.tip 4945)
    (.tip 18960)) (.tip 12112))) (.fork (.fork (.fork (.tip 3056) (.tip 17248)) (.tip 10224)) (.fork
    (.fork (.tip 6640) (.tip 20640)) (.tip 13872))))) (.fork (.fork (.fork (.fork (.fork (.tip 736)
    (.tip 15152)) (.fork (.tip 7904) (.tip 21920))) (.fork (.fork (.tip 4465) (.tip 18528)) (.tip
    11632))) (.fork (.fork (.fork (.tip 2608) (.tip 16896)) (.tip 9712)) (.fork (.fork (.tip 6144)
    (.tip 20176)) (.tip 13424)))) (.fork (.fork (.fork (.fork (.tip 1680) (.tip 16032)) (.fork (.tip
    8800) (.tip 22800))) (.fork (.fork (.tip 5328) (.tip 19345)) (.tip 12512))) (.fork (.fork (.fork
    (.tip 3504) (.tip 17664)) (.tip 10640)) (.fork (.fork (.tip 7072) (.tip 21024)) (.tip
    14256))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 128) (.tip 14544)) (.fork
    (.tip 7377) (.tip 21376))) (.fork (.fork (.tip 3888) (.tip 17968)) (.tip 10992))) (.fork (.fork
    (.fork (.tip 2064) (.tip 16352)) (.fork (.tip 9104) (.tip 23120))) (.fork (.fork (.tip 5617)
    (.tip 19632)) (.tip 12848)))) (.fork (.fork (.fork (.fork (.tip 1072) (.tip 15488)) (.fork (.tip
    8240) (.tip 22224))) (.fork (.fork (.tip 4832) (.tip 18864)) (.tip 11984))) (.fork (.fork (.fork
    (.tip 2928) (.tip 17168)) (.tip 10096)) (.fork (.fork (.tip 6528) (.tip 20512)) (.tip 13744)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 624) (.tip 15024)) (.fork (.tip 7808) (.tip 21808)))
    (.fork (.fork (.tip 4368) (.tip 18432)) (.tip 11504))) (.fork (.fork (.fork (.tip 2480) (.tip
    16768)) (.tip 9584)) (.fork (.fork (.tip 6048) (.tip 20081)) (.tip 13328)))) (.fork (.fork
    (.fork (.fork (.tip 1553) (.tip 15921)) (.fork (.tip 8672) (.tip 22672))) (.fork (.fork (.tip
    5233) (.tip 19248)) (.tip 12432))) (.fork (.fork (.fork (.tip 3376) (.tip 17584)) (.tip 10545))
    (.fork (.fork (.tip 6976) (.tip 20896)) (.tip 14144)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 384) (.tip 14784)) (.fork (.tip 7616) (.tip 21632))) (.fork (.fork (.tip 4144)
    (.tip 18208)) (.tip 11248))) (.fork (.fork (.fork (.tip 2288) (.tip 16576)) (.fork (.tip 9344)
    (.tip 23376))) (.fork (.fork (.tip 5824) (.tip 19856)) (.tip 13104)))) (.fork (.fork (.fork
    (.fork (.tip 1328) (.tip 15744)) (.fork (.tip 8448) (.tip 22448))) (.fork (.fork (.tip 5056)
    (.tip 19056)) (.tip 12224))) (.fork (.fork (.fork (.tip 3152) (.tip 17360)) (.tip 10352)) (.fork
    (.fork (.tip 6736) (.tip 20721)) (.tip 13968))))) (.fork (.fork (.fork (.fork (.fork (.tip 848)
    (.tip 15248)) (.fork (.tip 8000) (.tip 22016))) (.fork (.fork (.tip 4576) (.tip 18624)) (.tip
    11760))) (.fork (.fork (.fork (.tip 2736) (.tip 16992)) (.tip 9840)) (.fork (.fork (.tip 6272)
    (.tip 20288)) (.tip 13552)))) (.fork (.fork (.fork (.fork (.tip 1808) (.tip 16128)) (.fork (.tip
    8896) (.tip 22896))) (.fork (.fork (.tip 5425) (.tip 19456)) (.tip 12624))) (.fork (.fork (.fork
    (.tip 3632) (.tip 17776)) (.tip 10736)) (.fork (.fork (.tip 7168) (.tip 21152)) (.tip
    14336)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 14496))
    (.fork (.tip 7344) (.tip 21328))) (.fork (.fork (.tip 3824) (.tip 17905)) (.tip 10928))) (.fork
    (.fork (.fork (.tip 2000) (.tip 16288)) (.fork (.tip 9041) (.tip 23056))) (.fork (.fork (.tip
    5584) (.tip 19584)) (.tip 12785)))) (.fork (.fork (.fork (.fork (.tip 1009) (.tip 15424)) (.fork
    (.tip 8176) (.tip 22176))) (.fork (.fork (.tip 4768) (.tip 18801)) (.tip 11936))) (.fork (.fork
    (.fork (.tip 2880) (.tip 17120)) (.tip 10032)) (.fork (.fork (.tip 6464) (.tip 20448)) (.tip
    13696))))) (.fork (.fork (.fork (.fork (.fork (.tip 560) (.tip 14960)) (.fork (.tip 7744) (.tip
    21760))) (.fork (.fork (.tip 4320) (.tip 18384)) (.tip 11440))) (.fork (.fork (.fork (.tip 2417)
    (.tip 16721)) (.tip 9520)) (.fork (.fork (.tip 5984) (.tip 20032)) (.tip 13280)))) (.fork (.fork
    (.fork (.fork (.tip 1520) (.tip 15888)) (.fork (.tip 8625) (.tip 22608))) (.fork (.fork (.tip
    5200) (.tip 19200)) (.tip 12369))) (.fork (.fork (.fork (.tip 3328) (.tip 17536)) (.tip 10496))
    (.fork (.fork (.tip 6912) (.tip 20849)) (.tip 14097)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 320) (.tip 14720)) (.fork (.tip 7568) (.tip 21568))) (.fork (.fork (.tip 4080)
    (.tip 18144)) (.tip 11184))) (.fork (.fork (.fork (.tip 2240) (.tip 16528)) (.fork (.tip 9296)
    (.tip 23312))) (.fork (.fork (.tip 5777) (.tip 19793)) (.tip 13040)))) (.fork (.fork (.fork
    (.fork (.tip 1264) (.tip 15680)) (.fork (.tip 8401) (.tip 22384))) (.fork (.fork (.tip 5008)
    (.tip 19008)) (.tip 12176))) (.fork (.fork (.fork (.tip 3089) (.tip 17296)) (.tip 10288)) (.fork
    (.fork (.tip 6688) (.tip 20688)) (.tip 13905))))) (.fork (.fork (.fork (.fork (.fork (.tip 784)
    (.tip 15200)) (.fork (.tip 7952) (.tip 21969))) (.fork (.fork (.tip 4512) (.tip 18576)) (.tip
    11696))) (.fork (.fork (.fork (.tip 2672) (.tip 16945)) (.tip 9776)) (.fork (.fork (.tip 6208)
    (.tip 20224)) (.tip 13488)))) (.fork (.fork (.fork (.fork (.tip 1744) (.tip 16080)) (.fork (.tip
    8849) (.tip 22848))) (.fork (.fork (.tip 5376) (.tip 19408)) (.tip 12576))) (.fork (.fork (.fork
    (.tip 3568) (.tip 17713)) (.tip 10673)) (.fork (.fork (.tip 7120) (.tip 21088)) (.tip
    14289))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 192) (.tip 14608)) (.fork
    (.tip 7440) (.tip 21440))) (.fork (.fork (.tip 3952) (.tip 18016)) (.tip 11056))) (.fork (.fork
    (.fork (.tip 2128) (.tip 16416)) (.fork (.tip 9168) (.tip 23184))) (.fork (.fork (.tip 5680)
    (.tip 19696)) (.tip 12912)))) (.fork (.fork (.fork (.fork (.tip 1136) (.tip 15552)) (.fork (.tip
    8304) (.tip 22288))) (.fork (.fork (.tip 4896) (.tip 18912)) (.tip 12048))) (.fork (.fork (.fork
    (.tip 2992) (.tip 17201)) (.tip 10160)) (.fork (.fork (.tip 6592) (.tip 20576)) (.tip 13808)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 688) (.tip 15088)) (.fork (.tip 7857) (.tip 21856)))
    (.fork (.fork (.tip 4432) (.tip 18481)) (.tip 11568))) (.fork (.fork (.fork (.tip 2544) (.tip
    16832)) (.tip 9648)) (.fork (.fork (.tip 6097) (.tip 20128)) (.tip 13361)))) (.fork (.fork
    (.fork (.fork (.tip 1616) (.tip 15968)) (.fork (.tip 8736) (.tip 22736))) (.fork (.fork (.tip
    5280) (.tip 19312)) (.tip 12465))) (.fork (.fork (.fork (.tip 3440) (.tip 17617)) (.tip 10592))
    (.fork (.fork (.tip 7024) (.tip 20960)) (.tip 14208)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 448) (.tip 14832)) (.fork (.tip 7664) (.tip 21680))) (.fork (.fork (.tip 4208)
    (.tip 18272)) (.tip 11312))) (.fork (.fork (.fork (.tip 2336) (.tip 16624)) (.fork (.tip 9392)
    (.tip 23440))) (.fork (.fork (.tip 5872) (.tip 19904)) (.tip 13168)))) (.fork (.fork (.fork
    (.fork (.tip 1392) (.tip 15792)) (.fork (.tip 8512) (.tip 22512))) (.fork (.fork (.tip 5104)
    (.tip 19089)) (.tip 12272))) (.fork (.fork (.fork (.tip 3216) (.tip 17408)) (.tip 10385)) (.fork
    (.fork (.tip 6784) (.tip 20768)) (.tip 14016))))) (.fork (.fork (.fork (.fork (.fork (.tip 912)
    (.tip 15296)) (.fork (.tip 8064) (.tip 22080))) (.fork (.fork (.tip 4640) (.tip 18688)) (.tip
    11824))) (.fork (.fork (.fork (.tip 2784) (.tip 17040)) (.tip 9904)) (.fork (.fork (.tip 6336)
    (.tip 20352)) (.tip 13616)))) (.fork (.fork (.fork (.fork (.tip 1872) (.tip 16177)) (.fork (.tip
    8944) (.tip 22929))) (.fork (.fork (.tip 5472) (.tip 19504)) (.tip 12672))) (.fork (.fork (.fork
    (.tip 3696) (.tip 17809)) (.tip 10800)) (.fork (.fork (.tip 7232) (.tip 21216)) (.tip
    14384))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip
    14464)) (.fork (.tip 7313) (.tip 21297))) (.fork (.fork (.tip 3792) (.tip 17888)) (.tip 10896)))
    (.fork (.fork (.fork (.tip 1968) (.tip 16256)) (.fork (.tip 9024) (.tip 23024))) (.fork (.fork
    (.tip 5552) (.tip 19568)) (.tip 12768)))) (.fork (.fork (.fork (.fork (.tip 992) (.tip 15392))
    (.fork (.tip 8145) (.tip 22160))) (.fork (.fork (.tip 4736) (.tip 18784)) (.tip 11920))) (.fork
    (.fork (.fork (.tip 2864) (.tip 17104)) (.tip 10000)) (.fork (.fork (.tip 6432) (.tip 20432))
    (.tip 13680))))) (.fork (.fork (.fork (.fork (.fork (.tip 528) (.tip 14928)) (.fork (.tip 7728)
    (.tip 21744))) (.fork (.fork (.tip 4304) (.tip 18353)) (.tip 11408))) (.fork (.fork (.fork (.tip
    2400) (.tip 16704)) (.tip 9488)) (.fork (.fork (.tip 5952) (.tip 20000)) (.tip 13264)))) (.fork
    (.fork (.fork (.fork (.tip 1488) (.tip 15856)) (.fork (.tip 8608) (.tip 22577))) (.fork (.fork
    (.tip 5169) (.tip 19184)) (.tip 12352))) (.fork (.fork (.fork (.tip 3312) (.tip 17504)) (.tip
    10464)) (.fork (.fork (.tip 6880) (.tip 20832)) (.tip 14080)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 288) (.tip 14688)) (.fork (.tip 7536) (.tip 21536))) (.fork (.fork (.tip
    4048) (.tip 18112)) (.tip 11152))) (.fork (.fork (.fork (.tip 2208) (.tip 16497)) (.fork (.tip
    9264) (.tip 23280))) (.fork (.fork (.tip 5760) (.tip 19776)) (.tip 13008)))) (.fork (.fork
    (.fork (.fork (.tip 1232) (.tip 15648)) (.fork (.tip 8384) (.tip 22352))) (.fork (.fork (.tip
    4976) (.tip 18976)) (.tip 12144))) (.fork (.fork (.fork (.tip 3072) (.tip 17265)) (.tip 10256))
    (.fork (.fork (.tip 6656) (.tip 20657)) (.tip 13888))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 753) (.tip 15184)) (.fork (.tip 7921) (.tip 21952))) (.fork (.fork (.tip 4496) (.tip
    18545)) (.tip 11664))) (.fork (.fork (.fork (.tip 2640) (.tip 16928)) (.tip 9744)) (.fork (.fork
    (.tip 6176) (.tip 20192)) (.tip 13456)))) (.fork (.fork (.fork (.fork (.tip 1712) (.tip 16049))
    (.fork (.tip 8832) (.tip 22832))) (.fork (.fork (.tip 5344) (.tip 19376)) (.tip 12544))) (.fork
    (.fork (.fork (.tip 3536) (.tip 17696)) (.tip 10656)) (.fork (.fork (.tip 7089) (.tip 21056))
    (.tip 14272))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip 14576))
    (.fork (.tip 7408) (.tip 21408))) (.fork (.fork (.tip 3920) (.tip 17984)) (.tip 11024))) (.fork
    (.fork (.fork (.tip 2096) (.tip 16384)) (.fork (.tip 9136) (.tip 23152))) (.fork (.fork (.tip
    5648) (.tip 19664)) (.tip 12880)))) (.fork (.fork (.fork (.fork (.tip 1104) (.tip 15520)) (.fork
    (.tip 8272) (.tip 22256))) (.fork (.fork (.tip 4864) (.tip 18880)) (.tip 12016))) (.fork (.fork
    (.fork (.tip 2960) (.tip 17184)) (.tip 10128)) (.fork (.fork (.tip 6560) (.tip 20544)) (.tip
    13776))))) (.fork (.fork (.fork (.fork (.fork (.tip 656) (.tip 15056)) (.fork (.tip 7840) (.tip
    21824))) (.fork (.fork (.tip 4400) (.tip 18464)) (.tip 11536))) (.fork (.fork (.fork (.tip 2512)
    (.tip 16800)) (.tip 9616)) (.fork (.fork (.tip 6080) (.tip 20112)) (.tip 13344)))) (.fork (.fork
    (.fork (.fork (.tip 1584) (.tip 15952)) (.fork (.tip 8704) (.tip 22704))) (.fork (.fork (.tip
    5264) (.tip 19280)) (.tip 12448))) (.fork (.fork (.fork (.tip 3408) (.tip 17600)) (.tip 10576))
    (.fork (.fork (.tip 6993) (.tip 20928)) (.tip 14176)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 416) (.tip 14801)) (.fork (.tip 7633) (.tip 21649))) (.fork (.fork (.tip 4176)
    (.tip 18240)) (.tip 11280))) (.fork (.fork (.fork (.tip 2304) (.tip 16593)) (.fork (.tip 9361)
    (.tip 23408))) (.fork (.fork (.tip 5841) (.tip 19872)) (.tip 13136)))) (.fork (.fork (.fork
    (.fork (.tip 1360) (.tip 15761)) (.fork (.tip 8480) (.tip 22480))) (.fork (.fork (.tip 5073)
    (.tip 19072)) (.tip 12241))) (.fork (.fork (.fork (.tip 3184) (.tip 17392)) (.tip 10368)) (.fork
    (.fork (.tip 6768) (.tip 20752)) (.tip 14000))))) (.fork (.fork (.fork (.fork (.fork (.tip 880)
    (.tip 15264)) (.fork (.tip 8032) (.tip 22048))) (.fork (.fork (.tip 4608) (.tip 18656)) (.tip
    11792))) (.fork (.fork (.fork (.tip 2768) (.tip 17009)) (.tip 9872)) (.fork (.fork (.tip 6304)
    (.tip 20320)) (.tip 13584)))) (.fork (.fork (.fork (.fork (.tip 1840) (.tip 16160)) (.fork (.tip
    8913) (.tip 22912))) (.fork (.fork (.tip 5456) (.tip 19473)) (.tip 12640))) (.fork (.fork (.fork
    (.tip 3664) (.tip 17792)) (.tip 10768)) (.fork (.fork (.tip 7200) (.tip 21184)) (.tip
    14353)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 96) (.tip 14513))
    (.fork (.tip 7360) (.tip 21344))) (.fork (.fork (.tip 3856) (.tip 17936)) (.tip 10960))) (.fork
    (.fork (.fork (.tip 2032) (.tip 16320)) (.fork (.tip 9072) (.tip 23088))) (.fork (.fork (.tip
    5600) (.tip 19601)) (.tip 12816)))) (.fork (.fork (.fork (.fork (.tip 1040) (.tip 15456)) (.fork
    (.tip 8208) (.tip 22193))) (.fork (.fork (.tip 4800) (.tip 18832)) (.tip 11953))) (.fork (.fork
    (.fork (.tip 2897) (.tip 17137)) (.tip 10064)) (.fork (.fork (.tip 6496) (.tip 20480)) (.tip
    13713))))) (.fork (.fork (.fork (.fork (.fork (.tip 592) (.tip 14992)) (.fork (.tip 7776) (.tip
    21777))) (.fork (.fork (.tip 4337) (.tip 18400)) (.tip 11472))) (.fork (.fork (.fork (.tip 2448)
    (.tip 16752)) (.tip 9552)) (.fork (.fork (.tip 6016) (.tip 20064)) (.tip 13297)))) (.fork (.fork
    (.fork (.fork (.tip 1536) (.tip 15904)) (.fork (.tip 8656) (.tip 22640))) (.fork (.fork (.tip
    5216) (.tip 19217)) (.tip 12400))) (.fork (.fork (.fork (.tip 3345) (.tip 17553)) (.tip 10528))
    (.fork (.fork (.tip 6944) (.tip 20880)) (.tip 14128)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 352) (.tip 14752)) (.fork (.tip 7600) (.tip 21600))) (.fork (.fork (.tip 4112)
    (.tip 18176)) (.tip 11216))) (.fork (.fork (.fork (.tip 2257) (.tip 16544)) (.fork (.tip 9328)
    (.tip 23344))) (.fork (.fork (.tip 5808) (.tip 19824)) (.tip 13072)))) (.fork (.fork (.fork
    (.fork (.tip 1296) (.tip 15712)) (.fork (.tip 8432) (.tip 22416))) (.fork (.fork (.tip 5040)
    (.tip 19025)) (.tip 12208))) (.fork (.fork (.fork (.tip 3120) (.tip 17328)) (.tip 10320)) (.fork
    (.fork (.tip 6705) (.tip 20704)) (.tip 13936))))) (.fork (.fork (.fork (.fork (.fork (.tip 816)
    (.tip 15217)) (.fork (.tip 7968) (.tip 22000))) (.fork (.fork (.tip 4544) (.tip 18592)) (.tip
    11728))) (.fork (.fork (.fork (.tip 2704) (.tip 16976)) (.tip 9808)) (.fork (.fork (.tip 6240)
    (.tip 20256)) (.tip 13520)))) (.fork (.fork (.fork (.fork (.tip 1776) (.tip 16096)) (.fork (.tip
    8880) (.tip 22865))) (.fork (.fork (.tip 5408) (.tip 19424)) (.tip 12593))) (.fork (.fork (.fork
    (.tip 3600) (.tip 17744)) (.tip 10704)) (.fork (.fork (.tip 7136) (.tip 21120)) (.tip
    14320))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip 14640)) (.fork
    (.tip 7472) (.tip 21472))) (.fork (.fork (.tip 3984) (.tip 18048)) (.tip 11088))) (.fork (.fork
    (.fork (.tip 2144) (.tip 16448)) (.fork (.tip 9200) (.tip 23216))) (.fork (.fork (.tip 5712)
    (.tip 19728)) (.tip 12944)))) (.fork (.fork (.fork (.fork (.tip 1168) (.tip 15584)) (.fork (.tip
    8336) (.tip 22304))) (.fork (.fork (.tip 4928) (.tip 18929)) (.tip 12080))) (.fork (.fork (.fork
    (.tip 3024) (.tip 17232)) (.tip 10192)) (.fork (.fork (.tip 6609) (.tip 20608)) (.tip 13840)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 720) (.tip 15120)) (.fork (.tip 7888) (.tip 21888)))
    (.fork (.fork (.tip 4448) (.tip 18512)) (.tip 11600))) (.fork (.fork (.fork (.tip 2576) (.tip
    16864)) (.tip 9680)) (.fork (.fork (.tip 6128) (.tip 20145)) (.tip 13392)))) (.fork (.fork
    (.fork (.fork (.tip 1648) (.tip 16000)) (.fork (.tip 8768) (.tip 22768))) (.fork (.fork (.tip
    5297) (.tip 19328)) (.tip 12496))) (.fork (.fork (.fork (.tip 3472) (.tip 17648)) (.tip 10609))
    (.fork (.fork (.tip 7056) (.tip 20992)) (.tip 14225)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 465) (.tip 14864)) (.fork (.tip 7680) (.tip 21696))) (.fork (.fork (.tip 4240)
    (.tip 18304)) (.tip 11344))) (.fork (.fork (.fork (.tip 2353) (.tip 16640)) (.fork (.tip 9424)
    (.tip 23456))) (.fork (.fork (.tip 5888) (.tip 19936)) (.tip 13200)))) (.fork (.fork (.fork
    (.fork (.tip 1424) (.tip 15808)) (.fork (.tip 8544) (.tip 22544))) (.fork (.fork (.tip 5120)
    (.tip 19120)) (.tip 12304))) (.fork (.fork (.fork (.tip 3248) (.tip 17440)) (.tip 10416)) (.fork
    (.fork (.tip 6816) (.tip 20785)) (.tip 14033))))) (.fork (.fork (.fork (.fork (.fork (.tip 944)
    (.tip 15328)) (.fork (.tip 8096) (.tip 22112))) (.fork (.fork (.tip 4672) (.tip 18720)) (.tip
    11856))) (.fork (.fork (.fork (.tip 2816) (.tip 17056)) (.tip 9936)) (.fork (.fork (.tip 6368)
    (.tip 20384)) (.tip 13632)))) (.fork (.fork (.fork (.fork (.tip 1904) (.tip 16208)) (.fork (.tip
    8960) (.tip 22960))) (.fork (.fork (.tip 5489) (.tip 19520)) (.tip 12704))) (.fork (.fork (.fork
    (.tip 3728) (.tip 17840)) (.tip 10832)) (.fork (.fork (.tip 7264) (.tip 21248)) (.tip
    14400))))))))))) σ)
  numSlots := 1698
  kept := Store.get step26Kept
  numPivots := 426
  pivot := Store.get step26Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 0) (.tip 1569)) (.fork (.tip 328) (.tip 227))) (.fork (.fork (.tip 399)
    (.tip 1956)) (.tip 1176))) (.fork (.fork (.fork (.tip 204) (.tip 293)) (.fork (.tip 939) (.tip
    2466))) (.fork (.fork (.tip 582) (.tip 766)) (.tip 1401)))) (.fork (.fork (.fork (.fork (.tip
    87) (.tip 32)) (.fork (.tip 852) (.tip 22))) (.fork (.fork (.tip 316) (.tip 205)) (.tip 1320)))
    (.fork (.fork (.fork (.tip 300) (.tip 544)) (.tip 1083)) (.fork (.fork (.tip 684) (.tip 1108))
    (.tip 727))))) (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip 1632)) (.fork (.tip 418) (.tip
    259))) (.fork (.fork (.tip 471) (.tip 743)) (.tip 1233))) (.fork (.fork (.fork (.tip 1213) (.tip
    1836)) (.fork (.tip 1002) (.tip 2535))) (.fork (.fork (.tip 218) (.tip 466)) (.tip 1455))))
    (.fork (.fork (.fork (.fork (.tip 141) (.tip 937)) (.fork (.tip 421) (.tip 152))) (.fork (.fork
    (.tip 549) (.tip 2091)) (.tip 1362))) (.fork (.fork (.fork (.tip 345) (.tip 547)) (.tip 842))
    (.fork (.fork (.tip 193) (.tip 1135)) (.tip 1542)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 37) (.tip 440)) (.fork (.tip 795) (.tip 2298))) (.fork (.fork (.tip 435) (.tip 1977))
    (.tip 1200))) (.fork (.fork (.fork (.tip 234) (.tip 1809)) (.fork (.tip 969) (.tip 2499)))
    (.fork (.fork (.tip 609) (.tip 2145)) (.tip 1428)))) (.fork (.fork (.fork (.fork (.tip 111)
    (.tip 53)) (.fork (.tip 1081) (.tip 823))) (.fork (.fork (.tip 1243) (.tip 2070)) (.tip 1341)))
    (.fork (.fork (.fork (.tip 679) (.tip 407)) (.tip 1116)) (.fork (.fork (.tip 723) (.tip 962))
    (.tip 1521))))) (.fork (.fork (.fork (.fork (.fork (.tip 632) (.tip 1668)) (.fork (.tip 521)
    (.tip 208))) (.fork (.fork (.tip 352) (.tip 1244)) (.tip 1278))) (.fork (.fork (.fork (.tip 273)
    (.tip 1860)) (.tip 1044)) (.fork (.fork (.tip 596) (.tip 589)) (.tip 1473)))) (.fork (.fork
    (.fork (.fork (.tip 159) (.tip 376)) (.fork (.tip 1171) (.tip 2448))) (.fork (.fork (.tip 561)
    (.tip 121)) (.tip 134))) (.fork (.fork (.fork (.tip 360) (.tip 17)) (.tip 610)) (.fork (.fork
    (.tip 1079) (.tip 824)) (.tip 1557))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    1124) (.tip 1587)) (.fork (.tip 661) (.tip 716))) (.fork (.fork (.tip 417) (.tip 1965)) (.tip
    1188))) (.fork (.fork (.fork (.tip 222) (.tip 1791)) (.fork (.tip 954) (.tip 2484))) (.fork
    (.fork (.tip 597) (.tip 2130)) (.tip 1416)))) (.fork (.fork (.fork (.fork (.tip 96) (.tip 1707))
    (.fork (.tip 864) (.tip 2370))) (.fork (.fork (.tip 161) (.tip 2061)) (.tip 1329))) (.fork
    (.fork (.fork (.tip 312) (.tip 247)) (.tip 1104)) (.fork (.fork (.tip 705) (.tip 1274)) (.tip
    1509))))) (.fork (.fork (.fork (.fork (.fork (.tip 57) (.tip 1644)) (.fork (.tip 520) (.tip
    2334))) (.fork (.fork (.tip 474) (.tip 1184)) (.tip 1254))) (.fork (.fork (.fork (.tip 261)
    (.tip 341)) (.tip 1023)) (.fork (.fork (.tip 545) (.tip 997)) (.tip 1464)))) (.fork (.fork
    (.fork (.fork (.tip 676) (.tip 1255)) (.fork (.tip 1247) (.tip 2430))) (.fork (.fork (.tip 970)
    (.tip 2103)) (.tip 1371))) (.fork (.fork (.fork (.tip 348) (.tip 103)) (.tip 1146)) (.fork
    (.fork (.tip 598) (.tip 965)) (.tip 797)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    184) (.tip 1617)) (.fork (.tip 518) (.tip 2316))) (.fork (.fork (.tip 450) (.tip 913)) (.tip
    1221))) (.fork (.fork (.fork (.tip 243) (.tip 1827)) (.fork (.tip 569) (.tip 2523))) (.fork
    (.fork (.tip 893) (.tip 2154)) (.tip 1443)))) (.fork (.fork (.fork (.fork (.tip 126) (.tip 539))
    (.fork (.tip 233) (.tip 2400))) (.fork (.fork (.tip 1154) (.tip 1192)) (.tip 116))) (.fork
    (.fork (.fork (.tip 333) (.tip 1902)) (.tip 625)) (.fork (.fork (.tip 732) (.tip 1096)) (.tip
    1530))))) (.fork (.fork (.fork (.fork (.fork (.tip 75) (.tip 370)) (.fork (.tip 86) (.tip 785)))
    (.fork (.fork (.tip 55) (.tip 1253)) (.tip 1302))) (.fork (.fork (.fork (.tip 285) (.tip 620))
    (.tip 1068)) (.fork (.fork (.tip 80) (.tip 565)) (.tip 1488)))) (.fork (.fork (.fork (.fork
    (.tip 180) (.tip 535)) (.fork (.tip 1172) (.tip 1276))) (.fork (.fork (.tip 979) (.tip 1178))
    (.tip 1389))) (.fork (.fork (.fork (.tip 378) (.tip 1947)) (.tip 1164)) (.fork (.fork (.tip 765)
    (.tip 2265)) (.tip 197)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    1120) (.tip 1578)) (.fork (.tip 783) (.tip 811))) (.fork (.fork (.tip 408) (.tip 307)) (.tip
    1182))) (.fork (.fork (.fork (.tip 216) (.tip 947)) (.fork (.tip 574) (.tip 2475))) (.fork
    (.fork (.tip 588) (.tip 941)) (.tip 904)))) (.fork (.fork (.fork (.fork (.tip 1063) (.tip 1695))
    (.fork (.tip 855) (.tip 452))) (.fork (.fork (.tip 65) (.tip 778)) (.tip 11))) (.fork (.fork
    (.fork (.tip 1067) (.tip 740)) (.tip 1095)) (.fork (.fork (.tip 696) (.tip 1019)) (.tip 722)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 51) (.tip 1638)) (.fork (.tip 926) (.tip 299))) (.fork
    (.fork (.tip 296) (.tip 2016)) (.tip 1245))) (.fork (.fork (.fork (.tip 946) (.tip 241)) (.tip
    1014)) (.fork (.fork (.tip 633) (.tip 575)) (.tip 734)))) (.fork (.fork (.fork (.fork (.tip 592)
    (.tip 736)) (.fork (.tip 903) (.tip 2418))) (.fork (.fork (.tip 555) (.tip 59)) (.tip 790)))
    (.fork (.fork (.fork (.tip 1076) (.tip 1923)) (.tip 869)) (.fork (.fork (.tip 791) (.tip 715))
    (.tip 1039)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip 461)) (.fork (.tip
    801) (.tip 401))) (.fork (.fork (.tip 441) (.tip 1989)) (.tip 1209))) (.fork (.fork (.fork (.tip
    434) (.tip 1818)) (.fork (.tip 981) (.tip 2511))) (.fork (.fork (.tip 1033) (.tip 253)) (.tip
    1437)))) (.fork (.fork (.fork (.fork (.tip 117) (.tip 1734)) (.fork (.tip 1216) (.tip 2391)))
    (.fork (.fork (.tip 540) (.tip 643)) (.tip 1347))) (.fork (.fork (.fork (.tip 829) (.tip 1896))
    (.tip 1122)) (.fork (.fork (.tip 220) (.tip 2232)) (.tip 637))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 69) (.tip 203)) (.fork (.tip 834) (.tip 346))) (.fork (.fork (.tip 503) (.tip 943))
    (.tip 1290))) (.fork (.fork (.fork (.tip 279) (.tip 94)) (.tip 1056)) (.fork (.fork (.tip 657)
    (.tip 398)) (.tip 1479)))) (.fork (.fork (.fork (.fork (.tip 171) (.tip 1758)) (.fork (.tip 927)
    (.tip 1055))) (.fork (.fork (.tip 567) (.tip 883)) (.tip 526))) (.fork (.fork (.fork (.tip 372)
    (.tip 175)) (.tip 226)) (.fork (.fork (.tip 1117) (.tip 1268)) (.tip 730))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 502) (.tip 1596)) (.fork (.tip 789) (.tip 1259)))
    (.fork (.fork (.tip 426) (.tip 1054)) (.tip 1194))) (.fork (.fork (.fork (.tip 228) (.tip 238))
    (.fork (.tip 960) (.tip 2490))) (.fork (.fork (.tip 603) (.tip 2136)) (.tip 1422)))) (.fork
    (.fork (.fork (.fork (.tip 105) (.tip 1181)) (.fork (.tip 873) (.tip 2379))) (.fork (.fork (.tip
    319) (.tip 176)) (.tip 1335))) (.fork (.fork (.fork (.tip 324) (.tip 991)) (.tip 1110)) (.fork
    (.fork (.tip 717) (.tip 448)) (.tip 1515))))) (.fork (.fork (.fork (.fork (.fork (.tip 63) (.tip
    1656)) (.fork (.tip 822) (.tip 266))) (.fork (.fork (.tip 483) (.tip 1180)) (.tip 1266))) (.fork
    (.fork (.fork (.tip 267) (.tip 245)) (.tip 1032)) (.fork (.fork (.tip 79) (.tip 1001)) (.tip
    703)))) (.fork (.fork (.fork (.fork (.tip 153) (.tip 641)) (.fork (.tip 694) (.tip 2442)))
    (.fork (.fork (.tip 1052) (.tip 2109)) (.tip 850))) (.fork (.fork (.fork (.tip 354) (.tip 64))
    (.tip 659)) (.fork (.fork (.tip 759) (.tip 1226)) (.tip 532)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 39) (.tip 1620)) (.fork (.tip 415) (.tip 2322))) (.fork (.fork (.tip 462)
    (.tip 958)) (.tip 1227))) (.fork (.fork (.fork (.tip 814) (.tip 1830)) (.fork (.tip 996) (.tip
    28))) (.fork (.fork (.tip 621) (.tip 1139)) (.tip 1449)))) (.fork (.fork (.fork (.fork (.tip
    135) (.tip 1204)) (.fork (.tip 1217) (.tip 2409))) (.fork (.fork (.tip 543) (.tip 2082)) (.tip
    1356))) (.fork (.fork (.fork (.tip 339) (.tip 512)) (.tip 868)) (.fork (.fork (.tip 38) (.tip
    713)) (.tip 896))))) (.fork (.fork (.fork (.fork (.fork (.tip 81) (.tip 128)) (.fork (.tip 685)
    (.tip 2361))) (.fork (.fork (.tip 76) (.tip 2043)) (.tip 1314))) (.fork (.fork (.fork (.tip
    1016) (.tip 1875)) (.tip 1074)) (.fork (.fork (.tip 672) (.tip 2202)) (.tip 1497)))) (.fork
    (.fork (.fork (.fork (.tip 192) (.tip 463)) (.fork (.tip 1249) (.tip 1042))) (.fork (.fork (.tip
    1046) (.tip 2124)) (.tip 631))) (.fork (.fork (.fork (.tip 390) (.tip 106)) (.tip 1170)) (.fork
    (.fork (.tip 1049) (.tip 1220)) (.tip 1168))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 3) (.tip 1145)) (.fork (.tip 835) (.tip 400))) (.fork (.fork (.tip
    402) (.tip 77)) (.tip 1179))) (.fork (.fork (.fork (.tip 210) (.tip 1776)) (.fork (.tip 1018)
    (.tip 2472))) (.fork (.fork (.tip 585) (.tip 2127)) (.tip 1407)))) (.fork (.fork (.fork (.fork
    (.tip 167) (.tip 1689)) (.fork (.tip 691) (.tip 451))) (.fork (.fork (.tip 508) (.tip 556))
    (.tip 1323))) (.fork (.fork (.fork (.tip 303) (.tip 739)) (.tip 1089)) (.fork (.fork (.tip 690)
    (.tip 2208)) (.tip 1503))))) (.fork (.fork (.fork (.fork (.fork (.tip 45) (.tip 1635)) (.fork
    (.tip 925) (.tip 2328))) (.fork (.fork (.tip 295) (.tip 1183)) (.tip 1239))) (.fork (.fork
    (.fork (.tip 1214) (.tip 340)) (.tip 1008)) (.fork (.fork (.tip 650) (.tip 2172)) (.tip 1461))))
    (.fork (.fork (.fork (.fork (.tip 144) (.tip 1743)) (.fork (.tip 986) (.tip 1261))) (.fork
    (.fork (.tip 280) (.tip 2097)) (.tip 194))) (.fork (.fork (.fork (.tip 1075) (.tip 1917)) (.tip
    425)) (.fork (.fork (.tip 484) (.tip 1136)) (.tip 1175)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 40) (.tip 365)) (.fork (.tip 798) (.tip 2304))) (.fork (.fork (.tip 438) (.tip
    1983)) (.tip 1203))) (.fork (.fork (.fork (.tip 976) (.tip 1815)) (.fork (.tip 975) (.tip
    2505))) (.fork (.fork (.tip 209) (.tip 224)) (.tip 1431)))) (.fork (.fork (.fork (.fork (.tip
    114) (.tip 1728)) (.fork (.tip 1082) (.tip 2385))) (.fork (.fork (.tip 534) (.tip 1013)) (.tip
    1344))) (.fork (.fork (.fork (.tip 680) (.tip 583)) (.tip 1119)) (.fork (.fork (.tip 8) (.tip
    109)) (.tip 527))))) (.fork (.fork (.fork (.fork (.fork (.tip 1051) (.tip 202)) (.fork (.tip 61)
    (.tip 271))) (.fork (.fork (.tip 489) (.tip 916)) (.tip 1284))) (.fork (.fork (.fork (.tip 276)
    (.tip 1866)) (.tip 1050)) (.fork (.fork (.tip 651) (.tip 590)) (.tip 1476)))) (.fork (.fork
    (.fork (.fork (.tip 165) (.tip 235)) (.fork (.tip 907) (.tip 2454))) (.fork (.fork (.tip 473)
    (.tip 2112)) (.tip 935))) (.fork (.fork (.fork (.tip 366) (.tip 250)) (.tip 611)) (.fork (.fork
    (.tip 1240) (.tip 1133)) (.tip 533))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    211) (.tip 1593)) (.fork (.tip 786) (.tip 860))) (.fork (.fork (.tip 423) (.tip 689)) (.tip
    1191))) (.fork (.fork (.fork (.tip 225) (.tip 154)) (.fork (.tip 957) (.tip 2487))) (.fork
    (.fork (.tip 600) (.tip 2133)) (.tip 1419)))) (.fork (.fork (.fork (.fork (.tip 99) (.tip 1713))
    (.fork (.tip 870) (.tip 2373))) (.fork (.fork (.tip 794) (.tip 560)) (.tip 1332))) (.fork (.fork
    (.fork (.tip 318) (.tip 248)) (.tip 1107)) (.fork (.fork (.tip 711) (.tip 2220)) (.tip 1512)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 60) (.tip 1650)) (.fork (.tip 816) (.tip 428))) (.fork
    (.fork (.tip 477) (.tip 494)) (.tip 1260))) (.fork (.fork (.fork (.tip 264) (.tip 242)) (.tip
    1026)) (.fork (.fork (.tip 98) (.tip 1000)) (.tip 458)))) (.fork (.fork (.fork (.fork (.tip 150)
    (.tip 640)) (.fork (.tip 571) (.tip 2436))) (.fork (.fork (.tip 1270) (.tip 2106)) (.tip 68)))
    (.fork (.fork (.fork (.tip 351) (.tip 104)) (.tip 1149)) (.fork (.fork (.tip 1090) (.tip 1097))
    (.tip 1551)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 115) (.tip 580)) (.fork (.tip
    1219) (.tip 124))) (.fork (.fork (.tip 456) (.tip 2001)) (.tip 1224))) (.fork (.fork (.fork
    (.tip 977) (.tip 379)) (.fork (.tip 993) (.tip 2529))) (.fork (.fork (.tip 781) (.tip 686))
    (.tip 1446)))) (.fork (.fork (.fork (.fork (.tip 129) (.tip 373)) (.fork (.tip 1094) (.tip
    2403))) (.fork (.fork (.tip 1102) (.tip 1193)) (.tip 664))) (.fork (.fork (.fork (.tip 336)
    (.tip 1905)) (.tip 626)) (.fork (.fork (.tip 735) (.tip 712)) (.tip 1536))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 78) (.tip 371)) (.fork (.tip 530) (.tip 2355))) (.fork (.fork (.tip
    58) (.tip 2037)) (.tip 1308))) (.fork (.fork (.fork (.tip 288) (.tip 19)) (.tip 1071)) (.fork
    (.fork (.tip 119) (.tip 856)) (.tip 1491)))) (.fork (.fork (.fork (.fork (.tip 186) (.tip 292))
    (.fork (.tip 928) (.tip 1232))) (.fork (.fork (.tip 1045) (.tip 1129)) (.tip 509))) (.fork
    (.fork (.fork (.tip 384) (.tip 386)) (.tip 1167)) (.fork (.fork (.tip 771) (.tip 683)) (.tip
    436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1121) (.tip 1584))
    (.fork (.tip 1088) (.tip 812))) (.fork (.fork (.tip 414) (.tip 1962)) (.tip 1185))) (.fork
    (.fork (.fork (.tip 219) (.tip 1785)) (.fork (.tip 948) (.tip 2481))) (.fork (.fork (.tip 572)
    (.tip 649)) (.tip 1413)))) (.fork (.fork (.fork (.fork (.tip 93) (.tip 1701)) (.fork (.tip 858)
    (.tip 25))) (.fork (.fork (.tip 173) (.tip 2058)) (.tip 301))) (.fork (.fork (.fork (.tip 826)
    (.tip 1884)) (.tip 1101)) (.fork (.fork (.tip 26) (.tip 1277)) (.tip 973))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 54) (.tip 1641)) (.fork (.tip 419) (.tip 265))) (.fork (.fork (.tip
    217) (.tip 551)) (.tip 1248))) (.fork (.fork (.fork (.tip 258) (.tip 1842)) (.tip 1020)) (.fork
    (.fork (.tip 639) (.tip 827)) (.tip 1162)))) (.fork (.fork (.fork (.fork (.tip 593) (.tip 737))
    (.fork (.tip 1246) (.tip 2424))) (.fork (.fork (.tip 455) (.tip 562)) (.tip 1368))) (.fork
    (.fork (.fork (.tip 919) (.tip 1926)) (.tip 362)) (.fork (.fork (.tip 146) (.tip 1267)) (.tip
    796)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 43) (.tip 1611)) (.fork (.tip 517)
    (.tip 497))) (.fork (.fork (.tip 444) (.tip 550)) (.tip 1215))) (.fork (.fork (.fork (.tip 1141)
    (.tip 239)) (.fork (.tip 984) (.tip 2517))) (.fork (.fork (.tip 615) (.tip 2151)) (.tip 1440))))
    (.fork (.fork (.fork (.fork (.tip 120) (.tip 464)) (.fork (.tip 882) (.tip 2397))) (.fork (.fork
    (.tip 1153) (.tip 1024)) (.tip 1350))) (.fork (.fork (.fork (.tip 330) (.tip 1899)) (.tip 1125))
    (.fork (.fork (.tip 145) (.tip 449)) (.tip 1527))))) (.fork (.fork (.fork (.fork (.fork (.tip
    72) (.tip 367)) (.fork (.tip 41) (.tip 2349))) (.fork (.fork (.tip 46) (.tip 944)) (.tip 1296)))
    (.fork (.fork (.fork (.tip 282) (.tip 1869)) (.tip 1062)) (.fork (.fork (.tip 500) (.tip 2190))
    (.tip 1482)))) (.fork (.fork (.fork (.fork (.tip 177) (.tip 377)) (.fork (.tip 930) (.tip
    1114))) (.fork (.fork (.tip 573) (.tip 884)) (.tip 793))) (.fork (.fork (.fork (.tip 375) (.tip
    1944)) (.tip 1158)) (.fork (.fork (.tip 1118) (.tip 2259)) (.tip 1560))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 13) (.tip 439)) (.fork (.tip 792) (.tip 1262))) (.fork
    (.fork (.tip 429) (.tip 388)) (.tip 1197))) (.fork (.fork (.fork (.tip 278) (.tip 1803)) (.fork
    (.tip 966) (.tip 2493))) (.fork (.fork (.tip 606) (.tip 2142)) (.tip 1425)))) (.fork (.fork
    (.fork (.fork (.tip 108) (.tip 1157)) (.fork (.tip 876) (.tip 845))) (.fork (.fork (.tip 949)
    (.tip 877)) (.tip 1338))) (.fork (.fork (.fork (.tip 327) (.tip 1890)) (.tip 1113)) (.fork
    (.fork (.tip 49) (.tip 1109)) (.tip 1518))))) (.fork (.fork (.fork (.fork (.fork (.tip 66) (.tip
    1662)) (.fork (.tip 825) (.tip 269))) (.fork (.fork (.tip 212) (.tip 2028)) (.tip 1272))) (.fork
    (.fork (.fork (.tip 270) (.tip 1854)) (.tip 1038)) (.fork (.fork (.tip 595) (.tip 178)) (.tip
    1470)))) (.fork (.fork (.fork (.fork (.tip 156) (.tip 91)) (.fork (.tip 1111) (.tip 2445)))
    (.fork (.fork (.tip 754) (.tip 251)) (.tip 1377))) (.fork (.fork (.fork (.tip 357) (.tip 1935))
    (.tip 700)) (.fork (.fork (.tip 1078) (.tip 668)) (.tip 286)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 187) (.tip 1626)) (.fork (.tip 416) (.tip 773))) (.fork (.fork (.tip 468)
    (.tip 1072)) (.tip 1230))) (.fork (.fork (.fork (.tip 255) (.tip 956)) (.fork (.tip 999) (.tip
    29))) (.fork (.fork (.tip 230) (.tip 2163)) (.tip 1452)))) (.fork (.fork (.fork (.fork (.tip
    138) (.tip 1205)) (.fork (.tip 568) (.tip 2412))) (.fork (.fork (.tip 578) (.tip 2085)) (.tip
    1359))) (.fork (.fork (.fork (.tip 342) (.tip 605)) (.tip 841)) (.fork (.fork (.tip 83) (.tip
    1132)) (.tip 910))))) (.fork (.fork (.fork (.fork (.fork (.tip 84) (.tip 1680)) (.fork (.tip
    688) (.tip 2367))) (.fork (.fork (.tip 190) (.tip 874)) (.tip 1317))) (.fork (.fork (.fork (.tip
    851) (.tip 548)) (.tip 1077)) (.fork (.fork (.tip 678) (.tip 821)) (.tip 221)))) (.fork (.fork
    (.fork (.fork (.tip 198) (.tip 1770)) (.fork (.tip 1250) (.tip 2460))) (.fork (.fork (.tip 579)
    (.tip 857)) (.tip 638))) (.fork (.fork (.fork (.tip 396) (.tip 1953)) (.tip 1173)) (.fork (.fork
    (.tip 283) (.tip 2277)) (.tip 1169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 1) (.tip 1572)) (.fork (.tip 412) (.tip 745))) (.fork (.fork (.tip
    338) (.tip 160)) (.tip 844))) (.fork (.fork (.fork (.tip 207) (.tip 1773)) (.fork (.tip 942)
    (.tip 2469))) (.fork (.fork (.tip 980) (.tip 647)) (.tip 1404)))) (.fork (.fork (.fork (.fork
    (.tip 670) (.tip 1686)) (.fork (.tip 982) (.tip 164))) (.fork (.fork (.tip 510) (.tip 2052))
    (.tip 151))) (.fork (.fork (.fork (.tip 1073) (.tip 710)) (.tip 1086)) (.fork (.fork (.tip 687)
    (.tip 1148)) (.tip 326))))) (.fork (.fork (.fork (.fork (.fork (.tip 629) (.tip 196)) (.fork
    (.tip 170) (.tip 698))) (.fork (.fork (.tip 16) (.tip 2013)) (.tip 1236))) (.fork (.fork (.fork
    (.tip 1186) (.tip 1839)) (.fork (.tip 1005) (.tip 113))) (.fork (.fork (.tip 627) (.tip 2169))
    (.tip 1458)))) (.fork (.fork (.fork (.fork (.tip 1223) (.tip 803)) (.fork (.tip 897) (.tip
    2415))) (.fork (.fork (.tip 552) (.tip 2094)) (.tip 430))) (.fork (.fork (.fork (.tip 911) (.tip
    1914)) (.tip 1134)) (.fork (.fork (.tip 744) (.tip 1225)) (.tip 1252)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 21) (.tip 1602)) (.fork (.tip 140) (.tip 2301))) (.fork (.fork (.tip
    95) (.tip 1980)) (.tip 229))) (.fork (.fork (.fork (.tip 237) (.tip 1812)) (.fork (.tip 972)
    (.tip 2502))) (.fork (.fork (.tip 769) (.tip 586)) (.tip 871)))) (.fork (.fork (.fork (.fork
    (.tip 349) (.tip 1725)) (.fork (.tip 1093) (.tip 788))) (.fork (.fork (.tip 950) (.tip 1105))
    (.tip 457))) (.fork (.fork (.fork (.tip 409) (.tip 1893)) (.tip 697)) (.fork (.fork (.tip 142)
    (.tip 343)) (.tip 1165))))) (.fork (.fork (.fork (.fork (.fork (.tip 1060) (.tip 1671)) (.fork
    (.tip 831) (.tip 2346))) (.fork (.fork (.tip 350) (.tip 994)) (.tip 1281))) (.fork (.fork (.fork
    (.tip 406) (.tip 1863)) (.tip 1047)) (.fork (.fork (.tip 648) (.tip 397)) (.tip 290)))) (.fork
    (.fork (.fork (.fork (.tip 162) (.tip 1755)) (.fork (.tip 921) (.tip 2451))) (.fork (.fork (.tip
    922) (.tip 395)) (.tip 1380))) (.fork (.fork (.fork (.tip 363) (.tip 1938)) (.tip 31)) (.fork
    (.fork (.tip 1234) (.tip 2250)) (.tip 289))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 9) (.tip 1590)) (.fork (.tip 839) (.tip 2286))) (.fork (.fork (.tip 420) (.tip
    742)) (.tip 275))) (.fork (.fork (.fork (.tip 310) (.tip 1794)) (.fork (.tip 833) (.tip 764)))
    (.fork (.fork (.tip 695) (.tip 767)) (.tip 587)))) (.fork (.fork (.fork (.fork (.tip 1064) (.tip
    1710)) (.fork (.tip 867) (.tip 23))) (.fork (.fork (.tip 522) (.tip 1138)) (.tip 721))) (.fork
    (.fork (.fork (.tip 315) (.tip 97)) (.tip 223)) (.fork (.fork (.tip 708) (.tip 2217)) (.tip
    602))))) (.fork (.fork (.fork (.fork (.fork (.tip 89) (.tip 1647)) (.fork (.tip 813) (.tip
    268))) (.fork (.fork (.tip 482) (.tip 2022)) (.tip 1257))) (.fork (.fork (.fork (.tip 878) (.tip
    1845)) (.tip 335)) (.fork (.fork (.tip 645) (.tip 467)) (.tip 1126)))) (.fork (.fork (.fork
    (.fork (.tip 617) (.tip 1070)) (.fork (.tip 909) (.tip 2433))) (.fork (.fork (.tip 749) (.tip
    563)) (.tip 628))) (.fork (.fork (.fork (.tip 1199) (.tip 1929)) (.tip 656)) (.fork (.fork (.tip
    756) (.tip 2238)) (.tip 1548)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip
    757)) (.fork (.tip 865) (.tip 2319))) (.fork (.fork (.tip 453) (.tip 1998)) (.tip 770))) (.fork
    (.fork (.fork (.tip 246) (.tip 706)) (.fork (.tip 990) (.tip 2526))) (.fork (.fork (.tip 618)
    (.tip 1027)) (.tip 917)))) (.fork (.fork (.fork (.fork (.tip 971) (.tip 760)) (.fork (.tip 885)
    (.tip 658))) (.fork (.fork (.tip 1207) (.tip 880)) (.tip 1353))) (.fork (.fork (.fork (.tip 923)
    (.tip 584)) (.tip 424)) (.fork (.fork (.tip 325) (.tip 809)) (.tip 1533))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 469) (.tip 34)) (.fork (.tip 840) (.tip 2352))) (.fork (.fork (.tip
    498) (.tip 2034)) (.tip 1305))) (.fork (.fork (.fork (.tip 881) (.tip 1872)) (.tip 674)) (.fork
    (.fork (.tip 666) (.tip 2196)) (.tip 1043)))) (.fork (.fork (.fork (.fork (.tip 183) (.tip
    1764)) (.fork (.tip 1201) (.tip 1099))) (.fork (.fork (.tip 1010) (.tip 2121)) (.tip 433)))
    (.fork (.fork (.fork (.tip 381) (.tip 1012)) (.tip 784)) (.fork (.fork (.tip 768) (.tip 2268))
    (.tip 1563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1123) (.tip
    1581)) (.fork (.tip 1237) (.tip 496))) (.fork (.fork (.tip 411) (.tip 317)) (.tip 263))) (.fork
    (.fork (.fork (.tip 67) (.tip 1782)) (.fork (.tip 359) (.tip 2478))) (.fork (.fork (.tip 591)
    (.tip 886)) (.tip 311)))) (.fork (.fork (.fork (.fork (.tip 608) (.tip 1698)) (.fork (.tip 1007)
    (.tip 403))) (.fork (.fork (.tip 516) (.tip 557)) (.tip 1326))) (.fork (.fork (.fork (.tip 309)
    (.tip 817)) (.tip 1098)) (.fork (.fork (.tip 699) (.tip 2211)) (.tip 1506))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 50) (.tip 581)) (.fork (.tip 807) (.tip 2331))) (.fork (.fork (.tip
    751) (.tip 493)) (.tip 323))) (.fork (.fork (.fork (.tip 1031) (.tip 383)) (.tip 1017)) (.fork
    (.fork (.tip 636) (.tip 2178)) (.tip 1159)))) (.fork (.fork (.fork (.fork (.tip 673) (.tip
    1021)) (.fork (.tip 1196) (.tip 2421))) (.fork (.fork (.tip 181) (.tip 2100)) (.tip 485)))
    (.fork (.fork (.fork (.tip 1150) (.tip 100)) (.tip 1140)) (.fork (.fork (.tip 750) (.tip 1004))
    (.tip 314)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 1608)) (.fork (.tip
    71) (.tip 2310))) (.fork (.fork (.tip 20) (.tip 1992)) (.tip 1212))) (.fork (.fork (.fork (.tip
    889) (.tip 1821)) (.fork (.tip 692) (.tip 2514))) (.fork (.fork (.tip 272) (.tip 488)) (.tip
    1036)))) (.fork (.fork (.fork (.fork (.tip 1103) (.tip 1737)) (.fork (.tip 1037) (.tip 2394)))
    (.fork (.fork (.tip 511) (.tip 2076)) (.tip 254))) (.fork (.fork (.fork (.tip 902) (.tip 992))
    (.tip 1229)) (.fork (.fork (.tip 729) (.tip 256)) (.tip 320))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 1265) (.tip 442)) (.fork (.tip 85) (.tip 653))) (.fork (.fork (.tip 492) (.tip
    553)) (.tip 1293))) (.fork (.fork (.fork (.tip 1015) (.tip 542)) (.tip 1059)) (.fork (.fork
    (.tip 660) (.tip 2187)) (.tip 437)))) (.fork (.fork (.fork (.fork (.tip 174) (.tip 52)) (.fork
    (.tip 1112) (.tip 2457))) (.fork (.fork (.tip 570) (.tip 820)) (.tip 1386))) (.fork (.fork
    (.fork (.tip 1087) (.tip 47)) (.tip 614)) (.fork (.fork (.tip 1048) (.tip 2256)) (.tip
    1058))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 1599)) (.fork (.tip
    1238) (.tip 2292))) (.fork (.fork (.tip 136) (.tip 1971)) (.tip 892))) (.fork (.fork (.fork
    (.tip 1006) (.tip 1800)) (.fork (.tip 963) (.tip 257))) (.fork (.fork (.tip 1163) (.tip 2139))
    (.tip 1028)))) (.fork (.fork (.fork (.fork (.tip 475) (.tip 1719)) (.fork (.tip 955) (.tip
    667))) (.fork (.fork (.tip 528) (.tip 2067)) (.tip 188))) (.fork (.fork (.fork (.tip 281) (.tip
    863)) (.tip 490)) (.fork (.fork (.tip 720) (.tip 2226)) (.tip 634))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 725) (.tip 1659)) (.fork (.tip 284) (.tip 2340))) (.fork (.fork (.tip 139)
    (.tip 1142)) (.tip 1269))) (.fork (.fork (.fork (.tip 478) (.tip 1851)) (.tip 1035)) (.fork
    (.fork (.tip 623) (.tip 445)) (.tip 989)))) (.fork (.fork (.fork (.fork (.tip 719) (.tip 1749))
    (.fork (.tip 915) (.tip 998))) (.fork (.fork (.tip 558) (.tip 805)) (.tip 215))) (.fork (.fork
    (.fork (.tip 308) (.tip 5)) (.tip 1152)) (.fork (.fork (.tip 169) (.tip 2244)) (.tip 799))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 130) (.tip 1623)) (.fork (.tip 355) (.tip 73)))
    (.fork (.fork (.tip 465) (.tip 2007)) (.tip 410))) (.fork (.fork (.fork (.tip 252) (.tip 337))
    (.fork (.tip 1022) (.tip 2532))) (.fork (.fork (.tip 322) (.tip 2160)) (.tip 1195)))) (.fork
    (.fork (.fork (.fork (.tip 899) (.tip 1222)) (.fork (.tip 891) (.tip 613))) (.fork (.fork (.tip
    1177) (.tip 644)) (.tip 665))) (.fork (.fork (.fork (.tip 704) (.tip 1908)) (.tip 908)) (.fork
    (.fork (.tip 738) (.tip 2235)) (.tip 1539))))) (.fork (.fork (.fork (.fork (.fork (.tip 166)
    (.tip 1677)) (.fork (.tip 846) (.tip 2364))) (.fork (.fork (.tip 504) (.tip 2046)) (.tip 125)))
    (.fork (.fork (.fork (.tip 294) (.tip 1878)) (.tip 368)) (.fork (.fork (.tip 675) (.tip 2205))
    (.tip 529)))) (.fork (.fork (.fork (.fork (.tip 195) (.tip 536)) (.fork (.tip 1228) (.tip
    1115))) (.fork (.fork (.tip 576) (.tip 763)) (.tip 1395))) (.fork (.fork (.fork (.tip 393) (.tip
    56)) (.tip 427)) (.fork (.fork (.tip 777) (.tip 2274)) (.tip 898))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7) (.tip 1575)) (.fork (.tip 413) (.tip 746)))
    (.fork (.fork (.tip 405) (.tip 1959)) (.tip 787))) (.fork (.fork (.fork (.tip 213) (.tip 1779))
    (.fork (.tip 945) (.tip 1100))) (.fork (.fork (.tip 515) (.tip 1084)) (.tip 1410)))) (.fork
    (.fork (.fork (.fork (.tip 90) (.tip 1692)) (.fork (.tip 983) (.tip 499))) (.fork (.fork (.tip
    513) (.tip 2055)) (.tip 88))) (.fork (.fork (.fork (.tip 306) (.tip 1881)) (.tip 1092)) (.fork
    (.fork (.tip 693) (.tip 961)) (.tip 601))))) (.fork (.fork (.fork (.fork (.fork (.tip 48) (.tip
    199)) (.fork (.tip 331) (.tip 262))) (.fork (.fork (.tip 481) (.tip 914)) (.tip 1242))) (.fork
    (.fork (.fork (.tip 1030) (.tip 382)) (.tip 1011)) (.fork (.fork (.tip 630) (.tip 2175)) (.tip
    1189)))) (.fork (.fork (.fork (.fork (.tip 147) (.tip 1746)) (.fork (.tip 900) (.tip 149)))
    (.fork (.fork (.tip 476) (.tip 391)) (.tip 1365))) (.fork (.fork (.fork (.tip 1198) (.tip 1920))
    (.tip 1137)) (.fork (.fork (.tip 747) (.tip 1003)) (.tip 1545)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 24) (.tip 1605)) (.fork (.tip 353) (.tip 2307))) (.fork (.fork (.tip 158)
    (.tip 1986)) (.tip 1206))) (.fork (.fork (.fork (.tip 240) (.tip 155)) (.fork (.tip 978) (.tip
    2508))) (.fork (.fork (.tip 612) (.tip 2148)) (.tip 1434)))) (.fork (.fork (.fork (.fork (.tip
    953) (.tip 1731)) (.fork (.tip 879) (.tip 2388))) (.fork (.fork (.tip 537) (.tip 2073)) (.tip
    988))) (.fork (.fork (.fork (.tip 901) (.tip 506)) (.tip 298)) (.fork (.fork (.tip 726) (.tip
    344)) (.tip 1524))))) (.fork (.fork (.fork (.fork (.fork (.tip 1061) (.tip 127)) (.fork (.tip
    329) (.tip 652))) (.fork (.fork (.tip 70) (.tip 995)) (.tip 1287))) (.fork (.fork (.fork (.tip
    505) (.tip 541)) (.tip 1053)) (.fork (.fork (.tip 654) (.tip 2184)) (.tip 305)))) (.fork (.fork
    (.fork (.fork (.tip 168) (.tip 92)) (.fork (.tip 924) (.tip 1231))) (.fork (.fork (.tip 564)
    (.tip 2115)) (.tip 1383))) (.fork (.fork (.fork (.tip 369) (.tip 1941)) (.tip 1155)) (.fork
    (.fork (.tip 1235) (.tip 2253)) (.tip 1057))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 12) (.tip 733)) (.fork (.tip 836) (.tip 2289))) (.fork (.fork (.tip 619) (.tip
    1968)) (.tip 929))) (.fork (.fork (.fork (.tip 277) (.tip 1797)) (.fork (.tip 1241) (.tip 110)))
    (.fork (.fork (.tip 1190) (.tip 1085)) (.tip 974)))) (.fork (.fork (.fork (.fork (.tip 102)
    (.tip 1716)) (.fork (.tip 358) (.tip 2376))) (.fork (.fork (.tip 525) (.tip 2064)) (.tip 847)))
    (.fork (.fork (.fork (.tip 321) (.tip 1887)) (.tip 487)) (.fork (.fork (.tip 714) (.tip 2223))
    (.tip 1166))))) (.fork (.fork (.fork (.fork (.fork (.tip 302) (.tip 1653)) (.fork (.tip 819)
    (.tip 2337))) (.fork (.fork (.tip 480) (.tip 2025)) (.tip 1263))) (.fork (.fork (.fork (.tip
    1106) (.tip 1848)) (.tip 1029)) (.fork (.fork (.tip 622) (.tip 1210)) (.tip 1467)))) (.fork
    (.fork (.fork (.fork (.tip 356) (.tip 334)) (.fork (.tip 912) (.tip 2439))) (.fork (.fork (.tip
    1144) (.tip 779)) (.tip 1374))) (.fork (.fork (.fork (.tip 920) (.tip 1932)) (.tip 775)) (.fork
    (.fork (.tip 599) (.tip 2241)) (.tip 1554)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    36) (.tip 758)) (.fork (.tip 866) (.tip 491))) (.fork (.fork (.tip 459) (.tip 2004)) (.tip
    1034))) (.fork (.fork (.fork (.tip 249) (.tip 707)) (.fork (.tip 422) (.tip 701))) (.fork (.fork
    (.tip 932) (.tip 2157)) (.tip 554)))) (.fork (.fork (.fork (.fork (.tip 132) (.tip 761)) (.fork
    (.tip 888) (.tip 2406))) (.fork (.fork (.tip 1208) (.tip 2079)) (.tip 185))) (.fork (.fork
    (.fork (.tip 1127) (.tip 604)) (.tip 1131)) (.fork (.fork (.tip 82) (.tip 964)) (.tip 967)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 472) (.tip 1674)) (.fork (.tip 843) (.tip 2358)))
    (.fork (.fork (.tip 501) (.tip 2040)) (.tip 1311))) (.fork (.fork (.fork (.tip 291) (.tip 137))
    (.tip 677)) (.fork (.fork (.tip 669) (.tip 2199)) (.tip 1494)))) (.fork (.fork (.fork (.fork
    (.tip 189) (.tip 1767)) (.fork (.tip 1202) (.tip 1273))) (.fork (.fork (.tip 514) (.tip 566))
    (.tip 1392))) (.fork (.fork (.fork (.tip 387) (.tip 1950)) (.tip 523)) (.fork (.fork (.tip 774)
    (.tip 2271)) (.tip 200)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6)
    (.tip 479)) (.fork (.tip 838) (.tip 2283))) (.fork (.fork (.tip 938) (.tip 940)) (.tip 347)))
    (.fork (.fork (.fork (.tip 133) (.tip 1788)) (.fork (.tip 951) (.tip 1130))) (.fork (.fork (.tip
    594) (.tip 887)) (.tip 905)))) (.fork (.fork (.fork (.fork (.tip 671) (.tip 1704)) (.fork (.tip
    861) (.tip 404))) (.fork (.fork (.tip 519) (.tip 559)) (.tip 44))) (.fork (.fork (.fork (.tip
    872) (.tip 818)) (.tip 179)) (.fork (.fork (.tip 702) (.tip 2214)) (.tip 848))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 143) (.tip 731)) (.fork (.tip 810) (.tip 524))) (.fork (.fork (.tip
    752) (.tip 2019)) (.tip 1251))) (.fork (.fork (.fork (.tip 214) (.tip 244)) (.tip 62)) (.fork
    (.fork (.tip 642) (.tip 2181)) (.tip 1160)))) (.fork (.fork (.fork (.fork (.tip 616) (.tip
    1069)) (.fork (.tip 906) (.tip 2427))) (.fork (.fork (.tip 1264) (.tip 206)) (.tip 431))) (.fork
    (.fork (.fork (.tip 1151) (.tip 101)) (.tip 1143)) (.fork (.fork (.tip 753) (.tip 859)) (.tip
    460)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip 1614)) (.fork (.tip 682)
    (.tip 2313))) (.fork (.fork (.tip 447) (.tip 1995)) (.tip 1218))) (.fork (.fork (.fork (.tip
    890) (.tip 1824)) (.fork (.tip 987) (.tip 2520))) (.fork (.fork (.tip 718) (.tip 806)) (.tip
    232)))) (.fork (.fork (.fork (.fork (.tip 123) (.tip 1740)) (.fork (.tip 985) (.tip 655)))
    (.fork (.fork (.tip 952) (.tip 1091)) (.tip 724))) (.fork (.fork (.fork (.tip 755) (.tip 854))
    (.tip 1128)) (.fork (.fork (.tip 14) (.tip 808)) (.tip 895))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 1271) (.tip 443)) (.fork (.tip 837) (.tip 274))) (.fork (.fork (.tip 495) (.tip
    2031)) (.tip 1299))) (.fork (.fork (.fork (.tip 862) (.tip 157)) (.tip 1065)) (.fork (.fork
    (.tip 663) (.tip 2193)) (.tip 1485)))) (.fork (.fork (.fork (.fork (.tip 35) (.tip 1761)) (.fork
    (.tip 933) (.tip 389))) (.fork (.fork (.tip 1009) (.tip 2118)) (.tip 191))) (.fork (.fork (.fork
    (.tip 1187) (.tip 385)) (.tip 1161)) (.fork (.fork (.tip 762) (.tip 2262)) (.tip 304)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 364)) (.fork (.tip 662) (.tip
    2295))) (.fork (.fork (.tip 432) (.tip 1974)) (.tip 931))) (.fork (.fork (.fork (.tip 231) (.tip
    1806)) (.fork (.tip 332) (.tip 2496))) (.fork (.fork (.tip 260) (.tip 392)) (.tip 1066))))
    (.fork (.fork (.fork (.fork (.tip 454) (.tip 1722)) (.fork (.tip 236) (.tip 2382))) (.fork
    (.fork (.tip 531) (.tip 728)) (.tip 122))) (.fork (.fork (.fork (.tip 182) (.tip 853)) (.tip
    772)) (.fork (.fork (.tip 2) (.tip 2229)) (.tip 577))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 748) (.tip 1665)) (.fork (.tip 828) (.tip 2343))) (.fork (.fork (.tip 486) (.tip 1156))
    (.tip 1275))) (.fork (.fork (.fork (.tip 1025) (.tip 1857)) (.tip 1041)) (.fork (.fork (.tip
    118) (.tip 446)) (.tip 287)))) (.fork (.fork (.fork (.fork (.tip 782) (.tip 1752)) (.fork (.tip
    918) (.tip 1211))) (.fork (.fork (.tip 470) (.tip 394)) (.tip 934))) (.fork (.fork (.fork (.tip
    313) (.tip 172)) (.tip 776)) (.fork (.fork (.tip 832) (.tip 2247)) (.tip 800)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 131) (.tip 1629)) (.fork (.tip 804) (.tip 2325))) (.fork
    (.fork (.tip 4) (.tip 2010)) (.tip 830))) (.fork (.fork (.fork (.tip 815) (.tip 1833)) (.fork
    (.tip 1256) (.tip 112))) (.fork (.fork (.tip 624) (.tip 2166)) (.tip 1040)))) (.fork (.fork
    (.fork (.fork (.tip 374) (.tip 802)) (.fork (.tip 894) (.tip 1258))) (.fork (.fork (.tip 546)
    (.tip 2088)) (.tip 1174))) (.fork (.fork (.fork (.tip 968) (.tip 1911)) (.tip 361)) (.fork
    (.fork (.tip 741) (.tip 959)) (.tip 635))))) (.fork (.fork (.fork (.fork (.fork (.tip 607) (.tip
    1683)) (.fork (.tip 849) (.tip 163))) (.fork (.fork (.tip 507) (.tip 2049)) (.tip 74))) (.fork
    (.fork (.fork (.tip 297) (.tip 709)) (.tip 1080)) (.fork (.fork (.tip 681) (.tip 1147)) (.tip
    1500)))) (.fork (.fork (.fork (.fork (.tip 201) (.tip 538)) (.fork (.tip 936) (.tip 2463)))
    (.fork (.fork (.tip 875) (.tip 646)) (.tip 1398))) (.fork (.fork (.fork (.tip 380) (.tip 107))
    (.tip 148)) (.fork (.fork (.tip 780) (.tip 2280)) (.tip 1566))))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d974855194393ad4d8e])) (.tip ([0xddaa868d973554e54463b20d8e])))
    (.tip ([0xddaa868d573654e54483b18d8e]))) (.fork (.fork (.tip ([0xddaa868d573654e54463b20d8e]))
    (.tip ([0xddaa868d573955214363b18d8e]))) (.tip ([0xddaa8692173554e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573955214363b18d8e])) (.tip ([0xddaa868d573954d94483b18d8e]))) (.tip
    ([0xddaa868d573954d94483b18d8e]))) (.fork (.fork (.tip ([0xddaa868d573955194483ad8d8e])) (.tip
    ([0xddaa868d973954d54483b18d8e]))) (.tip ([0xddaa868d973954d54483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d574855194393ad8d8e])) (.tip ([0xddaa868d573954d94463b20d8e])))
    (.tip ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d574855194393ad8d8e]))
    (.tip ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa868e574654d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa8691973954d54483ad8d8e])) (.tip ([0xddaa868e574854d54363b18d8e]))) (.tip
    ([0xddaa868d573955194483ad8d8e]))) (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip
    ([0xddaa868d973955214353b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d574654e54483ad8d8e])) (.tip ([0xddaa868d573954d94463b20d8e]))) (.tip
    ([0xddaa868d573955214463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d574855194393ad8d8e])) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa8692173554e54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d973955214463ad4d8e])) (.tip ([0xddaa868d974854d54463ae4d8e]))) (.tip
    ([0xddaa868d573955194483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d973554e54483b18d8e])) (.tip
    ([0xddaa8692173554e54363b18d8e]))) (.tip ([0xddaa868d573954d94483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8692173954d54463ad8d8e])) (.tip ([0xddaa868d973554e54483b18d8e])))
    (.tip ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa8692173554e54463ad8d8e]))
    (.tip ([0xddaa868d973554e54483b18d8e]))) (.tip ([0xddaa868d974854e54353b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573654e54463b20d8e])) (.tip ([0xddaa868d573654e54483b18d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.tip ([0xddaa868d974854d54463ae4d8e])) (.tip
    ([0xddaa868e574854d54463ad8d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d974654e54483ad4d8e])) (.tip ([0xddaa868d573955214463ad8d8e]))) (.tip
    ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d574854d94393b18d8e])) (.tip
    ([0xddaa868e573654d54483b18d8e]))) (.tip ([0xddaa8691973955214353ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573654e54463b20d8e])) (.tip ([0xddaa868d973554e54463b20d8e]))) (.tip
    ([0xddaa868d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xddaa8691973554e54483ad8d8e])) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa8692173554e54463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8691974854e54353ad8d8e])) (.tip ([0xddaa868d973554e54483b18d8e])))
    (.tip ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d574654e54483ad8d8e]))
    (.tip ([0xddaa8691973954d54483ad8d8e]))) (.tip ([0xddaa8692173554e54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868e574654d54483ad8d8e])) (.tip ([0xddaa868d574654d94483ae4d8e]))) (.tip
    ([0xddaa868d974654e54483ad4d8e]))) (.fork (.tip ([0xddaa868d574854e54363b18d8e])) (.tip
    ([0xddaa868d573955214463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d573955194483ad8d8e])) (.tip ([0xddaa868e573654d54463b20d8e]))) (.tip
    ([0xddaa868d573955214363b18d8e]))) (.fork (.fork (.tip ([0xddaa8691973955214353ad8d8e])) (.tip
    ([0xddaa868d973955214353b18d8e]))) (.tip ([0xddaa868d974854e54463ad4d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d973954d54483b18d8e])) (.tip ([0xddaa868d974854d54393b18d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d574854d94463ae4d8e])) (.tip
    ([0xddaa8692173554e54363b18d8e]))) (.tip ([0xddaa868d974854e54353b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip ([0xddaa868d973554e54483b18d8e])))
    (.tip ([0xddaa8691974854e54353ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d974854e54353b18d8e]))
    (.tip ([0xddaa868e573654d54483b18d8e]))) (.tip ([0xddaa8692173954d54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573955214463ad8d8e])) (.tip ([0xddaa868d574854e54363b18d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.tip ([0xddaa868d974654d54483ae4d8e])) (.tip
    ([0xddaa868d573954d94463b20d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d974855194393ad4d8e])) (.tip ([0xddaa868d973954d54463b20d8e]))) (.tip
    ([0xddaa868d974854e54463ad4d8e]))) (.fork (.fork (.tip ([0xddaa868d974855194393ad4d8e])) (.tip
    ([0xddaa8692173554e54363b18d8e]))) (.tip ([0xddaa868e574854d54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573955214463ad8d8e])) (.tip ([0xddaa8692173954d54463ad8d8e]))) (.tip
    ([0xddaa868d974654d54483ae4d8e]))) (.fork (.fork (.tip ([0xddaa8691973554e54483ad8d8e])) (.tip
    ([0xddaa868d973554e54483b18d8e]))) (.tip ([0xddaa868d573955194483ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d574855194393ad8d8e])) (.tip ([0xddaa868e573654d54463b20d8e])))
    (.tip ([0xddaa868e574854d54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa8691973954d54483ad8d8e]))
    (.tip ([0xddaa868d974654d54483ae4d8e]))) (.tip ([0xddaa868d973955214353b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574654e54483ad8d8e])) (.tip ([0xddaa868d973954d54483b18d8e]))) (.tip
    ([0xddaa8691973554e54483ad8d8e]))) (.fork (.tip ([0xddaa868e574854d54363b18d8e])) (.tip
    ([0xddaa868d573954d94463b20d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa8691973955214353ad8d8e])) (.tip ([0xddaa868d973954d54463b20d8e]))) (.tip
    ([0xddaa868e574654d54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d974854e54353b18d8e])) (.tip
    ([0xddaa868d574854e54363b18d8e]))) (.tip ([0xddaa868d973955194483ad4d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d973554e54463b20d8e])) (.tip ([0xddaa868d973954d54463b20d8e]))) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.fork (.fork (.tip ([0xddaa868d973554e54463b20d8e])) (.tip
    ([0xddaa8692173554e54363b18d8e]))) (.tip ([0xddaa868d973554e54483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d973955214353b18d8e])) (.tip ([0xddaa868d974854e54353b18d8e])))
    (.tip ([0xddaa8692173554e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa8691973954d54483ad8d8e]))
    (.tip ([0xddaa868d973954d54483b18d8e]))) (.tip ([0xddaa868d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip ([0xddaa868e573654d54483b18d8e]))) (.tip
    ([0xddaa8691974854d54393ad8d8e]))) (.fork (.tip ([0xddaa868d574854d94463ae4d8e])) (.tip
    ([0xddaa868d574854d94463ae4d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d574854e54463ad8d8e])) (.tip ([0xddaa8692173554e54463ad8d8e]))) (.tip
    ([0xddaa868d974854e54463ad4d8e]))) (.fork (.fork (.tip ([0xddaa868d974854d54393b18d8e])) (.tip
    ([0xddaa868e573654d54483b18d8e]))) (.tip ([0xddaa8691973554e54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574854e54363b18d8e])) (.tip ([0xddaa868d573654e54483b18d8e]))) (.tip
    ([0xddaa868d973954d54483b18d8e]))) (.fork (.fork (.tip ([0xddaa868d574654e54483ad8d8e])) (.tip
    ([0xddaa8692173954d54363b18d8e]))) (.tip ([0xddaa868d974854e54353b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8692173554e54463ad8d8e])) (.tip ([0xddaa868d973954d54463b20d8e])))
    (.tip ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d573955214463ad8d8e]))
    (.tip ([0xddaa8691973554e54483ad8d8e]))) (.tip ([0xddaa8691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573955214463ad8d8e])) (.tip ([0xddaa868d973954d54483b18d8e]))) (.tip
    ([0xddaa8691973554e54483ad8d8e]))) (.fork (.tip ([0xddaa868d974854e54353b18d8e])) (.tip
    ([0xddaa8692173954d54463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa8691974854e54353ad8d8e])) (.tip ([0xddaa868d573954d94463b20d8e]))) (.tip
    ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d973955214463ad4d8e])) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa8692173554e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip ([0xddaa868e574654d54483ad8d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868e574854d54463ad8d8e])) (.tip
    ([0xddaa8692173954d54363b18d8e]))) (.tip ([0xddaa8692173954d54363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8691974854e54353ad8d8e])) (.tip ([0xddaa868d973554e54483b18d8e])))
    (.tip ([0xddaa868d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xddaa868d973554e54463b20d8e]))
    (.tip ([0xddaa868d573954d94483b18d8e]))) (.tip ([0xddaa868d974854d54393b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573654e54463b20d8e])) (.tip ([0xddaa868d574854e54363b18d8e]))) (.tip
    ([0xddaa868d974654e54483ad4d8e]))) (.fork (.tip ([0xddaa868d573954d94483b18d8e])) (.tip
    ([0xddaa868d573654e54463b20d8e]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xddaa8691974854d54393ad8d8e])) (.tip ([0xddaa868d573954d94463b20d8e]))) (.tip
    ([0xddaa868d973955194483ad4d8e]))) (.fork (.fork (.tip ([0xddaa8692173554e54463ad8d8e])) (.tip
    ([0xddaa868d573955214363b18d8e]))) (.tip ([0xddaa868d973954d54483b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868e573654d54483b18d8e])) (.tip ([0xddaa868e574854d54463ad8d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d573954d94483b18d8e])) (.tip
    ([0xddaa868d573954d94483b18d8e]))) (.tip ([0xddaa868d573955194483ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d574855194393ad8d8e])) (.tip ([0xddaa868d573654e54463b20d8e])))
    (.tip ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa8691974854d54393ad8d8e]))
    (.tip ([0xddaa868d973554e54483b18d8e]))) (.tip ([0xddaa868d974854e54353b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa8691973955214353ad8d8e])) (.tip ([0xddaa868d973954d54483b18d8e]))) (.tip
    ([0xddaa8691973554e54483ad8d8e]))) (.fork (.tip ([0xddaa868d974854e54463ad4d8e])) (.tip
    ([0xddaa868d574854d94463ae4d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d973955214353b18d8e])) (.tip ([0xddaa8692173954d54463ad8d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa868d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d973955214463ad4d8e])) (.tip ([0xddaa868d973954d54463b20d8e]))) (.tip
    ([0xddaa868d973955194483ad4d8e]))) (.fork (.fork (.tip ([0xddaa868d974854e54463ad4d8e])) (.tip
    ([0xddaa868d574854e54363b18d8e]))) (.tip ([0xddaa868d573954d94483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8691973955214353ad8d8e])) (.tip ([0xddaa8692173554e54363b18d8e])))
    (.tip ([0xddaa868d574854e54363b18d8e]))) (.fork (.fork (.tip ([0xddaa868d973554e54483b18d8e]))
    (.tip ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa8691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573654e54463b20d8e])) (.tip ([0xddaa868d973554e54483b18d8e]))) (.tip
    ([0xddaa868d974654e54483ad4d8e]))) (.fork (.tip ([0xddaa868d574854d94463ae4d8e])) (.tip
    ([0xddaa868e574854d54463ad8d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d573955194483ad8d8e])) (.tip ([0xddaa8692173954d54463ad8d8e]))) (.tip
    ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d974854d54393b18d8e])) (.tip
    ([0xddaa868e573654d54483b18d8e]))) (.tip ([0xddaa8692173954d54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868e573654d54463b20d8e])) (.tip ([0xddaa868d573954d94483b18d8e]))) (.tip
    ([0xddaa868d973954d54483b18d8e]))) (.fork (.fork (.tip ([0xddaa868d973554e54483b18d8e])) (.tip
    ([0xddaa8692173954d54363b18d8e]))) (.tip ([0xddaa868d574854d94393b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8691973554e54483ad8d8e])) (.tip ([0xddaa868d974854e54463ad4d8e])))
    (.tip ([0xddaa868d974854e54463ad4d8e]))) (.fork (.fork (.tip ([0xddaa8692173954d54463ad8d8e]))
    (.tip ([0xddaa8691973554e54483ad8d8e]))) (.tip ([0xddaa868d974854d54463ae4d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574654e54483ad8d8e])) (.tip ([0xddaa868d974654d54483ae4d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.tip ([0xddaa868d974854e54353b18d8e])) (.tip
    ([0xddaa868d973955214463ad4d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d573955194483ad8d8e])) (.tip ([0xddaa868d973954d54463b20d8e]))) (.tip
    ([0xddaa868d973954d54483b18d8e]))) (.fork (.fork (.tip ([0xddaa868e574854d54463ad8d8e])) (.tip
    ([0xddaa868d973954d54483b18d8e]))) (.tip ([0xddaa8692173554e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d973954d54483b18d8e])) (.tip ([0xddaa868d973554e54483b18d8e]))) (.tip
    ([0xddaa868d573955194483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d973954d54463b20d8e])) (.tip
    ([0xddaa868d573955214363b18d8e]))) (.tip ([0xddaa8692173954d54363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d574854e54363b18d8e])) (.tip ([0xddaa868d573654e54483b18d8e])))
    (.tip ([0xddaa868d573654e54483b18d8e]))) (.fork (.fork (.tip ([0xddaa8692173554e54463ad8d8e]))
    (.tip ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa868d574854d94393b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573955214463ad8d8e])) (.tip ([0xddaa868d574854e54363b18d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.tip ([0xddaa868d573954d94483b18d8e])) (.tip
    ([0xddaa868d973954d54463b20d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d974854e54463ad4d8e])) (.tip ([0xddaa868e574854d54463ad8d8e]))) (.tip
    ([0xddaa868e574854d54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d974854d54393b18d8e])) (.tip
    ([0xddaa8692173954d54363b18d8e]))) (.tip ([0xddaa8692173954d54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868e574854d54463ad8d8e])) (.tip ([0xddaa868d573955214463ad8d8e]))) (.tip
    ([0xddaa868d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xddaa8691973554e54483ad8d8e])) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa868d573955214463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8691974854e54353ad8d8e])) (.tip ([0xddaa868d974854d54393b18d8e])))
    (.tip ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa8691973954d54483ad8d8e]))
    (.tip ([0xddaa868d973954d54483b18d8e]))) (.tip ([0xddaa8692173554e54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa8691973554e54483ad8d8e])) (.tip ([0xddaa868d573954d94483b18d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.tip ([0xddaa868e574854d54363b18d8e])) (.tip
    ([0xddaa868d574854e54463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa8691973954d54483ad8d8e])) (.tip ([0xddaa868e573654d54463b20d8e]))) (.tip
    ([0xddaa868e574654d54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa8691974854e54353ad8d8e])) (.tip
    ([0xddaa868d573955214363b18d8e]))) (.tip ([0xddaa868d574854e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868e573654d54463b20d8e])) (.tip ([0xddaa868d574854e54363b18d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d573954d94483b18d8e])) (.tip
    ([0xddaa868d574854e54363b18d8e]))) (.tip ([0xddaa868d574854e54363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8692173554e54463ad8d8e])) (.tip ([0xddaa868d973955214353b18d8e])))
    (.tip ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa8691973954d54483ad8d8e]))
    (.tip ([0xddaa868d573954d94483b18d8e]))) (.tip ([0xddaa8691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573955214463ad8d8e])) (.tip ([0xddaa868e574854d54363b18d8e]))) (.tip
    ([0xddaa8691973554e54483ad8d8e]))) (.fork (.tip ([0xddaa868d974854d54463ae4d8e])) (.tip
    ([0xddaa868d974854d54463ae4d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868e574654d54483ad8d8e])) (.tip ([0xddaa868d573955214463ad8d8e]))) (.tip
    ([0xddaa8692173954d54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d973955214463ad4d8e])) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa868d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d974854e54463ad4d8e])) (.tip ([0xddaa868d574854d94463ae4d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d974854d54393b18d8e])) (.tip
    ([0xddaa868d573955214363b18d8e]))) (.tip ([0xddaa868d973954d54483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8692173554e54463ad8d8e])) (.tip ([0xddaa8691974854d54393ad8d8e])))
    (.tip ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa8692173954d54463ad8d8e]))
    (.tip ([0xddaa868e574654d54483ad8d8e]))) (.tip ([0xddaa868d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip ([0xddaa868d573654e54483b18d8e]))) (.tip
    ([0xddaa868d973554e54483b18d8e]))) (.fork (.tip ([0xddaa8692173954d54363b18d8e])) (.tip
    ([0xddaa8692173954d54463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa8691974854d54393ad8d8e])) (.tip ([0xddaa868d573954d94463b20d8e]))) (.tip
    ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa8691974854d54393ad8d8e])) (.tip
    ([0xddaa868d973554e54483b18d8e]))) (.tip ([0xddaa8692173954d54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa8691974854e54353ad8d8e])) (.tip ([0xddaa868e574854d54363b18d8e]))) (.tip
    ([0xddaa868d974654e54483ad4d8e]))) (.fork (.tip ([0xddaa868e574854d54463ad8d8e])) (.tip
    ([0xddaa868d573955214363b18d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d574854e54363b18d8e])) (.tip ([0xddaa868d973954d54483b18d8e]))) (.tip
    ([0xddaa868d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xddaa8691973954d54483ad8d8e])) (.tip
    ([0xddaa868d573954d94483b18d8e]))) (.tip ([0xddaa868d973954d54483b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa8692173554e54463ad8d8e])) (.tip ([0xddaa8692173954d54363b18d8e]))) (.tip
    ([0xddaa8692173954d54463ad8d8e]))) (.fork (.tip ([0xddaa868e574654d54483ad8d8e])) (.tip
    ([0xddaa868d573654e54463b20d8e])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d973955194483ad4d8e])) (.tip ([0xddaa868d573954d94463b20d8e])))
    (.tip ([0xddaa868d573654e54483b18d8e]))) (.fork (.fork (.tip ([0xddaa8692173554e54463ad8d8e]))
    (.tip ([0xddaa868d573955214363b18d8e]))) (.tip ([0xddaa868d974854d54393b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573654e54483b18d8e])) (.tip ([0xddaa868e574854d54463ad8d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d573955194483ad8d8e])) (.tip
    ([0xddaa868d973954d54483b18d8e]))) (.tip ([0xddaa8691973954d54483ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d574855194393ad8d8e])) (.tip ([0xddaa868d973554e54463b20d8e])))
    (.tip ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa8691974854d54393ad8d8e]))
    (.tip ([0xddaa868d973554e54483b18d8e]))) (.tip ([0xddaa868e574654d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa8691973955214353ad8d8e])) (.tip ([0xddaa868e574854d54363b18d8e]))) (.tip
    ([0xddaa8691973554e54483ad8d8e]))) (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip
    ([0xddaa868d574854d94463ae4d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d974854e54353b18d8e])) (.tip ([0xddaa8692173954d54463ad8d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d573955194483ad8d8e])) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa868d974654e54483ad4d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d973955214463ad4d8e])) (.tip ([0xddaa868d573954d94463b20d8e]))) (.tip
    ([0xddaa868d573955194483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d974854d54463ae4d8e])) (.tip
    ([0xddaa868d574854e54363b18d8e]))) (.tip ([0xddaa868d573954d94483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d573955214363b18d8e])) (.tip ([0xddaa868d973954d54483b18d8e])))
    (.tip ([0xddaa868d974854e54463ad4d8e]))) (.fork (.fork (.tip ([0xddaa8692173554e54463ad8d8e]))
    (.tip ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa8691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573654e54463b20d8e])) (.tip ([0xddaa868d973554e54483b18d8e]))) (.tip
    ([0xddaa868d974654e54483ad4d8e]))) (.fork (.tip ([0xddaa868d974854d54463ae4d8e])) (.tip
    ([0xddaa868e574854d54463ad8d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d574855194393ad8d8e])) (.tip ([0xddaa868d573955214463ad8d8e]))) (.tip
    ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d574854d94393b18d8e])) (.tip
    ([0xddaa868e573654d54483b18d8e]))) (.tip ([0xddaa8691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868e573654d54463b20d8e])) (.tip ([0xddaa868d574854d94393b18d8e]))) (.tip
    ([0xddaa868d973954d54483b18d8e]))) (.fork (.fork (.tip ([0xddaa8691973554e54483ad8d8e])) (.tip
    ([0xddaa8692173954d54363b18d8e]))) (.tip ([0xddaa868d974854d54393b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8691973554e54483ad8d8e])) (.tip ([0xddaa868d974854d54463ae4d8e])))
    (.tip ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa8692173954d54463ad8d8e]))
    (.tip ([0xddaa8691973954d54483ad8d8e]))) (.tip ([0xddaa868d973954d54483b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574654e54483ad8d8e])) (.tip ([0xddaa868d974654d54483ae4d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.tip ([0xddaa868d574854e54363b18d8e])) (.tip
    ([0xddaa868d573955214463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d573955194483ad8d8e])) (.tip ([0xddaa868d973954d54463b20d8e]))) (.tip
    ([0xddaa868d573955214363b18d8e]))) (.fork (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip
    ([0xddaa868d973954d54483b18d8e]))) (.tip ([0xddaa8692173554e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d973954d54483b18d8e])) (.tip ([0xddaa868d974854e54353b18d8e]))) (.tip
    ([0xddaa868d573955194483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d573954d94463b20d8e])) (.tip
    ([0xddaa868d573955214363b18d8e]))) (.tip ([0xddaa868d974854e54353b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip ([0xddaa868d973554e54483b18d8e])))
    (.tip ([0xddaa8691974854e54353ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d973554e54483b18d8e]))
    (.tip ([0xddaa868e573654d54483b18d8e]))) (.tip ([0xddaa868d974854d54393b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573955214463ad8d8e])) (.tip ([0xddaa868d574854e54363b18d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.tip ([0xddaa868d574654d94483ae4d8e])) (.tip
    ([0xddaa868d973954d54463b20d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d974855194393ad4d8e])) (.tip ([0xddaa868d574854e54463ad8d8e]))) (.tip
    ([0xddaa868e574854d54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d973955194483ad4d8e])) (.tip
    ([0xddaa8692173954d54363b18d8e]))) (.tip ([0xddaa868e574854d54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573955214463ad8d8e])) (.tip ([0xddaa868d573955214463ad8d8e]))) (.tip
    ([0xddaa868d974654d54483ae4d8e]))) (.fork (.fork (.tip ([0xddaa8691973554e54483ad8d8e])) (.tip
    ([0xddaa868d973554e54483b18d8e]))) (.tip ([0xddaa8692173954d54463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d974855194393ad4d8e])) (.tip ([0xddaa868e573654d54463b20d8e])))
    (.tip ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa8691973954d54483ad8d8e]))
    (.tip ([0xddaa868d974654d54483ae4d8e]))) (.tip ([0xddaa868d973955214353b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa8691973554e54483ad8d8e])) (.tip ([0xddaa868d573954d94483b18d8e]))) (.tip
    ([0xddaa868d973554e54483b18d8e]))) (.fork (.tip ([0xddaa868e574854d54363b18d8e])) (.tip
    ([0xddaa868d574854e54463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d574854e54463ad8d8e])) (.tip ([0xddaa868d973954d54463b20d8e]))) (.tip
    ([0xddaa868e574654d54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d973955214353b18d8e])) (.tip
    ([0xddaa868d573955214363b18d8e]))) (.tip ([0xddaa868d973955194483ad4d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d973554e54463b20d8e])) (.tip ([0xddaa868d574854e54363b18d8e]))) (.tip
    ([0xddaa868d973554e54483b18d8e]))) (.fork (.fork (.tip ([0xddaa868d574854d94393b18d8e])) (.tip
    ([0xddaa868d574854e54363b18d8e]))) (.tip ([0xddaa8692173554e54363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8692173554e54463ad8d8e])) (.tip ([0xddaa868d974854e54353b18d8e])))
    (.tip ([0xddaa8692173554e54363b18d8e]))) (.fork (.fork (.tip ([0xddaa8691973954d54483ad8d8e]))
    (.tip ([0xddaa868d973954d54483b18d8e]))) (.tip ([0xddaa8691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip ([0xddaa868e573654d54483b18d8e]))) (.tip
    ([0xddaa8691973954d54483ad8d8e]))) (.fork (.tip ([0xddaa868d974854d54463ae4d8e])) (.tip
    ([0xddaa868d974854d54463ae4d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d574654e54483ad8d8e])) (.tip ([0xddaa8692173554e54463ad8d8e]))) (.tip
    ([0xddaa8692173954d54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d974854e54463ad4d8e])) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa868d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d974854e54463ad4d8e])) (.tip ([0xddaa868e573654d54483b18d8e]))) (.tip
    ([0xddaa868d973954d54483b18d8e]))) (.fork (.fork (.tip ([0xddaa868d573654e54483b18d8e])) (.tip
    ([0xddaa868d573955214363b18d8e]))) (.tip ([0xddaa868d974854e54353b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8692173554e54463ad8d8e])) (.tip ([0xddaa868d973554e54463b20d8e])))
    (.tip ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d573955214463ad8d8e]))
    (.tip ([0xddaa8691973554e54483ad8d8e]))) (.tip ([0xddaa868d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip ([0xddaa868d573654e54483b18d8e]))) (.tip
    ([0xddaa8691973554e54483ad8d8e]))) (.fork (.tip ([0xddaa8692173954d54363b18d8e])) (.tip
    ([0xddaa8692173954d54463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa8691974854e54353ad8d8e])) (.tip ([0xddaa868d573954d94463b20d8e]))) (.tip
    ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa8691974854d54393ad8d8e])) (.tip
    ([0xddaa868d973554e54483b18d8e]))) (.tip ([0xddaa868d574854e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa8691974854e54353ad8d8e])) (.tip ([0xddaa868d973554e54483b18d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868e574854d54463ad8d8e])) (.tip
    ([0xddaa8692173954d54363b18d8e]))) (.tip ([0xddaa868d573955214363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d974854e54353b18d8e])) (.tip ([0xddaa868d973954d54483b18d8e])))
    (.tip ([0xddaa868d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xddaa868d573654e54463b20d8e]))
    (.tip ([0xddaa868d573954d94483b18d8e]))) (.tip ([0xddaa868d974854d54393b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa8692173554e54463ad8d8e])) (.tip ([0xddaa8692173954d54363b18d8e]))) (.tip
    ([0xddaa868e574854d54463ad8d8e]))) (.fork (.tip ([0xddaa868d974654e54483ad4d8e])) (.tip
    ([0xddaa868d573654e54463b20d8e]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xddaa868d574855194393ad8d8e])) (.tip ([0xddaa868d973954d54463b20d8e]))) (.tip
    ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d973554e54463b20d8e])) (.tip
    ([0xddaa8692173554e54363b18d8e]))) (.tip ([0xddaa868d974854e54353b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip ([0xddaa8692173954d54463ad8d8e]))) (.tip
    ([0xddaa868d974654d54483ae4d8e]))) (.fork (.fork (.tip ([0xddaa8691973554e54483ad8d8e])) (.tip
    ([0xddaa868d573954d94483b18d8e]))) (.tip ([0xddaa868d573955194483ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa868d574855194393ad8d8e])) (.tip ([0xddaa868d573654e54463b20d8e])))
    (.tip ([0xddaa868e574854d54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa8691973954d54483ad8d8e]))
    (.tip ([0xddaa868d973554e54483b18d8e]))) (.tip ([0xddaa868d974854e54353b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574654e54483ad8d8e])) (.tip ([0xddaa868d973954d54483b18d8e]))) (.tip
    ([0xddaa8691973554e54483ad8d8e]))) (.fork (.tip ([0xddaa868d974854e54463ad4d8e])) (.tip
    ([0xddaa868d573954d94463b20d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa8691974854e54353ad8d8e])) (.tip ([0xddaa868d973954d54463b20d8e]))) (.tip
    ([0xddaa868d974654e54483ad4d8e]))) (.fork (.fork (.tip ([0xddaa868d573955214463ad8d8e])) (.tip
    ([0xddaa868d574854e54363b18d8e]))) (.tip ([0xddaa868d973955194483ad4d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573654e54463b20d8e])) (.tip ([0xddaa868d973954d54463b20d8e]))) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.fork (.fork (.tip ([0xddaa868d973954d54463b20d8e])) (.tip
    ([0xddaa8692173554e54363b18d8e]))) (.tip ([0xddaa868d973554e54483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8691973955214353ad8d8e])) (.tip ([0xddaa8692173554e54363b18d8e])))
    (.tip ([0xddaa8692173554e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa8691973954d54483ad8d8e]))
    (.tip ([0xddaa868d973954d54483b18d8e]))) (.tip ([0xddaa868d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573654e54463b20d8e])) (.tip ([0xddaa868e573654d54483b18d8e]))) (.tip
    ([0xddaa868d973955194483ad4d8e]))) (.fork (.tip ([0xddaa868d574854d94463ae4d8e])) (.tip
    ([0xddaa868d574854d94463ae4d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d573955214463ad8d8e])) (.tip ([0xddaa8692173954d54463ad8d8e]))) (.tip
    ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d974854d54393b18d8e])) (.tip
    ([0xddaa868e573654d54483b18d8e]))) (.tip ([0xddaa8691973554e54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868e573654d54463b20d8e])) (.tip ([0xddaa868d973954d54483b18d8e]))) (.tip
    ([0xddaa868d973954d54483b18d8e]))) (.fork (.fork (.tip ([0xddaa868d574654e54483ad8d8e])) (.tip
    ([0xddaa8692173954d54363b18d8e]))) (.tip ([0xddaa868d574854d94393b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8691973554e54483ad8d8e])) (.tip ([0xddaa868d974854d54463ae4d8e])))
    (.tip ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d973954d54463b20d8e]))
    (.tip ([0xddaa8691973554e54483ad8d8e]))) (.tip ([0xddaa8691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip ([0xddaa868d573954d94483b18d8e]))) (.tip
    ([0xddaa868d974654e54483ad4d8e]))) (.fork (.tip ([0xddaa868d974854e54353b18d8e])) (.tip
    ([0xddaa868d973955214463ad4d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d573955194483ad8d8e])) (.tip ([0xddaa868d973954d54463b20d8e]))) (.tip
    ([0xddaa868d574854e54363b18d8e]))) (.fork (.fork (.tip ([0xddaa868d974854e54353b18d8e])) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa8692173554e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip ([0xddaa868d973954d54483b18d8e]))) (.tip
    ([0xddaa868d973955194483ad4d8e]))) (.fork (.fork (.tip ([0xddaa868d974854e54463ad4d8e])) (.tip
    ([0xddaa868d573954d94483b18d8e]))) (.tip ([0xddaa8692173954d54363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8691974854e54353ad8d8e])) (.tip ([0xddaa868d973554e54483b18d8e])))
    (.tip ([0xddaa868d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xddaa8692173554e54463ad8d8e]))
    (.tip ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa868d574854d94393b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d973955214463ad4d8e])) (.tip ([0xddaa868d574854e54363b18d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.tip ([0xddaa868d573954d94483b18d8e])) (.tip
    ([0xddaa868d573654e54463b20d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d973955214463ad4d8e])) (.tip ([0xddaa868e574854d54463ad8d8e]))) (.tip
    ([0xddaa868d974854d54463ae4d8e]))) (.fork (.fork (.tip ([0xddaa868d974854d54393b18d8e])) (.tip
    ([0xddaa868e573654d54483b18d8e]))) (.tip ([0xddaa8692173554e54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa8692173954d54463ad8d8e])) (.tip ([0xddaa8692173554e54463ad8d8e]))) (.tip
    ([0xddaa868d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xddaa868d973554e54483b18d8e])) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa868d573955214463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8691974854e54353ad8d8e])) (.tip ([0xddaa868d973954d54483b18d8e])))
    (.tip ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d574654e54483ad8d8e]))
    (.tip ([0xddaa868d973954d54483b18d8e]))) (.tip ([0xddaa8692173554e54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868e574654d54483ad8d8e])) (.tip ([0xddaa868d573954d94483b18d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.tip ([0xddaa868d574854e54363b18d8e])) (.tip
    ([0xddaa868d974854e54463ad4d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa8691973954d54483ad8d8e])) (.tip ([0xddaa868e573654d54463b20d8e]))) (.tip
    ([0xddaa868e574654d54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa8691973955214353ad8d8e])) (.tip
    ([0xddaa868d573955214363b18d8e]))) (.tip ([0xddaa868d574854e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574854e54363b18d8e])) (.tip ([0xddaa868d974654d54483ae4d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d973554e54483b18d8e])) (.tip
    ([0xddaa8692173554e54363b18d8e]))) (.tip ([0xddaa868d574854e54363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8692173554e54363b18d8e])) (.tip ([0xddaa868d973955214353b18d8e])))
    (.tip ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d973954d54483b18d8e]))
    (.tip ([0xddaa868d573954d94483b18d8e]))) (.tip ([0xddaa8692173954d54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573955214463ad8d8e])) (.tip ([0xddaa868d574854e54363b18d8e]))) (.tip
    ([0xddaa8691973554e54483ad8d8e]))) (.fork (.tip ([0xddaa868d974854d54463ae4d8e])) (.tip
    ([0xddaa868d573954d94463b20d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d574854e54363b18d8e])) (.tip ([0xddaa868d573955214463ad8d8e]))) (.tip
    ([0xddaa868d573955214463ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d974654e54483ad4d8e])) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa8692173954d54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d573955214463ad8d8e])) (.tip ([0xddaa868d974854d54463ae4d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xddaa868d973954d54483b18d8e])) (.tip
    ([0xddaa8692173554e54363b18d8e]))) (.tip ([0xddaa868d573954d94483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xddaa8692173954d54463ad8d8e])) (.tip ([0xddaa868e574854d54463ad8d8e])))
    (.tip ([0xddaa868d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xddaa8692173954d54463ad8d8e]))
    (.tip ([0xddaa868e574654d54483ad8d8e]))) (.tip ([0xddaa868d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d574854e54363b18d8e])) (.tip ([0xddaa868d573654e54483b18d8e]))) (.tip
    ([0xddaa868d574654e54483ad8d8e]))) (.fork (.tip ([0xddaa8692173954d54363b18d8e])) (.tip
    ([0xddaa868d574854e54463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddaa8691974854d54393ad8d8e])) (.tip ([0xddaa868d973954d54463b20d8e]))) (.tip
    ([0xddaa868d974854e54463ad4d8e]))) (.fork (.fork (.tip ([0xddaa868d974854d54393b18d8e])) (.tip
    ([0xddaa868d573654e54483b18d8e]))) (.tip ([0xddaa8692173954d54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa8691973954d54483ad8d8e])) (.tip ([0xddaa868d574854d94393b18d8e]))) (.tip
    ([0xddaa868d573955194483ad8d8e]))) (.fork (.tip ([0xddaa868d574854e54463ad8d8e])) (.tip
    ([0xddaa868d973955214353b18d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xddaa868d573955214363b18d8e])) (.tip ([0xddaa868d573954d94483b18d8e]))) (.tip
    ([0xddaa868d573954d94483b18d8e]))) (.fork (.fork (.tip ([0xddaa8691973954d54483ad8d8e])) (.tip
    ([0xddaa868d573954d94483b18d8e]))) (.tip ([0xddaa868d973954d54483b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xddaa868d973554e54463b20d8e])) (.tip ([0xddaa868d573955214363b18d8e]))) (.tip
    ([0xddaa8692173554e54463ad8d8e]))) (.fork (.tip ([0xddaa868d573654e54483b18d8e])) (.tip
    ([0xddaa868d973554e54463b20d8e]))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xa1ab768d974855194393ad4d8e])) (.tip
    ([0xa1ab768d973554e54463b20d8e]))) (.tip ([0xa1ab768d573654e54483b18d8e]))) (.fork (.fork (.tip
    ([0xa1ab768d573654e54463b20d8e])) (.tip ([0xa1ab768d573955214363b18d8e]))) (.tip
    ([0xa1ab7692173554e54463ad8d8e])))) (.fork (.fork (.fork (.tip ([0xa1ab768d573955214363b18d8e]))
    (.tip ([0xa1ab768d573954d94483b18d8e]))) (.tip ([0xa1ab768d573954d94483b18d8e]))) (.fork (.fork
    (.tip ([0xa1ab768d573955194483ad8d8e])) (.tip ([0xa1ab768d973954d54483b18d8e]))) (.tip
    ([0xa1ab768d973954d54483b18d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d574855194393ad8d8e])) (.tip ([0xa1ab768d573954d94463b20d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d574855194393ad8d8e])) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab768e574654d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab7691973954d54483ad8d8e])) (.tip ([0xa1ab768e574854d54363b18d8e]))) (.tip
    ([0xa1ab768d573955194483ad8d8e]))) (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip
    ([0xa1ab768d973955214353b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d574654e54483ad8d8e])) (.tip ([0xa1ab768d573954d94463b20d8e]))) (.tip
    ([0xa1ab768d573955214463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d574855194393ad8d8e])) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab7692173554e54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d973955214463ad4d8e])) (.tip ([0xa1ab768d974854d54463ae4d8e]))) (.tip
    ([0xa1ab768d573955194483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d973554e54483b18d8e])) (.tip
    ([0xa1ab7692173554e54363b18d8e]))) (.tip ([0xa1ab768d573954d94483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7692173954d54463ad8d8e])) (.tip ([0xa1ab768d973554e54483b18d8e])))
    (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7692173554e54463ad8d8e]))
    (.tip ([0xa1ab768d973554e54483b18d8e]))) (.tip ([0xa1ab768d974854e54353b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573654e54463b20d8e])) (.tip ([0xa1ab768d573654e54483b18d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d974854d54463ae4d8e])) (.tip
    ([0xa1ab768e574854d54463ad8d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d974654e54483ad4d8e])) (.tip ([0xa1ab768d573955214463ad8d8e]))) (.tip
    ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d574854d94393b18d8e])) (.tip
    ([0xa1ab768e573654d54483b18d8e]))) (.tip ([0xa1ab7691973955214353ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573654e54463b20d8e])) (.tip ([0xa1ab768d973554e54463b20d8e]))) (.tip
    ([0xa1ab768d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xa1ab7691973554e54483ad8d8e])) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab7692173554e54463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7691974854e54353ad8d8e])) (.tip ([0xa1ab768d973554e54483b18d8e])))
    (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d574654e54483ad8d8e]))
    (.tip ([0xa1ab7691973954d54483ad8d8e]))) (.tip ([0xa1ab7692173554e54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768e574654d54483ad8d8e])) (.tip ([0xa1ab768d574654d94483ae4d8e]))) (.tip
    ([0xa1ab768d974654e54483ad4d8e]))) (.fork (.tip ([0xa1ab768d574854e54363b18d8e])) (.tip
    ([0xa1ab768d573955214463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d573955194483ad8d8e])) (.tip ([0xa1ab768e573654d54463b20d8e]))) (.tip
    ([0xa1ab768d573955214363b18d8e]))) (.fork (.fork (.tip ([0xa1ab7691973955214353ad8d8e])) (.tip
    ([0xa1ab768d973955214353b18d8e]))) (.tip ([0xa1ab768d974854e54463ad4d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d973954d54483b18d8e])) (.tip ([0xa1ab768d974854d54393b18d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d574854d94463ae4d8e])) (.tip
    ([0xa1ab7692173554e54363b18d8e]))) (.tip ([0xa1ab768d974854e54353b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip ([0xa1ab768d973554e54483b18d8e])))
    (.tip ([0xa1ab7691974854e54353ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854e54353b18d8e]))
    (.tip ([0xa1ab768e573654d54483b18d8e]))) (.tip ([0xa1ab7692173954d54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573955214463ad8d8e])) (.tip ([0xa1ab768d574854e54363b18d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d974654d54483ae4d8e])) (.tip
    ([0xa1ab768d573954d94463b20d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d974855194393ad4d8e])) (.tip ([0xa1ab768d973954d54463b20d8e]))) (.tip
    ([0xa1ab768d974854e54463ad4d8e]))) (.fork (.fork (.tip ([0xa1ab768d974855194393ad4d8e])) (.tip
    ([0xa1ab7692173554e54363b18d8e]))) (.tip ([0xa1ab768e574854d54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573955214463ad8d8e])) (.tip ([0xa1ab7692173954d54463ad8d8e]))) (.tip
    ([0xa1ab768d974654d54483ae4d8e]))) (.fork (.fork (.tip ([0xa1ab7691973554e54483ad8d8e])) (.tip
    ([0xa1ab768d973554e54483b18d8e]))) (.tip ([0xa1ab768d573955194483ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab768d574855194393ad8d8e])) (.tip ([0xa1ab768e573654d54463b20d8e])))
    (.tip ([0xa1ab768e574854d54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7691973954d54483ad8d8e]))
    (.tip ([0xa1ab768d974654d54483ae4d8e]))) (.tip ([0xa1ab768d973955214353b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574654e54483ad8d8e])) (.tip ([0xa1ab768d973954d54483b18d8e]))) (.tip
    ([0xa1ab7691973554e54483ad8d8e]))) (.fork (.tip ([0xa1ab768e574854d54363b18d8e])) (.tip
    ([0xa1ab768d573954d94463b20d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab7691973955214353ad8d8e])) (.tip ([0xa1ab768d973954d54463b20d8e]))) (.tip
    ([0xa1ab768e574654d54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854e54353b18d8e])) (.tip
    ([0xa1ab768d574854e54363b18d8e]))) (.tip ([0xa1ab768d973955194483ad4d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d973554e54463b20d8e])) (.tip ([0xa1ab768d973954d54463b20d8e]))) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.fork (.fork (.tip ([0xa1ab768d973554e54463b20d8e])) (.tip
    ([0xa1ab7692173554e54363b18d8e]))) (.tip ([0xa1ab768d973554e54483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab768d973955214353b18d8e])) (.tip ([0xa1ab768d974854e54353b18d8e])))
    (.tip ([0xa1ab7692173554e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7691973954d54483ad8d8e]))
    (.tip ([0xa1ab768d973954d54483b18d8e]))) (.tip ([0xa1ab768d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip ([0xa1ab768e573654d54483b18d8e]))) (.tip
    ([0xa1ab7691974854d54393ad8d8e]))) (.fork (.tip ([0xa1ab768d574854d94463ae4d8e])) (.tip
    ([0xa1ab768d574854d94463ae4d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d574854e54463ad8d8e])) (.tip ([0xa1ab7692173554e54463ad8d8e]))) (.tip
    ([0xa1ab768d974854e54463ad4d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854d54393b18d8e])) (.tip
    ([0xa1ab768e573654d54483b18d8e]))) (.tip ([0xa1ab7691973554e54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574854e54363b18d8e])) (.tip ([0xa1ab768d573654e54483b18d8e]))) (.tip
    ([0xa1ab768d973954d54483b18d8e]))) (.fork (.fork (.tip ([0xa1ab768d574654e54483ad8d8e])) (.tip
    ([0xa1ab7692173954d54363b18d8e]))) (.tip ([0xa1ab768d974854e54353b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7692173554e54463ad8d8e])) (.tip ([0xa1ab768d973954d54463b20d8e])))
    (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d573955214463ad8d8e]))
    (.tip ([0xa1ab7691973554e54483ad8d8e]))) (.tip ([0xa1ab7691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573955214463ad8d8e])) (.tip ([0xa1ab768d973954d54483b18d8e]))) (.tip
    ([0xa1ab7691973554e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d974854e54353b18d8e])) (.tip
    ([0xa1ab7692173954d54463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab7691974854e54353ad8d8e])) (.tip ([0xa1ab768d573954d94463b20d8e]))) (.tip
    ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d973955214463ad4d8e])) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab7692173554e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip ([0xa1ab768e574654d54483ad8d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768e574854d54463ad8d8e])) (.tip
    ([0xa1ab7692173954d54363b18d8e]))) (.tip ([0xa1ab7692173954d54363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7691974854e54353ad8d8e])) (.tip ([0xa1ab768d973554e54483b18d8e])))
    (.tip ([0xa1ab768d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xa1ab768d973554e54463b20d8e]))
    (.tip ([0xa1ab768d573954d94483b18d8e]))) (.tip ([0xa1ab768d974854d54393b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573654e54463b20d8e])) (.tip ([0xa1ab768d574854e54363b18d8e]))) (.tip
    ([0xa1ab768d974654e54483ad4d8e]))) (.fork (.tip ([0xa1ab768d573954d94483b18d8e])) (.tip
    ([0xa1ab768d573654e54463b20d8e]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xa1ab7691974854d54393ad8d8e])) (.tip ([0xa1ab768d573954d94463b20d8e]))) (.tip
    ([0xa1ab768d973955194483ad4d8e]))) (.fork (.fork (.tip ([0xa1ab7692173554e54463ad8d8e])) (.tip
    ([0xa1ab768d573955214363b18d8e]))) (.tip ([0xa1ab768d973954d54483b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768e573654d54483b18d8e])) (.tip ([0xa1ab768e574854d54463ad8d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d573954d94483b18d8e])) (.tip
    ([0xa1ab768d573954d94483b18d8e]))) (.tip ([0xa1ab768d573955194483ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab768d574855194393ad8d8e])) (.tip ([0xa1ab768d573654e54463b20d8e])))
    (.tip ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7691974854d54393ad8d8e]))
    (.tip ([0xa1ab768d973554e54483b18d8e]))) (.tip ([0xa1ab768d974854e54353b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab7691973955214353ad8d8e])) (.tip ([0xa1ab768d973954d54483b18d8e]))) (.tip
    ([0xa1ab7691973554e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d974854e54463ad4d8e])) (.tip
    ([0xa1ab768d574854d94463ae4d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d973955214353b18d8e])) (.tip ([0xa1ab7692173954d54463ad8d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab768d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d973955214463ad4d8e])) (.tip ([0xa1ab768d973954d54463b20d8e]))) (.tip
    ([0xa1ab768d973955194483ad4d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854e54463ad4d8e])) (.tip
    ([0xa1ab768d574854e54363b18d8e]))) (.tip ([0xa1ab768d573954d94483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7691973955214353ad8d8e])) (.tip ([0xa1ab7692173554e54363b18d8e])))
    (.tip ([0xa1ab768d574854e54363b18d8e]))) (.fork (.fork (.tip ([0xa1ab768d973554e54483b18d8e]))
    (.tip ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab7691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573654e54463b20d8e])) (.tip ([0xa1ab768d973554e54483b18d8e]))) (.tip
    ([0xa1ab768d974654e54483ad4d8e]))) (.fork (.tip ([0xa1ab768d574854d94463ae4d8e])) (.tip
    ([0xa1ab768e574854d54463ad8d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d573955194483ad8d8e])) (.tip ([0xa1ab7692173954d54463ad8d8e]))) (.tip
    ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854d54393b18d8e])) (.tip
    ([0xa1ab768e573654d54483b18d8e]))) (.tip ([0xa1ab7692173954d54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768e573654d54463b20d8e])) (.tip ([0xa1ab768d573954d94483b18d8e]))) (.tip
    ([0xa1ab768d973954d54483b18d8e]))) (.fork (.fork (.tip ([0xa1ab768d973554e54483b18d8e])) (.tip
    ([0xa1ab7692173954d54363b18d8e]))) (.tip ([0xa1ab768d574854d94393b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7691973554e54483ad8d8e])) (.tip ([0xa1ab768d974854e54463ad4d8e])))
    (.tip ([0xa1ab768d974854e54463ad4d8e]))) (.fork (.fork (.tip ([0xa1ab7692173954d54463ad8d8e]))
    (.tip ([0xa1ab7691973554e54483ad8d8e]))) (.tip ([0xa1ab768d974854d54463ae4d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574654e54483ad8d8e])) (.tip ([0xa1ab768d974654d54483ae4d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d974854e54353b18d8e])) (.tip
    ([0xa1ab768d973955214463ad4d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d573955194483ad8d8e])) (.tip ([0xa1ab768d973954d54463b20d8e]))) (.tip
    ([0xa1ab768d973954d54483b18d8e]))) (.fork (.fork (.tip ([0xa1ab768e574854d54463ad8d8e])) (.tip
    ([0xa1ab768d973954d54483b18d8e]))) (.tip ([0xa1ab7692173554e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d973954d54483b18d8e])) (.tip ([0xa1ab768d973554e54483b18d8e]))) (.tip
    ([0xa1ab768d573955194483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d973954d54463b20d8e])) (.tip
    ([0xa1ab768d573955214363b18d8e]))) (.tip ([0xa1ab7692173954d54363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab768d574854e54363b18d8e])) (.tip ([0xa1ab768d573654e54483b18d8e])))
    (.tip ([0xa1ab768d573654e54483b18d8e]))) (.fork (.fork (.tip ([0xa1ab7692173554e54463ad8d8e]))
    (.tip ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab768d574854d94393b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573955214463ad8d8e])) (.tip ([0xa1ab768d574854e54363b18d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d573954d94483b18d8e])) (.tip
    ([0xa1ab768d973954d54463b20d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d974854e54463ad4d8e])) (.tip ([0xa1ab768e574854d54463ad8d8e]))) (.tip
    ([0xa1ab768e574854d54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854d54393b18d8e])) (.tip
    ([0xa1ab7692173954d54363b18d8e]))) (.tip ([0xa1ab7692173954d54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768e574854d54463ad8d8e])) (.tip ([0xa1ab768d573955214463ad8d8e]))) (.tip
    ([0xa1ab768d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xa1ab7691973554e54483ad8d8e])) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab768d573955214463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7691974854e54353ad8d8e])) (.tip ([0xa1ab768d974854d54393b18d8e])))
    (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7691973954d54483ad8d8e]))
    (.tip ([0xa1ab768d973954d54483b18d8e]))) (.tip ([0xa1ab7692173554e54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab7691973554e54483ad8d8e])) (.tip ([0xa1ab768d573954d94483b18d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.tip ([0xa1ab768e574854d54363b18d8e])) (.tip
    ([0xa1ab768d574854e54463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab7691973954d54483ad8d8e])) (.tip ([0xa1ab768e573654d54463b20d8e]))) (.tip
    ([0xa1ab768e574654d54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7691974854e54353ad8d8e])) (.tip
    ([0xa1ab768d573955214363b18d8e]))) (.tip ([0xa1ab768d574854e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768e573654d54463b20d8e])) (.tip ([0xa1ab768d574854e54363b18d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d573954d94483b18d8e])) (.tip
    ([0xa1ab768d574854e54363b18d8e]))) (.tip ([0xa1ab768d574854e54363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7692173554e54463ad8d8e])) (.tip ([0xa1ab768d973955214353b18d8e])))
    (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7691973954d54483ad8d8e]))
    (.tip ([0xa1ab768d573954d94483b18d8e]))) (.tip ([0xa1ab7691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573955214463ad8d8e])) (.tip ([0xa1ab768e574854d54363b18d8e]))) (.tip
    ([0xa1ab7691973554e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d974854d54463ae4d8e])) (.tip
    ([0xa1ab768d974854d54463ae4d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768e574654d54483ad8d8e])) (.tip ([0xa1ab768d573955214463ad8d8e]))) (.tip
    ([0xa1ab7692173954d54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d973955214463ad4d8e])) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab768d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d974854e54463ad4d8e])) (.tip ([0xa1ab768d574854d94463ae4d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854d54393b18d8e])) (.tip
    ([0xa1ab768d573955214363b18d8e]))) (.tip ([0xa1ab768d973954d54483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7692173554e54463ad8d8e])) (.tip ([0xa1ab7691974854d54393ad8d8e])))
    (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7692173954d54463ad8d8e]))
    (.tip ([0xa1ab768e574654d54483ad8d8e]))) (.tip ([0xa1ab768d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip ([0xa1ab768d573654e54483b18d8e]))) (.tip
    ([0xa1ab768d973554e54483b18d8e]))) (.fork (.tip ([0xa1ab7692173954d54363b18d8e])) (.tip
    ([0xa1ab7692173954d54463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab7691974854d54393ad8d8e])) (.tip ([0xa1ab768d573954d94463b20d8e]))) (.tip
    ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7691974854d54393ad8d8e])) (.tip
    ([0xa1ab768d973554e54483b18d8e]))) (.tip ([0xa1ab7692173954d54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab7691974854e54353ad8d8e])) (.tip ([0xa1ab768e574854d54363b18d8e]))) (.tip
    ([0xa1ab768d974654e54483ad4d8e]))) (.fork (.tip ([0xa1ab768e574854d54463ad8d8e])) (.tip
    ([0xa1ab768d573955214363b18d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d574854e54363b18d8e])) (.tip ([0xa1ab768d973954d54483b18d8e]))) (.tip
    ([0xa1ab768d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xa1ab7691973954d54483ad8d8e])) (.tip
    ([0xa1ab768d573954d94483b18d8e]))) (.tip ([0xa1ab768d973954d54483b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab7692173554e54463ad8d8e])) (.tip ([0xa1ab7692173954d54363b18d8e]))) (.tip
    ([0xa1ab7692173954d54463ad8d8e]))) (.fork (.tip ([0xa1ab768e574654d54483ad8d8e])) (.tip
    ([0xa1ab768d573654e54463b20d8e])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab768d973955194483ad4d8e])) (.tip ([0xa1ab768d573954d94463b20d8e])))
    (.tip ([0xa1ab768d573654e54483b18d8e]))) (.fork (.fork (.tip ([0xa1ab7692173554e54463ad8d8e]))
    (.tip ([0xa1ab768d573955214363b18d8e]))) (.tip ([0xa1ab768d974854d54393b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573654e54483b18d8e])) (.tip ([0xa1ab768e574854d54463ad8d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d573955194483ad8d8e])) (.tip
    ([0xa1ab768d973954d54483b18d8e]))) (.tip ([0xa1ab7691973954d54483ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab768d574855194393ad8d8e])) (.tip ([0xa1ab768d973554e54463b20d8e])))
    (.tip ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7691974854d54393ad8d8e]))
    (.tip ([0xa1ab768d973554e54483b18d8e]))) (.tip ([0xa1ab768e574654d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab7691973955214353ad8d8e])) (.tip ([0xa1ab768e574854d54363b18d8e]))) (.tip
    ([0xa1ab7691973554e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip
    ([0xa1ab768d574854d94463ae4d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d974854e54353b18d8e])) (.tip ([0xa1ab7692173954d54463ad8d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d573955194483ad8d8e])) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab768d974654e54483ad4d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d973955214463ad4d8e])) (.tip ([0xa1ab768d573954d94463b20d8e]))) (.tip
    ([0xa1ab768d573955194483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854d54463ae4d8e])) (.tip
    ([0xa1ab768d574854e54363b18d8e]))) (.tip ([0xa1ab768d573954d94483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab768d573955214363b18d8e])) (.tip ([0xa1ab768d973954d54483b18d8e])))
    (.tip ([0xa1ab768d974854e54463ad4d8e]))) (.fork (.fork (.tip ([0xa1ab7692173554e54463ad8d8e]))
    (.tip ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab7691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573654e54463b20d8e])) (.tip ([0xa1ab768d973554e54483b18d8e]))) (.tip
    ([0xa1ab768d974654e54483ad4d8e]))) (.fork (.tip ([0xa1ab768d974854d54463ae4d8e])) (.tip
    ([0xa1ab768e574854d54463ad8d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d574855194393ad8d8e])) (.tip ([0xa1ab768d573955214463ad8d8e]))) (.tip
    ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d574854d94393b18d8e])) (.tip
    ([0xa1ab768e573654d54483b18d8e]))) (.tip ([0xa1ab7691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768e573654d54463b20d8e])) (.tip ([0xa1ab768d574854d94393b18d8e]))) (.tip
    ([0xa1ab768d973954d54483b18d8e]))) (.fork (.fork (.tip ([0xa1ab7691973554e54483ad8d8e])) (.tip
    ([0xa1ab7692173954d54363b18d8e]))) (.tip ([0xa1ab768d974854d54393b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7691973554e54483ad8d8e])) (.tip ([0xa1ab768d974854d54463ae4d8e])))
    (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7692173954d54463ad8d8e]))
    (.tip ([0xa1ab7691973954d54483ad8d8e]))) (.tip ([0xa1ab768d973954d54483b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574654e54483ad8d8e])) (.tip ([0xa1ab768d974654d54483ae4d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d574854e54363b18d8e])) (.tip
    ([0xa1ab768d573955214463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d573955194483ad8d8e])) (.tip ([0xa1ab768d973954d54463b20d8e]))) (.tip
    ([0xa1ab768d573955214363b18d8e]))) (.fork (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip
    ([0xa1ab768d973954d54483b18d8e]))) (.tip ([0xa1ab7692173554e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d973954d54483b18d8e])) (.tip ([0xa1ab768d974854e54353b18d8e]))) (.tip
    ([0xa1ab768d573955194483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d573954d94463b20d8e])) (.tip
    ([0xa1ab768d573955214363b18d8e]))) (.tip ([0xa1ab768d974854e54353b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip ([0xa1ab768d973554e54483b18d8e])))
    (.tip ([0xa1ab7691974854e54353ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d973554e54483b18d8e]))
    (.tip ([0xa1ab768e573654d54483b18d8e]))) (.tip ([0xa1ab768d974854d54393b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573955214463ad8d8e])) (.tip ([0xa1ab768d574854e54363b18d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d574654d94483ae4d8e])) (.tip
    ([0xa1ab768d973954d54463b20d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d974855194393ad4d8e])) (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.tip
    ([0xa1ab768e574854d54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d973955194483ad4d8e])) (.tip
    ([0xa1ab7692173954d54363b18d8e]))) (.tip ([0xa1ab768e574854d54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573955214463ad8d8e])) (.tip ([0xa1ab768d573955214463ad8d8e]))) (.tip
    ([0xa1ab768d974654d54483ae4d8e]))) (.fork (.fork (.tip ([0xa1ab7691973554e54483ad8d8e])) (.tip
    ([0xa1ab768d973554e54483b18d8e]))) (.tip ([0xa1ab7692173954d54463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab768d974855194393ad4d8e])) (.tip ([0xa1ab768e573654d54463b20d8e])))
    (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7691973954d54483ad8d8e]))
    (.tip ([0xa1ab768d974654d54483ae4d8e]))) (.tip ([0xa1ab768d973955214353b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab7691973554e54483ad8d8e])) (.tip ([0xa1ab768d573954d94483b18d8e]))) (.tip
    ([0xa1ab768d973554e54483b18d8e]))) (.fork (.tip ([0xa1ab768e574854d54363b18d8e])) (.tip
    ([0xa1ab768d574854e54463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d574854e54463ad8d8e])) (.tip ([0xa1ab768d973954d54463b20d8e]))) (.tip
    ([0xa1ab768e574654d54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d973955214353b18d8e])) (.tip
    ([0xa1ab768d573955214363b18d8e]))) (.tip ([0xa1ab768d973955194483ad4d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d973554e54463b20d8e])) (.tip ([0xa1ab768d574854e54363b18d8e]))) (.tip
    ([0xa1ab768d973554e54483b18d8e]))) (.fork (.fork (.tip ([0xa1ab768d574854d94393b18d8e])) (.tip
    ([0xa1ab768d574854e54363b18d8e]))) (.tip ([0xa1ab7692173554e54363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7692173554e54463ad8d8e])) (.tip ([0xa1ab768d974854e54353b18d8e])))
    (.tip ([0xa1ab7692173554e54363b18d8e]))) (.fork (.fork (.tip ([0xa1ab7691973954d54483ad8d8e]))
    (.tip ([0xa1ab768d973954d54483b18d8e]))) (.tip ([0xa1ab7691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip ([0xa1ab768e573654d54483b18d8e]))) (.tip
    ([0xa1ab7691973954d54483ad8d8e]))) (.fork (.tip ([0xa1ab768d974854d54463ae4d8e])) (.tip
    ([0xa1ab768d974854d54463ae4d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d574654e54483ad8d8e])) (.tip ([0xa1ab7692173554e54463ad8d8e]))) (.tip
    ([0xa1ab7692173954d54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854e54463ad4d8e])) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab768d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d974854e54463ad4d8e])) (.tip ([0xa1ab768e573654d54483b18d8e]))) (.tip
    ([0xa1ab768d973954d54483b18d8e]))) (.fork (.fork (.tip ([0xa1ab768d573654e54483b18d8e])) (.tip
    ([0xa1ab768d573955214363b18d8e]))) (.tip ([0xa1ab768d974854e54353b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7692173554e54463ad8d8e])) (.tip ([0xa1ab768d973554e54463b20d8e])))
    (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d573955214463ad8d8e]))
    (.tip ([0xa1ab7691973554e54483ad8d8e]))) (.tip ([0xa1ab768d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip ([0xa1ab768d573654e54483b18d8e]))) (.tip
    ([0xa1ab7691973554e54483ad8d8e]))) (.fork (.tip ([0xa1ab7692173954d54363b18d8e])) (.tip
    ([0xa1ab7692173954d54463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab7691974854e54353ad8d8e])) (.tip ([0xa1ab768d573954d94463b20d8e]))) (.tip
    ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7691974854d54393ad8d8e])) (.tip
    ([0xa1ab768d973554e54483b18d8e]))) (.tip ([0xa1ab768d574854e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab7691974854e54353ad8d8e])) (.tip ([0xa1ab768d973554e54483b18d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768e574854d54463ad8d8e])) (.tip
    ([0xa1ab7692173954d54363b18d8e]))) (.tip ([0xa1ab768d573955214363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab768d974854e54353b18d8e])) (.tip ([0xa1ab768d973954d54483b18d8e])))
    (.tip ([0xa1ab768d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xa1ab768d573654e54463b20d8e]))
    (.tip ([0xa1ab768d573954d94483b18d8e]))) (.tip ([0xa1ab768d974854d54393b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab7692173554e54463ad8d8e])) (.tip ([0xa1ab7692173954d54363b18d8e]))) (.tip
    ([0xa1ab768e574854d54463ad8d8e]))) (.fork (.tip ([0xa1ab768d974654e54483ad4d8e])) (.tip
    ([0xa1ab768d573654e54463b20d8e]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xa1ab768d574855194393ad8d8e])) (.tip ([0xa1ab768d973954d54463b20d8e]))) (.tip
    ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d973554e54463b20d8e])) (.tip
    ([0xa1ab7692173554e54363b18d8e]))) (.tip ([0xa1ab768d974854e54353b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip ([0xa1ab7692173954d54463ad8d8e]))) (.tip
    ([0xa1ab768d974654d54483ae4d8e]))) (.fork (.fork (.tip ([0xa1ab7691973554e54483ad8d8e])) (.tip
    ([0xa1ab768d573954d94483b18d8e]))) (.tip ([0xa1ab768d573955194483ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab768d574855194393ad8d8e])) (.tip ([0xa1ab768d573654e54463b20d8e])))
    (.tip ([0xa1ab768e574854d54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7691973954d54483ad8d8e]))
    (.tip ([0xa1ab768d973554e54483b18d8e]))) (.tip ([0xa1ab768d974854e54353b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574654e54483ad8d8e])) (.tip ([0xa1ab768d973954d54483b18d8e]))) (.tip
    ([0xa1ab7691973554e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d974854e54463ad4d8e])) (.tip
    ([0xa1ab768d573954d94463b20d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab7691974854e54353ad8d8e])) (.tip ([0xa1ab768d973954d54463b20d8e]))) (.tip
    ([0xa1ab768d974654e54483ad4d8e]))) (.fork (.fork (.tip ([0xa1ab768d573955214463ad8d8e])) (.tip
    ([0xa1ab768d574854e54363b18d8e]))) (.tip ([0xa1ab768d973955194483ad4d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573654e54463b20d8e])) (.tip ([0xa1ab768d973954d54463b20d8e]))) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.fork (.fork (.tip ([0xa1ab768d973954d54463b20d8e])) (.tip
    ([0xa1ab7692173554e54363b18d8e]))) (.tip ([0xa1ab768d973554e54483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7691973955214353ad8d8e])) (.tip ([0xa1ab7692173554e54363b18d8e])))
    (.tip ([0xa1ab7692173554e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7691973954d54483ad8d8e]))
    (.tip ([0xa1ab768d973954d54483b18d8e]))) (.tip ([0xa1ab768d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573654e54463b20d8e])) (.tip ([0xa1ab768e573654d54483b18d8e]))) (.tip
    ([0xa1ab768d973955194483ad4d8e]))) (.fork (.tip ([0xa1ab768d574854d94463ae4d8e])) (.tip
    ([0xa1ab768d574854d94463ae4d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d573955214463ad8d8e])) (.tip ([0xa1ab7692173954d54463ad8d8e]))) (.tip
    ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854d54393b18d8e])) (.tip
    ([0xa1ab768e573654d54483b18d8e]))) (.tip ([0xa1ab7691973554e54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768e573654d54463b20d8e])) (.tip ([0xa1ab768d973954d54483b18d8e]))) (.tip
    ([0xa1ab768d973954d54483b18d8e]))) (.fork (.fork (.tip ([0xa1ab768d574654e54483ad8d8e])) (.tip
    ([0xa1ab7692173954d54363b18d8e]))) (.tip ([0xa1ab768d574854d94393b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7691973554e54483ad8d8e])) (.tip ([0xa1ab768d974854d54463ae4d8e])))
    (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d973954d54463b20d8e]))
    (.tip ([0xa1ab7691973554e54483ad8d8e]))) (.tip ([0xa1ab7691973954d54483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip ([0xa1ab768d573954d94483b18d8e]))) (.tip
    ([0xa1ab768d974654e54483ad4d8e]))) (.fork (.tip ([0xa1ab768d974854e54353b18d8e])) (.tip
    ([0xa1ab768d973955214463ad4d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d573955194483ad8d8e])) (.tip ([0xa1ab768d973954d54463b20d8e]))) (.tip
    ([0xa1ab768d574854e54363b18d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854e54353b18d8e])) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab7692173554e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip ([0xa1ab768d973954d54483b18d8e]))) (.tip
    ([0xa1ab768d973955194483ad4d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854e54463ad4d8e])) (.tip
    ([0xa1ab768d573954d94483b18d8e]))) (.tip ([0xa1ab7692173954d54363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7691974854e54353ad8d8e])) (.tip ([0xa1ab768d973554e54483b18d8e])))
    (.tip ([0xa1ab768d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xa1ab7692173554e54463ad8d8e]))
    (.tip ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab768d574854d94393b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d973955214463ad4d8e])) (.tip ([0xa1ab768d574854e54363b18d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d573954d94483b18d8e])) (.tip
    ([0xa1ab768d573654e54463b20d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d973955214463ad4d8e])) (.tip ([0xa1ab768e574854d54463ad8d8e]))) (.tip
    ([0xa1ab768d974854d54463ae4d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854d54393b18d8e])) (.tip
    ([0xa1ab768e573654d54483b18d8e]))) (.tip ([0xa1ab7692173554e54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab7692173954d54463ad8d8e])) (.tip ([0xa1ab7692173554e54463ad8d8e]))) (.tip
    ([0xa1ab768d574654d94483ae4d8e]))) (.fork (.fork (.tip ([0xa1ab768d973554e54483b18d8e])) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab768d573955214463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7691974854e54353ad8d8e])) (.tip ([0xa1ab768d973954d54483b18d8e])))
    (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d574654e54483ad8d8e]))
    (.tip ([0xa1ab768d973954d54483b18d8e]))) (.tip ([0xa1ab7692173554e54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768e574654d54483ad8d8e])) (.tip ([0xa1ab768d573954d94483b18d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d574854e54363b18d8e])) (.tip
    ([0xa1ab768d974854e54463ad4d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab7691973954d54483ad8d8e])) (.tip ([0xa1ab768e573654d54463b20d8e]))) (.tip
    ([0xa1ab768e574654d54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7691973955214353ad8d8e])) (.tip
    ([0xa1ab768d573955214363b18d8e]))) (.tip ([0xa1ab768d574854e54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574854e54363b18d8e])) (.tip ([0xa1ab768d974654d54483ae4d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d973554e54483b18d8e])) (.tip
    ([0xa1ab7692173554e54363b18d8e]))) (.tip ([0xa1ab768d574854e54363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7692173554e54363b18d8e])) (.tip ([0xa1ab768d973955214353b18d8e])))
    (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d973954d54483b18d8e]))
    (.tip ([0xa1ab768d573954d94483b18d8e]))) (.tip ([0xa1ab7692173954d54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573955214463ad8d8e])) (.tip ([0xa1ab768d574854e54363b18d8e]))) (.tip
    ([0xa1ab7691973554e54483ad8d8e]))) (.fork (.tip ([0xa1ab768d974854d54463ae4d8e])) (.tip
    ([0xa1ab768d573954d94463b20d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d574854e54363b18d8e])) (.tip ([0xa1ab768d573955214463ad8d8e]))) (.tip
    ([0xa1ab768d573955214463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d974654e54483ad4d8e])) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab7692173954d54363b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d573955214463ad8d8e])) (.tip ([0xa1ab768d974854d54463ae4d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.fork (.tip ([0xa1ab768d973954d54483b18d8e])) (.tip
    ([0xa1ab7692173554e54363b18d8e]))) (.tip ([0xa1ab768d573954d94483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa1ab7692173954d54463ad8d8e])) (.tip ([0xa1ab768e574854d54463ad8d8e])))
    (.tip ([0xa1ab768d574854e54463ad8d8e]))) (.fork (.fork (.tip ([0xa1ab7692173954d54463ad8d8e]))
    (.tip ([0xa1ab768e574654d54483ad8d8e]))) (.tip ([0xa1ab768d573955194483ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d574854e54363b18d8e])) (.tip ([0xa1ab768d573654e54483b18d8e]))) (.tip
    ([0xa1ab768d574654e54483ad8d8e]))) (.fork (.tip ([0xa1ab7692173954d54363b18d8e])) (.tip
    ([0xa1ab768d574854e54463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab7691974854d54393ad8d8e])) (.tip ([0xa1ab768d973954d54463b20d8e]))) (.tip
    ([0xa1ab768d974854e54463ad4d8e]))) (.fork (.fork (.tip ([0xa1ab768d974854d54393b18d8e])) (.tip
    ([0xa1ab768d573654e54483b18d8e]))) (.tip ([0xa1ab7692173954d54463ad8d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab7691973954d54483ad8d8e])) (.tip ([0xa1ab768d574854d94393b18d8e]))) (.tip
    ([0xa1ab768d573955194483ad8d8e]))) (.fork (.tip ([0xa1ab768d574854e54463ad8d8e])) (.tip
    ([0xa1ab768d973955214353b18d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xa1ab768d573955214363b18d8e])) (.tip ([0xa1ab768d573954d94483b18d8e]))) (.tip
    ([0xa1ab768d573954d94483b18d8e]))) (.fork (.fork (.tip ([0xa1ab7691973954d54483ad8d8e])) (.tip
    ([0xa1ab768d573954d94483b18d8e]))) (.tip ([0xa1ab768d973954d54483b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xa1ab768d973554e54463b20d8e])) (.tip ([0xa1ab768d573955214363b18d8e]))) (.tip
    ([0xa1ab7692173554e54463ad8d8e]))) (.fork (.tip ([0xa1ab768d573654e54483b18d8e])) (.tip
    ([0xa1ab768d973554e54463b20d8e])))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x119a365d215393adcd8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.fork (.tip
    ([0xe5a375d215463ad8d8a])) (.tip ([0xdda395cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a375cd95463b20d8a])) (.tip ([0xe5a375cd95463b20d8a]))) (.tip ([0xdda365ce55483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375d215363b18d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.fork
    (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xdda395d215363b18d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55463b20d8a])) (.tip ([0xe5a365cdd5483b18d8a]))) (.tip ([0xe5a375d195483ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0x119a375d215393ad8d8a])) (.tip ([0xd9a375ce55483b18d8a])))
    (.fork (.tip ([0xe5a375cd95483b18d8a])) (.tip ([0xd9a375ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xdda365d215393b18d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395cd95463b20d8a])) (.tip ([0xe5a375d215463ad8d8a]))) (.tip
    ([0xe5a365d215463adcd8a]))) (.fork (.fork (.tip ([0xdda465ce55483ad8d8a])) (.tip
    ([0xdda485ce55363b18d8a]))) (.tip ([0xe5a365d215463adcd8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xdda395d195483ad8d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.fork (.tip
    ([0xdda365d215463ae4d8a])) (.tip ([0xe5a365cdd5483b18d8a])))) (.fork (.fork (.tip
    ([0xdda395cd95463b20d8a])) (.tip ([0xe5a485cdd5363b18d8a]))) (.tip ([0x119a365ce55483adcd8a]))))
    (.fork (.fork (.fork (.tip ([0x121a375ce55463ad8d8a])) (.tip ([0xdda395cd95463b20d8a]))) (.tip
    ([0xe5a375d215463ad8d8a]))) (.fork (.fork (.tip ([0xe5a365d215373b18d8a])) (.tip
    ([0xe5a375cd95483b18d8a]))) (.tip ([0xe5a465cdd5483ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xe5a485cdd5463ad8d8a])) (.tip ([0xdda485ce55363b18d8a]))) (.fork (.tip
    ([0x121a375ce55463ad8d8a])) (.tip ([0xe5a375cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a375d215463ad8d8a])) (.tip ([0xd9a375d215463ae4d8a]))) (.tip ([0xe5a365cdd5483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375d195483ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xd9a375d195483ae4d8a]))) (.fork (.fork (.tip ([0xdda365d215393b18d8a])) (.tip
    ([0xe5a375d215363b18d8a]))) (.tip ([0xe5a485cdd5363b18d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x119a375d215393ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.fork (.tip
    ([0xe5a375d215363b18d8a])) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip
    ([0x121a375ce55463ad8d8a])) (.tip ([0xe5a365d215463adcd8a]))) (.tip ([0xe5a375cd95483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375d215363b18d8a])) (.tip ([0xd9a375d215463ae4d8a]))) (.fork
    (.tip ([0xdda395d215463ad8d8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xe5a485cdd5463ad8d8a])) (.tip ([0xd9a375ce55483b18d8a]))) (.tip ([0xe5a365d215373b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xe5a465d215373ad8d8a])) (.tip ([0xe5a375d215363b18d8a])))
    (.fork (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xd9a375ce55483b18d8a])))) (.fork (.fork (.tip
    ([0x119a375ce55483ad8d8a])) (.tip ([0xe5a485cdd5463ad8d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xe5a485cdd5463ad8d8a]))) (.tip
    ([0xdda395d215463ad8d8a]))) (.fork (.fork (.tip ([0xdda465ce55483ad8d8a])) (.tip
    ([0xdda485ce55363b18d8a]))) (.tip ([0xdda395d195483ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x119a375ce55483ad8d8a])) (.tip ([0xe5a365d215373b18d8a]))) (.fork (.tip
    ([0xd9a375ce55483b18d8a])) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a485cdd5463ad8d8a])) (.tip ([0x121a365ce55373b18d8a]))) (.tip
    ([0x119a375ce55483ad8d8a])))) (.fork (.fork (.fork (.tip ([0xe5a365d215463adcd8a])) (.tip
    ([0xd9a375ce55463b20d8a]))) (.tip ([0xe5a375d215463ad8d8a]))) (.fork (.fork (.tip
    ([0x119a375ce55483ad8d8a])) (.tip ([0xe5a375d215363b18d8a]))) (.tip
    ([0xe5a365d195483adcd8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip
    ([0xd9a375ce55463b20d8a]))) (.fork (.tip ([0x121a375ce55363b18d8a])) (.tip
    ([0xe5a485cdd5363b18d8a])))) (.fork (.fork (.tip ([0xdda465d215393ad8d8a])) (.tip
    ([0xdda395d215363b18d8a]))) (.tip ([0x119a365ce55483adcd8a])))) (.fork (.fork (.fork (.tip
    ([0xe5a375d215463ad8d8a])) (.tip ([0xd9a375ce55463b20d8a]))) (.tip ([0xdda395d195483ad8d8a])))
    (.fork (.fork (.tip ([0xd9a375ce55483b18d8a])) (.tip ([0x121a365ce55373b18d8a]))) (.tip
    ([0x119a375ce55483ad8d8a])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x119a365d215393adcd8a])) (.tip ([0xd9a375d215393b18d8a]))) (.fork (.tip
    ([0xe5a365d215463adcd8a])) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a375d215463ad8d8a])) (.tip ([0xdda365d215393b18d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a465d215373ad8d8a])) (.tip ([0x121a365ce55463adcd8a]))) (.fork
    (.tip ([0xdda395d195483ad8d8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55463ad8d8a])) (.tip ([0xdda395d215363b18d8a]))) (.tip ([0xe5a485cdd5463ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0x119a375d215393ad8d8a])) (.tip ([0xe5a485cdd5363b18d8a])))
    (.fork (.tip ([0xe5a365d215463adcd8a])) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a365d215463adcd8a])) (.tip ([0xdda395d215463ad8d8a]))) (.tip ([0xe5a365d195483adcd8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip
    ([0xe5a485cdd5463ad8d8a]))) (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip
    ([0xdda485ce55363b18d8a]))) (.tip ([0xe5a485cdd5463ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x121a465ce55373ad8d8a])) (.tip ([0xe5a485cdd5463ad8d8a]))) (.fork (.tip
    ([0xdda365d215463ae4d8a])) (.tip ([0xe5a375cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a375cd95463b20d8a])) (.tip ([0xe5a365d215373b18d8a]))) (.tip ([0xdda395d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395cd95463b20d8a])) (.tip ([0xe5a375cd95463b20d8a]))) (.tip
    ([0xe5a365d215463adcd8a]))) (.fork (.fork (.tip ([0xe5a485cdd5463ad8d8a])) (.tip
    ([0xdda395cd95483b18d8a]))) (.tip ([0x119a375ce55483ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x121a465ce55373ad8d8a])) (.tip ([0xd9a375d215463ae4d8a]))) (.fork (.tip
    ([0xdda395d195483ad8d8a])) (.tip ([0x121a375ce55363b18d8a])))) (.fork (.fork (.tip
    ([0x121a365ce55463adcd8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375d195483ad8d8a])) (.tip ([0xdda395cd95463b20d8a]))) (.tip
    ([0xd9a375ce55483b18d8a]))) (.fork (.fork (.tip ([0xe5a365d215463adcd8a])) (.tip
    ([0x121a375ce55363b18d8a]))) (.tip ([0xdda365d215463ae4d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xe5a375d195483ad8d8a])) (.tip ([0x119a375ce55483ad8d8a]))) (.fork (.tip
    ([0xdda365d215463ae4d8a])) (.tip ([0xe5a465cdd5483ad8d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55463ad8d8a])) (.tip ([0xdda465d215393ad8d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395cd95483b18d8a])) (.tip ([0xd9a375ce55463b20d8a]))) (.fork
    (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda365d195483ae4d8a]))) (.tip ([0xe5a485cdd5363b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xdda465ce55483ad8d8a])) (.tip ([0xe5a365d215373b18d8a])))
    (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip ([0xe5a365cdd5483b18d8a])))) (.fork (.fork (.tip
    ([0x121a365ce55373b18d8a])) (.tip ([0xd9a375ce55483b18d8a]))) (.tip ([0xe5a465cdd5483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a465d215373ad8d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip
    ([0xdda465d215393ad8d8a]))) (.fork (.fork (.tip ([0xe5a375d195483ad8d8a])) (.tip
    ([0xe5a375cd95483b18d8a]))) (.tip ([0x121a365ce55373b18d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xe5a465d215373ad8d8a])) (.tip ([0xd9a375ce55483b18d8a]))) (.fork (.tip
    ([0xdda365d195483ae4d8a])) (.tip ([0xdda395cd95483b18d8a])))) (.fork (.fork (.tip
    ([0x119a365d215393adcd8a])) (.tip ([0xe5a375cd95483b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0x121a365ce55463adcd8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xe5a375d215463ad8d8a]))) (.fork (.fork (.tip ([0xd9a375ce55483b18d8a])) (.tip
    ([0xe5a375d215363b18d8a]))) (.tip ([0x119a365ce55483adcd8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xe5a375d215463ad8d8a]))) (.fork (.tip
    ([0xe5a375d215363b18d8a])) (.tip ([0xe5a375d215363b18d8a])))) (.fork (.fork (.tip
    ([0xe5a375d195483ad8d8a])) (.tip ([0xdda365d215393b18d8a]))) (.tip ([0xe5a465cdd5483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375d215363b18d8a])) (.tip ([0xd9a375ce55463b20d8a]))) (.tip
    ([0xd9a375d195483ae4d8a]))) (.fork (.fork (.tip ([0xdda365ce55463b20d8a])) (.tip
    ([0xe5a365cdd5483b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x119a375d215393ad8d8a])) (.tip ([0xdda485ce55463ad8d8a])))
    (.fork (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xe5a365cdd5483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a375cd95463b20d8a])) (.tip ([0xdda395cd95463b20d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a465d215373ad8d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.fork
    (.tip ([0xe5a365d215463adcd8a])) (.tip ([0xdda395d215363b18d8a])))) (.fork (.fork (.tip
    ([0x121a375ce55463ad8d8a])) (.tip ([0xd9a375d215393b18d8a]))) (.tip
    ([0xdda395d215463ad8d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xdda465d215393ad8d8a])) (.tip
    ([0xe5a365cdd5483b18d8a]))) (.fork (.tip ([0x119a365ce55483adcd8a])) (.tip
    ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip ([0xdda365d215393b18d8a])) (.tip
    ([0xd9a375ce55483b18d8a]))) (.tip ([0xe5a375d195483ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xe5a375d215363b18d8a])) (.tip ([0xdda395d215463ad8d8a]))) (.tip ([0xe5a375d215363b18d8a])))
    (.fork (.fork (.tip ([0xdda465ce55483ad8d8a])) (.tip ([0x121a375ce55363b18d8a]))) (.tip
    ([0xe5a485cdd5463ad8d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x121a365ce55373b18d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.fork (.tip
    ([0xdda365d215463ae4d8a])) (.tip ([0xe5a375cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a485cdd5463ad8d8a])) (.tip ([0xe5a365d215373b18d8a]))) (.tip ([0xdda395d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip ([0xe5a375cd95463b20d8a]))) (.tip
    ([0xe5a375d215463ad8d8a]))) (.fork (.fork (.tip ([0xe5a485cdd5463ad8d8a])) (.tip
    ([0xe5a375cd95483b18d8a]))) (.tip ([0x119a375ce55483ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x121a375ce55363b18d8a])) (.tip ([0x121a365ce55373b18d8a]))) (.fork (.tip
    ([0xe5a375d195483ad8d8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xe5a365d215373b18d8a])) (.tip ([0xdda365d215463ae4d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a465cdd5483ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xd9a375d195483ae4d8a]))) (.fork (.fork (.tip ([0xe5a365cdd5483b18d8a])) (.tip
    ([0xe5a375d215363b18d8a]))) (.tip ([0xdda485ce55363b18d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x121a375ce55463ad8d8a])) (.tip ([0x119a375ce55483ad8d8a]))) (.fork (.tip
    ([0xe5a365d215373b18d8a])) (.tip ([0xdda465ce55483ad8d8a])))) (.fork (.fork (.tip
    ([0x121a375ce55463ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip ([0xe5a365cdd5483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0x121a375ce55363b18d8a])) (.tip ([0xdda365d215463ae4d8a]))) (.fork
    (.tip ([0xdda395d215463ad8d8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xe5a365cdd5483b18d8a])) (.tip ([0xd9a375d195483ae4d8a]))) (.tip ([0xdda395d215363b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xe5a465cdd5483ad8d8a])) (.tip ([0xe5a365d215373b18d8a])))
    (.fork (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xe5a365cdd5483b18d8a])))) (.fork (.fork (.tip
    ([0x121a375ce55463ad8d8a])) (.tip ([0xe5a365cdd5463b20d8a]))) (.tip ([0xe5a365d195483adcd8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip
    ([0xdda395d215463ad8d8a]))) (.fork (.fork (.tip ([0xe5a375d195483ad8d8a])) (.tip
    ([0xe5a375cd95483b18d8a]))) (.tip ([0xe5a365d215373b18d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x119a375ce55483ad8d8a])) (.tip ([0xe5a365d215373b18d8a]))) (.fork (.tip
    ([0xd9a375ce55483b18d8a])) (.tip ([0xdda395cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a365cdd5463b20d8a])) (.tip ([0xe5a365cdd5483b18d8a]))) (.tip ([0xe5a465cdd5483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0x121a365ce55463adcd8a])) (.tip ([0xd9a375ce55463b20d8a]))) (.tip
    ([0xe5a375d215463ad8d8a]))) (.fork (.fork (.tip ([0x119a375ce55483ad8d8a])) (.tip
    ([0xdda395d215363b18d8a]))) (.tip ([0x119a365ce55483adcd8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xdda485ce55463ad8d8a])) (.tip ([0xd9a375ce55463b20d8a]))) (.fork (.tip
    ([0x121a375ce55363b18d8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda395d215363b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xd9a375ce55463b20d8a]))) (.tip
    ([0xd9a375d195483ae4d8a]))) (.fork (.fork (.tip ([0xd9a375d215463ae4d8a])) (.tip
    ([0xe5a375cd95483b18d8a]))) (.tip ([0xe5a365d215373b18d8a])))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x121a365ce55463adcd8a])) (.tip ([0xd9a375d215393b18d8a]))) (.fork
    (.tip ([0xe5a375d215363b18d8a])) (.tip ([0xdda365d195483ae4d8a])))) (.fork (.fork (.tip
    ([0x121a375ce55463ad8d8a])) (.tip ([0xe5a365cdd5483b18d8a]))) (.tip
    ([0x119a375ce55483ad8d8a])))) (.fork (.fork (.fork (.tip ([0xe5a365d215373b18d8a])) (.tip
    ([0xdda395d215463ad8d8a]))) (.fork (.tip ([0xdda395d195483ad8d8a])) (.tip
    ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip
    ([0xd9a375ce55483b18d8a]))) (.tip ([0xdda365d215393b18d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xe5a465d215373ad8d8a])) (.tip ([0xe5a375d215363b18d8a]))) (.fork (.tip
    ([0xdda365d215463ae4d8a])) (.tip ([0xd9a375ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a365d195483adcd8a])) (.tip ([0x121a375ce55463ad8d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip
    ([0xe5a485cdd5363b18d8a]))) (.fork (.fork (.tip ([0xdda465ce55483ad8d8a])) (.tip
    ([0xe5a485cdd5363b18d8a]))) (.tip ([0xdda395d215463ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xdda465ce55483ad8d8a])) (.tip ([0xd9a375d215393b18d8a]))) (.fork (.tip
    ([0xdda365d195483ae4d8a])) (.tip ([0xd9a375ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a485cdd5463ad8d8a])) (.tip ([0x121a365ce55373b18d8a]))) (.tip ([0xdda365d195483ae4d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375d215363b18d8a])) (.tip ([0xe5a365cdd5463b20d8a]))) (.tip
    ([0xe5a375d215463ad8d8a]))) (.fork (.fork (.tip ([0xe5a365cdd5463b20d8a])) (.tip
    ([0xe5a365cdd5483b18d8a]))) (.tip ([0xdda485ce55363b18d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xd9a375d215463ae4d8a]))) (.fork (.tip
    ([0xdda395d195483ad8d8a])) (.tip ([0x121a375ce55363b18d8a])))) (.fork (.fork (.tip
    ([0x119a375d215393ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip ([0xe5a365d195483adcd8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xe5a375d195483ad8d8a]))) (.fork (.fork (.tip ([0xe5a365cdd5463b20d8a])) (.tip
    ([0x121a375ce55363b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xe5a375d215363b18d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.fork (.tip
    ([0xd9a375d215463ae4d8a])) (.tip ([0xe5a465cdd5483ad8d8a])))) (.fork (.fork (.tip
    ([0x121a365ce55463adcd8a])) (.tip ([0xe5a365cdd5483b18d8a]))) (.tip
    ([0x119a375ce55483ad8d8a])))) (.fork (.fork (.fork (.tip ([0xdda395d215463ad8d8a])) (.tip
    ([0xdda365ce55463b20d8a]))) (.tip ([0xe5a375d215463ad8d8a]))) (.fork (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0xdda465ce55483ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xe5a485cdd5463ad8d8a])) (.tip ([0x121a375ce55363b18d8a])))
    (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip ([0xe5a375cd95483b18d8a])))) (.fork (.fork (.tip
    ([0x121a465ce55373ad8d8a])) (.tip ([0xe5a375cd95483b18d8a]))) (.tip ([0xe5a465cdd5483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0x121a465ce55373ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xdda465d215393ad8d8a]))) (.fork (.fork (.tip ([0xe5a375cd95483b18d8a])) (.tip
    ([0xe5a375cd95483b18d8a]))) (.tip ([0xe5a485cdd5363b18d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xdda465d215393ad8d8a])) (.tip ([0xd9a375ce55483b18d8a]))) (.fork (.tip
    ([0xe5a375cd95483b18d8a])) (.tip ([0xdda395cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xd9a375d215393b18d8a])) (.tip ([0xe5a365cdd5483b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a365cdd5463b20d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xe5a375d215463ad8d8a]))) (.fork (.fork (.tip ([0xe5a465cdd5483ad8d8a])) (.tip
    ([0xdda395d215363b18d8a]))) (.tip ([0xdda395d215463ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xe5a365d215463adcd8a]))) (.fork (.tip
    ([0xe5a375d215463ad8d8a])) (.tip ([0xe5a485cdd5363b18d8a])))) (.fork (.fork (.tip
    ([0xe5a375d195483ad8d8a])) (.tip ([0xe5a365cdd5483b18d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375cd95463b20d8a])) (.tip ([0xe5a375cd95463b20d8a]))) (.tip
    ([0xdda365ce55483b18d8a]))) (.fork (.fork (.tip ([0xe5a375d215463ad8d8a])) (.tip
    ([0xdda395cd95483b18d8a]))) (.tip ([0x119a375ce55483ad8d8a])))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x119a365ce55483adcd8a])) (.tip
    ([0xdda465ce55483ad8d8a]))) (.fork (.tip ([0xdda395d215463ad8d8a])) (.tip
    ([0xe5a365cdd5483b18d8a])))) (.fork (.fork (.tip ([0xdda395cd95463b20d8a])) (.tip
    ([0xdda395cd95463b20d8a]))) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.fork (.tip
    ([0xdda395d215363b18d8a])) (.tip ([0x121a375ce55463ad8d8a]))) (.fork (.tip
    ([0xdda395d215463ad8d8a])) (.tip ([0xe5a375d215363b18d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55463b20d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0xe5a365d195483adcd8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0x119a375d215393ad8d8a])) (.tip ([0xd9a375ce55483b18d8a])))
    (.fork (.tip ([0xdda395cd95483b18d8a])) (.tip ([0xd9a375ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xdda365d215393b18d8a])) (.tip ([0xd9a375ce55483b18d8a]))) (.tip ([0xdda395d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395cd95463b20d8a])) (.tip ([0xdda395d215463ad8d8a]))) (.tip
    ([0xdda365d215463ae4d8a]))) (.fork (.fork (.tip ([0xe5a465cdd5483ad8d8a])) (.tip
    ([0x121a375ce55363b18d8a]))) (.tip ([0xe5a485cdd5463ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xe5a365d215373b18d8a])) (.tip ([0x121a375ce55463ad8d8a]))) (.fork (.tip
    ([0xdda365d215463ae4d8a])) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a485cdd5463ad8d8a])) (.tip ([0xe5a485cdd5363b18d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip ([0xe5a375cd95463b20d8a]))) (.tip
    ([0xdda395d215463ad8d8a]))) (.fork (.fork (.tip ([0xe5a365cdd5483b18d8a])) (.tip
    ([0xdda395cd95483b18d8a]))) (.tip ([0xe5a465cdd5483ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xdda485ce55463ad8d8a])) (.tip ([0x121a365ce55373b18d8a]))) (.fork (.tip
    ([0xe5a375d195483ad8d8a])) (.tip ([0xdda395cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xdda395d215463ad8d8a])) (.tip ([0xdda365d215463ae4d8a]))) (.tip ([0xdda365ce55483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375d195483ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xd9a375d195483ae4d8a]))) (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip
    ([0xdda395d215363b18d8a]))) (.tip ([0xe5a485cdd5363b18d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x119a375ce55483ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.fork (.tip
    ([0xe5a365d215373b18d8a])) (.tip ([0xdda465ce55483ad8d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55463ad8d8a])) (.tip ([0xdda365d215463ae4d8a]))) (.tip ([0xe5a375cd95483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0x121a375ce55363b18d8a])) (.tip ([0xdda365d215463ae4d8a]))) (.fork
    (.tip ([0xdda395d215463ad8d8a])) (.tip ([0x121a375ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xe5a485cdd5463ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0xdda395d215363b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xdda465d215393ad8d8a])) (.tip ([0xdda395d215363b18d8a])))
    (.fork (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a375d215463ad8d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip ([0xdda395d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395d215463ad8d8a])) (.tip ([0x121a375ce55463ad8d8a]))) (.tip
    ([0xe5a375d215463ad8d8a]))) (.fork (.fork (.tip ([0xe5a365cdd5483b18d8a])) (.tip
    ([0xdda395cd95483b18d8a]))) (.tip ([0xdda395d195483ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x119a375ce55483ad8d8a])) (.tip ([0xdda365d215393b18d8a]))) (.fork (.tip
    ([0xd9a375ce55483b18d8a])) (.tip ([0xdda395cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55463ad8d8a])) (.tip ([0xe5a365cdd5483b18d8a]))) (.tip ([0xe5a465cdd5483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0x121a375ce55463ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xdda395d215463ad8d8a]))) (.fork (.fork (.tip ([0xdda465ce55483ad8d8a])) (.tip
    ([0xe5a375d215363b18d8a]))) (.tip ([0x119a375ce55483ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xe5a485cdd5463ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.fork (.tip
    ([0xdda485ce55363b18d8a])) (.tip ([0xe5a485cdd5363b18d8a])))) (.fork (.fork (.tip
    ([0xdda465d215393ad8d8a])) (.tip ([0xe5a375d215363b18d8a]))) (.tip ([0xdda465d215393ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395d215463ad8d8a])) (.tip ([0xd9a375ce55463b20d8a]))) (.tip
    ([0xdda365d195483ae4d8a]))) (.fork (.fork (.tip ([0xe5a365cdd5483b18d8a])) (.tip
    ([0xe5a375cd95483b18d8a]))) (.tip ([0x119a375ce55483ad8d8a])))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xe5a365d215463adcd8a])) (.tip ([0xdda365d215393b18d8a]))) (.fork
    (.tip ([0xdda395d215363b18d8a])) (.tip ([0xdda365d195483ae4d8a])))) (.fork (.fork (.tip
    ([0xe5a375d215463ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0x119a375ce55483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda465d215393ad8d8a])) (.tip ([0xe5a375d215463ad8d8a]))) (.fork
    (.tip ([0xe5a375d195483ad8d8a])) (.tip ([0xe5a485cdd5363b18d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55463ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0xe5a485cdd5463ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0x119a365d215393adcd8a])) (.tip ([0xdda485ce55363b18d8a])))
    (.fork (.tip ([0xdda395d215463ad8d8a])) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip
    ([0x121a365ce55463adcd8a])) (.tip ([0x121a375ce55463ad8d8a]))) (.tip
    ([0xdda365d195483ae4d8a])))) (.fork (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip
    ([0x121a375ce55463ad8d8a]))) (.tip ([0xe5a485cdd5463ad8d8a]))) (.fork (.fork (.tip
    ([0xe5a465cdd5483ad8d8a])) (.tip ([0x121a375ce55363b18d8a]))) (.tip
    ([0xe5a375d215463ad8d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe5a375d215463ad8d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.fork (.tip
    ([0xdda365d215463ae4d8a])) (.tip ([0xdda395cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xdda395cd95463b20d8a])) (.tip ([0xdda365d215393b18d8a]))) (.tip ([0xe5a365d195483adcd8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395cd95463b20d8a])) (.tip ([0xdda395cd95463b20d8a]))) (.tip
    ([0xe5a375d215463ad8d8a]))) (.fork (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip
    ([0xe5a365cdd5483b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x121a365ce55373b18d8a])) (.tip ([0xdda365d215463ae4d8a]))) (.fork (.tip
    ([0xdda395d195483ad8d8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xdda365d215393b18d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip ([0xdda395d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375d195483ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xd9a375ce55483b18d8a]))) (.fork (.fork (.tip ([0xdda365ce55463b20d8a])) (.tip
    ([0x121a375ce55363b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xdda395d195483ad8d8a])) (.tip ([0x119a375ce55483ad8d8a]))) (.fork (.tip
    ([0xd9a375d215463ae4d8a])) (.tip ([0xe5a465cdd5483ad8d8a])))) (.fork (.fork (.tip
    ([0x121a375ce55463ad8d8a])) (.tip ([0xdda395d215463ad8d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.fork
    (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xd9a375ce55483b18d8a]))) (.tip
    ([0x121a465ce55373ad8d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0xe5a465cdd5483ad8d8a]))
    (.tip ([0xdda365d215393b18d8a]))) (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip
    ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip ([0xe5a465d215373ad8d8a])) (.tip
    ([0xdda365ce55483b18d8a]))) (.tip ([0xdda465ce55483ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xe5a465d215373ad8d8a])) (.tip ([0xd9a375ce55463b20d8a]))) (.tip ([0xe5a465d215373ad8d8a])))
    (.fork (.fork (.tip ([0xdda395d195483ad8d8a])) (.tip ([0xe5a375cd95483b18d8a]))) (.tip
    ([0x121a365ce55373b18d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xdda465d215393ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.fork (.tip
    ([0xe5a375cd95483b18d8a])) (.tip ([0xe5a375cd95483b18d8a])))) (.fork (.fork (.tip
    ([0x119a365ce55483adcd8a])) (.tip ([0xe5a365cdd5483b18d8a]))) (.tip ([0xe5a465cdd5483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375cd95463b20d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xdda395d215463ad8d8a]))) (.fork (.fork (.tip ([0xe5a465cdd5483ad8d8a])) (.tip
    ([0xe5a375d215363b18d8a]))) (.tip ([0xe5a375d215463ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xdda395d215463ad8d8a])) (.tip ([0xe5a375d215463ad8d8a]))) (.fork (.tip
    ([0xdda395d215363b18d8a])) (.tip ([0xe5a485cdd5363b18d8a])))) (.fork (.fork (.tip
    ([0xdda395d195483ad8d8a])) (.tip ([0xe5a365d215373b18d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375cd95463b20d8a])) (.tip ([0xe5a365cdd5463b20d8a]))) (.tip
    ([0xdda365ce55483b18d8a]))) (.fork (.fork (.tip ([0xe5a365d215463adcd8a])) (.tip
    ([0xe5a375cd95483b18d8a]))) (.tip ([0x119a375ce55483ad8d8a]))))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x119a365d215393adcd8a])) (.tip ([0xdda485ce55463ad8d8a])))
    (.fork (.tip ([0xe5a365d215463adcd8a])) (.tip ([0xe5a365cdd5483b18d8a])))) (.fork (.fork (.tip
    ([0xdda395cd95463b20d8a])) (.tip ([0xdda395cd95463b20d8a]))) (.tip ([0xdda395d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda465d215393ad8d8a])) (.tip ([0x121a365ce55463adcd8a]))) (.fork
    (.tip ([0xe5a375d195483ad8d8a])) (.tip ([0xe5a485cdd5363b18d8a])))) (.fork (.fork (.tip
    ([0x121a375ce55463ad8d8a])) (.tip ([0xdda395d215363b18d8a]))) (.tip
    ([0xdda485ce55463ad8d8a]))))) (.fork (.fork (.fork (.fork (.tip ([0x119a375d215393ad8d8a]))
    (.tip ([0xe5a365cdd5483b18d8a]))) (.fork (.tip ([0xe5a375d215463ad8d8a])) (.tip
    ([0xd9a375ce55483b18d8a])))) (.fork (.fork (.tip ([0xdda365d215393b18d8a])) (.tip
    ([0xdda395d215463ad8d8a]))) (.tip ([0xdda395d195483ad8d8a])))) (.fork (.fork (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0x121a375ce55463ad8d8a]))) (.tip ([0xdda395d215363b18d8a])))
    (.fork (.fork (.tip ([0xe5a365cdd5483b18d8a])) (.tip ([0x121a375ce55363b18d8a]))) (.tip
    ([0xe5a485cdd5463ad8d8a])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe5a465d215373ad8d8a])) (.tip ([0x121a375ce55463ad8d8a]))) (.fork (.tip
    ([0xdda365d215463ae4d8a])) (.tip ([0xdda395cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a365cdd5463b20d8a])) (.tip ([0xdda365d215393b18d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375cd95463b20d8a])) (.tip ([0xdda395cd95463b20d8a]))) (.tip
    ([0xdda395d215463ad8d8a]))) (.fork (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip
    ([0xe5a375cd95483b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x121a465ce55373ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.fork (.tip
    ([0xe5a365d195483adcd8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xdda365d215393b18d8a])) (.tip ([0xd9a375ce55463b20d8a]))) (.tip ([0xdda395d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a465cdd5483ad8d8a])) (.tip ([0xdda395cd95463b20d8a]))) (.tip
    ([0xd9a375d195483ae4d8a]))) (.fork (.fork (.tip ([0xdda365d215463ae4d8a])) (.tip
    ([0xdda395d215363b18d8a]))) (.tip ([0xdda365ce55483b18d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.fork (.tip
    ([0xe5a365d215373b18d8a])) (.tip ([0xe5a465cdd5483ad8d8a])))) (.fork (.fork (.tip
    ([0x121a375ce55463ad8d8a])) (.tip ([0xe5a365cdd5463b20d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a375cd95483b18d8a])) (.tip ([0xd9a375ce55463b20d8a]))) (.fork
    (.tip ([0xdda395d215463ad8d8a])) (.tip ([0xd9a375ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda365d195483ae4d8a]))) (.tip ([0xdda485ce55363b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xe5a465cdd5483ad8d8a])) (.tip ([0xdda365d215393b18d8a])))
    (.fork (.tip ([0xe5a365d215463adcd8a])) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xe5a365d215373b18d8a])) (.tip ([0xd9a375d215393b18d8a]))) (.tip ([0xdda365d195483ae4d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395d215463ad8d8a])) (.tip ([0x121a375ce55463ad8d8a]))) (.tip
    ([0xe5a465d215373ad8d8a]))) (.fork (.fork (.tip ([0xdda395d195483ad8d8a])) (.tip
    ([0xe5a375cd95483b18d8a]))) (.tip ([0xe5a365d215373b18d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xe5a465d215373ad8d8a])) (.tip ([0xdda365d215393b18d8a]))) (.fork (.tip
    ([0xe5a365d195483adcd8a])) (.tip ([0xe5a375cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55463b20d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0xe5a465cdd5483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0x121a365ce55463adcd8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xdda395d215463ad8d8a]))) (.fork (.fork (.tip ([0xdda465ce55483ad8d8a])) (.tip
    ([0xe5a375d215363b18d8a]))) (.tip ([0x119a365ce55483adcd8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xe5a485cdd5363b18d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0xe5a375d215363b18d8a])))) (.fork (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda365d195483ae4d8a]))) (.tip ([0xe5a465cdd5483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395d215463ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xd9a375d195483ae4d8a]))) (.fork (.fork (.tip ([0xd9a375ce55463b20d8a])) (.tip
    ([0xe5a365cdd5483b18d8a]))) (.tip ([0xdda465ce55483ad8d8a])))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xe5a365d195483adcd8a])) (.tip ([0xdda365d215393b18d8a]))) (.fork
    (.tip ([0xe5a375d215363b18d8a])) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55463ad8d8a])) (.tip ([0xdda365d215463ae4d8a]))) (.tip ([0x119a365ce55483adcd8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365d215393b18d8a])) (.tip ([0xd9a375d215463ae4d8a]))) (.fork
    (.tip ([0xe5a375d195483ad8d8a])) (.tip ([0x121a375ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55463ad8d8a])) (.tip ([0xd9a375ce55483b18d8a]))) (.tip ([0xdda365ce55483b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xe5a465d215373ad8d8a])) (.tip ([0xdda395d215363b18d8a])))
    (.fork (.tip ([0xe5a375d215463ad8d8a])) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip
    ([0x119a375d215393ad8d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip ([0xdda395d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xe5a485cdd5463ad8d8a]))) (.tip
    ([0xe5a375d215463ad8d8a]))) (.fork (.fork (.tip ([0xe5a465cdd5483ad8d8a])) (.tip
    ([0xe5a485cdd5363b18d8a]))) (.tip ([0xdda485ce55463ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x119a375ce55483ad8d8a])) (.tip ([0xd9a375d215393b18d8a]))) (.fork (.tip
    ([0xd9a375d195483ae4d8a])) (.tip ([0xd9a375ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55463ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0x119a375ce55483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a365d215463adcd8a])) (.tip ([0xe5a365cdd5463b20d8a]))) (.tip
    ([0xdda395d215463ad8d8a]))) (.fork (.fork (.tip ([0xe5a375cd95463b20d8a])) (.tip
    ([0xdda395cd95483b18d8a]))) (.tip ([0xe5a485cdd5363b18d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xe5a485cdd5463ad8d8a])) (.tip ([0xdda365d215463ae4d8a]))) (.fork (.tip
    ([0xdda395d195483ad8d8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xdda465d215393ad8d8a])) (.tip ([0xe5a375d215363b18d8a]))) (.tip ([0xe5a365d195483adcd8a]))))
    (.fork (.fork (.fork (.tip ([0x121a375ce55463ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xe5a375d195483ad8d8a]))) (.fork (.fork (.tip ([0xd9a375d215393b18d8a])) (.tip
    ([0xdda485ce55363b18d8a]))) (.tip ([0x119a375ce55483ad8d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xe5a375d195483ad8d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.fork (.tip
    ([0xd9a375d215463ae4d8a])) (.tip ([0xdda395d195483ad8d8a])))) (.fork (.fork (.tip
    ([0xe5a375cd95463b20d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0x119a375ce55483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0x121a375ce55463ad8d8a])) (.tip ([0xe5a375cd95463b20d8a]))) (.tip
    ([0xdda395d215463ad8d8a]))) (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip
    ([0xe5a375cd95483b18d8a]))) (.tip ([0xdda485ce55463ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xe5a485cdd5463ad8d8a])) (.tip ([0x121a375ce55363b18d8a]))) (.fork (.tip
    ([0x121a375ce55463ad8d8a])) (.tip ([0xe5a375cd95483b18d8a])))) (.fork (.fork (.tip
    ([0x121a465ce55373ad8d8a])) (.tip ([0xdda395cd95483b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0x121a465ce55373ad8d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip
    ([0xe5a375cd95483b18d8a]))) (.fork (.fork (.tip ([0xdda395cd95483b18d8a])) (.tip
    ([0xe5a375cd95483b18d8a]))) (.tip ([0xdda485ce55363b18d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x119a375d215393ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.fork (.tip
    ([0xdda395cd95483b18d8a])) (.tip ([0xd9a375ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xd9a375d215393b18d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0xe5a365cdd5483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xe5a365cdd5463b20d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip
    ([0xdda395d215463ad8d8a]))) (.fork (.fork (.tip ([0xe5a465cdd5483ad8d8a])) (.tip
    ([0xe5a375d215363b18d8a]))) (.tip ([0xe5a375d215463ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xdda395d215463ad8d8a])) (.tip ([0x121a375ce55463ad8d8a]))) (.fork (.tip
    ([0xe5a375d215463ad8d8a])) (.tip ([0xe5a375d215363b18d8a])))) (.fork (.fork (.tip
    ([0xdda395d195483ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0xe5a375d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395cd95463b20d8a])) (.tip ([0xdda395cd95463b20d8a]))) (.tip
    ([0xdda365ce55483b18d8a]))) (.fork (.fork (.tip ([0xdda395d215463ad8d8a])) (.tip
    ([0xe5a375cd95483b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xdda365d215393b18d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.fork (.tip
    ([0xdda365d215463ae4d8a])) (.tip ([0xdda465d215393ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365d215393b18d8a])) (.tip ([0xdda485ce55363b18d8a]))) (.tip ([0xdda365d215393b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395cd95463b20d8a])) (.tip ([0xdda485ce55363b18d8a]))) (.fork
    (.tip ([0xdda365d215393b18d8a])) (.tip ([0xdda395d195483ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365d215393b18d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0xdda485ce55463ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xdda365d215393b18d8a])) (.tip ([0xdda395cd95463b20d8a])))
    (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip ([0xdda395d195483ad8d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55463ad8d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip ([0xdda365d195483ae4d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365d215463ae4d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip
    ([0xdda365ce55483b18d8a]))) (.fork (.fork (.tip ([0xdda395d215463ad8d8a])) (.tip
    ([0xdda365d215463ae4d8a]))) (.tip ([0xdda465ce55483ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda365d215393b18d8a])))) (.fork (.fork (.tip
    ([0xdda365d215393b18d8a])) (.tip ([0xdda365d215463ae4d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395d195483ad8d8a])) (.tip ([0xdda395d215463ad8d8a]))) (.fork
    (.tip ([0xdda365ce55463b20d8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55463ad8d8a])) (.tip ([0xdda395d215463ad8d8a]))) (.tip ([0xdda365ce55483b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xdda365d195483ae4d8a])) (.tip ([0xdda365d195483ae4d8a])))
    (.fork (.tip ([0xdda395d195483ad8d8a])) (.tip ([0xdda395cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.tip ([0xdda365ce55483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365d215463ae4d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip
    ([0xdda485ce55463ad8d8a]))) (.fork (.fork (.tip ([0xdda365d195483ae4d8a])) (.tip
    ([0xdda395d215363b18d8a]))) (.tip ([0xdda365ce55483b18d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xdda365d215463ae4d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.fork (.tip
    ([0xdda395d215363b18d8a])) (.tip ([0xdda465ce55483ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365d215393b18d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.tip ([0xdda395d215363b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda485ce55363b18d8a])) (.tip ([0xdda365d215463ae4d8a]))) (.fork
    (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda395d215463ad8d8a]))) (.tip ([0xdda365ce55483b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xdda365d215463ae4d8a])) (.tip ([0xdda465ce55483ad8d8a])))
    (.fork (.tip ([0xdda395cd95483b18d8a])) (.tip ([0xdda395cd95463b20d8a])))) (.fork (.fork (.tip
    ([0xdda365d195483ae4d8a])) (.tip ([0xdda395d215463ad8d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip ([0xdda365d215463ae4d8a]))) (.tip
    ([0xdda485ce55463ad8d8a]))) (.fork (.fork (.tip ([0xdda365d215393b18d8a])) (.tip
    ([0xdda395d215463ad8d8a]))) (.tip ([0xdda485ce55463ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xdda365ce55463b20d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.fork (.tip
    ([0xdda395d215463ad8d8a])) (.tip ([0xdda485ce55463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0xdda395cd95483b18d8a]))) (.tip ([0xdda365ce55483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda485ce55363b18d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.tip
    ([0xdda485ce55363b18d8a]))) (.fork (.fork (.tip ([0xdda365d215463ae4d8a])) (.tip
    ([0xdda395d215463ad8d8a]))) (.tip ([0xdda365ce55463b20d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xdda365d195483ae4d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda395d215363b18d8a])))) (.fork (.fork (.tip
    ([0xdda395cd95483b18d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip ([0xdda395d215363b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda465d215393ad8d8a])) (.tip ([0xdda395d215463ad8d8a]))) (.tip
    ([0xdda395d215363b18d8a]))) (.fork (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip
    ([0xdda395d215463ad8d8a]))) (.tip ([0xdda365ce55483b18d8a])))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.fork
    (.tip ([0xdda365d195483ae4d8a])) (.tip ([0xdda485ce55463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.tip ([0xdda365ce55463b20d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395cd95463b20d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.fork
    (.tip ([0xdda365d195483ae4d8a])) (.tip ([0xdda395d215463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365d215393b18d8a])) (.tip ([0xdda465d215393ad8d8a]))) (.tip ([0xdda465ce55483ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xdda365ce55463b20d8a])) (.tip ([0xdda395cd95483b18d8a])))
    (.fork (.tip ([0xdda365d215393b18d8a])) (.tip ([0xdda465d215393ad8d8a])))) (.fork (.fork (.tip
    ([0xdda395cd95463b20d8a])) (.tip ([0xdda395cd95463b20d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda395d195483ad8d8a]))) (.tip
    ([0xdda365ce55463b20d8a]))) (.fork (.fork (.tip ([0xdda485ce55363b18d8a])) (.tip
    ([0xdda395d195483ad8d8a]))) (.tip ([0xdda365d215463ae4d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda365d215393b18d8a]))) (.fork (.tip
    ([0xdda485ce55363b18d8a])) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xdda365d195483ae4d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip ([0xdda465d215393ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda485ce55363b18d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.tip
    ([0xdda365ce55463b20d8a]))) (.fork (.fork (.tip ([0xdda465ce55483ad8d8a])) (.tip
    ([0xdda395d215363b18d8a]))) (.tip ([0xdda395d195483ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xdda465ce55483ad8d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.fork (.tip
    ([0xdda365ce55463b20d8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip ([0xdda365ce55483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365d215463ae4d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip
    ([0xdda395cd95483b18d8a]))) (.fork (.fork (.tip ([0xdda485ce55363b18d8a])) (.tip
    ([0xdda395cd95483b18d8a]))) (.tip ([0xdda365d215393b18d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xdda365ce55463b20d8a])) (.tip ([0xdda395cd95483b18d8a]))) (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0xdda395d195483ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365d215393b18d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395d215463ad8d8a])) (.tip ([0xdda395d215363b18d8a]))) (.fork
    (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda395cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xdda395d215463ad8d8a])) (.tip ([0xdda395d195483ad8d8a]))) (.tip ([0xdda395d195483ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xdda395d215363b18d8a])) (.tip ([0xdda395d215363b18d8a])))
    (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0xdda365ce55463b20d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.tip
    ([0xdda365ce55463b20d8a]))) (.fork (.fork (.tip ([0xdda485ce55363b18d8a])) (.tip
    ([0xdda465d215393ad8d8a]))) (.tip ([0xdda395cd95463b20d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xdda465ce55483ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda485ce55463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365d215463ae4d8a])) (.tip ([0xdda395cd95483b18d8a]))) (.tip ([0xdda485ce55463ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365d215393b18d8a])) (.tip ([0xdda365d195483ae4d8a]))) (.tip
    ([0xdda465ce55483ad8d8a]))) (.fork (.fork (.tip ([0xdda365d215463ae4d8a])) (.tip
    ([0xdda485ce55363b18d8a]))) (.tip ([0xdda395cd95483b18d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xdda365d215463ae4d8a])) (.tip ([0xdda395cd95483b18d8a]))) (.fork (.tip
    ([0xdda465d215393ad8d8a])) (.tip ([0xdda395d215463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365d215463ae4d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.tip ([0xdda395cd95483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395d195483ad8d8a])) (.tip ([0xdda395d215463ad8d8a]))) (.tip
    ([0xdda485ce55463ad8d8a]))) (.fork (.fork (.tip ([0xdda395d215463ad8d8a])) (.tip
    ([0xdda485ce55363b18d8a]))) (.tip ([0xdda395d215363b18d8a]))))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xdda365d215393b18d8a])) (.tip ([0xdda365d195483ae4d8a])))
    (.fork (.tip ([0xdda485ce55363b18d8a])) (.tip ([0xdda395d215463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0xdda395cd95483b18d8a]))) (.tip ([0xdda365ce55483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395cd95463b20d8a])) (.tip ([0xdda365d195483ae4d8a]))) (.fork
    (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda485ce55463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55463b20d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.tip ([0xdda485ce55463ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xdda365d215463ae4d8a])) (.tip ([0xdda395d215363b18d8a])))
    (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda485ce55463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55463ad8d8a])) (.tip ([0xdda365d215463ae4d8a]))) (.tip ([0xdda395d215363b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip
    ([0xdda365d215393b18d8a]))) (.fork (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip
    ([0xdda485ce55363b18d8a]))) (.tip ([0xdda395d215463ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xdda485ce55363b18d8a])) (.tip ([0xdda365d215393b18d8a]))) (.fork (.tip
    ([0xdda395d215363b18d8a])) (.tip ([0xdda395d215463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0xdda395d195483ad8d8a]))) (.tip ([0xdda365ce55463b20d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365d195483ae4d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.fork
    (.tip ([0xdda485ce55463ad8d8a])) (.tip ([0xdda485ce55363b18d8a])))) (.fork (.fork (.tip
    ([0xdda395d215463ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0xdda365ce55483b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xdda465d215393ad8d8a])) (.tip ([0xdda395cd95483b18d8a])))
    (.fork (.tip ([0xdda365d215393b18d8a])) (.tip ([0xdda395d195483ad8d8a])))) (.fork (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda395d215463ad8d8a]))) (.tip ([0xdda395d195483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip
    ([0xdda365ce55483b18d8a]))) (.fork (.fork (.tip ([0xdda365d215393b18d8a])) (.tip
    ([0xdda395cd95483b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda395d195483ad8d8a]))) (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0xdda465ce55483ad8d8a])))) (.fork (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip ([0xdda485ce55463ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda485ce55363b18d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.fork
    (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda465ce55483ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0xdda365ce55483b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xdda365d215393b18d8a])) (.tip ([0xdda395d215463ad8d8a])))
    (.fork (.tip ([0xdda485ce55363b18d8a])) (.tip ([0xdda395d215463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55363b18d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.tip ([0xdda395d215463ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda465d215393ad8d8a])) (.tip ([0xdda395d195483ad8d8a]))) (.tip
    ([0xdda365ce55463b20d8a]))) (.fork (.fork (.tip ([0xdda365d215393b18d8a])) (.tip
    ([0xdda465d215393ad8d8a]))) (.tip ([0xdda395d215463ad8d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xdda365d195483ae4d8a])) (.tip ([0xdda395cd95483b18d8a]))) (.fork (.tip
    ([0xdda365d195483ae4d8a])) (.tip ([0xdda365ce55463b20d8a])))) (.fork (.fork (.tip
    ([0xdda365d215463ae4d8a])) (.tip ([0xdda395cd95483b18d8a]))) (.tip ([0xdda485ce55463ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365ce55463b20d8a])) (.tip ([0xdda485ce55363b18d8a]))) (.tip
    ([0xdda365d215463ae4d8a]))) (.fork (.fork (.tip ([0xdda365d215463ae4d8a])) (.tip
    ([0xdda395cd95483b18d8a]))) (.tip ([0xdda395cd95483b18d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xdda465d215393ad8d8a])) (.tip ([0xdda395d215363b18d8a]))) (.fork (.tip
    ([0xdda465ce55483ad8d8a])) (.tip ([0xdda395d215463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda465d215393ad8d8a])) (.tip ([0xdda395d215463ad8d8a]))) (.tip ([0xdda485ce55463ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip ([0xdda465d215393ad8d8a]))) (.tip
    ([0xdda395d215463ad8d8a]))) (.fork (.fork (.tip ([0xdda365d215463ae4d8a])) (.tip
    ([0xdda465ce55483ad8d8a]))) (.tip ([0xdda485ce55463ad8d8a])))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xdda465d215393ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.fork
    (.tip ([0xdda395d195483ad8d8a])) (.tip ([0xdda485ce55463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55363b18d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.tip ([0xdda365d195483ae4d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365ce55463b20d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.fork
    (.tip ([0xdda365d195483ae4d8a])) (.tip ([0xdda365ce55483b18d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.tip ([0xdda485ce55363b18d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xdda365d195483ae4d8a])) (.tip ([0xdda365ce55483b18d8a])))
    (.fork (.tip ([0xdda485ce55363b18d8a])) (.tip ([0xdda395cd95483b18d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0xdda485ce55363b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365ce55463b20d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.tip
    ([0xdda365ce55463b20d8a]))) (.fork (.fork (.tip ([0xdda395d195483ad8d8a])) (.tip
    ([0xdda485ce55363b18d8a]))) (.tip ([0xdda365ce55483b18d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xdda485ce55363b18d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.fork (.tip
    ([0xdda365d215463ae4d8a])) (.tip ([0xdda395cd95463b20d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0xdda485ce55463ad8d8a]))) (.tip ([0xdda365ce55483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395d195483ad8d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.tip
    ([0xdda485ce55463ad8d8a]))) (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip
    ([0xdda365ce55463b20d8a]))) (.tip ([0xdda395d215463ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xdda365ce55463b20d8a])) (.tip ([0xdda395d215363b18d8a]))) (.fork (.tip
    ([0xdda395cd95483b18d8a])) (.tip ([0xdda395d215463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda395d195483ad8d8a])) (.tip ([0xdda485ce55363b18d8a]))) (.tip ([0xdda365ce55483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda395cd95483b18d8a])) (.tip ([0xdda395cd95463b20d8a]))) (.tip
    ([0xdda365d215393b18d8a]))) (.fork (.fork (.tip ([0xdda485ce55363b18d8a])) (.tip
    ([0xdda395cd95483b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.fork (.tip
    ([0xdda365ce55463b20d8a])) (.tip ([0xdda485ce55463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda395d215363b18d8a])) (.tip ([0xdda395d195483ad8d8a]))) (.tip ([0xdda365ce55463b20d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda465ce55483ad8d8a])) (.tip ([0xdda365ce55483b18d8a]))) (.fork
    (.tip ([0xdda365d215393b18d8a])) (.tip ([0xdda465ce55483ad8d8a])))) (.fork (.fork (.tip
    ([0xdda485ce55363b18d8a])) (.tip ([0xdda395d215463ad8d8a]))) (.tip ([0xdda485ce55463ad8d8a])))))
    (.fork (.fork (.fork (.fork (.tip ([0xdda365d215393b18d8a])) (.tip ([0xdda395d215363b18d8a])))
    (.fork (.tip ([0xdda465d215393ad8d8a])) (.tip ([0xdda485ce55463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55483b18d8a])) (.tip ([0xdda395cd95463b20d8a]))) (.tip ([0xdda365ce55483b18d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda465d215393ad8d8a])) (.tip ([0xdda485ce55363b18d8a]))) (.tip
    ([0xdda365ce55483b18d8a]))) (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip
    ([0xdda395d195483ad8d8a]))) (.tip ([0xdda365ce55483b18d8a])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0xdda365d215463ae4d8a])) (.tip ([0xdda395cd95463b20d8a]))) (.fork (.tip
    ([0xdda365d215393b18d8a])) (.tip ([0xdda395d195483ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365ce55463b20d8a])) (.tip ([0xdda395cd95483b18d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda365ce55483b18d8a])) (.tip ([0xdda465ce55483ad8d8a]))) (.tip
    ([0xdda465ce55483ad8d8a]))) (.fork (.fork (.tip ([0xdda395d215463ad8d8a])) (.tip
    ([0xdda465d215393ad8d8a]))) (.tip ([0xdda465ce55483ad8d8a]))))) (.fork (.fork (.fork (.fork
    (.tip ([0xdda485ce55463ad8d8a])) (.tip ([0xdda365ce55463b20d8a]))) (.fork (.tip
    ([0xdda485ce55463ad8d8a])) (.tip ([0xdda485ce55463ad8d8a])))) (.fork (.fork (.tip
    ([0xdda365d215393b18d8a])) (.tip ([0xdda485ce55363b18d8a]))) (.tip ([0xdda465d215393ad8d8a]))))
    (.fork (.fork (.fork (.tip ([0xdda465ce55483ad8d8a])) (.tip ([0xdda395cd95483b18d8a]))) (.tip
    ([0xdda365ce55483b18d8a]))) (.fork (.fork (.tip ([0xdda485ce55463ad8d8a])) (.tip
    ([0xdda395d195483ad8d8a]))) (.tip ([0xdda365ce55483b18d8a])))))))))) i)

end KnightMoveScan

end Knot
