/-
Data of the scan of the diagram with 38 crossings, part 5.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data4

/-!
# Data of the scan of the counterexample, part 5

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 19 to 20 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 19. -/
noncomputable def step19 : Step where
  points := [34, 39]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1b4e99104])) (.tip ([0xe4e99104]))) (.tip ([0xe4e99104]))) (.fork (.fork (.tip
    ([0xe4e99104])) (.tip ([0x154e99104]))) (.tip ([0x244e99104])))) (.fork (.fork (.fork (.tip
    ([0x244e99104])) (.tip ([0x244e99104]))) (.tip ([0xe4e99104]))) (.fork (.tip ([0x244e99104]))
    (.tip ([0x264e99104]))))) (.fork (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x264e99104]))) (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x244e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x154e99104]))) (.fork (.tip ([0x264e99104])) (.tip
    ([0x264e99104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0xe4e99104]))) (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x244e99104])))) (.fork (.fork (.fork (.tip ([0x264e99104])) (.tip
    ([0x264e99104]))) (.tip ([0xe4e99104]))) (.fork (.tip ([0x264e99104])) (.tip ([0x264e99104])))))
    (.fork (.fork (.fork (.fork (.tip ([0x1d4e99104])) (.tip ([0x244e99104]))) (.tip
    ([0xe4e99104]))) (.fork (.fork (.tip ([0xe4e99104])) (.tip ([0x244e99104]))) (.tip
    ([0xe4e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip ([0x264e99104]))) (.tip
    ([0x264e99104]))) (.fork (.tip ([0x264e99104])) (.tip ([0x264e99104]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1b4e99104])) (.tip ([0xe4e99104]))) (.tip ([0xe4e99104]))) (.fork
    (.fork (.tip ([0xe4e99104])) (.tip ([0x264e99104]))) (.tip ([0x264e99104])))) (.fork (.fork
    (.fork (.tip ([0x1d4e99104])) (.tip ([0x264e99104]))) (.tip ([0xe4e99104]))) (.fork (.tip
    ([0x244e99104])) (.tip ([0x264e99104]))))) (.fork (.fork (.fork (.fork (.tip ([0x154e99104]))
    (.tip ([0x244e99104]))) (.tip ([0xe4e99104]))) (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x154e99104]))) (.fork (.tip ([0x264e99104])) (.tip
    ([0x264e99104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x154e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x154e99104]))) (.fork (.fork (.tip ([0x1b4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x1b4e99104]))) (.fork (.tip ([0x244e99104])) (.tip ([0x264e99104])))))
    (.fork (.fork (.fork (.fork (.tip ([0x244e99104])) (.tip ([0x264e99104]))) (.tip
    ([0xe4e99104]))) (.fork (.fork (.tip ([0x1d4e99104])) (.tip ([0x264e99104]))) (.tip
    ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip ([0x244e99104]))) (.tip
    ([0x244e99104]))) (.fork (.tip ([0x264e99104])) (.tip ([0xe4e99104])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1d4e99104])) (.tip ([0xe4e99104]))) (.tip ([0xe4e99104])))
    (.fork (.fork (.tip ([0x154e99104])) (.tip ([0x264e99104]))) (.tip ([0x264e99104])))) (.fork
    (.fork (.fork (.tip ([0x244e99104])) (.tip ([0x1d4e99104]))) (.tip ([0xe4e99104]))) (.fork (.tip
    ([0x1b4e99104])) (.tip ([0x264e99104]))))) (.fork (.fork (.fork (.fork (.tip ([0x154e99104]))
    (.tip ([0x264e99104]))) (.tip ([0xe4e99104]))) (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x154e99104]))) (.fork (.tip ([0x264e99104])) (.tip
    ([0x264e99104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x154e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x154e99104]))) (.fork (.fork (.tip ([0x1b4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0x244e99104]))) (.tip ([0x154e99104]))) (.fork (.tip ([0x154e99104])) (.tip
    ([0x264e99104]))))) (.fork (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip ([0x264e99104])))
    (.tip ([0xe4e99104]))) (.fork (.fork (.tip ([0x1d4e99104])) (.tip ([0x244e99104]))) (.tip
    ([0x244e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip ([0x1d4e99104]))) (.tip
    ([0x264e99104]))) (.fork (.tip ([0x264e99104])) (.tip ([0x244e99104]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1b4e99104])) (.tip ([0xe4e99104]))) (.tip ([0xe4e99104]))) (.fork
    (.fork (.tip ([0xe4e99104])) (.tip ([0xe4e99104]))) (.tip ([0x1d4e99104])))) (.fork (.fork
    (.fork (.tip ([0x1d4e99104])) (.tip ([0x264e99104]))) (.tip ([0xe4e99104]))) (.fork (.tip
    ([0x1d4e99104])) (.tip ([0x264e99104]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d4e99104]))
    (.tip ([0x1b4e99104]))) (.tip ([0xe4e99104]))) (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x1b4e99104]))) (.fork (.tip ([0xe4e99104])) (.tip ([0x244e99104]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip ([0x264e99104]))) (.tip
    ([0x1b4e99104]))) (.fork (.fork (.tip ([0x1b4e99104])) (.tip ([0xe4e99104]))) (.tip
    ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip ([0xe4e99104]))) (.tip
    ([0x154e99104]))) (.fork (.tip ([0x244e99104])) (.tip ([0x264e99104]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x244e99104])) (.tip ([0x244e99104]))) (.tip ([0xe4e99104]))) (.fork (.fork (.tip
    ([0x154e99104])) (.tip ([0x264e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip
    ([0xe4e99104])) (.tip ([0x264e99104]))) (.tip ([0x1d4e99104]))) (.fork (.tip ([0xe4e99104]))
    (.tip ([0xe4e99104]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b4e99104])) (.tip ([0xe4e99104]))) (.tip ([0xe4e99104]))) (.fork (.fork (.tip
    ([0x154e99104])) (.tip ([0x264e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip
    ([0x264e99104])) (.tip ([0x264e99104]))) (.tip ([0xe4e99104]))) (.fork (.tip ([0x1d4e99104]))
    (.tip ([0x264e99104]))))) (.fork (.fork (.fork (.fork (.tip ([0x154e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0xe4e99104]))) (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x154e99104]))) (.fork (.tip ([0x1d4e99104])) (.tip
    ([0x264e99104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0xe4e99104]))) (.fork (.fork (.tip ([0x1b4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0x264e99104])) (.tip
    ([0x264e99104]))) (.tip ([0xe4e99104]))) (.fork (.tip ([0x154e99104])) (.tip ([0x264e99104])))))
    (.fork (.fork (.fork (.fork (.tip ([0x1d4e99104])) (.tip ([0x264e99104]))) (.tip
    ([0xe4e99104]))) (.fork (.fork (.tip ([0x1d4e99104])) (.tip ([0x264e99104]))) (.tip
    ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip ([0x264e99104]))) (.tip
    ([0x244e99104]))) (.fork (.tip ([0x244e99104])) (.tip ([0x244e99104]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1b4e99104])) (.tip ([0xe4e99104]))) (.tip ([0xe4e99104]))) (.fork
    (.fork (.tip ([0xe4e99104])) (.tip ([0x244e99104]))) (.tip ([0x1d4e99104])))) (.fork (.fork
    (.fork (.tip ([0x1d4e99104])) (.tip ([0x244e99104]))) (.tip ([0xe4e99104]))) (.fork (.tip
    ([0x1d4e99104])) (.tip ([0x264e99104]))))) (.fork (.fork (.fork (.fork (.tip ([0x154e99104]))
    (.tip ([0x264e99104]))) (.tip ([0xe4e99104]))) (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x1b4e99104]))) (.fork (.tip ([0x264e99104])) (.tip
    ([0x264e99104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x154e99104]))) (.fork (.fork (.tip ([0x1b4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x244e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x1b4e99104]))) (.fork (.tip ([0x264e99104])) (.tip ([0x1d4e99104])))))
    (.fork (.fork (.fork (.fork (.tip ([0x1d4e99104])) (.tip ([0x264e99104]))) (.tip
    ([0xe4e99104]))) (.fork (.fork (.tip ([0x244e99104])) (.tip ([0x264e99104]))) (.tip
    ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip ([0x264e99104]))) (.tip
    ([0x264e99104]))) (.fork (.tip ([0x244e99104])) (.tip ([0xe4e99104])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1d4e99104])) (.tip ([0xe4e99104]))) (.tip ([0xe4e99104])))
    (.fork (.fork (.tip ([0xe4e99104])) (.tip ([0x264e99104]))) (.tip ([0x244e99104])))) (.fork
    (.fork (.fork (.tip ([0x264e99104])) (.tip ([0x1d4e99104]))) (.tip ([0xe4e99104]))) (.fork (.tip
    ([0x1b4e99104])) (.tip ([0x244e99104]))))) (.fork (.fork (.fork (.fork (.tip ([0x154e99104]))
    (.tip ([0x264e99104]))) (.tip ([0xe4e99104]))) (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x154e99104]))) (.fork (.tip ([0x154e99104])) (.tip
    ([0x244e99104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x154e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x154e99104]))) (.fork (.fork (.tip ([0x1d4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x154e99104]))) (.fork (.tip ([0x154e99104])) (.tip ([0x264e99104])))))
    (.fork (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip ([0x264e99104]))) (.tip ([0xe4e99104])))
    (.fork (.fork (.tip ([0x1d4e99104])) (.tip ([0x264e99104]))) (.tip ([0x264e99104])))) (.fork
    (.fork (.fork (.tip ([0xe4e99104])) (.tip ([0x264e99104]))) (.tip ([0x264e99104]))) (.fork (.tip
    ([0x1b4e99104])) (.tip ([0xe4e99104]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe4e99104])) (.tip ([0xe4e99104]))) (.tip ([0xe4e99104]))) (.fork (.fork (.tip
    ([0xe4e99104])) (.tip ([0xe4e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip
    ([0x264e99104])) (.tip ([0x264e99104]))) (.tip ([0xe4e99104]))) (.fork (.tip ([0x244e99104]))
    (.tip ([0x264e99104]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d4e99104])) (.tip
    ([0x264e99104]))) (.tip ([0xe4e99104]))) (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x264e99104]))) (.fork (.tip ([0x264e99104])) (.tip
    ([0x264e99104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0x264e99104]))) (.tip ([0x1b4e99104]))) (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip
    ([0xe4e99104]))) (.tip ([0x154e99104]))) (.fork (.tip ([0x244e99104])) (.tip ([0x264e99104])))))
    (.fork (.fork (.fork (.fork (.tip ([0x264e99104])) (.tip ([0x264e99104]))) (.tip
    ([0xe4e99104]))) (.fork (.fork (.tip ([0x154e99104])) (.tip ([0x264e99104]))) (.tip
    ([0x264e99104])))) (.fork (.fork (.fork (.tip ([0xe4e99104])) (.tip ([0x264e99104]))) (.tip
    ([0x264e99104]))) (.fork (.tip ([0xe4e99104])) (.tip ([0xe4e99104])))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x1b4e9d104])) (.tip ([0xe4e9d104])))
    (.tip ([0xe4e9d104]))) (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0x154e9d104]))) (.tip
    ([0x244e9d104])))) (.fork (.fork (.fork (.tip ([0x244e9d104])) (.tip ([0x244e9d104]))) (.tip
    ([0xe4e9d104]))) (.fork (.tip ([0x244e9d104])) (.tip ([0x274e9d104]))))) (.fork (.fork (.fork
    (.fork (.tip ([0xe4e9d104])) (.tip ([0x274e9d104]))) (.tip ([0x274e9d104]))) (.fork (.fork (.tip
    ([0xe4e9d104])) (.tip ([0x274e9d104]))) (.tip ([0x244e9d104])))) (.fork (.fork (.fork (.tip
    ([0xe4e9d104])) (.tip ([0xe4e9d104]))) (.tip ([0x154e9d104]))) (.fork (.tip ([0x274e9d104]))
    (.tip ([0x274e9d104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x244e9d104])))) (.fork (.fork (.fork (.tip ([0x274e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.tip ([0x274e9d104])) (.tip ([0x274e9d104])))))
    (.fork (.fork (.fork (.fork (.tip ([0x1d4e9d104])) (.tip ([0x244e9d104]))) (.tip
    ([0xe4e9d104]))) (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0x244e9d104]))) (.tip
    ([0xe4e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0x274e9d104]))) (.tip
    ([0x274e9d104]))) (.fork (.tip ([0x274e9d104])) (.tip ([0x274e9d104]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1b4e9d104])) (.tip ([0xe4e9d104]))) (.tip ([0xe4e9d104]))) (.fork
    (.fork (.tip ([0xe4e9d104])) (.tip ([0x274e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork
    (.fork (.tip ([0x1d4e9d104])) (.tip ([0x274e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.tip
    ([0x244e9d104])) (.tip ([0x274e9d104]))))) (.fork (.fork (.fork (.fork (.tip ([0x154e9d104]))
    (.tip ([0x244e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x154e9d104]))) (.fork (.tip ([0x274e9d104])) (.tip
    ([0x274e9d104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x154e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0x154e9d104]))) (.fork (.fork (.tip ([0x1b4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x1b4e9d104]))) (.fork (.tip ([0x244e9d104])) (.tip ([0x274e9d104])))))
    (.fork (.fork (.fork (.fork (.tip ([0x244e9d104])) (.tip ([0x274e9d104]))) (.tip
    ([0xe4e9d104]))) (.fork (.fork (.tip ([0x1d4e9d104])) (.tip ([0x274e9d104]))) (.tip
    ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0x244e9d104]))) (.tip
    ([0x244e9d104]))) (.fork (.tip ([0x274e9d104])) (.tip ([0xe4e9d104])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1d4e9d104])) (.tip ([0xe4e9d104]))) (.tip ([0xe4e9d104])))
    (.fork (.fork (.tip ([0x154e9d104])) (.tip ([0x274e9d104]))) (.tip ([0x274e9d104])))) (.fork
    (.fork (.fork (.tip ([0x244e9d104])) (.tip ([0x1d4e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.tip
    ([0x1b4e9d104])) (.tip ([0x274e9d104]))))) (.fork (.fork (.fork (.fork (.tip ([0x154e9d104]))
    (.tip ([0x274e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x154e9d104]))) (.fork (.tip ([0x274e9d104])) (.tip
    ([0x274e9d104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x154e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0x154e9d104]))) (.fork (.fork (.tip ([0x1b4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0x244e9d104]))) (.tip ([0x154e9d104]))) (.fork (.tip ([0x154e9d104])) (.tip
    ([0x274e9d104]))))) (.fork (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0x274e9d104])))
    (.tip ([0xe4e9d104]))) (.fork (.fork (.tip ([0x1d4e9d104])) (.tip ([0x244e9d104]))) (.tip
    ([0x244e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0x1d4e9d104]))) (.tip
    ([0x274e9d104]))) (.fork (.tip ([0x274e9d104])) (.tip ([0x244e9d104]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1b4e9d104])) (.tip ([0xe4e9d104]))) (.tip ([0xe4e9d104]))) (.fork
    (.fork (.tip ([0xe4e9d104])) (.tip ([0xe4e9d104]))) (.tip ([0x1d4e9d104])))) (.fork (.fork
    (.fork (.tip ([0x1d4e9d104])) (.tip ([0x274e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.tip
    ([0x1d4e9d104])) (.tip ([0x274e9d104]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d4e9d104]))
    (.tip ([0x1b4e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x1b4e9d104]))) (.fork (.tip ([0xe4e9d104])) (.tip ([0x244e9d104]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0x274e9d104]))) (.tip
    ([0x1b4e9d104]))) (.fork (.fork (.tip ([0x1b4e9d104])) (.tip ([0xe4e9d104]))) (.tip
    ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0xe4e9d104]))) (.tip
    ([0x154e9d104]))) (.fork (.tip ([0x244e9d104])) (.tip ([0x274e9d104]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x244e9d104])) (.tip ([0x244e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.fork (.tip
    ([0x154e9d104])) (.tip ([0x274e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip
    ([0xe4e9d104])) (.tip ([0x274e9d104]))) (.tip ([0x1d4e9d104]))) (.fork (.tip ([0xe4e9d104]))
    (.tip ([0xe4e9d104]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1b4e9d104])) (.tip ([0xe4e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.fork (.tip
    ([0x154e9d104])) (.tip ([0x274e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip
    ([0x274e9d104])) (.tip ([0x274e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.tip ([0x1d4e9d104]))
    (.tip ([0x274e9d104]))))) (.fork (.fork (.fork (.fork (.tip ([0x154e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x154e9d104]))) (.fork (.tip ([0x1d4e9d104])) (.tip
    ([0x274e9d104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.fork (.tip ([0x1b4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0x274e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.tip ([0x154e9d104])) (.tip ([0x274e9d104])))))
    (.fork (.fork (.fork (.fork (.tip ([0x1d4e9d104])) (.tip ([0x274e9d104]))) (.tip
    ([0xe4e9d104]))) (.fork (.fork (.tip ([0x1d4e9d104])) (.tip ([0x274e9d104]))) (.tip
    ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0x274e9d104]))) (.tip
    ([0x244e9d104]))) (.fork (.tip ([0x244e9d104])) (.tip ([0x244e9d104]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x1b4e9d104])) (.tip ([0xe4e9d104]))) (.tip ([0xe4e9d104]))) (.fork
    (.fork (.tip ([0xe4e9d104])) (.tip ([0x244e9d104]))) (.tip ([0x1d4e9d104])))) (.fork (.fork
    (.fork (.tip ([0x1d4e9d104])) (.tip ([0x244e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.tip
    ([0x1d4e9d104])) (.tip ([0x274e9d104]))))) (.fork (.fork (.fork (.fork (.tip ([0x154e9d104]))
    (.tip ([0x274e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x1b4e9d104]))) (.fork (.tip ([0x274e9d104])) (.tip
    ([0x274e9d104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0x154e9d104]))) (.fork (.fork (.tip ([0x1b4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x244e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x1b4e9d104]))) (.fork (.tip ([0x274e9d104])) (.tip ([0x1d4e9d104])))))
    (.fork (.fork (.fork (.fork (.tip ([0x1d4e9d104])) (.tip ([0x274e9d104]))) (.tip
    ([0xe4e9d104]))) (.fork (.fork (.tip ([0x244e9d104])) (.tip ([0x274e9d104]))) (.tip
    ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0x274e9d104]))) (.tip
    ([0x274e9d104]))) (.fork (.tip ([0x244e9d104])) (.tip ([0xe4e9d104])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x1d4e9d104])) (.tip ([0xe4e9d104]))) (.tip ([0xe4e9d104])))
    (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0x274e9d104]))) (.tip ([0x244e9d104])))) (.fork
    (.fork (.fork (.tip ([0x274e9d104])) (.tip ([0x1d4e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.tip
    ([0x1b4e9d104])) (.tip ([0x244e9d104]))))) (.fork (.fork (.fork (.fork (.tip ([0x154e9d104]))
    (.tip ([0x274e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x154e9d104]))) (.fork (.tip ([0x154e9d104])) (.tip
    ([0x244e9d104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x154e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0x154e9d104]))) (.fork (.fork (.tip ([0x1d4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x154e9d104]))) (.fork (.tip ([0x154e9d104])) (.tip ([0x274e9d104])))))
    (.fork (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0x274e9d104]))) (.tip ([0xe4e9d104])))
    (.fork (.fork (.tip ([0x1d4e9d104])) (.tip ([0x274e9d104]))) (.tip ([0x274e9d104])))) (.fork
    (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0x274e9d104]))) (.tip ([0x274e9d104]))) (.fork (.tip
    ([0x1b4e9d104])) (.tip ([0xe4e9d104]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xe4e9d104])) (.tip ([0xe4e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.fork (.tip
    ([0xe4e9d104])) (.tip ([0xe4e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip
    ([0x274e9d104])) (.tip ([0x274e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.tip ([0x244e9d104]))
    (.tip ([0x274e9d104]))))) (.fork (.fork (.fork (.fork (.tip ([0x1d4e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0xe4e9d104]))) (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x274e9d104]))) (.fork (.tip ([0x274e9d104])) (.tip
    ([0x274e9d104])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0x274e9d104]))) (.tip ([0x1b4e9d104]))) (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip
    ([0xe4e9d104]))) (.tip ([0x154e9d104]))) (.fork (.tip ([0x244e9d104])) (.tip ([0x274e9d104])))))
    (.fork (.fork (.fork (.fork (.tip ([0x274e9d104])) (.tip ([0x274e9d104]))) (.tip
    ([0xe4e9d104]))) (.fork (.fork (.tip ([0x154e9d104])) (.tip ([0x274e9d104]))) (.tip
    ([0x274e9d104])))) (.fork (.fork (.fork (.tip ([0xe4e9d104])) (.tip ([0x274e9d104]))) (.tip
    ([0x274e9d104]))) (.fork (.tip ([0xe4e9d104])) (.tip ([0xe4e9d104]))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 579)) (.tip 272)) (.fork (.fork (.tip 134) (.tip 736)) (.tip 407))) (.fork (.fork
    (.fork (.tip 65) (.tip 660)) (.tip 337)) (.fork (.tip 198) (.tip 494)))) (.fork (.fork (.fork
    (.fork (.tip 32) (.tip 617)) (.tip 304)) (.fork (.fork (.tip 166) (.tip 772)) (.tip 449)))
    (.fork (.fork (.fork (.tip 102) (.tip 698)) (.tip 369)) (.fork (.tip 232) (.tip 540))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 16) (.tip 595)) (.tip 288)) (.fork (.fork (.tip 150) (.tip
    756)) (.tip 427))) (.fork (.fork (.fork (.tip 84) (.tip 680)) (.tip 353)) (.fork (.tip 214)
    (.tip 517)))) (.fork (.fork (.fork (.fork (.tip 48) (.tip 638)) (.tip 321)) (.fork (.fork (.tip
    182) (.tip 796)) (.tip 472))) (.fork (.fork (.fork (.tip 118) (.tip 714)) (.tip 386)) (.fork
    (.tip 253) (.tip 562)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 8) (.tip 587)) (.tip
    280)) (.fork (.fork (.tip 142) (.tip 747)) (.tip 417))) (.fork (.fork (.fork (.tip 75) (.tip
    669)) (.tip 345)) (.fork (.tip 206) (.tip 505)))) (.fork (.fork (.fork (.fork (.tip 40) (.tip
    628)) (.tip 313)) (.fork (.fork (.tip 174) (.tip 784)) (.tip 460))) (.fork (.fork (.fork (.tip
    110) (.tip 706)) (.tip 377)) (.fork (.tip 242) (.tip 551))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 24) (.tip 605)) (.tip 296)) (.fork (.fork (.tip 158) (.tip 764)) (.tip 438))) (.fork
    (.fork (.fork (.tip 94) (.tip 690)) (.tip 361)) (.fork (.tip 223) (.tip 529)))) (.fork (.fork
    (.fork (.fork (.tip 56) (.tip 649)) (.tip 329)) (.fork (.fork (.tip 190) (.tip 806)) (.tip
    482))) (.fork (.fork (.fork (.tip 126) (.tip 725)) (.tip 397)) (.fork (.tip 263) (.tip
    571))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip 583)) (.tip 276))
    (.fork (.fork (.tip 138) (.tip 741)) (.tip 412))) (.fork (.fork (.fork (.tip 70) (.tip 665))
    (.tip 341)) (.fork (.tip 202) (.tip 500)))) (.fork (.fork (.fork (.fork (.tip 36) (.tip 622))
    (.tip 309)) (.fork (.fork (.tip 170) (.tip 778)) (.tip 454))) (.fork (.fork (.fork (.tip 106)
    (.tip 702)) (.tip 373)) (.fork (.tip 237) (.tip 546))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 20) (.tip 599)) (.tip 292)) (.fork (.fork (.tip 154) (.tip 760)) (.tip 432))) (.fork
    (.fork (.fork (.tip 90) (.tip 686)) (.tip 357)) (.fork (.tip 219) (.tip 523)))) (.fork (.fork
    (.fork (.fork (.tip 52) (.tip 643)) (.tip 325)) (.fork (.fork (.tip 186) (.tip 801)) (.tip
    477))) (.fork (.fork (.fork (.tip 122) (.tip 720)) (.tip 391)) (.fork (.tip 258) (.tip 567))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 591)) (.tip 284)) (.fork (.fork (.tip
    146) (.tip 752)) (.tip 422))) (.fork (.fork (.fork (.tip 79) (.tip 674)) (.tip 349)) (.fork
    (.tip 210) (.tip 511)))) (.fork (.fork (.fork (.fork (.tip 44) (.tip 633)) (.tip 317)) (.fork
    (.fork (.tip 178) (.tip 790)) (.tip 466))) (.fork (.fork (.fork (.tip 114) (.tip 710)) (.tip
    381)) (.fork (.tip 248) (.tip 557))))) (.fork (.fork (.fork (.fork (.fork (.tip 28) (.tip 611))
    (.tip 300)) (.fork (.fork (.tip 162) (.tip 768)) (.tip 443))) (.fork (.fork (.fork (.tip 98)
    (.tip 694)) (.tip 365)) (.fork (.tip 228) (.tip 534)))) (.fork (.fork (.fork (.fork (.tip 60)
    (.tip 655)) (.tip 333)) (.fork (.fork (.tip 194) (.tip 812)) (.tip 488))) (.fork (.fork (.fork
    (.tip 130) (.tip 730)) (.tip 402)) (.fork (.tip 268) (.tip 575)))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip 581)) (.tip 274)) (.fork (.fork (.tip 136)
    (.tip 738)) (.tip 409))) (.fork (.fork (.fork (.tip 67) (.tip 662)) (.tip 339)) (.fork (.tip
    200) (.tip 497)))) (.fork (.fork (.fork (.fork (.tip 34) (.tip 620)) (.tip 307)) (.fork (.fork
    (.tip 168) (.tip 775)) (.tip 451))) (.fork (.fork (.fork (.tip 104) (.tip 700)) (.tip 371))
    (.fork (.tip 235) (.tip 543))))) (.fork (.fork (.fork (.fork (.fork (.tip 18) (.tip 597)) (.tip
    290)) (.fork (.fork (.tip 152) (.tip 758)) (.tip 429))) (.fork (.fork (.fork (.tip 87) (.tip
    683)) (.tip 355)) (.fork (.tip 217) (.tip 520)))) (.fork (.fork (.fork (.fork (.tip 50) (.tip
    640)) (.tip 323)) (.fork (.fork (.tip 184) (.tip 798)) (.tip 474))) (.fork (.fork (.fork (.tip
    120) (.tip 717)) (.tip 389)) (.fork (.tip 256) (.tip 565)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 10) (.tip 589)) (.tip 282)) (.fork (.fork (.tip 144) (.tip 750)) (.tip
    420))) (.fork (.fork (.fork (.tip 77) (.tip 672)) (.tip 347)) (.fork (.tip 208) (.tip 508))))
    (.fork (.fork (.fork (.fork (.tip 42) (.tip 630)) (.tip 315)) (.fork (.fork (.tip 176) (.tip
    787)) (.tip 463))) (.fork (.fork (.fork (.tip 112) (.tip 708)) (.tip 379)) (.fork (.tip 245)
    (.tip 554))))) (.fork (.fork (.fork (.fork (.fork (.tip 26) (.tip 608)) (.tip 298)) (.fork
    (.fork (.tip 160) (.tip 766)) (.tip 441))) (.fork (.fork (.fork (.tip 96) (.tip 692)) (.tip
    363)) (.fork (.tip 225) (.tip 532)))) (.fork (.fork (.fork (.fork (.tip 58) (.tip 652)) (.tip
    331)) (.fork (.fork (.tip 192) (.tip 809)) (.tip 485))) (.fork (.fork (.fork (.tip 128) (.tip
    727)) (.tip 399)) (.fork (.tip 266) (.tip 573))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 6) (.tip 585)) (.tip 278)) (.fork (.fork (.tip 140) (.tip 744)) (.tip 415))) (.fork
    (.fork (.fork (.tip 72) (.tip 667)) (.tip 343)) (.fork (.tip 204) (.tip 503)))) (.fork (.fork
    (.fork (.fork (.tip 38) (.tip 625)) (.tip 311)) (.fork (.fork (.tip 172) (.tip 781)) (.tip
    457))) (.fork (.fork (.fork (.tip 108) (.tip 704)) (.tip 375)) (.fork (.tip 240) (.tip 549)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 22) (.tip 602)) (.tip 294)) (.fork (.fork (.tip 156)
    (.tip 762)) (.tip 435))) (.fork (.fork (.fork (.tip 92) (.tip 688)) (.tip 359)) (.fork (.tip
    221) (.tip 526)))) (.fork (.fork (.fork (.fork (.tip 54) (.tip 646)) (.tip 327)) (.fork (.fork
    (.tip 188) (.tip 803)) (.tip 479))) (.fork (.fork (.fork (.tip 124) (.tip 722)) (.tip 394))
    (.fork (.tip 261) (.tip 569)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip
    593)) (.tip 286)) (.fork (.fork (.tip 148) (.tip 754)) (.tip 424))) (.fork (.fork (.fork (.tip
    81) (.tip 677)) (.tip 351)) (.fork (.tip 212) (.tip 514)))) (.fork (.fork (.fork (.fork (.tip
    46) (.tip 635)) (.tip 319)) (.fork (.fork (.tip 180) (.tip 793)) (.tip 469))) (.fork (.fork
    (.fork (.tip 116) (.tip 712)) (.tip 383)) (.fork (.tip 250) (.tip 559))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 30) (.tip 614)) (.tip 302)) (.fork (.fork (.tip 164) (.tip 770)) (.tip
    446))) (.fork (.fork (.fork (.tip 100) (.tip 696)) (.tip 367)) (.fork (.tip 230) (.tip 537))))
    (.fork (.fork (.fork (.fork (.tip 62) (.tip 657)) (.tip 335)) (.fork (.fork (.tip 196) (.tip
    815)) (.tip 491))) (.fork (.fork (.fork (.tip 132) (.tip 733)) (.tip 404)) (.fork (.tip 270)
    (.tip 577))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip
    580)) (.tip 273)) (.fork (.fork (.tip 135) (.tip 737)) (.tip 408))) (.fork (.fork (.fork (.tip
    66) (.tip 661)) (.tip 338)) (.fork (.tip 199) (.tip 495)))) (.fork (.fork (.fork (.fork (.tip
    33) (.tip 618)) (.tip 305)) (.fork (.fork (.tip 167) (.tip 773)) (.tip 450))) (.fork (.fork
    (.fork (.tip 103) (.tip 699)) (.tip 370)) (.fork (.tip 233) (.tip 541))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 17) (.tip 596)) (.tip 289)) (.fork (.fork (.tip 151) (.tip 757)) (.tip
    428))) (.fork (.fork (.fork (.tip 85) (.tip 681)) (.tip 354)) (.fork (.tip 215) (.tip 518))))
    (.fork (.fork (.fork (.fork (.tip 49) (.tip 639)) (.tip 322)) (.fork (.fork (.tip 183) (.tip
    797)) (.tip 473))) (.fork (.fork (.fork (.tip 119) (.tip 715)) (.tip 387)) (.fork (.tip 254)
    (.tip 563)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 588)) (.tip 281))
    (.fork (.fork (.tip 143) (.tip 748)) (.tip 418))) (.fork (.fork (.fork (.tip 76) (.tip 670))
    (.tip 346)) (.fork (.tip 207) (.tip 506)))) (.fork (.fork (.fork (.fork (.tip 41) (.tip 629))
    (.tip 314)) (.fork (.fork (.tip 175) (.tip 785)) (.tip 461))) (.fork (.fork (.fork (.tip 111)
    (.tip 707)) (.tip 378)) (.fork (.tip 243) (.tip 552))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 25) (.tip 606)) (.tip 297)) (.fork (.fork (.tip 159) (.tip 765)) (.tip 439))) (.fork
    (.fork (.fork (.tip 95) (.tip 691)) (.tip 362)) (.fork (.tip 224) (.tip 530)))) (.fork (.fork
    (.fork (.fork (.tip 57) (.tip 650)) (.tip 330)) (.fork (.fork (.tip 191) (.tip 807)) (.tip
    483))) (.fork (.fork (.fork (.tip 127) (.tip 726)) (.tip 398)) (.fork (.tip 264) (.tip
    572))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip 584)) (.tip 277))
    (.fork (.fork (.tip 139) (.tip 742)) (.tip 413))) (.fork (.fork (.fork (.tip 71) (.tip 666))
    (.tip 342)) (.fork (.tip 203) (.tip 501)))) (.fork (.fork (.fork (.fork (.tip 37) (.tip 623))
    (.tip 310)) (.fork (.fork (.tip 171) (.tip 779)) (.tip 455))) (.fork (.fork (.fork (.tip 107)
    (.tip 703)) (.tip 374)) (.fork (.tip 238) (.tip 547))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 21) (.tip 600)) (.tip 293)) (.fork (.fork (.tip 155) (.tip 761)) (.tip 433))) (.fork
    (.fork (.fork (.tip 91) (.tip 687)) (.tip 358)) (.fork (.tip 220) (.tip 524)))) (.fork (.fork
    (.fork (.fork (.tip 53) (.tip 644)) (.tip 326)) (.fork (.fork (.tip 187) (.tip 802)) (.tip
    478))) (.fork (.fork (.fork (.tip 123) (.tip 721)) (.tip 392)) (.fork (.tip 259) (.tip 568))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 13) (.tip 592)) (.tip 285)) (.fork (.fork (.tip
    147) (.tip 753)) (.tip 423))) (.fork (.fork (.fork (.tip 80) (.tip 675)) (.tip 350)) (.fork
    (.tip 211) (.tip 512)))) (.fork (.fork (.fork (.fork (.tip 45) (.tip 634)) (.tip 318)) (.fork
    (.fork (.tip 179) (.tip 791)) (.tip 467))) (.fork (.fork (.fork (.tip 115) (.tip 711)) (.tip
    382)) (.fork (.tip 249) (.tip 558))))) (.fork (.fork (.fork (.fork (.fork (.tip 29) (.tip 612))
    (.tip 301)) (.fork (.fork (.tip 163) (.tip 769)) (.tip 444))) (.fork (.fork (.fork (.tip 99)
    (.tip 695)) (.tip 366)) (.fork (.tip 229) (.tip 535)))) (.fork (.fork (.fork (.fork (.tip 61)
    (.tip 656)) (.tip 334)) (.fork (.fork (.tip 195) (.tip 813)) (.tip 489))) (.fork (.fork (.fork
    (.tip 131) (.tip 731)) (.tip 403)) (.fork (.tip 269) (.tip 576)))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 582)) (.tip 275)) (.fork (.fork (.tip 137)
    (.tip 739)) (.tip 410))) (.fork (.fork (.fork (.tip 68) (.tip 663)) (.tip 340)) (.fork (.tip
    201) (.tip 498)))) (.fork (.fork (.fork (.fork (.tip 35) (.tip 621)) (.tip 308)) (.fork (.fork
    (.tip 169) (.tip 776)) (.tip 452))) (.fork (.fork (.fork (.tip 105) (.tip 701)) (.tip 372))
    (.fork (.tip 236) (.tip 544))))) (.fork (.fork (.fork (.fork (.fork (.tip 19) (.tip 598)) (.tip
    291)) (.fork (.fork (.tip 153) (.tip 759)) (.tip 430))) (.fork (.fork (.fork (.tip 88) (.tip
    684)) (.tip 356)) (.fork (.tip 218) (.tip 521)))) (.fork (.fork (.fork (.fork (.tip 51) (.tip
    641)) (.tip 324)) (.fork (.fork (.tip 185) (.tip 799)) (.tip 475))) (.fork (.fork (.fork (.tip
    121) (.tip 718)) (.tip 390)) (.fork (.tip 257) (.tip 566)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 11) (.tip 590)) (.tip 283)) (.fork (.fork (.tip 145) (.tip 751)) (.tip
    421))) (.fork (.fork (.fork (.tip 78) (.tip 673)) (.tip 348)) (.fork (.tip 209) (.tip 509))))
    (.fork (.fork (.fork (.fork (.tip 43) (.tip 631)) (.tip 316)) (.fork (.fork (.tip 177) (.tip
    788)) (.tip 464))) (.fork (.fork (.fork (.tip 113) (.tip 709)) (.tip 380)) (.fork (.tip 246)
    (.tip 555))))) (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 609)) (.tip 299)) (.fork
    (.fork (.tip 161) (.tip 767)) (.tip 442))) (.fork (.fork (.fork (.tip 97) (.tip 693)) (.tip
    364)) (.fork (.tip 226) (.tip 533)))) (.fork (.fork (.fork (.fork (.tip 59) (.tip 653)) (.tip
    332)) (.fork (.fork (.tip 193) (.tip 810)) (.tip 486))) (.fork (.fork (.fork (.tip 129) (.tip
    728)) (.tip 400)) (.fork (.tip 267) (.tip 574))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 7) (.tip 586)) (.tip 279)) (.fork (.fork (.tip 141) (.tip 745)) (.tip 416))) (.fork
    (.fork (.fork (.tip 73) (.tip 668)) (.tip 344)) (.fork (.tip 205) (.tip 504)))) (.fork (.fork
    (.fork (.fork (.tip 39) (.tip 626)) (.tip 312)) (.fork (.fork (.tip 173) (.tip 782)) (.tip
    458))) (.fork (.fork (.fork (.tip 109) (.tip 705)) (.tip 376)) (.fork (.tip 241) (.tip 550)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 23) (.tip 603)) (.tip 295)) (.fork (.fork (.tip 157)
    (.tip 763)) (.tip 436))) (.fork (.fork (.fork (.tip 93) (.tip 689)) (.tip 360)) (.fork (.tip
    222) (.tip 527)))) (.fork (.fork (.fork (.fork (.tip 55) (.tip 647)) (.tip 328)) (.fork (.fork
    (.tip 189) (.tip 804)) (.tip 480))) (.fork (.fork (.fork (.tip 125) (.tip 723)) (.tip 395))
    (.fork (.tip 262) (.tip 570)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip
    594)) (.tip 287)) (.fork (.fork (.tip 149) (.tip 755)) (.tip 425))) (.fork (.fork (.fork (.tip
    82) (.tip 678)) (.tip 352)) (.fork (.tip 213) (.tip 515)))) (.fork (.fork (.fork (.fork (.tip
    47) (.tip 636)) (.tip 320)) (.fork (.fork (.tip 181) (.tip 794)) (.tip 470))) (.fork (.fork
    (.fork (.tip 117) (.tip 713)) (.tip 384)) (.fork (.tip 251) (.tip 560))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 31) (.tip 615)) (.tip 303)) (.fork (.fork (.tip 165) (.tip 771)) (.tip
    447))) (.fork (.fork (.fork (.tip 101) (.tip 697)) (.tip 368)) (.fork (.tip 231) (.tip 538))))
    (.fork (.fork (.fork (.fork (.tip 63) (.tip 658)) (.tip 336)) (.fork (.fork (.tip 197) (.tip
    816)) (.tip 492))) (.fork (.fork (.fork (.tip 133) (.tip 734)) (.tip 405)) (.fork (.tip 271)
    (.tip 578)))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 7376)) (.fork (.tip 3872) (.tip 10688))) (.fork (.fork (.tip 1952) (.tip
    8992)) (.tip 5872))) (.fork (.fork (.fork (.tip 1009) (.tip 8144)) (.tip 4848)) (.fork (.fork
    (.tip 2976) (.tip 9824)) (.tip 6641)))) (.fork (.fork (.fork (.fork (.tip 512) (.tip 7728))
    (.fork (.tip 4352) (.tip 11057))) (.fork (.fork (.tip 2464) (.tip 9376)) (.tip 6256))) (.fork
    (.fork (.fork (.tip 1440) (.tip 8608)) (.tip 5360)) (.fork (.fork (.tip 3472) (.tip 10240))
    (.tip 7024))))) (.fork (.fork (.fork (.fork (.fork (.tip 256) (.tip 7537)) (.fork (.tip 4096)
    (.tip 10880))) (.fork (.fork (.tip 2208) (.tip 9168)) (.tip 6064))) (.fork (.fork (.fork (.tip
    1232) (.tip 8400)) (.tip 5104)) (.fork (.fork (.tip 3232) (.tip 10048)) (.tip 6832)))) (.fork
    (.fork (.fork (.fork (.tip 768) (.tip 7920)) (.fork (.tip 4608) (.tip 11248))) (.fork (.fork
    (.tip 2720) (.tip 9568)) (.tip 6464))) (.fork (.fork (.fork (.tip 1696) (.tip 8785)) (.tip
    5616)) (.fork (.fork (.tip 3680) (.tip 10432)) (.tip 7185)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 128) (.tip 7456)) (.fork (.tip 3984) (.tip 10800))) (.fork (.fork (.tip
    2080) (.tip 9073)) (.tip 5968))) (.fork (.fork (.fork (.tip 1120) (.tip 8272)) (.tip 4976))
    (.fork (.fork (.tip 3104) (.tip 9952)) (.tip 6737)))) (.fork (.fork (.fork (.fork (.tip 640)
    (.tip 7824)) (.fork (.tip 4480) (.tip 11153))) (.fork (.fork (.tip 2592) (.tip 9472)) (.tip
    6368))) (.fork (.fork (.fork (.tip 1568) (.tip 8689)) (.tip 5488)) (.fork (.fork (.tip 3584)
    (.tip 10336)) (.tip 7104))))) (.fork (.fork (.fork (.fork (.fork (.tip 384) (.tip 7633)) (.fork
    (.tip 4224) (.tip 10961))) (.fork (.fork (.tip 2336) (.tip 9265)) (.tip 6160))) (.fork (.fork
    (.fork (.tip 1328) (.tip 8528)) (.tip 5232)) (.fork (.fork (.tip 3345) (.tip 10160)) (.tip
    6912)))) (.fork (.fork (.fork (.fork (.tip 896) (.tip 8016)) (.tip 4720)) (.fork (.fork (.tip
    2848) (.tip 9696)) (.tip 6545))) (.fork (.fork (.fork (.tip 1824) (.tip 8881)) (.tip 5744))
    (.fork (.fork (.tip 3776) (.tip 10560)) (.tip 7280))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 64) (.tip 7409)) (.fork (.tip 3921) (.tip 10752))) (.fork (.fork (.tip 2016)
    (.tip 9040)) (.tip 5905))) (.fork (.fork (.fork (.tip 1072) (.tip 8208)) (.tip 4912)) (.fork
    (.fork (.tip 3040) (.tip 9888)) (.tip 6704)))) (.fork (.fork (.fork (.fork (.tip 576) (.tip
    7761)) (.fork (.tip 4416) (.tip 11120))) (.fork (.fork (.tip 2528) (.tip 9425)) (.tip 6304)))
    (.fork (.fork (.fork (.tip 1504) (.tip 8656)) (.tip 5424)) (.fork (.fork (.tip 3520) (.tip
    10289)) (.tip 7057))))) (.fork (.fork (.fork (.fork (.fork (.tip 320) (.tip 7584)) (.fork (.tip
    4160) (.tip 10928))) (.fork (.fork (.tip 2272) (.tip 9216)) (.tip 6112))) (.fork (.fork (.fork
    (.tip 1280) (.tip 8464)) (.tip 5168)) (.fork (.fork (.tip 3296) (.tip 10097)) (.tip 6865))))
    (.fork (.fork (.fork (.fork (.tip 832) (.tip 7953)) (.tip 4656)) (.fork (.fork (.tip 2784) (.tip
    9632)) (.tip 6512))) (.fork (.fork (.fork (.tip 1760) (.tip 8832)) (.tip 5680)) (.fork (.fork
    (.tip 3729) (.tip 10496)) (.tip 7232)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 192)
    (.tip 7504)) (.fork (.tip 4032) (.tip 10833))) (.fork (.fork (.tip 2144) (.tip 9120)) (.tip
    6001))) (.fork (.fork (.fork (.tip 1168) (.tip 8336)) (.tip 5040)) (.fork (.fork (.tip 3168)
    (.tip 10001)) (.tip 6784)))) (.fork (.fork (.fork (.fork (.tip 704) (.tip 7857)) (.fork (.tip
    4544) (.tip 11200))) (.fork (.fork (.tip 2656) (.tip 9520)) (.tip 6416))) (.fork (.fork (.fork
    (.tip 1632) (.tip 8736)) (.tip 5552)) (.fork (.fork (.tip 3632) (.tip 10384)) (.tip 7152)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 448) (.tip 7680)) (.fork (.tip 4288) (.tip 11008)))
    (.fork (.fork (.tip 2400) (.tip 9328)) (.tip 6208))) (.fork (.fork (.fork (.tip 1376) (.tip
    8561)) (.tip 5296)) (.fork (.fork (.tip 3408) (.tip 10193)) (.tip 6961)))) (.fork (.fork (.fork
    (.fork (.tip 960) (.tip 8080)) (.tip 4784)) (.fork (.fork (.tip 2912) (.tip 9760)) (.tip 6608)))
    (.fork (.fork (.fork (.tip 1888) (.tip 8944)) (.tip 5808)) (.fork (.fork (.tip 3825) (.tip
    10624)) (.tip 7328)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 32)
    (.tip 7392)) (.fork (.tip 3904) (.tip 10720))) (.fork (.fork (.tip 1984) (.tip 9009)) (.tip
    5888))) (.fork (.fork (.fork (.tip 1040) (.tip 8176)) (.tip 4880)) (.fork (.fork (.tip 3008)
    (.tip 9856)) (.tip 6672)))) (.fork (.fork (.fork (.fork (.tip 544) (.tip 7744)) (.fork (.tip
    4384) (.tip 11088))) (.fork (.fork (.tip 2496) (.tip 9408)) (.tip 6288))) (.fork (.fork (.fork
    (.tip 1472) (.tip 8625)) (.tip 5392)) (.fork (.fork (.tip 3504) (.tip 10272)) (.tip 7040)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 288) (.tip 7568)) (.fork (.tip 4128) (.tip 10897)))
    (.fork (.fork (.tip 2240) (.tip 9200)) (.tip 6080))) (.fork (.fork (.fork (.tip 1264) (.tip
    8432)) (.tip 5136)) (.fork (.fork (.tip 3264) (.tip 10080)) (.tip 6848)))) (.fork (.fork (.fork
    (.fork (.tip 800) (.tip 7936)) (.tip 4625)) (.fork (.fork (.tip 2752) (.tip 9600)) (.tip 6481)))
    (.fork (.fork (.fork (.tip 1728) (.tip 8816)) (.tip 5648)) (.fork (.fork (.tip 3712) (.tip
    10464)) (.tip 7216)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip 7473))
    (.fork (.tip 4000) (.tip 10816))) (.fork (.fork (.tip 2112) (.tip 9104)) (.tip 5984))) (.fork
    (.fork (.fork (.tip 1137) (.tip 8304)) (.tip 5008)) (.fork (.fork (.tip 3136) (.tip 9984)) (.tip
    6768)))) (.fork (.fork (.fork (.fork (.tip 672) (.tip 7840)) (.fork (.tip 4512) (.tip 11184)))
    (.fork (.fork (.tip 2624) (.tip 9489)) (.tip 6385))) (.fork (.fork (.fork (.tip 1600) (.tip
    8720)) (.tip 5520)) (.fork (.fork (.tip 3601) (.tip 10353)) (.tip 7121))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 416) (.tip 7664)) (.fork (.tip 4256) (.tip 10992))) (.fork (.fork (.tip
    2368) (.tip 9296)) (.tip 6192))) (.fork (.fork (.fork (.tip 1344) (.tip 8544)) (.tip 5264))
    (.fork (.fork (.tip 3376) (.tip 10176)) (.tip 6944)))) (.fork (.fork (.fork (.fork (.tip 928)
    (.tip 8048)) (.tip 4752)) (.fork (.fork (.tip 2880) (.tip 9728)) (.tip 6576))) (.fork (.fork
    (.fork (.tip 1856) (.tip 8912)) (.tip 5776)) (.fork (.fork (.tip 3808) (.tip 10592)) (.tip
    7312))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 96) (.tip 7440)) (.fork (.tip
    3952) (.tip 10769))) (.fork (.fork (.tip 2048) (.tip 9056)) (.tip 5936))) (.fork (.fork (.fork
    (.tip 1088) (.tip 8240)) (.tip 4944)) (.fork (.fork (.tip 3072) (.tip 9920)) (.tip 6720))))
    (.fork (.fork (.fork (.fork (.tip 608) (.tip 7792)) (.fork (.tip 4448) (.tip 11136))) (.fork
    (.fork (.tip 2560) (.tip 9456)) (.tip 6336))) (.fork (.fork (.fork (.tip 1536) (.tip 8672))
    (.tip 5456)) (.fork (.fork (.tip 3552) (.tip 10320)) (.tip 7088))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 352) (.tip 7616)) (.fork (.tip 4192) (.tip 10944))) (.fork (.fork (.tip 2304) (.tip
    9248)) (.tip 6129))) (.fork (.fork (.fork (.tip 1297) (.tip 8496)) (.tip 5200)) (.fork (.fork
    (.tip 3328) (.tip 10128)) (.tip 6896)))) (.fork (.fork (.fork (.fork (.tip 864) (.tip 7984))
    (.tip 4688)) (.fork (.fork (.tip 2816) (.tip 9664)) (.tip 6528))) (.fork (.fork (.fork (.tip
    1792) (.tip 8864)) (.tip 5712)) (.fork (.fork (.tip 3760) (.tip 10528)) (.tip 7249)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip 7520)) (.fork (.tip 4064) (.tip 10864)))
    (.fork (.fork (.tip 2176) (.tip 9137)) (.tip 6032))) (.fork (.fork (.fork (.tip 1200) (.tip
    8368)) (.tip 5072)) (.fork (.fork (.tip 3200) (.tip 10032)) (.tip 6801)))) (.fork (.fork (.fork
    (.fork (.tip 736) (.tip 7888)) (.fork (.tip 4576) (.tip 11217))) (.fork (.fork (.tip 2688) (.tip
    9536)) (.tip 6448))) (.fork (.fork (.fork (.tip 1664) (.tip 8768)) (.tip 5584)) (.fork (.fork
    (.tip 3664) (.tip 10400)) (.tip 7168))))) (.fork (.fork (.fork (.fork (.fork (.tip 480) (.tip
    7697)) (.fork (.tip 4320) (.tip 11040))) (.fork (.fork (.tip 2432) (.tip 9360)) (.tip 6225)))
    (.fork (.fork (.fork (.tip 1408) (.tip 8592)) (.tip 5328)) (.fork (.fork (.tip 3440) (.tip
    10224)) (.tip 6992)))) (.fork (.fork (.fork (.fork (.tip 992) (.tip 8112)) (.tip 4816)) (.fork
    (.fork (.tip 2944) (.tip 9792)) (.tip 6624))) (.fork (.fork (.fork (.tip 1920) (.tip 8960))
    (.tip 5840)) (.fork (.fork (.tip 3856) (.tip 10656)) (.tip 7345))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 7377)) (.fork (.tip 3888) (.tip
    10704))) (.fork (.fork (.tip 1968) (.tip 9008)) (.tip 5873))) (.fork (.fork (.fork (.tip 1024)
    (.tip 8160)) (.tip 4864)) (.fork (.fork (.tip 2992) (.tip 9840)) (.tip 6656)))) (.fork (.fork
    (.fork (.fork (.tip 528) (.tip 7729)) (.fork (.tip 4368) (.tip 11072))) (.fork (.fork (.tip
    2480) (.tip 9392)) (.tip 6272))) (.fork (.fork (.fork (.tip 1456) (.tip 8624)) (.tip 5376))
    (.fork (.fork (.tip 3488) (.tip 10256)) (.tip 7025))))) (.fork (.fork (.fork (.fork (.fork (.tip
    272) (.tip 7552)) (.fork (.tip 4112) (.tip 10896))) (.fork (.fork (.tip 2224) (.tip 9184)) (.tip
    6065))) (.fork (.fork (.fork (.tip 1248) (.tip 8416)) (.tip 5120)) (.fork (.fork (.tip 3248)
    (.tip 10064)) (.tip 6833)))) (.fork (.fork (.fork (.fork (.tip 784) (.tip 7921)) (.fork (.tip
    4624) (.tip 11249))) (.fork (.fork (.tip 2736) (.tip 9584)) (.tip 6480))) (.fork (.fork (.fork
    (.tip 1712) (.tip 8800)) (.tip 5632)) (.fork (.fork (.tip 3696) (.tip 10448)) (.tip 7200))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 144) (.tip 7472)) (.fork (.tip 3985) (.tip
    10801))) (.fork (.fork (.tip 2096) (.tip 9088)) (.tip 5969))) (.fork (.fork (.fork (.tip 1136)
    (.tip 8288)) (.tip 4992)) (.fork (.fork (.tip 3120) (.tip 9968)) (.tip 6752)))) (.fork (.fork
    (.fork (.fork (.tip 656) (.tip 7825)) (.fork (.tip 4496) (.tip 11168))) (.fork (.fork (.tip
    2608) (.tip 9488)) (.tip 6384))) (.fork (.fork (.fork (.tip 1584) (.tip 8704)) (.tip 5504))
    (.fork (.fork (.tip 3600) (.tip 10352)) (.tip 7120))))) (.fork (.fork (.fork (.fork (.fork (.tip
    400) (.tip 7648)) (.fork (.tip 4240) (.tip 10976))) (.fork (.fork (.tip 2352) (.tip 9280)) (.tip
    6176))) (.fork (.fork (.fork (.tip 1329) (.tip 8529)) (.tip 5248)) (.fork (.fork (.tip 3360)
    (.tip 10161)) (.tip 6928)))) (.fork (.fork (.fork (.fork (.tip 912) (.tip 8032)) (.tip 4736))
    (.fork (.fork (.tip 2864) (.tip 9712)) (.tip 6560))) (.fork (.fork (.fork (.tip 1840) (.tip
    8896)) (.tip 5760)) (.fork (.fork (.tip 3792) (.tip 10576)) (.tip 7296))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 80) (.tip 7424)) (.fork (.tip 3936) (.tip 10768)))
    (.fork (.fork (.tip 2032) (.tip 9041)) (.tip 5920))) (.fork (.fork (.fork (.tip 1073) (.tip
    8224)) (.tip 4928)) (.fork (.fork (.tip 3056) (.tip 9904)) (.tip 6705)))) (.fork (.fork (.fork
    (.fork (.tip 592) (.tip 7776)) (.fork (.tip 4432) (.tip 11121))) (.fork (.fork (.tip 2544) (.tip
    9440)) (.tip 6320))) (.fork (.fork (.fork (.tip 1520) (.tip 8657)) (.tip 5440)) (.fork (.fork
    (.tip 3536) (.tip 10304)) (.tip 7072))))) (.fork (.fork (.fork (.fork (.fork (.tip 336) (.tip
    7600)) (.fork (.tip 4176) (.tip 10929))) (.fork (.fork (.tip 2288) (.tip 9232)) (.tip 6128)))
    (.fork (.fork (.fork (.tip 1296) (.tip 8480)) (.tip 5184)) (.fork (.fork (.tip 3312) (.tip
    10112)) (.tip 6880)))) (.fork (.fork (.fork (.fork (.tip 848) (.tip 7968)) (.tip 4672)) (.fork
    (.fork (.tip 2800) (.tip 9648)) (.tip 6513))) (.fork (.fork (.fork (.tip 1776) (.tip 8848))
    (.tip 5696)) (.fork (.fork (.tip 3744) (.tip 10512)) (.tip 7248)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 208) (.tip 7505)) (.fork (.tip 4048) (.tip 10848))) (.fork (.fork
    (.tip 2160) (.tip 9136)) (.tip 6016))) (.fork (.fork (.fork (.tip 1184) (.tip 8352)) (.tip
    5056)) (.fork (.fork (.tip 3184) (.tip 10016)) (.tip 6800)))) (.fork (.fork (.fork (.fork (.tip
    720) (.tip 7872)) (.fork (.tip 4560) (.tip 11216))) (.fork (.fork (.tip 2672) (.tip 9521)) (.tip
    6432))) (.fork (.fork (.fork (.tip 1648) (.tip 8752)) (.tip 5568)) (.fork (.fork (.tip 3648)
    (.tip 10385)) (.tip 7153))))) (.fork (.fork (.fork (.fork (.fork (.tip 464) (.tip 7696)) (.fork
    (.tip 4304) (.tip 11024))) (.fork (.fork (.tip 2416) (.tip 9344)) (.tip 6224))) (.fork (.fork
    (.fork (.tip 1392) (.tip 8576)) (.tip 5312)) (.fork (.fork (.tip 3424) (.tip 10208)) (.tip
    6976)))) (.fork (.fork (.fork (.fork (.tip 976) (.tip 8096)) (.tip 4800)) (.fork (.fork (.tip
    2928) (.tip 9776)) (.tip 6609))) (.fork (.fork (.fork (.tip 1904) (.tip 8945)) (.tip 5824))
    (.fork (.fork (.tip 3840) (.tip 10640)) (.tip 7344)))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 48) (.tip 7408)) (.fork (.tip 3920) (.tip 10736))) (.fork (.fork
    (.tip 2000) (.tip 9024)) (.tip 5904))) (.fork (.fork (.fork (.tip 1056) (.tip 8192)) (.tip
    4896)) (.fork (.fork (.tip 3024) (.tip 9872)) (.tip 6688)))) (.fork (.fork (.fork (.fork (.tip
    560) (.tip 7760)) (.fork (.tip 4400) (.tip 11104))) (.fork (.fork (.tip 2512) (.tip 9424)) (.tip
    6289))) (.fork (.fork (.fork (.tip 1488) (.tip 8640)) (.tip 5408)) (.fork (.fork (.tip 3505)
    (.tip 10288)) (.tip 7056))))) (.fork (.fork (.fork (.fork (.fork (.tip 304) (.tip 7569)) (.fork
    (.tip 4144) (.tip 10912))) (.fork (.fork (.tip 2256) (.tip 9201)) (.tip 6096))) (.fork (.fork
    (.fork (.tip 1265) (.tip 8448)) (.tip 5152)) (.fork (.fork (.tip 3280) (.tip 10096)) (.tip
    6864)))) (.fork (.fork (.fork (.fork (.tip 816) (.tip 7952)) (.tip 4640)) (.fork (.fork (.tip
    2768) (.tip 9616)) (.tip 6496))) (.fork (.fork (.fork (.tip 1744) (.tip 8817)) (.tip 5664))
    (.fork (.fork (.tip 3728) (.tip 10480)) (.tip 7217)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 176) (.tip 7488)) (.fork (.tip 4016) (.tip 10832))) (.fork (.fork (.tip 2128) (.tip
    9105)) (.tip 6000))) (.fork (.fork (.fork (.tip 1152) (.tip 8320)) (.tip 5024)) (.fork (.fork
    (.tip 3152) (.tip 10000)) (.tip 6769)))) (.fork (.fork (.fork (.fork (.tip 688) (.tip 7856))
    (.fork (.tip 4528) (.tip 11185))) (.fork (.fork (.tip 2640) (.tip 9504)) (.tip 6400))) (.fork
    (.fork (.fork (.tip 1616) (.tip 8721)) (.tip 5536)) (.fork (.fork (.tip 3616) (.tip 10368))
    (.tip 7136))))) (.fork (.fork (.fork (.fork (.fork (.tip 432) (.tip 7665)) (.fork (.tip 4272)
    (.tip 10993))) (.fork (.fork (.tip 2384) (.tip 9312)) (.tip 6193))) (.fork (.fork (.fork (.tip
    1360) (.tip 8560)) (.tip 5280)) (.fork (.fork (.tip 3392) (.tip 10192)) (.tip 6960)))) (.fork
    (.fork (.fork (.fork (.tip 944) (.tip 8064)) (.tip 4768)) (.fork (.fork (.tip 2896) (.tip 9744))
    (.tip 6592))) (.fork (.fork (.fork (.tip 1872) (.tip 8928)) (.tip 5792)) (.fork (.fork (.tip
    3824) (.tip 10608)) (.tip 7313))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    112) (.tip 7441)) (.fork (.tip 3968) (.tip 10784))) (.fork (.fork (.tip 2064) (.tip 9072)) (.tip
    5952))) (.fork (.fork (.fork (.tip 1104) (.tip 8256)) (.tip 4960)) (.fork (.fork (.tip 3088)
    (.tip 9936)) (.tip 6736)))) (.fork (.fork (.fork (.fork (.tip 624) (.tip 7808)) (.fork (.tip
    4464) (.tip 11152))) (.fork (.fork (.tip 2576) (.tip 9457)) (.tip 6352))) (.fork (.fork (.fork
    (.tip 1552) (.tip 8688)) (.tip 5472)) (.fork (.fork (.tip 3568) (.tip 10321)) (.tip 7089)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 368) (.tip 7632)) (.fork (.tip 4208) (.tip 10960)))
    (.fork (.fork (.tip 2320) (.tip 9264)) (.tip 6144))) (.fork (.fork (.fork (.tip 1312) (.tip
    8512)) (.tip 5216)) (.fork (.fork (.tip 3344) (.tip 10144)) (.tip 6897)))) (.fork (.fork (.fork
    (.fork (.tip 880) (.tip 8000)) (.tip 4704)) (.fork (.fork (.tip 2832) (.tip 9680)) (.tip 6544)))
    (.fork (.fork (.fork (.tip 1808) (.tip 8880)) (.tip 5728)) (.fork (.fork (.tip 3761) (.tip
    10544)) (.tip 7264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 240) (.tip 7536))
    (.fork (.tip 4080) (.tip 10865))) (.fork (.fork (.tip 2192) (.tip 9152)) (.tip 6048))) (.fork
    (.fork (.fork (.tip 1216) (.tip 8384)) (.tip 5088)) (.fork (.fork (.tip 3216) (.tip 10033))
    (.tip 6816)))) (.fork (.fork (.fork (.fork (.tip 752) (.tip 7904)) (.fork (.tip 4592) (.tip
    11232))) (.fork (.fork (.tip 2704) (.tip 9552)) (.tip 6449))) (.fork (.fork (.fork (.tip 1680)
    (.tip 8784)) (.tip 5600)) (.fork (.fork (.tip 3665) (.tip 10416)) (.tip 7184))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 496) (.tip 7712)) (.fork (.tip 4336) (.tip 11056))) (.fork (.fork
    (.tip 2448) (.tip 9361)) (.tip 6240))) (.fork (.fork (.fork (.tip 1424) (.tip 8593)) (.tip
    5344)) (.fork (.fork (.tip 3456) (.tip 10225)) (.tip 7008)))) (.fork (.fork (.fork (.fork (.tip
    1008) (.tip 8128)) (.tip 4832)) (.fork (.fork (.tip 2960) (.tip 9808)) (.tip 6640))) (.fork
    (.fork (.fork (.tip 1936) (.tip 8976)) (.tip 5856)) (.fork (.fork (.tip 3857) (.tip 10672))
    (.tip 7360)))))))))) σ)
  numSlots := 818
  kept := Store.get step19Kept
  numPivots := 208
  pivot := Store.get step19Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 322)) (.fork (.tip 450) (.tip 1134))) (.fork (.fork (.tip 234) (.tip 957))
    (.tip 142))) (.fork (.fork (.fork (.tip 422) (.tip 560)) (.tip 401)) (.fork (.fork (.tip 345)
    (.tip 1050)) (.tip 272)))) (.fork (.fork (.fork (.fork (.tip 54) (.tip 822)) (.fork (.tip 504)
    (.tip 182))) (.fork (.fork (.tip 291) (.tip 993)) (.tip 296))) (.fork (.fork (.fork (.tip 153)
    (.tip 918)) (.tip 62)) (.fork (.fork (.tip 405) (.tip 1089)) (.tip 553))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 27) (.tip 398)) (.fork (.tip 474) (.tip 544))) (.fork (.fork (.tip 261)
    (.tip 482)) (.tip 475))) (.fork (.fork (.fork (.tip 196) (.tip 620)) (.tip 125)) (.fork (.fork
    (.tip 372) (.tip 1071)) (.tip 430)))) (.fork (.fork (.fork (.fork (.tip 78) (.tip 846)) (.fork
    (.tip 534) (.tip 1203))) (.fork (.fork (.tip 321) (.tip 1014)) (.tip 738))) (.fork (.fork (.fork
    (.tip 192) (.tip 14)) (.tip 118)) (.fork (.fork (.tip 426) (.tip 1110)) (.tip 515)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 502)) (.fork (.tip 100) (.tip 1149))) (.fork
    (.fork (.tip 249) (.tip 164)) (.tip 451))) (.fork (.fork (.fork (.tip 114) (.tip 350)) (.tip
    573)) (.fork (.fork (.tip 360) (.tip 1062)) (.tip 341)))) (.fork (.fork (.fork (.fork (.tip 66)
    (.tip 574)) (.fork (.tip 519) (.tip 317))) (.fork (.fork (.tip 303) (.tip 1005)) (.tip 729)))
    (.fork (.fork (.fork (.tip 177) (.tip 446)) (.tip 160)) (.fork (.fork (.tip 417) (.tip 1098))
    (.tip 478))))) (.fork (.fork (.fork (.fork (.fork (.tip 39) (.tip 509)) (.fork (.tip 492) (.tip
    161))) (.fork (.fork (.tip 276) (.tip 104)) (.tip 377))) (.fork (.fork (.fork (.tip 138) (.tip
    400)) (.tip 622)) (.fork (.fork (.tip 176) (.tip 586)) (.tip 768)))) (.fork (.fork (.fork (.fork
    (.tip 90) (.tip 146)) (.tip 431)) (.fork (.fork (.tip 333) (.tip 1032)) (.tip 290))) (.fork
    (.fork (.fork (.tip 216) (.tip 71)) (.tip 669)) (.fork (.fork (.tip 438) (.tip 1122)) (.tip
    221))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 224)) (.fork (.tip
    17) (.tip 505))) (.fork (.fork (.tip 243) (.tip 232)) (.tip 68))) (.fork (.fork (.fork (.tip
    166) (.tip 879)) (.tip 389)) (.fork (.fork (.tip 354) (.tip 1056)) (.tip 301)))) (.fork (.fork
    (.fork (.fork (.tip 60) (.tip 602)) (.fork (.tip 513) (.tip 1185))) (.fork (.fork (.tip 297)
    (.tip 155)) (.tip 723))) (.fork (.fork (.fork (.tip 165) (.tip 85)) (.tip 77)) (.fork (.fork
    (.tip 411) (.tip 365)) (.tip 566))))) (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 813))
    (.fork (.tip 483) (.tip 31))) (.fork (.fork (.tip 270) (.tip 978)) (.tip 427))) (.fork (.fork
    (.fork (.tip 132) (.tip 909)) (.tip 514)) (.fork (.fork (.tip 381) (.tip 542)) (.tip 392))))
    (.fork (.fork (.fork (.fork (.tip 84) (.tip 497)) (.tip 107)) (.fork (.fork (.tip 327) (.tip
    1023)) (.tip 337))) (.fork (.fork (.fork (.tip 204) (.tip 939)) (.tip 65)) (.fork (.fork (.tip
    80) (.tip 1116)) (.tip 792)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 349))
    (.fork (.tip 465) (.tip 470))) (.fork (.fork (.tip 255) (.tip 969)) (.tip 248))) (.fork (.fork
    (.fork (.tip 120) (.tip 353)) (.tip 554)) (.fork (.fork (.tip 366) (.tip 95)) (.tip 759))))
    (.fork (.fork (.fork (.fork (.tip 72) (.tip 584)) (.fork (.tip 525) (.tip 1197))) (.fork (.fork
    (.tip 312) (.tip 259)) (.tip 383))) (.fork (.fork (.fork (.tip 186) (.tip 930)) (.tip 645))
    (.fork (.fork (.tip 112) (.tip 1101)) (.tip 786))))) (.fork (.fork (.fork (.fork (.fork (.tip
    45) (.tip 819)) (.fork (.tip 498) (.tip 1173))) (.fork (.fork (.tip 282) (.tip 563)) (.tip
    714))) (.fork (.fork (.fork (.tip 144) (.tip 188)) (.tip 615)) (.fork (.fork (.tip 396) (.tip
    269)) (.tip 473)))) (.fork (.fork (.fork (.fork (.tip 96) (.tip 326)) (.tip 302)) (.fork (.fork
    (.tip 339) (.tip 1041)) (.tip 460))) (.fork (.fork (.fork (.tip 225) (.tip 229)) (.tip 32))
    (.fork (.fork (.tip 2) (.tip 1128)) (.tip 801)))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 3) (.tip 223)) (.fork (.tip 453) (.tip 1137))) (.fork (.fork (.tip 240)
    (.tip 47)) (.tip 687))) (.fork (.fork (.fork (.tip 331) (.tip 575)) (.tip 344)) (.fork (.fork
    (.tip 348) (.tip 1053)) (.tip 551)))) (.fork (.fork (.fork (.fork (.tip 57) (.tip 601)) (.fork
    (.tip 507) (.tip 38))) (.fork (.fork (.tip 294) (.tip 999)) (.tip 157))) (.fork (.fork (.fork
    (.tip 159) (.tip 539)) (.tip 627)) (.fork (.fork (.tip 73) (.tip 1095)) (.tip 780))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 30) (.tip 517)) (.fork (.tip 477) (.tip 545))) (.fork (.fork
    (.tip 264) (.tip 412)) (.tip 705))) (.fork (.fork (.fork (.tip 25) (.tip 605)) (.tip 597))
    (.fork (.fork (.tip 378) (.tip 541)) (.tip 391)))) (.fork (.fork (.fork (.fork (.tip 81) (.tip
    849)) (.tip 44)) (.fork (.fork (.tip 324) (.tip 1017)) (.tip 281))) (.fork (.fork (.fork (.tip
    198) (.tip 307)) (.tip 139)) (.fork (.fork (.tip 429) (.tip 1113)) (.tip 499)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 18) (.tip 503)) (.fork (.tip 462) (.tip 1152))) (.fork (.fork
    (.tip 252) (.tip 409)) (.tip 696))) (.fork (.fork (.fork (.tip 50) (.tip 440)) (.tip 579))
    (.fork (.fork (.tip 363) (.tip 1065)) (.tip 343)))) (.fork (.fork (.fork (.fork (.tip 69) (.tip
    837)) (.fork (.tip 522) (.tip 37))) (.fork (.fork (.tip 309) (.tip 368)) (.tip 98))) (.fork
    (.fork (.fork (.tip 180) (.tip 145)) (.tip 115)) (.fork (.fork (.tip 29) (.tip 494)) (.tip
    479))))) (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip 490)) (.fork (.tip 495) (.tip 34)))
    (.fork (.fork (.tip 279) (.tip 236)) (.tip 379))) (.fork (.fork (.fork (.tip 141) (.tip 187))
    (.tip 26)) (.fork (.fork (.tip 329) (.tip 1083)) (.tip 771)))) (.fork (.fork (.fork (.fork (.tip
    93) (.tip 323)) (.tip 549)) (.fork (.fork (.tip 336) (.tip 1038)) (.tip 458))) (.fork (.fork
    (.fork (.tip 222) (.tip 948)) (.tip 675)) (.fork (.fork (.tip 444) (.tip 1125)) (.tip 607)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 226)) (.fork (.tip 319) (.tip
    506))) (.fork (.fork (.tip 246) (.tip 963)) (.tip 448))) (.fork (.fork (.fork (.tip 111) (.tip
    885)) (.tip 434)) (.fork (.fork (.tip 357) (.tip 1059)) (.tip 340)))) (.fork (.fork (.fork
    (.fork (.tip 63) (.tip 831)) (.fork (.tip 516) (.tip 1188))) (.fork (.fork (.tip 300) (.tip
    238)) (.tip 726))) (.fork (.fork (.fork (.tip 171) (.tip 924)) (.tip 82)) (.fork (.fork (.tip
    414) (.tip 589)) (.tip 556))))) (.fork (.fork (.fork (.fork (.fork (.tip 36) (.tip 816)) (.fork
    (.tip 489) (.tip 1167))) (.fork (.fork (.tip 273) (.tip 981)) (.tip 428))) (.fork (.fork (.fork
    (.tip 167) (.tip 915)) (.tip 557)) (.fork (.fork (.tip 387) (.tip 527)) (.tip 592)))) (.fork
    (.fork (.fork (.fork (.tip 87) (.tip 218)) (.tip 347)) (.fork (.fork (.tip 330) (.tip 1029))
    (.tip 744))) (.fork (.fork (.fork (.tip 210) (.tip 942)) (.tip 663)) (.fork (.fork (.tip 435)
    (.tip 1119)) (.tip 275)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 397))
    (.fork (.tip 468) (.tip 1158))) (.fork (.fork (.tip 258) (.tip 374)) (.tip 425))) (.fork (.fork
    (.fork (.tip 421) (.tip 491)) (.tip 588)) (.fork (.fork (.tip 369) (.tip 523)) (.tip 299))))
    (.fork (.fork (.fork (.fork (.tip 75) (.tip 464)) (.fork (.tip 528) (.tip 581))) (.fork (.fork
    (.tip 318) (.tip 1011)) (.tip 385))) (.fork (.fork (.fork (.tip 189) (.tip 933)) (.tip 181))
    (.fork (.fork (.tip 76) (.tip 1104)) (.tip 789))))) (.fork (.fork (.fork (.fork (.fork (.tip 51)
    (.tip 596)) (.fork (.tip 501) (.tip 1176))) (.fork (.fork (.tip 288) (.tip 562)) (.tip 170)))
    (.fork (.fork (.fork (.tip 147) (.tip 352)) (.tip 623)) (.fork (.fork (.tip 130) (.tip 244))
    (.tip 572)))) (.fork (.fork (.fork (.fork (.tip 102) (.tip 578)) (.tip 227)) (.fork (.fork (.tip
    342) (.tip 1044)) (.tip 750))) (.fork (.fork (.fork (.tip 231) (.tip 954)) (.tip 152)) (.fork
    (.fork (.tip 133) (.tip 1131)) (.tip 203))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 1) (.tip 320)) (.fork (.tip 202) (.tip 485))) (.fork (.fork (.tip
    237) (.tip 109)) (.tip 20))) (.fork (.fork (.fork (.tip 105) (.tip 873)) (.tip 561)) (.fork
    (.fork (.tip 508) (.tip 110)) (.tip 753)))) (.fork (.fork (.fork (.fork (.tip 265) (.tip 536))
    (.fork (.tip 496) (.tip 1179))) (.fork (.fork (.tip 91) (.tip 996)) (.tip 720))) (.fork (.fork
    (.fork (.tip 156) (.tip 604)) (.tip 624)) (.fork (.fork (.tip 408) (.tip 1092)) (.tip 371)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 67) (.tip 810)) (.fork (.tip 137) (.tip 1161))) (.fork
    (.fork (.tip 404) (.tip 975)) (.tip 179))) (.fork (.fork (.fork (.tip 129) (.tip 903)) (.tip
    594)) (.fork (.fork (.tip 375) (.tip 1074)) (.tip 533)))) (.fork (.fork (.fork (.fork (.tip 143)
    (.tip 293)) (.fork (.tip 106) (.tip 359))) (.fork (.fork (.tip 55) (.tip 355)) (.tip 454)))
    (.fork (.fork (.fork (.tip 195) (.tip 936)) (.tip 654)) (.fork (.fork (.tip 79) (.tip 242))
    (.tip 253)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 559)) (.fork (.tip 41)
    (.tip 569))) (.fork (.fork (.tip 367) (.tip 966)) (.tip 122))) (.fork (.fork (.fork (.tip 22)
    (.tip 891)) (.tip 576)) (.fork (.fork (.tip 493) (.tip 538)) (.tip 756)))) (.fork (.fork (.fork
    (.fork (.tip 361) (.tip 548)) (.fork (.tip 154) (.tip 1194))) (.fork (.fork (.tip 306) (.tip
    328)) (.tip 382))) (.fork (.fork (.fork (.tip 271) (.tip 927)) (.tip 639)) (.fork (.fork (.tip
    7) (.tip 484)) (.tip 783))))) (.fork (.fork (.fork (.fork (.fork (.tip 262) (.tip 520)) (.fork
    (.tip 289) (.tip 1170))) (.fork (.fork (.tip 13) (.tip 984)) (.tip 711))) (.fork (.fork (.fork
    (.tip 23) (.tip 257)) (.tip 609)) (.fork (.fork (.tip 390) (.tip 407)) (.tip 593)))) (.fork
    (.fork (.fork (.fork (.tip 455) (.tip 861)) (.tip 546)) (.fork (.fork (.tip 149) (.tip 1035))
    (.tip 747))) (.fork (.fork (.fork (.tip 219) (.tip 945)) (.tip 672)) (.fork (.fork (.tip 441)
    (.tip 245)) (.tip 798))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 532) (.tip
    807)) (.fork (.tip 456) (.tip 1143))) (.fork (.fork (.tip 500) (.tip 89)) (.tip 690))) (.fork
    (.fork (.fork (.tip 332) (.tip 882)) (.tip 567)) (.fork (.fork (.tip 286) (.tip 314)) (.tip
    185)))) (.fork (.fork (.fork (.fork (.tip 268) (.tip 828)) (.fork (.tip 103) (.tip 140))) (.fork
    (.fork (.tip 370) (.tip 1002)) (.tip 158))) (.fork (.fork (.fork (.tip 168) (.tip 278)) (.tip
    633)) (.fork (.fork (.tip 316) (.tip 613)) (.tip 436))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 46) (.tip 518)) (.fork (.tip 486) (.tip 83))) (.fork (.fork (.tip 74) (.tip 580)) (.tip
    376))) (.fork (.fork (.fork (.tip 61) (.tip 912)) (.tip 603)) (.fork (.fork (.tip 384) (.tip
    1077)) (.tip 765)))) (.fork (.fork (.fork (.fork (.tip 452) (.tip 855)) (.tip 540)) (.fork
    (.fork (.tip 172) (.tip 1026)) (.tip 206))) (.fork (.fork (.fork (.tip 207) (.tip 406)) (.tip
    660)) (.fork (.fork (.tip 432) (.tip 416)) (.tip 220)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 43) (.tip 395)) (.fork (.tip 178) (.tip 466))) (.fork (.fork (.tip 443) (.tip 481))
    (.tip 699))) (.fork (.fork (.fork (.tip 123) (.tip 897)) (.tip 585)) (.fork (.fork (.tip 239)
    (.tip 1068)) (.tip 388)))) (.fork (.fork (.fork (.fork (.tip 59) (.tip 840)) (.fork (.tip 214)
    (.tip 1200))) (.fork (.fork (.tip 315) (.tip 287)) (.tip 735))) (.fork (.fork (.fork (.tip 547)
    (.tip 86)) (.tip 648)) (.fork (.fork (.tip 423) (.tip 419)) (.tip 599))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 48) (.tip 619)) (.fork (.tip 472) (.tip 35))) (.fork (.fork (.tip 285) (.tip
    990)) (.tip 295))) (.fork (.fork (.fork (.tip 169) (.tip 304)) (.tip 618)) (.fork (.fork (.tip
    399) (.tip 1086)) (.tip 774)))) (.fork (.fork (.fork (.fork (.tip 99) (.tip 867)) (.tip 555))
    (.fork (.fork (.tip 283) (.tip 461)) (.tip 251))) (.fork (.fork (.fork (.tip 228) (.tip 92))
    (.tip 681)) (.fork (.fork (.tip 447) (.tip 530)) (.tip 346)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 10) (.tip 325)) (.fork (.tip 136) (.tip 1140))) (.fork (.fork
    (.tip 274) (.tip 960)) (.tip 334))) (.fork (.fork (.fork (.tip 108) (.tip 876)) (.tip 564))
    (.fork (.fork (.tip 351) (.tip 233)) (.tip 184)))) (.fork (.fork (.fork (.fork (.tip 163) (.tip
    825)) (.fork (.tip 510) (.tip 1182))) (.fork (.fork (.tip 94) (.tip 190)) (.tip 56))) (.fork
    (.fork (.fork (.tip 162) (.tip 921)) (.tip 630)) (.fork (.fork (.tip 131) (.tip 529)) (.tip
    610))))) (.fork (.fork (.fork (.fork (.fork (.tip 247) (.tip 284)) (.fork (.tip 480) (.tip
    1164))) (.fork (.fork (.tip 267) (.tip 362)) (.tip 476))) (.fork (.fork (.fork (.tip 197) (.tip
    906)) (.tip 600)) (.fork (.fork (.tip 175) (.tip 526)) (.tip 433)))) (.fork (.fork (.fork (.fork
    (.tip 335) (.tip 852)) (.tip 537)) (.fork (.fork (.tip 97) (.tip 1020)) (.tip 741))) (.fork
    (.fork (.fork (.tip 201) (.tip 53)) (.tip 657)) (.fork (.fork (.tip 4) (.tip 587)) (.tip
    254)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 40) (.tip 394)) (.fork (.tip 101)
    (.tip 1155))) (.fork (.fork (.tip 277) (.tip 263)) (.tip 424))) (.fork (.fork (.fork (.tip 117)
    (.tip 894)) (.tip 582)) (.fork (.fork (.tip 191) (.tip 241)) (.tip 266)))) (.fork (.fork (.fork
    (.fork (.tip 364) (.tip 463)) (.fork (.tip 211) (.tip 116))) (.fork (.fork (.tip 568) (.tip
    1008)) (.tip 732))) (.fork (.fork (.fork (.tip 183) (.tip 215)) (.tip 642)) (.fork (.fork (.tip
    420) (.tip 418)) (.tip 598))))) (.fork (.fork (.fork (.fork (.fork (.tip 121) (.tip 521)) (.fork
    (.tip 511) (.tip 119))) (.fork (.fork (.tip 52) (.tip 987)) (.tip 128))) (.fork (.fork (.fork
    (.tip 127) (.tip 442)) (.tip 612)) (.fork (.fork (.tip 393) (.tip 415)) (.tip 571)))) (.fork
    (.fork (.fork (.fork (.tip 338) (.tip 864)) (.tip 552)) (.fork (.fork (.tip 308) (.tip 524))
    (.tip 250))) (.fork (.fork (.fork (.tip 608) (.tip 951)) (.tip 678)) (.fork (.fork (.tip 58)
    (.tip 413)) (.tip 488))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip
    449)) (.fork (.tip 459) (.tip 1146))) (.fork (.fork (.tip 487) (.tip 313)) (.tip 693))) (.fork
    (.fork (.fork (.tip 49) (.tip 888)) (.tip 570)) (.fork (.fork (.tip 410) (.tip 595)) (.tip
    577)))) (.fork (.fork (.fork (.fork (.tip 193) (.tip 834)) (.fork (.tip 208) (.tip 1191)))
    (.fork (.fork (.tip 565) (.tip 212)) (.tip 298))) (.fork (.fork (.fork (.tip 174) (.tip 403))
    (.tip 636)) (.fork (.fork (.tip 28) (.tip 614)) (.tip 437))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 88) (.tip 616)) (.fork (.tip 205) (.tip 151))) (.fork (.fork (.tip 5) (.tip 235))
    (.tip 708))) (.fork (.fork (.fork (.tip 135) (.tip 256)) (.tip 606)) (.fork (.fork (.tip 199)
    (.tip 1080)) (.tip 512)))) (.fork (.fork (.fork (.fork (.tip 386) (.tip 858)) (.tip 543)) (.fork
    (.fork (.tip 280) (.tip 311)) (.tip 457))) (.fork (.fork (.fork (.tip 213) (.tip 310)) (.tip
    666)) (.fork (.fork (.tip 8) (.tip 617)) (.tip 795)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 19) (.tip 439)) (.fork (.tip 471) (.tip 467))) (.fork (.fork (.tip 611) (.tip 972))
    (.tip 702))) (.fork (.fork (.fork (.tip 126) (.tip 900)) (.tip 591)) (.fork (.fork (.tip 445)
    (.tip 356)) (.tip 762)))) (.fork (.fork (.fork (.fork (.tip 134) (.tip 843)) (.fork (.tip 531)
    (.tip 358))) (.fork (.fork (.tip 469) (.tip 260)) (.tip 173))) (.fork (.fork (.fork (.tip 583)
    (.tip 148)) (.tip 651)) (.fork (.fork (.tip 113) (.tip 1107)) (.tip 217))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 380) (.tip 535)) (.fork (.tip 292) (.tip 64))) (.fork (.fork (.tip
    70) (.tip 209)) (.tip 717))) (.fork (.fork (.fork (.tip 150) (.tip 305)) (.tip 621)) (.fork
    (.fork (.tip 402) (.tip 194)) (.tip 777)))) (.fork (.fork (.fork (.fork (.tip 124) (.tip 870))
    (.tip 558)) (.fork (.fork (.tip 373) (.tip 1047)) (.tip 550))) (.fork (.fork (.fork (.tip 200)
    (.tip 230)) (.tip 684)) (.fork (.fork (.tip 11) (.tip 590)) (.tip 804)))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x2d4e8934849191293a9cdaf2acc710])) (.tip ([0x2d4e8932949211463abcdb32a9c710])))
    (.tip ([0x2d4e8934848cd1463aa4daf2a9c710]))) (.fork (.fork (.tip
    ([0x2d4e8932f48a51483accdc62a9c710])) (.tip ([0x2d4e8934848a51333b18da72abc710]))) (.tip
    ([0x2d4e8932748a51483b18daf2acc710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e8932748a51463accdaf2b20710])) (.tip ([0x2d4e8932748a51333b18dc82abc710]))) (.tip
    ([0x2d4e89329492112f3b18db32a9c710]))) (.fork (.tip ([0x2d4e8932748a51463accdc82abc710])) (.tip
    ([0x2d4e89329489d12f3b18db32b20710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8934648a51483abcdb32a9c710])) (.tip ([0x2d4e89329489d1463b20db32abc710]))) (.tip
    ([0x2d4e89346489d1483aa4daf2acc710]))) (.fork (.fork (.tip ([0x2d4e8934848a51463accdaf2a9c710]))
    (.tip ([0x2d4e89348489d1333b18daf2aa4710]))) (.tip ([0x2d4e8932748a512f3b18db32b20710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e8934848a512f3b18db32a9c710])) (.tip
    ([0x2d4e8934848bd1293b18db32a9c710]))) (.tip ([0x2d4e8933348a51483b18da72abc710]))) (.fork (.tip
    ([0x2d4e89329489d1483accdc62abc710])) (.tip ([0x2d4e89329489d1463accdc82abc710])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2d4e8932949191483accdaf2a9c710])) (.tip
    ([0x2d4e8932948bd1463b20db32a9c710]))) (.tip ([0x2d4e8932948cd1483b18daf2a9c710]))) (.fork
    (.fork (.tip ([0x2d4e8932948bd1463accdc82a9c710])) (.tip ([0x2d4e8934648bd1483accda92a9c710])))
    (.tip ([0x2d4e8932748a51483abcdb32b18710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e89329489d1463accdaf2b20710])) (.tip ([0x2d4e89348489d1463accda92abc710]))) (.tip
    ([0x2d4e89329492112f3accdc62a9c710]))) (.fork (.tip ([0x2d4e89329489d1483accdc62abc710])) (.tip
    ([0x2d4e89329489d1483accdaf2b18710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8934848a51273accdaf2b18710])) (.tip ([0x2d4e8932748a51463b20db32abc710]))) (.tip
    ([0x2d4e8934648a51483abcdb32a9c710]))) (.fork (.fork (.tip ([0x2d4e8932949211463abcdb32a9c710]))
    (.tip ([0x2d4e8932748a51483accdc62abc710]))) (.tip ([0x2d4e8934848a51463accdaf2a9c710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e8934848a512f3accdc62a9c710])) (.tip
    ([0x2d4e89346489d1483aa4db32abc710]))) (.tip ([0x2d4e89329489d1483accdaf2b18710]))) (.fork (.tip
    ([0x2d4e89329489d1483b18daf2acc710])) (.tip ([0x2d4e89329489d1483b18daf2acc710]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2d4e8934848a51463a9cdaf2acc710])) (.tip
    ([0x2d4e8932f48a51463b20db32a9c710]))) (.tip ([0x2d4e8932949191483accdaf2a9c710]))) (.fork
    (.fork (.tip ([0x2d4e8934848a51463accdaf2a9c710])) (.tip ([0x2d4e89348489d1333b18da92abc710])))
    (.tip ([0x2d4e89348489d1293abcdb32b18710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e8934848a51273accdaf2b18710])) (.tip ([0x2d4e89329489d1483b18db32abc710]))) (.tip
    ([0x2d4e8932949191483accdaf2a9c710]))) (.fork (.tip ([0x2d4e8932748a51463b20db32abc710])) (.tip
    ([0x2d4e8932f489d1483accdc62aa4710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8932949211333b18da72abc710])) (.tip ([0x2d4e8932748a51483b18db32abc710]))) (.tip
    ([0x2d4e8934648a51483abcdb32a9c710]))) (.fork (.fork (.tip ([0x2d4e8933348a51483b18daf2a9c710]))
    (.tip ([0x2d4e8932f489d1483b18db32aa4710]))) (.tip ([0x2d4e89329489d1483abcdb32b18710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e8932949211463abcdb32a9c710])) (.tip
    ([0x2d4e8932948bd1483accdc62a9c710]))) (.tip ([0x2d4e8932949191483accda72abc710]))) (.fork (.tip
    ([0x2d4e89329489d1463accdc82abc710])) (.tip ([0x2d4e89329489d1463abcdb32b20710])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2d4e8932949211463accda72abc710])) (.tip
    ([0x2d4e8932f489d1463b20db32aa4710]))) (.tip ([0x2d4e8934848cd1463aa4da72abc710]))) (.fork
    (.fork (.tip ([0x2d4e8934848a51463a9cdb32abc710])) (.tip ([0x2d4e8933348bd1483b18da92a9c710])))
    (.tip ([0x2d4e89329489d1483accdaf2b18710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e8933348a51483b18daf2a9c710])) (.tip ([0x2d4e8932948bd1483b18db32a9c710]))) (.tip
    ([0x2d4e8932949191483a9cdb32abc710]))) (.fork (.tip ([0x2d4e8932748a51463accdc82abc710])) (.tip
    ([0x2d4e89348489d1293accdc62abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8932748a51463abcdb32b20710])) (.tip ([0x2d4e89329489d1463accdc82abc710]))) (.tip
    ([0x2d4e8932949211463accdaf2a9c710]))) (.fork (.fork (.tip ([0x2d4e8932949211273accdc62abc710]))
    (.tip ([0x2d4e89329489d1483b18db32abc710]))) (.tip ([0x2d4e89348489d1463accdaf2aa4710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e8932948bd1483accdc62a9c710])) (.tip
    ([0x2d4e8932748a51483b18db32abc710]))) (.tip ([0x2d4e8932748a51463accdaf2b20710]))) (.fork (.tip
    ([0x2d4e89329489d1463b20daf2acc710])) (.tip ([0x2d4e8932948cd1463b20daf2a9c710])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2d4e8932949211273abcdb32b18710])) (.tip
    ([0x2d4e8934848bd1463aa4db32a9c710]))) (.tip ([0x2d4e8934848a51463abcdb32a9c710]))) (.fork
    (.fork (.tip ([0x2d4e8933348a51463b20da72abc710])) (.tip ([0x2d4e89329489d1483b18db32abc710])))
    (.tip ([0x2d4e89329489d1333b18daf2b20710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e8932748a512f3accdc62b20710])) (.tip ([0x2d4e8934848a51273b18db32abc710]))) (.tip
    ([0x2d4e8932f48a51483b18db32a9c710]))) (.fork (.tip ([0x2d4e8934848a51463a9cdb32abc710])) (.tip
    ([0x2d4e89329489d12f3accdc62b20710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8934648a51483accda72abc710])) (.tip ([0x2d4e89348489d1293b18db32abc710]))) (.tip
    ([0x2d4e8932948cd1483b18daf2a9c710]))) (.fork (.fork (.tip ([0x2d4e8932949211333b18daf2a9c710]))
    (.tip ([0x2d4e89333489d1483b18daf2aa4710]))) (.tip ([0x2d4e89348489d1463accdaf2aa4710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e8934848a51463abcdb32a9c710])) (.tip
    ([0x2d4e8932948bd1483b18db32a9c710]))) (.tip ([0x2d4e8934648a51483accda72abc710]))) (.fork (.tip
    ([0x2d4e89329489d1483accdc62abc710])) (.tip ([0x2d4e89329489d1483b18db32abc710])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2d4e8934849191293accda72abc710])) (.tip
    ([0x2d4e89333489d1483b18daf2aa4710]))) (.tip ([0x2d4e8934848cd1293b18da72abc710]))) (.fork
    (.fork (.tip ([0x2d4e8932949191483a9cdb32abc710])) (.tip ([0x2d4e8934848bd1333b18da92a9c710])))
    (.tip ([0x2d4e89329489d1463abcdb32b20710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e8934848a51333b18daf2a9c710])) (.tip ([0x2d4e8932748a51463accdc82abc710]))) (.tip
    ([0x2d4e8934648cd1483aa4da72abc710]))) (.fork (.tip ([0x2d4e8934848a51463accda72abc710])) (.tip
    ([0x2d4e89348489d1463aa4db32abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8934848a51463accdaf2a9c710])) (.tip ([0x2d4e89329489d1483accdc62abc710]))) (.tip
    ([0x2d4e8934848a51463abcdb32a9c710]))) (.fork (.fork (.tip ([0x2d4e8932949211273b18db32abc710]))
    (.tip ([0x2d4e8932748a51483b18db32abc710]))) (.tip ([0x2d4e8932748a51463accdaf2b20710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e8932f48a51483accdc62a9c710])) (.tip
    ([0x2d4e8934848a51273b18db32abc710]))) (.tip ([0x2d4e89348489d1463accdaf2aa4710]))) (.fork (.tip
    ([0x2d4e89348489d1463aa4daf2acc710])) (.tip ([0x2d4e8932748a51463b20db32abc710]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2d4e8934648a51483a9cdaf2acc710])) (.tip
    ([0x2d4e8932948bd1463accdc82a9c710]))) (.tip ([0x2d4e8932949211463accdaf2a9c710]))) (.fork
    (.fork (.tip ([0x2d4e8932f48a51463accdc82a9c710])) (.tip ([0x2d4e8934648bd1483aa4db32a9c710])))
    (.tip ([0x2d4e8932949211273abcdb32b18710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e8932949211273accdaf2b18710])) (.tip ([0x2d4e89348489d1463aa4db32abc710]))) (.tip
    ([0x2d4e8932949211463accdaf2a9c710]))) (.fork (.tip ([0x2d4e8932949211273accdc62abc710])) (.tip
    ([0x2d4e89348489d1463aa4daf2acc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8934848a51273b18daf2acc710])) (.tip ([0x2d4e8934848a51463a9cdb32abc710]))) (.tip
    ([0x2d4e8932949191483accdaf2a9c710]))) (.fork (.fork (.tip ([0x2d4e8932949191483abcdb32a9c710]))
    (.tip ([0x2d4e89329489d1483b18db32abc710]))) (.tip ([0x2d4e89348489d1463abcdb32aa4710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e8934848a512f3b18db32a9c710])) (.tip
    ([0x2d4e8932948bd1463accdc82a9c710]))) (.tip ([0x2d4e8932949191483a9cdb32abc710]))) (.fork (.tip
    ([0x2d4e8932f48a51333b18dc82a9c710])) (.tip ([0x2d4e8932748a51463abcdb32b20710])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2d4e8934648a51483accdaf2a9c710])) (.tip
    ([0x2d4e89333489d1463b20da92abc710]))) (.tip ([0x2d4e8932949211463a9cdb32abc710]))) (.fork
    (.fork (.tip ([0x2d4e8934648a51483a9cdb32abc710])) (.tip ([0x2d4e8932948bd1483b18db32a9c710])))
    (.tip ([0x2d4e89348489d12f3b18db32aa4710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e8932949211463accdaf2a9c710])) (.tip ([0x2d4e8934848bd1463aa4db32a9c710]))) (.tip
    ([0x2d4e8934648a51483accda72abc710]))) (.fork (.tip ([0x2d4e8932748a51483b18db32abc710])) (.tip
    ([0x2d4e89329489d1483accdc62abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8932748a51483accdaf2b18710])) (.tip ([0x2d4e8932748a51483accdc62abc710]))) (.tip
    ([0x2d4e8934648a51483accdaf2a9c710]))) (.fork (.fork (.tip ([0x2d4e8934848a51463accda72abc710]))
    (.tip ([0x2d4e89329489d1333b18dc82abc710]))) (.tip ([0x2d4e89348489d12f3b18db32aa4710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e89329492112f3accdc62a9c710])) (.tip
    ([0x2d4e89346489d1483accda92abc710]))) (.tip ([0x2d4e8934848a51273b18daf2acc710]))) (.fork (.tip
    ([0x2d4e8934848cd1293b18daf2a9c710])) (.tip ([0x2d4e8932949211463accdaf2a9c710]))))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2d4e8932949191483a9cdaf2acc710]))
    (.tip ([0x2d4e8934848a51463abcdb32a9c710]))) (.tip ([0x2d4e8932948cd1463b20daf2a9c710]))) (.fork
    (.fork (.tip ([0x2d4e8934848a51463accda72abc710])) (.tip ([0x2d4e89333489d1483b18da92abc710])))
    (.tip ([0x2d4e89348489d1333b18daf2aa4710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e89329489d1463accdaf2b20710])) (.tip ([0x2d4e89348489d1293b18db32abc710]))) (.tip
    ([0x2d4e89329492112f3b18db32a9c710]))) (.fork (.tip ([0x2d4e8932949211273b18db32abc710])) (.tip
    ([0x2d4e89348489d12f3accdc62aa4710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8934848a51463accda72abc710])) (.tip ([0x2d4e8933348bd1463b20da92a9c710]))) (.tip
    ([0x2d4e8934648cd1483aa4daf2a9c710]))) (.fork (.fork (.tip ([0x2d4e8934848a51333b18daf2a9c710]))
    (.tip ([0x2d4e89329489d1333b18daf2b20710]))) (.tip ([0x2d4e89346489d1483accdaf2aa4710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e89329492112f3b18db32a9c710])) (.tip
    ([0x2d4e8934848a512f3b18db32a9c710]))) (.tip ([0x2d4e8934648a51483accda72abc710]))) (.fork (.tip
    ([0x2d4e8932949211273accdc62abc710])) (.tip ([0x2d4e89348489d1293b18db32abc710])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2d4e8932949211463accdaf2a9c710])) (.tip
    ([0x2d4e8932f48a51463b20db32a9c710]))) (.tip ([0x2d4e8934848a512f3b18db32a9c710]))) (.fork
    (.fork (.tip ([0x2d4e8934849191293a9cdb32abc710])) (.tip ([0x2d4e8932948bd1483accdc62a9c710])))
    (.tip ([0x2d4e89348489d1463abcdb32aa4710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e89329489d12f3accdc62b20710])) (.tip ([0x2d4e89329489d1463accdc82abc710]))) (.tip
    ([0x2d4e8932948bd1483accdc62a9c710]))) (.fork (.tip ([0x2d4e8934848a51463accda72abc710])) (.tip
    ([0x2d4e89329489d1463accdaf2b20710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8932949211273accdaf2b18710])) (.tip ([0x2d4e89348489d1293accdc62abc710]))) (.tip
    ([0x2d4e8932949191483abcdb32a9c710]))) (.fork (.fork (.tip ([0x2d4e8934848a51273b18db32abc710]))
    (.tip ([0x2d4e89346489d1483accda92abc710]))) (.tip ([0x2d4e89329489d1463accdaf2b20710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e89329492112f3accdc62a9c710])) (.tip
    ([0x2d4e89348489d1293b18db32abc710]))) (.tip ([0x2d4e8932748a51483accdaf2b18710]))) (.fork (.tip
    ([0x2d4e8932748a51483b18daf2acc710])) (.tip ([0x2d4e8932748a512f3b18db32b20710]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2d4e8932949211463a9cdaf2acc710])) (.tip
    ([0x2d4e8934848bd1463accda92a9c710]))) (.tip ([0x2d4e8934848a51463accdaf2a9c710]))) (.fork
    (.fork (.tip ([0x2d4e8932948bd1463b20db32a9c710])) (.tip ([0x2d4e8932748a51483b18db32abc710])))
    (.tip ([0x2d4e8934848a51273abcdb32b18710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e8932949211273accdaf2b18710])) (.tip ([0x2d4e8932748a51483b18db32abc710]))) (.tip
    ([0x2d4e8934848a51463accdaf2a9c710]))) (.fork (.tip ([0x2d4e8934848a51273accdc62abc710])) (.tip
    ([0x2d4e89329489d1483b18daf2acc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8933348a51483b18da72abc710])) (.tip ([0x2d4e89348489d1463aa4db32abc710]))) (.tip
    ([0x2d4e8934648a51483accdaf2a9c710]))) (.fork (.fork (.tip ([0x2d4e8934849191293abcdb32a9c710]))
    (.tip ([0x2d4e89346489d1483aa4db32abc710]))) (.tip ([0x2d4e89329489d1483abcdb32b18710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e8932f48a51463b20db32a9c710])) (.tip
    ([0x2d4e8934848bd1463accda92a9c710]))) (.tip ([0x2d4e8934648a51483a9cdb32abc710]))) (.fork (.tip
    ([0x2d4e89329489d1483accdc62abc710])) (.tip ([0x2d4e89329489d1463abcdb32b20710])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2d4e8934848a51463accdaf2a9c710])) (.tip
    ([0x2d4e8932f489d1463accdc82aa4710]))) (.tip ([0x2d4e8932948cd1463b20da72abc710]))) (.fork
    (.fork (.tip ([0x2d4e8932949211463a9cdb32abc710])) (.tip ([0x2d4e8932948bd1483b18db32a9c710])))
    (.tip ([0x2d4e8932748a51483accdaf2b18710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e8934848a51463accdaf2a9c710])) (.tip ([0x2d4e8932f48a51483b18db32a9c710]))) (.tip
    ([0x2d4e8934648a51483a9cdb32abc710]))) (.fork (.tip ([0x2d4e89329489d1463accdc82abc710])) (.tip
    ([0x2d4e8934848a51273accdc62abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8934848a51273accdaf2b18710])) (.tip ([0x2d4e89329489d1483accdc62abc710]))) (.tip
    ([0x2d4e8934648a51483accdaf2a9c710]))) (.fork (.fork (.tip ([0x2d4e8932748a51483accdc62abc710]))
    (.tip ([0x2d4e89329489d1483b18db32abc710]))) (.tip ([0x2d4e8932f489d1483b18db32aa4710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e8934848a512f3accdc62a9c710])) (.tip
    ([0x2d4e89329489d1483b18db32abc710]))) (.tip ([0x2d4e89348489d1293b18daf2acc710]))) (.fork (.tip
    ([0x2d4e8932748a51463b20daf2acc710])) (.tip ([0x2d4e8934848a51463accdaf2a9c710])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2d4e8934848a51273abcdb32b18710])) (.tip
    ([0x2d4e8932948bd1463b20db32a9c710]))) (.tip ([0x2d4e8934849191293accdaf2a9c710]))) (.fork
    (.fork (.tip ([0x2d4e8933348a51463b20daf2a9c710])) (.tip ([0x2d4e89329489d1483b18db32abc710])))
    (.tip ([0x2d4e8932748a51333b18daf2b20710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e89329489d12f3accdc62b20710])) (.tip ([0x2d4e8932949211273b18db32abc710]))) (.tip
    ([0x2d4e8932949211463accdaf2a9c710]))) (.fork (.tip ([0x2d4e8932949211463a9cdb32abc710])) (.tip
    ([0x2d4e8932748a512f3accdc62b20710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8934848a51333b18da72abc710])) (.tip ([0x2d4e89329489d1483b18db32abc710]))) (.tip
    ([0x2d4e8932949191483abcdb32a9c710]))) (.fork (.fork (.tip ([0x2d4e8934848a51333b18daf2a9c710]))
    (.tip ([0x2d4e89348489d1333b18daf2aa4710]))) (.tip ([0x2d4e89346489d1483abcdb32aa4710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e8932949211463abcdb32a9c710])) (.tip
    ([0x2d4e8934848bd1293accdc62a9c710]))) (.tip ([0x2d4e8932949191483accda72abc710]))) (.fork (.tip
    ([0x2d4e8932949211463accda72abc710])) (.tip ([0x2d4e8932748a51483abcdb32b18710])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2d4e8932949191483accda72abc710])) (.tip
    ([0x2d4e89333489d1463b20daf2aa4710]))) (.tip ([0x2d4e8932948cd1483b18da72abc710]))) (.fork
    (.fork (.tip ([0x2d4e8934848a51273b18db32abc710])) (.tip ([0x2d4e8932948bd1333b18dc82a9c710])))
    (.tip ([0x2d4e89348489d1293accdaf2b18710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e8932949211333b18daf2a9c710])) (.tip ([0x2d4e8934848bd1293b18db32a9c710]))) (.tip
    ([0x2d4e8932948cd1483b18da72abc710]))) (.fork (.tip ([0x2d4e8932949211463accda72abc710])) (.tip
    ([0x2d4e89329489d1463b20db32abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8934848a51463abcdb32a9c710])) (.tip ([0x2d4e89348489d1463accda92abc710]))) (.tip
    ([0x2d4e8934848a51463accdaf2a9c710]))) (.fork (.fork (.tip ([0x2d4e8934848a51273accdc62abc710]))
    (.tip ([0x2d4e89333489d1483b18da92abc710]))) (.tip ([0x2d4e89346489d1483accdaf2aa4710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e8932f48a51483accdc62a9c710])) (.tip
    ([0x2d4e89329489d1483b18db32abc710]))) (.tip ([0x2d4e89329489d1463accdaf2b20710]))) (.fork (.tip
    ([0x2d4e8934848a51463a9cdaf2acc710])) (.tip ([0x2d4e8934848cd1463aa4daf2a9c710]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2d4e8934849191293accdaf2a9c710])) (.tip
    ([0x2d4e8932f48a51463accdc82a9c710]))) (.tip ([0x2d4e8934848cd1293b18daf2a9c710]))) (.fork
    (.fork (.tip ([0x2d4e8932948bd1463accdc82a9c710])) (.tip ([0x2d4e8932948bd1483b18db32a9c710])))
    (.tip ([0x2d4e89329489d1483abcdb32b18710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e89329489d1483accdaf2b18710])) (.tip ([0x2d4e89329489d1463b20db32abc710]))) (.tip
    ([0x2d4e8932949211463accdaf2a9c710]))) (.fork (.tip ([0x2d4e8932748a51483accdc62abc710])) (.tip
    ([0x2d4e89329489d1463b20daf2acc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e8932949211273b18daf2acc710])) (.tip ([0x2d4e89329489d1463b20db32abc710]))) (.tip
    ([0x2d4e8933348a51483b18daf2a9c710]))) (.fork (.fork (.tip ([0x2d4e8934848a51463abcdb32a9c710]))
    (.tip ([0x2d4e89329489d1483accdc62abc710]))) (.tip ([0x2d4e89348489d1463accdaf2aa4710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e8932f48a51483b18db32a9c710])) (.tip
    ([0x2d4e8932f48a51463accdc82a9c710]))) (.tip ([0x2d4e89348489d1293accdaf2b18710]))) (.fork (.tip
    ([0x2d4e89348489d1293b18daf2acc710])) (.tip ([0x2d4e89348489d1293b18daf2acc710])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2d4e8934848a51333b18daf2a9c710])) (.tip
    ([0x2d4e89329489d1463b20db32abc710]))) (.tip ([0x2d4e8934848a51463a9cdb32abc710]))) (.fork
    (.fork (.tip ([0x2d4e8934648a51483accdaf2a9c710])) (.tip ([0x2d4e8932f48a51483b18db32a9c710])))
    (.tip ([0x2d4e89329489d12f3b18db32b20710])))) (.fork (.fork (.fork (.tip
    ([0x2d4e8933348a51463b20daf2a9c710])) (.tip ([0x2d4e8932948bd1463b20db32a9c710]))) (.tip
    ([0x2d4e8932949191483accda72abc710]))) (.fork (.tip ([0x2d4e8932748a51483accdc62abc710])) (.tip
    ([0x2d4e89348489d1463accda92abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4e89329489d1483accdaf2b18710])) (.tip ([0x2d4e89329489d1333b18dc82abc710]))) (.tip
    ([0x2d4e8932949191483accdaf2a9c710]))) (.fork (.fork (.tip ([0x2d4e8932949211463accda72abc710]))
    (.tip ([0x2d4e8932f489d1333b18dc82aa4710]))) (.tip ([0x2d4e89329489d12f3b18db32b20710]))))
    (.fork (.fork (.fork (.tip ([0x2d4e8934848a512f3accdc62a9c710])) (.tip
    ([0x2d4e89348489d1333b18da92abc710]))) (.tip ([0x2d4e89329489d1483b18daf2acc710]))) (.fork (.tip
    ([0x2d4e8932948cd1483b18daf2a9c710])) (.tip ([0x2d4e8932949211463abcdb32a9c710])))))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x224eb534849191293a9cdaf2acc710])) (.tip ([0x224eb532949211463abcdb32a9c710]))) (.tip
    ([0x224eb534848cd1463aa4daf2a9c710]))) (.fork (.fork (.tip ([0x224eb532f48a51483accdc62a9c710]))
    (.tip ([0x224eb534848a51333b18da72abc710]))) (.tip ([0x224eb532748a51483b18daf2acc710]))))
    (.fork (.fork (.fork (.tip ([0x224eb532748a51463accdaf2b20710])) (.tip
    ([0x224eb532748a51333b18dc82abc710]))) (.tip ([0x224eb5329492112f3b18db32a9c710]))) (.fork (.tip
    ([0x224eb532748a51463accdc82abc710])) (.tip ([0x224eb5329489d12f3b18db32b20710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x224eb534648a51483abcdb32a9c710])) (.tip
    ([0x224eb5329489d1463b20db32abc710]))) (.tip ([0x224eb5346489d1483aa4daf2acc710]))) (.fork
    (.fork (.tip ([0x224eb534848a51463accdaf2a9c710])) (.tip ([0x224eb5348489d1333b18daf2aa4710])))
    (.tip ([0x224eb532748a512f3b18db32b20710])))) (.fork (.fork (.fork (.tip
    ([0x224eb534848a512f3b18db32a9c710])) (.tip ([0x224eb534848bd1293b18db32a9c710]))) (.tip
    ([0x224eb533348a51483b18da72abc710]))) (.fork (.tip ([0x224eb5329489d1483accdc62abc710])) (.tip
    ([0x224eb5329489d1463accdc82abc710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x224eb532949191483accdaf2a9c710])) (.tip ([0x224eb532948bd1463b20db32a9c710]))) (.tip
    ([0x224eb532948cd1483b18daf2a9c710]))) (.fork (.fork (.tip ([0x224eb532948bd1463accdc82a9c710]))
    (.tip ([0x224eb534648bd1483accda92a9c710]))) (.tip ([0x224eb532748a51483abcdb32b18710]))))
    (.fork (.fork (.fork (.tip ([0x224eb5329489d1463accdaf2b20710])) (.tip
    ([0x224eb5348489d1463accda92abc710]))) (.tip ([0x224eb5329492112f3accdc62a9c710]))) (.fork (.tip
    ([0x224eb5329489d1483accdc62abc710])) (.tip ([0x224eb5329489d1483accdaf2b18710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x224eb534848a51273accdaf2b18710])) (.tip
    ([0x224eb532748a51463b20db32abc710]))) (.tip ([0x224eb534648a51483abcdb32a9c710]))) (.fork
    (.fork (.tip ([0x224eb532949211463abcdb32a9c710])) (.tip ([0x224eb532748a51483accdc62abc710])))
    (.tip ([0x224eb534848a51463accdaf2a9c710])))) (.fork (.fork (.fork (.tip
    ([0x224eb534848a512f3accdc62a9c710])) (.tip ([0x224eb5346489d1483aa4db32abc710]))) (.tip
    ([0x224eb5329489d1483accdaf2b18710]))) (.fork (.tip ([0x224eb5329489d1483b18daf2acc710])) (.tip
    ([0x224eb5329489d1483b18daf2acc710]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x224eb534848a51463a9cdaf2acc710])) (.tip ([0x224eb532f48a51463b20db32a9c710]))) (.tip
    ([0x224eb532949191483accdaf2a9c710]))) (.fork (.fork (.tip ([0x224eb534848a51463accdaf2a9c710]))
    (.tip ([0x224eb5348489d1333b18da92abc710]))) (.tip ([0x224eb5348489d1293abcdb32b18710]))))
    (.fork (.fork (.fork (.tip ([0x224eb534848a51273accdaf2b18710])) (.tip
    ([0x224eb5329489d1483b18db32abc710]))) (.tip ([0x224eb532949191483accdaf2a9c710]))) (.fork (.tip
    ([0x224eb532748a51463b20db32abc710])) (.tip ([0x224eb532f489d1483accdc62aa4710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x224eb532949211333b18da72abc710])) (.tip
    ([0x224eb532748a51483b18db32abc710]))) (.tip ([0x224eb534648a51483abcdb32a9c710]))) (.fork
    (.fork (.tip ([0x224eb533348a51483b18daf2a9c710])) (.tip ([0x224eb532f489d1483b18db32aa4710])))
    (.tip ([0x224eb5329489d1483abcdb32b18710])))) (.fork (.fork (.fork (.tip
    ([0x224eb532949211463abcdb32a9c710])) (.tip ([0x224eb532948bd1483accdc62a9c710]))) (.tip
    ([0x224eb532949191483accda72abc710]))) (.fork (.tip ([0x224eb5329489d1463accdc82abc710])) (.tip
    ([0x224eb5329489d1463abcdb32b20710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x224eb532949211463accda72abc710])) (.tip ([0x224eb532f489d1463b20db32aa4710]))) (.tip
    ([0x224eb534848cd1463aa4da72abc710]))) (.fork (.fork (.tip ([0x224eb534848a51463a9cdb32abc710]))
    (.tip ([0x224eb533348bd1483b18da92a9c710]))) (.tip ([0x224eb5329489d1483accdaf2b18710]))))
    (.fork (.fork (.fork (.tip ([0x224eb533348a51483b18daf2a9c710])) (.tip
    ([0x224eb532948bd1483b18db32a9c710]))) (.tip ([0x224eb532949191483a9cdb32abc710]))) (.fork (.tip
    ([0x224eb532748a51463accdc82abc710])) (.tip ([0x224eb5348489d1293accdc62abc710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x224eb532748a51463abcdb32b20710])) (.tip
    ([0x224eb5329489d1463accdc82abc710]))) (.tip ([0x224eb532949211463accdaf2a9c710]))) (.fork
    (.fork (.tip ([0x224eb532949211273accdc62abc710])) (.tip ([0x224eb5329489d1483b18db32abc710])))
    (.tip ([0x224eb5348489d1463accdaf2aa4710])))) (.fork (.fork (.fork (.tip
    ([0x224eb532948bd1483accdc62a9c710])) (.tip ([0x224eb532748a51483b18db32abc710]))) (.tip
    ([0x224eb532748a51463accdaf2b20710]))) (.fork (.tip ([0x224eb5329489d1463b20daf2acc710])) (.tip
    ([0x224eb532948cd1463b20daf2a9c710])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x224eb532949211273abcdb32b18710])) (.tip ([0x224eb534848bd1463aa4db32a9c710]))) (.tip
    ([0x224eb534848a51463abcdb32a9c710]))) (.fork (.fork (.tip ([0x224eb533348a51463b20da72abc710]))
    (.tip ([0x224eb5329489d1483b18db32abc710]))) (.tip ([0x224eb5329489d1333b18daf2b20710]))))
    (.fork (.fork (.fork (.tip ([0x224eb532748a512f3accdc62b20710])) (.tip
    ([0x224eb534848a51273b18db32abc710]))) (.tip ([0x224eb532f48a51483b18db32a9c710]))) (.fork (.tip
    ([0x224eb534848a51463a9cdb32abc710])) (.tip ([0x224eb5329489d12f3accdc62b20710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x224eb534648a51483accda72abc710])) (.tip
    ([0x224eb5348489d1293b18db32abc710]))) (.tip ([0x224eb532948cd1483b18daf2a9c710]))) (.fork
    (.fork (.tip ([0x224eb532949211333b18daf2a9c710])) (.tip ([0x224eb5333489d1483b18daf2aa4710])))
    (.tip ([0x224eb5348489d1463accdaf2aa4710])))) (.fork (.fork (.fork (.tip
    ([0x224eb534848a51463abcdb32a9c710])) (.tip ([0x224eb532948bd1483b18db32a9c710]))) (.tip
    ([0x224eb534648a51483accda72abc710]))) (.fork (.tip ([0x224eb5329489d1483accdc62abc710])) (.tip
    ([0x224eb5329489d1483b18db32abc710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x224eb534849191293accda72abc710])) (.tip ([0x224eb5333489d1483b18daf2aa4710]))) (.tip
    ([0x224eb534848cd1293b18da72abc710]))) (.fork (.fork (.tip ([0x224eb532949191483a9cdb32abc710]))
    (.tip ([0x224eb534848bd1333b18da92a9c710]))) (.tip ([0x224eb5329489d1463abcdb32b20710]))))
    (.fork (.fork (.fork (.tip ([0x224eb534848a51333b18daf2a9c710])) (.tip
    ([0x224eb532748a51463accdc82abc710]))) (.tip ([0x224eb534648cd1483aa4da72abc710]))) (.fork (.tip
    ([0x224eb534848a51463accda72abc710])) (.tip ([0x224eb5348489d1463aa4db32abc710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x224eb534848a51463accdaf2a9c710])) (.tip
    ([0x224eb5329489d1483accdc62abc710]))) (.tip ([0x224eb534848a51463abcdb32a9c710]))) (.fork
    (.fork (.tip ([0x224eb532949211273b18db32abc710])) (.tip ([0x224eb532748a51483b18db32abc710])))
    (.tip ([0x224eb532748a51463accdaf2b20710])))) (.fork (.fork (.fork (.tip
    ([0x224eb532f48a51483accdc62a9c710])) (.tip ([0x224eb534848a51273b18db32abc710]))) (.tip
    ([0x224eb5348489d1463accdaf2aa4710]))) (.fork (.tip ([0x224eb5348489d1463aa4daf2acc710])) (.tip
    ([0x224eb532748a51463b20db32abc710]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x224eb534648a51483a9cdaf2acc710])) (.tip ([0x224eb532948bd1463accdc82a9c710]))) (.tip
    ([0x224eb532949211463accdaf2a9c710]))) (.fork (.fork (.tip ([0x224eb532f48a51463accdc82a9c710]))
    (.tip ([0x224eb534648bd1483aa4db32a9c710]))) (.tip ([0x224eb532949211273abcdb32b18710]))))
    (.fork (.fork (.fork (.tip ([0x224eb532949211273accdaf2b18710])) (.tip
    ([0x224eb5348489d1463aa4db32abc710]))) (.tip ([0x224eb532949211463accdaf2a9c710]))) (.fork (.tip
    ([0x224eb532949211273accdc62abc710])) (.tip ([0x224eb5348489d1463aa4daf2acc710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x224eb534848a51273b18daf2acc710])) (.tip
    ([0x224eb534848a51463a9cdb32abc710]))) (.tip ([0x224eb532949191483accdaf2a9c710]))) (.fork
    (.fork (.tip ([0x224eb532949191483abcdb32a9c710])) (.tip ([0x224eb5329489d1483b18db32abc710])))
    (.tip ([0x224eb5348489d1463abcdb32aa4710])))) (.fork (.fork (.fork (.tip
    ([0x224eb534848a512f3b18db32a9c710])) (.tip ([0x224eb532948bd1463accdc82a9c710]))) (.tip
    ([0x224eb532949191483a9cdb32abc710]))) (.fork (.tip ([0x224eb532f48a51333b18dc82a9c710])) (.tip
    ([0x224eb532748a51463abcdb32b20710])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x224eb534648a51483accdaf2a9c710])) (.tip ([0x224eb5333489d1463b20da92abc710]))) (.tip
    ([0x224eb532949211463a9cdb32abc710]))) (.fork (.fork (.tip ([0x224eb534648a51483a9cdb32abc710]))
    (.tip ([0x224eb532948bd1483b18db32a9c710]))) (.tip ([0x224eb5348489d12f3b18db32aa4710]))))
    (.fork (.fork (.fork (.tip ([0x224eb532949211463accdaf2a9c710])) (.tip
    ([0x224eb534848bd1463aa4db32a9c710]))) (.tip ([0x224eb534648a51483accda72abc710]))) (.fork (.tip
    ([0x224eb532748a51483b18db32abc710])) (.tip ([0x224eb5329489d1483accdc62abc710]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x224eb532748a51483accdaf2b18710])) (.tip
    ([0x224eb532748a51483accdc62abc710]))) (.tip ([0x224eb534648a51483accdaf2a9c710]))) (.fork
    (.fork (.tip ([0x224eb534848a51463accda72abc710])) (.tip ([0x224eb5329489d1333b18dc82abc710])))
    (.tip ([0x224eb5348489d12f3b18db32aa4710])))) (.fork (.fork (.fork (.tip
    ([0x224eb5329492112f3accdc62a9c710])) (.tip ([0x224eb5346489d1483accda92abc710]))) (.tip
    ([0x224eb534848a51273b18daf2acc710]))) (.fork (.tip ([0x224eb534848cd1293b18daf2a9c710])) (.tip
    ([0x224eb532949211463accdaf2a9c710]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x224eb532949191483a9cdaf2acc710])) (.tip ([0x224eb534848a51463abcdb32a9c710])))
    (.tip ([0x224eb532948cd1463b20daf2a9c710]))) (.fork (.fork (.tip
    ([0x224eb534848a51463accda72abc710])) (.tip ([0x224eb5333489d1483b18da92abc710]))) (.tip
    ([0x224eb5348489d1333b18daf2aa4710])))) (.fork (.fork (.fork (.tip
    ([0x224eb5329489d1463accdaf2b20710])) (.tip ([0x224eb5348489d1293b18db32abc710]))) (.tip
    ([0x224eb5329492112f3b18db32a9c710]))) (.fork (.tip ([0x224eb532949211273b18db32abc710])) (.tip
    ([0x224eb5348489d12f3accdc62aa4710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x224eb534848a51463accda72abc710])) (.tip ([0x224eb533348bd1463b20da92a9c710]))) (.tip
    ([0x224eb534648cd1483aa4daf2a9c710]))) (.fork (.fork (.tip ([0x224eb534848a51333b18daf2a9c710]))
    (.tip ([0x224eb5329489d1333b18daf2b20710]))) (.tip ([0x224eb5346489d1483accdaf2aa4710]))))
    (.fork (.fork (.fork (.tip ([0x224eb5329492112f3b18db32a9c710])) (.tip
    ([0x224eb534848a512f3b18db32a9c710]))) (.tip ([0x224eb534648a51483accda72abc710]))) (.fork (.tip
    ([0x224eb532949211273accdc62abc710])) (.tip ([0x224eb5348489d1293b18db32abc710])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x224eb532949211463accdaf2a9c710])) (.tip
    ([0x224eb532f48a51463b20db32a9c710]))) (.tip ([0x224eb534848a512f3b18db32a9c710]))) (.fork
    (.fork (.tip ([0x224eb534849191293a9cdb32abc710])) (.tip ([0x224eb532948bd1483accdc62a9c710])))
    (.tip ([0x224eb5348489d1463abcdb32aa4710])))) (.fork (.fork (.fork (.tip
    ([0x224eb5329489d12f3accdc62b20710])) (.tip ([0x224eb5329489d1463accdc82abc710]))) (.tip
    ([0x224eb532948bd1483accdc62a9c710]))) (.fork (.tip ([0x224eb534848a51463accda72abc710])) (.tip
    ([0x224eb5329489d1463accdaf2b20710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x224eb532949211273accdaf2b18710])) (.tip ([0x224eb5348489d1293accdc62abc710]))) (.tip
    ([0x224eb532949191483abcdb32a9c710]))) (.fork (.fork (.tip ([0x224eb534848a51273b18db32abc710]))
    (.tip ([0x224eb5346489d1483accda92abc710]))) (.tip ([0x224eb5329489d1463accdaf2b20710]))))
    (.fork (.fork (.fork (.tip ([0x224eb5329492112f3accdc62a9c710])) (.tip
    ([0x224eb5348489d1293b18db32abc710]))) (.tip ([0x224eb532748a51483accdaf2b18710]))) (.fork (.tip
    ([0x224eb532748a51483b18daf2acc710])) (.tip ([0x224eb532748a512f3b18db32b20710]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x224eb532949211463a9cdaf2acc710])) (.tip
    ([0x224eb534848bd1463accda92a9c710]))) (.tip ([0x224eb534848a51463accdaf2a9c710]))) (.fork
    (.fork (.tip ([0x224eb532948bd1463b20db32a9c710])) (.tip ([0x224eb532748a51483b18db32abc710])))
    (.tip ([0x224eb534848a51273abcdb32b18710])))) (.fork (.fork (.fork (.tip
    ([0x224eb532949211273accdaf2b18710])) (.tip ([0x224eb532748a51483b18db32abc710]))) (.tip
    ([0x224eb534848a51463accdaf2a9c710]))) (.fork (.tip ([0x224eb534848a51273accdc62abc710])) (.tip
    ([0x224eb5329489d1483b18daf2acc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x224eb533348a51483b18da72abc710])) (.tip ([0x224eb5348489d1463aa4db32abc710]))) (.tip
    ([0x224eb534648a51483accdaf2a9c710]))) (.fork (.fork (.tip ([0x224eb534849191293abcdb32a9c710]))
    (.tip ([0x224eb5346489d1483aa4db32abc710]))) (.tip ([0x224eb5329489d1483abcdb32b18710]))))
    (.fork (.fork (.fork (.tip ([0x224eb532f48a51463b20db32a9c710])) (.tip
    ([0x224eb534848bd1463accda92a9c710]))) (.tip ([0x224eb534648a51483a9cdb32abc710]))) (.fork (.tip
    ([0x224eb5329489d1483accdc62abc710])) (.tip ([0x224eb5329489d1463abcdb32b20710])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x224eb534848a51463accdaf2a9c710])) (.tip
    ([0x224eb532f489d1463accdc82aa4710]))) (.tip ([0x224eb532948cd1463b20da72abc710]))) (.fork
    (.fork (.tip ([0x224eb532949211463a9cdb32abc710])) (.tip ([0x224eb532948bd1483b18db32a9c710])))
    (.tip ([0x224eb532748a51483accdaf2b18710])))) (.fork (.fork (.fork (.tip
    ([0x224eb534848a51463accdaf2a9c710])) (.tip ([0x224eb532f48a51483b18db32a9c710]))) (.tip
    ([0x224eb534648a51483a9cdb32abc710]))) (.fork (.tip ([0x224eb5329489d1463accdc82abc710])) (.tip
    ([0x224eb534848a51273accdc62abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x224eb534848a51273accdaf2b18710])) (.tip ([0x224eb5329489d1483accdc62abc710]))) (.tip
    ([0x224eb534648a51483accdaf2a9c710]))) (.fork (.fork (.tip ([0x224eb532748a51483accdc62abc710]))
    (.tip ([0x224eb5329489d1483b18db32abc710]))) (.tip ([0x224eb532f489d1483b18db32aa4710]))))
    (.fork (.fork (.fork (.tip ([0x224eb534848a512f3accdc62a9c710])) (.tip
    ([0x224eb5329489d1483b18db32abc710]))) (.tip ([0x224eb5348489d1293b18daf2acc710]))) (.fork (.tip
    ([0x224eb532748a51463b20daf2acc710])) (.tip ([0x224eb534848a51463accdaf2a9c710])))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x224eb534848a51273abcdb32b18710])) (.tip
    ([0x224eb532948bd1463b20db32a9c710]))) (.tip ([0x224eb534849191293accdaf2a9c710]))) (.fork
    (.fork (.tip ([0x224eb533348a51463b20daf2a9c710])) (.tip ([0x224eb5329489d1483b18db32abc710])))
    (.tip ([0x224eb532748a51333b18daf2b20710])))) (.fork (.fork (.fork (.tip
    ([0x224eb5329489d12f3accdc62b20710])) (.tip ([0x224eb532949211273b18db32abc710]))) (.tip
    ([0x224eb532949211463accdaf2a9c710]))) (.fork (.tip ([0x224eb532949211463a9cdb32abc710])) (.tip
    ([0x224eb532748a512f3accdc62b20710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x224eb534848a51333b18da72abc710])) (.tip ([0x224eb5329489d1483b18db32abc710]))) (.tip
    ([0x224eb532949191483abcdb32a9c710]))) (.fork (.fork (.tip ([0x224eb534848a51333b18daf2a9c710]))
    (.tip ([0x224eb5348489d1333b18daf2aa4710]))) (.tip ([0x224eb5346489d1483abcdb32aa4710]))))
    (.fork (.fork (.fork (.tip ([0x224eb532949211463abcdb32a9c710])) (.tip
    ([0x224eb534848bd1293accdc62a9c710]))) (.tip ([0x224eb532949191483accda72abc710]))) (.fork (.tip
    ([0x224eb532949211463accda72abc710])) (.tip ([0x224eb532748a51483abcdb32b18710])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x224eb532949191483accda72abc710])) (.tip
    ([0x224eb5333489d1463b20daf2aa4710]))) (.tip ([0x224eb532948cd1483b18da72abc710]))) (.fork
    (.fork (.tip ([0x224eb534848a51273b18db32abc710])) (.tip ([0x224eb532948bd1333b18dc82a9c710])))
    (.tip ([0x224eb5348489d1293accdaf2b18710])))) (.fork (.fork (.fork (.tip
    ([0x224eb532949211333b18daf2a9c710])) (.tip ([0x224eb534848bd1293b18db32a9c710]))) (.tip
    ([0x224eb532948cd1483b18da72abc710]))) (.fork (.tip ([0x224eb532949211463accda72abc710])) (.tip
    ([0x224eb5329489d1463b20db32abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x224eb534848a51463abcdb32a9c710])) (.tip ([0x224eb5348489d1463accda92abc710]))) (.tip
    ([0x224eb534848a51463accdaf2a9c710]))) (.fork (.fork (.tip ([0x224eb534848a51273accdc62abc710]))
    (.tip ([0x224eb5333489d1483b18da92abc710]))) (.tip ([0x224eb5346489d1483accdaf2aa4710]))))
    (.fork (.fork (.fork (.tip ([0x224eb532f48a51483accdc62a9c710])) (.tip
    ([0x224eb5329489d1483b18db32abc710]))) (.tip ([0x224eb5329489d1463accdaf2b20710]))) (.fork (.tip
    ([0x224eb534848a51463a9cdaf2acc710])) (.tip ([0x224eb534848cd1463aa4daf2a9c710]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x224eb534849191293accdaf2a9c710])) (.tip
    ([0x224eb532f48a51463accdc82a9c710]))) (.tip ([0x224eb534848cd1293b18daf2a9c710]))) (.fork
    (.fork (.tip ([0x224eb532948bd1463accdc82a9c710])) (.tip ([0x224eb532948bd1483b18db32a9c710])))
    (.tip ([0x224eb5329489d1483abcdb32b18710])))) (.fork (.fork (.fork (.tip
    ([0x224eb5329489d1483accdaf2b18710])) (.tip ([0x224eb5329489d1463b20db32abc710]))) (.tip
    ([0x224eb532949211463accdaf2a9c710]))) (.fork (.tip ([0x224eb532748a51483accdc62abc710])) (.tip
    ([0x224eb5329489d1463b20daf2acc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x224eb532949211273b18daf2acc710])) (.tip ([0x224eb5329489d1463b20db32abc710]))) (.tip
    ([0x224eb533348a51483b18daf2a9c710]))) (.fork (.fork (.tip ([0x224eb534848a51463abcdb32a9c710]))
    (.tip ([0x224eb5329489d1483accdc62abc710]))) (.tip ([0x224eb5348489d1463accdaf2aa4710]))))
    (.fork (.fork (.fork (.tip ([0x224eb532f48a51483b18db32a9c710])) (.tip
    ([0x224eb532f48a51463accdc82a9c710]))) (.tip ([0x224eb5348489d1293accdaf2b18710]))) (.fork (.tip
    ([0x224eb5348489d1293b18daf2acc710])) (.tip ([0x224eb5348489d1293b18daf2acc710])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x224eb534848a51333b18daf2a9c710])) (.tip
    ([0x224eb5329489d1463b20db32abc710]))) (.tip ([0x224eb534848a51463a9cdb32abc710]))) (.fork
    (.fork (.tip ([0x224eb534648a51483accdaf2a9c710])) (.tip ([0x224eb532f48a51483b18db32a9c710])))
    (.tip ([0x224eb5329489d12f3b18db32b20710])))) (.fork (.fork (.fork (.tip
    ([0x224eb533348a51463b20daf2a9c710])) (.tip ([0x224eb532948bd1463b20db32a9c710]))) (.tip
    ([0x224eb532949191483accda72abc710]))) (.fork (.tip ([0x224eb532748a51483accdc62abc710])) (.tip
    ([0x224eb5348489d1463accda92abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x224eb5329489d1483accdaf2b18710])) (.tip ([0x224eb5329489d1333b18dc82abc710]))) (.tip
    ([0x224eb532949191483accdaf2a9c710]))) (.fork (.fork (.tip ([0x224eb532949211463accda72abc710]))
    (.tip ([0x224eb532f489d1333b18dc82aa4710]))) (.tip ([0x224eb5329489d12f3b18db32b20710]))))
    (.fork (.fork (.fork (.tip ([0x224eb534848a512f3accdc62a9c710])) (.tip
    ([0x224eb5348489d1333b18da92abc710]))) (.tip ([0x224eb5329489d1483b18daf2acc710]))) (.fork (.tip
    ([0x224eb532948cd1483b18daf2a9c710])) (.tip ([0x224eb532949211463abcdb32a9c710]))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x464d212293ab4daf2acc70c])) (.tip ([0x294d212463accdaf2ab470c]))) (.fork (.tip
    ([0x2d4ca52483accdc62abc70c])) (.tip ([0x2d4ccd2483b18daf2aa470c])))) (.fork (.fork (.tip
    ([0x294cbd2463b20db32ab470c])) (.tip ([0x2d4ca52483accdc62abc70c]))) (.tip
    ([0x484ca52463accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x294cb52483accdaf2b1870c])) (.tip
    ([0x334ca52463b20daf2ab470c]))) (.tip ([0x2d4ca52463b20daf2acc70c]))) (.fork (.fork (.tip
    ([0x294d212463ab4db32abc70c])) (.tip ([0x2f4d212463accda92ab470c]))) (.tip
    ([0x464ca52483accdad2abc70c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4d192483accdaf2aa470c])) (.tip ([0x2d4ca52483accdc62abc70c]))) (.fork (.tip
    ([0x2d4ca52483accdc62abc70c])) (.tip ([0x2d4ca52333b18dc82abc70c])))) (.fork (.fork (.tip
    ([0x484ca522f3accdc62ab470c])) (.tip ([0x2d4ca52463accdc82abc70c]))) (.tip
    ([0x484ca522f3accdc62ab470c])))) (.fork (.fork (.fork (.tip ([0x484ca52333b18daf2ab470c])) (.tip
    ([0x294cbd2463b20db32ab470c]))) (.tip ([0x294d212463ab4db32abc70c]))) (.fork (.fork (.tip
    ([0x484ca522d3b18db32abc70c])) (.tip ([0x294cb52483b18db32abc70c]))) (.tip
    ([0x2d4d212293abcdb32b1870c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x464d212293accdaf2ab470c])) (.tip ([0x2d4ca522f3accdc62b2070c]))) (.fork (.tip
    ([0x2d4ca52463accdc82abc70c])) (.tip ([0x2d4d192483accda92abc70c])))) (.fork (.fork (.tip
    ([0x484ca522f3accdc62ab470c])) (.tip ([0x294d2122d3b18db32abc70c]))) (.tip
    ([0x484ca522f3b18db32ab470c])))) (.fork (.fork (.fork (.tip ([0x2d4d212293accdaf2b1870c])) (.tip
    ([0x2f4d212463aa4db32ab470c]))) (.tip ([0x334ca52483b18daf2ab470c]))) (.fork (.fork (.tip
    ([0x294d212333b18daf2ab470c])) (.tip ([0x2d4ca52483b18db32abc70c]))) (.tip
    ([0x2d4ca52463accdaf2b2070c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x294d2122d3b18daf2acc70c])) (.tip ([0x294cb52463abcdb32b2070c]))) (.tip
    ([0x294d212463ab4daf2acc70c]))) (.fork (.fork (.tip ([0x294cbd2463accdc82ab470c])) (.tip
    ([0x2f4ca52463b20db32ab470c]))) (.tip ([0x294d192483accdad2abc70c])))) (.fork (.fork (.fork
    (.tip ([0x2d4ccd2463b20daf2aa470c])) (.tip ([0x2d4ca52483b18db32abc70c]))) (.tip
    ([0x294d192483accdaf2ab470c]))) (.fork (.fork (.tip ([0x484ca522d3b18db32abc70c])) (.tip
    ([0x2f4ccd2483b18da92ab470c]))) (.tip ([0x2d4ca52483accdaf2b1870c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2d4d212293abcdb32b1870c])) (.tip ([0x2d4d212463accdaf2aa470c])))
    (.fork (.tip ([0x2d4d212463accda92abc70c])) (.tip ([0x2d4d192483aa4db32abc70c])))) (.fork (.fork
    (.tip ([0x294cbd2483b18db32ab470c])) (.tip ([0x294cb52483accdc62abc70c]))) (.tip
    ([0x2d4d192483accdaf2aa470c])))) (.fork (.fork (.fork (.tip ([0x2d4ca52463accdaf2b2070c])) (.tip
    ([0x484ca52463abcdb32ab470c]))) (.tip ([0x464ca52483accdaf2ab470c]))) (.fork (.fork (.tip
    ([0x294d212463accdaf2ab470c])) (.tip ([0x2d4d212293b18db32abc70c]))) (.tip
    ([0x2d4d212293accdaf2b1870c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x294d192483accdad2abc70c])) (.tip ([0x294cb52483abcdb32b1870c]))) (.tip
    ([0x2d4d212293b18daf2acc70c]))) (.fork (.fork (.tip ([0x294ccd2463b20dad2abc70c])) (.tip
    ([0x2d4ca52483b18db32abc70c]))) (.tip ([0x334ca52483b18dad2abc70c])))) (.fork (.fork (.fork
    (.tip ([0x2d4d212463accdaf2aa470c])) (.tip ([0x2d4ca52463b20db32abc70c]))) (.tip
    ([0x334ca52483b18daf2ab470c]))) (.fork (.fork (.tip ([0x294d212463accdad2abc70c])) (.tip
    ([0x2f4d192483accda92ab470c]))) (.tip ([0x294cb52483abcdb32b1870c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x464ca52483accdad2abc70c])) (.tip ([0x2d4d212463aa4daf2acc70c]))) (.fork
    (.tip ([0x484ca522d3accdc62abc70c])) (.tip ([0x2d4ca52483b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2d4cbd2483accdc62aa470c])) (.tip ([0x2d4ca52483b18db32abc70c]))) (.tip
    ([0x294d212463accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2d4ca52463accdaf2b2070c])) (.tip
    ([0x2f4ca52463accdc82ab470c]))) (.tip ([0x334ca52483b18dad2abc70c]))) (.fork (.fork (.tip
    ([0x464ca52483abcdb32ab470c])) (.tip ([0x2d4d212333b18da92abc70c]))) (.tip
    ([0x294cb52483b18daf2acc70c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x294d212463accdaf2ab470c])) (.tip ([0x2d4ca52483b18daf2acc70c]))) (.tip
    ([0x334ca52483b18daf2ab470c]))) (.fork (.fork (.tip ([0x464d212293ab4db32abc70c])) (.tip
    ([0x2f4ca52483b18db32ab470c]))) (.tip ([0x294d192483accdad2abc70c])))) (.fork (.fork (.fork
    (.tip ([0x294d212463abcdb32ab470c])) (.tip ([0x2d4d212463aa4db32abc70c]))) (.tip
    ([0x464ca52483abcdb32ab470c]))) (.fork (.fork (.tip ([0x294d2122d3accdc62abc70c])) (.tip
    ([0x2d4cbd2483b18db32aa470c]))) (.tip ([0x2d4d192483abcdb32aa470c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x484ca522d3abcdb32b1870c])) (.tip
    ([0x294cb52463accdaf2b2070c]))) (.fork (.tip ([0x294d212463accdad2abc70c])) (.tip
    ([0x2d4d212333b18daf2aa470c])))) (.fork (.fork (.tip ([0x294d2122f3b18db32ab470c])) (.tip
    ([0x2d4ca52463accdc82abc70c]))) (.tip ([0x294d192483accdaf2ab470c])))) (.fork (.fork (.fork
    (.tip ([0x2d4ca52483accdaf2b1870c])) (.tip ([0x484ca52463accdaf2ab470c]))) (.tip
    ([0x2d4d212463abcdb32aa470c]))) (.fork (.fork (.tip ([0x294d192483ab4db32abc70c])) (.tip
    ([0x294cbd2463accdc82ab470c]))) (.tip ([0x294d192483ab4db32abc70c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x294d192483abcdb32ab470c])) (.tip ([0x2d4d212293b18db32abc70c]))) (.tip
    ([0x294cbd2333b18dc82ab470c]))) (.fork (.fork (.tip ([0x294cbd2483accdc62ab470c])) (.tip
    ([0x2f4d212293b18db32ab470c]))) (.tip ([0x2f4ca52483accdc62ab470c])))) (.fork (.fork (.fork
    (.tip ([0x2d4ccd2483b18daf2aa470c])) (.tip ([0x2d4cbd2463accdc82aa470c]))) (.tip
    ([0x2d4d192483aa4daf2acc70c]))) (.fork (.fork (.tip ([0x484ca522d3accdc62abc70c])) (.tip
    ([0x2f4d192483aa4db32ab470c]))) (.tip ([0x484ca522d3abcdb32b1870c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x484ca52463accdaf2ab470c])) (.tip ([0x2d4cbd2483accdc62aa470c]))) (.fork
    (.tip ([0x294cb52483accdc62abc70c])) (.tip ([0x2d4ccd2483b18da92abc70c])))) (.fork (.fork (.tip
    ([0x294cbd2483accdc62ab470c])) (.tip ([0x2d4ca52483b18db32abc70c]))) (.tip
    ([0x484ca52463accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x484ca522d3accdaf2b1870c])) (.tip
    ([0x294cbd2463b20db32ab470c]))) (.tip ([0x2d4d2122f3b18db32aa470c]))) (.fork (.fork (.tip
    ([0x294ccd2483b18daf2ab470c])) (.tip ([0x2d4d212333b18da92abc70c]))) (.tip
    ([0x2d4d212293b18daf2acc70c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x294d2122d3accdaf2b1870c])) (.tip ([0x2d4d212293b18daf2acc70c]))) (.tip
    ([0x294cb52463b20daf2acc70c]))) (.fork (.fork (.tip ([0x2f4ca52463accdc82ab470c])) (.tip
    ([0x2f4d212293b18db32ab470c]))) (.tip ([0x294ccd2483b18dad2abc70c])))) (.fork (.fork (.fork
    (.tip ([0x2d4d2122f3b18db32aa470c])) (.tip ([0x2d4d212463aa4db32abc70c]))) (.tip
    ([0x294ccd2483b18daf2ab470c]))) (.fork (.fork (.tip ([0x484ca52463ab4db32abc70c])) (.tip
    ([0x2f4ca52483b18db32ab470c]))) (.tip ([0x2d4ca522f3b18db32b2070c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x484ca52463ab4daf2acc70c])) (.tip ([0x2d4ca522f3b18db32b2070c])))
    (.fork (.tip ([0x294cb52463accdc82abc70c])) (.tip ([0x2d4ca52483accdc62abc70c])))) (.fork (.fork
    (.tip ([0x294d2122f3accdc62ab470c])) (.tip ([0x294cb52333b18dc82abc70c]))) (.tip
    ([0x484ca522f3b18db32ab470c])))) (.fork (.fork (.fork (.tip ([0x2d4ca522f3accdc62b2070c])) (.tip
    ([0x294d212463abcdb32ab470c]))) (.tip ([0x484ca52463accdaf2ab470c]))) (.fork (.fork (.tip
    ([0x2d4d212333b18daf2aa470c])) (.tip ([0x2d4d212293b18db32abc70c]))) (.tip
    ([0x294cb52483accdaf2b1870c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x484ca52333b18dad2abc70c])) (.tip ([0x2d4ca52463abcdb32b2070c]))) (.tip
    ([0x294cb52483b18daf2acc70c]))) (.fork (.fork (.tip ([0x294d212463accdaf2ab470c])) (.tip
    ([0x2d4cbd2483b18db32aa470c]))) (.tip ([0x294d192483ab4db32abc70c])))) (.fork (.fork (.fork
    (.tip ([0x2d4ca52463accdaf2b2070c])) (.tip ([0x2f4ccd2463b20da92ab470c]))) (.tip
    ([0x294d192483abcdb32ab470c]))) (.fork (.fork (.tip ([0x484ca52463accdad2abc70c])) (.tip
    ([0x2f4d212333b18da92ab470c]))) (.tip ([0x2d4ca52463abcdb32b2070c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x294d212463accdaf2ab470c])) (.tip ([0x2d4d212293accdc62abc70c]))) (.fork
    (.tip ([0x484ca52463accdad2abc70c])) (.tip ([0x2d4ca52483b18db32abc70c])))) (.fork (.fork (.tip
    ([0x294d2122f3accdc62ab470c])) (.tip ([0x2d4ca52463b20db32abc70c]))) (.tip
    ([0x484ca52463accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2d4ca522f3accdc62b2070c])) (.tip
    ([0x2f4ca52463b20db32ab470c]))) (.tip ([0x334ca52463b20dad2abc70c]))) (.fork (.fork (.tip
    ([0x484ca52463abcdb32ab470c])) (.tip ([0x2d4ca52483b18db32abc70c]))) (.tip
    ([0x2d4ca52333b18daf2b2070c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x294cb52463abcdb32b2070c])) (.tip ([0x294cb52463b20db32abc70c]))) (.tip
    ([0x334d212463aa4daf2ab470c]))) (.fork (.fork (.tip ([0x294d2122d3b18db32abc70c])) (.tip
    ([0x2f4d212293accdc62ab470c]))) (.tip ([0x464ca52483accdad2abc70c])))) (.fork (.fork (.fork
    (.tip ([0x484ca52463abcdb32ab470c])) (.tip ([0x294cb52463b20db32abc70c]))) (.tip
    ([0x294d212463accdaf2ab470c]))) (.fork (.fork (.tip ([0x484ca522d3accdc62abc70c])) (.tip
    ([0x2d4ca52333b18daf2b2070c]))) (.tip ([0x2d4ca52483abcdb32b1870c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x464ca52483ab4daf2acc70c])) (.tip
    ([0x2d4ca52463accdaf2b2070c]))) (.fork (.tip ([0x2d4ca52483accdc62abc70c])) (.tip
    ([0x2d4ccd2483b18daf2aa470c])))) (.fork (.fork (.tip ([0x2d4cbd2463b20db32aa470c])) (.tip
    ([0x2d4d212463accda92abc70c]))) (.tip ([0x2d4ca52463accdaf2b2070c])))) (.fork (.fork (.fork
    (.tip ([0x2d4ca52483accdaf2b1870c])) (.tip ([0x294d212463accdaf2ab470c]))) (.tip
    ([0x294d212463abcdb32ab470c]))) (.fork (.fork (.tip ([0x484ca52463ab4db32abc70c])) (.tip
    ([0x2f4ca52463accdc82ab470c]))) (.tip ([0x2d4ca52483accdc62abc70c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x294d212333b18daf2ab470c])) (.tip ([0x2d4ca52463accdc82abc70c]))) (.fork (.tip
    ([0x2d4ca52483accdc62abc70c])) (.tip ([0x2d4cbd2333b18dc82aa470c])))) (.fork (.fork (.tip
    ([0x294d2122f3accdc62ab470c])) (.tip ([0x294cb52463accdc82abc70c]))) (.tip
    ([0x2d4ca522f3accdc62b2070c])))) (.fork (.fork (.fork (.tip ([0x294ccd2483b18daf2ab470c])) (.tip
    ([0x2d4cbd2463b20db32aa470c]))) (.tip ([0x2d4d212463aa4db32abc70c]))) (.fork (.fork (.tip
    ([0x294d2122d3accdc62abc70c])) (.tip ([0x2d4ca52483b18db32abc70c]))) (.tip
    ([0x294d2122d3abcdb32b1870c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x464ca52483accdaf2ab470c])) (.tip ([0x294cb522f3accdc62b2070c]))) (.fork (.tip
    ([0x294cb52483b18db32abc70c])) (.tip ([0x294cb52483b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2d4ca522f3accdc62b2070c])) (.tip ([0x484ca522d3b18db32abc70c]))) (.tip
    ([0x294cbd2483b18db32ab470c])))) (.fork (.fork (.fork (.tip ([0x484ca522d3accdaf2b1870c])) (.tip
    ([0x2f4ca52463b20db32ab470c]))) (.tip ([0x294d2122f3b18db32ab470c]))) (.fork (.fork (.tip
    ([0x2d4d212333b18daf2aa470c])) (.tip ([0x2d4d192483accda92abc70c]))) (.tip
    ([0x294cb52463accdaf2b2070c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x484ca522d3b18daf2acc70c])) (.tip ([0x2d4d212293b18daf2acc70c]))) (.tip
    ([0x2d4ca52463b20daf2acc70c]))) (.fork (.fork (.tip ([0x2d4cbd2463accdc82aa470c])) (.tip
    ([0x2d4ca52463b20db32abc70c]))) (.tip ([0x464ca52483accdad2abc70c])))) (.fork (.fork (.fork
    (.tip ([0x294d2122f3b18db32ab470c])) (.tip ([0x294cb52483b18db32abc70c]))) (.tip
    ([0x464ca52483accdaf2ab470c]))) (.fork (.fork (.tip ([0x294d212463ab4db32abc70c])) (.tip
    ([0x2f4ca52483b18db32ab470c]))) (.tip ([0x294cb52483accdaf2b1870c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x294d212463ab4daf2acc70c])) (.tip ([0x2d4d2122f3b18db32aa470c])))
    (.fork (.tip ([0x484ca52463accdad2abc70c])) (.tip ([0x2d4ca52483b18db32abc70c])))) (.fork (.fork
    (.tip ([0x2d4cbd2483b18db32aa470c])) (.tip ([0x2d4ca52333b18dc82abc70c]))) (.tip
    ([0x464ca52483accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x294cb522f3accdc62b2070c])) (.tip
    ([0x2d4ca52463abcdb32b2070c]))) (.tip ([0x294d212463accdaf2ab470c]))) (.fork (.fork (.tip
    ([0x294d212333b18daf2ab470c])) (.tip ([0x294d2122d3b18db32abc70c]))) (.tip
    ([0x2d4ca52483accdaf2b1870c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x294d212333b18dad2abc70c])) (.tip ([0x2d4ca52483abcdb32b1870c]))) (.tip
    ([0x2d4ca52483b18daf2acc70c]))) (.fork (.fork (.tip ([0x294ccd2463b20daf2ab470c])) (.tip
    ([0x294cbd2483b18db32ab470c]))) (.tip ([0x464ca52483ab4db32abc70c])))) (.fork (.fork (.fork
    (.tip ([0x484ca52463accdaf2ab470c])) (.tip ([0x2d4ca52463b20db32abc70c]))) (.tip
    ([0x464ca52483abcdb32ab470c]))) (.fork (.fork (.tip ([0x2d4d212463accda92abc70c])) (.tip
    ([0x2f4ca52483accdc62ab470c]))) (.tip ([0x2d4d212463abcdb32aa470c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x484ca52463accdad2abc70c])) (.tip ([0x2d4ca52483accdaf2b1870c]))) (.fork
    (.tip ([0x2d4ca52483accdc62abc70c])) (.tip ([0x2d4ca52483b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2f4ca52483accdc62ab470c])) (.tip ([0x2d4d212463aa4db32abc70c]))) (.tip
    ([0x2d4d212463accdaf2aa470c])))) (.fork (.fork (.fork (.tip ([0x2d4ca522f3accdc62b2070c])) (.tip
    ([0x294cbd2463accdc82ab470c]))) (.tip ([0x334d212463aa4dad2abc70c]))) (.fork (.fork (.tip
    ([0x294d212463abcdb32ab470c])) (.tip ([0x2d4ccd2483b18da92abc70c]))) (.tip
    ([0x2d4d212333b18daf2aa470c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x294d212463abcdb32ab470c])) (.tip ([0x294cb522f3b18db32b2070c]))) (.tip
    ([0x2d4ca52483b18daf2acc70c]))) (.fork (.fork (.tip ([0x464ca52483ab4db32abc70c])) (.tip
    ([0x2d4ca52483b18db32abc70c]))) (.tip ([0x2d4d192483accda92abc70c])))) (.fork (.fork (.fork
    (.tip ([0x2d4d212463abcdb32aa470c])) (.tip ([0x2d4ca52463b20db32abc70c]))) (.tip
    ([0x294d212463abcdb32ab470c]))) (.fork (.fork (.tip ([0x2d4d212293accdc62abc70c])) (.tip
    ([0x2d4d212333b18daf2aa470c]))) (.tip ([0x2d4ca52483abcdb32b1870c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x294d2122d3abcdb32b1870c])) (.tip
    ([0x2d4d192483accdaf2aa470c]))) (.fork (.tip ([0x294d212463accdad2abc70c])) (.tip
    ([0x2d4cbd2483b18db32aa470c])))) (.fork (.fork (.tip ([0x2d4d2122f3b18db32aa470c])) (.tip
    ([0x2d4ca52483accdc62abc70c]))) (.tip ([0x294d192483accdaf2ab470c])))) (.fork (.fork (.fork
    (.tip ([0x294cb52463accdaf2b2070c])) (.tip ([0x484ca52463abcdb32ab470c]))) (.tip
    ([0x464d212293accdaf2ab470c]))) (.fork (.fork (.tip ([0x294d192483accdaf2ab470c])) (.tip
    ([0x2d4d192483aa4db32abc70c]))) (.tip ([0x464ca52483ab4db32abc70c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x294d212463accdad2abc70c])) (.tip ([0x2d4ca52483b18db32abc70c]))) (.tip
    ([0x2d4cbd2333b18dc82aa470c]))) (.fork (.fork (.tip ([0x294d212463accdad2abc70c])) (.tip
    ([0x2f4ca52483b18db32ab470c]))) (.tip ([0x334d192483aa4dad2abc70c])))) (.fork (.fork (.fork
    (.tip ([0x294d212463accdaf2ab470c])) (.tip ([0x2d4ccd2463b20da92abc70c]))) (.tip
    ([0x334d192483aa4daf2ab470c]))) (.fork (.fork (.tip ([0x294cb52483accdc62abc70c])) (.tip
    ([0x2f4ca52483b18db32ab470c]))) (.tip ([0x2d4ca52483abcdb32b1870c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x464d212293accdad2abc70c])) (.tip ([0x2d4ca52483b18daf2acc70c]))) (.fork
    (.tip ([0x2d4ca52483accdc62abc70c])) (.tip ([0x2d4ccd2483b18da92abc70c])))) (.fork (.fork (.tip
    ([0x294cbd2483accdc62ab470c])) (.tip ([0x294cb52483b18db32abc70c]))) (.tip
    ([0x464ca52483accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2d4ca52483accdaf2b1870c])) (.tip
    ([0x2f4d212463accda92ab470c]))) (.tip ([0x334d212293b18dad2abc70c]))) (.fork (.fork (.tip
    ([0x464d212293abcdb32ab470c])) (.tip ([0x294d212333b18dad2abc70c]))) (.tip
    ([0x294d2122d3b18daf2acc70c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x484ca522d3accdaf2b1870c])) (.tip ([0x2d4ca52483b18daf2acc70c]))) (.tip
    ([0x334d212293b18daf2ab470c]))) (.fork (.fork (.tip ([0x2f4ca52463accdc82ab470c])) (.tip
    ([0x294d2122f3b18db32ab470c]))) (.tip ([0x294d192483accdad2abc70c])))) (.fork (.fork (.fork
    (.tip ([0x484ca522f3b18db32ab470c])) (.tip ([0x294d212463ab4db32abc70c]))) (.tip
    ([0x294d192483abcdb32ab470c]))) (.fork (.fork (.tip ([0x294cb52463b20db32abc70c])) (.tip
    ([0x294cbd2483b18db32ab470c]))) (.tip ([0x294cb522f3b18db32b2070c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x294d192483ab4daf2acc70c])) (.tip ([0x2d4ca522f3b18db32b2070c])))
    (.fork (.tip ([0x2d4ca52463accdc82abc70c])) (.tip ([0x294cb52483accdc62abc70c])))) (.fork (.fork
    (.tip ([0x2d4d2122f3accdc62aa470c])) (.tip ([0x2d4d212293b18db32abc70c]))) (.tip
    ([0x2d4ca522f3b18db32b2070c])))) (.fork (.fork (.fork (.tip ([0x294d2122d3accdaf2b1870c])) (.tip
    ([0x2d4d212463abcdb32aa470c]))) (.tip ([0x334d212293b18daf2ab470c]))) (.fork (.fork (.tip
    ([0x484ca52333b18daf2ab470c])) (.tip ([0x294cb52483b18db32abc70c]))) (.tip
    ([0x2d4d212463accdaf2aa470c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x294ccd2483b18dad2abc70c])) (.tip ([0x2d4ca52463abcdb32b2070c]))) (.tip
    ([0x2d4d212463aa4daf2acc70c]))) (.fork (.fork (.tip ([0x2f4ca52463b20db32ab470c])) (.tip
    ([0x2f4d212463aa4db32ab470c]))) (.tip ([0x2d4d192483aa4db32abc70c])))) (.fork (.fork (.fork
    (.tip ([0x294ccd2463b20daf2ab470c])) (.tip ([0x2d4d212293b18db32abc70c]))) (.tip
    ([0x2d4d192483abcdb32aa470c]))) (.fork (.fork (.tip ([0x294cb52463accdc82abc70c])) (.tip
    ([0x2f4ca52333b18dc82ab470c]))) (.tip ([0x2d4d212293accdaf2b1870c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x294d192483accdaf2ab470c])) (.tip ([0x294d2122d3accdc62abc70c]))) (.fork
    (.tip ([0x2d4ca52463accdc82abc70c])) (.tip ([0x2d4ca52333b18dc82abc70c])))) (.fork (.fork (.tip
    ([0x2d4d2122f3accdc62aa470c])) (.tip ([0x2d4d212463accda92abc70c]))) (.tip
    ([0x484ca52463accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x294d212333b18daf2ab470c])) (.tip
    ([0x2d4ca52463b20db32abc70c]))) (.tip ([0x484ca52463ab4db32abc70c]))) (.fork (.fork (.tip
    ([0x294d2122d3b18db32abc70c])) (.tip ([0x2d4d212333b18da92abc70c]))) (.tip
    ([0x294cb52333b18daf2b2070c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x294d2122d3accdaf2b1870c])) (.tip ([0x334d212463aa4daf2ab470c]))) (.tip
    ([0x334ca52463b20daf2ab470c]))) (.fork (.fork (.tip ([0x2d4d212293b18db32abc70c])) (.tip
    ([0x2f4ca52483accdc62ab470c]))) (.tip ([0x2d4ca52483accdc62abc70c])))) (.fork (.fork (.fork
    (.tip ([0x484ca52463abcdb32ab470c])) (.tip ([0x2d4d212293accdc62abc70c]))) (.tip
    ([0x2d4d212463accdaf2aa470c]))) (.fork (.fork (.tip ([0x294cb52483accdc62abc70c])) (.tip
    ([0x2d4ca52333b18daf2b2070c]))) (.tip ([0x2d4d212463accdaf2aa470c])))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2d4d212293b18daf2acc70c])) (.tip ([0x2d4d212463abcdb32aa470c]))) (.fork (.tip
    ([0x2d4d212333b18da92abc70c])) (.tip ([0x2d4d212463accdaf2aa470c])))) (.fork (.fork (.tip
    ([0x2d4ca52483abcdb32b1870c])) (.tip ([0x2d4ca52483accdc62abc70c]))) (.tip
    ([0x2d4ca52483accdaf2b1870c])))) (.fork (.fork (.fork (.tip ([0x2d4ca522f3accdc62b2070c])) (.tip
    ([0x2d4d212463abcdb32aa470c]))) (.tip ([0x2d4d192483aa4db32abc70c]))) (.fork (.fork (.tip
    ([0x2d4ca52463b20db32abc70c])) (.tip ([0x2d4ccd2483b18da92abc70c]))) (.tip
    ([0x2d4d212293accdaf2b1870c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4ca52483accdaf2b1870c])) (.tip ([0x2d4ca52463accdc82abc70c]))) (.fork (.tip
    ([0x2d4ca522f3b18db32b2070c])) (.tip ([0x2d4ca52483b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2d4d212463accdaf2aa470c])) (.tip ([0x2d4d212333b18daf2aa470c]))) (.tip
    ([0x2d4d212463accda92abc70c])))) (.fork (.fork (.fork (.tip ([0x2d4ca52463accdc82abc70c])) (.tip
    ([0x2d4ca52483accdaf2b1870c]))) (.tip ([0x2d4d192483abcdb32aa470c]))) (.fork (.fork (.tip
    ([0x2d4ca52333b18daf2b2070c])) (.tip ([0x2d4d192483accdaf2aa470c]))) (.tip
    ([0x2d4ca52333b18dc82abc70c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2d4d212293b18db32abc70c])) (.tip ([0x2d4ca52463b20db32abc70c]))) (.fork (.tip
    ([0x2d4d212293accdaf2b1870c])) (.tip ([0x2d4ca52483b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2d4d212293accdc62abc70c])) (.tip ([0x2d4ca52483b18db32abc70c]))) (.tip
    ([0x2d4d192483accdaf2aa470c])))) (.fork (.fork (.fork (.tip ([0x2d4ca52463accdaf2b2070c])) (.tip
    ([0x2d4ca52463b20db32abc70c]))) (.tip ([0x2d4d2122f3accdc62aa470c]))) (.fork (.fork (.tip
    ([0x2d4d212293abcdb32b1870c])) (.tip ([0x2d4ca52483b18db32abc70c]))) (.tip
    ([0x2d4d212463aa4db32abc70c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4ca52483b18db32abc70c])) (.tip ([0x2d4ca52483accdaf2b1870c]))) (.fork (.tip
    ([0x2d4ca52463b20db32abc70c])) (.tip ([0x2d4ca52483b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2d4ca52483b18daf2acc70c])) (.tip ([0x2d4d212293accdc62abc70c]))) (.tip
    ([0x2d4ca52463b20daf2acc70c])))) (.fork (.fork (.fork (.tip ([0x2d4ccd2463b20da92abc70c])) (.tip
    ([0x2d4ccd2483b18daf2aa470c]))) (.tip ([0x2d4ccd2463b20da92abc70c]))) (.fork (.fork (.tip
    ([0x2d4d192483accda92abc70c])) (.tip ([0x2d4d212463accdaf2aa470c]))) (.tip
    ([0x2d4ca52483accdc62abc70c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2d4ca52483accdc62abc70c])) (.tip ([0x2d4d212463abcdb32aa470c]))) (.fork (.tip
    ([0x2d4ca52483accdc62abc70c])) (.tip ([0x2d4ca52463abcdb32b2070c])))) (.fork (.fork (.tip
    ([0x2d4d212293b18db32abc70c])) (.tip ([0x2d4cbd2483accdc62aa470c]))) (.tip
    ([0x2d4ca52333b18daf2b2070c])))) (.fork (.fork (.fork (.tip ([0x2d4d212293abcdb32b1870c])) (.tip
    ([0x2d4ca52463b20db32abc70c]))) (.tip ([0x2d4ca52463accdaf2b2070c]))) (.fork (.fork (.tip
    ([0x2d4ca52483b18db32abc70c])) (.tip ([0x2d4d212293b18db32abc70c]))) (.tip
    ([0x2d4d192483abcdb32aa470c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4d192483aa4db32abc70c])) (.tip ([0x2d4d192483accda92abc70c]))) (.fork (.tip
    ([0x2d4ca52463b20daf2acc70c])) (.tip ([0x2d4cbd2483accdc62aa470c])))) (.fork (.fork (.tip
    ([0x2d4d212333b18daf2aa470c])) (.tip ([0x2d4d212463accdaf2aa470c]))) (.tip
    ([0x2d4d212463aa4daf2acc70c])))) (.fork (.fork (.fork (.tip ([0x2d4ca52463accdc82abc70c])) (.tip
    ([0x2d4ca52463abcdb32b2070c]))) (.tip ([0x2d4ca522f3b18db32b2070c]))) (.fork (.fork (.tip
    ([0x2d4ca52483accdc62abc70c])) (.tip ([0x2d4ca52463accdaf2b2070c]))) (.tip
    ([0x2d4d212463accda92abc70c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2d4d212293accdaf2b1870c])) (.tip ([0x2d4ca52463b20db32abc70c]))) (.fork (.tip
    ([0x2d4ca52463b20db32abc70c])) (.tip ([0x2d4ca52463accdc82abc70c])))) (.fork (.fork (.tip
    ([0x2d4ca52483b18db32abc70c])) (.tip ([0x2d4d2122f3accdc62aa470c]))) (.tip
    ([0x2d4ca52483b18db32abc70c])))) (.fork (.fork (.fork (.tip ([0x2d4ca52483accdaf2b1870c])) (.tip
    ([0x2d4d212463accdaf2aa470c]))) (.tip ([0x2d4ca52463accdc82abc70c]))) (.fork (.fork (.tip
    ([0x2d4d212463accda92abc70c])) (.tip ([0x2d4ca52463abcdb32b2070c]))) (.tip
    ([0x2d4d212293b18db32abc70c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4d192483aa4daf2acc70c])) (.tip ([0x2d4ca52483b18daf2acc70c]))) (.fork (.tip
    ([0x2d4d212293b18db32abc70c])) (.tip ([0x2d4ca52463accdc82abc70c])))) (.fork (.fork (.tip
    ([0x2d4ccd2483b18da92abc70c])) (.tip ([0x2d4d212293b18db32abc70c]))) (.tip
    ([0x2d4ca52463accdaf2b2070c])))) (.fork (.fork (.fork (.tip ([0x2d4ca52463b20db32abc70c])) (.tip
    ([0x2d4d212293b18daf2acc70c]))) (.tip ([0x2d4d212293accdc62abc70c]))) (.fork (.fork (.tip
    ([0x2d4ccd2463b20daf2aa470c])) (.tip ([0x2d4ca52463accdaf2b2070c]))) (.tip
    ([0x2d4d212333b18daf2aa470c])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2d4ca52463accdc82abc70c])) (.tip ([0x2d4ca52483abcdb32b1870c]))) (.fork (.tip
    ([0x2d4ca52483accdaf2b1870c])) (.tip ([0x2d4ca52333b18dc82abc70c])))) (.fork (.fork (.tip
    ([0x2d4ca52463b20daf2acc70c])) (.tip ([0x2d4ca52483b18db32abc70c]))) (.tip
    ([0x2d4d212293b18daf2acc70c])))) (.fork (.fork (.fork (.tip ([0x2d4ca52483b18db32abc70c])) (.tip
    ([0x2d4cbd2483b18db32aa470c]))) (.tip ([0x2d4d212333b18da92abc70c]))) (.fork (.fork (.tip
    ([0x2d4d212293b18db32abc70c])) (.tip ([0x2d4ca52483abcdb32b1870c]))) (.tip
    ([0x2d4d212463accdaf2aa470c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4ca52483accdc62abc70c])) (.tip ([0x2d4ca52333b18dc82abc70c]))) (.fork (.tip
    ([0x2d4ca522f3accdc62b2070c])) (.tip ([0x2d4cbd2463accdc82aa470c])))) (.fork (.fork (.tip
    ([0x2d4ca52483accdaf2b1870c])) (.tip ([0x2d4ca52483accdc62abc70c]))) (.tip
    ([0x2d4ca52483b18db32abc70c])))) (.fork (.fork (.fork (.tip ([0x2d4ca52483accdc62abc70c])) (.tip
    ([0x2d4d2122f3b18db32aa470c]))) (.tip ([0x2d4d192483accda92abc70c]))) (.fork (.fork (.tip
    ([0x2d4d212463abcdb32aa470c])) (.tip ([0x2d4cbd2483b18db32aa470c]))) (.tip
    ([0x2d4ccd2483b18da92abc70c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2d4d212463aa4daf2acc70c])) (.tip ([0x2d4ccd2483b18daf2aa470c]))) (.fork (.tip
    ([0x2d4ca52483b18db32abc70c])) (.tip ([0x2d4d212463accdaf2aa470c])))) (.fork (.fork (.tip
    ([0x2d4ca52483accdc62abc70c])) (.tip ([0x2d4ca52483b18daf2acc70c]))) (.tip
    ([0x2d4cbd2463b20db32aa470c])))) (.fork (.fork (.fork (.tip ([0x2d4d192483accda92abc70c])) (.tip
    ([0x2d4ca52483accdaf2b1870c]))) (.tip ([0x2d4ccd2483b18daf2aa470c]))) (.fork (.fork (.tip
    ([0x2d4ca52483b18db32abc70c])) (.tip ([0x2d4cbd2483b18db32aa470c]))) (.tip
    ([0x2d4cbd2463b20db32aa470c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4ca52463b20daf2acc70c])) (.tip ([0x2d4ca52463accdaf2b2070c]))) (.fork (.tip
    ([0x2d4ca52483accdc62abc70c])) (.tip ([0x2d4ca52483accdc62abc70c])))) (.fork (.fork (.tip
    ([0x2d4d212463aa4daf2acc70c])) (.tip ([0x2d4d212463accda92abc70c]))) (.tip
    ([0x2d4d212463accda92abc70c])))) (.fork (.fork (.fork (.tip ([0x2d4ca52483accdc62abc70c])) (.tip
    ([0x2d4ca52463accdaf2b2070c]))) (.tip ([0x2d4ca52463abcdb32b2070c]))) (.fork (.fork (.tip
    ([0x2d4d192483accdaf2aa470c])) (.tip ([0x2d4ca52333b18daf2b2070c]))) (.tip
    ([0x2d4ca52483b18daf2acc70c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2d4ca52483b18daf2acc70c])) (.tip ([0x2d4d212463aa4db32abc70c]))) (.fork (.tip
    ([0x2d4ca52483b18daf2acc70c])) (.tip ([0x2d4ca52483b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2d4d192483aa4daf2acc70c])) (.tip ([0x2d4d212463accda92abc70c]))) (.tip
    ([0x2d4ca52483abcdb32b1870c])))) (.fork (.fork (.fork (.tip ([0x2d4d212293b18daf2acc70c])) (.tip
    ([0x2d4ccd2463b20daf2aa470c]))) (.tip ([0x2d4d2122f3b18db32aa470c]))) (.fork (.fork (.tip
    ([0x2d4d212463aa4db32abc70c])) (.tip ([0x2d4cbd2463accdc82aa470c]))) (.tip
    ([0x2d4ca52483b18daf2acc70c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4ca52483accdc62abc70c])) (.tip ([0x2d4d212333b18da92abc70c]))) (.fork (.tip
    ([0x2d4ca52483accdaf2b1870c])) (.tip ([0x2d4d212463accdaf2aa470c])))) (.fork (.fork (.tip
    ([0x2d4ca52463accdc82abc70c])) (.tip ([0x2d4ca522f3b18db32b2070c]))) (.tip
    ([0x2d4d212463aa4daf2acc70c])))) (.fork (.fork (.fork (.tip ([0x2d4d192483aa4db32abc70c])) (.tip
    ([0x2d4d212333b18daf2aa470c]))) (.tip ([0x2d4ca522f3accdc62b2070c]))) (.fork (.fork (.tip
    ([0x2d4d212293b18daf2acc70c])) (.tip ([0x2d4ca52483b18db32abc70c]))) (.tip
    ([0x2d4d192483accdaf2aa470c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2d4ca522f3accdc62b2070c])) (.tip ([0x2d4ca52483b18db32abc70c]))) (.fork (.tip
    ([0x2d4ca52463b20db32abc70c])) (.tip ([0x2d4ca522f3b18db32b2070c])))) (.fork (.fork (.tip
    ([0x2d4ca52483accdc62abc70c])) (.tip ([0x2d4ca52463accdaf2b2070c]))) (.tip
    ([0x2d4d212463aa4db32abc70c])))) (.fork (.fork (.fork (.tip ([0x2d4d212463aa4db32abc70c])) (.tip
    ([0x2d4ca52463abcdb32b2070c]))) (.tip ([0x2d4ca52463accdc82abc70c]))) (.fork (.fork (.tip
    ([0x2d4ca52463accdaf2b2070c])) (.tip ([0x2d4ca522f3b18db32b2070c]))) (.tip
    ([0x2d4cbd2333b18dc82aa470c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d4d212293accdc62abc70c])) (.tip ([0x2d4ca52483abcdb32b1870c]))) (.fork (.tip
    ([0x2d4ca52463b20db32abc70c])) (.tip ([0x2d4ca52463accdaf2b2070c])))) (.fork (.fork (.tip
    ([0x2d4d212293accdaf2b1870c])) (.tip ([0x2d4ca52483b18db32abc70c]))) (.tip
    ([0x2d4ca52483accdaf2b1870c])))) (.fork (.fork (.fork (.tip ([0x2d4d192483aa4db32abc70c])) (.tip
    ([0x2d4d2122f3b18db32aa470c]))) (.tip ([0x2d4ca52463accdc82abc70c]))) (.fork (.fork (.tip
    ([0x2d4d212463aa4db32abc70c])) (.tip ([0x2d4ca52463abcdb32b2070c]))) (.tip
    ([0x2d4ca52483abcdb32b1870c]))))))))) i)

/-- The stage with 20 crossings scanned. -/
noncomputable def stage20 : Stage :=
  readStage 20 402 1 [34, 39, 32, 37, 0, 35, 30, 33, 9, 31, 24, 28, 23, 26, 17,
  25, 20, 22, 19, 3, 18, 5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1, 2, 7] [(1, 7), (2, 6), (7, 5), (4,
  8), (8, 0), (6, 10), (11, 3), (10, 12), (13, 5), (12, 14), (15, 3), (5, 17), (16, 14), (3, 19),
  (18, 14), (19, 21), (20, 22), (22, 14), (17, 25), (25, 23), (23, 27), (26, 14), (24, 28), (28, 0),
  (9, 31), (31, 29), (30, 32), (33, 29), (0, 34), (35, 29), (32, 36), (37, 29), (34, 38), (39, 27)]
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [] 0 128
  [0x20814c6c101025004102547020202e008204d8e040400801040a63a080800a0208148741010004005])) (.tip
  (readGen [0x263a6c704] 6 134
  [0xfc0a64808d95040803f00fc0a64808e8e040802901040a63a3818100a003f026ca823a38102000c00b,
  0x4040c24c0609d02fcd817e540bf08000be01040951c0808104020813a547030203e007e04e950404051,
  0x3f0274d824c3810205f403f02907020208100820521d]))) (.fork (.tip (readGen
  [0x243a6d3262a54708] 9 138
  [0x2081365410105c40410290a820206e808204e95040408700fc0a41c0808098020813a381010124005])) (.tip
  (readGen [0x98da43a74706] 7 135
  [0x40406901040a42a080808a01f814c74124363818200a803f0290d8e060402200fc0a43638181008400c,
  0xde02081485470302089807e04ea42a0c0820a01f81486c1261c0810186020813a90d830205f80820521d,
  0x1040951c0808314980bf480609d0304d818210003020208148741151c08102])))) (.fork (.fork (.tip
  (readGen [0x263a55224366c708] 6 134
  [0x485410101540410274d820202200820530e040404100fc0a6486c18100fc03f0290d823a38102000c00a,
  0x7e04d95040416200fc0a648080825201f813690a830205f007e0521b04040bd01040a41c08080f601f81, 0x0]))
  (.tip (readGen [0x243a6d3262a54708] 4 132
  [0xbe01f813654101052803f0274a82020a1007e04a8e04040f800fc0a64808080e601f814c7410101c8007,
  0x8205215040416901040a61c08082]))) (.tip (readGen [0x913263a6c706] 8 137
  [0x94020814c741010314041029870202060808204a8e040408500fc09d2a0808090020814c381010090006,
  0x980c14805f9b0304a818210001])))) (.fork (.fork (.fork (.tip (readGen [0x1b4890e9d4c98708] 7
  136 [0x2801f814838101030c04102547020203f807e04e8e040402300fc0a648080804401f814c901010084006,
  0x10409b2a08082])) (.tip (readGen [0x263a75224366c708] 6 134
  [0x7e05315040412901040a636080824401f813a6c1261c081023801f814c901010154004]))) (.tip (readGen
  [0x98e9d4890d86] 5 133
  [0x1f812a38101056403f029870202090007e04e9b040411b01040a41c080807002081363810100d8005]))) (.fork
  (.fork (.tip (readGen [0x263a54704] 2 130
  [0x7401f813a6c10101bc03f026c7020203680820521d040406201040a64808080c201f813654101004c006,
  0x1040a63608082])) (.tip (readGen [0x98e9d2a6c706] 5 133
  [0x9e01f81365410104a00410298a8202090807e05315040410000fc0a61c08080ea020814c541010190009,
  0x1f813a6c10105d803f0290e82020ba007e05215040416100fc0a61c08082]))) (.tip (readGen
  [0x90e9b2a54706] 11 141 [0xfc0a62a08081c201f814c541010240002]))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [0x1b4c992243a74708] 4 132
  [0xd20208148381010434041026ca820207e00820530e04040b801040a43a080806802081486c10100c8006,
  0xfc0951c08082])) (.tip (readGen [0x243a6d3262a54708] 6 134
  [0x1040a44c7418101f00410298e822a3810200a40410290e822a3810200a004102992022a38102008000d,
  0x7e0521d046ca8204089007e04e95040411101040a41c080821401f8136547030207f007e0531504040d9,
  0x410290a82020c400820530e0404175010409b2a0808298020812a6c7030208e00]))) (.fork (.tip
  (readGen [0x243a6d3262a54708] 12 142 [0x130182900c13605f9502fc2000244001])) (.tip
  (readGen [0x2636752242a54708] 9 138
  [0x410290702020c8807e04e95040418d010409d2a08082e2020813a6c101021c004])))) (.fork (.fork (.tip
  (readGen [0x1d48913262a6c708] 6 134
  [0x4c38101042003f026ca8202063008404d9504747020403c0082053240404051010809d365418100fc007,
  0x820531d0404175010409d2a080824401f81])) (.tip (readGen [0x6d3263a752242a5470a] 7 135
  [0x3654181044c03f025520e06040bf00fc0a6365418102bc0410290e95060407d00fc0953a38181008400b,
  0x1c08102fe020813a6c1242a08102de01f814c901010544041026ca820209a007e0530e040412c00fc09d,
  0xfc09d2a080830c020813a6c115]))) (.tip (readGen [0x1d48913262a6c708] 10 140
  [0x410298e820206900820530e04040d100fc09d2a080819e020814c3810100b4004])))) (.fork (.fork (.fork
  (.tip (readGen [0x1d4891326366c708] 4 132
  [0x6801f814c7410102a003f0274a820201d807e04e9b040403501040951c080802c020814c901010044007,
  0x7e0530e04040ee01040a63a08081])) (.tip (readGen [0x263a55224366c708] 11 140
  [0x1f814c3810104c403f02992023654102016c002]))) (.tip (readGen [0x263a54704] 9 138
  [0x26c7020209300820521b040411e00fc0a43a08081ac01f814c6c10102c4041029920236541020238005, 0x41])))
  (.fork (.fork (.tip (readGen [0x1d48913263654708] 4 132
  [0xca020814c741010550041026c70202079007e04d95040407200fc09d1c0808076020813a541010058006,
  0xfc0a64808082])) (.tip (readGen [0x243a753263654708] 9 138
  [0x299202020b8808204e9b040411e00fc09d1c080823a01f81486c101035803f029920236541020234006,
  0x1f81483810105ec03f]))) (.tip (readGen [0x54d9b4c98706] 3 131
  [0xc801f813638101051c03f026ca820207b807e04e8e04040f500fc0a43a08081e601f814c7410103c4006,
  0xfc09b1c08082])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x6c702] 1 129
  [0xc8020814c6c101026c041026ca8202035807e0531d040400e00fc0951c080801601f8148741010024006,
  0x1040a61c08081])) (.tip (readGen [0x6d3262a54e9d489070a] 7 135
  [0x40811300fc0a64808082120208136541241c081020a01f8136541261c0810190020813654101031c009,
  0x7e04e8e0404186010409b3a5418105fc03f026ca823a3810205b803f0274d95060411700fc09b2a08e8e, 0x0])))
  (.fork (.tip (readGen [0x6d3263a752242a5470a] 10 139
  [0x37c0410274a8e06040d14c060a402fcd8182540c1080008f00fc09d2a080811601f814c381010168005,
  0x1f813a54101])) (.tip (readGen [0x6d3264890e9d2a5470a] 7 135
  [0x820521b040418a00fc0a42a080830c020814c54101036c003])))) (.fork (.fork (.tip (readGen
  [0x1d48913262a6c708] 9 138
  [0x36060950304200034003f0274a8202067007e0531d040404d00fc0a61c0808092020814c381010098005,
  0x130182900bf])) (.tip (readGen [0x753263654706] 5 133
  [0x2a3810204680410274d820203c808204e8e040404200fc0953638181009c03f02992023638102000800a,
  0x3a5410105ac0410298e82020b3008204e8e040415b01040a43a080829601f814c90101052403f0298e82, 0x2081])))
  (.tip (readGen [0x54e9d4891326366c70a] 8 137
  [0x4c38101041c03e026ce9506040ca01040a648080815202101365411d1c08101180208136541010120007,
  0x820531d040417a010409d36080824802081])))) (.fork (.fork (.fork (.tip (readGen [0x1b4c98704]
  7 136 [0x4102747020205f807e04a8e040407d01040a43a080804201f8136541010010004])) (.tip
  (readGen [0x154c98e9d366c708] 6 134
  [0x7e04d95040412b01040a436080825201f813a6c1261c0810224020814c6c10102f4004]))) (.tip (readGen
  [0x90ea6366c706] 5 133
  [0xe601f814c54101057003f0274d820209000820530e040411b01040a64808080d4020814c74101019c006,
  0xfc0a62a08082]))) (.fork (.fork (.tip (readGen [0x75326366c706] 7 135
  [0x1780410274d820202b008204e9b2a0c0808c020814c9011d363818200a803f0274d824838102008c009,
  0xfc0a64808e9504080c800fc09b3a54181028403f0290a8202049007e0530e040406900fc09d2a38181])) (.tip
  (readGen [0x90ea63654706] 5 133
  [0xcc020813a6c101056403f0290702020ab008204d95040411000fc09b1c08081fa01f814c541010350008,
  0x3f0298702020b9807e05215040416d00fc0a43a08082]))) (.tip (readGen [0x1b4c98e9d4890708] 4 132
  [0xdc020814c9010103a403f029870202053007e04d8e04040a000fc0a61c080806a02081483810100d000a,
  0xfc0951c0808284020813a38101043403f02747020207c008204d9504040f6010409d3608081]))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [0x1d4c98d84] 2 130
  [0x3001f8148741010258041025470202037807e04e8e040402f010409b1c0808034020814c901010064007,
  0x820531d04040ea00fc09d3608081])) (.tip (readGen [0x263a54d9b4890708] 9 138
  [0x29070202093007e05324040412500fc09b1c080823c020813a6c101047403f0299202365410200b0005, 0x3f])))
  (.tip (readGen [0x98e82] 3 131
  [0x76020814c6c101043003f0274d820207580820521b040409a010409b1c080806601f8136381010070006,
  0xfc0951c08082]))) (.fork (.fork (.tip (readGen [0x98ea42a6c706] 10 139
  [0x7e04d95040413001040a64808080b4020814c381010164003])) (.tip (readGen
  [0x553263a75224366c70a] 5 133
  [0xb201f814c38101053803f0290d8202094008205315040412000fc0a648080808001f814c6c10100f8008,
  0x3f026ca82020b0807e04e9b040415c00fc0a61c08082]))) (.tip (readGen [0x264890e9b2a54708] 6 134
  [0x3f0298a82020c4007e04d9504040e200fc0a43608081b4020814c901010364004])))) (.fork (.fork (.fork
  (.tip (readGen [0x24366d3263a74708] 6 134
  [0x40410401040a4360930e04080be00fc0a61c08080aa01f81485410101040410290d823a3810200a0008,
  0x8204e9b040418000fc0a43a6c18105f403f02547020209980820521b])) (.tip (readGen
  [0x90ea63654706] 3 131
  [0x80020813a6c10104f403f02992020209c807e04d8e04040f300fc0a62a080815801f814c7410101c0008,
  0x410290d82020b180820530e0404153010409b2a08082]))) (.tip (readGen [0x992243a6c706] 5 133
  [0xe8020814874101048403f02547020206c008204d9504040bb01040a436080817401f814c9010102e4006,
  0xfc0a62a08082]))) (.fork (.fork (.tip (readGen [0x1d48913263654708] 7 136
  [0xfc09d1c0808190020813a6c10102bc03f026ca820203f008205324040405e0108095363818100a8006,
  0x7e0531d040416e])) (.tip (readGen [0x90e9d2a55326366c70a] 7 135
  [0xf20208148741261c08102de020813a6c10104d80410290a824c38102044c03f0290d824c54102030c007,
  0x20814c38101062803f0298a8e060418100fc0a42a08082]))) (.tip (readGen [0x90e9b4c98706] 5 133
  [0x2547020208800820520e0404103010409d1c080820201f814c9010103e40410298e8236541020008007,
  0x1040951c0808286020813638101046c03f]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x54d9b4c98706] 8 137 [0x820521d0404115010409d1c0808144020813638101017c003]))
  (.tip (readGen [0x6d3263a74706] 7 135
  [0x40230082052263a3820100a803f029920e060402301040a43a381810088041026ca823a38102001000f,
  0x1c0c08180900bf3a05f9b02fca817e100017e01f813a6c10101a403f02987020202b008204e950498702,
  0xfc09d3608a8e040816f00fc0a42a080826401f8136541241c081022e01f813a6ca8302082808205226,
  0x3f0290e9b0604181010409d360920e040817f]))) (.fork (.tip (readGen [0x1b4c98e9d2a54708] 9 138
  [0x3f0290e820206e807e04a8e04040cd00fc09b2a080816201f814854101021c004])) (.tip (readGen
  [0x264890e9d3654708] 6 134 [0x7e04d95040418800fc0a436080830a01f814c6c1010388003])))) (.fork
  (.fork (.tip (readGen [0x552243a75326366c70a] 7 135
  [0x483810201fc041027520e060405e00fc09b2a080809401f81487411b2a081008c01f814c38101011400c,
  0x6040c301040a6486c18102d4041027521b06040a1010409d2a08081240208148381010224041026ca82,
  0x410290d8e060411401040a648741810320041026d215])) (.tip (readGen [0x6d2243a753262a5470a] 7
  135 [0x3f807e052263a0c080fa01f01487411b2a08100bc01f814838101012803f02992022a38102008400b,
  0x1c0c08228020814c9011b2a081022601f813a3810104240410290a820206da602fd201826c0c12a06084,
  0x410299202365410205b80410274a82020a8808404d95]))) (.tip (readGen [0x1b4c992243a74708] 9 138
  [0x4102547020206e807e0521d04040cd010409b2a080816e01f8148541010130004])))) (.fork (.fork (.fork
  (.tip (readGen [0x1b4c98e9d4890708] 9 138
  [0x2066808204a8e040408801040951c080810e980bf480609b02fca817e1000058020813a541010098007,
  0xfc09b2a080824a020814c3810103380410290702])) (.tip (readGen [0x244c98e95366c708] 9 138
  [0x3f0298d8202097007e05324040412600fc0a61c080824a0208136541010338004]))) (.tip (readGen
  [0x243a6c704] 4 132
  [0x1f814c54101057c04102987020207c007e0531b04040a800fc0a63a080814c020814c90101018c005]))) (.fork
  (.fork (.tip (readGen [0x263a6c704] 6 134
  [0x29070202081008204e9b040406801040a43608080aa01f813a54101014403f026ca823a38102000c008,
  0x8205215040416201040a62a080825601f814c38101041003f])) (.tip (readGen [0x263654704] 4 132
  [0xca01f814c38101056803f0290e82020aa007e04e9b040413c010409b2a080821c01f813a3810100e8008,
  0x3f0274a82020b500820521d040416801040a63a08082]))) (.tip (readGen [0x1b4c98704] 2 130
  [0xe002081363810103a804102747020207380820521d04040e500fc0a61c080814601f814c741010068007,
  0x7e04a8e040413f010409b2a08081]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x264890e9b2a54708] 4 132
  [0xa602081487410101d00410290a8202039807e04a8e040406301040a43a08080a601f81486c101005c007,
  0x7e05315040416900fc0a63608081])) (.tip (readGen [0x54d9b4890e9d4c9870a] 8 137
  [0x26c702020b8007e04e8e040411801040a648080822a02081483810102d803f0299202365410200ac005, 0x3f])))
  (.tip (readGen [0x98d82] 1 129
  [0x6e01f813638101039003f02987020204d807e04e9b040409700fc0a43a080812a01f814c741010060006,
  0xfc0951c08082]))) (.fork (.fork (.tip (readGen [0x263a90d9b2a54708] 6 134
  [0x20814c5410104cc0410274d820206d00820521b040408200fc0a42a08080f6020812a381010154005])) (.tip
  (readGen [0x90ea63654706] 5 133
  [0x26ca82020a1807e04d8e04040fd00fc09d1c08081f401f814c5410103500410298e8236381020008009,
  0x410299202020b3807e0521d040416601040a61c08082b8020813a541010514041]))) (.tip (readGen
  [0x243a98d9b2a54708] 6 134 [0x7e05315040418501040a64808081b401f814c6c1010364003])))) (.fork
  (.fork (.fork (.tip (readGen [0x6d3263a74706] 5 133
  [0xfc09d3608080cc01f81365410100f40410290d820201c00820520e040403601040a63a38181009c008,
  0xfc0a61c080824201f013a6c7030208d007e04a8e0404075])) (.tip (readGen [0x263a752243654708] 8
  136 [0x46ca8204043008204da62a0c0810a020813690a8302042007e04d9d2a0c0810001f814c38101015c00d,
  0x9a807e04da61c0c0824801f812a6c70302060807e05226360c0816002081369070302051007e05324,
  0x410274d950604190010409d36080831801f813a6c1241c0810306900c12a05f82]))) (.tip (readGen
  [0x90ea6366c706] 5 133
  [0x274d820209000820521d04987020408d007e04a8e04040d400fc0a6480808174020814c6c10102e4006,
  0x1f814c5410105cc03f]))) (.fork (.fork (.tip (readGen [0x98e9b2a54706] 5 133
  [0xfc0a42a08080ee01f814c9010101d803f0298a820203a808204a8e040406400f80953a38181009c00b,
  0x20b5807e05315040414f01040951c080824201f813a54101043c0410290e820206c008204d950404079,
  0x410274d82])) (.tip (readGen [0x264890e9d2a6c708] 6 134
  [0x20814c38101062003f0290d82020bc007e05215040417500fc0a43a080825601f814c541010308005]))) (.tip
  (readGen [0x54d9b4890e9d4c9870a] 5 133
  [0x365410103e404102907020205d807e0521d046ca8204013807e04e8e040401e01040a648741810008008,
  0x3f026c702020b3807e04d8e040414b01040a64808081fa01f81])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x90e9b2a54706] 3 131
  [0x1f814c5410105000410298d8202056007e04a8e04040a400fc0a6480808028020814c741010034005])) (.tip
  (readGen [0x263a74d84] 4 132
  [0x20812a3810104f003f02987020208f807e04e9b040411901040a436080814001f81363810100d0005]))) (.fork
  (.tip (readGen [0x6ce9d48913262a5470a] 9 139
  [0x8204e8e04040d000fc09d2a080811c01f814c741010234003])) (.tip (readGen [0x90ea63654706] 9
  137 [0x80018d010409b4c541810378042026d21506040dd00fc0a44c6c181035803f029920236541020228006,
  0x12017e540c1040018e4c05fa40304d8182540c1])))) (.fork (.fork (.tip (readGen
  [0x6d3262a552243a7470a] 10 139
  [0x1f81365410105f003f02907020206f807e0521d1c0c081a201f813a541010164004])) (.tip (readGen
  [0x90ea63654706] 7 135
  [0x8a020814c74115363818200a80410254d8e06040220104095363818100840410290e8236381020010010,
  0x8204ea41c0c0820a01f814c6c101038c0410290e82365410201f4041029131d060405e00fc0a41c08080,
  0x7e04aa41c0c0830201f814c3810105e52017e540c1040016e00fc09d360808268980c14805f820008980,
  0x1f813a54101063c03f0290a82020c500]))) (.tip (readGen [0x263a6c704] 9 138
  [0x3f026ca8202093007e0532404040ce00fc0a61c080819a0208148541010160004])))) (.fork (.fork (.fork
  (.tip (readGen [0x1b4c98e9d4890708] 10 140
  [0x3f0274a8202068807e0530e04040cf01040951c080811e01f813a5410100b4004])) (.tip (readGen
  [0x263a752242a6c708] 8 136
  [0x2066007e053151c0c0818201f8148541261c081010801f813a541261c081010001f813654101015c008,
  0x410274d824c381020640041029920202096807c0531b2a0c08248020814898a83]))) (.tip (readGen
  [0x243a98d9b2a54708] 4 132
  [0x9401f81486c101034c03f0274d8202057007e04a8e04040a800fc0a648080802e01f814c741010058006,
  0xfc0a62a08082]))) (.fork (.fork (.tip (readGen [0x90e95366c706] 3 131
  [0x20814c6c101054c03f029870202079807e04d9504040a401040a63a08080dc020814c901010048005])) (.tip
  (readGen [0x98d9d2a54706] 7 135
  [0x2a081010601f013a6ca830203e807e04a8e040406900fc0a63a54181017803f0274a8236381020010008,
  0x8205215040418f01040a43a0808314980c13a05f9b02fca817e10002de020813a6c126]))) (.tip (readGen
  [0x90e9d4c98d86] 5 133
  [0xce020814c90101046c041026c7020207c807e04e8e04040ef01040a41c080817402081483810101a8006,
  0x1040951c08082]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x263a6c704] 4 132
  [0xc601f813a54101013804102992020201a808404e8e040401f00fc09b2a080803a01f813a6c101004400a,
  0xfc0a61c08081fe01f81483810103a40410290e820205c008204a8e040407401040a43a08080])) (.tip
  (readGen [0x243a98d84] 7 136
  [0x410290702020c0808204e8e040417f00fc0951c080822601f8136381010084004]))) (.tip (readGen
  [0x90ea6366c706] 3 131
  [0x58020814c6c10102900410274d820204f807e0530e040409d01040a6480808062020814c7410100c0009,
  0x1f814c54101054c041029870202085807e0521b04040b301040951c08081]))) (.fork (.fork (.tip
  (readGen [0x54702] 1 129
  [0x20814c6c10104dc03f026c70202035807e0531d040406000fc0a43a08080ba020813654101002c005])) (.tip
  (readGen [0x243a55326366c708] 6 134
  [0x7e0531d04040c600fc0a6360808178020813a987030203c007e053240404044010409d4c6c18100fc009,
  0x7e0530e0404185010409d2a08082ee01f81365410105d40410298702020ae80]))) (.tip (readGen
  [0x264890e9b2a54708] 9 138
  [0x3f02992020206f007e0531504040dd010409b2a08081ac0208148541010228004])))) (.fork (.fork (.fork
  (.tip (readGen [0x98e95366c706] 5 133
  [0xf201f81365410101900410274d8202021007e0521b040404000fc0a648080807c01f814c3810100f400a,
  0x10409d3608082b601f814c6c10104a0041026ca820208000820521d04040bb010409b1c08080])) (.tip
  (readGen [0x98e9d3654706] 5 133
  [0x1f813a6c10105980410290d82020ac807e0530e040412800fc09b2a08080ea01f81363810100f4005]))) (.tip
  (readGen [0x90e95366c706] 7 135
  [0xfc0a64808d9504080c34805f95030410002d403f026ca824c3810200840410290e824c381020010007,
  0x1f814c6c10105e403f0298e8202091807e04d8e04040e3]))) (.fork (.fork (.tip (readGen
  [0x1b3a753262a54708] 7 136
  [0x602081487410101fc03f02992020203f007e0531d040407d00fc09b2a08080bc01f813a381010118006,
  0x10409d2a08081])) (.tip (readGen [0x2636552243a74708] 11 140
  [0x10409d3608082620208136541241c08101c20208136541243a3818200b8003]))) (.tip (readGen
  [0x54d9b4c992243a7470a] 5 133
  [0x801f81486c1010558041026ca8202081807e0520e04040fd00fc0a61c080817602081487410100f4006,
  0x10409b1c08083])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x54d9b3a752244c9870a] 6 135
  [0x1f814c7410103f803f026c7020203c007e04e8e040403f010409b2a0808052020814c90101000c005])) (.tip
  (readGen [0x98e9b4890706] 7 135
  [0x4838101015803f0274a824838102011930182740bf3605f9502fc200008c03f02992023a38102008800d,
  0x2084807e053241c0c0818001f8136541241c081014202081485470302041808204e951c0c080fe02081,
  0x4c9011d3608102fe01f812a38101054404102992023654102045c03f026ca823a3810204500410274a82, 0x1f81])))
  (.fork (.tip (readGen [0x98e9b2a54706] 7 135
  [0x7e05324046ca8204057a602fd201826c0c12a060840004180820531d2a0c080fa020812a381010158007,
  0x20813a6c1262a08102de01f814854101054403f0290e820206d80])) (.tip (readGen [0x263674704] 9
  138 [0x8205215040419100fc09d36080819a01f813a5410102a8003])))) (.fork (.fork (.tip
  (readGen [0x153a75326366c708] 6 134
  [0x365410101440410290e820202200820530e040404300fc0a64808e9b040803f00fc09d3638181000c00a,
  0x3ec03f026ce9506040be010409b2a08e8e040807c00fc0a64808e8e0408078010409d2a08080d001f81,
  0x20814838101])) (.tip (readGen [0x6d3263a752242a5470a] 5 133
  [0x8a01f813a54101050c03f025470202080807e05324040407700fc0a62a08080ec01f81485410101d4008,
  0x410298702020b0807e04d95040414e00fc09d3608082]))) (.tip (readGen [0x992243a6c706] 7 135
  [0x304200030c0410299202365410202d40410290e820202b007e05215040404a00fc0a648381810084007,
  0x2081486c1261c0810302020812a38101036d3017e900c13606095])))) (.fork (.fork (.fork (.tip
  (readGen [0x90e9b4c98706] 8 137
  [0x2062807e04e8e04040c101040951c0808102980bf480609b02fca817e100005601f813a381010090005,
  0x3f0298702])) (.tip (readGen [0x913263a6c706] 7 135
  [0x7e05315040412c010409b2a080824601f814c907030205f807e05324040405600fc0a63a381810084006,
  0x8204e9b0498702040bf80]))) (.tip (readGen [0x15366d3263a74708] 9 138
  [0x41029070202092807e0521d04040b7010409b1c080816201f813a6c10102a8004]))) (.fork (.fork (.tip
  (readGen [0x992243a54706] 3 131
  [0x20814c6c101058c03f0290e820209d807e0521b040413900fc09b2a080802801f8136381010048005])) (.tip
  (readGen [0x98ea42a6c706] 7 135
  [0x1c08100fe021014854101015803f0274a82020250082053242a0ce8e040802a00fc0a42a38181008c00c,
  0x2096007e04d95040412a00fc0a4365418102840410274d8202049008204aa41c0c08106020813a54124,
  0xfc0a41c08082a201f814c3810104c80410299202]))) (.tip (readGen [0x992243a54706] 7 135
  [0x7e0532404040e300fc09b2a08081b602081486c1010224003]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x264890e95366c708] 4 132
  [0xaa020814c3810103f004102907020207a008204d95040406301040a43a080807801f8148741010074007,
  0x7e0531b040417200fc0a43608082])) (.tip (readGen [0x263654704] 7 136
  [0x20813a5410105bc0410290e8202089807e04e8e0404105010409b2a08080fa0208136381010010005]))) (.tip
  (readGen [0x242a75326366c708] 8 136
  [0x2a081016c01f814874a830205480820530e040409300fc09d360920e040808600fc09d3654181012c00a,
  0x490702040b8007e04e9b040412d00fc09d360921504080cc010409d36093242a0c1019402081486c11d,
  0x7e053240474a82040bd007e04e95]))) (.fork (.fork (.tip (readGen [0x243a753262a6c708] 6 134
  [0x7e0521504040c200fc09d483818101f003f0290e8202028807e04d95040404400fc0a42a38181008000a,
  0x3f0299202020ba808204e95040416201040a41c080828801f814c38101042803f026ca820206480])) (.tip
  (readGen [0x55326366c706] 3 131
  [0xbc01f813a6c101055c03f0290e82020a9807e0530e040414700fc0a62a080814e01f814c7410100e4007,
  0x7e0530e040416400fc09b2a08082]))) (.tip (readGen [0x90ea62a6c706] 11 141
  [0x1f814c38101038403f029870202048007e04e95040405b01040a63a3818100b8004])))) (.fork (.fork (.fork
  (.tip (readGen [0x98da43a74706] 5 133
  [0x10409d4838181046803f0290d8202081807e0530e04040ba01040a43a08080cc01f813a6c10100e0008,
  0x20812a3810105b40410290a82020ab007e0520e040411b])) (.tip (readGen [0x242a6d3263a74708] 8
  136 [0x4040807e04e9504987020402580820521d2a0c0808e020814854e8e080402b00fc0a42a381810090013,
  0x69070204046007e053241c0c0810c020814c541241c081010a01f812a9070302042008204e950490702,
  0x33003f0290aa61c100819401f813a90a8302062007c0521b2a0c08144020813a6c101024c0410298e95,
  0x2a0c0830601f013a6c1242a081030401f8136541241c081026a020814c3810104b403f0290a824c38102,
  0x8404e9b0490702040c8008404e9b]))) (.tip (readGen [0x992243a74d86] 3 131
  [0x1f812a38101058c0410290e820208600820521b040410b01040a61c08081660208136381010040005]))) (.fork
  (.fork (.tip (readGen [0x6ce9d48913262a5470a] 5 133
  [0x4c90101043c0410274a820203b007e04e8e040405000f80a64808a8e040802700f809b2a381810008007,
  0x7e04d95040414901040a63a080828601f81])) (.tip (readGen [0x553264890e9d366c70a] 5 133
  [0x20814c381010610041026ca82020ba00820521b040417300fc0a43a080825001f814c6c10102ec005]))) (.tip
  (readGen [0x54d9b3a752244c9870a] 5 133
  [0x1040a63a08081fa020813a3810100f803f02992023654102009d201826c0bf2a05f8e02fc2000008005,
  0x7e04d8e0404149])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x913263a6c706] 3
  131 [0xdc01f814c9010100cc0410274d8202018008205324040401c00fc09d1c080803601f812a381010034008,
  0x4102987020207400820531b040409f010409b2a08080])) (.tip (readGen [0x6d3262a552243a7470a] 7
  135 [0x1280410290e824c381020118041026ca820202280820531d0490a8e060802a01040a42a38181008800e,
  0x48541261c081018601f813a90a830205f807e053241c0c080fe020814c741241c08100fc01f814c38101,
  0x10409b2a0920e040816e00fc09d2a08082640210136541241c081022601f01487411b2a081020a02081,
  0x820520e0404186]))) (.fork (.tip (readGen [0x6d2243a753262a5470a] 10 139
  [0x10409b2a0808312020814c90101022c002])) (.tip (readGen [0x263690e9d2a54708] 8 136
  [0x20814854101063130182900bf3605f9502fc200062c0410290d824c541020370003])))) (.fork (.fork (.tip
  (readGen [0x243a753262a6c708] 8 136
  [0x290d9506040b600fc0a64838181020130182900bf3605f9502fc200012c0410290e824c38102011c00a,
  0x40c1807e05324046ca82040bd007e04e95040412d00fc09d485418103300410290a824c381020310042,
  0x410290702020c3807e04d950498702])) (.tip (readGen [0x90ea63654706] 5 133
  [0x299202020a580820531d0404149010409d2a080828a01f812a38101046c0410298e823638102000800a,
  0x2081486c10106100410298702020b9808205215040416d01040a61c08082b8020813a6c101053803f]))) (.tip
  (readGen [0x913263a6c706] 9 139
  [0x410274a8202068007e0531d04040cb00fc0951c080811c020814c3810100b0004])))) (.fork (.fork (.fork
  (.tip (readGen [0x1b3a752244c98708] 8 138
  [0x7e04e8e04040ca01040951c0808118020814c7410100ac003])) (.tip (readGen [0x263a55224366c708]
  8 136 [0x4c38102060c03f026ca8202096808204da42a0c0819802081486c1261c081014401f814c90101015c005,
  0x3f0274d82]))) (.tip (readGen [0x98d953a74706] 10 139
  [0x1040a43a08082f8020813a6c101049c03f026ca8248381020344003]))) (.fork (.fork (.tip (readGen
  [0x243a75326366c708] 6 134
  [0xfc0a42a080819201f81487410101a003f0274d820202a807e05215040404401040a436381810080007,
  0x3f0298702020c00082053150404178])) (.tip (readGen [0x98d9d2a54706] 5 133
  [0xfc09d2a08082cc01f813a6c101053c03f0290a82020a2808204a9d1c0c08234020812a381010198008,
  0x1f814c3810105d803f0290e82020b6807e05315040416b]))) (.tip (readGen [0x98d82] 3 131
  [0x1602081363810103dc03f027470202076807e0531d04040eb00fc0a61c080814e01f8148741010274008,
  0x410254702020b2008204e9b040410c01040a43a08082]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x6ce9d4c98706] 3 131
  [0xe201f81363810103ac03f0290e8202073008204a8e040407100fc09d1c080803801f814c90101006c007,
  0x7e0531d04040f700fc09b2a08081])) (.tip (readGen [0x98d82] 6 135
  [0x410274702020be807e0521d040411c00fc0951c080822401f81363810100a0004]))) (.tip (readGen
  [0x263a90d84] 4 132
  [0x1f812a3810104f803f0274d8202076007e04d8e04040e900fc0a648080814001f81483810100dc005]))) (.fork
  (.fork (.tip (readGen [0x263a752242a6c708] 11 140
  [0x8204e95049870204070a602fd201826c0bf2a05f840002d80820531d2a3820100b8003])) (.tip (readGen
  [0x55326366c706] 5 133
  [0xe601f814c38101059803f0290e82020ae007e0531d040415b010409d36080825001f814c741010108007,
  0x8204e95040417600fc0a43a08082]))) (.tip (readGen [0x90e9d4c98d9b2a5470a] 7 135
  [0x7e05315040418a01040a43608081b601f8148541010224003])))) (.fork (.fork (.fork (.tip
  (readGen [0x98d953a74706] 5 133
  [0xfc09d2a38181046804102907020207d007e04e950404066010409b2a080809e020813a6c10100f4008,
  0x20813a3810105980410298702020ad807e0521d0404156])) (.tip (readGen [0x98e9d3654706] 3 131
  [0xae020813654101050403f0290d820209e807e0531b040413b00fc09b1c08081ea01f814c5410102b4008,
  0x3f0274d82020b2007e0521d040416301040a61c08082]))) (.tip (readGen [0x243a75326366c708] 6 134
  [0xfc0a64838181047003f02547020206d00820521504040c901040a4360808184020813a6c1010154007,
  0x820521d0498702040be807e053150404178]))) (.fork (.fork (.tip (readGen [0x913263a54706] 7
  135 [0x1c080824601f814c74d830208980820531d04040e3480609502fc10002bc03f02992023654102020c006,
  0x820531b040413400fc09b])) (.tip (readGen [0x243a55326366c708] 9 138
  [0xfc0a64808082f601f814c3810105c40410274d8202097007c04da62a0c081960208136541010134006,
  0x820530e040418e]))) (.tip (readGen [0x263654e9d4890708] 6 134
  [0xfc09b2a080821001f813a6c7030207f00820532404040fb00fc0a61c080818c020814838101010c00c,
  0xfc021013a38101057403f0274702020a6007e04e951c0c0823801f813a6c101045803f0290e8e0604112,
  0x7e04e8e0404185010409d2a08082]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x244c98e84] 2 130
  [0x20814c6c101026404102992020204c008204a8e0404061010409d3608080320208136381010028005])) (.tip
  (readGen [0x263654e9d4890708] 9 138
  [0x1f813a3810106340410274702020b8808204e9b040412501040a41c080815401f8136541010124005]))) (.fork
  (.tip (readGen [0x263a6d2242a54708] 9 138
  [0x1f813654101047803f0274a8202045007e05324040408800fc0a648080810e01f8148381010160005])) (.tip
  (readGen [0x243a6d3262a54708] 8 136
  [0x10409b2a080831801f013690a83020c5808205324040418701040a636541810354004])))) (.fork (.fork (.tip
  (readGen [0x753262a6c706] 8 137
  [0x9801f81365410102a403f0290e8202025808205324040404801040a61c080808e0208148381010094006,
  0xfc09d2a08081])) (.tip (readGen [0x75326366d2242a5470a] 7 135
  [0x2240410274d824854102020c03f0274d95060407f01040a43a5418101780410274d822a38102008c00a,
  0x7e053240474a82040b7007e04e9b040415100fc09d2a08d8e040811401040a41c080812401f813a54101,
  0x410299202020c780]))) (.tip (readGen [0x54e9d4891326366c70a] 7 135
  [0x31c042026ce9506040c001040a63a6c18102d403e026ca823a3810201f804102992023654102011800a,
  0x60416e010409d36080824601f813a6c1261c081022e900bf360609503047017e100019001f814c38101,
  0x20814c7410105e403f0298e8e])))) (.fork (.fork (.fork (.tip (readGen [0x6d3262a54e9d489070a]
  10 139 [0x1b02f8a817c08001a2020813a38101022d3017e900c13605f9502fc20000b4003])) (.tip
  (readGen [0x98e95366c706] 10 139
  [0xfc0a4360808260020814c38101049c04102992023654102033c003]))) (.tip (readGen
  [0x913263a6c706] 5 133
  [0x29870202080807e04e9b040406701040a64808080c8020813a541010140041026ca823a381020008007,
  0xfc0a62a08082c2020814c6c1010480041]))) (.fork (.fork (.tip (readGen [0x263674704] 6 134
  [0x2fc18005f403f0254702020b6008204e9b04987020405f007e04e950404043010809d363818100a0007,
  0x820521d040418001040a41c08082fc980c13a05f1b])) (.tip (readGen [0x263654704] 6 134
  [0x480609b02fca817e1000224020814c7411b2a08100f801f813a38101010c0410298e823638102000c006,
  0x7e04e95040416c00fc0a43a08082ba980c1]))) (.tip (readGen [0x1b4890e9d4c98708] 4 132
  [0xd8020813a3810103a403f02907020205c008204a8e040407300fc0a41c08080c601f814874101007c008,
  0x3f029920202086808204d9504040f4010409b1c08081]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x752244c98d9b2a5470a] 5 133
  [0x298a82020a280820531d04040d4010409d3608080ec01f812a38101019c03f0274a8236381020008007,
  0xfc0a64808082d601f813a54101052403f])) (.tip (readGen [0x54d9b4c98e9d489070a] 7 135
  [0x1040a44c38181028404102992023654102008c03f026ca823a38102008803f026ca823a38102008400c,
  0x1c081022801f813a6c70302089807e04e9b04040c700fc09b2a0930e04080c000fc09b2a0920e04080bf,
  0x2081363810104d003f029870202091a402fca8182080022e020814c9011d]))) (.tip (readGen
  [0x90e9d4c98d86] 3 131
  [0x72020814c90101042c0410290e8202075807e04d8e04040e600fc09d36080813402081483810100c4006,
  0xfc0951c08082]))) (.fork (.fork (.tip (readGen [0x263a6c704] 8 136
  [0x4b40410299202365410204913017e6c0c104000cc01040a6483818103040410274a824c38102011c006,
  0x1f813a6c1261c081030401f814854101])) (.tip (readGen [0x2636552243a74708] 6 134
  [0x10409b2a080821401f81486c7030207f00820530e04040c901040a43a080808601f813a6c1010104009,
  0xfc0a41c080830a01f81485410106000410290702020ae807e0520e040414c]))) (.tip (readGen
  [0x992243a54706] 10 139 [0xfc0a4360808312020814c9011b2a08101c0020814c6c101035c003])))) (.fork
  (.fork (.fork (.tip (readGen [0x1b4c98e9d4890708] 6 134
  [0x40410400fc0a44c3818102f803f0298e8e060402900fc0a43a3818100a003f02992023a38102008000b,
  0x483810205f4041029870202091007c04e9b1c0c082380208136541010458041025470202088807e0520e,
  0x20813a6c10105f80410274d82])) (.tip (readGen [0x263a74aa4366c708] 8 136
  [0x16020814c6c1242a081024801f81486c1262a081019802081486c1261c0810108020814854101015c005,
  0x20813a6c1261c08103]))) (.tip (readGen [0x264890e95366c708] 9 138
  [0x290d82020bd807e0521d040412600fc09b1c08081ac01f814c9011b2a081019601f814c3810102dc005, 0x3f])))
  (.fork (.fork (.tip (readGen [0x244c98e9b2a54708] 6 134
  [0x1f814c54101054004102547020209100820531d04040d901040a648080810402081365410101e8005])) (.tip
  (readGen [0x1d2a55326366c708] 6 134
  [0x40416c010409d36080825601f813a541261c0810224020813a6c1262a081017c020814c5410101a0008,
  0x82053151c0c082fa02081487410105e00410290a82020bb807e0530e]))) (.tip (readGen
  [0x54d9b4c98e9d489070a] 5 133
  [0xfc09d3608081f401f814c3810100f804102907020201e807e05324040401e01040a63a381810008009,
  0xfc09b1c08082b201f813638101053803f026ca8202080807e04e8e04040fd])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0x263a6c704] 2 130
  [0xda020813a6c10100bc03f02747020200d008204a8e040401301040a43a080801e020814c901010028008,
  0x4102987020207380820531b040409e010409b2a08080])) (.tip (readGen [0x6d3262a54706] 5 133
  [0x290e8202088007e0531d040410f00fc09d2a08080ea020813a38101013c03f0298e822a38102009c008,
  0x7e04d95040416600fc09d2a080829e020814874101050c03f]))) (.fork (.tip (readGen
  [0x244c98e9b2a54708] 10 140 [0x820531d04040e000fc0951c080819e020814c54101023c003])) (.tip
  (readGen [0x90ea63654706] 10 139
  [0x1040a648080831201f013698a8302070007e04d9504040df00fc0a43608081ae01f813654101022c005])))) (.fork
  (.fork (.tip (readGen [0x753262a6c706] 5 133
  [0xfc0a43a08080a401f814c90101014003f029870202027807e04d950404042010409d2a38181009c00a,
  0x7e04d95040415b010409d2a0808242020813a38101043c03f0274a8202080008204e950404064])) (.tip
  (readGen [0x263a752243654708] 6 134
  [0x290a8202099807e0530e040412900fc09d3608a8e040811c00fc0a64808080f601f814c6c10101e8007,
  0x10409d36080830a0208136541010540041]))) (.tip (readGen [0x913263a6c706] 10 139
  [0x1f813a541261c08101a2980bf480609b02fca817e100019e020814c541010168003])))) (.fork (.fork (.fork
  (.tip (readGen [0x6d3262a54e9d489070a] 12 143 [0x20813a381010244001])) (.tip
  (readGen [0x553263a75224366c70a] 10 139
  [0x20814c9010104c0041029870202097807c04da62a0c0819e0208136541010168004]))) (.tip (readGen
  [0x98e9d4890d9b2a5470a] 5 133
  [0x1f814c541010538041025470202090007e04e9b04040d400fc0a63608080ec020814c901010150005]))) (.fork
  (.fork (.tip (readGen [0x244c98e95366c708] 4 132
  [0xec01f813a3810103c803f026ca8202053007e05324040403c010409d360808076020814c901010074007,
  0x820531b040415800fc0a61c08081])) (.tip (readGen [0x90ea63654706] 8 137
  [0x4c6c101035403e0298e823654102023003f026ca820204080820521d040405f0108095363818100ac009,
  0x1f814c3810105e80410299202020b8007e04e9b040413500fc09d1c080820e01f81]))) (.tip (readGen
  [0x98d9d4890706] 5 133
  [0x2020813a5410103e803f029920202077807e0530e040406701040a41c08080cc020813a6c10100d8009,
  0xfc0951c080828a01f813a38101046c0410290e8e060411a010409d3608082]))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [0x263a54d9b4890708] 6 134
  [0x483810202f803f02907020205e808204d8e040407b00fc0a6483818100fc03f026ca823a381020080009,
  0x8205324040411600fc09b2a080820401f814c9011d1c08101fc01f813a6c10103ec03f026ca82])) (.tip
  (readGen [0x98ea43654706] 10 139
  [0x7e04e9b040418901040a41c0808260020814c9010104bc03f02992023654102023c004]))) (.tip (readGen
  [0x98e9d366c706] 3 131
  [0x66020812a3810102b40410274d820205380820531b04040a500fc0a436080813e020814c6c10100cc008,
  0x3f0298a82020ab80820530e040410c01040a43a08081]))) (.fork (.fork (.tip (readGen
  [0x753263654706] 8 137
  [0x290e82020b8007e04e9b04040b0010409d1c080815201f814c9011b2a0810118020814c74101017c005, 0x41]))
  (.tip (readGen [0x262a6c704] 4 132
  [0x20813a5410105800410290e82020af808204d95040415a00fc0a61c080821c01f814c741010138005]))) (.tip
  (readGen [0x90e9b2a54706] 10 139
  [0x4c060a402fcd8182540c108000e001040a62a08081be020814c54101022c003])))) (.fork (.fork (.fork (.tip
  (readGen [0x244c98e95366c708] 6 134
  [0x363818101e120182740bf3605f9502fc20000fc03f026ca823a3810200a404102992023a38102000c009,
  0x1c080822c020813a6c10103180410299202365410202f80410298e820205e008204d8e040407a00fc09d, 0xfc0a6]))
  (.tip (readGen [0x98ea43654706] 5 133
  [0xce020814c901010564041026ca820203b808205215040405401040a41c080808001f8136381010078006,
  0xfc09d3608082]))) (.tip (readGen [0x263a6c704] 7 136
  [0x8001f814c3810102fc041026ca8202050808204a8e040408300fc09d2a080808c020814838101008c007,
  0x820521d04040c300fc0a64808081]))) (.fork (.fork (.tip (readGen [0x6ce9d48913262a5470a] 8
  137 [0x2603052017e6c0c12a0608400046008204e95040408501040a63a080810201f813a381010120004])) (.tip
  (readGen [0x98d9d4890706] 7 135
  [0x203480820531d363820100a803f02992023a6c102008c0410274d8e060402200fc09d3638181008400b,
  0x7e052151c0c082de020813a54101031c0410274d824c38102030003f0274d82483810202fc03f0290702,
  0x410254702020c7a602fce81826c0c12a05f84000bf80]))) (.tip (readGen [0x243a54d9b4c98708] 7 136
  [0x2992020208a007e0530e04040b501080a63a08d95040802a010409b2a080804401f8148741010010007,
  0x10409b1c08082dc020813a38101045c041]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0x90e82] 1 129
  [0x20814c6c101025404102547020202e808204d8e040400901040a648080800e020814c741010018005])) (.tip
  (readGen [0x1b4c98e9d4890708] 6 134
  [0x20820082053240404102010409b2a08e8e04080fe010409b2a0930e040803f01040a63a3818100a400a,
  0x3608082fc01f812a3810105400410274d8e060411c00fc0951c0808222020813a5410104200410290702,
  0xfc09d]))) (.fork (.tip (readGen [0x243a6d3262a54708] 9 138
  [0x3606095030420002340410274a8202044007e0530e040404d00fc09d1c0808092020813a381010098006,
  0x20814c54101037930182900bf])) (.tip (readGen [0x98da43a74706] 8 137
  [0x410254702020c5807e05215040418301040a43a080830401f81486c1010310004])))) (.fork (.fork (.tip
  (readGen [0x55224366d3263a7470a] 7 135
  [0x1c081022601f814874d8302082807c04da42a0c0817e02081486c1261c0810142020813a6c101011400a,
  0x40818101040a41c080826801f81365410104c803f029870202095007e0521b1c0c0822e020813a6c124,
  0xfc09d3609215])) (.tip (readGen [0x1b4c98e9d2a54708] 4 132
  [0xc001f81365410105340410290a82020a1008204e95040410e00fc0951c08081fe01f814c5410101d0008,
  0x3f0274d82020b5007e0521d040416901040a61c08082]))) (.tip (readGen [0x1b4c98e9d4890708] 9 138
  [0x41026ca8202092807e0520e04040cd00fc0951c080810e01f813a541010124004])))) (.fork (.fork (.fork
  (.tip (readGen [0x90e9b4c98706] 8 137
  [0x41026ca820208a807e0520e04040c4010409d1c0808182020812a381010200004])) (.tip (readGen
  [0x263a6c704] 6 134
  [0xfc0a62a0808256020814c901010488041026ca820205e807e0521b040405501040a63a3818100a0006,
  0xfc09d360930e040817d]))) (.tip (readGen [0x98e95366c706] 8 137
  [0x2992023654102032803f0290e820205b008204d8e04040b000fc09d360808152020814c381010288006,
  0x208148381010460041]))) (.fork (.fork (.tip (readGen [0x913263a54706] 3 131
  [0x20814c6c10104f404102992020209d807e04e9b040407000fc09b1c08080dc0208136541010034005])) (.tip
  (readGen [0x263a752242a6c708] 6 134
  [0x365410104a40410298a8202091007e0530e040411101040a6365418100fc0410298a823a3810200a400a,
  0xfc09d3608082ee020813a5410105d40410299202020b1007e0530e040415001040a42a080825601f81]))) (.tip
  (readGen [0x243a6d3262a54708] 12 142 [0x4805f9b03041000244001]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0x75326366c706] 5 133
  [0x1040a43a080817402081487410101a8041029870202033008204e95040404200fc09d3638181009c008,
  0x20812a3810105ac03f0274d8202080007e0520e04040ef])) (.tip (readGen [0x6d3263a752242a5470a] 7
  135 [0x203e808204aa63a3820100a803f02992022a38102008c0410254e8e060402201040953a381810084011,
  0x8204aa61c0c08180020814898a83020418082053240474a820403f807e0531d2a0c080fc01f814874a83,
  0xfc09b2a080826801f81483810104c8041029870202096007e04d951c0c0822e01f813a6ca830208980,
  0x7e04e9b040418f010409d3608a8e040817f00fc09d3609215040816f]))) (.fork (.tip (readGen
  [0x243a6d3262a54708] 13 144 [])) (.tip (readGen [0x98da42a74706] 10 139
  [0x10409d2a08082f8020813a6c1010164002])))) (.fork (.fork (.tip (readGen [0x753262a6c706] 7
  135 [0xf809b2a08e8e040805e010409d2a08080ac01f81487410101293017e900c136060950304200011800a,
  0x40810500fc0a64808d9504080c8010409d2a0930e04080bf00f809d3654181028403f0298e8e060407d,
  0x7e0520e0404109010409b2a0930e])) (.tip (readGen [0x263a6d2242a54708] 8 136
  [0x290d9506040b04c060a402fcd817e540bf080008601040a44c54181021004102992023a54102020000a,
  0x20c3808205324046ca820409a807e0520e040412d00fc0954838181033004102992022a38102030403e,
  0x3f02992023a6c102064003f0274a82]))) (.tip (readGen [0x6d3262a54e9d489070a] 11 141
  [0x8204e8e04040e1480609b02fc10000b8002])))) (.fork (.fork (.fork (.tip (readGen
  [0x243a75326366c708] 4 132
  [0x6801f81486c101018c03f0274d820201b80820530e040403201040951c080802e01f8148741010044009,
  0x208148541010554041029070202076007e0521b04040b800fc0a64808081])) (.tip (readGen
  [0x55224366d3263a7470a] 12 141 [0x1f813674a8348381020244001]))) (.tip (readGen
  [0x98e9d3654706] 10 139 [0x820521b040412f010409b1c080824e01f814874101035c003]))) (.fork (.fork
  (.tip (readGen [0x1b3a753262a54708] 4 132
  [0x1c020813a5410101d00410290e8202039808205324040407200fc09d1c080809c020812a38101007c007,
  0x7e04d95040414800fc0a63a08082])) (.tip (readGen [0x90ea63654706] 10 139
  [0x7e0520e040417c010409d36080825e01f81486c101035c041026ca823a381020344004]))) (.tip (readGen
  [0x15366ce9d4c98708] 4 132
  [0xca01f813638101052003f0290e820207a00820532404040f2010409b2a080803e020813a381010074006,
  0xfc09b1c08082])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x243a6c704] 2 130
  [0xca020814c6c1010270041026ca8202036007e05324040400f00fc0951c080801801f814c741010028006,
  0x1040a61c08081])) (.tip (readGen [0x1d4c98a9b4890708] 8 136
  [0x3654102041c03f02992023654102041803e026ca82483810202a53017e900c1360609503042000094007,
  0x7e04e8e040418700f809b2a08e8e040817000f809d3654181046003f0299202]))) (.fork (.tip (readGen
  [0x243a753263654708] 8 136
  [0xfc0a6480808318020813654101061c03e026d21506040dc01040a6486c1810354004])) (.tip (readGen
  [0x243a753263654708] 11 140 [0x3e02992023654102038403f029920236541020240002])))) (.fork (.fork
  (.tip (readGen [0x6d3262a54e9d489070a] 10 139 [0x7e04e8e04040df4805f9b02fc1000344002]))
  (.tip (readGen [0x1d48913263654708] 6 134
  [0x8205324046ca820403e008204e9b040407a4805f9d02fcd8182540c1080007800f8095363818100a400a,
  0x40414c01040a63a08a8e040811c01040a6487418104480410298e82363810203f804102747020206300,
  0x3f0298e82020ae80820531d]))) (.tip (readGen [0x552243a75326366c70a] 7 135
  [0x3a0930e040810500f809b4854181030c03f029921b06040b500fc0a41c08081120208136541010128008,
  0x3f0290a824c38102060403f0299202020bc807e04e9b040412a01040a4])))) (.fork (.fork (.fork (.tip
  (readGen [0x1b3a752244c98708] 7 136
  [0x8204e8e04040c000fc0951c08080fc980c14805f9b0304a81821000054020814c741010088004])) (.tip
  (readGen [0x553263a75224366c70a] 7 135
  [0x290a820209b007e04d95040412c00fc0a6480808254020814c6c101048c0410274d824c38102044c005, 0x3f])))
  (.tip (readGen [0x153a75326366c708] 9 138
  [0x290e82020bd808204e9b040412601040a41c080823a020814c9011b2a08101a001f814c3810102a8005, 0x41])))
  (.fork (.fork (.tip (readGen [0x263674704] 8 136
  [0x2049807e04e951c0c080be021013a6ca830202380820521d363820100ac03f0274d824838102009000c,
  0x49130e06080ca010409d360920e04080c100fc09d2a0930e04080a900fc09b3a54181028803f0290a82,
  0x260304e817e6c0bf1c05f84000c1007e04e95049070204083807e04e9b049870204066007e04e9b])) (.tip
  (readGen [0x6d3264890e9d2a5470a] 5 133
  [0xe802081486c10105b403f0290a8202088008204a8e040410300fc0a62a08081b001f81487410101d4007,
  0x8204d95040418400fc0a61c08082]))) (.tip (readGen [0x98e9b4890706] 5 133
  [0xfc0951c08080ee020814838101019003f02992020201b007e0521d1c0c0804e0208136541010078009,
  0x1040a41c080824201f814838101040003f02747020207c808204e9b04040ef]))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [0x752244c98d86] 3 131
  [0x20814c9010103ac0410298e820204e808204a8e040407000fc09d1c0808060020813638101006c005])) (.tip
  (readGen [0x98d82] 5 133
  [0xfc0a43a0808236980bf3a0609b0304701821000234020813a38101019803f0298e823638102009c005,
  0x7e04a8e0404166]))) (.tip (readGen [0x98e9d4890d86] 3 131
  [0x7a01f81486c101043003f026c70202074007e0530e040409f00fc09d36080813a01f814c901010268006,
  0xfc0951c08082]))) (.fork (.fork (.tip (readGen [0x242a6d3263a74708] 11 140
  [0x3f026ca8202098807e04e95049070204070807e0521d2a3820100b8003])) (.tip (readGen
  [0x263a752243654708] 6 134
  [0x1040a61c080825202081363810104580410290e9b0604112010409b2a080822201f8148381010104007,
  0x3f0274d82020ae807e052150404133]))) (.tip (readGen [0x90e9b2a54706] 7 135
  [0x7e05315040418600fc09b2a08081c6020814c90101036c003])))) (.fork (.fork (.fork (.tip
  (readGen [0x153a75326366c708] 4 132
  [0x9001f813a541010194041026ca8202027008204e9b040403c01040a6480808076020814c3810100e8009,
  0x1f813a3810105940410298e82020ad007e0521d040415500fc09d1c08082])) (.tip (readGen
  [0x243a753263654708] 4 132
  [0xca02081483810105540410274d820209f007e04d8e04040f400fc09b2a08080e6020814854101005c007,
  0x7e05324040416801040a43a08082]))) (.tip (readGen [0x243a6c704] 6 134
  [0x4c6c7030208e007e04a8e04040d901040a648080818402081365410102f00410290e824c3810200a0007,
  0x8205315040417501040a63a080824401f81]))) (.fork (.fork (.tip (readGen [0x263a54704] 6 134
  [0x24020814874101038803f026c7020205e807e04d95040408201040a43608080f6020814c9010101e8006,
  0x820531d360c082])) (.tip (readGen [0x243a55326366c708] 8 136
  [0x6c01f8136541261c08101000208148741261c08100be020813a6c101015c04102992023654102012c00c,
  0x8204ea6360c0824801f814c6c7030208a807e0531d1c0c0820c01f813698a8302062807e05226360c081,
  0x1040a61c080831801f8148541261c0810316900c12a05f82000bd00]))) (.tip (readGen
  [0x1b4890e9d4c98708] 6 134
  [0x3a08a8e040807c01040a6487418100a5301826c0bf2a05f8e02fc20000800410290e823654102000c009,
  0x510041029920236381020470041027470202081007e05324046ca820407f007e0520e04040c200fc0a4,
  0x20812a38101]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x98e82] 1
  129 [0x2e020812a3810101800410274d820200c008204d8e040400e00fc0a43a080800e01f814c901010018006,
  0x1040a63608081])) (.tip (readGen [0x98d953a74706] 8 137
  [0x6020813a54101060803f029070202083008204e9b04040a2010409d1c08080be01f813654101011c006,
  0xfc0a43a08083]))) (.fork (.tip (readGen [0x244c98e9b2a54708] 9 138
  [0x7e0531d04040de00fc0951c080819c980c14805f9b0304a8182100011c01f814c541010220004])) (.tip
  (readGen [0x90ea63654706] 7 135
  [0x3f0290a82020c5008204d95040418601040a63608081c601f814c901010224004])))) (.fork (.fork (.tip
  (readGen [0x2636552243a74708] 8 136
  [0x20813a907030202f807e04d95049870204025807c0521d046ca8204023807e05215363820100ac00f,
  0x44020813a54101024c0410298e8236541241c08181180208136541241c08101020210136541241c08101,
  0x1c0c0822a0208148747030208380820521b04987020405b00820521d049870204054808204ea4360c081,
  0x3f0290702020c62602fcd8182540c11c06084000c180840521b])) (.tip (readGen [0x2636752242a54708]
  6 134 [0x274a82020a6008205324040414600fc0953a38181047003f0290e95060411200fc0a63a5418101e000b,
  0xa020812a3810105f803f0298702020bb807e05215040416c010409d2a08082ba01f813a6c101054003f,
  0xfc09d2a08083]))) (.tip (readGen [0x243a6c704] 9 138
  [0x8204a8e04040de00fc0a63a080819c980c14805f9b0304a8182100019601f814c541010134004])))) (.fork
  (.fork (.fork (.tip (readGen [0x1d4c98a9b4890708] 9 138
  [0x8204d95040411d010409d1c080811401f814c901010098003])) (.tip (readGen
  [0x54d9b4c98e9d489070a] 10 139 [0x3f026c70202097807e0520e040412700fc09b3a541810344003]))) (.tip
  (readGen [0x263a6c704] 4 132
  [0xfe020814c90101029803f0274d8202032807e0521d0404063010409d2a080809c01f813a38101007c008,
  0x3f0298a82020b000820531b040411f01040a61c08081]))) (.fork (.fork (.tip (readGen
  [0x75326366c706] 5 133
  [0xfc0a43a08080d401f814c90101019c03f029870202033007e04e950404042010409d3638181009c008,
  0x20814c5410105d803f0274a82020ad808204e9b0404121])) (.tip (readGen [0x753263654706] 5 133
  [0x4c741010598041026ca8202087807e04e8e040404201040953638181009c041029920236381020008007,
  0x7e04e95040416b01040a43a08082ce01f81]))) (.tip (readGen [0x90e9b4c98706] 3 131
  [0xd001f814c90101039803f029870202052008204d8e040409d00fc0a63a080803601f8148381010040009,
  0x1f812a38101050003f026c70202085808204d9504040f3010409d1c08081]))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [0x1d4c98d9b2a54708] 4 132
  [0xd401f813a54101052003f025470202032807e04e9b040405301040a43a080802e020814c901010058006,
  0xfc0a62a08082])) (.tip (readGen [0x243a54d9b4c98708] 9 138
  [0x7e04d8e040417100fc09d1c080824a02081483810102dc003]))) (.tip (readGen [0x243a98d84] 2 130
  [0xca01f81486c10102c803f02987020204e007e04e9b040409901040a648080812c01f814c741010064007,
  0x7e04a8e040413800fc09b1c08081]))) (.fork (.fork (.tip (readGen [0x98ea4366c706] 7 135
  [0x498702040c0808205315040413601040a42a080825401f81486c1261c081017e01f81486c1010158005,
  0x7e04e9b])) (.tip (readGen [0x552243a75326366c70a] 5 133
  [0x9602081486c10102ec0410290a8202035007e04d95040405201040a43a080808401f813a6c1010100009,
  0x1f814c9010105cc03f0290702020b3807e0530e040415600fc0a41c08082]))) (.tip (readGen
  [0x243a54704] 9 138 [0x7e0531b040418e00fc09b2a08081bc01f814c901010358003])))) (.fork (.fork
  (.fork (.tip (readGen [0x913263a6c706] 5 133
  [0x40405000fc09b2a080807c01f814c3810100d803f02992023a38102009c03f026ca823a381020008009,
  0x7e0530e040410100fc0a6480808200020814c7410102e404102547020203b007e04e95])) (.tip (readGen
  [0x263a752243654708] 9 138
  [0xfc09b1c080824a020814c90101047803f0290d8202058808404da62a0c0811c01f8136541010220007,
  0x410274d82020c7007e0530e040412e]))) (.tip (readGen [0x90e95366c706] 8 137
  [0xf401f814c74101049004102987020208a807e04d8e04040d500fc09b2a080818a020814c9010102d8006,
  0xfc0a63608082]))) (.fork (.fork (.tip (readGen [0x1b4c98e9d2a54708] 6 134
  [0x274d95060411201040a42a080822201f812a38101041003f0298e95060407c00fc0953a3818100a0008,
  0x8204e9b040416c00fc0a4360808266020814c3810104ac041])) (.tip (readGen [0x90ea62a6c706] 7 135
  [0x1c081022601f814c6ca830205a80820521d04987020403e808205324040404a01040a62a381810084008,
  0x3f0298702020c3008204d950404179010409d2a080825801f813654126]))) (.tip (readGen
  [0x15366d3263a74708] 4 132
  [0x7801f81365410103fc03f0290e820207e00820520e04040f6010409d36080807401f814c381010074007,
  0x7e04d8e040414d010409b1c08082])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x244c98e9b2a54708] 4 132
  [0x5c01f812a38101029804102992020203a007e04e95040407201040a64808080a6020813a6c1010058007,
  0x7e05315040414201040a63608081])) (.tip (readGen [0x90e9b4c98706] 5 133
  [0x1040a41c080820602081365410103f404102987020205c807e04e8e040403600fc0a44c74181009c008,
  0x41026c7020208d80820521d046c7020408d007e04a8e0404110]))) (.fork (.tip (readGen
  [0x243a6d3262a54708] 10 140
  [0x1f814c541010380041029870202069008204e8e04040d100fc09d2a080811e020813a3810100b4005])) (.tip
  (readGen [0x90ea63654706] 10 139 [0x10409b2a08081be01f81486c101035c002])))) (.fork (.fork
  (.tip (readGen [0x90ea62a6c706] 10 139
  [0x37d30182900bf3606095030420003480410298e8e06040d101040a61c080811601f813a541010168005,
  0x20814c38101])) (.tip (readGen [0x98e9d3654706] 5 133
  [0x26ca82020a7807e0521b040414e00fc0a61c0808250020813a6c1151c081023401f814c6c10101e4006,
  0x1f8148741010610041]))) (.tip (readGen [0x6d3263a74706] 10 139
  [0xfc09b2a080824e020813a541241c08101a20208148541010164003])))) (.fork (.fork (.fork (.tip
  (readGen [0x6d3262a54e9d489070a] 11 141
  [0x20813a3810102413017e900bf3606095030420000b8002])) (.tip (readGen [0x98ea42a6c706] 9 137
  [0x33803f0290a824c38102033403f029920e06040874c05f9b0304100016003f0274a824c381020130008,
  0x3f0274d824c38102064403f0299202365410204b803f0290d95060412601040a64854181]))) (.tip
  (readGen [0x263a74d9b2a54708] 4 132
  [0x1f814c54101053404102547020208f80820521d04040d301040a436080815c020814c6c101014c005]))) (.fork
  (.fork (.tip (readGen [0x98e95366c706] 3 131
  [0xea01f813a3810103c403f026ca8202052807e05324040406e010409d36080807201f8148741010048007,
  0x820531b040415700fc0a61c08081])) (.tip (readGen [0x263690e9d2a54708] 6 134
  [0x1f814c3810105e00410290e82020b6008205215040414c00fc09d36080826601f814c541010368008,
  0x410290d82020c4008205215040418501040951c08083]))) (.tip (readGen [0x263674704] 4 132
  [0xdc01f814c38101019403f0274a820201d007e04e9b040403400fc0a43a080806401f814c381010044008,
  0x3f0254702020b5008204e9b04040ff01040a41c08081]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x98e95366c706] 5 133
  [0x40407900fc0a648080807c01f81365411d1c081004e01f814838101007804102992023a381020008008,
  0x10409d3608082b602081365410104000410290e820205d808204d8e])) (.tip (readGen
  [0x54e9d4c98d9b489070a] 10 139
  [0x1f813a38101062403e02992023654102034403f0299202365410200b4003]))) (.tip (readGen
  [0x243a98d84] 4 132
  [0x1a02081363810103e003f02747020207700820532404040ec01040a61c080816801f814c3810102a0008,
  0x3f0254702020aa00820521d040411900fc09b1c08082]))) (.fork (.fork (.tip (readGen
  [0x243a54704] 2 130
  [0x20814c6c10104e003f026c70202036007e05324040406200fc0a63a08080c20208136541010030005])) (.tip
  (readGen [0x90ea63654706] 7 135
  [0x1040a43a08d95040807d00fc0a41c080808a020814c74115363818200a80410290e823638102001000d,
  0x304d817e540bf1c05f8400089807e04e8e04040c701040a64808d95040807f00fc0a63a08d95040807e,
  0x3a54101063c03f0290a82020c5008204a9d1c0c082fe020813a90a83020b7808205324046c7020408a26, 0x1f81])))
  (.tip (readGen [0x6d3264890e9d2a5470a] 10 139 [0xfc0a42a08081be020813654101035c002]))))
  (.fork (.fork (.fork (.tip (readGen [0x15366d3263a74708] 6 134
  [0x4c3810102f40410274d8202021807e0521b0404041010409b2a08e8e040802800fc0a63a38181000c008,
  0x2081483810104580410274d8e0604112010409b2a080820801f81])) (.tip (readGen
  [0x263a752243654708] 4 132
  [0xa8020813654101050804102992020209f007e0521b040413c00fc09b1c08081ec01f814c5410102b8007,
  0x820530e0404158010409d3608082]))) (.tip (readGen [0x98e95366c706] 7 135
  [0x486c10104a803f029920202091807e04e9b049870204082807e04d95040405601040a63a381810010005,
  0x2081]))) (.fork (.fork (.tip (readGen [0x6d3262a54706] 8 137
  [0x410274a820204200820521d040408000fc09b2a08080be01f813a38101011c004])) (.tip (readGen
  [0x263674704] 7 136
  [0x2081487410106040410290702020bf808204a8e040416f00fc09d2a080820a020813a6c10102fc005]))) (.tip
  (readGen [0x243a54d9b4c98708] 6 134
  [0x1040a63a08d95040802901040a43a08d95040802801040a64808d95040802000fc0a44c74181000c00b,
  0x26ca8e060411c010409d1c080822c02081487411b1c0810224900c12a05f820007f007e0530e04040bc,
  0xfc09b1c08082ba0208136381010530041])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x15366ce9d4c98708] 7 136
  [0x290e820208a008204e8e04040a1010409b1c08080bc020814c9011b2a081005401f814c741010010005, 0x41]))
  (.tip (readGen [0x1b4c992243a74708] 6 134
  [0x2082007e04d9504907020407f007e0530e04040c201040a63a0920e040802901040a648381810080009,
  0x20812a38101062003f0290d82020c000820521b1c0c08238020814854101042803f0290e82]))) (.fork (.tip
  (readGen [0x98e9b2a54706] 8 137
  [0xb801f812a38101033003f026ca8202058007e05215040408601040a648080810a020814c541010210006,
  0xfc0a43a08081])) (.tip (readGen [0x2636552243a74708] 9 138
  [0x20813a5410106440410290702020c6807e0521b04040b700fc0a43a08081540208136541010130005])))) (.fork
  (.fork (.tip (readGen [0x98d953a74706] 7 135
  [0x2a08080d2020814c747030202f007e04d9504987020402300820521d040404500fc09d3638181001000a,
  0x487470302089a602fd2017e6c0c12a060840008280820520e04040c7010409d360930e04080a1010409d,
  0x1f813a541241c08102fe02081])) (.tip (readGen [0x243a6d3262a54708] 6 134
  [0x2084007e04d951c0c081fc01f814c5410103640410298e82365410201e00410290e822a3810200a000b,
  0x2a08082ba020813a541010540041026ca82020a6008205324040414401040953638181047003f0274702,
  0x820530e040417500fc09b]))) (.tip (readGen [0x992243a6c706] 8 137
  [0xb801f814874101033004102992020206280820530e04040c4010409b2a080816c01f814854101012c006,
  0x1040951c08081])))) (.fork (.fork (.fork (.tip (readGen [0x98e9b4890706] 8 137
  [0x1f8136541010460041029070202066008204a8e0404086010409d2a080804a020814c901010090005])) (.tip
  (readGen [0x244c98e95366c708] 8 136
  [0x4083008205324046ca8204066007e04d950498702040608082053241c0c0814401f814c6c101015c007,
  0x980bf480609b02fca817e1000248020814c747030208a808204e9b0498702]))) (.tip (readGen [0x6c702]
  3 131 [0x1f814c54101057804102987020207b807e0531b04040a700fc0a63a080814a01f8148741010290005])))
  (.fork (.fork (.tip (readGen [0x992243a6c706] 5 133
  [0xe801f814c38101040c04102907020207c80820521b040406a01040a43a08080c801f8148541010148006,
  0x1040a62a08082])) (.tip (readGen [0x264890e9d3654708] 4 132
  [0xe401f81365410105a403f0290d82020b400820521d040413c010409b1c08081f801f814c54101034c006,
  0xfc0a61c08082]))) (.tip (readGen [0x243a54704] 8 136
  [0x7e0531b040418c01040a63609215040818b00fc0a64808d9504080dc480609502fc1000354004]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x98e9b2a54706] 3 131
  [0x5a020812a3810102940410274a8202038807e04e9b040401500fc0a43a0808028020814c901010034007,
  0x8205315040414100fc0a63608081])) (.tip (readGen [0x90ea63654706] 8 137
  [0x20020814854101062c03f0290702020c1807e04d8e040411500fc09d1c080820c01f8136541010200006,
  0x10409d2a08083]))) (.tip (readGen [0x98da42a74706] 9 137
  [0x7c04e9b049070204043807e04e9b04987020402c007c04e9b2a0c0809801f813a6c1242a3818200b000e,
  0x4874a8302055008204e9b0498a824838103023803f0274d95069070204046807e04e9b04907020404400,
  0x3a541261c08102f601f013a541241c08102e201f013a6c1242a081019a02081486c11d2a081016e01f81,
  0x980c13a05f9b02fc7017e1000322020813a541241c081031c01f81]))) (.fork (.fork (.tip (readGen
  [0x98e9b2a54706] 5 133
  [0x9e01f812a38101048403f0290e820206c007e04d95040407901040a64808080ec01f81486c1010150006,
  0x1040a62a08082])) (.tip (readGen [0x243a55326366c708] 4 132
  [0xb0020814c9010105540410298702020aa007e0530e040414a00fc0a62a080815001f814c7410100ec009,
  0x2081486c10105c803f0298702020b4007e04d95040415f00fc09d3608082]))) (.tip (readGen
  [0x992243a74d9b2a5470a] 5 133 [0x7e05315040418401040a63608081b002081486c1010350003])))) (.fork
  (.fork (.fork (.tip (readGen [0x263a6c704] 4 132
  [0x9c01f81365410100f00410290d820201b808205324040403501040a61c0808068020813a38101007c00b,
  0x40411f00fc0a61c08081fe02081487410102e00410290e8202031807e04a8e040405300fc09d2a08080,
  0x820531b])) (.tip (readGen [0x90d9b4c98e9d2a5470a] 7 135
  [0x6c01f81485410104d00410290d822a3810202fc0410290d824c54102020c03f0290d823a5410201f4008,
  0x20813a6c10106280410274d822a38102060403f0290e9b060416f00fc0a61c08082]))) (.tip (readGen
  [0x264890e9d366c708] 4 132
  [0x1f814c5410105c80410290e820208f807e04a8e04040d300fc0a636080817001f81486c10102d0005]))) (.fork
  (.fork (.tip (readGen [0x6d2243a753262a5470a] 5 133
  [0x2547020207c807e0521504040d8010409d2a08080ee01f81483810101480420290e822a38102009c008,
  0x8204d95040414b00fc0a6480808220020814874101043c041])) (.tip (readGen [0x243a55326366c708] 6
  134 [0x26ca82020ba808204e9b040412900fc0a43a0930e040811200fc0a6480808192020814c6c10102f0007,
  0x1040a61c080830a02081485410105e0041]))) (.tip (readGen [0x243a54d9b4c98708] 4 132
  [0x9402081483810103f003f026ca820207c007e04e8e04040f601040a64808081e801f814c7410103c8008,
  0x3f026c702020b4008204d8e040415400fc09b1c08082])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x1b2a54704] 2 130
  [0x1f814c5410104fc0410298d8202055807e04a8e04040a300fc0a63a08080260208148741010030005])) (.tip
  (readGen [0x243a98d84] 4 132
  [0xd0020814874101046403f026c7020208680820530e04040b400fc09d36080814001f81483810100c8006,
  0xfc0951c08082]))) (.fork (.tip (readGen [0x243a6d3262a54708] 11 140
  [0x36061150308100038530182900bf360609503042000240002])) (.tip (readGen [0x263690e9d2a54708]
  9 138 [0x1040a42a080831a02081486c1010374002])))) (.fork (.fork (.tip (readGen
  [0x243a753262a6c708] 9 138
  [0x1f81365410105ec041029070202045007e04e95040405800fc0a648080809a01f814c381010130005])) (.tip
  (readGen [0x243a753263654708] 6 134
  [0x3608080f601f814c90e830203c007e0520e04040440104095363818100800410290e823638102000c00b,
  0x2a080828c01f81486c101038803f0290a820206d007e0520e04040c901040a43a08d95040807c00fc09d,
  0x8205324040414c010409d]))) (.tip (readGen [0x243a6c704] 10 140
  [0x7e04a8e04040e001040a62a08081a401f814c74101033c003])))) (.fork (.fork (.fork (.tip
  (readGen [0x90e9b4c98706] 9 139 [0x7e0530e04040cb01040951c080811a020813a3810100b0003]))
  (.tip (readGen [0x98e9d2a6c706] 7 135
  [0x498702040b7807e0521b040413600fc0a42a080825801f813a541261c08100fa01f814c541010158005,
  0x7e04e9b]))) (.tip (readGen [0x98d9b2a54706] 3 131
  [0x1f814c54101051c03f0274d8202056807e0521d04040ac00fc0951c080814e01f814c741010054005]))) (.fork
  (.fork (.tip (readGen [0x15366c704] 2 130
  [0x20814c6c101054803f029870202078007e04d9504040a301040a63a08080da02081487410101b0005])) (.tip
  (readGen [0x1d4c98d9b2a54708] 6 134
  [0x2041007e04e9b2a0c080f8020814c9011d2a08100f001f812a3810101a003f0274a823638102000c008,
  0x8205315040416c00fc0a42a080828c02081487410103680410274d82]))) (.tip (readGen [0x1d4c98d84]
  4 132
  [0x20812a38101059403f0298e820208c807e0521d04040ec00fc09b1c080803e020813a381010044005]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0x1b3a752244c98708] 4 132
  [0x1a01f814c7410103e003f026ca8202079008204a8e040407200fc09d1c080806a020814c90101007c006,
  0x1040a63a08082])) (.tip (readGen [0x243a98d84] 6 134
  [0x3605f8e02fc200047003f0290e822a38102044803f0298e82363810200a403f029920236381020080007,
  0x820520e0404180010409d1c08082fc020812a38101057530182740bf]))) (.tip (readGen [0x26366c704]
  2 130 [0xd4020812a3810102ac0410298d8202051808204e9b040409e01040a43a0808138020814c7410100bc007,
  0x7e05315040415200fc0a61c08081]))) (.fork (.fork (.tip (readGen [0x263a752242a6c708] 12 142
  [0x410274a824c381020244001])) (.tip (readGen [0x153a75326366c708] 6 134
  [0x4c901010318042026ce9506040be010409d36080817a01f01365411d1c08100f80208136541010144009,
  0x20813a541261c08102fa01f814c7470302089007e0520e04040fb01040a43a080819202081]))) (.tip
  (readGen [0x264890e9b2a54708] 8 136
  [0x486c1262a0810316020814854101061d30182900bf3605f9502fc2000370041029920236541020354004,
  0x1f81])))) (.fork (.fork (.fork (.tip (readGen [0x54e9d4891326366c70a] 5 133
  [0x9201f814c3810103e803f0274a8202033808204d95040405001040a6480808084020813a6c10100f8007,
  0x820531d040415c00fc09d1c08082])) (.tip (readGen [0x263a54704] 4 132
  [0x7c020814c6c10104f003f026ca820203a007e04d95040405300fc09b1c08080780208136381010074007,
  0x7e04e9b040416500fc0a43608082]))) (.tip (readGen [0x264890e95366c708] 6 134
  [0x1f813638101038803f0290d8202064807e04d9504040c200fc0a43a080817a020814c9010102f0005]))) (.fork
  (.fork (.tip (readGen [0x98ea43654706] 7 135
  [0x7e05324040413401040a41c080825401f814c90d8302057807e04e9b0404089010809b4854181020c006,
  0x3f026ca82020a880])) (.tip (readGen [0x552243a75326366c70a] 10 139
  [0x820520e040418901040a61c08082f8020813a6c10104c003f029920236541020348004]))) (.tip (readGen
  [0x54e9d4c98d9b489070a] 7 135
  [0x2063807e04e8e040408900f809b2a08e8e040807f010809b2a0920e0408046010809b3a54181008c00c,
  0x2e01f814c9011d1c081022601f8136541010424041029130e060410500fc0a64838181032003f0299202,
  0x20814c9011d2a08102fe01f814c9011d1c08102dc01f814c9011d3608102]))))))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x264890e84] 2 130
  [0x20814c6c10102c803f0290e820204c007e0521b040409601040951c08080c4020813638101003c005])) (.tip
  (readGen [0x263654e9d4890708] 9 138
  [0x483810102a8042026ca823a381020234041026ca8202024808404d9d2a0c0805801f813654101009800a,
  0x3a3810106380410274702020b8808204e9b040412500fc0a648080823a01f0136541261c08101a002081, 0x1f81])))
  (.fork (.tip (readGen [0x6d3263a752242a5470a] 10 139
  [0x1f81365410104bc0410274a820206f807e04e951c0c081a201f8148381010164004])) (.tip (readGen
  [0x6d2243a753262a5470a] 9 137
  [0x4808d95040818e01040a64808d95040818d01080a4365418103593017e900c1360609503042000228004,
  0x1040a6])))) (.fork (.fork (.tip (readGen [0x1b4c98a953a74708] 9 138
  [0x3f0274a8202066807e04d9504040aa00fc0a43a08080980208148381010124004])) (.tip (readGen
  [0x263654704] 4 132
  [0xd4020814c3810105680410274d82020a680820521d040414a01040a63a080829001f812a381010464006,
  0x10409d2a08082]))) (.tip (readGen [0x263654e9d4890708] 8 136
  [0x10409b2a0930e0408048010409b2a0920e040804701040a64808d950408025010409b3a54181009000d,
  0x4001074c05f9b0304100041803f029130e06040a900fc09b2a08e8e040808100fc09b2a08e8e0408080,
  0x3a38101063003f0290a823a38102062c03f02992023a3810205c003f02992023a6c10204612017e540c1,
  0x2081])))) (.fork (.fork (.fork (.tip (readGen [0x6ce9d4c98706] 6 135
  [0x7c01f812a3810101f004102992020201480820531d040402801040a43a080804001f813654101000c006,
  0x10409d1c08081])) (.tip (readGen [0x15366d3263a74708] 11 140
  [0xfc0a436080826201f813674a83483810200b8002]))) (.tip (readGen [0x26366c704] 4 132
  [0x1f814c54101056803f0274d820208f80820530e040411901040a43a0808150020814c741010194005]))) (.fork
  (.fork (.tip (readGen [0x1d4891326366c708] 6 134
  [0x274a8202063008204e951c0c080f0020814c9010101a0041026ce95060403f010409d363818100a4008,
  0x7e0530e040417e01040a62a08082ee020813a6c101048803f])) (.tip (readGen [0x243a753263654708] 6
  134 [0x206d00820521d046ca820403e00820520e040404401040953638181008003f0290e823638102000c00b,
  0x51803f026ca82020a20082052263a0c08224020814c9011b1c08101fc020813a3810103ec0410290a82,
  0xfc0a64808082ba01f813a54101]))) (.tip (readGen [0x6d3263a74706] 3 131
  [0xea020813a6c10103b403f029070202074007e0530e04040a500fc0a61c08080380208148741010040009,
  0x1f812a38101050403f026c70202086007e04e8e04040f7010409b2a08081]))))) (.fork (.fork (.fork (.fork
  (.tip (readGen [0x90e9d4c98d9b2a5470a] 5 133
  [0xd6020814854101052c03f0290d820206c007e0532404040d400fc0951c08080d401f813a6c1010150007,
  0x7e05315040416d01040a43a08082])) (.tip (readGen [0x54d9b4c98e9d489070a] 8 137
  [0x49870204065008204d9504040c101040a41c080814401f01365411d1c0810056020813654101009000a,
  0x26c7020209a807e0530e040412401040a6480808230020813a3810104540410274d8202083808404d95, 0x41])))
  (.tip (readGen [0x263a74d84] 2 130
  [0xd401f813638101039c0410290e8202059007e0530e040409e01040a4360808132020814c6c1010260007,
  0x7e04a8e040413a00fc09d3608081]))) (.fork (.fork (.tip (readGen [0x553263a75224366c70a] 9
  137 [0xf809b4c5418103380410290d824c3810202c4041026ca824c38102021c041029920236541020160007,
  0x3f0274d824c38102063530182900bf3606095030420004b80410298d8e0604125])) (.tip (readGen
  [0x154c98e9d366c708] 4 132
  [0xb402081486c101056003f0298702020a680820530e040413c01040a62a080823e01f814c6c10100f0008,
  0x3f0290e82020b9007e04d95040416000fc09d3608082]))) (.tip (readGen [0x264890e9d3654708] 11
  140 [0xfc09b48541810384001])))) (.fork (.fork (.fork (.tip (readGen [0x98ea4366c706] 5
  133 [0x290d8202032007e04a8e040405400fc0a42a080808001f814c3810100e00410290d823a38102009c00a,
  0x1f81486c101048404102992020209000820521b040410000fc09d36080817401f813a6c10101a803f])) (.tip
  (readGen [0x263654704] 2 130
  [0x7e020813a6c10104e80410290e820209c007e04d8e04040f000fc0a62a080815601f814c7410101bc007,
  0x820530e0404152010409b2a08082]))) (.tip (readGen [0x54d9b4c992243a7470a] 10 139
  [0x7e0521b040417c00fc0a43a080824e01f813638101035c003]))) (.fork (.fork (.tip (readGen
  [0x263a6d2242a54708] 6 134
  [0xfc0a648080822201f812a38101040803f0290a820204100820521d2a0c080f802081365410101ec008,
  0x20814838101058803f0274d82020a3007e04e950404144])) (.tip (readGen [0x752242a55326366c70a] 7
  135 [0x4b00410298e9506040c8010409d360931504080c001040a648080812401f814c5411d363818200a8009,
  0x20814c38101063c03f0298a8e060417f010409d2a08082f201f8148541261c08102de020813a6c101]))) (.tip
  (readGen [0x1b4c98704] 4 132
  [0x20813638101046403f025470202087008204e8e04040ff01040a43a08081f001f814c74101007c005])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x992243a6c706] 3 131
  [0x6602081486c10100c403f0290e820200e008204a8e0404014010409b2a080802401f814c381010040008,
  0x3f029070202073007e0531b04040b301040a43a08080])) (.tip (readGen [0x1b3a753262a54708] 6 134
  [0xf001f813a38101014403e02992022a3810200a403f0298e822a3810200a003e0290e822a38102008000a,
  0x7c04a9d1c0c0817c020813a54101020930182900bf3605f9503047018414000f8020814c9011b2a08100,
  0x410290e82020a2007e0531d046ca820408900]))) (.fork (.tip (readGen [0x6d3263a752242a5470a] 11
  141 [0x20813a5410103840410274a8202048007e0530e040405b010409d2a3818100b8004])) (.tip
  (readGen [0x2636752242a54708] 8 136
  [0xc01f813a6c1262a081010a021013a6ca8302040008204a9d363820100ac03f0274d822a38102009000e,
  0x1c0c10194020813a6c1151c081018201f814838101024c03f0298e9b2a1008118020814c9011d3608101,
  0x3a54101063004102992023a5410205c00410274a823638102045403f0274a8e060410700fc09d3608aa6,
  0x980c14805f9d02fcd817e100032001f81])))) (.fork (.fork (.tip (readGen [0x1b4c98a953a74708] 6
  134 [0x3a54101041003f0274a824c3810202f80410298e8e060407c00fc0a61c08080a201f813654101010c008,
  0x1f813674a83020be80820521d040410a01040a41c080821001f81])) (.tip (readGen
  [0x1b4c98e9d2a54708] 6 134
  [0x820521b040413300fc0a61c0808256020813a6ca8302089007e05315040408201040953a3818100a0008,
  0x1f814874101062003f0274d822a3810205f40410290a82020a800]))) (.tip (readGen [0x913263a6c706]
  11 141 [0x1f814c54101016c0410274a824c3810200b8002])))) (.fork (.fork (.fork (.tip
  (readGen [0x75326366c706] 3 131
  [0x4e01f813a5410100e403f0274d8202019807e0521d040403100fc0a6480808060020812a381010054008,
  0x3f029870202076807e04e8e04040eb00fc0a63a08081])) (.tip (readGen [0x263a752243654708] 11 140
  [0x1040a41c080826201f813674a8302070808204e95363820100b8003]))) (.tip (readGen
  [0x913263a54706] 8 137
  [0x1f814c6c10104d4041026c70202092007e0531d04040d501040a64808081600208136541010214005]))) (.fork
  (.fork (.tip (readGen [0x753263654706] 3 131
  [0x7202081363810103c403f026ca8202038807e05324040407000fc09d1c0808072020813a541010054008,
  0x3f0298e82020b2007e04e9b040413b00fc0a43a08082])) (.tip (readGen [0x98d9d2a54706] 8 137
  [0x1f814854101064003f0290e82020c5808204a8e040418200fc09d360808108020813a54101017c005]))) (.tip
  (readGen [0x1d4c98d9b4890708] 6 134
  [0x254702020a3007e0532404747020408e008204e9b0404102010409d2a08081f601f81483810101a0007,
  0x8205324040417e01040a44c3818105f403f]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0x6ce9d4c98706] 5 133
  [0xfc09d1c080820001f81487410103e5301826c0bf2a0608e0304200009c041029920236541020008006,
  0x7e0531d046c7020408d008204a8e040410f])) (.tip (readGen [0x98e9d366c706] 5 133
  [0x7e05315040412801040a636080824201f81486c10104800410274d824c381020468004]))) (.tip (readGen
  [0x263a75224366c708] 4 132
  [0x5c020813a6c10102a00410298d820205300820530e04040a001040a648080806e020814c6c10100d4009,
  0x1f814c5410105600410290d820208f807e04e9b04040b401040951c08081]))) (.fork (.fork (.tip
  (readGen [0x263654704] 9 138 [0x820521d040417100fc09d360808162020813a3810102a8003]))
  (.tip (readGen [0x90ea62a6c706] 5 133
  [0xc202081365410105700410298702020a1807e0530e040411000fc0a64808080a401f814c741010140008,
  0x410290a82020ba008204d950404173010409d2a08082]))) (.tip (readGen [0x243a6d3262a54708] 11
  140 [0x4805f9b02fc1000384001])))) (.fork (.fork (.fork (.tip (readGen
  [0x244c98e95366c708] 7 136
  [0x26ca820206000820531d04040b500fc09b1c080815e020814c90101028403e026ca823a3810200a8007,
  0xfc0a61c080822e020813a6c1010320041])) (.tip (readGen [0x6d3262a54706] 3 131
  [0xbc01f813654101051c03f0274a82020a0807e0521d040414000fc0951c08081ee01f814c7410101c4006,
  0x1040a61c08082]))) (.tip (readGen [0x6d3263a74706] 8 137
  [0x20814874101031003f029070202060808204d9504040a201040951c080810801f813a54101011c005]))) (.fork
  (.fork (.tip (readGen [0x6d2243a753262a5470a] 8 137
  [0xb8020813a541010218041029920202040808205324040408000fc0a41c0808096020813a381010094007,
  0x8204d95040417001040a42a08081])) (.tip (readGen [0x98d9d4890706] 8 137
  [0x410254702020c8007e0520e040418200fc09d2a080820c020813a6c1010304004]))) (.tip (readGen
  [0x6d3263a74706] 5 133
  [0xfc0a61c080820001f812a3810101d403f0274d8202033008204e95040404f01040a63a38181009c009,
  0x7e04a8e040414f00f809d3638181046803f0290e8202081807e0520e0404101]))))))))))

/-- The kept slots of step 20. -/
noncomputable def step20Kept : Store Kept :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readKept 0 1 [])) (.tip (readKept 546 1 []))) (.fork (.tip (readKept 295 1 [])) (.tip (readKept
  803 1 [0x20815038101026c001])))) (.fork (.fork (.tip (readKept 146 1
  [0x3f020009c010409b1c0808132020813654101018c003])) (.tip (readKept 669 1 [0x1f8150901010284001])))
  (.fork (.tip (readKept 428 1 [0x2081506c1010044001])) (.tip (readKept 923 1
  [0x2081486c1010048001]))))) (.fork (.fork (.fork (.tip (readKept 84 1 [])) (.tip (readKept 615 1
  [0x3f02907020206b807e04001aa01f813a38101032c003]))) (.fork (.tip (readKept 356 1
  [0x4102907020206c807e04e9b0490a820406b807e04e9504040b500fc0800250004])) (.tip (readKept 871 1
  [])))) (.fork (.fork (.tip (readKept 219 1 [0x20815038101001c001])) (.tip (readKept 736 1
  [0x3f0290e8202030808204000b801f81486c1010060003]))) (.tip (readKept 493 1
  [0x10409b2a080801401f814854101001c002]))))) (.fork (.fork (.fork (.fork (.tip (readKept 37 1
  [0x208150381010178001])) (.tip (readKept 587 1 []))) (.fork (.tip (readKept 333 1
  [0x10409b2a080804a020814838101001c002])) (.tip (readKept 838 1 [0x208150741010368001])))) (.fork
  (.fork (.tip (readKept 180 1 [0x1040800298001])) (.tip (readKept 706 1 []))) (.tip (readKept 465 1
  [0x208136541010228001])))) (.fork (.fork (.fork (.tip (readKept 112 1 [])) (.tip (readKept 640 1
  []))) (.fork (.tip (readKept 390 1 [0x7e04001ba01f813654101035c002])) (.tip (readKept 898 1 []))))
  (.fork (.fork (.tip (readKept 255 1
  [0x8204e9b1c0c081c8020813a54101032404102000b001040a41c080815601f813a6c1010248005])) (.tip
  (readKept 771 1 [0x7e04a8e040405801040800148002]))) (.tip (readKept 518 1
  [0x208150901010088001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 19 1 [])) (.tip
  (readKept 568 1 []))) (.fork (.tip (readKept 316 1 [0x10409b2a0808146020814854101008c002])) (.tip
  (readKept 820 1 [])))) (.fork (.fork (.tip (readKept 165 1
  [0x1f81483810103ac03f0290e8202064807e040018e01f81486c10100f8004])) (.tip (readKept 688 1
  [0x2081509011d1c08101480208150901010158002]))) (.tip (readKept 446 1
  [0x8204000de02081486c10100d4002])))) (.fork (.fork (.fork (.tip (readKept 104 1
  [0x8204e8e04040d701040a43a080819601f812a3810101e4003])) (.tip (readKept 626 1
  [0x10409d1c0808146020813a6c101022804102907020203e0082040003801f8136541010018005]))) (.fork (.tip
  (readKept 375 1 [0x820521b040406201040800050002])) (.tip (readKept 888 1 [])))) (.fork (.fork
  (.tip (readKept 234 1 [0x1040800010001])) (.tip (readKept 755 1 []))) (.tip (readKept 502 1
  []))))) (.fork (.fork (.fork (.fork (.tip (readKept 59 1 [0x1040800020001])) (.tip (readKept 603 1
  [0x1f81509010102dc001]))) (.fork (.tip (readKept 348 1 [])) (.tip (readKept 856 1 [])))) (.fork
  (.fork (.tip (readKept 197 1 [0x104080037c001])) (.tip (readKept 722 1 [0x208150381010340001])))
  (.tip (readKept 480 1 [])))) (.fork (.fork (.fork (.tip (readKept 128 1
  [0xfc0a81c08081a802081503810102f8002])) (.tip (readKept 652 1 [0x208136381010224001]))) (.fork
  (.tip (readKept 411 1 [0x2081503810101f0001])) (.tip (readKept 909 1 [0x1040800074001])))) (.fork
  (.fork (.tip (readKept 275 1 [0x208150901010184001])) (.tip (readKept 787 1
  [0x1f8150541010234001]))) (.tip (readKept 534 1 []))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 9 1 [0x208150741010290001])) (.tip (readKept 555 1
  [0x1080a41c08081a801f81483810102f804102747020204f008204000fa01f81363810100b4005]))) (.fork (.tip
  (readKept 308 1 [])) (.tip (readKept 811 1 [])))) (.fork (.fork (.tip (readKept 155 1
  [0x3f0290d8202060008204001060208148381010198003])) (.tip (readKept 679 1 []))) (.fork (.tip
  (readKept 436 1 [0x41020009800fc0a41c0808112020813654101013c003])) (.tip (readKept 928 1 [])))))
  (.fork (.fork (.fork (.tip (readKept 96 1 [0x208150901010018001])) (.tip (readKept 622 1
  [0xfc09d36080819801f813a3810101d8002]))) (.fork (.tip (readKept 365 1
  [0x410290e82020148082040003c02081486c1010044003])) (.tip (readKept 879 1
  [0x2081509010102d4001])))) (.fork (.fork (.tip (readKept 224 1 [])) (.tip (readKept 746 1 [])))
  (.tip (readKept 498 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 48 1
  [0x7e0521d040404301040800058002])) (.tip (readKept 594 1 [0x1040800398001]))) (.fork (.tip
  (readKept 344 1 [])) (.tip (readKept 847 1 [])))) (.fork (.fork (.tip (readKept 189 1
  [0x7e04e95040406300fc080014c002])) (.tip (readKept 713 1 []))) (.tip (readKept 473 1
  [0x10409b2a080807a020812a38101008c002])))) (.fork (.fork (.fork (.tip (readKept 118 1 [])) (.tip
  (readKept 647 1 [0x1f81509010102cc001]))) (.fork (.tip (readKept 399 1 [0x10408000c8001])) (.tip
  (readKept 902 1 [])))) (.fork (.fork (.tip (readKept 265 1 [])) (.tip (readKept 781 1
  [0x2081509010103a0001]))) (.tip (readKept 529 1 [0x20815054101008c001])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 27 1 [])) (.tip (readKept 578 1 [0x208150901010144001]))) (.fork
  (.tip (readKept 325 1 [])) (.tip (readKept 828 1
  [0x410290a823a38102039003f0290702020598082040014401f8148541010248004])))) (.fork (.fork (.tip
  (readKept 175 1 [0x208150901010118001])) (.tip (readKept 697 1 [0x208150381010028001]))) (.tip
  (readKept 460 1 [])))) (.fork (.fork (.fork (.tip (readKept 108 1 [])) (.tip (readKept 632 1
  [0x1f815038101029c001]))) (.fork (.tip (readKept 383 1
  [0x3f026c7020204f008204000c80208148741010160003])) (.tip (readKept 893 1 [])))) (.fork (.fork
  (.tip (readKept 245 1 [0xfc08002d0001])) (.tip (readKept 762 1 [0x1040800394001]))) (.tip
  (readKept 508 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 69 1
  [0x82040014002081363810101880410290e820202f008204e9b040403800fc08000c8005])) (.tip (readKept 609 1
  [0x4040ec0104080039c03f025470202071808204e9b04040dc010409d2a080811801f81487410101dc006,
  0x7e04e8e]))) (.fork (.tip (readKept 352 1 [])) (.tip (readKept 863 1 [0x20815090101028c001]))))
  (.fork (.fork (.tip (readKept 208 1 [0x7e0521b04747020407200820521b040409200fc0800168003])) (.tip
  (readKept 729 1 [0x1f813638101022803f0290d820201e007e04d95040403a00fc08000d8004]))) (.tip
  (readKept 486 1 [])))) (.fork (.fork (.fork (.tip (readKept 137 1 [0x20815038101022c001])) (.tip
  (readKept 661 1 [0x1f814838101033003f027470202044808204000e401f81365410101ac004]))) (.fork (.tip
  (readKept 419 1 [])) (.tip (readKept 918 1 [])))) (.fork (.fork (.tip (readKept 285 1
  [0x3f020009a01040a43a08080d401f812a38101018c003])) (.tip (readKept 794 1 []))) (.tip (readKept 538
  1 [])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 4 1 [])) (.tip
  (readKept 551 1 []))) (.fork (.tip (readKept 297 1 [0x7e04d95040408d010408001cc002])) (.tip
  (readKept 807 1 [])))) (.fork (.fork (.tip (readKept 151 1 [0x208150901010300001])) (.tip
  (readKept 672 1 []))) (.fork (.tip (readKept 432 1 [])) (.tip (readKept 925 1
  [0x41020001501040a43608080240208136541010008003]))))) (.fork (.fork (.fork (.tip (readKept 86 1
  [0x20815090101032c001])) (.tip (readKept 619 1 [0x1f815038101030c001]))) (.fork (.tip (readKept
  361 1 [])) (.tip (readKept 875 1 [])))) (.fork (.fork (.tip (readKept 222 1 [])) (.tip (readKept
  741 1 [0x8204001020208148741010060002]))) (.tip (readKept 496 1 []))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 42 1 [0x7e0521d040404700fc0800064002])) (.tip (readKept 591 1 []))) (.fork
  (.tip (readKept 336 1 [0x41020005d00fc0a42a080803602081486c1010024003])) (.tip (readKept 843 1
  [0x1f8150901010220001])))) (.fork (.fork (.tip (readKept 186 1
  [0x10409b2a080804e020813a54101001c002])) (.tip (readKept 710 1
  [0x1040a42a08081b602081486ca83020660082040018a01f8136541010100004]))) (.tip (readKept 469 1
  [0x1040800348001])))) (.fork (.fork (.fork (.tip (readKept 114 1 [])) (.tip (readKept 643 1
  [0x8204001d4020812a381010390002]))) (.fork (.tip (readKept 395 1 [])) (.tip (readKept 900 1 []))))
  (.fork (.fork (.tip (readKept 260 1 [0x820520e04040a100fc080025c002])) (.tip (readKept 776 1 [])))
  (.tip (readKept 523 1 [0x7e040005001f81486c101006c002])))))) (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 23 1 [0x2081509010100dc001])) (.tip (readKept 573 1 []))) (.fork (.tip (readKept
  319 1 [0x8204a9d1c0c081c801f812a381010248041020007800fc09b2a080809001f8148741010088005])) (.tip
  (readKept 824 1 [0x1f815054101018c001])))) (.fork (.fork (.tip (readKept 173 1 [])) (.tip
  (readKept 692 1 [0x208150901010228001]))) (.tip (readKept 452 1 [0x2081509010100f8001])))) (.fork
  (.fork (.fork (.tip (readKept 106 1 [])) (.tip (readKept 628 1 [0x8204d9504040e2010408001fc002])))
  (.fork (.tip (readKept 380 1 [])) (.tip (readKept 890 1 [0x2081509010102ac001])))) (.fork (.fork
  (.tip (readKept 239 1 [0x7e0521d040401700fc0800034002])) (.tip (readKept 759 1 []))) (.tip
  (readKept 504 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 64 1 [0xfc0800090001])) (.tip
  (readKept 606 1 [0x41026ca8202065807e040015801f8148741010290003]))) (.fork (.tip (readKept 350 1
  [])) (.tip (readKept 858 1 [])))) (.fork (.fork (.tip (readKept 202 1 [0x1040800130001])) (.tip
  (readKept 726 1 [0x208150901010238001]))) (.tip (readKept 482 1
  [0x3f0290a8202076807e040017a02081486c10100f8003])))) (.fork (.fork (.fork (.tip (readKept 132 1
  [0x2081509010102d8001])) (.tip (readKept 658 1 [0x208150901010320001]))) (.fork (.tip (readKept
  415 1 [])) (.tip (readKept 914 1 [])))) (.fork (.fork (.tip (readKept 280 1
  [0x2081509010101b0001])) (.tip (readKept 791 1 [0x8204001bc0208136541010238002]))) (.tip (readKept
  536 1 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 14 1
  [0x20815090101002c001])) (.tip (readKept 559 1
  [0x208100038807e04e9b040406200fc0a43a080809401f813a3810100e0004]))) (.fork (.tip (readKept 310 1
  [0x2081509010101e4001])) (.tip (readKept 816 1 [])))) (.fork (.fork (.tip (readKept 160 1
  [0x20813a381010368041027470202063007e040018201f813a6c1010300004])) (.tip (readKept 683 1
  [0xfc0800200001]))) (.fork (.tip (readKept 441 1 [0xfc0800138001])) (.tip (readKept 930 1 [])))))
  (.fork (.fork (.fork (.tip (readKept 101 1 [0x208150741010390001])) (.tip (readKept 624 1
  [0x8204e8e04040a3010409d36080811402081483810101f0003]))) (.fork (.tip (readKept 370 1
  [0x82040007601f8148741010044002])) (.tip (readKept 882 1
  [0x3f029070202051808204000a802081365410100ac003])))) (.fork (.fork (.tip (readKept 227 1 []))
  (.tip (readKept 751 1 []))) (.tip (readKept 500 1 []))))) (.fork (.fork (.fork (.fork (.tip
  (readKept 54 1 [0x208150901010110001])) (.tip (readKept 598 1
  [0x4040e80104080036003f02907020206b00820520e04040c9010409d36080819001f813a5410102ac007,
  0x42027470202075808204e8e]))) (.fork (.tip (readKept 346 1 [])) (.tip (readKept 852 1
  [0x2081505410102ec001])))) (.fork (.fork (.tip (readKept 194 1 [])) (.tip (readKept 715 1
  [0x208150901010094001]))) (.tip (readKept 476 1 [0x208150901010324001])))) (.fork (.fork (.fork
  (.tip (readKept 123 1 [0x2081503810101d0001])) (.tip (readKept 650 1 [0x208136381010290001])))
  (.fork (.tip (readKept 404 1 [])) (.tip (readKept 906 1 [])))) (.fork (.fork (.tip (readKept 270 1
  [0x20815090101011c001])) (.tip (readKept 785 1 []))) (.tip (readKept 532 1
  [0x1f8148541010008001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 31 1
  [0x1040800014001])) (.tip (readKept 582 1
  [0x1f8136381010220041020007e00fc0a41c08080d20208148741010144004]))) (.fork (.tip (readKept 327 1
  [0x2081509010101e8001])) (.tip (readKept 833 1 [])))) (.fork (.fork (.tip (readKept 178 1 []))
  (.tip (readKept 701 1 []))) (.tip (readKept 462 1 [0x20815090101035c001])))) (.fork (.fork (.fork
  (.tip (readKept 110 1 [])) (.tip (readKept 636 1 [0x1f81506c1010188001]))) (.fork (.tip (readKept
  386 1 [])) (.tip (readKept 896 1 [])))) (.fork (.fork (.tip (readKept 251 1
  [0x1f8150381010370001])) (.tip (readKept 766 1
  [0x10409d2a08081d6020813a5410103a004102000cf01040a42a080817601f812a3810102ac005]))) (.tip
  (readKept 513 1 [0x2081506c1010048001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 75 1
  [0x1040a41c080818401f014838101030004102747020205b808204001200208136381010198005])) (.tip (readKept
  612 1 []))) (.fork (.tip (readKept 354 1 [])) (.tip (readKept 867 1 [])))) (.fork (.fork (.tip
  (readKept 212 1 [0xfc080036c001])) (.tip (readKept 732 1 []))) (.tip (readKept 488 1 [])))) (.fork
  (.fork (.fork (.tip (readKept 142 1 [0x2081503810101d4001])) (.tip (readKept 667 1 []))) (.fork
  (.tip (readKept 423 1 [0x7e04d95040407a01040800134002])) (.tip (readKept 920 1
  [0x1f8150901010124001])))) (.fork (.fork (.tip (readKept 290 1 [])) (.tip (readKept 798 1 [])))
  (.tip (readKept 542 1 [0x208150901010024001]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readKept 2 1 [])) (.tip (readKept 548 1
  [0x208100038007e0520e040405e010409b1c080809401f8148741010114004]))) (.fork (.tip (readKept 296 1
  [0x7e040019a01f81365410101e4002])) (.tip (readKept 805 1 [])))) (.fork (.fork (.tip (readKept 149
  1 [0x1040a81c080818401f8150381010300002])) (.tip (readKept 671 1 []))) (.fork (.tip (readKept 430
  1 [])) (.tip (readKept 924 1 []))))) (.fork (.fork (.fork (.tip (readKept 85 1
  [0x1f8136541010224001])) (.tip (readKept 617 1 [0x2081503810101dc001]))) (.fork (.tip (readKept
  359 1 [0x2081503810102a4001])) (.tip (readKept 873 1 [0xfc0a82a08081b801f8150541010180002]))))
  (.fork (.fork (.tip (readKept 221 1 [])) (.tip (readKept 739 1 []))) (.tip (readKept 494 1
  [0x208150901010140001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 39 1
  [0x410274d820206a008204000be01f812a381010110003])) (.tip (readKept 589 1 []))) (.fork (.tip
  (readKept 334 1 [0x2081509010100e8001])) (.tip (readKept 840 1
  [0x410290e820206d007e04d8e04040b700fc08002b4003])))) (.fork (.fork (.tip (readKept 185 1 []))
  (.tip (readKept 708 1 []))) (.tip (readKept 466 1 [0x820521b04040ed00fc0800214002])))) (.fork
  (.fork (.fork (.tip (readKept 113 1 [])) (.tip (readKept 642 1
  [0x4040ec00fc09d2a08081c601f813654101036804102000c400fc0a43a0808164020813a381010230006,
  0x8204a8e]))) (.fork (.tip (readKept 393 1 [0x208150381010330001])) (.tip (readKept 899 1
  [0x1f813a5410101f0001])))) (.fork (.fork (.tip (readKept 258 1 [0x2081503810102c4001])) (.tip
  (readKept 774 1 [0x1040a84808081b40208150901010318002]))) (.tip (readKept 520 1
  [0x82040005c02081486c1010088002])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 21 1
  [])) (.tip (readKept 569 1 [0x1f81483810103700410274d820205b008204e8e04040a101040800164004])))
  (.fork (.tip (readKept 317 1 [0x208150901010258001])) (.tip (readKept 822 1 [])))) (.fork (.fork
  (.tip (readKept 168 1 [0x208150381010384001])) (.tip (readKept 690 1 []))) (.tip (readKept 449 1
  [0x10408001a0001])))) (.fork (.fork (.fork (.tip (readKept 105 1 [])) (.tip (readKept 627 1 [])))
  (.fork (.tip (readKept 378 1 [])) (.tip (readKept 889 1 [])))) (.fork (.fork (.tip (readKept 237 1
  [0x20815090101005c001])) (.tip (readKept 757 1 []))) (.tip (readKept 503 1 []))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 62 1 [0x2081509010100a4001])) (.tip (readKept 605 1 []))) (.fork
  (.tip (readKept 349 1 [])) (.tip (readKept 857 1
  [0x4102000bc010409b2a080812c01f81487410101d8003])))) (.fork (.fork (.tip (readKept 199 1
  [0x7e0520e04040b201040800210002])) (.tip (readKept 724 1 [0x208150541010154001]))) (.tip (readKept
  481 1 [0x82040015401f8136541010118002])))) (.fork (.fork (.fork (.tip (readKept 130 1
  [0x208150901010350001])) (.tip (readKept 656 1 [0x208150901010224001]))) (.fork (.tip (readKept
  413 1 [])) (.tip (readKept 911 1 [])))) (.fork (.fork (.tip (readKept 277 1 [0x10408000c0001]))
  (.tip (readKept 789 1 []))) (.tip (readKept 535 1 []))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readKept 11 1 [0x1040800000001])) (.tip (readKept 558 1 []))) (.fork (.tip (readKept
  309 1 [0x2081365410101d8001])) (.tip (readKept 813 1
  [0x2747020206d007e04e8e04040c6010408003040410274d82020600082040017001f813a541010180007,
  0x1f813a54101037003e])))) (.fork (.fork (.tip (readKept 158 1 [0x208150381010294001])) (.tip
  (readKept 681 1 []))) (.fork (.tip (readKept 439 1 [0x2081503810100f4001])) (.tip (readKept 929 1
  [0x20813a54101028c001]))))) (.fork (.fork (.fork (.tip (readKept 98 1 [0xfc08003b0001])) (.tip
  (readKept 623 1 []))) (.fork (.tip (readKept 368 1 [])) (.tip (readKept 881 1 [])))) (.fork (.fork
  (.tip (readKept 225 1 [])) (.tip (readKept 748 1 [0x820521b040409901040800104002]))) (.tip
  (readKept 499 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 51 1 [0x1040800068001])) (.tip
  (readKept 596 1 []))) (.fork (.tip (readKept 345 1 [])) (.tip (readKept 849 1
  [0xfc09d2a08081b4020810005d008204e9b040408d00fc0a43a080810c020812a381010180005])))) (.fork (.fork
  (.tip (readKept 192 1 [0x208150381010230001])) (.tip (readKept 714 1
  [0x7e0520e04040250104080003c002]))) (.tip (readKept 474 1 [0x20815090101013c001])))) (.fork (.fork
  (.fork (.tip (readKept 120 1 [0x7e04000da0208148381010128002])) (.tip (readKept 649 1 []))) (.fork
  (.tip (readKept 402 1 [])) (.tip (readKept 904 1 [])))) (.fork (.fork (.tip (readKept 267 1
  [0x1040800038001])) (.tip (readKept 783 1 []))) (.tip (readKept 531 1 [])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 29 1 [0x1f815090101010c001])) (.tip (readKept 580 1 [])))
  (.fork (.tip (readKept 326 1 [0xfc09b2a080807801f814874101008c002])) (.tip (readKept 831 1
  [0x1f81506c1010060001])))) (.fork (.fork (.tip (readKept 177 1 [])) (.tip (readKept 699 1 [])))
  (.tip (readKept 461 1 [0x1f8136541010330001])))) (.fork (.fork (.fork (.tip (readKept 109 1 []))
  (.tip (readKept 634 1 [0x1f8150901010128001]))) (.fork (.tip (readKept 384 1 [])) (.tip (readKept
  894 1 [0xfc0a81c08081da01f8150381010254002])))) (.fork (.fork (.tip (readKept 248 1
  [0x8204e8e0404058010408000cc002])) (.tip (readKept 764 1 []))) (.tip (readKept 510 1
  [0x1040800084001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 72 1
  [0x20813638101026403f0200087010409d3608080ea01f81487410101a4004])) (.tip (readKept 610 1
  [0x8204001d201f813a381010390002]))) (.fork (.tip (readKept 353 1 [])) (.tip (readKept 865 1 []))))
  (.fork (.fork (.tip (readKept 211 1 [0x82040015c02081486c10100b0002])) (.tip (readKept 730 1
  [0x1f81505410100b0001]))) (.tip (readKept 487 1 [])))) (.fork (.fork (.fork (.tip (readKept 139 1
  [0x1040800108001])) (.tip (readKept 665 1 [0x1f8150741010160001]))) (.fork (.tip (readKept 421 1
  [])) (.tip (readKept 919 1 [0x2081486c101008c001])))) (.fork (.fork (.tip (readKept 288 1
  [0x1040a82a08081c60208150541010234002])) (.tip (readKept 796 1 []))) (.tip (readKept 539 1
  [0xfc0800040001])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readKept 6 1
  [0x1040800344001])) (.tip (readKept 553 1 []))) (.fork (.tip (readKept 300 1
  [0x208150901010120001])) (.tip (readKept 809 1 [0x1f8150901010198001])))) (.fork (.fork (.tip
  (readKept 153 1 [])) (.tip (readKept 674 1 []))) (.fork (.tip (readKept 434 1 [])) (.tip (readKept
  926 1 [0x1f8150901010364001]))))) (.fork (.fork (.fork (.tip (readKept 91 1
  [0x2081509010101ac001])) (.tip (readKept 621 1 []))) (.fork (.tip (readKept 363 1 [])) (.tip
  (readKept 877 1 [0x1f81505410103b4001])))) (.fork (.fork (.tip (readKept 223 1 [])) (.tip
  (readKept 744 1 [0x2081506c1010264001]))) (.tip (readKept 497 1 []))))) (.fork (.fork (.fork
  (.fork (.tip (readKept 45 1 [0xfc0800030001])) (.tip (readKept 593 1
  [0x1f812a3810102c803f026c702020508082040013e02081483810101dc004]))) (.fork (.tip (readKept 342 1
  [0x208150901010008001])) (.tip (readKept 845 1 [0x1f81505410101a8001])))) (.fork (.fork (.tip
  (readKept 187 1 [0x2081509010100ac001])) (.tip (readKept 711 1 [0x82052150404050010408000e4002])))
  (.tip (readKept 472 1 [])))) (.fork (.fork (.fork (.tip (readKept 115 1 [0x104080007c001])) (.tip
  (readKept 645 1 [0x2081509010102c8001]))) (.fork (.tip (readKept 397 1 [])) (.tip (readKept 901 1
  [0xfc0a43a08080f801f81486c10100f4002])))) (.fork (.fork (.tip (readKept 263 1 [])) (.tip (readKept
  778 1 [0x1040a43a08081b4020814874101031804102000bf01040951c08081420208148541010218005]))) (.tip
  (readKept 526 1 [0x104080015c001])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readKept 25 1
  [])) (.tip (readKept 575 1 [0x10408000bc001]))) (.fork (.tip (readKept 322 1 [0x1040800380001]))
  (.tip (readKept 826 1 [])))) (.fork (.fork (.tip (readKept 174 1 [0x1f81365410101f0001])) (.tip
  (readKept 694 1 [0x3f029070202045008204d950404050010408000fc003]))) (.tip (readKept 454 1
  [0x104080016c001])))) (.fork (.fork (.fork (.tip (readKept 107 1 [])) (.tip (readKept 630 1
  [0xfc08000a8001]))) (.fork (.tip (readKept 382 1 [])) (.tip (readKept 892 1 [])))) (.fork (.fork
  (.tip (readKept 242 1 [0x10408001ec001])) (.tip (readKept 761 1
  [0x1f81365410103ac03f026ca8202074007e0521d0454702040720082040019c0208148541010088005]))) (.tip
  (readKept 506 1 []))))) (.fork (.fork (.fork (.fork (.tip (readKept 67 1 [0x208150901010114001]))
  (.tip (readKept 607 1 []))) (.fork (.tip (readKept 351 1 [])) (.tip (readKept 859 1
  [0x1f813a5410101d8001])))) (.fork (.fork (.tip (readKept 205 1 [0xfc08000d0001])) (.tip (readKept
  728 1 []))) (.tip (readKept 485 1 [])))) (.fork (.fork (.fork (.tip (readKept 134 1
  [0x3f0290d820206a008204000dc02081483810100b4003])) (.tip (readKept 660 1 []))) (.fork (.tip
  (readKept 417 1 [])) (.tip (readKept 916 1 [0x20815054101006c001])))) (.fork (.fork (.tip
  (readKept 282 1 [0x3f0290e8202036007e05215040406a00fc080019c003])) (.tip (readKept 792 1
  [0x10408002a0001]))) (.tip (readKept 537 1 []))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readKept 16 1 [0x7e0521d040400b00fc080000c002])) (.tip (readKept 566 1
  [0x2081503810100e0001]))) (.fork (.tip (readKept 315 1 [])) (.tip (readKept 818 1
  [0x1f81509010103ac001])))) (.fork (.fork (.tip (readKept 163 1 [0x208150381010358001])) (.tip
  (readKept 686 1 [0x1f81509011d1c08101c80208150901010248002]))) (.fork (.tip (readKept 444 1
  [0x2081509010100d4001])) (.tip (readKept 931 1 [0xfc09d2a080804e01f813a6c101001c002]))))) (.fork
  (.fork (.fork (.tip (readKept 103 1 [])) (.tip (readKept 625 1 []))) (.fork (.tip (readKept 373 1
  [])) (.tip (readKept 886 1 [0x20815038101009c001])))) (.fork (.fork (.tip (readKept 232 1
  [0x2081507410101d8001])) (.tip (readKept 753 1 []))) (.tip (readKept 501 1 []))))) (.fork (.fork
  (.fork (.fork (.tip (readKept 56 1 [0x7e040009601f8148741010110002])) (.tip (readKept 601 1
  [0x2081503810101a4001]))) (.fork (.tip (readKept 347 1 [])) (.tip (readKept 854 1
  [0x208150541010218001])))) (.fork (.fork (.tip (readKept 196 1
  [0x10409d2a381810390041026ca82020648082040015e01f813a541010248004])) (.tip (readKept 720 1
  [0x208150381010004001]))) (.tip (readKept 478 1 [0x208150901010388001])))) (.fork (.fork (.fork
  (.tip (readKept 125 1 [0x1f8100047808204d8e040406200fc08000c8003])) (.tip (readKept 651 1 [])))
  (.fork (.tip (readKept 406 1 [])) (.tip (readKept 908 1 [0x8204d950404049010408000c4002]))))
  (.fork (.fork (.tip (readKept 272 1 [0xfc0800098001])) (.tip (readKept 786 1
  [0x3f020009d00fc0a42a08080aa02081486c1010120003]))) (.tip (readKept 533 1 [])))))) (.fork (.fork
  (.fork (.fork (.fork (.tip (readKept 34 1 [0x7e0521d040403700fc080004c002])) (.tip (readKept 585 1
  []))) (.fork (.tip (readKept 332 1 [])) (.tip (readKept 835 1
  [0x20810005c808204e9b040409901040a43a0808110020813a3810101d4004])))) (.fork (.fork (.tip (readKept
  179 1 [0x7e040019401f81365410102d4002])) (.tip (readKept 703 1
  [0x410290d823a381020290041020006501040a43608080ac02081485410100b0004]))) (.tip (readKept 464 1
  [])))) (.fork (.fork (.fork (.tip (readKept 111 1 [])) (.tip (readKept 638 1
  [0x1f8150901010278001]))) (.fork (.tip (readKept 388 1 [0x1f81509010100b4001])) (.tip (readKept
  897 1 [])))) (.fork (.fork (.tip (readKept 253 1 [])) (.tip (readKept 769 1 []))) (.tip (readKept
  515 1 [0xfc0800080001]))))) (.fork (.fork (.fork (.fork (.tip (readKept 78 1
  [0x7e040012201f8136381010160002])) (.tip (readKept 614 1
  [0x20810006980820520e04040c300fc0951c0808166020813a6c10102ac004]))) (.fork (.tip (readKept 355 1
  [])) (.tip (readKept 869 1 [])))) (.fork (.fork (.tip (readKept 214 1
  [0x8205228360c0819801f8150901010100002])) (.tip (readKept 734 1 []))) (.tip (readKept 492 1 []))))
  (.fork (.fork (.fork (.tip (readKept 144 1 [])) (.tip (readKept 668 1 [0x208136381010390001])))
  (.fork (.tip (readKept 426 1 [0x2081506c10100f0001])) (.tip (readKept 922 1 [])))) (.fork (.fork
  (.tip (readKept 292 1 [0x3f0290a8202071807e05215040408d01040800208003])) (.tip (readKept 800 1
  [0x82040012601f8148381010220002]))) (.tip (readKept 544 1 []))))))))))

/-- The pivots of step 20. -/
noncomputable def step20Pivots : Store Pivot :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 1 13 1 1 [] [0x1d03040800030001])) (.tip (readPivot 680 685 1 1 []
  [0x1b03040800ab0001]))) (.fork (.tip (readPivot 704 215 1 (-1) [] [])) (.tip (readPivot 73 152 1
  (-1) [] [0x410274d820219700820521d04041c2010409b1c080825401f8148381010130004])))) (.fork (.fork
  (.tip (readPivot 505 517 1 1 [] [0x1b03040800810001])) (.tip (readPivot 552 71 1 (-1)
  [0x2081363810101880410290e820202f008204e9b040403800fc08000c8004]
  [0x3605f8e02f820001180410274d822a3810200d00410290e822a3810200c40410290e82365410200ac00b,
  0x894e8182380bf040019001040a4363818105e003f0274d95060408c480608e030410001f92017e740bf,
  0xfc09b2a381810b9803e0274d8e060423100fc0a43a38181]))) (.fork (.tip (readPivot 249 874 1 1 [] []))
  (.tip (readPivot 320 324 1 (-1) []
  [0x3f0290a820218c007e0521d040420c480609b0304a81820c00286020812a381010350004]))))) (.fork (.fork
  (.fork (.tip (readPivot 903 541 1 (-1) [] [0x1b02fc0800870001])) (.tip (readPivot 588 77 1 (-1)
  [0x208136381010198001]
  [0x20812a6c70302092808205215046c70204067008204da41c0c08138900bf3605f8e02fc1800130004]))) (.fork
  (.tip (readPivot 490 495 1 (-1) [] [0xfc09b2a080856e0208148541010364002])) (.tip (readPivot 829
  723 1 (-1) [] [0x3f026ca8202160008204e9b040416501080a42a08081a801f813a5410102d0004])))) (.fork
  (.fork (.tip (readPivot 752 279 1 (-1) [] [0x1d02fc0800458001])) (.tip (readPivot 254 257 1 1
  [0x1040a41c080815601f813a6c1010248002] [0x7e04d9d2a0c0838e380bf0200100010409d486c1810344003])))
  (.tip (readPivot 547 550 1 (-1) [0x7e0520e040405e010409b1c080809401f8148741010114003]
  [0x89403f0274d8e060417800fc0a43a08a8e040811600fc0a42a3818100c403f026ca82483810200ac007,
  0x7e04d951c0c085c202081487411b2a0810480900c13a0609b02fc180]))))) (.fork (.fork (.fork (.fork (.tip
  (readPivot 362 61 1 (-1) [] [0x1d02fc08000f0001])) (.tip (readPivot 737 844 1 (-1) []
  [0x410274d8202176807e04d8e040424700fc09b2a080823602081485410100e4004]))) (.fork (.tip (readPivot
  298 301 1 1 [] [0x208148741010870001])) (.tip (readPivot 76 659 1 1 []
  [0xfc0a41c080838e02081363810104bc002])))) (.fork (.fork (.tip (readPivot 912 525 1 1
  [0x2081486c101006c001] [0x900c1360609503041800830001])) (.tip (readPivot 329 331 1 (-1) []
  [0x2802fc0800528001]))) (.fork (.tip (readPivot 866 451 1 (-1) [] [0x1b02fc0800708001])) (.tip
  (readPivot 779 782 1 1 []
  [0x4838101078c03f0274d8202097807e0520e04040a60104095363818101480410290e823638102001c008,
  0x410274a820217f807e0521b040421c00fc0a42a080841201f81]))))) (.fork (.fork (.fork (.tip (readPivot
  240 832 1 1 [] [0x1f81365410100c4001])) (.tip (readPivot 435 438 1 1
  [0xfc0a41c0808112020813654101013c002]
  [0x208148747030214b808204a9b1c0c0841e6c0c12a0608e02fc18006d4003]))) (.fork (.tip (readPivot 561
  666 1 (-1) [] [])) (.tip (readPivot 597 600 1 1
  [0x3f02907020206b00820520e04040c9010409d36080819001f813a5410102ac004]
  [0x20f1808204d9d1c0c0825e0210136541241c081018a01f813a907030205300820521d3638201001c008,
  0x410254e8e06042ff00f809b3a54181099d2017e740be3605f9502fc7017c14004ae020813a90703])))) (.fork
  (.fork (.tip (readPivot 116 567 1 (-1) [] [0x20812a3810100d0001])) (.tip (readPivot 812 815 1 (-1)
  [0x1f813a541010180001] [0x1503040800cb803f026ce9506042ac01040a43a541810414003]))) (.tip (readPivot
  291 321 1 1 [0xfc09b2a080809001f8148741010088002]
  [0x20814874d8302104808204d951c0c0838e900c1360609503041800500003])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 226 236 1 (-1) [] [0x1d02fc08003ac001])) (.tip (readPivot 823 201 1 (-1)
  [] [0x2402fc0800320001]))) (.fork (.tip (readPivot 52 55 1 1 [] [0x1f812a3810103e4001])) (.tip
  (readPivot 641 644 1 (-1) [0x7e0521d04040b2010409d2a080811a020813a381010230003]
  [0x4a803f0275215060412501040953a3818103d803f0290d823a54102033803f026ca823a381020284009,
  0x4197007e0521d046ca8204185a402fce817e380c1060028300fc0a43a08a8e040825200fc09d3654181,
  0x7e04d950474702])))) (.fork (.fork (.tip (readPivot 545 66 1 (-1) [] [0x1d02fc0800104001])) (.tip
  (readPivot 7 10 1 (-1) [] []))) (.fork (.tip (readPivot 563 565 1 (-1) [] [0x2802fc08008d0001]))
  (.tip (readPivot 99 102 1 1 [] [0x1f813654101001c001]))))) (.fork (.fork (.fork (.tip (readPivot
  374 377 1 (-1) [] [0x2402fc08005e0001])) (.tip (readPivot 876 358 1 1 [] [0x2403040800594001])))
  (.fork (.tip (readPivot 883 885 1 1 [] [0x2803040800dd0001])) (.tip (readPivot 70 131 1 1 []
  [0x3c02081487410103cc03f0274a820205f008404e8e040404f00fc09b2a080809201f813a6c10100a0008,
  0x3f02907020211600820521d04041ba01040951c08082])))) (.fork (.fork (.tip (readPivot 420 207 1 1 []
  [0x2403040800338001])) (.tip (readPivot 403 247 1 1 [] [0x24030408003d8001]))) (.tip (readPivot
  121 124 1 1 []
  [0x2081483810108d003f0290d82020dd007e04e9b040408701040951c080807201f81487410100a0005]))))) (.fork
  (.fork (.fork (.fork (.tip (readPivot 26 47 1 (-1) [] [0x1d02fc08000b8001])) (.tip (readPivot 190
  193 1 (-1) [] [0x10409d2a080855801f8148741010320002]))) (.fork (.tip (readPivot 418 204 1 1 []
  [0x1b0304080032c001])) (.tip (readPivot 391 394 1 1 []
  [0x4102907020214b807e0521d04041b5010409b1c080835001f813a6c1010664004])))) (.fork (.fork (.tip
  (readPivot 209 731 1 1 [] [])) (.tip (readPivot 653 655 1 1 [] [0x2803040800a38001]))) (.fork
  (.tip (readPivot 278 281 1 1 [] [0x7e04d95040430401040a43a080823601f813a3810102f8003])) (.tip
  (readPivot 79 100 1 1 []
  [0x41025470202141807e04e8e040426200fc0a43a08084a46c0bf2a0608e0304180018c004]))))) (.fork (.fork
  (.fork (.tip (readPivot 673 675 1 1 [] [0x2803040800a88001])) (.tip (readPivot 806 148 1 (-1)
  [0xfc09b1c080813201f813654101018c002]
  [0x2a6c70302065807e04d9d2a0c0817c380c10200093010409b2a08e8e040804f3605f8e02fc1000124009,
  0x820521b1c0c085da020812a6c7030208f008204e9b2a0c081f202081487411b2a08101e602081]))) (.fork (.tip
  (readPivot 735 738 1 (-1) [0x1f81486c1010060001]
  [0x1b03040800b84041026d2150604031010409b483818100ac003])) (.tip (readPivot 40 252 1 1 []
  [0x20812a381010d4803f02907020211d80820521d04041bf01040a43a080820a020813a541010284005])))) (.fork
  (.fork (.tip (readPivot 424 427 1 (-1) [] [0x1040a436080854a01f81487410107fc002])) (.tip
  (readPivot 860 862 1 (-1) [] [0x2802fc0800d74001]))) (.tip (readPivot 409 412 1 (-1) []
  [0x820521d0404374010409d36080856e0208148381010a88003]))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.tip (readPivot 340 343 1 1 [] [])) (.tip (readPivot 758 294 1 (-1) []
  [0x2402fc0800494001]))) (.fork (.tip (readPivot 795 141 1 (-1) [] [0x1d02fc0800230001])) (.tip
  (readPivot 147 150 1 (-1) [0xfc0800300001]
  [0x3f026ca820207b008204e9b04040a100fc0a43608081380208148381010130004])))) (.fork (.fork (.tip
  (readPivot 516 519 1 1 [] [0x1f8136541010870001])) (.tip (readPivot 827 830 1 1
  [0x1f8148541010248001] [0x2403040800cf403f0290d9506041c7010409b48541810344003]))) (.fork (.tip
  (readPivot 371 637 1 1 [] [0x2081486c10105e0001])) (.tip (readPivot 599 479 1 (-1) []
  [0x3f026ca820213b007e04e8e0404151010809b2a0920e04080ab010809b3a541810164004]))))) (.fork (.fork
  (.fork (.tip (readPivot 511 514 1 1 [] [])) (.tip (readPivot 684 687 1 1 []
  [0x10409b2a080838e01f81486c1010344002]))) (.fork (.tip (readPivot 770 773 1 1 []
  [0x1d03040800c10001])) (.tip (readPivot 467 471 1 (-1) []
  [0x41025470202106240304d8182540c106001d601040a43a08081a801f81485410102d0004])))) (.fork (.fork
  (.tip (readPivot 396 401 1 (-1) [] [0x1d02fc0800640001])) (.tip (readPivot 283 646 1 (-1) []
  [0x41025470202129007e052150404204010409d2a080824a01f8148381010320004]))) (.tip (readPivot 662 664
  1 (-1) [] [0x2802fc0800a5c001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 695 698 1 1 []
  [])) (.tip (readPivot 663 693 1 (-1) [] [0x7e0520e04042b700fc09b1c080854a020813a6c1010a88003])))
  (.fork (.tip (readPivot 366 635 1 1 [] [0x1f813a6c10105e0001])) (.tip (readPivot 872 181 1 1
  [0x2081365410102d4001] [0x7e04e9b2a0c0858001f8136541241c08102a2900c13606095030418002d0003]))))
  (.fork (.fork (.tip (readPivot 93 95 1 (-1) [] [0x2802fc0800178001])) (.tip (readPivot 408 410 1
  (-1) [] [0x2802fc0800664001]))) (.fork (.tip (readPivot 49 846 1 (-1) []
  [0x8205215040411b01040a43a080819601f81486c10100e4003])) (.tip (readPivot 305 307 1 (-1) []
  [0x2802fc08004c8001]))))) (.fork (.fork (.fork (.tip (readPivot 414 53 1 (-1) []
  [0x1d02fc08000d0001])) (.tip (readPivot 756 287 1 (-1) [0xfc0a43a08080d4020812a38101018c002]
  [0x2a3810203e52017e740bf04000cb010409d2a3818102f803f0254e8e060404f01040a43a6c18100e4007,
  0x2402fce817e540bf060011e00fc0a43a54181046c03f0274d82]))) (.fork (.tip (readPivot 682 210 1 (-1)
  [] [0x2402fc0800344001])) (.tip (readPivot 836 839 1 (-1) []
  [0x3f0274a82021a900820521d0404349010409b2a080850601f813a381010284004])))) (.fork (.fork (.tip
  (readPivot 330 335 1 (-1) [] [0x7e04d9504042a500fc09d2a08082a801f8148381010364003])) (.tip
  (readPivot 848 851 1 (-1) [0x8204e9b040408d00fc0a43a080810c020812a381010180003]
  [0x900bf3a05f9502fc1800d4803f0274a8e060432e00fc09b3a5418104a8003]))) (.tip (readPivot 323 328 1 1
  [] [0xfc0a43a080841e01f81365410106a0002])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readPivot
  94 97 1 (-1) [] [])) (.tip (readPivot 57 855 1 (-1) [] [0xfc0a436080840801f813a6c1010338002])))
  (.fork (.tip (readPivot 171 176 1 1 [] [0x208148381010178001])) (.tip (readPivot 772 775 1 (-1) []
  [0x20813a541010d4804102747020219700820521d040430b010409d360808254020813a381010284005])))) (.fork
  (.fork (.tip (readPivot 733 274 1 (-1) [] [0x1d02fc0800444001])) (.tip (readPivot 182 184 1 (-1)
  [] [0x2802fc08002dc001]))) (.fork (.tip (readPivot 749 810 1 1 [] [0x208148541010338001])) (.tip
  (readPivot 81 83 1 (-1) [] [0x2802fc0800148001]))))) (.fork (.fork (.fork (.tip (readPivot 28 50 1
  (-1) [] [0x2402fc08000c4001])) (.tip (readPivot 313 318 1 1 []
  [0x1040a42a080841e020813a381010178002]))) (.fork (.tip (readPivot 455 689 1 (-1) [] [])) (.tip
  (readPivot 161 164 1 1 []
  [0x20813a54101040003f026ca820206280820521d04040a600fc09d3638181001c004])))) (.fork (.fork (.tip
  (readPivot 676 678 1 1 [] [0x2803040800a94001])) (.tip (readPivot 556 133 1 (-1) []
  [0x5801f813a3810109480410274d820211d807e04a8e040412501040a41c08081ec0208136541010130006,
  0x1040a41c08085]))) (.tip (readPivot 230 233 1 1 [] [0x1f813a6c10106a0001]))))) (.fork (.fork
  (.fork (.fork (.tip (readPivot 264 269 1 1 [] [0x1d03040800430001])) (.tip (readPivot 303 727 1
  (-1) [] [0x1040a41c080858001f813a6c1010544002]))) (.fork (.tip (readPivot 431 443 1 (-1) []
  [0x1b02fc08006e8001])) (.tip (readPivot 760 763 1 1 [0x208148541010088001]
  [0x2403040800be803f0290d95060421c00fc09b48541810824003])))) (.fork (.fork (.tip (readPivot 507 522
  1 1 [0x2081486c1010088001] [0x1f813690a830210e1b02fc0800824002])) (.tip (readPivot 707 213 1 (-1)
  [0x2081486c10100b0001] [0x820521b2a0c08580900bf3605f9502fc1800350002]))) (.tip (readPivot 387 136
  1 1 [0x2081483810100b4001] [0x1f81485470302176807e04e9b04907020411a0e02fc080021c003])))) (.fork
  (.fork (.fork (.tip (readPivot 364 367 1 1 [0x2081486c1010044001]
  [0x6c0bf020016e01040a43608a8e04080f0010409b4838181008c003])) (.tip (readPivot 549 639 1 (-1) []
  [0x68020813a3810108b003f0290702020dd008204a8e040411b00fc0a41c08081e601f814874101013c007,
  0x8204d950404247010409b1c08084]))) (.fork (.tip (readPivot 35 38 1 (-1) []
  [0x1040951c080806202081365410100ac002])) (.tip (readPivot 790 793 1 (-1) [0x208136541010238001]
  [0x2402fcd817e540bf0600318010409b2a0920e04082c000fc09d36541810544003])))) (.fork (.fork (.tip
  (readPivot 450 453 1 1 [] [0x1f8136381010870001])) (.tip (readPivot 126 129 1 1 []
  [0xe601f812a38101032c03f0274a820205f007e04d95040409301040a436080810e020813a38101013c007,
  0x820521d04041ba01040a43a08081]))) (.tip (readPivot 581 584 1 1
  [0xfc0a41c08080d20208148741010144002]
  [0x1f81487411b1c0810608900bf3a05f8e02fc180091c03f026ca82483810203cc003])))))))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 718 721 1 (-1) [] [])) (.tip (readPivot 740
  743 1 (-1) [0x208148741010060001]
  [0x2fce817e6c0bf06002e600fc0a43a6c1810b8403f0290e82365410200c403f0290e82363810200ac004, 0x24])))
  (.fork (.tip (readPivot 747 750 1 1 [] [0x2403040800bb4001])) (.tip (readPivot 145 162 1 1
  [0x20813a6c1010300001]
  [0x36060820019700820521d360c0838402081367470302095240304080028403f0274d8248381020130005,
  0x740c1])))) (.fork (.fork (.tip (readPivot 509 512 1 (-1) [] [0x2402fc08007fc001])) (.tip
  (readPivot 564 670 1 1 [] [0x41026c70202129007e04e8e040423b01040a41c080837e0208148381010414004])))
  (.fork (.tip (readPivot 273 276 1 (-1) []
  [0x1f8148741010b84041026c70202120007e04d95040411600fc09d1c0808118020813a5410100d0005])) (.tip
  (readPivot 166 169 1 (-1) []
  [0x3a5410105940410290702020a8808204ea41c0c081cc01f81365410102d003f0290e82365410202ac008,
  0x820521b1c0c0851c020813690a83020eb008204ea4360c0830e02081]))))) (.fork (.fork (.fork (.tip
  (readPivot 17 429 1 1 [] [0x20812a3810103c0001])) (.tip (readPivot 590 80 1 (-1)
  [0x208136381010160001] [0x7e0521d046c7020411a1d02fcd817e380bf060004f010409b3a3818100a0003])))
  (.fork (.tip (readPivot 576 579 1 1 [] [])) (.tip (readPivot 5 8 1 1 [] [0x240304080001c001]))))
  (.fork (.fork (.tip (readPivot 907 910 1 1 [] [0x2403040800e34001])) (.tip (readPivot 256 259 1
  (-1) [] [0xfc0a42a08082ca020813a6c1010350002]))) (.tip (readPivot 560 562 1 1 []
  [0x28030408008c4001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 540 543 1 (-1) [] []))
  (.tip (readPivot 654 657 1 1 [] [0x1f813a381010a5c001]))) (.fork (.tip (readPivot 337 921 1 (-1)
  [] [0x208136541010e34001])) (.tip (readPivot 814 477 1 1 []
  [0x820521d04041e3010409d36080838e0208136541010314003])))) (.fork (.fork (.tip (readPivot 60 63 1 1
  [] [0x3f0290e82020b7008204a8e040411100fc09d1c08080e80208136381010104004])) (.tip (readPivot 357
  360 1 1 [] [0x1040a43608e9504081b500fc09d360920e040814a00fc09d365418102dc003]))) (.fork (.tip
  (readPivot 43 602 1 1 [] [])) (.tip (readPivot 457 459 1 (-1) [] [0x2802fc0800728001]))))) (.fork
  (.fork (.fork (.tip (readPivot 266 44 1 1 [] [0x24030408000ac001])) (.tip (readPivot 742 745 1 1
  [] [0x7e0521b04042ed00fc09b2a08081960208136381010124003]))) (.fork (.tip (readPivot 570 572 1 1 []
  [0x28030408008ec001])) (.tip (readPivot 767 927 1 1 []
  [0x36381020a380410290702020b2807e04e95040415101040a43a5418103980410274d822a381020164005,
  0x3f0274a82])))) (.fork (.fork (.tip (readPivot 216 218 1 1 [] [0x2803040800364001])) (.tip
  (readPivot 834 837 1 1 [0x8204e9b040409901040a43a0808110020813a3810101d4003]
  [0x6040f900fc09b3a54181032c041026ca823a3810202f8041026ce8e060404901040a43a5418100e400a,
  0x7e380bf040030400fc0a43a08d8e040824700fc09b3a54181047803f0290e823654102046c03f0254e8e,
  0x900c13605f8e02fc1800d10e81]))) (.tip (readPivot 306 311 1 (-1) [] [])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readPivot 20 33 1 (-1) [] [0x1d02fc0800080001])) (.tip (readPivot 870 468 1
  (-1) [] [0x1502fc080074c001]))) (.fork (.tip (readPivot 65 68 1 (-1) []
  [0xfc09b2a0808480020812a381010458002])) (.tip (readPivot 709 712 1 1 [0x1f8136541010100001]
  [0x900c1360609503041800b1c001])))) (.fork (.fork (.tip (readPivot 677 716 1 1 []
  [0xfc09d3608087240208148381010b38002])) (.tip (readPivot 156 159 1 1 []
  [0x3f026ca820219e807e0521b04041c701040a41c080825e01f8148541010344004]))) (.fork (.tip (readPivot
  702 705 1 (-1) [0x1040a43608080ac02081485410100b0002] [0x900c1360609503041800b00001])) (.tip
  (readPivot 312 314 1 1 [] [0x28030408004e4001]))))) (.fork (.fork (.fork (.tip (readPivot 913 915
  1 (-1) [] [0x2802fc0800e48001])) (.tip (readPivot 261 878 1 1 [] [0x1f813a6c1010344001]))) (.fork
  (.tip (readPivot 206 725 1 1 [] [0x20813a6c1010824001])) (.tip (readPivot 88 90 1 1 []
  [0x2803040800164001])))) (.fork (.fork (.tip (readPivot 442 445 1 (-1) [] [0x1f812a381010810001]))
  (.tip (readPivot 483 880 1 (-1) [] [0xfc09d36080858001f8148381010544002]))) (.tip (readPivot 140
  143 1 1 [] [0x7e04e8e040430400fc09d2a08081f202081365410102f8003]))))) (.fork (.fork (.fork (.fork
  (.tip (readPivot 228 241 1 (-1) [] [0x2402fc08003c0001])) (.tip (readPivot 203 788 1 1 []
  [0x3f025470202156007e0521d040420400fc09b2a080825401f81486c1010338004]))) (.fork (.tip (readPivot
  422 425 1 1 [] [0x24030408006a0001])) (.tip (readPivot 229 231 1 1 [] [0x2803040800398001]))))
  (.fork (.fork (.tip (readPivot 376 389 1 (-1) [] [])) (.tip (readPivot 799 842 1 1 []
  [0x2403040800d24001]))) (.fork (.tip (readPivot 381 122 1 1 [0x1f8148381010128001]
  [0x2081485470302170808204e9b0490702040bc0e02fc08001e4003])) (.tip (readPivot 447 895 1 (-1)
  [0x1040800254001]
  [0xfc0951c080841202081486c101074c03f0290e8202080007e0521504040a601040a436381810148005]))))) (.fork
  (.fork (.fork (.tip (readPivot 339 341 1 1 [] [0x2803040800550001])) (.tip (readPivot 302 304 1
  (-1) [] [0x2802fc08004bc001]))) (.fork (.tip (readPivot 905 338 1 (-1)
  [0xfc0a42a080803602081486c1010024002] [0x7c04da42a0c08418900c1360609503041800544002])) (.tip
  (readPivot 154 392 1 1 [0x20813654101035c001]
  [0x2081487411b2a08103ac900c136060950304180061c041026ca8248381020164003])))) (.fork (.fork (.tip
  (readPivot 437 440 1 (-1) [] [0x1f81363810107fc001])) (.tip (readPivot 868 484 1 (-1)
  [0xfc0a42a080812a01f81486c10100f8002]
  [0x6001e3010409b4854181074c041027521b06041c7010409d485418104000410274d8248541020344006,
  0x208136907030210e240304d8182540c1]))) (.tip (readPivot 554 557 1 1 [0x1f81363810100b4001]
  [0x8204d951c0c085da020813a6c7030211a240304d8182380c1060022c010409b4838181021c004]))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.tip (readPivot 3 18 1 1 [] [0x2403040800044001])) (.tip
  (readPivot 808 157 1 (-1) [0x208148381010198001]
  [0x208136541241c081024a020812a90703020670e03040800270003]))) (.fork (.tip (readPivot 46 30 1 1 []
  [0x410254702020c8008204e95040411600fc09d36080806801f81487410100c4004])) (.tip (readPivot 246 620 1
  (-1) [] [0x410290a820219e808204e9b040410001040a43608081a201f813a541010314004])))) (.fork (.fork
  (.tip (readPivot 527 530 1 (-1) [] [0x10409b2a08083fe0208148541010550002])) (.tip (readPivot 861
  864 1 (-1) [] [0x3f0290702021ba008204e9b04042a500fc09d1c080854401f81486c10107fc004]))) (.fork
  (.tip (readPivot 400 825 1 (-1) [] [0xfc09d3608081f2020813a5410102f8002])) (.tip (readPivot 286
  289 1 (-1) [0x1040800234001]
  [0x20813a6c1010d4803f0274a8202141807e05215040412501040951c08081ec01f81486c1010338005]))))) (.fork
  (.fork (.fork (.tip (readPivot 22 36 1 (-1) [] [0x2402fc080008c001])) (.tip (readPivot 797 802 1 1
  [0x1f8148381010220001]
  [0xc8403f0274d8248381020bb40410290d8e0604247010409b2a0920e040811b00fc095483818100e4005,
  0xe02fc080]))) (.fork (.tip (readPivot 821 191 1 (-1) [] [0x1d02fc08002f8001])) (.tip (readPivot
  613 616 1 1 [0x820520e04040c300fc0951c0808166020813a6c10102ac003]
  [0x8001f81365470302097808204da41c0c081a201f813a541241c081018a01f8136541243a38182001c007,
  0x10409d2a381810be8e81826c0c12a06083001338082052151c0c082])))) (.fork (.fork (.tip (readPivot 405
  250 1 1 [] [0x1d030408003e4001])) (.tip (readPivot 293 648 1 (-1) []
  [0x820520e040433d00fc0a42a080828002081365410104bc003]))) (.tip (readPivot 784 299 1 (-1) []
  [0x1b02fc08004a8001]))))) (.fork (.fork (.fork (.fork (.tip (readPivot 12 15 1 (-1) []
  [0x41025470202075808204e9b040403c010409b1c080804001f8148741010044004])) (.tip (readPivot 135 138 1
  (-1) [] [0x3f0290d8202156007e04e9b04041bf00fc0951c080819c01f8148541010270004]))) (.fork (.tip
  (readPivot 416 58 1 (-1) [0x208148741010110001] [0x7e0521d04547020407c9d030408000e4002])) (.tip
  (readPivot 82 87 1 (-1) [] [0x208136541010a38001])))) (.fork (.fork (.tip (readPivot 183 188 1
  (-1) [] [0x208148381010550001])) (.tip (readPivot 571 891 1 1 [] []))) (.fork (.tip (readPivot 89
  92 1 1 [] [0x20813a541010178001])) (.tip (readPivot 841 819 1 (-1) []
  [0x210480820521d046ca820409900820520e04040a601040953638181014803f0290e823638102001c008,
  0x7e04e9504042ff00fc09b2a08085f4020813a38101095c0410290a82]))))) (.fork (.fork (.fork (.tip
  (readPivot 521 917 1 (-1) [] [])) (.tip (readPivot 801 804 1 (-1) []
  [0x410290d82020e1008205215040410500fc09b2a080819001f813a6c1010270004]))) (.fork (.tip (readPivot
  700 456 1 1 [] [0x1b0304080071c001])) (.tip (readPivot 489 491 1 (-1) [] [0x2802fc08007a8001]))))
  (.fork (.fork (.tip (readPivot 369 372 1 1 [0x1f8148741010044001]
  [0x304e81826c0c1060017301040a43a6c18105b803f0290e822a3810203c003f0290e823638102008c004, 0x24]))
  (.tip (readPivot 850 853 1 1 [] [0x820521d0404209010409d36080828001f812a381010400003]))) (.tip
  (readPivot 398 244 1 1 [] [0x24030408003cc001])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readPivot 217 220 1 1 [] [])) (.tip (readPivot 586 74 1 (-1)
  [0xfc09d3608080ea02081487410101a4002]
  [0x8e020813a6ca830207c80820521d046ca8204079807e04d9d2a0c0817c900bf3a05f8e02fc1800124006,
  0x20813a6c7030218200820521d1c0c084]))) (.fork (.tip (readPivot 268 271 1 (-1) []
  [0x3f027470202120007e04d950404190010409d36080811801f81487410100ac004])) (.tip (readPivot 817 167 1
  (-1) [0x2081486c10100f8001]
  [0x7e04da41c0c08438900bf3605f82000f1807e04da42a0c083a601f813a90d83020e3a402fc0800298005, 0x0]))))
  (.fork (.fork (.tip (readPivot 884 887 1 1 [] [0x1040a41c0808724020813a6c1010b38002])) (.tip
  (readPivot 200 633 1 (-1) [] [0x10409d2a080867a01f814854101074c002]))) (.fork (.tip (readPivot 754
  284 1 (-1) [] [0x2402fc080046c001])) (.tip (readPivot 608 611 1 (-1)
  [0x3f025470202071808204e9b04040dc010409d2a080811801f81487410101dc004]
  [0x2a3810208100410290e9b06041bf00fc09b2a3818104a80410290a8e06041254805f8e02fc10003d800b,
  0x6042833a05f1b02fca817e380bf080026200fc0a43a38181094803f0274d82483810208ec03f0290e82,
  0x3f0274d95060432e3a0608e02fc1000ab00420274a8e]))))) (.fork (.fork (.fork (.tip (readPivot 235 238
  1 1 [] [0x7e04d8e040410c01040a43a08081e001f81365410100b8003])) (.tip (readPivot 407 262 1 1 []
  [0x2403040800414001]))) (.fork (.tip (readPivot 524 528 1 1 []
  [0x1040a42a080871a900bf3605f9502fc180083c002])) (.tip (readPivot 458 463 1 (-1) []
  [0x1040a43a08083ac0208148381010164002])))) (.fork (.fork (.tip (readPivot 32 24 1 1 []
  [0x2081365410104300410274d820203a007e04e8e040404101040951c080805c020814874101008c005])) (.tip
  (readPivot 583 604 1 1 [] [0x3f026c702021a4807e04d95040425201040a41c080838401f813a381010130004])))
  (.tip (readPivot 243 618 1 (-1) [] []))))) (.fork (.fork (.fork (.fork (.tip (readPivot 717 719 1
  (-1) [] [0x2802fc0800b38001])) (.tip (readPivot 385 127 1 1 [0x7e04d8e0404062010408000c8002]
  [0x8204d951c0c085cc020813a6c703021189d02fcd8182080032001f81486c703020bc0e02fc08001f8005, 0x0])))
  (.fork (.tip (readPivot 470 475 1 1 [] [])) (.tip (readPivot 765 768 1 1
  [0x1040a42a080817601f812a3810102ac002]
  [0x380c102002ff010409d485418108240410274d8248541020500003])))) (.fork (.fork (.tip (readPivot 574
  577 1 (-1) [] [0x1d02fc0800900001])) (.tip (readPivot 195 198 1 1 [0x1f813a541010248001]
  [0x1f813a6ca83020e380820521b0474a8204068a403040800314003]))) (.tip (readPivot 433 448 1 (-1)
  [0x2081486c10100d4001] [0x1f81486c1151c0810408020813690a83020e11b030408006fc003])))) (.fork (.fork
  (.fork (.tip (readPivot 379 117 1 1 [] [0x1d030408001d0001])) (.tip (readPivot 592 595 1 (-1)
  [0x2081483810101dc001] [0xe03040800948041026d20e060410500fc09548381810320003]))) (.fork (.tip
  (readPivot 119 41 1 1 [0x1f812a381010110001]
  [0x1c0c08608540c11c060820007c808204e9b045470204065807e0521d04547020401ca4030408000a0005,
  0x8204e95])) (.tip (readPivot 170 172 1 1 [] [0x28030408002ac001])))) (.fork (.fork (.tip
  (readPivot 691 696 1 (-1) [] [0x2402fc0800adc001])) (.tip (readPivot 777 780 1 (-1)
  [0x1040951c08081420208148541010218002]
  [0x60425200fc0953a3818108ec03f026d21506042040104095483818106fc03f0274d8248541020338008,
  0x8204ea42a0c086a4540c11c06082001a49503040800c2c0410254d8e]))) (.tip (readPivot 629 631 1 1 []
  [0x28030408009d8001])))))))))

/-- The step that scans crossing 20. -/
noncomputable def step20 : Step where
  points := [38, 41]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1d52a1304])) (.tip ([0x2852a1304]))) (.fork (.tip ([0x2452a1304])) (.tip
    ([0xe52a1304])))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0x2452a1304])))) (.fork (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0x2452a1304]))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x1552a1304]))) (.tip
    ([0x2452a1304]))))) (.fork (.fork (.fork (.fork (.tip ([0xe52a1304])) (.tip ([0x2452a1304])))
    (.fork (.tip ([0x2452a1304])) (.tip ([0x2452a1304])))) (.fork (.fork (.tip ([0x2452a1304]))
    (.tip ([0x2452a1304]))) (.tip ([0x2452a1304])))) (.fork (.fork (.fork (.tip ([0x2452a1304]))
    (.tip ([0x2852a1304]))) (.tip ([0x2852a1304]))) (.fork (.fork (.tip ([0x2452a1304])) (.tip
    ([0x2852a1304]))) (.tip ([0x1d52a1304])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d52a1304])) (.tip ([0x2452a1304]))) (.fork (.tip ([0x2452a1304])) (.tip ([0x1552a1304]))))
    (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2852a1304]))) (.tip ([0x2452a1304])))) (.fork
    (.fork (.fork (.tip ([0x1d52a1304])) (.tip ([0x1b52a1304]))) (.tip ([0x2452a1304]))) (.fork
    (.fork (.tip ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2452a1304]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2852a1304]))) (.tip ([0x2852a1304]))) (.fork
    (.fork (.tip ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2852a1304])))) (.fork (.fork
    (.fork (.tip ([0xe52a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2852a1304]))) (.fork (.fork (.tip
    ([0x2452a1304])) (.tip ([0x1552a1304]))) (.tip ([0x2452a1304]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1d52a1304])) (.tip ([0xe52a1304]))) (.fork (.tip ([0x1552a1304])) (.tip
    ([0x1b52a1304])))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2852a1304]))) (.tip
    ([0xe52a1304])))) (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0x2452a1304]))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x1d52a1304]))) (.tip
    ([0x1d52a1304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2852a1304])))
    (.tip ([0x1d52a1304]))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0x2452a1304])))) (.fork (.fork (.fork (.tip ([0xe52a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0x2452a1304]))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x1552a1304]))) (.tip
    ([0x2852a1304])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip
    ([0x1b52a1304]))) (.fork (.tip ([0x2452a1304])) (.tip ([0x2452a1304])))) (.fork (.fork (.tip
    ([0xe52a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2852a1304])))) (.fork (.fork (.fork (.tip
    ([0x2452a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2452a1304]))) (.fork (.fork (.tip
    ([0x2452a1304])) (.tip ([0x1552a1304]))) (.tip ([0x2852a1304]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2452a1304]))) (.fork (.fork (.tip
    ([0x1d52a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2852a1304])))) (.fork (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x1b52a1304]))) (.tip ([0x2452a1304]))) (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0xe52a1304]))) (.tip ([0xe52a1304])))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2852a1304]))) (.fork (.tip
    ([0x2852a1304])) (.tip ([0xe52a1304])))) (.fork (.fork (.tip ([0x2852a1304])) (.tip
    ([0x2452a1304]))) (.tip ([0x2852a1304])))) (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip
    ([0x2452a1304]))) (.tip ([0xe52a1304]))) (.fork (.fork (.tip ([0x2852a1304])) (.tip
    ([0x2852a1304]))) (.tip ([0x2852a1304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2852a1304]))
    (.tip ([0x1d52a1304]))) (.tip ([0x2852a1304]))) (.fork (.fork (.tip ([0x2852a1304])) (.tip
    ([0x1d52a1304]))) (.tip ([0x2452a1304])))) (.fork (.fork (.fork (.tip ([0xe52a1304])) (.tip
    ([0xe52a1304]))) (.tip ([0x1b52a1304]))) (.fork (.fork (.tip ([0x2452a1304])) (.tip
    ([0x1b52a1304]))) (.tip ([0x2452a1304])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2452a1304])) (.tip ([0xe52a1304]))) (.fork (.tip ([0x2852a1304])) (.tip ([0x1552a1304]))))
    (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2452a1304])))) (.fork
    (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2852a1304]))) (.tip ([0xe52a1304]))) (.fork
    (.fork (.tip ([0x2852a1304])) (.tip ([0x1552a1304]))) (.tip ([0x1d52a1304]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x1d52a1304]))) (.tip ([0x2852a1304]))) (.fork
    (.fork (.tip ([0x2452a1304])) (.tip ([0x1d52a1304]))) (.tip ([0x2852a1304])))) (.fork (.fork
    (.fork (.tip ([0xe52a1304])) (.tip ([0x1b52a1304]))) (.tip ([0x2852a1304]))) (.fork (.fork (.tip
    ([0x2452a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2452a1304]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2452a1304]))) (.fork (.tip ([0x2852a1304])) (.tip
    ([0x2452a1304])))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2852a1304]))) (.tip
    ([0x2452a1304])))) (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2852a1304]))) (.tip
    ([0x2452a1304]))) (.fork (.fork (.tip ([0xe52a1304])) (.tip ([0x1d52a1304]))) (.tip
    ([0x2852a1304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2452a1304])))
    (.tip ([0x2852a1304]))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0xe52a1304]))) (.tip
    ([0x2852a1304])))) (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x1552a1304]))) (.tip
    ([0x2852a1304]))) (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x1552a1304]))) (.tip
    ([0x2452a1304])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2852a1304])) (.tip
    ([0x1d52a1304]))) (.fork (.tip ([0x2452a1304])) (.tip ([0x2452a1304])))) (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2452a1304])))) (.fork (.fork (.fork (.tip
    ([0x2452a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2452a1304]))) (.fork (.fork (.tip
    ([0x2452a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2452a1304]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2852a1304])) (.tip ([0x2852a1304]))) (.tip ([0x1b52a1304]))) (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x1d52a1304]))) (.tip ([0x2452a1304])))) (.fork (.fork (.fork (.tip
    ([0x2452a1304])) (.tip ([0x2852a1304]))) (.tip ([0x2852a1304]))) (.fork (.fork (.tip
    ([0x2452a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2452a1304]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2452a1304]))) (.fork (.tip
    ([0x2452a1304])) (.tip ([0xe52a1304])))) (.fork (.fork (.tip ([0xe52a1304])) (.tip
    ([0x1552a1304]))) (.tip ([0x2452a1304])))) (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip
    ([0x2852a1304]))) (.tip ([0x2852a1304]))) (.fork (.fork (.tip ([0x2452a1304])) (.tip
    ([0x2452a1304]))) (.tip ([0x2452a1304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2852a1304]))
    (.tip ([0x2452a1304]))) (.fork (.tip ([0x2452a1304])) (.tip ([0xe52a1304])))) (.fork (.fork
    (.tip ([0x2852a1304])) (.tip ([0x2852a1304]))) (.tip ([0x2452a1304])))) (.fork (.fork (.fork
    (.tip ([0x2852a1304])) (.tip ([0xe52a1304]))) (.tip ([0x1b52a1304]))) (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2852a1304])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x2452a1304])) (.tip ([0x2852a1304]))) (.fork (.tip ([0x2852a1304])) (.tip
    ([0x2852a1304])))) (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0x2852a1304])))) (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0x2852a1304]))) (.fork (.fork (.tip ([0xe52a1304])) (.tip ([0x1552a1304]))) (.tip
    ([0x2852a1304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x1d52a1304])))
    (.tip ([0x2452a1304]))) (.fork (.fork (.tip ([0xe52a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0x2452a1304])))) (.fork (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2852a1304]))) (.tip
    ([0x2452a1304]))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0x2852a1304]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2852a1304])) (.tip
    ([0xe52a1304]))) (.fork (.tip ([0x2452a1304])) (.tip ([0x2452a1304])))) (.fork (.fork (.tip
    ([0xe52a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2452a1304])))) (.fork (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2852a1304]))) (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x2852a1304]))) (.tip ([0x2452a1304]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2452a1304]))) (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x2852a1304]))) (.tip ([0x2452a1304])))) (.fork (.fork (.fork (.tip
    ([0x2452a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2452a1304]))) (.fork (.fork (.tip
    ([0x1552a1304])) (.tip ([0x2452a1304]))) (.tip ([0xe52a1304])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x2452a1304])) (.tip ([0x2452a1304]))) (.fork (.tip ([0x2452a1304])) (.tip
    ([0x2452a1304])))) (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x1b52a1304]))) (.tip
    ([0xe52a1304])))) (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2852a1304]))) (.tip
    ([0x1b52a1304]))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x1552a1304]))) (.tip
    ([0xe52a1304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2852a1304])))
    (.tip ([0x2452a1304]))) (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0x1552a1304])))) (.fork (.fork (.fork (.tip ([0xe52a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0x2852a1304]))) (.fork (.fork (.tip ([0x1d52a1304])) (.tip ([0xe52a1304]))) (.tip
    ([0x2452a1304])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2852a1304]))
    (.tip ([0xe52a1304]))) (.fork (.tip ([0x2852a1304])) (.tip ([0xe52a1304])))) (.fork (.fork (.tip
    ([0xe52a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2852a1304])))) (.fork (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0x1d52a1304]))) (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x1b52a1304]))) (.tip ([0x2452a1304]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0xe52a1304]))) (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0x1b52a1304])))) (.fork (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x1552a1304]))) (.tip ([0x1b52a1304]))) (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0x2452a1304])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1d52a1304])) (.tip ([0x2452a1304]))) (.fork (.tip ([0x2452a1304])) (.tip
    ([0x1552a1304])))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2852a1304]))) (.tip
    ([0x2452a1304])))) (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x1552a1304]))) (.tip
    ([0x1d52a1304]))) (.fork (.fork (.tip ([0x1d52a1304])) (.tip ([0x2852a1304]))) (.tip
    ([0x2852a1304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2452a1304])))
    (.tip ([0x1d52a1304]))) (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2852a1304]))) (.tip
    ([0x2852a1304])))) (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x2852a1304]))) (.tip
    ([0x2852a1304]))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2852a1304]))) (.tip
    ([0x2852a1304]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2852a1304])) (.tip
    ([0x2452a1304]))) (.fork (.tip ([0x2452a1304])) (.tip ([0x2852a1304])))) (.fork (.fork (.tip
    ([0xe52a1304])) (.tip ([0x1d52a1304]))) (.tip ([0x2452a1304])))) (.fork (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0xe52a1304]))) (.tip ([0x1d52a1304]))) (.fork (.fork (.tip
    ([0x2452a1304])) (.tip ([0x2852a1304]))) (.tip ([0xe52a1304]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0x1b52a1304]))) (.fork (.fork (.tip
    ([0x2452a1304])) (.tip ([0x1b52a1304]))) (.tip ([0x1b52a1304])))) (.fork (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x1d52a1304]))) (.tip ([0xe52a1304]))) (.fork (.fork (.tip
    ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip ([0x1d52a1304])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x2852a1304])) (.tip ([0x2852a1304]))) (.fork (.tip ([0x2452a1304])) (.tip
    ([0x2452a1304])))) (.fork (.fork (.tip ([0xe52a1304])) (.tip ([0x1552a1304]))) (.tip
    ([0x2452a1304])))) (.fork (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0x2452a1304]))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x1552a1304]))) (.tip
    ([0x2852a1304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x1b52a1304])))
    (.tip ([0x2452a1304]))) (.fork (.fork (.tip ([0x1d52a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0x2452a1304])))) (.fork (.fork (.fork (.tip ([0x2452a1304])) (.tip ([0x1d52a1304]))) (.tip
    ([0xe52a1304]))) (.fork (.fork (.tip ([0x2852a1304])) (.tip ([0x2452a1304]))) (.tip
    ([0xe52a1304])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x1d52a5304])) (.tip ([0x2952a5304]))) (.fork (.tip ([0x2452a5304])) (.tip ([0xe52a5304]))))
    (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304])))) (.fork
    (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304]))) (.fork
    (.fork (.tip ([0x2952a5304])) (.tip ([0x1552a5304]))) (.tip ([0x2452a5304]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xe52a5304])) (.tip ([0x2452a5304]))) (.fork (.tip ([0x2452a5304])) (.tip
    ([0x2452a5304])))) (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2452a5304]))) (.tip
    ([0x2452a5304])))) (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2952a5304]))) (.tip
    ([0x2952a5304]))) (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2952a5304]))) (.tip
    ([0x1d52a5304])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x1d52a5304])) (.tip
    ([0x2452a5304]))) (.fork (.tip ([0x2452a5304])) (.tip ([0x1552a5304])))) (.fork (.fork (.tip
    ([0x2452a5304])) (.tip ([0x2952a5304]))) (.tip ([0x2452a5304])))) (.fork (.fork (.fork (.tip
    ([0x1d52a5304])) (.tip ([0x1b52a5304]))) (.tip ([0x2452a5304]))) (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2952a5304])) (.tip ([0x2952a5304]))) (.tip ([0x2952a5304]))) (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2952a5304])))) (.fork (.fork (.fork (.tip
    ([0xe52a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2952a5304]))) (.fork (.fork (.tip
    ([0x2452a5304])) (.tip ([0x1552a5304]))) (.tip ([0x2452a5304]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x1d52a5304])) (.tip ([0xe52a5304]))) (.fork (.tip ([0x1552a5304])) (.tip
    ([0x1b52a5304])))) (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2952a5304]))) (.tip
    ([0xe52a5304])))) (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2452a5304]))) (.tip
    ([0x2452a5304]))) (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x1d52a5304]))) (.tip
    ([0x1d52a5304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2952a5304])))
    (.tip ([0x1d52a5304]))) (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip
    ([0x2452a5304])))) (.fork (.fork (.fork (.tip ([0xe52a5304])) (.tip ([0x2452a5304]))) (.tip
    ([0x2452a5304]))) (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x1552a5304]))) (.tip
    ([0x2952a5304])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip
    ([0x1b52a5304]))) (.fork (.tip ([0x2452a5304])) (.tip ([0x2452a5304])))) (.fork (.fork (.tip
    ([0xe52a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2952a5304])))) (.fork (.fork (.fork (.tip
    ([0x2452a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304]))) (.fork (.fork (.tip
    ([0x2452a5304])) (.tip ([0x1552a5304]))) (.tip ([0x2952a5304]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304]))) (.fork (.fork (.tip
    ([0x1d52a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2952a5304])))) (.fork (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x1b52a5304]))) (.tip ([0x2452a5304]))) (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0xe52a5304]))) (.tip ([0xe52a5304])))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2952a5304]))) (.fork (.tip
    ([0x2952a5304])) (.tip ([0xe52a5304])))) (.fork (.fork (.tip ([0x2952a5304])) (.tip
    ([0x2452a5304]))) (.tip ([0x2952a5304])))) (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip
    ([0x2452a5304]))) (.tip ([0xe52a5304]))) (.fork (.fork (.tip ([0x2952a5304])) (.tip
    ([0x2952a5304]))) (.tip ([0x2952a5304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2952a5304]))
    (.tip ([0x1d52a5304]))) (.tip ([0x2952a5304]))) (.fork (.fork (.tip ([0x2952a5304])) (.tip
    ([0x1d52a5304]))) (.tip ([0x2452a5304])))) (.fork (.fork (.fork (.tip ([0xe52a5304])) (.tip
    ([0xe52a5304]))) (.tip ([0x1b52a5304]))) (.fork (.fork (.tip ([0x2452a5304])) (.tip
    ([0x1b52a5304]))) (.tip ([0x2452a5304])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2452a5304])) (.tip ([0xe52a5304]))) (.fork (.tip ([0x2952a5304])) (.tip ([0x1552a5304]))))
    (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304])))) (.fork
    (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2952a5304]))) (.tip ([0xe52a5304]))) (.fork
    (.fork (.tip ([0x2952a5304])) (.tip ([0x1552a5304]))) (.tip ([0x1d52a5304]))))) (.fork (.fork
    (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x1d52a5304]))) (.tip ([0x2952a5304]))) (.fork
    (.fork (.tip ([0x2452a5304])) (.tip ([0x1d52a5304]))) (.tip ([0x2952a5304])))) (.fork (.fork
    (.fork (.tip ([0xe52a5304])) (.tip ([0x1b52a5304]))) (.tip ([0x2952a5304]))) (.fork (.fork (.tip
    ([0x2452a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304]))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2452a5304]))) (.fork (.tip ([0x2952a5304])) (.tip
    ([0x2452a5304])))) (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2952a5304]))) (.tip
    ([0x2452a5304])))) (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2952a5304]))) (.tip
    ([0x2452a5304]))) (.fork (.fork (.tip ([0xe52a5304])) (.tip ([0x1d52a5304]))) (.tip
    ([0x2952a5304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2452a5304])))
    (.tip ([0x2952a5304]))) (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0xe52a5304]))) (.tip
    ([0x2952a5304])))) (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x1552a5304]))) (.tip
    ([0x2952a5304]))) (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x1552a5304]))) (.tip
    ([0x2452a5304])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x2952a5304])) (.tip
    ([0x1d52a5304]))) (.fork (.tip ([0x2452a5304])) (.tip ([0x2452a5304])))) (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304])))) (.fork (.fork (.fork (.tip
    ([0x2452a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304]))) (.fork (.fork (.tip
    ([0x2452a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2952a5304])) (.tip ([0x2952a5304]))) (.tip ([0x1b52a5304]))) (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x1d52a5304]))) (.tip ([0x2452a5304])))) (.fork (.fork (.fork (.tip
    ([0x2452a5304])) (.tip ([0x2952a5304]))) (.tip ([0x2952a5304]))) (.fork (.fork (.tip
    ([0x2452a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2452a5304]))) (.fork (.tip
    ([0x2452a5304])) (.tip ([0xe52a5304])))) (.fork (.fork (.tip ([0xe52a5304])) (.tip
    ([0x1552a5304]))) (.tip ([0x2452a5304])))) (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip
    ([0x2952a5304]))) (.tip ([0x2952a5304]))) (.fork (.fork (.tip ([0x2452a5304])) (.tip
    ([0x2452a5304]))) (.tip ([0x2452a5304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2952a5304]))
    (.tip ([0x2452a5304]))) (.fork (.tip ([0x2452a5304])) (.tip ([0xe52a5304])))) (.fork (.fork
    (.tip ([0x2952a5304])) (.tip ([0x2952a5304]))) (.tip ([0x2452a5304])))) (.fork (.fork (.fork
    (.tip ([0x2952a5304])) (.tip ([0xe52a5304]))) (.tip ([0x1b52a5304]))) (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2952a5304])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x2452a5304])) (.tip ([0x2952a5304]))) (.fork (.tip ([0x2952a5304])) (.tip
    ([0x2952a5304])))) (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2452a5304]))) (.tip
    ([0x2952a5304])))) (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2452a5304]))) (.tip
    ([0x2952a5304]))) (.fork (.fork (.tip ([0xe52a5304])) (.tip ([0x1552a5304]))) (.tip
    ([0x2952a5304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x1d52a5304])))
    (.tip ([0x2452a5304]))) (.fork (.fork (.tip ([0xe52a5304])) (.tip ([0x2452a5304]))) (.tip
    ([0x2452a5304])))) (.fork (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2952a5304]))) (.tip
    ([0x2452a5304]))) (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip
    ([0x2952a5304]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2952a5304])) (.tip
    ([0xe52a5304]))) (.fork (.tip ([0x2452a5304])) (.tip ([0x2452a5304])))) (.fork (.fork (.tip
    ([0xe52a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304])))) (.fork (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2952a5304]))) (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x2952a5304]))) (.tip ([0x2452a5304]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304]))) (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x2952a5304]))) (.tip ([0x2452a5304])))) (.fork (.fork (.fork (.tip
    ([0x2452a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304]))) (.fork (.fork (.tip
    ([0x1552a5304])) (.tip ([0x2452a5304]))) (.tip ([0xe52a5304])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x2452a5304])) (.tip ([0x2452a5304]))) (.fork (.tip ([0x2452a5304])) (.tip
    ([0x2452a5304])))) (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x1b52a5304]))) (.tip
    ([0xe52a5304])))) (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2952a5304]))) (.tip
    ([0x1b52a5304]))) (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x1552a5304]))) (.tip
    ([0xe52a5304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2952a5304])))
    (.tip ([0x2452a5304]))) (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2452a5304]))) (.tip
    ([0x1552a5304])))) (.fork (.fork (.fork (.tip ([0xe52a5304])) (.tip ([0x2452a5304]))) (.tip
    ([0x2952a5304]))) (.fork (.fork (.tip ([0x1d52a5304])) (.tip ([0xe52a5304]))) (.tip
    ([0x2452a5304])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2952a5304]))
    (.tip ([0xe52a5304]))) (.fork (.tip ([0x2952a5304])) (.tip ([0xe52a5304])))) (.fork (.fork (.tip
    ([0xe52a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2952a5304])))) (.fork (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x1d52a5304]))) (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x1b52a5304]))) (.tip ([0x2452a5304]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0xe52a5304]))) (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x1b52a5304])))) (.fork (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x1552a5304]))) (.tip ([0x1b52a5304]))) (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x2452a5304])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x1d52a5304])) (.tip ([0x2452a5304]))) (.fork (.tip ([0x2452a5304])) (.tip
    ([0x1552a5304])))) (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2952a5304]))) (.tip
    ([0x2452a5304])))) (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x1552a5304]))) (.tip
    ([0x1d52a5304]))) (.fork (.fork (.tip ([0x1d52a5304])) (.tip ([0x2952a5304]))) (.tip
    ([0x2952a5304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2452a5304])))
    (.tip ([0x1d52a5304]))) (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2952a5304]))) (.tip
    ([0x2952a5304])))) (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x2952a5304]))) (.tip
    ([0x2952a5304]))) (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2952a5304]))) (.tip
    ([0x2952a5304]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2952a5304])) (.tip
    ([0x2452a5304]))) (.fork (.tip ([0x2452a5304])) (.tip ([0x2952a5304])))) (.fork (.fork (.tip
    ([0xe52a5304])) (.tip ([0x1d52a5304]))) (.tip ([0x2452a5304])))) (.fork (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0xe52a5304]))) (.tip ([0x1d52a5304]))) (.fork (.fork (.tip
    ([0x2452a5304])) (.tip ([0x2952a5304]))) (.tip ([0xe52a5304]))))) (.fork (.fork (.fork (.fork
    (.tip ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x1b52a5304]))) (.fork (.fork (.tip
    ([0x2452a5304])) (.tip ([0x1b52a5304]))) (.tip ([0x1b52a5304])))) (.fork (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x1d52a5304]))) (.tip ([0xe52a5304]))) (.fork (.fork (.tip
    ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip ([0x1d52a5304])))))) (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x2952a5304])) (.tip ([0x2952a5304]))) (.fork (.tip ([0x2452a5304])) (.tip
    ([0x2452a5304])))) (.fork (.fork (.tip ([0xe52a5304])) (.tip ([0x1552a5304]))) (.tip
    ([0x2452a5304])))) (.fork (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip
    ([0x2452a5304]))) (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x1552a5304]))) (.tip
    ([0x2952a5304]))))) (.fork (.fork (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x1b52a5304])))
    (.tip ([0x2452a5304]))) (.fork (.fork (.tip ([0x1d52a5304])) (.tip ([0x2452a5304]))) (.tip
    ([0x2452a5304])))) (.fork (.fork (.fork (.tip ([0x2452a5304])) (.tip ([0x1d52a5304]))) (.tip
    ([0xe52a5304]))) (.fork (.fork (.tip ([0x2952a5304])) (.tip ([0x2452a5304]))) (.tip
    ([0xe52a5304]))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    0) (.tip 609)) (.fork (.tip 315) (.tip 894))) (.fork (.fork (.tip 155) (.tip 753)) (.tip 462)))
    (.fork (.fork (.fork (.tip 81) (.tip 681)) (.tip 388)) (.fork (.fork (.tip 234) (.tip 824))
    (.tip 535)))) (.fork (.fork (.fork (.fork (.tip 37) (.tip 645)) (.fork (.tip 352) (.tip 928)))
    (.fork (.fork (.tip 194) (.tip 789)) (.tip 498))) (.fork (.fork (.fork (.tip 118) (.tip 717))
    (.tip 423)) (.fork (.fork (.tip 275) (.tip 860)) (.tip 573))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 19) (.tip 627)) (.fork (.tip 334) (.tip 911))) (.fork (.fork (.tip 175) (.tip 771))
    (.tip 480))) (.fork (.fork (.fork (.tip 101) (.tip 699)) (.tip 406)) (.fork (.fork (.tip 255)
    (.tip 843)) (.tip 553)))) (.fork (.fork (.fork (.fork (.tip 59) (.tip 662)) (.tip 370)) (.fork
    (.fork (.tip 216) (.tip 807)) (.tip 515))) (.fork (.fork (.fork (.tip 137) (.tip 734)) (.tip
    441)) (.fork (.fork (.tip 295) (.tip 877)) (.tip 591)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 9) (.tip 619)) (.fork (.tip 325) (.tip 902))) (.fork (.fork (.tip 165) (.tip 761))
    (.tip 472))) (.fork (.fork (.fork (.tip 91) (.tip 690)) (.tip 397)) (.fork (.fork (.tip 245)
    (.tip 833)) (.tip 544)))) (.fork (.fork (.fork (.fork (.tip 48) (.tip 653)) (.tip 361)) (.fork
    (.fork (.tip 205) (.tip 798)) (.tip 506))) (.fork (.fork (.fork (.tip 128) (.tip 726)) (.tip
    432)) (.fork (.fork (.tip 285) (.tip 869)) (.tip 582))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 27) (.tip 636)) (.fork (.tip 344) (.tip 920))) (.fork (.fork (.tip 185) (.tip 781)) (.tip
    489))) (.fork (.fork (.fork (.tip 109) (.tip 708)) (.tip 415)) (.fork (.fork (.tip 265) (.tip
    852)) (.tip 563)))) (.fork (.fork (.fork (.fork (.tip 69) (.tip 671)) (.tip 380)) (.fork (.fork
    (.tip 225) (.tip 816)) (.tip 526))) (.fork (.fork (.fork (.tip 146) (.tip 744)) (.tip 452))
    (.fork (.fork (.tip 305) (.tip 886)) (.tip 601))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 4) (.tip 614)) (.fork (.tip 319) (.tip 898))) (.fork (.fork (.tip 160) (.tip 757))
    (.tip 466))) (.fork (.fork (.fork (.tip 86) (.tip 686)) (.tip 393)) (.fork (.fork (.tip 239)
    (.tip 828)) (.tip 539)))) (.fork (.fork (.fork (.fork (.tip 42) (.tip 649)) (.tip 356)) (.fork
    (.fork (.tip 199) (.tip 794)) (.tip 502))) (.fork (.fork (.fork (.tip 123) (.tip 722)) (.tip
    428)) (.fork (.fork (.tip 280) (.tip 865)) (.tip 578))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 23) (.tip 632)) (.fork (.tip 339) (.tip 916))) (.fork (.fork (.tip 179) (.tip 776)) (.tip
    485))) (.fork (.fork (.fork (.tip 105) (.tip 703)) (.tip 411)) (.fork (.fork (.tip 260) (.tip
    847)) (.tip 558)))) (.fork (.fork (.fork (.fork (.tip 64) (.tip 667)) (.tip 375)) (.fork (.fork
    (.tip 221) (.tip 811)) (.tip 520))) (.fork (.fork (.fork (.tip 142) (.tip 739)) (.tip 446))
    (.fork (.fork (.tip 300) (.tip 881)) (.tip 596)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 14) (.tip 623)) (.fork (.tip 329) (.tip 906))) (.fork (.fork (.tip 170) (.tip 766)) (.tip
    476))) (.fork (.fork (.fork (.tip 96) (.tip 694)) (.tip 402)) (.fork (.fork (.tip 251) (.tip
    838)) (.tip 548)))) (.fork (.fork (.fork (.fork (.tip 54) (.tip 658)) (.tip 365)) (.fork (.fork
    (.tip 211) (.tip 803)) (.tip 510))) (.fork (.fork (.fork (.tip 132) (.tip 730)) (.tip 436))
    (.fork (.fork (.tip 290) (.tip 873)) (.tip 587))))) (.fork (.fork (.fork (.fork (.fork (.tip 31)
    (.tip 640)) (.fork (.tip 348) (.tip 924))) (.fork (.fork (.tip 189) (.tip 785)) (.tip 494)))
    (.fork (.fork (.fork (.tip 113) (.tip 713)) (.tip 419)) (.fork (.fork (.tip 270) (.tip 856))
    (.tip 568)))) (.fork (.fork (.fork (.fork (.tip 75) (.tip 676)) (.tip 384)) (.fork (.fork (.tip
    229) (.tip 820)) (.tip 531))) (.fork (.fork (.fork (.tip 151) (.tip 748)) (.tip 457)) (.fork
    (.fork (.tip 310) (.tip 890)) (.tip 605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 2) (.tip 612)) (.fork (.tip 317) (.tip 896))) (.fork (.fork (.tip 158) (.tip 755))
    (.tip 464))) (.fork (.fork (.fork (.tip 84) (.tip 683)) (.tip 390)) (.fork (.fork (.tip 237)
    (.tip 826)) (.tip 537)))) (.fork (.fork (.fork (.fork (.tip 39) (.tip 647)) (.fork (.tip 354)
    (.tip 930))) (.fork (.fork (.tip 196) (.tip 791)) (.tip 500))) (.fork (.fork (.fork (.tip 120)
    (.tip 720)) (.tip 426)) (.fork (.fork (.tip 277) (.tip 863)) (.tip 575))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 21) (.tip 629)) (.fork (.tip 336) (.tip 913))) (.fork (.fork (.tip 177)
    (.tip 774)) (.tip 482))) (.fork (.fork (.fork (.tip 103) (.tip 701)) (.tip 408)) (.fork (.fork
    (.tip 258) (.tip 845)) (.tip 555)))) (.fork (.fork (.fork (.fork (.tip 62) (.tip 665)) (.tip
    373)) (.fork (.fork (.tip 219) (.tip 809)) (.tip 518))) (.fork (.fork (.fork (.tip 139) (.tip
    736)) (.tip 444)) (.fork (.fork (.tip 297) (.tip 879)) (.tip 593)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 11) (.tip 621)) (.fork (.tip 327) (.tip 904))) (.fork (.fork (.tip
    168) (.tip 764)) (.tip 474))) (.fork (.fork (.fork (.tip 93) (.tip 692)) (.tip 399)) (.fork
    (.fork (.tip 248) (.tip 835)) (.tip 546)))) (.fork (.fork (.fork (.fork (.tip 51) (.tip 656))
    (.tip 363)) (.fork (.fork (.tip 208) (.tip 800)) (.tip 508))) (.fork (.fork (.fork (.tip 130)
    (.tip 728)) (.tip 434)) (.fork (.fork (.tip 288) (.tip 871)) (.tip 585))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 29) (.tip 638)) (.fork (.tip 346) (.tip 922))) (.fork (.fork (.tip 187)
    (.tip 783)) (.tip 492))) (.fork (.fork (.fork (.tip 111) (.tip 710)) (.tip 417)) (.fork (.fork
    (.tip 267) (.tip 854)) (.tip 566)))) (.fork (.fork (.fork (.fork (.tip 72) (.tip 673)) (.tip
    382)) (.fork (.fork (.tip 227) (.tip 818)) (.tip 529))) (.fork (.fork (.fork (.tip 149) (.tip
    746)) (.tip 454)) (.fork (.fork (.tip 308) (.tip 888)) (.tip 603))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 6) (.tip 617)) (.fork (.tip 322) (.tip 900))) (.fork (.fork
    (.tip 163) (.tip 759)) (.tip 469))) (.fork (.fork (.fork (.tip 88) (.tip 688)) (.tip 395))
    (.fork (.fork (.tip 242) (.tip 831)) (.tip 542)))) (.fork (.fork (.fork (.fork (.tip 45) (.tip
    651)) (.tip 359)) (.fork (.fork (.tip 202) (.tip 796)) (.tip 504))) (.fork (.fork (.fork (.tip
    125) (.tip 724)) (.tip 430)) (.fork (.fork (.tip 282) (.tip 867)) (.tip 580))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 25) (.tip 634)) (.fork (.tip 342) (.tip 918))) (.fork (.fork (.tip
    182) (.tip 778)) (.tip 487))) (.fork (.fork (.fork (.tip 107) (.tip 706)) (.tip 413)) (.fork
    (.fork (.tip 263) (.tip 849)) (.tip 560)))) (.fork (.fork (.fork (.fork (.tip 67) (.tip 669))
    (.tip 378)) (.fork (.fork (.tip 223) (.tip 813)) (.tip 523))) (.fork (.fork (.fork (.tip 144)
    (.tip 741)) (.tip 449)) (.fork (.fork (.tip 302) (.tip 883)) (.tip 598)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 16) (.tip 625)) (.fork (.tip 332) (.tip 908))) (.fork (.fork
    (.tip 173) (.tip 769)) (.tip 478))) (.fork (.fork (.fork (.tip 98) (.tip 697)) (.tip 404))
    (.fork (.fork (.tip 253) (.tip 840)) (.tip 551)))) (.fork (.fork (.fork (.fork (.tip 56) (.tip
    660)) (.tip 368)) (.fork (.fork (.tip 214) (.tip 805)) (.tip 513))) (.fork (.fork (.fork (.tip
    134) (.tip 732)) (.tip 439)) (.fork (.fork (.tip 292) (.tip 875)) (.tip 589))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 34) (.tip 642)) (.fork (.tip 350) (.tip 926))) (.fork (.fork (.tip
    192) (.tip 787)) (.tip 496))) (.fork (.fork (.fork (.tip 115) (.tip 715)) (.tip 421)) (.fork
    (.fork (.tip 272) (.tip 858)) (.tip 570)))) (.fork (.fork (.fork (.fork (.tip 78) (.tip 679))
    (.tip 386)) (.fork (.fork (.tip 232) (.tip 822)) (.tip 533))) (.fork (.fork (.fork (.tip 153)
    (.tip 751)) (.tip 460)) (.fork (.fork (.tip 312) (.tip 892)) (.tip 607))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1) (.tip 610)) (.fork (.tip 316) (.tip
    895))) (.fork (.fork (.tip 156) (.tip 754)) (.tip 463))) (.fork (.fork (.fork (.tip 82) (.tip
    682)) (.tip 389)) (.fork (.fork (.tip 235) (.tip 825)) (.tip 536)))) (.fork (.fork (.fork (.fork
    (.tip 38) (.tip 646)) (.fork (.tip 353) (.tip 929))) (.fork (.fork (.tip 195) (.tip 790)) (.tip
    499))) (.fork (.fork (.fork (.tip 119) (.tip 718)) (.tip 424)) (.fork (.fork (.tip 276) (.tip
    861)) (.tip 574))))) (.fork (.fork (.fork (.fork (.fork (.tip 20) (.tip 628)) (.fork (.tip 335)
    (.tip 912))) (.fork (.fork (.tip 176) (.tip 772)) (.tip 481))) (.fork (.fork (.fork (.tip 102)
    (.tip 700)) (.tip 407)) (.fork (.fork (.tip 256) (.tip 844)) (.tip 554)))) (.fork (.fork (.fork
    (.fork (.tip 60) (.tip 663)) (.tip 371)) (.fork (.fork (.tip 217) (.tip 808)) (.tip 516)))
    (.fork (.fork (.fork (.tip 138) (.tip 735)) (.tip 442)) (.fork (.fork (.tip 296) (.tip 878))
    (.tip 592)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip 620)) (.fork (.tip
    326) (.tip 903))) (.fork (.fork (.tip 166) (.tip 762)) (.tip 473))) (.fork (.fork (.fork (.tip
    92) (.tip 691)) (.tip 398)) (.fork (.fork (.tip 246) (.tip 834)) (.tip 545)))) (.fork (.fork
    (.fork (.fork (.tip 49) (.tip 654)) (.tip 362)) (.fork (.fork (.tip 206) (.tip 799)) (.tip
    507))) (.fork (.fork (.fork (.tip 129) (.tip 727)) (.tip 433)) (.fork (.fork (.tip 286) (.tip
    870)) (.tip 583))))) (.fork (.fork (.fork (.fork (.fork (.tip 28) (.tip 637)) (.fork (.tip 345)
    (.tip 921))) (.fork (.fork (.tip 186) (.tip 782)) (.tip 490))) (.fork (.fork (.fork (.tip 110)
    (.tip 709)) (.tip 416)) (.fork (.fork (.tip 266) (.tip 853)) (.tip 564)))) (.fork (.fork (.fork
    (.fork (.tip 70) (.tip 672)) (.tip 381)) (.fork (.fork (.tip 226) (.tip 817)) (.tip 527)))
    (.fork (.fork (.fork (.tip 147) (.tip 745)) (.tip 453)) (.fork (.fork (.tip 306) (.tip 887))
    (.tip 602))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip 615)) (.fork
    (.tip 320) (.tip 899))) (.fork (.fork (.tip 161) (.tip 758)) (.tip 467))) (.fork (.fork (.fork
    (.tip 87) (.tip 687)) (.tip 394)) (.fork (.fork (.tip 240) (.tip 829)) (.tip 540)))) (.fork
    (.fork (.fork (.fork (.tip 43) (.tip 650)) (.tip 357)) (.fork (.fork (.tip 200) (.tip 795))
    (.tip 503))) (.fork (.fork (.fork (.tip 124) (.tip 723)) (.tip 429)) (.fork (.fork (.tip 281)
    (.tip 866)) (.tip 579))))) (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 633)) (.fork (.tip
    340) (.tip 917))) (.fork (.fork (.tip 180) (.tip 777)) (.tip 486))) (.fork (.fork (.fork (.tip
    106) (.tip 704)) (.tip 412)) (.fork (.fork (.tip 261) (.tip 848)) (.tip 559)))) (.fork (.fork
    (.fork (.fork (.tip 65) (.tip 668)) (.tip 376)) (.fork (.fork (.tip 222) (.tip 812)) (.tip
    521))) (.fork (.fork (.fork (.tip 143) (.tip 740)) (.tip 447)) (.fork (.fork (.tip 301) (.tip
    882)) (.tip 597)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 624)) (.fork
    (.tip 330) (.tip 907))) (.fork (.fork (.tip 171) (.tip 767)) (.tip 477))) (.fork (.fork (.fork
    (.tip 97) (.tip 695)) (.tip 403)) (.fork (.fork (.tip 252) (.tip 839)) (.tip 549)))) (.fork
    (.fork (.fork (.fork (.tip 55) (.tip 659)) (.tip 366)) (.fork (.fork (.tip 212) (.tip 804))
    (.tip 511))) (.fork (.fork (.fork (.tip 133) (.tip 731)) (.tip 437)) (.fork (.fork (.tip 291)
    (.tip 874)) (.tip 588))))) (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip 641)) (.fork (.tip
    349) (.tip 925))) (.fork (.fork (.tip 190) (.tip 786)) (.tip 495))) (.fork (.fork (.fork (.tip
    114) (.tip 714)) (.tip 420)) (.fork (.fork (.tip 271) (.tip 857)) (.tip 569)))) (.fork (.fork
    (.fork (.fork (.tip 76) (.tip 677)) (.tip 385)) (.fork (.fork (.tip 230) (.tip 821)) (.tip
    532))) (.fork (.fork (.fork (.tip 152) (.tip 749)) (.tip 458)) (.fork (.fork (.tip 311) (.tip
    891)) (.tip 606)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip
    613)) (.fork (.tip 318) (.tip 897))) (.fork (.fork (.tip 159) (.tip 756)) (.tip 465))) (.fork
    (.fork (.fork (.tip 85) (.tip 684)) (.tip 391)) (.fork (.fork (.tip 238) (.tip 827)) (.tip
    538)))) (.fork (.fork (.fork (.fork (.tip 40) (.tip 648)) (.fork (.tip 355) (.tip 931))) (.fork
    (.fork (.tip 197) (.tip 792)) (.tip 501))) (.fork (.fork (.fork (.tip 121) (.tip 721)) (.tip
    427)) (.fork (.fork (.tip 278) (.tip 864)) (.tip 576))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 22) (.tip 630)) (.fork (.tip 337) (.tip 914))) (.fork (.fork (.tip 178) (.tip 775)) (.tip
    483))) (.fork (.fork (.fork (.tip 104) (.tip 702)) (.tip 409)) (.fork (.fork (.tip 259) (.tip
    846)) (.tip 556)))) (.fork (.fork (.fork (.fork (.tip 63) (.tip 666)) (.tip 374)) (.fork (.fork
    (.tip 220) (.tip 810)) (.tip 519))) (.fork (.fork (.fork (.tip 140) (.tip 737)) (.tip 445))
    (.fork (.fork (.tip 298) (.tip 880)) (.tip 594)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 12) (.tip 622)) (.fork (.tip 328) (.tip 905))) (.fork (.fork (.tip 169) (.tip 765)) (.tip
    475))) (.fork (.fork (.fork (.tip 94) (.tip 693)) (.tip 400)) (.fork (.fork (.tip 249) (.tip
    836)) (.tip 547)))) (.fork (.fork (.fork (.fork (.tip 52) (.tip 657)) (.tip 364)) (.fork (.fork
    (.tip 209) (.tip 801)) (.tip 509))) (.fork (.fork (.fork (.tip 131) (.tip 729)) (.tip 435))
    (.fork (.fork (.tip 289) (.tip 872)) (.tip 586))))) (.fork (.fork (.fork (.fork (.fork (.tip 30)
    (.tip 639)) (.fork (.tip 347) (.tip 923))) (.fork (.fork (.tip 188) (.tip 784)) (.tip 493)))
    (.fork (.fork (.fork (.tip 112) (.tip 711)) (.tip 418)) (.fork (.fork (.tip 268) (.tip 855))
    (.tip 567)))) (.fork (.fork (.fork (.fork (.tip 73) (.tip 674)) (.tip 383)) (.fork (.fork (.tip
    228) (.tip 819)) (.tip 530))) (.fork (.fork (.fork (.tip 150) (.tip 747)) (.tip 455)) (.fork
    (.fork (.tip 309) (.tip 889)) (.tip 604))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 7) (.tip 618)) (.fork (.tip 323) (.tip 901))) (.fork (.fork (.tip 164) (.tip 760)) (.tip
    470))) (.fork (.fork (.fork (.tip 89) (.tip 689)) (.tip 396)) (.fork (.fork (.tip 243) (.tip
    832)) (.tip 543)))) (.fork (.fork (.fork (.fork (.tip 46) (.tip 652)) (.tip 360)) (.fork (.fork
    (.tip 203) (.tip 797)) (.tip 505))) (.fork (.fork (.fork (.tip 126) (.tip 725)) (.tip 431))
    (.fork (.fork (.tip 283) (.tip 868)) (.tip 581))))) (.fork (.fork (.fork (.fork (.fork (.tip 26)
    (.tip 635)) (.fork (.tip 343) (.tip 919))) (.fork (.fork (.tip 183) (.tip 779)) (.tip 488)))
    (.fork (.fork (.fork (.tip 108) (.tip 707)) (.tip 414)) (.fork (.fork (.tip 264) (.tip 850))
    (.tip 561)))) (.fork (.fork (.fork (.fork (.tip 68) (.tip 670)) (.tip 379)) (.fork (.fork (.tip
    224) (.tip 814)) (.tip 524))) (.fork (.fork (.fork (.tip 145) (.tip 742)) (.tip 450)) (.fork
    (.fork (.tip 303) (.tip 884)) (.tip 599)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    17) (.tip 626)) (.fork (.tip 333) (.tip 909))) (.fork (.fork (.tip 174) (.tip 770)) (.tip 479)))
    (.fork (.fork (.fork (.tip 99) (.tip 698)) (.tip 405)) (.fork (.fork (.tip 254) (.tip 841))
    (.tip 552)))) (.fork (.fork (.fork (.fork (.tip 57) (.tip 661)) (.tip 369)) (.fork (.fork (.tip
    215) (.tip 806)) (.tip 514))) (.fork (.fork (.fork (.tip 135) (.tip 733)) (.tip 440)) (.fork
    (.fork (.tip 293) (.tip 876)) (.tip 590))))) (.fork (.fork (.fork (.fork (.fork (.tip 35) (.tip
    643)) (.fork (.tip 351) (.tip 927))) (.fork (.fork (.tip 193) (.tip 788)) (.tip 497))) (.fork
    (.fork (.fork (.tip 116) (.tip 716)) (.tip 422)) (.fork (.fork (.tip 273) (.tip 859)) (.tip
    571)))) (.fork (.fork (.fork (.fork (.tip 79) (.tip 680)) (.tip 387)) (.fork (.fork (.tip 233)
    (.tip 823)) (.tip 534))) (.fork (.fork (.fork (.tip 154) (.tip 752)) (.tip 461)) (.fork (.fork
    (.tip 313) (.tip 893)) (.tip 608)))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 6865)) (.fork (.tip 3344) (.tip 10449))) (.fork (.fork (.tip 1664) (.tip
    8640)) (.fork (.tip 5056) (.tip 12320)))) (.fork (.fork (.fork (.tip 832) (.tip 7728)) (.fork
    (.tip 4176) (.tip 11376))) (.fork (.fork (.tip 2528) (.tip 9552)) (.tip 5969)))) (.fork (.fork
    (.fork (.fork (.tip 464) (.tip 7296)) (.fork (.tip 3744) (.tip 10912))) (.fork (.fork (.tip
    2112) (.tip 9104)) (.fork (.tip 5520) (.tip 12800)))) (.fork (.fork (.fork (.tip 1216) (.tip
    8176)) (.fork (.tip 4608) (.tip 11824))) (.fork (.fork (.tip 2928) (.tip 10016)) (.tip 6400)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip 7057)) (.fork (.tip 3552) (.tip 10672)))
    (.fork (.fork (.tip 1888) (.tip 8864)) (.fork (.tip 5296) (.tip 12560)))) (.fork (.fork (.fork
    (.tip 1009) (.tip 7952)) (.fork (.tip 4384) (.tip 11600))) (.fork (.fork (.tip 2720) (.tip
    9760)) (.tip 6176)))) (.fork (.fork (.fork (.fork (.tip 640) (.tip 7520)) (.fork (.tip 3953)
    (.tip 11136))) (.fork (.fork (.tip 2320) (.tip 9312)) (.tip 5760))) (.fork (.fork (.fork (.tip
    1456) (.tip 8400)) (.fork (.tip 4832) (.tip 12080))) (.fork (.fork (.tip 3152) (.tip 10224))
    (.tip 6624)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 113) (.tip 6976)) (.fork (.tip
    3440) (.tip 10560))) (.fork (.fork (.tip 1777) (.tip 8752)) (.fork (.tip 5169) (.tip 12448))))
    (.fork (.fork (.fork (.tip 928) (.tip 7825)) (.fork (.tip 4272) (.tip 11488))) (.fork (.fork
    (.tip 2640) (.tip 9649)) (.tip 6065)))) (.fork (.fork (.fork (.fork (.tip 560) (.tip 7408))
    (.fork (.tip 3856) (.tip 11024))) (.fork (.fork (.tip 2208) (.tip 9200)) (.tip 5648))) (.fork
    (.fork (.fork (.tip 1328) (.tip 8273)) (.fork (.tip 4720) (.tip 11952))) (.fork (.fork (.tip
    3040) (.tip 10112)) (.tip 6512))))) (.fork (.fork (.fork (.fork (.fork (.tip 336) (.tip 7184))
    (.fork (.tip 3648) (.tip 10800))) (.fork (.fork (.tip 2000) (.tip 8977)) (.fork (.tip 5408)
    (.tip 12672)))) (.fork (.fork (.fork (.tip 1120) (.tip 8049)) (.fork (.tip 4480) (.tip 11712)))
    (.fork (.fork (.tip 2816) (.tip 9888)) (.tip 6272)))) (.fork (.fork (.fork (.fork (.tip 736)
    (.tip 7616)) (.fork (.tip 4064) (.tip 11264))) (.fork (.fork (.tip 2417) (.tip 9425)) (.tip
    5872))) (.fork (.fork (.fork (.tip 1568) (.tip 8512)) (.fork (.tip 4944) (.tip 12192))) (.fork
    (.fork (.tip 3232) (.tip 10352)) (.tip 6752))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 64) (.tip 6928)) (.fork (.tip 3392) (.tip 10512))) (.fork (.fork (.tip 1728) (.tip
    8689)) (.fork (.tip 5120) (.tip 12384)))) (.fork (.fork (.fork (.tip 880) (.tip 7776)) (.fork
    (.tip 4209) (.tip 11440))) (.fork (.fork (.tip 2592) (.tip 9600)) (.tip 6016)))) (.fork (.fork
    (.fork (.fork (.tip 497) (.tip 7360)) (.fork (.tip 3808) (.tip 10960))) (.fork (.fork (.tip
    2160) (.tip 9152)) (.tip 5584))) (.fork (.fork (.fork (.tip 1265) (.tip 8224)) (.fork (.tip
    4672) (.tip 11888))) (.fork (.fork (.tip 2992) (.tip 10064)) (.tip 6449))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 272) (.tip 7120)) (.fork (.tip 3600) (.tip 10736))) (.fork (.fork
    (.tip 1937) (.tip 8928)) (.fork (.tip 5344) (.tip 12608)))) (.fork (.fork (.fork (.tip 1056)
    (.tip 8000)) (.fork (.tip 4432) (.tip 11648))) (.fork (.fork (.tip 2768) (.tip 9824)) (.tip
    6225)))) (.fork (.fork (.fork (.fork (.tip 688) (.tip 7568)) (.fork (.tip 4000) (.tip 11200)))
    (.fork (.fork (.tip 2384) (.tip 9376)) (.tip 5824))) (.fork (.fork (.fork (.tip 1520) (.tip
    8464)) (.fork (.tip 4881) (.tip 12144))) (.fork (.fork (.tip 3185) (.tip 10288)) (.tip
    6688)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 176) (.tip 7024)) (.fork (.tip 3504)
    (.tip 10609))) (.fork (.fork (.tip 1840) (.tip 8816)) (.fork (.tip 5232) (.tip 12512)))) (.fork
    (.fork (.fork (.tip 976) (.tip 7888)) (.fork (.tip 4320) (.tip 11536))) (.fork (.fork (.tip
    2673) (.tip 9712)) (.tip 6112)))) (.fork (.fork (.fork (.fork (.tip 593) (.tip 7472)) (.fork
    (.tip 3904) (.tip 11088))) (.fork (.fork (.tip 2257) (.tip 9264)) (.tip 5696))) (.fork (.fork
    (.fork (.tip 1392) (.tip 8336)) (.fork (.tip 4784) (.tip 12016))) (.fork (.fork (.tip 3089)
    (.tip 10176)) (.tip 6560))))) (.fork (.fork (.fork (.fork (.fork (.tip 400) (.tip 7248)) (.fork
    (.tip 3697) (.tip 10848))) (.fork (.fork (.tip 2064) (.tip 9040)) (.fork (.tip 5456) (.tip
    12736)))) (.fork (.fork (.fork (.tip 1168) (.tip 8112)) (.fork (.tip 4544) (.tip 11776))) (.fork
    (.fork (.tip 2864) (.tip 9952)) (.tip 6336)))) (.fork (.fork (.fork (.fork (.tip 784) (.tip
    7665)) (.fork (.tip 4112) (.tip 11328))) (.fork (.fork (.tip 2480) (.tip 9488)) (.tip 5920)))
    (.fork (.fork (.fork (.tip 1616) (.tip 8576)) (.fork (.tip 4992) (.tip 12256))) (.fork (.fork
    (.tip 3280) (.tip 10400)) (.tip 6816)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 32) (.tip 6896)) (.fork (.tip 3360) (.tip 10480))) (.fork (.fork (.tip 1696) (.tip
    8672)) (.fork (.tip 5088) (.tip 12352)))) (.fork (.fork (.fork (.tip 849) (.tip 7744)) (.fork
    (.tip 4192) (.tip 11408))) (.fork (.fork (.tip 2560) (.tip 9568)) (.tip 6000)))) (.fork (.fork
    (.fork (.fork (.tip 480) (.tip 7328)) (.fork (.tip 3776) (.tip 10929))) (.fork (.fork (.tip
    2129) (.tip 9136)) (.fork (.tip 5552) (.tip 12832)))) (.fork (.fork (.fork (.tip 1248) (.tip
    8208)) (.fork (.tip 4640) (.tip 11856))) (.fork (.fork (.tip 2960) (.tip 10033)) (.tip 6432)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 241) (.tip 7088)) (.fork (.tip 3569) (.tip 10704)))
    (.fork (.fork (.tip 1920) (.tip 8896)) (.fork (.tip 5312) (.tip 12592)))) (.fork (.fork (.fork
    (.tip 1040) (.tip 7984)) (.fork (.tip 4401) (.tip 11632))) (.fork (.fork (.tip 2737) (.tip
    9792)) (.tip 6208)))) (.fork (.fork (.fork (.fork (.tip 657) (.tip 7537)) (.fork (.tip 3984)
    (.tip 11168))) (.fork (.fork (.tip 2352) (.tip 9344)) (.tip 5792))) (.fork (.fork (.fork (.tip
    1488) (.tip 8432)) (.fork (.tip 4864) (.tip 12112))) (.fork (.fork (.tip 3168) (.tip 10256))
    (.tip 6656)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 144) (.tip 6993)) (.fork (.tip
    3472) (.tip 10592))) (.fork (.fork (.tip 1808) (.tip 8784)) (.fork (.tip 5200) (.tip 12480))))
    (.fork (.fork (.fork (.tip 945) (.tip 7856)) (.fork (.tip 4304) (.tip 11505))) (.fork (.fork
    (.tip 2656) (.tip 9680)) (.tip 6096)))) (.fork (.fork (.fork (.fork (.tip 576) (.tip 7440))
    (.fork (.tip 3888) (.tip 11056))) (.fork (.fork (.tip 2240) (.tip 9232)) (.tip 5664))) (.fork
    (.fork (.fork (.tip 1360) (.tip 8304)) (.fork (.tip 4752) (.tip 11984))) (.fork (.fork (.tip
    3072) (.tip 10144)) (.tip 6544))))) (.fork (.fork (.fork (.fork (.fork (.tip 368) (.tip 7216))
    (.fork (.tip 3680) (.tip 10816))) (.fork (.fork (.tip 2032) (.tip 9008)) (.fork (.tip 5425)
    (.tip 12704)))) (.fork (.fork (.fork (.tip 1137) (.tip 8080)) (.fork (.tip 4512) (.tip 11744)))
    (.fork (.fork (.tip 2833) (.tip 9920)) (.tip 6304)))) (.fork (.fork (.fork (.fork (.tip 753)
    (.tip 7648)) (.fork (.tip 4081) (.tip 11296))) (.fork (.fork (.tip 2448) (.tip 9456)) (.tip
    5904))) (.fork (.fork (.fork (.tip 1585) (.tip 8544)) (.fork (.tip 4960) (.tip 12224))) (.fork
    (.fork (.tip 3249) (.tip 10384)) (.tip 6784))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 96) (.tip 6944)) (.fork (.tip 3409) (.tip 10528))) (.fork (.fork (.tip 1760) (.tip
    8720)) (.fork (.tip 5152) (.tip 12416)))) (.fork (.fork (.fork (.tip 912) (.tip 7808)) (.fork
    (.tip 4240) (.tip 11456))) (.fork (.fork (.tip 2609) (.tip 9632)) (.tip 6048)))) (.fork (.fork
    (.fork (.fork (.tip 528) (.tip 7377)) (.fork (.tip 3825) (.tip 10992))) (.fork (.fork (.tip
    2192) (.tip 9169)) (.tip 5616))) (.fork (.fork (.fork (.tip 1296) (.tip 8256)) (.fork (.tip
    4689) (.tip 11920))) (.fork (.fork (.tip 3024) (.tip 10096)) (.tip 6480))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 304) (.tip 7152)) (.fork (.tip 3632) (.tip 10768))) (.fork (.fork
    (.tip 1968) (.tip 8960)) (.fork (.tip 5376) (.tip 12640)))) (.fork (.fork (.fork (.tip 1088)
    (.tip 8032)) (.fork (.tip 4448) (.tip 11680))) (.fork (.fork (.tip 2784) (.tip 9856)) (.tip
    6256)))) (.fork (.fork (.fork (.fork (.tip 704) (.tip 7584)) (.fork (.tip 4032) (.tip 11232)))
    (.fork (.fork (.tip 2400) (.tip 9408)) (.tip 5841))) (.fork (.fork (.fork (.tip 1536) (.tip
    8496)) (.fork (.tip 4912) (.tip 12160))) (.fork (.fork (.tip 3216) (.tip 10320)) (.tip
    6720)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 192) (.tip 7040)) (.fork (.tip 3520)
    (.tip 10640))) (.fork (.fork (.tip 1856) (.tip 8848)) (.fork (.tip 5264) (.tip 12529)))) (.fork
    (.fork (.fork (.tip 992) (.tip 7920)) (.fork (.tip 4352) (.tip 11568))) (.fork (.fork (.tip
    2704) (.tip 9744)) (.tip 6144)))) (.fork (.fork (.fork (.fork (.tip 624) (.tip 7488)) (.fork
    (.tip 3936) (.tip 11120))) (.fork (.fork (.tip 2288) (.tip 9280)) (.tip 5728))) (.fork (.fork
    (.fork (.tip 1424) (.tip 8368)) (.fork (.tip 4816) (.tip 12048))) (.fork (.fork (.tip 3120)
    (.tip 10193)) (.tip 6592))))) (.fork (.fork (.fork (.fork (.fork (.tip 432) (.tip 7264)) (.fork
    (.tip 3728) (.tip 10880))) (.fork (.fork (.tip 2080) (.tip 9072)) (.fork (.tip 5488) (.tip
    12768)))) (.fork (.fork (.fork (.tip 1200) (.tip 8144)) (.fork (.tip 4576) (.tip 11793))) (.fork
    (.fork (.tip 2896) (.tip 9984)) (.tip 6368)))) (.fork (.fork (.fork (.fork (.tip 800) (.tip
    7696)) (.fork (.tip 4144) (.tip 11345))) (.fork (.fork (.tip 2512) (.tip 9520)) (.tip 5952)))
    (.fork (.fork (.fork (.tip 1648) (.tip 8608)) (.fork (.tip 5024) (.tip 12288))) (.fork (.fork
    (.tip 3312) (.tip 10432)) (.tip 6848))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 16) (.tip 6880)) (.fork (.tip 3345) (.tip 10464))) (.fork (.fork (.tip 1680)
    (.tip 8656)) (.fork (.tip 5072) (.tip 12336)))) (.fork (.fork (.fork (.tip 848) (.tip 7729))
    (.fork (.tip 4177) (.tip 11392))) (.fork (.fork (.tip 2544) (.tip 9553)) (.tip 5984)))) (.fork
    (.fork (.fork (.fork (.tip 465) (.tip 7312)) (.fork (.tip 3760) (.tip 10928))) (.fork (.fork
    (.tip 2128) (.tip 9120)) (.fork (.tip 5536) (.tip 12816)))) (.fork (.fork (.fork (.tip 1232)
    (.tip 8192)) (.fork (.tip 4624) (.tip 11840))) (.fork (.fork (.tip 2944) (.tip 10032)) (.tip
    6416))))) (.fork (.fork (.fork (.fork (.fork (.tip 240) (.tip 7072)) (.fork (.tip 3568) (.tip
    10688))) (.fork (.fork (.tip 1904) (.tip 8880)) (.fork (.tip 5297) (.tip 12576)))) (.fork (.fork
    (.fork (.tip 1024) (.tip 7968)) (.fork (.tip 4400) (.tip 11616))) (.fork (.fork (.tip 2736)
    (.tip 9776)) (.tip 6192)))) (.fork (.fork (.fork (.fork (.tip 656) (.tip 7536)) (.fork (.tip
    3968) (.tip 11152))) (.fork (.fork (.tip 2336) (.tip 9328)) (.tip 5776))) (.fork (.fork (.fork
    (.tip 1472) (.tip 8416)) (.fork (.tip 4848) (.tip 12096))) (.fork (.fork (.tip 3153) (.tip
    10240)) (.tip 6640)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 128) (.tip 6992))
    (.fork (.tip 3456) (.tip 10576))) (.fork (.fork (.tip 1792) (.tip 8768)) (.fork (.tip 5184)
    (.tip 12464)))) (.fork (.fork (.fork (.tip 944) (.tip 7840)) (.fork (.tip 4288) (.tip 11504)))
    (.fork (.fork (.tip 2641) (.tip 9664)) (.tip 6080)))) (.fork (.fork (.fork (.fork (.tip 561)
    (.tip 7424)) (.fork (.tip 3872) (.tip 11040))) (.fork (.fork (.tip 2224) (.tip 9216)) (.tip
    5649))) (.fork (.fork (.fork (.tip 1344) (.tip 8288)) (.fork (.tip 4736) (.tip 11968))) (.fork
    (.fork (.tip 3056) (.tip 10128)) (.tip 6528))))) (.fork (.fork (.fork (.fork (.fork (.tip 352)
    (.tip 7200)) (.fork (.tip 3664) (.tip 10801))) (.fork (.fork (.tip 2016) (.tip 8992)) (.fork
    (.tip 5424) (.tip 12688)))) (.fork (.fork (.fork (.tip 1136) (.tip 8064)) (.fork (.tip 4496)
    (.tip 11728))) (.fork (.fork (.tip 2832) (.tip 9904)) (.tip 6288)))) (.fork (.fork (.fork (.fork
    (.tip 752) (.tip 7632)) (.fork (.tip 4080) (.tip 11280))) (.fork (.fork (.tip 2432) (.tip 9440))
    (.tip 5888))) (.fork (.fork (.fork (.tip 1584) (.tip 8528)) (.fork (.tip 4945) (.tip 12208)))
    (.fork (.fork (.tip 3248) (.tip 10368)) (.tip 6768))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 80) (.tip 6929)) (.fork (.tip 3408) (.tip 10513))) (.fork (.fork (.tip 1744)
    (.tip 8704)) (.fork (.tip 5136) (.tip 12400)))) (.fork (.fork (.fork (.tip 896) (.tip 7792))
    (.fork (.tip 4224) (.tip 11441))) (.fork (.fork (.tip 2608) (.tip 9616)) (.tip 6032)))) (.fork
    (.fork (.fork (.fork (.tip 512) (.tip 7376)) (.fork (.tip 3824) (.tip 10976))) (.fork (.fork
    (.tip 2176) (.tip 9168)) (.tip 5600))) (.fork (.fork (.fork (.tip 1280) (.tip 8240)) (.fork
    (.tip 4688) (.tip 11904))) (.fork (.fork (.tip 3008) (.tip 10080)) (.tip 6464))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 288) (.tip 7136)) (.fork (.tip 3616) (.tip 10752))) (.fork (.fork
    (.tip 1952) (.tip 8944)) (.fork (.tip 5360) (.tip 12624)))) (.fork (.fork (.fork (.tip 1072)
    (.tip 8016)) (.fork (.tip 4433) (.tip 11664))) (.fork (.fork (.tip 2769) (.tip 9840)) (.tip
    6240)))) (.fork (.fork (.fork (.fork (.tip 689) (.tip 7569)) (.fork (.tip 4016) (.tip 11216)))
    (.fork (.fork (.tip 2385) (.tip 9392)) (.tip 5840))) (.fork (.fork (.fork (.tip 1521) (.tip
    8480)) (.fork (.tip 4896) (.tip 12145))) (.fork (.fork (.tip 3200) (.tip 10304)) (.tip
    6704)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 177) (.tip 7025)) (.fork (.tip 3505)
    (.tip 10624))) (.fork (.fork (.tip 1841) (.tip 8832)) (.fork (.tip 5248) (.tip 12528)))) (.fork
    (.fork (.fork (.tip 977) (.tip 7904)) (.fork (.tip 4336) (.tip 11552))) (.fork (.fork (.tip
    2688) (.tip 9728)) (.tip 6128)))) (.fork (.fork (.fork (.fork (.tip 608) (.tip 7473)) (.fork
    (.tip 3920) (.tip 11104))) (.fork (.fork (.tip 2272) (.tip 9265)) (.tip 5712))) (.fork (.fork
    (.fork (.tip 1408) (.tip 8352)) (.fork (.tip 4800) (.tip 12032))) (.fork (.fork (.tip 3104)
    (.tip 10192)) (.tip 6576))))) (.fork (.fork (.fork (.fork (.fork (.tip 416) (.tip 7249)) (.fork
    (.tip 3712) (.tip 10864))) (.fork (.fork (.tip 2065) (.tip 9056)) (.fork (.tip 5472) (.tip
    12752)))) (.fork (.fork (.fork (.tip 1184) (.tip 8128)) (.fork (.tip 4560) (.tip 11792))) (.fork
    (.fork (.tip 2880) (.tip 9968)) (.tip 6352)))) (.fork (.fork (.fork (.fork (.tip 785) (.tip
    7680)) (.fork (.tip 4128) (.tip 11344))) (.fork (.fork (.tip 2496) (.tip 9504)) (.tip 5936)))
    (.fork (.fork (.fork (.tip 1632) (.tip 8592)) (.fork (.tip 5008) (.tip 12272))) (.fork (.fork
    (.tip 3296) (.tip 10416)) (.tip 6832)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 48) (.tip 6912)) (.fork (.tip 3376) (.tip 10496))) (.fork (.fork (.tip 1712) (.tip
    8688)) (.fork (.tip 5104) (.tip 12368)))) (.fork (.fork (.fork (.tip 864) (.tip 7760)) (.fork
    (.tip 4208) (.tip 11424))) (.fork (.fork (.tip 2576) (.tip 9584)) (.tip 6001)))) (.fork (.fork
    (.fork (.fork (.tip 496) (.tip 7344)) (.fork (.tip 3792) (.tip 10944))) (.fork (.fork (.tip
    2144) (.tip 9137)) (.fork (.tip 5568) (.tip 12848)))) (.fork (.fork (.fork (.tip 1264) (.tip
    8209)) (.fork (.tip 4656) (.tip 11872))) (.fork (.fork (.tip 2976) (.tip 10048)) (.tip 6448)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 256) (.tip 7104)) (.fork (.tip 3584) (.tip 10720)))
    (.fork (.fork (.tip 1936) (.tip 8912)) (.fork (.tip 5328) (.tip 12593)))) (.fork (.fork (.fork
    (.tip 1041) (.tip 7985)) (.fork (.tip 4416) (.tip 11633))) (.fork (.fork (.tip 2752) (.tip
    9808)) (.tip 6224)))) (.fork (.fork (.fork (.fork (.tip 672) (.tip 7552)) (.fork (.tip 3985)
    (.tip 11184))) (.fork (.fork (.tip 2368) (.tip 9360)) (.tip 5808))) (.fork (.fork (.fork (.tip
    1504) (.tip 8448)) (.fork (.tip 4880) (.tip 12128))) (.fork (.fork (.tip 3184) (.tip 10272))
    (.tip 6672)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 160) (.tip 7008)) (.fork (.tip
    3488) (.tip 10608))) (.fork (.fork (.tip 1824) (.tip 8800)) (.fork (.tip 5216) (.tip 12496))))
    (.fork (.fork (.fork (.tip 960) (.tip 7872)) (.fork (.tip 4305) (.tip 11520))) (.fork (.fork
    (.tip 2672) (.tip 9696)) (.tip 6097)))) (.fork (.fork (.fork (.fork (.tip 592) (.tip 7456))
    (.fork (.tip 3889) (.tip 11072))) (.fork (.fork (.tip 2256) (.tip 9248)) (.tip 5680))) (.fork
    (.fork (.fork (.tip 1376) (.tip 8320)) (.fork (.tip 4768) (.tip 12000))) (.fork (.fork (.tip
    3088) (.tip 10160)) (.tip 6545))))) (.fork (.fork (.fork (.fork (.fork (.tip 384) (.tip 7232))
    (.fork (.tip 3696) (.tip 10832))) (.fork (.fork (.tip 2048) (.tip 9024)) (.fork (.tip 5440)
    (.tip 12720)))) (.fork (.fork (.fork (.tip 1152) (.tip 8096)) (.fork (.tip 4528) (.tip 11760)))
    (.fork (.fork (.tip 2848) (.tip 9936)) (.tip 6320)))) (.fork (.fork (.fork (.fork (.tip 768)
    (.tip 7664)) (.fork (.tip 4096) (.tip 11312))) (.fork (.fork (.tip 2464) (.tip 9472)) (.tip
    5905))) (.fork (.fork (.fork (.tip 1600) (.tip 8560)) (.fork (.tip 4976) (.tip 12240))) (.fork
    (.fork (.tip 3264) (.tip 10385)) (.tip 6800))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 112) (.tip 6960)) (.fork (.tip 3424) (.tip 10544))) (.fork (.fork (.tip 1776) (.tip
    8736)) (.fork (.tip 5168) (.tip 12432)))) (.fork (.fork (.fork (.tip 913) (.tip 7824)) (.fork
    (.tip 4256) (.tip 11472))) (.fork (.fork (.tip 2624) (.tip 9648)) (.tip 6064)))) (.fork (.fork
    (.fork (.fork (.tip 544) (.tip 7392)) (.fork (.tip 3840) (.tip 11008))) (.fork (.fork (.tip
    2193) (.tip 9184)) (.tip 5632))) (.fork (.fork (.fork (.tip 1312) (.tip 8272)) (.fork (.tip
    4704) (.tip 11936))) (.fork (.fork (.tip 3025) (.tip 10097)) (.tip 6496))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 320) (.tip 7168)) (.fork (.tip 3633) (.tip 10784))) (.fork (.fork
    (.tip 1984) (.tip 8976)) (.fork (.tip 5392) (.tip 12656)))) (.fork (.fork (.fork (.tip 1104)
    (.tip 8048)) (.fork (.tip 4464) (.tip 11696))) (.fork (.fork (.tip 2800) (.tip 9872)) (.tip
    6257)))) (.fork (.fork (.fork (.fork (.tip 720) (.tip 7600)) (.fork (.tip 4048) (.tip 11248)))
    (.fork (.fork (.tip 2416) (.tip 9424)) (.tip 5856))) (.fork (.fork (.fork (.tip 1552) (.tip
    8497)) (.fork (.tip 4928) (.tip 12176))) (.fork (.fork (.tip 3217) (.tip 10336)) (.tip
    6736)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 208) (.tip 7056)) (.fork (.tip 3536)
    (.tip 10656))) (.fork (.fork (.tip 1872) (.tip 8849)) (.fork (.tip 5280) (.tip 12544)))) (.fork
    (.fork (.fork (.tip 1008) (.tip 7936)) (.fork (.tip 4368) (.tip 11584))) (.fork (.fork (.tip
    2705) (.tip 9745)) (.tip 6160)))) (.fork (.fork (.fork (.fork (.tip 625) (.tip 7504)) (.fork
    (.tip 3952) (.tip 11121))) (.fork (.fork (.tip 2304) (.tip 9296)) (.tip 5744))) (.fork (.fork
    (.fork (.tip 1440) (.tip 8384)) (.fork (.tip 4817) (.tip 12064))) (.fork (.fork (.tip 3136)
    (.tip 10208)) (.tip 6608))))) (.fork (.fork (.fork (.fork (.fork (.tip 448) (.tip 7280)) (.fork
    (.tip 3729) (.tip 10896))) (.fork (.fork (.tip 2096) (.tip 9088)) (.fork (.tip 5504) (.tip
    12784)))) (.fork (.fork (.fork (.tip 1201) (.tip 8160)) (.fork (.tip 4592) (.tip 11808))) (.fork
    (.fork (.tip 2912) (.tip 10000)) (.tip 6384)))) (.fork (.fork (.fork (.fork (.tip 816) (.tip
    7712)) (.fork (.tip 4160) (.tip 11360))) (.fork (.fork (.tip 2513) (.tip 9536)) (.tip 5968)))
    (.fork (.fork (.fork (.tip 1649) (.tip 8624)) (.fork (.tip 5040) (.tip 12304))) (.fork (.fork
    (.tip 3328) (.tip 10448)) (.tip 6864)))))))))) σ)
  numSlots := 932
  kept := Store.get step20Kept
  numPivots := 238
  pivot := Store.get step20Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 0) (.tip 101)) (.fork (.tip 532) (.tip 623))) (.fork (.fork (.tip 168) (.tip 912))
    (.fork (.tip 519) (.tip 1290)))) (.fork (.fork (.fork (.tip 78) (.tip 244)) (.fork (.tip 673)
    (.tip 74))) (.fork (.fork (.tip 255) (.tip 193)) (.tip 335)))) (.fork (.fork (.fork (.fork (.tip
    166) (.tip 765)) (.fork (.tip 375) (.tip 1149))) (.fork (.fork (.tip 210) (.tip 966)) (.fork
    (.tip 226) (.tip 1356)))) (.fork (.fork (.fork (.tip 108) (.tip 694)) (.fork (.tip 468) (.tip
    491))) (.fork (.fork (.tip 300) (.tip 1056)) (.tip 648))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 21) (.tip 263)) (.fork (.tip 357) (.tip 346))) (.fork (.fork (.tip 189) (.tip 939)) (.fork
    (.tip 298) (.tip 121)))) (.fork (.fork (.fork (.tip 437) (.tip 478)) (.fork (.tip 438) (.tip
    559))) (.fork (.fork (.tip 276) (.tip 1029)) (.tip 621)))) (.fork (.fork (.fork (.fork (.tip 60)
    (.tip 340)) (.fork (.tip 473) (.tip 1170))) (.fork (.fork (.tip 212) (.tip 984)) (.tip 582)))
    (.fork (.fork (.fork (.tip 144) (.tip 882)) (.fork (.tip 495) (.tip 545))) (.fork (.fork (.tip
    73) (.tip 145)) (.tip 678)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 629) (.tip 723))
    (.fork (.tip 43) (.tip 1110))) (.fork (.fork (.tip 332) (.tip 539)) (.fork (.tip 665) (.tip
    1311)))) (.fork (.fork (.fork (.tip 87) (.tip 380)) (.fork (.tip 368) (.tip 1203))) (.fork
    (.fork (.tip 502) (.tip 593)) (.tip 275)))) (.fork (.fork (.fork (.fork (.tip 661) (.tip 481))
    (.fork (.tip 387) (.tip 394))) (.fork (.fork (.tip 219) (.tip 385)) (.tip 181))) (.fork (.fork
    (.fork (.tip 120) (.tip 635)) (.fork (.tip 509) (.tip 607))) (.fork (.fork (.tip 309) (.tip
    1065)) (.tip 666))))) (.fork (.fork (.fork (.fork (.fork (.tip 167) (.tip 750)) (.fork (.tip
    366) (.tip 1137))) (.fork (.fork (.tip 578) (.tip 344)) (.fork (.tip 511) (.tip 1338)))) (.fork
    (.fork (.fork (.tip 640) (.tip 650)) (.fork (.tip 444) (.tip 1224))) (.fork (.fork (.tip 172)
    (.tip 1041)) (.tip 633)))) (.fork (.fork (.fork (.fork (.tip 69) (.tip 792)) (.fork (.tip 688)
    (.tip 1182))) (.fork (.fork (.tip 500) (.tip 191)) (.tip 185))) (.fork (.fork (.fork (.tip 159)
    (.tip 900)) (.fork (.tip 136) (.tip 1272))) (.fork (.fork (.tip 327) (.tip 619)) (.tip
    702))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 103)) (.fork (.tip
    342) (.tip 595))) (.fork (.fork (.tip 174) (.tip 590)) (.fork (.tip 525) (.tip 1302)))) (.fork
    (.fork (.fork (.tip 209) (.tip 807)) (.fork (.tip 674) (.tip 655))) (.fork (.fork (.tip 261)
    (.tip 1011)) (.tip 606)))) (.fork (.fork (.fork (.fork (.tip 59) (.tip 771)) (.fork (.tip 381)
    (.tip 467))) (.fork (.fork (.tip 644) (.tip 163)) (.tip 157))) (.fork (.fork (.fork (.tip 710)
    (.tip 858)) (.fork (.tip 480) (.tip 568))) (.fork (.fork (.tip 40) (.tip 388)) (.tip 569)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 738)) (.fork (.tip 293) (.tip 425))) (.fork
    (.fork (.tip 470) (.tip 945)) (.fork (.tip 546) (.tip 1329)))) (.fork (.fork (.fork (.tip 96)
    (.tip 831)) (.fork (.tip 7) (.tip 1218))) (.fork (.fork (.tip 282) (.tip 1035)) (.tip 401))))
    (.fork (.fork (.fork (.fork (.tip 205) (.tip 484)) (.fork (.tip 396) (.tip 1176))) (.fork (.fork
    (.tip 240) (.tip 990)) (.tip 588))) (.fork (.fork (.fork (.tip 169) (.tip 894)) (.fork (.tip
    179) (.tip 118))) (.fork (.fork (.tip 371) (.tip 463)) (.tip 690)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 34) (.tip 262)) (.fork (.tip 214) (.tip 575))) (.fork (.fork (.tip
    352) (.tip 936)) (.fork (.tip 151) (.tip 1317)))) (.fork (.fork (.fork (.tip 601) (.tip 433))
    (.fork (.tip 429) (.tip 410))) (.fork (.fork (.tip 230) (.tip 113)) (.tip 612)))) (.fork (.fork
    (.fork (.fork (.tip 77) (.tip 547)) (.fork (.tip 393) (.tip 553))) (.fork (.fork (.tip 671)
    (.tip 439)) (.tip 576))) (.fork (.fork (.fork (.tip 132) (.tip 587)) (.fork (.tip 91) (.tip
    445))) (.fork (.fork (.tip 14) (.tip 1071)) (.tip 669))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 67) (.tip 28)) (.fork (.tip 311) (.tip 1143))) (.fork (.fork (.tip 496) (.tip 957)) (.fork
    (.tip 374) (.tip 1347)))) (.fork (.fork (.fork (.tip 323) (.tip 551)) (.fork (.tip 456) (.tip
    565))) (.fork (.fork (.tip 23) (.tip 1050)) (.tip 642)))) (.fork (.fork (.fork (.fork (.tip 124)
    (.tip 269)) (.fork (.tip 408) (.tip 1188))) (.fork (.fork (.tip 131) (.tip 274)) (.tip 597)))
    (.fork (.fork (.fork (.tip 350) (.tip 906)) (.fork (.tip 510) (.tip 1281))) (.fork (.fork (.tip
    662) (.tip 1095)) (.tip 708)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 3) (.tip 56)) (.fork (.tip 339) (.tip 247))) (.fork (.fork (.tip 171) (.tip 915)) (.fork
    (.tip 522) (.tip 1296)))) (.fork (.fork (.fork (.tip 110) (.tip 804)) (.fork (.tip 417) (.tip
    556))) (.fork (.fork (.tip 258) (.tip 1008)) (.tip 187)))) (.fork (.fork (.fork (.fork (.tip 45)
    (.tip 768)) (.fork (.tip 378) (.tip 443))) (.fork (.fork (.tip 581) (.tip 969)) (.fork (.tip
    229) (.tip 1362)))) (.fork (.fork (.fork (.tip 111) (.tip 855)) (.fork (.tip 474) (.tip 313)))
    (.fork (.fork (.tip 13) (.tip 278)) (.tip 654))))) (.fork (.fork (.fork (.fork (.fork (.tip 11)
    (.tip 107)) (.fork (.tip 116) (.tip 1125))) (.fork (.fork (.tip 192) (.tip 942)) (.fork (.tip
    543) (.tip 1326)))) (.fork (.fork (.fork (.tip 610) (.tip 828)) (.fork (.tip 281) (.tip 562)))
    (.fork (.fork (.tip 272) (.tip 1032)) (.tip 627)))) (.fork (.fork (.fork (.fork (.tip 68) (.tip
    341)) (.fork (.tip 364) (.tip 1173))) (.fork (.fork (.tip 234) (.tip 987)) (.tip 585))) (.fork
    (.fork (.fork (.tip 150) (.tip 888)) (.fork (.tip 498) (.tip 1266))) (.fork (.fork (.tip 321)
    (.tip 310)) (.tip 684)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 494) (.tip 140))
    (.fork (.tip 76) (.tip 1113))) (.fork (.fork (.tip 419) (.tip 930)) (.fork (.tip 614) (.tip
    1314)))) (.fork (.fork (.fork (.tip 407) (.tip 406)) (.fork (.tip 175) (.tip 521))) (.fork
    (.fork (.tip 270) (.tip 1023)) (.tip 646)))) (.fork (.fork (.fork (.fork (.tip 54) (.tip 376))
    (.fork (.tip 217) (.tip 308))) (.fork (.fork (.tip 670) (.tip 271)) (.tip 573))) (.fork (.fork
    (.fork (.tip 126) (.tip 359)) (.fork (.tip 25) (.tip 290))) (.fork (.fork (.tip 312) (.tip
    1068)) (.tip 241))))) (.fork (.fork (.fork (.fork (.fork (.tip 37) (.tip 756)) (.fork (.tip 369)
    (.tip 1140))) (.fork (.fork (.tip 664) (.tip 266)) (.fork (.tip 512) (.tip 1341)))) (.fork
    (.fork (.fork (.tip 641) (.tip 317)) (.fork (.tip 450) (.tip 1230))) (.fork (.fork (.tip 173)
    (.tip 1047)) (.tip 639)))) (.fork (.fork (.fork (.fork (.tip 227) (.tip 268)) (.fork (.tip 689)
    (.tip 1185))) (.fork (.fork (.tip 246) (.tip 32)) (.tip 160))) (.fork (.fork (.fork (.tip 329)
    (.tip 903)) (.fork (.tip 507) (.tip 1278))) (.fork (.fork (.tip 155) (.tip 1092)) (.tip
    705))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 720)) (.fork (.tip
    455) (.tip 1107))) (.fork (.fork (.tip 177) (.tip 536)) (.fork (.tip 528) (.tip 1308)))) (.fork
    (.fork (.fork (.tip 637) (.tip 810)) (.fork (.tip 423) (.tip 1200))) (.fork (.fork (.tip 527)
    (.tip 1014)) (.tip 609)))) (.fork (.fork (.fork (.fork (.tip 284) (.tip 338)) (.fork (.tip 392)
    (.tip 469))) (.fork (.fork (.tip 676) (.tip 164)) (.tip 232))) (.fork (.fork (.fork (.tip 686)
    (.tip 861)) (.fork (.tip 446) (.tip 400))) (.fork (.fork (.tip 355) (.tip 460)) (.tip 660)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 58) (.tip 744)) (.fork (.tip 325) (.tip 667))) (.fork
    (.fork (.tip 584) (.tip 343)) (.fork (.tip 549) (.tip 1332)))) (.fork (.fork (.fork (.tip 102)
    (.tip 834)) (.fork (.tip 441) (.tip 1221))) (.fork (.fork (.tip 285) (.tip 1038)) (.tip 238))))
    (.fork (.fork (.fork (.fork (.tip 66) (.tip 789)) (.fork (.tip 402) (.tip 1179))) (.fork (.fork
    (.tip 499) (.tip 993)) (.tip 458))) (.fork (.fork (.fork (.tip 156) (.tip 897)) (.fork (.tip 61)
    (.tip 1269))) (.fork (.fork (.tip 586) (.tip 391)) (.tip 696)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 18) (.tip 729)) (.fork (.tip 354) (.tip 698))) (.fork (.fork (.tip 186)
    (.tip 412)) (.fork (.tip 370) (.tip 149)))) (.fork (.fork (.fork (.tip 93) (.tip 436)) (.fork
    (.tip 435) (.tip 320))) (.fork (.fork (.tip 256) (.tip 4)) (.tip 618)))) (.fork (.fork (.fork
    (.fork (.tip 202) (.tip 783)) (.fork (.tip 472) (.tip 604))) (.fork (.fork (.tip 225) (.tip
    981)) (.tip 579))) (.fork (.fork (.fork (.tip 138) (.tip 876)) (.fork (.tip 223) (.tip 449)))
    (.fork (.fork (.tip 71) (.tip 197)) (.tip 675))))) (.fork (.fork (.fork (.fork (.fork (.tip 203)
    (.tip 762)) (.fork (.tip 682) (.tip 1146))) (.fork (.fork (.tip 207) (.tip 485)) (.fork (.tip
    79) (.tip 1353)))) (.fork (.fork (.fork (.tip 19) (.tip 846)) (.fork (.tip 462) (.tip 566)))
    (.fork (.fork (.tip 294) (.tip 1053)) (.tip 645)))) (.fork (.fork (.fork (.fork (.tip 75) (.tip
    142)) (.fork (.tip 452) (.tip 488))) (.fork (.fork (.tip 421) (.tip 304)) (.tip 600))) (.fork
    (.fork (.fork (.tip 571) (.tip 909)) (.fork (.tip 513) (.tip 1287))) (.fork (.fork (.tip 529)
    (.tip 1098)) (.tip 711))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 1) (.tip 714)) (.fork (.tip 530) (.tip 1101))) (.fork (.fork (.tip 572) (.tip 589)) (.fork
    (.tip 430) (.tip 1293)))) (.fork (.fork (.fork (.tip 208) (.tip 143)) (.fork (.tip 362) (.tip
    1194))) (.fork (.fork (.tip 422) (.tip 305)) (.tip 603)))) (.fork (.fork (.fork (.fork (.tip 17)
    (.tip 109)) (.fork (.tip 683) (.tip 466))) (.fork (.fork (.tip 643) (.tip 85)) (.fork (.tip 561)
    (.tip 1359)))) (.fork (.fork (.fork (.tip 20) (.tip 852)) (.fork (.tip 471) (.tip 1239))) (.fork
    (.fork (.tip 303) (.tip 409)) (.tip 651))))) (.fork (.fork (.fork (.fork (.fork (.tip 52) (.tip
    732)) (.fork (.tip 292) (.tip 1122))) (.fork (.fork (.tip 580) (.tip 413)) (.fork (.tip 152)
    (.tip 64)))) (.fork (.fork (.fork (.tip 691) (.tip 825)) (.fork (.tip 220) (.tip 1215))) (.fork
    (.fork (.tip 133) (.tip 5)) (.tip 624)))) (.fork (.fork (.fork (.fork (.tip 319) (.tip 265))
    (.fork (.tip 703) (.tip 598))) (.fork (.fork (.tip 231) (.tip 260)) (.tip 334))) (.fork (.fork
    (.fork (.tip 147) (.tip 885)) (.fork (.tip 178) (.tip 1263))) (.fork (.fork (.tip 41) (.tip
    1077)) (.tip 681)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 82)) (.fork
    (.tip 348) (.tip 574))) (.fork (.fork (.tip 180) (.tip 927)) (.fork (.tip 531) (.tip 280))))
    (.fork (.fork (.fork (.tip 577) (.tip 813)) (.fork (.tip 505) (.tip 706))) (.fork (.fork (.tip
    398) (.tip 1020)) (.tip 700)))) (.fork (.fork (.fork (.fork (.tip 287) (.tip 777)) (.fork (.tip
    390) (.tip 1161))) (.fork (.fork (.tip 677) (.tip 975)) (.tip 233))) (.fork (.fork (.fork (.tip
    123) (.tip 867)) (.fork (.tip 486) (.tip 1251))) (.fork (.fork (.tip 356) (.tip 461)) (.tip
    658))))) (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 753)) (.fork (.tip 326) (.tip 668)))
    (.fork (.fork (.tip 201) (.tip 951)) (.fork (.tip 373) (.tip 221)))) (.fork (.fork (.fork (.tip
    322) (.tip 837)) (.fork (.tip 447) (.tip 1227))) (.fork (.fork (.tip 22) (.tip 1044)) (.tip
    636)))) (.fork (.fork (.fork (.fork (.tip 403) (.tip 795)) (.fork (.tip 451) (.tip 299))) (.fork
    (.fork (.tip 243) (.tip 996)) (.tip 594))) (.fork (.fork (.fork (.tip 349) (.tip 503)) (.fork
    (.tip 62) (.tip 1275))) (.fork (.fork (.tip 289) (.tip 1089)) (.tip 97))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 628) (.tip 98)) (.fork (.tip 448) (.tip 248))) (.fork
    (.fork (.tip 548) (.tip 921)) (.fork (.tip 137) (.tip 1305)))) (.fork (.fork (.fork (.tip 84)
    (.tip 379)) (.fork (.tip 420) (.tip 557))) (.fork (.fork (.tip 264) (.tip 592)) (.tip 188))))
    (.fork (.fork (.fork (.fork (.tip 48) (.tip 475)) (.fork (.tip 538) (.tip 1155))) (.fork (.fork
    (.tip 216) (.tip 112)) (.tip 567))) (.fork (.fork (.fork (.tip 114) (.tip 634)) (.fork (.tip
    508) (.tip 1245))) (.fork (.fork (.tip 616) (.tip 1062)) (.tip 657))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 27) (.tip 741)) (.fork (.tip 363) (.tip 1131))) (.fork (.fork (.tip 195)
    (.tip 948)) (.fork (.tip 154) (.tip 83)))) (.fork (.fork (.fork (.tip 99) (.tip 649)) (.fork
    (.tip 89) (.tip 563))) (.fork (.fork (.tip 524) (.tip 257)) (.tip 630)))) (.fork (.fork (.fork
    (.fork (.tip 80) (.tip 302)) (.fork (.tip 399) (.tip 250))) (.fork (.fork (.tip 608) (.tip 416))
    (.tip 184))) (.fork (.fork (.fork (.tip 95) (.tip 382)) (.fork (.tip 501) (.tip 254))) (.fork
    (.fork (.tip 324) (.tip 1083)) (.tip 693)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    2) (.tip 122)) (.fork (.tip 44) (.tip 1116))) (.fork (.fork (.tip 200) (.tip 517)) (.fork (.tip
    537) (.tip 1320)))) (.fork (.fork (.fork (.tip 434) (.tip 819)) (.fork (.tip 432) (.tip 1209)))
    (.fork (.fork (.tip 273) (.tip 46)) (.tip 615)))) (.fork (.fork (.fork (.fork (.tip 57) (.tip
    377)) (.fork (.tip 218) (.tip 1167))) (.fork (.fork (.tip 222) (.tip 386)) (.tip 53))) (.fork
    (.fork (.fork (.tip 135) (.tip 873)) (.fork (.tip 492) (.tip 1257))) (.fork (.fork (.tip 315)
    (.tip 307)) (.tip 672))))) (.fork (.fork (.fork (.fork (.fork (.tip 39) (.tip 50)) (.fork (.tip
    372) (.tip 442))) (.fork (.fork (.tip 395) (.tip 960)) (.fork (.tip 555) (.tip 1350)))) (.fork
    (.fork (.fork (.tip 127) (.tip 843)) (.fork (.tip 459) (.tip 490))) (.fork (.fork (.tip 291)
    (.tip 115)) (.tip 605)))) (.fork (.fork (.fork (.fork (.tip 26) (.tip 798)) (.fork (.tip 411)
    (.tip 625))) (.fork (.fork (.tip 252) (.tip 1002)) (.tip 161))) (.fork (.fork (.fork (.tip 165)
    (.tip 296)) (.fork (.tip 328) (.tip 1284))) (.fork (.fork (.tip 333) (.tip 622)) (.tip
    100)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip 717)) (.fork
    (.tip 533) (.tip 1104))) (.fork (.fork (.tip 638) (.tip 918)) (.fork (.tip 331) (.tip 1299))))
    (.fork (.fork (.fork (.tip 81) (.tip 245)) (.fork (.tip 367) (.tip 1197))) (.fork (.fork (.tip
    526) (.tip 523)) (.tip 314)))) (.fork (.fork (.fork (.fork (.tip 283) (.tip 337)) (.fork (.tip
    361) (.tip 1152))) (.fork (.fork (.tip 213) (.tip 86)) (.fork (.tip 564) (.tip 1365)))) (.fork
    (.fork (.fork (.tip 685) (.tip 695)) (.fork (.tip 477) (.tip 1242))) (.fork (.fork (.tip 306)
    (.tip 1059)) (.tip 544))))) (.fork (.fork (.fork (.fork (.fork (.tip 24) (.tip 735)) (.fork
    (.tip 360) (.tip 1128))) (.fork (.fork (.tip 583) (.tip 602)) (.fork (.tip 541) (.tip 65))))
    (.fork (.fork (.fork (.tip 692) (.tip 479)) (.fork (.tip 88) (.tip 560))) (.fork (.fork (.tip
    279) (.tip 626)) (.tip 631)))) (.fork (.fork (.fork (.fork (.tip 63) (.tip 301)) (.fork (.tip
    704) (.tip 707))) (.fork (.fork (.tip 237) (.tip 190)) (.tip 457))) (.fork (.fork (.fork (.tip
    153) (.tip 891)) (.fork (.tip 295) (.tip 253))) (.fork (.fork (.tip 358) (.tip 1080)) (.tip
    687)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 726)) (.fork (.tip 351)
    (.tip 697))) (.fork (.fork (.tip 183) (.tip 933)) (.fork (.tip 534) (.tip 148)))) (.fork (.fork
    (.fork (.tip 90) (.tip 816)) (.fork (.tip 506) (.tip 1206))) (.fork (.fork (.tip 424) (.tip
    1026)) (.tip 701)))) (.fork (.fork (.fork (.fork (.tip 316) (.tip 780)) (.fork (.tip 347) (.tip
    1164))) (.fork (.fork (.tip 211) (.tip 978)) (.tip 182))) (.fork (.fork (.fork (.tip 129) (.tip
    870)) (.fork (.tip 489) (.tip 1254))) (.fork (.fork (.tip 70) (.tip 196)) (.tip 659))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 36) (.tip 759)) (.fork (.tip 535) (.tip 199))) (.fork (.fork
    (.tip 204) (.tip 954)) (.fork (.tip 552) (.tip 1344)))) (.fork (.fork (.fork (.tip 105) (.tip
    840)) (.fork (.tip 453) (.tip 1233))) (.fork (.fork (.tip 288) (.tip 134)) (.tip 239)))) (.fork
    (.fork (.fork (.fork (.tip 72) (.tip 514)) (.fork (.tip 405) (.tip 487))) (.fork (.fork (.tip
    249) (.tip 999)) (.tip 236))) (.fork (.fork (.fork (.tip 162) (.tip 224)) (.fork (.tip 94) (.tip
    515))) (.fork (.fork (.tip 330) (.tip 620)) (.tip 139))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 493) (.tip 104)) (.fork (.tip 345) (.tip 596))) (.fork (.fork (.tip 418)
    (.tip 924)) (.fork (.tip 613) (.tip 49)))) (.fork (.fork (.fork (.tip 482) (.tip 550)) (.fork
    (.tip 426) (.tip 656))) (.fork (.fork (.tip 267) (.tip 1017)) (.tip 259)))) (.fork (.fork (.fork
    (.fork (.tip 51) (.tip 774)) (.fork (.tip 384) (.tip 1158))) (.fork (.fork (.tip 599) (.tip
    972)) (.tip 570))) (.fork (.fork (.fork (.tip 117) (.tip 864)) (.fork (.tip 483) (.tip 1248)))
    (.fork (.fork (.tip 617) (.tip 389)) (.tip 663))))) (.fork (.fork (.fork (.fork (.fork (.tip 30)
    (.tip 747)) (.fork (.tip 146) (.tip 1134))) (.fork (.fork (.tip 198) (.tip 415)) (.fork (.tip
    454) (.tip 1335)))) (.fork (.fork (.fork (.tip 611) (.tip 679)) (.fork (.tip 8) (.tip 404)))
    (.fork (.fork (.tip 194) (.tip 428)) (.tip 632)))) (.fork (.fork (.fork (.fork (.tip 206) (.tip
    170)) (.fork (.tip 365) (.tip 397))) (.fork (.fork (.tip 130) (.tip 31)) (.tip 591))) (.fork
    (.fork (.fork (.tip 286) (.tip 383)) (.fork (.tip 504) (.tip 119))) (.fork (.fork (.tip 542)
    (.tip 1086)) (.tip 699)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 35) (.tip 106))
    (.fork (.tip 215) (.tip 1119))) (.fork (.fork (.tip 353) (.tip 518)) (.fork (.tip 540) (.tip
    1323)))) (.fork (.fork (.fork (.tip 709) (.tip 822)) (.fork (.tip 176) (.tip 1212))) (.fork
    (.fork (.tip 158) (.tip 47)) (.tip 647)))) (.fork (.fork (.fork (.fork (.tip 38) (.tip 786))
    (.fork (.tip 427) (.tip 554))) (.fork (.fork (.tip 228) (.tip 440)) (.tip 235))) (.fork (.fork
    (.fork (.tip 141) (.tip 879)) (.fork (.tip 92) (.tip 1260))) (.fork (.fork (.tip 318) (.tip
    1074)) (.tip 242))))) (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip 29)) (.fork (.tip 464)
    (.tip 520))) (.fork (.fork (.tip 497) (.tip 963)) (.fork (.tip 558) (.tip 653)))) (.fork (.fork
    (.fork (.tip 128) (.tip 849)) (.fork (.tip 465) (.tip 1236))) (.fork (.fork (.tip 297) (.tip
    277)) (.tip 680)))) (.fork (.fork (.fork (.fork (.tip 125) (.tip 801)) (.fork (.tip 414) (.tip
    1191))) (.fork (.fork (.tip 251) (.tip 1005)) (.tip 712))) (.fork (.fork (.fork (.tip 431) (.tip
    476)) (.fork (.tip 516) (.tip 713))) (.fork (.fork (.tip 336) (.tip 652)) (.tip 55)))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x2b52994464d212293ab4daf2acc710])) (.tip ([0x2b52994294d212463accdaf2ab4710])))
    (.fork (.tip ([0x2b529942d4ca52483accdc62abc710])) (.tip ([0x2b529942d4ccd2483b18daf2aa4710]))))
    (.fork (.fork (.tip ([0x2b52994294cbd2463b20db32ab4710])) (.tip
    ([0x2b529942d4ca52483accdc62abc710]))) (.tip ([0x2b52994484ca52463accdaf2ab4710])))) (.fork
    (.fork (.fork (.tip ([0x2b52994294cb52483accdaf2b18710])) (.tip
    ([0x2b52994334ca52463b20daf2ab4710]))) (.tip ([0x2b529942d4ca52463b20daf2acc710]))) (.fork
    (.fork (.tip ([0x2b52994294d212463ab4db32abc710])) (.tip ([0x2b529942f4d212463accda92ab4710])))
    (.tip ([0x2b52994464ca52483accdad2abc710]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2b529942d4d192483accdaf2aa4710])) (.tip ([0x2b529942d4ca52483accdc62abc710]))) (.fork (.tip
    ([0x2b529942d4ca52483accdc62abc710])) (.tip ([0x2b529942d4ca52333b18dc82abc710])))) (.fork
    (.fork (.tip ([0x2b52994484ca522f3accdc62ab4710])) (.tip ([0x2b529942d4ca52463accdc82abc710])))
    (.tip ([0x2b52994484ca522f3accdc62ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994484ca52333b18daf2ab4710])) (.tip ([0x2b52994294cbd2463b20db32ab4710]))) (.tip
    ([0x2b52994294d212463ab4db32abc710]))) (.fork (.fork (.tip ([0x2b52994484ca522d3b18db32abc710]))
    (.tip ([0x2b52994294cb52483b18db32abc710]))) (.tip ([0x2b529942d4d212293abcdb32b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b52994464d212293accdaf2ab4710])) (.tip
    ([0x2b529942d4ca522f3accdc62b20710]))) (.fork (.tip ([0x2b529942d4ca52463accdc82abc710])) (.tip
    ([0x2b529942d4d192483accda92abc710])))) (.fork (.fork (.tip
    ([0x2b52994484ca522f3accdc62ab4710])) (.tip ([0x2b52994294d2122d3b18db32abc710]))) (.tip
    ([0x2b52994484ca522f3b18db32ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4d212293accdaf2b18710])) (.tip ([0x2b529942f4d212463aa4db32ab4710]))) (.tip
    ([0x2b52994334ca52483b18daf2ab4710]))) (.fork (.fork (.tip ([0x2b52994294d212333b18daf2ab4710]))
    (.tip ([0x2b529942d4ca52483b18db32abc710]))) (.tip ([0x2b529942d4ca52463accdaf2b20710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d2122d3b18daf2acc710])) (.tip
    ([0x2b52994294cb52463abcdb32b20710]))) (.tip ([0x2b52994294d212463ab4daf2acc710]))) (.fork
    (.fork (.tip ([0x2b52994294cbd2463accdc82ab4710])) (.tip ([0x2b529942f4ca52463b20db32ab4710])))
    (.tip ([0x2b52994294d192483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4ccd2463b20daf2aa4710])) (.tip ([0x2b529942d4ca52483b18db32abc710]))) (.tip
    ([0x2b52994294d192483accdaf2ab4710]))) (.fork (.fork (.tip ([0x2b52994484ca522d3b18db32abc710]))
    (.tip ([0x2b529942f4ccd2483b18da92ab4710]))) (.tip ([0x2b529942d4ca52483accdaf2b18710])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b529942d4d212293abcdb32b18710])) (.tip
    ([0x2b529942d4d212463accdaf2aa4710]))) (.fork (.tip ([0x2b529942d4d212463accda92abc710])) (.tip
    ([0x2b529942d4d192483aa4db32abc710])))) (.fork (.fork (.tip
    ([0x2b52994294cbd2483b18db32ab4710])) (.tip ([0x2b52994294cb52483accdc62abc710]))) (.tip
    ([0x2b529942d4d192483accdaf2aa4710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4ca52463accdaf2b20710])) (.tip ([0x2b52994484ca52463abcdb32ab4710]))) (.tip
    ([0x2b52994464ca52483accdaf2ab4710]))) (.fork (.fork (.tip ([0x2b52994294d212463accdaf2ab4710]))
    (.tip ([0x2b529942d4d212293b18db32abc710]))) (.tip ([0x2b529942d4d212293accdaf2b18710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d192483accdad2abc710])) (.tip
    ([0x2b52994294cb52483abcdb32b18710]))) (.tip ([0x2b529942d4d212293b18daf2acc710]))) (.fork
    (.fork (.tip ([0x2b52994294ccd2463b20dad2abc710])) (.tip ([0x2b529942d4ca52483b18db32abc710])))
    (.tip ([0x2b52994334ca52483b18dad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4d212463accdaf2aa4710])) (.tip ([0x2b529942d4ca52463b20db32abc710]))) (.tip
    ([0x2b52994334ca52483b18daf2ab4710]))) (.fork (.fork (.tip ([0x2b52994294d212463accdad2abc710]))
    (.tip ([0x2b529942f4d192483accda92ab4710]))) (.tip ([0x2b52994294cb52483abcdb32b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b52994464ca52483accdad2abc710])) (.tip
    ([0x2b529942d4d212463aa4daf2acc710]))) (.fork (.tip ([0x2b52994484ca522d3accdc62abc710])) (.tip
    ([0x2b529942d4ca52483b18db32abc710])))) (.fork (.fork (.tip
    ([0x2b529942d4cbd2483accdc62aa4710])) (.tip ([0x2b529942d4ca52483b18db32abc710]))) (.tip
    ([0x2b52994294d212463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4ca52463accdaf2b20710])) (.tip ([0x2b529942f4ca52463accdc82ab4710]))) (.tip
    ([0x2b52994334ca52483b18dad2abc710]))) (.fork (.fork (.tip ([0x2b52994464ca52483abcdb32ab4710]))
    (.tip ([0x2b529942d4d212333b18da92abc710]))) (.tip ([0x2b52994294cb52483b18daf2acc710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d212463accdaf2ab4710])) (.tip
    ([0x2b529942d4ca52483b18daf2acc710]))) (.tip ([0x2b52994334ca52483b18daf2ab4710]))) (.fork
    (.fork (.tip ([0x2b52994464d212293ab4db32abc710])) (.tip ([0x2b529942f4ca52483b18db32ab4710])))
    (.tip ([0x2b52994294d192483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994294d212463abcdb32ab4710])) (.tip ([0x2b529942d4d212463aa4db32abc710]))) (.tip
    ([0x2b52994464ca52483abcdb32ab4710]))) (.fork (.fork (.tip ([0x2b52994294d2122d3accdc62abc710]))
    (.tip ([0x2b529942d4cbd2483b18db32aa4710]))) (.tip ([0x2b529942d4d192483abcdb32aa4710]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b52994484ca522d3abcdb32b18710]))
    (.tip ([0x2b52994294cb52463accdaf2b20710]))) (.fork (.tip ([0x2b52994294d212463accdad2abc710]))
    (.tip ([0x2b529942d4d212333b18daf2aa4710])))) (.fork (.fork (.tip
    ([0x2b52994294d2122f3b18db32ab4710])) (.tip ([0x2b529942d4ca52463accdc82abc710]))) (.tip
    ([0x2b52994294d192483accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4ca52483accdaf2b18710])) (.tip ([0x2b52994484ca52463accdaf2ab4710]))) (.tip
    ([0x2b529942d4d212463abcdb32aa4710]))) (.fork (.fork (.tip ([0x2b52994294d192483ab4db32abc710]))
    (.tip ([0x2b52994294cbd2463accdc82ab4710]))) (.tip ([0x2b52994294d192483ab4db32abc710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d192483abcdb32ab4710])) (.tip
    ([0x2b529942d4d212293b18db32abc710]))) (.tip ([0x2b52994294cbd2333b18dc82ab4710]))) (.fork
    (.fork (.tip ([0x2b52994294cbd2483accdc62ab4710])) (.tip ([0x2b529942f4d212293b18db32ab4710])))
    (.tip ([0x2b529942f4ca52483accdc62ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4ccd2483b18daf2aa4710])) (.tip ([0x2b529942d4cbd2463accdc82aa4710]))) (.tip
    ([0x2b529942d4d192483aa4daf2acc710]))) (.fork (.fork (.tip ([0x2b52994484ca522d3accdc62abc710]))
    (.tip ([0x2b529942f4d192483aa4db32ab4710]))) (.tip ([0x2b52994484ca522d3abcdb32b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b52994484ca52463accdaf2ab4710])) (.tip
    ([0x2b529942d4cbd2483accdc62aa4710]))) (.fork (.tip ([0x2b52994294cb52483accdc62abc710])) (.tip
    ([0x2b529942d4ccd2483b18da92abc710])))) (.fork (.fork (.tip
    ([0x2b52994294cbd2483accdc62ab4710])) (.tip ([0x2b529942d4ca52483b18db32abc710]))) (.tip
    ([0x2b52994484ca52463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994484ca522d3accdaf2b18710])) (.tip ([0x2b52994294cbd2463b20db32ab4710]))) (.tip
    ([0x2b529942d4d2122f3b18db32aa4710]))) (.fork (.fork (.tip ([0x2b52994294ccd2483b18daf2ab4710]))
    (.tip ([0x2b529942d4d212333b18da92abc710]))) (.tip ([0x2b529942d4d212293b18daf2acc710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d2122d3accdaf2b18710])) (.tip
    ([0x2b529942d4d212293b18daf2acc710]))) (.tip ([0x2b52994294cb52463b20daf2acc710]))) (.fork
    (.fork (.tip ([0x2b529942f4ca52463accdc82ab4710])) (.tip ([0x2b529942f4d212293b18db32ab4710])))
    (.tip ([0x2b52994294ccd2483b18dad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4d2122f3b18db32aa4710])) (.tip ([0x2b529942d4d212463aa4db32abc710]))) (.tip
    ([0x2b52994294ccd2483b18daf2ab4710]))) (.fork (.fork (.tip ([0x2b52994484ca52463ab4db32abc710]))
    (.tip ([0x2b529942f4ca52483b18db32ab4710]))) (.tip ([0x2b529942d4ca522f3b18db32b20710])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b52994484ca52463ab4daf2acc710])) (.tip
    ([0x2b529942d4ca522f3b18db32b20710]))) (.fork (.tip ([0x2b52994294cb52463accdc82abc710])) (.tip
    ([0x2b529942d4ca52483accdc62abc710])))) (.fork (.fork (.tip
    ([0x2b52994294d2122f3accdc62ab4710])) (.tip ([0x2b52994294cb52333b18dc82abc710]))) (.tip
    ([0x2b52994484ca522f3b18db32ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4ca522f3accdc62b20710])) (.tip ([0x2b52994294d212463abcdb32ab4710]))) (.tip
    ([0x2b52994484ca52463accdaf2ab4710]))) (.fork (.fork (.tip ([0x2b529942d4d212333b18daf2aa4710]))
    (.tip ([0x2b529942d4d212293b18db32abc710]))) (.tip ([0x2b52994294cb52483accdaf2b18710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994484ca52333b18dad2abc710])) (.tip
    ([0x2b529942d4ca52463abcdb32b20710]))) (.tip ([0x2b52994294cb52483b18daf2acc710]))) (.fork
    (.fork (.tip ([0x2b52994294d212463accdaf2ab4710])) (.tip ([0x2b529942d4cbd2483b18db32aa4710])))
    (.tip ([0x2b52994294d192483ab4db32abc710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4ca52463accdaf2b20710])) (.tip ([0x2b529942f4ccd2463b20da92ab4710]))) (.tip
    ([0x2b52994294d192483abcdb32ab4710]))) (.fork (.fork (.tip ([0x2b52994484ca52463accdad2abc710]))
    (.tip ([0x2b529942f4d212333b18da92ab4710]))) (.tip ([0x2b529942d4ca52463abcdb32b20710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d212463accdaf2ab4710])) (.tip
    ([0x2b529942d4d212293accdc62abc710]))) (.fork (.tip ([0x2b52994484ca52463accdad2abc710])) (.tip
    ([0x2b529942d4ca52483b18db32abc710])))) (.fork (.fork (.tip
    ([0x2b52994294d2122f3accdc62ab4710])) (.tip ([0x2b529942d4ca52463b20db32abc710]))) (.tip
    ([0x2b52994484ca52463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4ca522f3accdc62b20710])) (.tip ([0x2b529942f4ca52463b20db32ab4710]))) (.tip
    ([0x2b52994334ca52463b20dad2abc710]))) (.fork (.fork (.tip ([0x2b52994484ca52463abcdb32ab4710]))
    (.tip ([0x2b529942d4ca52483b18db32abc710]))) (.tip ([0x2b529942d4ca52333b18daf2b20710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994294cb52463abcdb32b20710])) (.tip
    ([0x2b52994294cb52463b20db32abc710]))) (.tip ([0x2b52994334d212463aa4daf2ab4710]))) (.fork
    (.fork (.tip ([0x2b52994294d2122d3b18db32abc710])) (.tip ([0x2b529942f4d212293accdc62ab4710])))
    (.tip ([0x2b52994464ca52483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994484ca52463abcdb32ab4710])) (.tip ([0x2b52994294cb52463b20db32abc710]))) (.tip
    ([0x2b52994294d212463accdaf2ab4710]))) (.fork (.fork (.tip ([0x2b52994484ca522d3accdc62abc710]))
    (.tip ([0x2b529942d4ca52333b18daf2b20710]))) (.tip ([0x2b529942d4ca52483abcdb32b18710])))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2b52994464ca52483ab4daf2acc710])) (.tip ([0x2b529942d4ca52463accdaf2b20710]))) (.fork (.tip
    ([0x2b529942d4ca52483accdc62abc710])) (.tip ([0x2b529942d4ccd2483b18daf2aa4710])))) (.fork
    (.fork (.tip ([0x2b529942d4cbd2463b20db32aa4710])) (.tip ([0x2b529942d4d212463accda92abc710])))
    (.tip ([0x2b529942d4ca52463accdaf2b20710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4ca52483accdaf2b18710])) (.tip ([0x2b52994294d212463accdaf2ab4710]))) (.tip
    ([0x2b52994294d212463abcdb32ab4710]))) (.fork (.fork (.tip ([0x2b52994484ca52463ab4db32abc710]))
    (.tip ([0x2b529942f4ca52463accdc82ab4710]))) (.tip ([0x2b529942d4ca52483accdc62abc710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d212333b18daf2ab4710])) (.tip
    ([0x2b529942d4ca52463accdc82abc710]))) (.fork (.tip ([0x2b529942d4ca52483accdc62abc710])) (.tip
    ([0x2b529942d4cbd2333b18dc82aa4710])))) (.fork (.fork (.tip
    ([0x2b52994294d2122f3accdc62ab4710])) (.tip ([0x2b52994294cb52463accdc82abc710]))) (.tip
    ([0x2b529942d4ca522f3accdc62b20710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994294ccd2483b18daf2ab4710])) (.tip ([0x2b529942d4cbd2463b20db32aa4710]))) (.tip
    ([0x2b529942d4d212463aa4db32abc710]))) (.fork (.fork (.tip ([0x2b52994294d2122d3accdc62abc710]))
    (.tip ([0x2b529942d4ca52483b18db32abc710]))) (.tip ([0x2b52994294d2122d3abcdb32b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b52994464ca52483accdaf2ab4710])) (.tip
    ([0x2b52994294cb522f3accdc62b20710]))) (.fork (.tip ([0x2b52994294cb52483b18db32abc710])) (.tip
    ([0x2b52994294cb52483b18db32abc710])))) (.fork (.fork (.tip
    ([0x2b529942d4ca522f3accdc62b20710])) (.tip ([0x2b52994484ca522d3b18db32abc710]))) (.tip
    ([0x2b52994294cbd2483b18db32ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994484ca522d3accdaf2b18710])) (.tip ([0x2b529942f4ca52463b20db32ab4710]))) (.tip
    ([0x2b52994294d2122f3b18db32ab4710]))) (.fork (.fork (.tip ([0x2b529942d4d212333b18daf2aa4710]))
    (.tip ([0x2b529942d4d192483accda92abc710]))) (.tip ([0x2b52994294cb52463accdaf2b20710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994484ca522d3b18daf2acc710])) (.tip
    ([0x2b529942d4d212293b18daf2acc710]))) (.tip ([0x2b529942d4ca52463b20daf2acc710]))) (.fork
    (.fork (.tip ([0x2b529942d4cbd2463accdc82aa4710])) (.tip ([0x2b529942d4ca52463b20db32abc710])))
    (.tip ([0x2b52994464ca52483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994294d2122f3b18db32ab4710])) (.tip ([0x2b52994294cb52483b18db32abc710]))) (.tip
    ([0x2b52994464ca52483accdaf2ab4710]))) (.fork (.fork (.tip ([0x2b52994294d212463ab4db32abc710]))
    (.tip ([0x2b529942f4ca52483b18db32ab4710]))) (.tip ([0x2b52994294cb52483accdaf2b18710])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d212463ab4daf2acc710])) (.tip
    ([0x2b529942d4d2122f3b18db32aa4710]))) (.fork (.tip ([0x2b52994484ca52463accdad2abc710])) (.tip
    ([0x2b529942d4ca52483b18db32abc710])))) (.fork (.fork (.tip
    ([0x2b529942d4cbd2483b18db32aa4710])) (.tip ([0x2b529942d4ca52333b18dc82abc710]))) (.tip
    ([0x2b52994464ca52483accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994294cb522f3accdc62b20710])) (.tip ([0x2b529942d4ca52463abcdb32b20710]))) (.tip
    ([0x2b52994294d212463accdaf2ab4710]))) (.fork (.fork (.tip ([0x2b52994294d212333b18daf2ab4710]))
    (.tip ([0x2b52994294d2122d3b18db32abc710]))) (.tip ([0x2b529942d4ca52483accdaf2b18710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d212333b18dad2abc710])) (.tip
    ([0x2b529942d4ca52483abcdb32b18710]))) (.tip ([0x2b529942d4ca52483b18daf2acc710]))) (.fork
    (.fork (.tip ([0x2b52994294ccd2463b20daf2ab4710])) (.tip ([0x2b52994294cbd2483b18db32ab4710])))
    (.tip ([0x2b52994464ca52483ab4db32abc710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994484ca52463accdaf2ab4710])) (.tip ([0x2b529942d4ca52463b20db32abc710]))) (.tip
    ([0x2b52994464ca52483abcdb32ab4710]))) (.fork (.fork (.tip ([0x2b529942d4d212463accda92abc710]))
    (.tip ([0x2b529942f4ca52483accdc62ab4710]))) (.tip ([0x2b529942d4d212463abcdb32aa4710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b52994484ca52463accdad2abc710])) (.tip
    ([0x2b529942d4ca52483accdaf2b18710]))) (.fork (.tip ([0x2b529942d4ca52483accdc62abc710])) (.tip
    ([0x2b529942d4ca52483b18db32abc710])))) (.fork (.fork (.tip
    ([0x2b529942f4ca52483accdc62ab4710])) (.tip ([0x2b529942d4d212463aa4db32abc710]))) (.tip
    ([0x2b529942d4d212463accdaf2aa4710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4ca522f3accdc62b20710])) (.tip ([0x2b52994294cbd2463accdc82ab4710]))) (.tip
    ([0x2b52994334d212463aa4dad2abc710]))) (.fork (.fork (.tip ([0x2b52994294d212463abcdb32ab4710]))
    (.tip ([0x2b529942d4ccd2483b18da92abc710]))) (.tip ([0x2b529942d4d212333b18daf2aa4710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d212463abcdb32ab4710])) (.tip
    ([0x2b52994294cb522f3b18db32b20710]))) (.tip ([0x2b529942d4ca52483b18daf2acc710]))) (.fork
    (.fork (.tip ([0x2b52994464ca52483ab4db32abc710])) (.tip ([0x2b529942d4ca52483b18db32abc710])))
    (.tip ([0x2b529942d4d192483accda92abc710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4d212463abcdb32aa4710])) (.tip ([0x2b529942d4ca52463b20db32abc710]))) (.tip
    ([0x2b52994294d212463abcdb32ab4710]))) (.fork (.fork (.tip ([0x2b529942d4d212293accdc62abc710]))
    (.tip ([0x2b529942d4d212333b18daf2aa4710]))) (.tip ([0x2b529942d4ca52483abcdb32b18710]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d2122d3abcdb32b18710]))
    (.tip ([0x2b529942d4d192483accdaf2aa4710]))) (.fork (.tip ([0x2b52994294d212463accdad2abc710]))
    (.tip ([0x2b529942d4cbd2483b18db32aa4710])))) (.fork (.fork (.tip
    ([0x2b529942d4d2122f3b18db32aa4710])) (.tip ([0x2b529942d4ca52483accdc62abc710]))) (.tip
    ([0x2b52994294d192483accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994294cb52463accdaf2b20710])) (.tip ([0x2b52994484ca52463abcdb32ab4710]))) (.tip
    ([0x2b52994464d212293accdaf2ab4710]))) (.fork (.fork (.tip ([0x2b52994294d192483accdaf2ab4710]))
    (.tip ([0x2b529942d4d192483aa4db32abc710]))) (.tip ([0x2b52994464ca52483ab4db32abc710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d212463accdad2abc710])) (.tip
    ([0x2b529942d4ca52483b18db32abc710]))) (.tip ([0x2b529942d4cbd2333b18dc82aa4710]))) (.fork
    (.fork (.tip ([0x2b52994294d212463accdad2abc710])) (.tip ([0x2b529942f4ca52483b18db32ab4710])))
    (.tip ([0x2b52994334d192483aa4dad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994294d212463accdaf2ab4710])) (.tip ([0x2b529942d4ccd2463b20da92abc710]))) (.tip
    ([0x2b52994334d192483aa4daf2ab4710]))) (.fork (.fork (.tip ([0x2b52994294cb52483accdc62abc710]))
    (.tip ([0x2b529942f4ca52483b18db32ab4710]))) (.tip ([0x2b529942d4ca52483abcdb32b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b52994464d212293accdad2abc710])) (.tip
    ([0x2b529942d4ca52483b18daf2acc710]))) (.fork (.tip ([0x2b529942d4ca52483accdc62abc710])) (.tip
    ([0x2b529942d4ccd2483b18da92abc710])))) (.fork (.fork (.tip
    ([0x2b52994294cbd2483accdc62ab4710])) (.tip ([0x2b52994294cb52483b18db32abc710]))) (.tip
    ([0x2b52994464ca52483accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2b529942d4ca52483accdaf2b18710])) (.tip ([0x2b529942f4d212463accda92ab4710]))) (.tip
    ([0x2b52994334d212293b18dad2abc710]))) (.fork (.fork (.tip ([0x2b52994464d212293abcdb32ab4710]))
    (.tip ([0x2b52994294d212333b18dad2abc710]))) (.tip ([0x2b52994294d2122d3b18daf2acc710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994484ca522d3accdaf2b18710])) (.tip
    ([0x2b529942d4ca52483b18daf2acc710]))) (.tip ([0x2b52994334d212293b18daf2ab4710]))) (.fork
    (.fork (.tip ([0x2b529942f4ca52463accdc82ab4710])) (.tip ([0x2b52994294d2122f3b18db32ab4710])))
    (.tip ([0x2b52994294d192483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994484ca522f3b18db32ab4710])) (.tip ([0x2b52994294d212463ab4db32abc710]))) (.tip
    ([0x2b52994294d192483abcdb32ab4710]))) (.fork (.fork (.tip ([0x2b52994294cb52463b20db32abc710]))
    (.tip ([0x2b52994294cbd2483b18db32ab4710]))) (.tip ([0x2b52994294cb522f3b18db32b20710])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d192483ab4daf2acc710])) (.tip
    ([0x2b529942d4ca522f3b18db32b20710]))) (.fork (.tip ([0x2b529942d4ca52463accdc82abc710])) (.tip
    ([0x2b52994294cb52483accdc62abc710])))) (.fork (.fork (.tip
    ([0x2b529942d4d2122f3accdc62aa4710])) (.tip ([0x2b529942d4d212293b18db32abc710]))) (.tip
    ([0x2b529942d4ca522f3b18db32b20710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994294d2122d3accdaf2b18710])) (.tip ([0x2b529942d4d212463abcdb32aa4710]))) (.tip
    ([0x2b52994334d212293b18daf2ab4710]))) (.fork (.fork (.tip ([0x2b52994484ca52333b18daf2ab4710]))
    (.tip ([0x2b52994294cb52483b18db32abc710]))) (.tip ([0x2b529942d4d212463accdaf2aa4710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994294ccd2483b18dad2abc710])) (.tip
    ([0x2b529942d4ca52463abcdb32b20710]))) (.tip ([0x2b529942d4d212463aa4daf2acc710]))) (.fork
    (.fork (.tip ([0x2b529942f4ca52463b20db32ab4710])) (.tip ([0x2b529942f4d212463aa4db32ab4710])))
    (.tip ([0x2b529942d4d192483aa4db32abc710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994294ccd2463b20daf2ab4710])) (.tip ([0x2b529942d4d212293b18db32abc710]))) (.tip
    ([0x2b529942d4d192483abcdb32aa4710]))) (.fork (.fork (.tip ([0x2b52994294cb52463accdc82abc710]))
    (.tip ([0x2b529942f4ca52333b18dc82ab4710]))) (.tip ([0x2b529942d4d212293accdaf2b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d192483accdaf2ab4710])) (.tip
    ([0x2b52994294d2122d3accdc62abc710]))) (.fork (.tip ([0x2b529942d4ca52463accdc82abc710])) (.tip
    ([0x2b529942d4ca52333b18dc82abc710])))) (.fork (.fork (.tip
    ([0x2b529942d4d2122f3accdc62aa4710])) (.tip ([0x2b529942d4d212463accda92abc710]))) (.tip
    ([0x2b52994484ca52463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994294d212333b18daf2ab4710])) (.tip ([0x2b529942d4ca52463b20db32abc710]))) (.tip
    ([0x2b52994484ca52463ab4db32abc710]))) (.fork (.fork (.tip ([0x2b52994294d2122d3b18db32abc710]))
    (.tip ([0x2b529942d4d212333b18da92abc710]))) (.tip ([0x2b52994294cb52333b18daf2b20710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2b52994294d2122d3accdaf2b18710])) (.tip
    ([0x2b52994334d212463aa4daf2ab4710]))) (.tip ([0x2b52994334ca52463b20daf2ab4710]))) (.fork
    (.fork (.tip ([0x2b529942d4d212293b18db32abc710])) (.tip ([0x2b529942f4ca52483accdc62ab4710])))
    (.tip ([0x2b529942d4ca52483accdc62abc710])))) (.fork (.fork (.fork (.tip
    ([0x2b52994484ca52463abcdb32ab4710])) (.tip ([0x2b529942d4d212293accdc62abc710]))) (.tip
    ([0x2b529942d4d212463accdaf2aa4710]))) (.fork (.fork (.tip ([0x2b52994294cb52483accdc62abc710]))
    (.tip ([0x2b529942d4ca52333b18daf2b20710]))) (.tip ([0x2b529942d4d212463accdaf2aa4710]))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2652ad4464d212293ab4daf2acc710])) (.tip ([0x2652ad4294d212463accdaf2ab4710]))) (.fork (.tip
    ([0x2652ad42d4ca52483accdc62abc710])) (.tip ([0x2652ad42d4ccd2483b18daf2aa4710])))) (.fork
    (.fork (.tip ([0x2652ad4294cbd2463b20db32ab4710])) (.tip ([0x2652ad42d4ca52483accdc62abc710])))
    (.tip ([0x2652ad4484ca52463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4294cb52483accdaf2b18710])) (.tip ([0x2652ad4334ca52463b20daf2ab4710]))) (.tip
    ([0x2652ad42d4ca52463b20daf2acc710]))) (.fork (.fork (.tip ([0x2652ad4294d212463ab4db32abc710]))
    (.tip ([0x2652ad42f4d212463accda92ab4710]))) (.tip ([0x2652ad4464ca52483accdad2abc710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad42d4d192483accdaf2aa4710])) (.tip
    ([0x2652ad42d4ca52483accdc62abc710]))) (.fork (.tip ([0x2652ad42d4ca52483accdc62abc710])) (.tip
    ([0x2652ad42d4ca52333b18dc82abc710])))) (.fork (.fork (.tip
    ([0x2652ad4484ca522f3accdc62ab4710])) (.tip ([0x2652ad42d4ca52463accdc82abc710]))) (.tip
    ([0x2652ad4484ca522f3accdc62ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4484ca52333b18daf2ab4710])) (.tip ([0x2652ad4294cbd2463b20db32ab4710]))) (.tip
    ([0x2652ad4294d212463ab4db32abc710]))) (.fork (.fork (.tip ([0x2652ad4484ca522d3b18db32abc710]))
    (.tip ([0x2652ad4294cb52483b18db32abc710]))) (.tip ([0x2652ad42d4d212293abcdb32b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad4464d212293accdaf2ab4710])) (.tip
    ([0x2652ad42d4ca522f3accdc62b20710]))) (.fork (.tip ([0x2652ad42d4ca52463accdc82abc710])) (.tip
    ([0x2652ad42d4d192483accda92abc710])))) (.fork (.fork (.tip
    ([0x2652ad4484ca522f3accdc62ab4710])) (.tip ([0x2652ad4294d2122d3b18db32abc710]))) (.tip
    ([0x2652ad4484ca522f3b18db32ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4d212293accdaf2b18710])) (.tip ([0x2652ad42f4d212463aa4db32ab4710]))) (.tip
    ([0x2652ad4334ca52483b18daf2ab4710]))) (.fork (.fork (.tip ([0x2652ad4294d212333b18daf2ab4710]))
    (.tip ([0x2652ad42d4ca52483b18db32abc710]))) (.tip ([0x2652ad42d4ca52463accdaf2b20710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d2122d3b18daf2acc710])) (.tip
    ([0x2652ad4294cb52463abcdb32b20710]))) (.tip ([0x2652ad4294d212463ab4daf2acc710]))) (.fork
    (.fork (.tip ([0x2652ad4294cbd2463accdc82ab4710])) (.tip ([0x2652ad42f4ca52463b20db32ab4710])))
    (.tip ([0x2652ad4294d192483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4ccd2463b20daf2aa4710])) (.tip ([0x2652ad42d4ca52483b18db32abc710]))) (.tip
    ([0x2652ad4294d192483accdaf2ab4710]))) (.fork (.fork (.tip ([0x2652ad4484ca522d3b18db32abc710]))
    (.tip ([0x2652ad42f4ccd2483b18da92ab4710]))) (.tip ([0x2652ad42d4ca52483accdaf2b18710])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad42d4d212293abcdb32b18710])) (.tip
    ([0x2652ad42d4d212463accdaf2aa4710]))) (.fork (.tip ([0x2652ad42d4d212463accda92abc710])) (.tip
    ([0x2652ad42d4d192483aa4db32abc710])))) (.fork (.fork (.tip
    ([0x2652ad4294cbd2483b18db32ab4710])) (.tip ([0x2652ad4294cb52483accdc62abc710]))) (.tip
    ([0x2652ad42d4d192483accdaf2aa4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4ca52463accdaf2b20710])) (.tip ([0x2652ad4484ca52463abcdb32ab4710]))) (.tip
    ([0x2652ad4464ca52483accdaf2ab4710]))) (.fork (.fork (.tip ([0x2652ad4294d212463accdaf2ab4710]))
    (.tip ([0x2652ad42d4d212293b18db32abc710]))) (.tip ([0x2652ad42d4d212293accdaf2b18710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d192483accdad2abc710])) (.tip
    ([0x2652ad4294cb52483abcdb32b18710]))) (.tip ([0x2652ad42d4d212293b18daf2acc710]))) (.fork
    (.fork (.tip ([0x2652ad4294ccd2463b20dad2abc710])) (.tip ([0x2652ad42d4ca52483b18db32abc710])))
    (.tip ([0x2652ad4334ca52483b18dad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4d212463accdaf2aa4710])) (.tip ([0x2652ad42d4ca52463b20db32abc710]))) (.tip
    ([0x2652ad4334ca52483b18daf2ab4710]))) (.fork (.fork (.tip ([0x2652ad4294d212463accdad2abc710]))
    (.tip ([0x2652ad42f4d192483accda92ab4710]))) (.tip ([0x2652ad4294cb52483abcdb32b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad4464ca52483accdad2abc710])) (.tip
    ([0x2652ad42d4d212463aa4daf2acc710]))) (.fork (.tip ([0x2652ad4484ca522d3accdc62abc710])) (.tip
    ([0x2652ad42d4ca52483b18db32abc710])))) (.fork (.fork (.tip
    ([0x2652ad42d4cbd2483accdc62aa4710])) (.tip ([0x2652ad42d4ca52483b18db32abc710]))) (.tip
    ([0x2652ad4294d212463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4ca52463accdaf2b20710])) (.tip ([0x2652ad42f4ca52463accdc82ab4710]))) (.tip
    ([0x2652ad4334ca52483b18dad2abc710]))) (.fork (.fork (.tip ([0x2652ad4464ca52483abcdb32ab4710]))
    (.tip ([0x2652ad42d4d212333b18da92abc710]))) (.tip ([0x2652ad4294cb52483b18daf2acc710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d212463accdaf2ab4710])) (.tip
    ([0x2652ad42d4ca52483b18daf2acc710]))) (.tip ([0x2652ad4334ca52483b18daf2ab4710]))) (.fork
    (.fork (.tip ([0x2652ad4464d212293ab4db32abc710])) (.tip ([0x2652ad42f4ca52483b18db32ab4710])))
    (.tip ([0x2652ad4294d192483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4294d212463abcdb32ab4710])) (.tip ([0x2652ad42d4d212463aa4db32abc710]))) (.tip
    ([0x2652ad4464ca52483abcdb32ab4710]))) (.fork (.fork (.tip ([0x2652ad4294d2122d3accdc62abc710]))
    (.tip ([0x2652ad42d4cbd2483b18db32aa4710]))) (.tip ([0x2652ad42d4d192483abcdb32aa4710]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad4484ca522d3abcdb32b18710]))
    (.tip ([0x2652ad4294cb52463accdaf2b20710]))) (.fork (.tip ([0x2652ad4294d212463accdad2abc710]))
    (.tip ([0x2652ad42d4d212333b18daf2aa4710])))) (.fork (.fork (.tip
    ([0x2652ad4294d2122f3b18db32ab4710])) (.tip ([0x2652ad42d4ca52463accdc82abc710]))) (.tip
    ([0x2652ad4294d192483accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4ca52483accdaf2b18710])) (.tip ([0x2652ad4484ca52463accdaf2ab4710]))) (.tip
    ([0x2652ad42d4d212463abcdb32aa4710]))) (.fork (.fork (.tip ([0x2652ad4294d192483ab4db32abc710]))
    (.tip ([0x2652ad4294cbd2463accdc82ab4710]))) (.tip ([0x2652ad4294d192483ab4db32abc710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d192483abcdb32ab4710])) (.tip
    ([0x2652ad42d4d212293b18db32abc710]))) (.tip ([0x2652ad4294cbd2333b18dc82ab4710]))) (.fork
    (.fork (.tip ([0x2652ad4294cbd2483accdc62ab4710])) (.tip ([0x2652ad42f4d212293b18db32ab4710])))
    (.tip ([0x2652ad42f4ca52483accdc62ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4ccd2483b18daf2aa4710])) (.tip ([0x2652ad42d4cbd2463accdc82aa4710]))) (.tip
    ([0x2652ad42d4d192483aa4daf2acc710]))) (.fork (.fork (.tip ([0x2652ad4484ca522d3accdc62abc710]))
    (.tip ([0x2652ad42f4d192483aa4db32ab4710]))) (.tip ([0x2652ad4484ca522d3abcdb32b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad4484ca52463accdaf2ab4710])) (.tip
    ([0x2652ad42d4cbd2483accdc62aa4710]))) (.fork (.tip ([0x2652ad4294cb52483accdc62abc710])) (.tip
    ([0x2652ad42d4ccd2483b18da92abc710])))) (.fork (.fork (.tip
    ([0x2652ad4294cbd2483accdc62ab4710])) (.tip ([0x2652ad42d4ca52483b18db32abc710]))) (.tip
    ([0x2652ad4484ca52463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4484ca522d3accdaf2b18710])) (.tip ([0x2652ad4294cbd2463b20db32ab4710]))) (.tip
    ([0x2652ad42d4d2122f3b18db32aa4710]))) (.fork (.fork (.tip ([0x2652ad4294ccd2483b18daf2ab4710]))
    (.tip ([0x2652ad42d4d212333b18da92abc710]))) (.tip ([0x2652ad42d4d212293b18daf2acc710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d2122d3accdaf2b18710])) (.tip
    ([0x2652ad42d4d212293b18daf2acc710]))) (.tip ([0x2652ad4294cb52463b20daf2acc710]))) (.fork
    (.fork (.tip ([0x2652ad42f4ca52463accdc82ab4710])) (.tip ([0x2652ad42f4d212293b18db32ab4710])))
    (.tip ([0x2652ad4294ccd2483b18dad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4d2122f3b18db32aa4710])) (.tip ([0x2652ad42d4d212463aa4db32abc710]))) (.tip
    ([0x2652ad4294ccd2483b18daf2ab4710]))) (.fork (.fork (.tip ([0x2652ad4484ca52463ab4db32abc710]))
    (.tip ([0x2652ad42f4ca52483b18db32ab4710]))) (.tip ([0x2652ad42d4ca522f3b18db32b20710])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad4484ca52463ab4daf2acc710])) (.tip
    ([0x2652ad42d4ca522f3b18db32b20710]))) (.fork (.tip ([0x2652ad4294cb52463accdc82abc710])) (.tip
    ([0x2652ad42d4ca52483accdc62abc710])))) (.fork (.fork (.tip
    ([0x2652ad4294d2122f3accdc62ab4710])) (.tip ([0x2652ad4294cb52333b18dc82abc710]))) (.tip
    ([0x2652ad4484ca522f3b18db32ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4ca522f3accdc62b20710])) (.tip ([0x2652ad4294d212463abcdb32ab4710]))) (.tip
    ([0x2652ad4484ca52463accdaf2ab4710]))) (.fork (.fork (.tip ([0x2652ad42d4d212333b18daf2aa4710]))
    (.tip ([0x2652ad42d4d212293b18db32abc710]))) (.tip ([0x2652ad4294cb52483accdaf2b18710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4484ca52333b18dad2abc710])) (.tip
    ([0x2652ad42d4ca52463abcdb32b20710]))) (.tip ([0x2652ad4294cb52483b18daf2acc710]))) (.fork
    (.fork (.tip ([0x2652ad4294d212463accdaf2ab4710])) (.tip ([0x2652ad42d4cbd2483b18db32aa4710])))
    (.tip ([0x2652ad4294d192483ab4db32abc710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4ca52463accdaf2b20710])) (.tip ([0x2652ad42f4ccd2463b20da92ab4710]))) (.tip
    ([0x2652ad4294d192483abcdb32ab4710]))) (.fork (.fork (.tip ([0x2652ad4484ca52463accdad2abc710]))
    (.tip ([0x2652ad42f4d212333b18da92ab4710]))) (.tip ([0x2652ad42d4ca52463abcdb32b20710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d212463accdaf2ab4710])) (.tip
    ([0x2652ad42d4d212293accdc62abc710]))) (.fork (.tip ([0x2652ad4484ca52463accdad2abc710])) (.tip
    ([0x2652ad42d4ca52483b18db32abc710])))) (.fork (.fork (.tip
    ([0x2652ad4294d2122f3accdc62ab4710])) (.tip ([0x2652ad42d4ca52463b20db32abc710]))) (.tip
    ([0x2652ad4484ca52463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4ca522f3accdc62b20710])) (.tip ([0x2652ad42f4ca52463b20db32ab4710]))) (.tip
    ([0x2652ad4334ca52463b20dad2abc710]))) (.fork (.fork (.tip ([0x2652ad4484ca52463abcdb32ab4710]))
    (.tip ([0x2652ad42d4ca52483b18db32abc710]))) (.tip ([0x2652ad42d4ca52333b18daf2b20710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294cb52463abcdb32b20710])) (.tip
    ([0x2652ad4294cb52463b20db32abc710]))) (.tip ([0x2652ad4334d212463aa4daf2ab4710]))) (.fork
    (.fork (.tip ([0x2652ad4294d2122d3b18db32abc710])) (.tip ([0x2652ad42f4d212293accdc62ab4710])))
    (.tip ([0x2652ad4464ca52483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4484ca52463abcdb32ab4710])) (.tip ([0x2652ad4294cb52463b20db32abc710]))) (.tip
    ([0x2652ad4294d212463accdaf2ab4710]))) (.fork (.fork (.tip ([0x2652ad4484ca522d3accdc62abc710]))
    (.tip ([0x2652ad42d4ca52333b18daf2b20710]))) (.tip ([0x2652ad42d4ca52483abcdb32b18710])))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2652ad4464ca52483ab4daf2acc710])) (.tip ([0x2652ad42d4ca52463accdaf2b20710]))) (.fork (.tip
    ([0x2652ad42d4ca52483accdc62abc710])) (.tip ([0x2652ad42d4ccd2483b18daf2aa4710])))) (.fork
    (.fork (.tip ([0x2652ad42d4cbd2463b20db32aa4710])) (.tip ([0x2652ad42d4d212463accda92abc710])))
    (.tip ([0x2652ad42d4ca52463accdaf2b20710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4ca52483accdaf2b18710])) (.tip ([0x2652ad4294d212463accdaf2ab4710]))) (.tip
    ([0x2652ad4294d212463abcdb32ab4710]))) (.fork (.fork (.tip ([0x2652ad4484ca52463ab4db32abc710]))
    (.tip ([0x2652ad42f4ca52463accdc82ab4710]))) (.tip ([0x2652ad42d4ca52483accdc62abc710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d212333b18daf2ab4710])) (.tip
    ([0x2652ad42d4ca52463accdc82abc710]))) (.fork (.tip ([0x2652ad42d4ca52483accdc62abc710])) (.tip
    ([0x2652ad42d4cbd2333b18dc82aa4710])))) (.fork (.fork (.tip
    ([0x2652ad4294d2122f3accdc62ab4710])) (.tip ([0x2652ad4294cb52463accdc82abc710]))) (.tip
    ([0x2652ad42d4ca522f3accdc62b20710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4294ccd2483b18daf2ab4710])) (.tip ([0x2652ad42d4cbd2463b20db32aa4710]))) (.tip
    ([0x2652ad42d4d212463aa4db32abc710]))) (.fork (.fork (.tip ([0x2652ad4294d2122d3accdc62abc710]))
    (.tip ([0x2652ad42d4ca52483b18db32abc710]))) (.tip ([0x2652ad4294d2122d3abcdb32b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad4464ca52483accdaf2ab4710])) (.tip
    ([0x2652ad4294cb522f3accdc62b20710]))) (.fork (.tip ([0x2652ad4294cb52483b18db32abc710])) (.tip
    ([0x2652ad4294cb52483b18db32abc710])))) (.fork (.fork (.tip
    ([0x2652ad42d4ca522f3accdc62b20710])) (.tip ([0x2652ad4484ca522d3b18db32abc710]))) (.tip
    ([0x2652ad4294cbd2483b18db32ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4484ca522d3accdaf2b18710])) (.tip ([0x2652ad42f4ca52463b20db32ab4710]))) (.tip
    ([0x2652ad4294d2122f3b18db32ab4710]))) (.fork (.fork (.tip ([0x2652ad42d4d212333b18daf2aa4710]))
    (.tip ([0x2652ad42d4d192483accda92abc710]))) (.tip ([0x2652ad4294cb52463accdaf2b20710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4484ca522d3b18daf2acc710])) (.tip
    ([0x2652ad42d4d212293b18daf2acc710]))) (.tip ([0x2652ad42d4ca52463b20daf2acc710]))) (.fork
    (.fork (.tip ([0x2652ad42d4cbd2463accdc82aa4710])) (.tip ([0x2652ad42d4ca52463b20db32abc710])))
    (.tip ([0x2652ad4464ca52483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4294d2122f3b18db32ab4710])) (.tip ([0x2652ad4294cb52483b18db32abc710]))) (.tip
    ([0x2652ad4464ca52483accdaf2ab4710]))) (.fork (.fork (.tip ([0x2652ad4294d212463ab4db32abc710]))
    (.tip ([0x2652ad42f4ca52483b18db32ab4710]))) (.tip ([0x2652ad4294cb52483accdaf2b18710])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d212463ab4daf2acc710])) (.tip
    ([0x2652ad42d4d2122f3b18db32aa4710]))) (.fork (.tip ([0x2652ad4484ca52463accdad2abc710])) (.tip
    ([0x2652ad42d4ca52483b18db32abc710])))) (.fork (.fork (.tip
    ([0x2652ad42d4cbd2483b18db32aa4710])) (.tip ([0x2652ad42d4ca52333b18dc82abc710]))) (.tip
    ([0x2652ad4464ca52483accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4294cb522f3accdc62b20710])) (.tip ([0x2652ad42d4ca52463abcdb32b20710]))) (.tip
    ([0x2652ad4294d212463accdaf2ab4710]))) (.fork (.fork (.tip ([0x2652ad4294d212333b18daf2ab4710]))
    (.tip ([0x2652ad4294d2122d3b18db32abc710]))) (.tip ([0x2652ad42d4ca52483accdaf2b18710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d212333b18dad2abc710])) (.tip
    ([0x2652ad42d4ca52483abcdb32b18710]))) (.tip ([0x2652ad42d4ca52483b18daf2acc710]))) (.fork
    (.fork (.tip ([0x2652ad4294ccd2463b20daf2ab4710])) (.tip ([0x2652ad4294cbd2483b18db32ab4710])))
    (.tip ([0x2652ad4464ca52483ab4db32abc710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4484ca52463accdaf2ab4710])) (.tip ([0x2652ad42d4ca52463b20db32abc710]))) (.tip
    ([0x2652ad4464ca52483abcdb32ab4710]))) (.fork (.fork (.tip ([0x2652ad42d4d212463accda92abc710]))
    (.tip ([0x2652ad42f4ca52483accdc62ab4710]))) (.tip ([0x2652ad42d4d212463abcdb32aa4710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad4484ca52463accdad2abc710])) (.tip
    ([0x2652ad42d4ca52483accdaf2b18710]))) (.fork (.tip ([0x2652ad42d4ca52483accdc62abc710])) (.tip
    ([0x2652ad42d4ca52483b18db32abc710])))) (.fork (.fork (.tip
    ([0x2652ad42f4ca52483accdc62ab4710])) (.tip ([0x2652ad42d4d212463aa4db32abc710]))) (.tip
    ([0x2652ad42d4d212463accdaf2aa4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4ca522f3accdc62b20710])) (.tip ([0x2652ad4294cbd2463accdc82ab4710]))) (.tip
    ([0x2652ad4334d212463aa4dad2abc710]))) (.fork (.fork (.tip ([0x2652ad4294d212463abcdb32ab4710]))
    (.tip ([0x2652ad42d4ccd2483b18da92abc710]))) (.tip ([0x2652ad42d4d212333b18daf2aa4710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d212463abcdb32ab4710])) (.tip
    ([0x2652ad4294cb522f3b18db32b20710]))) (.tip ([0x2652ad42d4ca52483b18daf2acc710]))) (.fork
    (.fork (.tip ([0x2652ad4464ca52483ab4db32abc710])) (.tip ([0x2652ad42d4ca52483b18db32abc710])))
    (.tip ([0x2652ad42d4d192483accda92abc710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4d212463abcdb32aa4710])) (.tip ([0x2652ad42d4ca52463b20db32abc710]))) (.tip
    ([0x2652ad4294d212463abcdb32ab4710]))) (.fork (.fork (.tip ([0x2652ad42d4d212293accdc62abc710]))
    (.tip ([0x2652ad42d4d212333b18daf2aa4710]))) (.tip ([0x2652ad42d4ca52483abcdb32b18710]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d2122d3abcdb32b18710]))
    (.tip ([0x2652ad42d4d192483accdaf2aa4710]))) (.fork (.tip ([0x2652ad4294d212463accdad2abc710]))
    (.tip ([0x2652ad42d4cbd2483b18db32aa4710])))) (.fork (.fork (.tip
    ([0x2652ad42d4d2122f3b18db32aa4710])) (.tip ([0x2652ad42d4ca52483accdc62abc710]))) (.tip
    ([0x2652ad4294d192483accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4294cb52463accdaf2b20710])) (.tip ([0x2652ad4484ca52463abcdb32ab4710]))) (.tip
    ([0x2652ad4464d212293accdaf2ab4710]))) (.fork (.fork (.tip ([0x2652ad4294d192483accdaf2ab4710]))
    (.tip ([0x2652ad42d4d192483aa4db32abc710]))) (.tip ([0x2652ad4464ca52483ab4db32abc710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d212463accdad2abc710])) (.tip
    ([0x2652ad42d4ca52483b18db32abc710]))) (.tip ([0x2652ad42d4cbd2333b18dc82aa4710]))) (.fork
    (.fork (.tip ([0x2652ad4294d212463accdad2abc710])) (.tip ([0x2652ad42f4ca52483b18db32ab4710])))
    (.tip ([0x2652ad4334d192483aa4dad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4294d212463accdaf2ab4710])) (.tip ([0x2652ad42d4ccd2463b20da92abc710]))) (.tip
    ([0x2652ad4334d192483aa4daf2ab4710]))) (.fork (.fork (.tip ([0x2652ad4294cb52483accdc62abc710]))
    (.tip ([0x2652ad42f4ca52483b18db32ab4710]))) (.tip ([0x2652ad42d4ca52483abcdb32b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad4464d212293accdad2abc710])) (.tip
    ([0x2652ad42d4ca52483b18daf2acc710]))) (.fork (.tip ([0x2652ad42d4ca52483accdc62abc710])) (.tip
    ([0x2652ad42d4ccd2483b18da92abc710])))) (.fork (.fork (.tip
    ([0x2652ad4294cbd2483accdc62ab4710])) (.tip ([0x2652ad4294cb52483b18db32abc710]))) (.tip
    ([0x2652ad4464ca52483accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad42d4ca52483accdaf2b18710])) (.tip ([0x2652ad42f4d212463accda92ab4710]))) (.tip
    ([0x2652ad4334d212293b18dad2abc710]))) (.fork (.fork (.tip ([0x2652ad4464d212293abcdb32ab4710]))
    (.tip ([0x2652ad4294d212333b18dad2abc710]))) (.tip ([0x2652ad4294d2122d3b18daf2acc710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4484ca522d3accdaf2b18710])) (.tip
    ([0x2652ad42d4ca52483b18daf2acc710]))) (.tip ([0x2652ad4334d212293b18daf2ab4710]))) (.fork
    (.fork (.tip ([0x2652ad42f4ca52463accdc82ab4710])) (.tip ([0x2652ad4294d2122f3b18db32ab4710])))
    (.tip ([0x2652ad4294d192483accdad2abc710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4484ca522f3b18db32ab4710])) (.tip ([0x2652ad4294d212463ab4db32abc710]))) (.tip
    ([0x2652ad4294d192483abcdb32ab4710]))) (.fork (.fork (.tip ([0x2652ad4294cb52463b20db32abc710]))
    (.tip ([0x2652ad4294cbd2483b18db32ab4710]))) (.tip ([0x2652ad4294cb522f3b18db32b20710])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d192483ab4daf2acc710])) (.tip
    ([0x2652ad42d4ca522f3b18db32b20710]))) (.fork (.tip ([0x2652ad42d4ca52463accdc82abc710])) (.tip
    ([0x2652ad4294cb52483accdc62abc710])))) (.fork (.fork (.tip
    ([0x2652ad42d4d2122f3accdc62aa4710])) (.tip ([0x2652ad42d4d212293b18db32abc710]))) (.tip
    ([0x2652ad42d4ca522f3b18db32b20710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4294d2122d3accdaf2b18710])) (.tip ([0x2652ad42d4d212463abcdb32aa4710]))) (.tip
    ([0x2652ad4334d212293b18daf2ab4710]))) (.fork (.fork (.tip ([0x2652ad4484ca52333b18daf2ab4710]))
    (.tip ([0x2652ad4294cb52483b18db32abc710]))) (.tip ([0x2652ad42d4d212463accdaf2aa4710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294ccd2483b18dad2abc710])) (.tip
    ([0x2652ad42d4ca52463abcdb32b20710]))) (.tip ([0x2652ad42d4d212463aa4daf2acc710]))) (.fork
    (.fork (.tip ([0x2652ad42f4ca52463b20db32ab4710])) (.tip ([0x2652ad42f4d212463aa4db32ab4710])))
    (.tip ([0x2652ad42d4d192483aa4db32abc710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4294ccd2463b20daf2ab4710])) (.tip ([0x2652ad42d4d212293b18db32abc710]))) (.tip
    ([0x2652ad42d4d192483abcdb32aa4710]))) (.fork (.fork (.tip ([0x2652ad4294cb52463accdc82abc710]))
    (.tip ([0x2652ad42f4ca52333b18dc82ab4710]))) (.tip ([0x2652ad42d4d212293accdaf2b18710]))))))
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d192483accdaf2ab4710])) (.tip
    ([0x2652ad4294d2122d3accdc62abc710]))) (.fork (.tip ([0x2652ad42d4ca52463accdc82abc710])) (.tip
    ([0x2652ad42d4ca52333b18dc82abc710])))) (.fork (.fork (.tip
    ([0x2652ad42d4d2122f3accdc62aa4710])) (.tip ([0x2652ad42d4d212463accda92abc710]))) (.tip
    ([0x2652ad4484ca52463accdaf2ab4710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4294d212333b18daf2ab4710])) (.tip ([0x2652ad42d4ca52463b20db32abc710]))) (.tip
    ([0x2652ad4484ca52463ab4db32abc710]))) (.fork (.fork (.tip ([0x2652ad4294d2122d3b18db32abc710]))
    (.tip ([0x2652ad42d4d212333b18da92abc710]))) (.tip ([0x2652ad4294cb52333b18daf2b20710])))))
    (.fork (.fork (.fork (.fork (.tip ([0x2652ad4294d2122d3accdaf2b18710])) (.tip
    ([0x2652ad4334d212463aa4daf2ab4710]))) (.tip ([0x2652ad4334ca52463b20daf2ab4710]))) (.fork
    (.fork (.tip ([0x2652ad42d4d212293b18db32abc710])) (.tip ([0x2652ad42f4ca52483accdc62ab4710])))
    (.tip ([0x2652ad42d4ca52483accdc62abc710])))) (.fork (.fork (.fork (.tip
    ([0x2652ad4484ca52463abcdb32ab4710])) (.tip ([0x2652ad42d4d212293accdc62abc710]))) (.tip
    ([0x2652ad42d4d212463accdaf2aa4710]))) (.fork (.fork (.tip ([0x2652ad4294cb52483accdc62abc710]))
    (.tip ([0x2652ad42d4ca52333b18daf2b20710]))) (.tip
    ([0x2652ad42d4d212463accdaf2aa4710]))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x46512122b3ab4daf2acc70c])) (.tip ([0x2d50ad2483accdaf2b1870c]))) (.fork (.tip
    ([0x4850ad22d3b18db32abc70c])) (.tip ([0x2d50bd2483b18db32aac70c])))) (.fork (.fork (.tip
    ([0x2b51212463abcdb32ab470c])) (.tip ([0x2d50ad2483b18daf2acc70c]))) (.fork (.tip
    ([0x2d51192483aacdaf2acc70c])) (.tip ([0x2b50b52483b18db32abc70c]))))) (.fork (.fork (.fork
    (.tip ([0x2d50ad2483accdaf2b1870c])) (.tip ([0x2b50b52463accdaf2b2070c]))) (.fork (.tip
    ([0x2b50bd2333b18dc82ab470c])) (.tip ([0x2f50ad2483accdc62ab470c])))) (.fork (.fork (.tip
    ([0x2d50bd2463accdc82aac70c])) (.tip ([0x2b50b52483b18db32abc70c]))) (.tip
    ([0x2b51212463accdaf2ab470c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2d51192483accdaf2aac70c])) (.tip ([0x2d50ad2463abcdb32b2070c]))) (.fork (.tip
    ([0x2b50b52463accdc82abc70c])) (.tip ([0x2d512122b3b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2b50bd2483accdc62ab470c])) (.tip ([0x2f51212463accdab2ab470c]))) (.tip
    ([0x2b50b52463accdaf2b2070c])))) (.fork (.fork (.fork (.tip ([0x2b50b522f3accdc62b2070c])) (.tip
    ([0x2d512122b3accdc62abc70c]))) (.fork (.tip ([0x2b51212463abcdb32ab470c])) (.tip
    ([0x2d51212333b18daf2aac70c])))) (.fork (.fork (.tip ([0x2b51212333b18daf2ab470c])) (.tip
    ([0x2b512122d3b18db32abc70c]))) (.tip ([0x4650ad2483accdad2abc70c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x46512122b3accdaf2ab470c])) (.tip ([0x2d50ad2333b18daf2b2070c]))) (.fork
    (.tip ([0x2b50b52483accdc62abc70c])) (.tip ([0x2f512122b3accdc62ab470c])))) (.fork (.fork (.tip
    ([0x2b50bd2483b18db32ab470c])) (.tip ([0x4850ad2463abcdb32ab470c]))) (.tip
    ([0x2b50cd2483b18daf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2b512122d3accdaf2b1870c])) (.tip
    ([0x2b50b522f3b18db32b2070c]))) (.fork (.tip ([0x2b50b52463b20daf2acc70c])) (.tip
    ([0x2d51212333b18daf2aac70c])))) (.fork (.fork (.tip ([0x2b51212463ab4db32abc70c])) (.tip
    ([0x2d51212463accdab2abc70c]))) (.tip ([0x2f50ad2483accdc62ab470c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2b512122d3b18daf2acc70c])) (.tip ([0x2d50ad2483abcdb32b1870c]))) (.fork (.tip
    ([0x4850ad2463accdad2abc70c])) (.tip ([0x2d50ad2483b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2b512122f3accdc62ab470c])) (.tip ([0x2d50bd2463accdc82aac70c]))) (.tip
    ([0x4850ad22f3b18db32ab470c])))) (.fork (.fork (.fork (.tip ([0x2d51212463accdaf2aac70c])) (.tip
    ([0x2b50b52483b18db32abc70c]))) (.fork (.tip ([0x2d512122f3b18db32aac70c])) (.tip
    ([0x2b50b52483accdc62abc70c])))) (.fork (.fork (.tip ([0x4850ad22d3b18db32abc70c])) (.tip
    ([0x2d51212463accdab2abc70c]))) (.tip ([0x2b50b52483accdc62abc70c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2d512122b3abcdb32b1870c])) (.tip ([0x2b50b52463accdaf2b2070c])))
    (.fork (.tip ([0x2d512122b3accdc62abc70c])) (.tip ([0x2f512122b3b18db32ab470c])))) (.fork (.fork
    (.tip ([0x2b50bd2463b20db32ab470c])) (.tip ([0x3351212463aacdaf2ab470c]))) (.fork (.tip
    ([0x2b51192483abcdb32ab470c])) (.tip ([0x2d50ad2333b18dc82abc70c]))))) (.fork (.fork (.fork
    (.tip ([0x2d50ad22f3accdc62b2070c])) (.tip ([0x2b512122f3b18db32ab470c]))) (.fork (.tip
    ([0x2b50b52483b18daf2acc70c])) (.tip ([0x2f50ad2483b18db32ab470c])))) (.fork (.fork (.tip
    ([0x2b50bd2463accdc82ab470c])) (.tip ([0x2d50ad2463b20db32abc70c]))) (.tip
    ([0x4850ad22f3accdc62ab470c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2b51192483accdad2abc70c])) (.tip ([0x2b50b52483accdaf2b1870c]))) (.fork (.tip
    ([0x4850ad22d3accdc62abc70c])) (.tip ([0x2d51212333b18dab2abc70c])))) (.fork (.fork (.tip
    ([0x2b512122f3accdc62ab470c])) (.tip ([0x2f50ad2463b20db32ab470c]))) (.tip
    ([0x2b51192483accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x4850ad2333b18daf2ab470c])) (.tip
    ([0x2d50ad2463accdc82abc70c]))) (.fork (.tip ([0x2b51212463accdaf2ab470c])) (.tip
    ([0x2d51192483aacdb32abc70c])))) (.fork (.fork (.tip ([0x4650ad2483abcdb32ab470c])) (.tip
    ([0x2d50ad2483b18db32abc70c]))) (.tip ([0x2d51192483accdab2abc70c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4650ad2483accdad2abc70c])) (.tip ([0x4850ad22d3abcdb32b1870c]))) (.fork
    (.tip ([0x2d51212463accdab2abc70c])) (.tip ([0x2b50bd2463accdc82ab470c])))) (.fork (.fork (.tip
    ([0x4850ad22f3accdc62ab470c])) (.tip ([0x2d51212463abcdb32aac70c]))) (.tip
    ([0x2d51212463accdaf2aac70c])))) (.fork (.fork (.fork (.tip ([0x2b50b52483accdaf2b1870c])) (.tip
    ([0x2d50bd2483accdc62aac70c]))) (.fork (.tip ([0x2b50b52483b18daf2acc70c])) (.tip
    ([0x2b50b52333b18daf2b2070c])))) (.fork (.fork (.tip ([0x2b51212463accdaf2ab470c])) (.tip
    ([0x2b50b52483accdc62abc70c]))) (.tip ([0x4650ad2483ab4db32abc70c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2b51212463accdaf2ab470c])) (.tip ([0x2b51212463accdaf2ab470c]))) (.fork (.tip
    ([0x2d50ad2483accdc62abc70c])) (.tip ([0x2d50ad2483b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2b50cd2463b20daf2ab470c])) (.tip ([0x2b50b52463b20db32abc70c]))) (.tip
    ([0x2b51212463accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2d50cd2463b20daf2aac70c])) (.tip
    ([0x2b50b52463abcdb32b2070c]))) (.fork (.tip ([0x3350ad2463b20dad2abc70c])) (.tip
    ([0x2d50cd2483b18dab2abc70c])))) (.fork (.fork (.tip ([0x2b51212463accdad2abc70c])) (.tip
    ([0x2f512122b3b18db32ab470c]))) (.tip ([0x2b50b52483accdc62abc70c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x4850ad22d3abcdb32b1870c])) (.tip
    ([0x2d51212463accdaf2aac70c]))) (.fork (.tip ([0x2b51212463ab4db32abc70c])) (.tip
    ([0x2f50ad2463b20db32ab470c])))) (.fork (.fork (.tip ([0x4850ad2463abcdb32ab470c])) (.tip
    ([0x2b50b52483b18daf2acc70c]))) (.fork (.tip ([0x3350ad2483b18daf2ab470c])) (.tip
    ([0x2b50b52483b18db32abc70c]))))) (.fork (.fork (.fork (.tip ([0x2d50ad2483accdaf2b1870c]))
    (.tip ([0x2d51212463accdaf2aac70c]))) (.fork (.tip ([0x2d512122b3b18daf2acc70c])) (.tip
    ([0x2f50ad2333b18dc82ab470c])))) (.fork (.fork (.tip ([0x2b50bd2463accdc82ab470c])) (.tip
    ([0x2b51212463ab4db32abc70c]))) (.tip ([0x4850ad2463accdaf2ab470c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2b51192483abcdb32ab470c])) (.tip ([0x2d50ad2483accdaf2b1870c]))) (.fork (.tip
    ([0x2b50b52483b18db32abc70c])) (.tip ([0x2d50ad2483b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2b50bd2483accdc62ab470c])) (.tip ([0x2b50bd2463accdc82ab470c]))) (.tip
    ([0x2b51192483accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2b50b522f3accdc62b2070c])) (.tip
    ([0x2b512122d3accdc62abc70c]))) (.fork (.tip ([0x46512122b3accdaf2ab470c])) (.tip
    ([0x2d50bd2483b18db32aac70c])))) (.fork (.fork (.tip ([0x2b50cd2483b18daf2ab470c])) (.tip
    ([0x2d50ad2483b18db32abc70c]))) (.tip ([0x2b51192483accdad2abc70c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4850ad2463accdaf2ab470c])) (.tip ([0x2d512122b3abcdb32b1870c]))) (.fork
    (.tip ([0x2b51212463accdad2abc70c])) (.tip ([0x2f51212463accdab2ab470c])))) (.fork (.fork (.tip
    ([0x2d512122f3accdc62aac70c])) (.tip ([0x2d50ad2463abcdb32b2070c]))) (.tip
    ([0x4650ad2483abcdb32ab470c])))) (.fork (.fork (.fork (.tip ([0x2b512122d3accdaf2b1870c])) (.tip
    ([0x2b50b522f3accdc62b2070c]))) (.fork (.tip ([0x3350ad2483b18daf2ab470c])) (.tip
    ([0x2d50ad2333b18daf2b2070c])))) (.fork (.fork (.tip ([0x2b51192483ab4db32abc70c])) (.tip
    ([0x2d50ad2483accdc62abc70c]))) (.tip ([0x3351192483aacdad2abc70c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2b512122d3accdaf2b1870c])) (.tip ([0x2b50b52483abcdb32b1870c]))) (.fork (.tip
    ([0x2d50ad2463accdc82abc70c])) (.tip ([0x2d51212333b18dab2abc70c])))) (.fork (.fork (.tip
    ([0x2b51212463accdad2abc70c])) (.tip ([0x2d50ad2463b20db32abc70c]))) (.tip
    ([0x2b50bd2483b18db32ab470c])))) (.fork (.fork (.fork (.tip ([0x2d50ad2463accdaf2b2070c])) (.tip
    ([0x2d50ad2463abcdb32b2070c]))) (.fork (.tip ([0x3350ad2483b18dad2abc70c])) (.tip
    ([0x2b50b52483b18db32abc70c])))) (.fork (.fork (.tip ([0x4850ad22d3accdc62abc70c])) (.tip
    ([0x2b50b52463accdc82abc70c]))) (.tip ([0x2b51192483accdad2abc70c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x4850ad2463ab4daf2acc70c])) (.tip ([0x2b512122d3b18daf2acc70c])))
    (.fork (.tip ([0x4850ad22d3accdc62abc70c])) (.tip ([0x2f50ad2483b18db32ab470c])))) (.fork (.fork
    (.tip ([0x2b512122f3b18db32ab470c])) (.tip ([0x2b51212463accdaf2ab470c]))) (.fork (.tip
    ([0x2b51192483accdaf2ab470c])) (.tip ([0x2d50bd2333b18dc82aac70c]))))) (.fork (.fork (.fork
    (.tip ([0x2d512122b3accdaf2b1870c])) (.tip ([0x2b50b522f3b18db32b2070c]))) (.fork (.tip
    ([0x2b51212463ab4daf2acc70c])) (.tip ([0x2b50bd2483b18db32ab470c])))) (.fork (.fork (.tip
    ([0x4650ad2483ab4db32abc70c])) (.tip ([0x2d512122b3accdc62abc70c]))) (.tip
    ([0x2d50ad22f3accdc62b2070c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x4850ad2333b18dad2abc70c])) (.tip ([0x2b50b522f3b18db32b2070c]))) (.fork (.tip
    ([0x2d50ad2483accdc62abc70c])) (.tip ([0x2d51212333b18dab2abc70c])))) (.fork (.fork (.tip
    ([0x4850ad22f3accdc62ab470c])) (.tip ([0x2d50ad2463b20db32abc70c]))) (.tip
    ([0x4850ad22f3b18db32ab470c])))) (.fork (.fork (.fork (.tip ([0x2d50cd2483b18daf2aac70c])) (.tip
    ([0x2b512122d3b18db32abc70c]))) (.fork (.tip ([0x33512122b3b18daf2ab470c])) (.tip
    ([0x2d50ad2483accdc62abc70c])))) (.fork (.fork (.tip ([0x4850ad2463abcdb32ab470c])) (.tip
    ([0x2d50ad2463b20db32abc70c]))) (.tip ([0x2b51192483accdad2abc70c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x2b51212463accdaf2ab470c])) (.tip ([0x2b50b52483abcdb32b1870c]))) (.fork
    (.tip ([0x4850ad2463accdad2abc70c])) (.tip ([0x2d512122b3b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2b50b522f3accdc62b2070c])) (.tip ([0x2f50ad2463b20db32ab470c]))) (.tip
    ([0x4850ad2463accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2b50b52463accdaf2b2070c])) (.tip
    ([0x2d51212463aacdaf2acc70c]))) (.fork (.tip ([0x3350ad2463b20daf2ab470c])) (.tip
    ([0x2d50cd2483b18daf2aac70c])))) (.fork (.fork (.tip ([0x2d51212333b18daf2aac70c])) (.tip
    ([0x2b50b52333b18dc82abc70c]))) (.tip ([0x2d51192483aacdb32abc70c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2b50b52463abcdb32b2070c])) (.tip ([0x2d50ad2463accdaf2b2070c]))) (.fork (.tip
    ([0x2d50ad2483accdc62abc70c])) (.tip ([0x2f50ad2483b18db32ab470c])))) (.fork (.fork (.tip
    ([0x2b51212463accdaf2ab470c])) (.tip ([0x2d512122b3b18db32abc70c]))) (.tip
    ([0x2b51192483accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2d512122f3b18db32aac70c])) (.tip
    ([0x2d512122b3b18daf2acc70c]))) (.fork (.tip ([0x2b51212463ab4db32abc70c])) (.tip
    ([0x2d50ad2483b18db32abc70c])))) (.fork (.fork (.tip ([0x4850ad2463accdad2abc70c])) (.tip
    ([0x2d50ad2483b18db32abc70c]))) (.tip ([0x4650ad2483ab4db32abc70c]))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x4650ad2483ab4daf2acc70c])) (.tip
    ([0x2b50b52483accdaf2b1870c]))) (.fork (.tip ([0x2b512122d3b18db32abc70c])) (.tip
    ([0x2f51212463aacdb32ab470c])))) (.fork (.fork (.tip ([0x2d51212463abcdb32aac70c])) (.tip
    ([0x2d50ad2483b18daf2acc70c]))) (.fork (.tip ([0x3351192483aacdaf2ab470c])) (.tip
    ([0x2d50ad2483b18db32abc70c]))))) (.fork (.fork (.fork (.tip ([0x2b50b52483accdaf2b1870c]))
    (.tip ([0x2d51192483accdaf2aac70c]))) (.fork (.tip ([0x2d50bd2333b18dc82aac70c])) (.tip
    ([0x2f51212333b18dab2ab470c])))) (.fork (.fork (.tip ([0x2f50ad2463accdc82ab470c])) (.tip
    ([0x2d51212463aacdb32abc70c]))) (.tip ([0x4850ad2463accdaf2ab470c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2b51212333b18daf2ab470c])) (.tip ([0x2d512122b3accdaf2b1870c]))) (.fork (.tip
    ([0x2d50ad2463accdc82abc70c])) (.tip ([0x2b50b52483b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2d50bd2483accdc62aac70c])) (.tip ([0x2f50ad2463accdc82ab470c]))) (.tip
    ([0x2b51192483accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2d50ad22f3accdc62b2070c])) (.tip
    ([0x2b512122d3accdc62abc70c]))) (.fork (.tip ([0x2d51212463abcdb32aac70c])) (.tip
    ([0x2b51212333b18daf2ab470c])))) (.fork (.fork (.tip ([0x2d51212333b18daf2aac70c])) (.tip
    ([0x4850ad22d3b18db32abc70c]))) (.tip ([0x2b50cd2483b18dad2abc70c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4650ad2483accdaf2ab470c])) (.tip ([0x2b50b52333b18daf2b2070c]))) (.fork
    (.tip ([0x2d50ad2483accdc62abc70c])) (.tip ([0x2f50ad2483accdc62ab470c])))) (.fork (.fork (.tip
    ([0x2d50bd2483b18db32aac70c])) (.tip ([0x4850ad2463abcdb32ab470c]))) (.tip
    ([0x2b51192483abcdb32ab470c])))) (.fork (.fork (.fork (.tip ([0x4850ad22d3accdaf2b1870c])) (.tip
    ([0x2d50ad22f3accdc62b2070c]))) (.fork (.tip ([0x33512122b3b18daf2ab470c])) (.tip
    ([0x2b51212333b18daf2ab470c])))) (.fork (.fork (.tip ([0x4850ad2463ab4db32abc70c])) (.tip
    ([0x2d50ad2463accdc82abc70c]))) (.tip ([0x2b50bd2483accdc62ab470c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4850ad22d3b18daf2acc70c])) (.tip ([0x2d50ad2483abcdb32b1870c]))) (.fork (.tip
    ([0x2b51212463accdad2abc70c])) (.tip ([0x2b50b52483b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2b50bd2483accdc62ab470c])) (.tip ([0x2d50cd2463b20dab2abc70c]))) (.tip
    ([0x2b512122f3b18db32ab470c])))) (.fork (.fork (.fork (.tip ([0x4850ad2463accdaf2ab470c])) (.tip
    ([0x2d50ad2483abcdb32b1870c]))) (.fork (.tip ([0x33512122b3b18dad2abc70c])) (.tip
    ([0x2d51192483accdab2abc70c])))) (.fork (.fork (.tip ([0x2b512122d3accdc62abc70c])) (.tip
    ([0x2d50ad2463accdc82abc70c]))) (.tip ([0x4650ad2483accdad2abc70c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2b51212463ab4daf2acc70c])) (.tip ([0x2d512122b3b18daf2acc70c])))
    (.fork (.tip ([0x2b512122d3accdc62abc70c])) (.tip ([0x2b512122f3b18db32ab470c])))) (.fork (.fork
    (.tip ([0x2d50bd2463b20db32aac70c])) (.tip ([0x3350ad2463b20daf2ab470c]))) (.fork (.tip
    ([0x2d51192483abcdb32aac70c])) (.tip ([0x2b50b52333b18dc82abc70c]))))) (.fork (.fork (.fork
    (.tip ([0x2b512122d3accdaf2b1870c])) (.tip ([0x2d50ad22f3b18db32b2070c]))) (.fork (.tip
    ([0x2d51212463aacdaf2acc70c])) (.tip ([0x2f50ad2483b18db32ab470c])))) (.fork (.fork (.tip
    ([0x46512122b3ab4db32abc70c])) (.tip ([0x2b50b52463b20db32abc70c]))) (.tip
    ([0x2b512122f3accdc62ab470c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2b51212333b18dad2abc70c])) (.tip ([0x2d50ad22f3b18db32b2070c]))) (.fork (.tip
    ([0x2b512122d3accdc62abc70c])) (.tip ([0x2b51212333b18dad2abc70c])))) (.fork (.fork (.tip
    ([0x2d512122f3accdc62aac70c])) (.tip ([0x2b50bd2463b20db32ab470c]))) (.tip
    ([0x4650ad2483accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2b50cd2483b18daf2ab470c])) (.tip
    ([0x2d512122b3b18db32abc70c]))) (.fork (.tip ([0x4850ad2463accdaf2ab470c])) (.tip
    ([0x2d50ad2483b18db32abc70c])))) (.fork (.fork (.tip ([0x2b51212463abcdb32ab470c])) (.tip
    ([0x2d51212463aacdb32abc70c]))) (.tip ([0x4650ad2483accdad2abc70c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4850ad2463accdad2abc70c])) (.tip ([0x2d50ad2483abcdb32b1870c]))) (.fork
    (.tip ([0x2b51212463accdad2abc70c])) (.tip ([0x2d51192483aacdb32abc70c])))) (.fork (.fork (.tip
    ([0x2d50ad22f3accdc62b2070c])) (.tip ([0x2f51212463aacdb32ab470c]))) (.tip
    ([0x2b51212463accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2d50ad2463accdaf2b2070c])) (.tip
    ([0x2d50ad2483b18daf2acc70c]))) (.fork (.tip ([0x3351212463aacdaf2ab470c])) (.tip
    ([0x2d50cd2483b18daf2aac70c])))) (.fork (.fork (.tip ([0x2b51212333b18daf2ab470c])) (.tip
    ([0x2d50ad2333b18dc82abc70c]))) (.tip ([0x2b51192483ab4db32abc70c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2b51212463abcdb32ab470c])) (.tip ([0x2b51212463accdaf2ab470c]))) (.fork (.tip
    ([0x2b50b52483accdc62abc70c])) (.tip ([0x2f51192483aacdb32ab470c])))) (.fork (.fork (.tip
    ([0x2b51212463accdaf2ab470c])) (.tip ([0x2f50cd2463b20dab2ab470c]))) (.tip
    ([0x4650ad2483accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2b512122f3b18db32ab470c])) (.tip
    ([0x2d512122b3b18daf2acc70c]))) (.fork (.tip ([0x4850ad2463ab4db32abc70c])) (.tip
    ([0x2b50cd2483b18dad2abc70c])))) (.fork (.fork (.tip ([0x2d51212463accdab2abc70c])) (.tip
    ([0x2f50ad2483b18db32ab470c]))) (.tip ([0x2b51192483ab4db32abc70c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2b512122d3abcdb32b1870c])) (.tip
    ([0x2d50ad2463accdaf2b2070c]))) (.fork (.tip ([0x4850ad2463ab4db32abc70c])) (.tip
    ([0x2d50ad2463b20db32abc70c])))) (.fork (.fork (.tip ([0x4850ad2463abcdb32ab470c])) (.tip
    ([0x2b50b522f3b18db32b2070c]))) (.fork (.tip ([0x4650ad2483abcdb32ab470c])) (.tip
    ([0x2d50ad2333b18dc82abc70c]))))) (.fork (.fork (.fork (.tip ([0x2d50ad2463accdaf2b2070c]))
    (.tip ([0x2d512122f3b18db32aac70c]))) (.fork (.tip ([0x2d50ad2483b18daf2acc70c])) (.tip
    ([0x2f50cd2483b18dab2ab470c])))) (.fork (.fork (.tip ([0x2f50ad2463accdc82ab470c])) (.tip
    ([0x2d51212463aacdb32abc70c]))) (.tip ([0x2b51212463accdaf2ab470c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2b51212463accdad2abc70c])) (.tip ([0x2b50b52483accdaf2b1870c]))) (.fork (.tip
    ([0x2d50ad2483accdc62abc70c])) (.tip ([0x2d51192483accdab2abc70c])))) (.fork (.fork (.tip
    ([0x2f50ad2483accdc62ab470c])) (.tip ([0x2b50bd2463accdc82ab470c]))) (.tip
    ([0x2d51192483accdaf2aac70c])))) (.fork (.fork (.fork (.tip ([0x2b51212333b18daf2ab470c])) (.tip
    ([0x2d50ad2483accdc62abc70c]))) (.fork (.tip ([0x4650ad2483accdaf2ab470c])) (.tip
    ([0x2b50bd2483b18db32ab470c])))) (.fork (.fork (.tip ([0x46512122b3abcdb32ab470c])) (.tip
    ([0x2b50b52483b18db32abc70c]))) (.tip ([0x2b51192483accdad2abc70c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x46512122b3accdad2abc70c])) (.tip ([0x2b512122d3abcdb32b1870c]))) (.fork
    (.tip ([0x2b51212463accdad2abc70c])) (.tip ([0x2f50ad2463accdc82ab470c])))) (.fork (.fork (.tip
    ([0x2b512122f3accdc62ab470c])) (.tip ([0x2b51212463abcdb32ab470c]))) (.tip
    ([0x2b51212463abcdb32ab470c])))) (.fork (.fork (.fork (.tip ([0x2d50ad2483accdaf2b1870c])) (.tip
    ([0x2b50b522f3accdc62b2070c]))) (.fork (.tip ([0x2d50ad2483b18daf2acc70c])) (.tip
    ([0x2d50ad2333b18daf2b2070c])))) (.fork (.fork (.tip ([0x2b51192483accdaf2ab470c])) (.tip
    ([0x2b50b52483accdc62abc70c]))) (.tip ([0x3350ad2483b18dad2abc70c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x4850ad22d3accdaf2b1870c])) (.tip ([0x2d51212463accdaf2aac70c]))) (.fork (.tip
    ([0x2b50b52463accdc82abc70c])) (.tip ([0x2b51212333b18dad2abc70c])))) (.fork (.fork (.tip
    ([0x2b50cd2463b20dad2abc70c])) (.tip ([0x2d50ad2463b20db32abc70c]))) (.tip
    ([0x4850ad2463accdaf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2b50cd2463b20daf2ab470c])) (.tip
    ([0x2d50ad2463abcdb32b2070c]))) (.fork (.tip ([0x3351212463aacdad2abc70c])) (.tip
    ([0x2d50cd2483b18dab2abc70c])))) (.fork (.fork (.tip ([0x2b50b52483accdc62abc70c])) (.tip
    ([0x2b50b52463accdc82abc70c]))) (.tip ([0x2d50ad2483accdc62abc70c]))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x2b51192483ab4daf2acc70c])) (.tip ([0x2d51212333b18daf2aac70c])))
    (.fork (.tip ([0x2d50ad2483accdc62abc70c])) (.tip ([0x2d50ad2483b18db32abc70c])))) (.fork (.fork
    (.tip ([0x2d512122f3b18db32aac70c])) (.tip ([0x4850ad2463accdaf2ab470c]))) (.fork (.tip
    ([0x4650ad2483accdaf2ab470c])) (.tip ([0x2b50bd2333b18dc82ab470c]))))) (.fork (.fork (.fork
    (.tip ([0x4850ad22d3accdaf2b1870c])) (.tip ([0x2d50ad22f3b18db32b2070c]))) (.fork (.tip
    ([0x2d50ad2463b20daf2acc70c])) (.tip ([0x2d50bd2483b18db32aac70c])))) (.fork (.fork (.tip
    ([0x2d512122b3b18db32abc70c])) (.tip ([0x2d50ad2483accdc62abc70c]))) (.tip
    ([0x2b50b522f3accdc62b2070c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2b50cd2483b18dad2abc70c])) (.tip ([0x2d51192483abcdb32aac70c]))) (.fork (.tip
    ([0x2b50b52483accdc62abc70c])) (.tip ([0x2d50cd2483b18dab2abc70c])))) (.fork (.fork (.tip
    ([0x2b512122f3accdc62ab470c])) (.tip ([0x2d50bd2463b20db32aac70c]))) (.tip
    ([0x2d50ad22f3b18db32b2070c])))) (.fork (.fork (.fork (.tip ([0x2b51212463accdaf2ab470c])) (.tip
    ([0x2d50ad2483b18db32abc70c]))) (.fork (.tip ([0x3350ad2483b18daf2ab470c])) (.tip
    ([0x2b50b52483accdc62abc70c])))) (.fork (.fork (.tip ([0x2b512122d3b18db32abc70c])) (.tip
    ([0x2b50b52463b20db32abc70c]))) (.tip ([0x2d50ad2483accdc62abc70c])))))) (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x2b51192483accdaf2ab470c])) (.tip ([0x2d51212463abcdb32aac70c]))) (.fork
    (.tip ([0x2d50ad2463accdc82abc70c])) (.tip ([0x2b512122d3b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2b50bd2483accdc62ab470c])) (.tip ([0x2b50bd2463b20db32ab470c]))) (.tip
    ([0x2d50ad2463accdaf2b2070c])))) (.fork (.fork (.fork (.tip ([0x2d50ad22f3accdc62b2070c])) (.tip
    ([0x2d50ad2483accdaf2b1870c]))) (.fork (.tip ([0x2d50ad2463b20daf2acc70c])) (.tip
    ([0x2b50cd2483b18daf2ab470c])))) (.fork (.fork (.tip ([0x4850ad2333b18daf2ab470c])) (.tip
    ([0x2d512122b3b18db32abc70c]))) (.tip ([0x2b51192483accdad2abc70c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2b512122d3accdaf2b1870c])) (.tip ([0x2b50b52463accdaf2b2070c]))) (.fork (.tip
    ([0x2b50b52483accdc62abc70c])) (.tip ([0x2f51192483accdab2ab470c])))) (.fork (.fork (.tip
    ([0x2f50ad2463b20db32ab470c])) (.tip ([0x2d50ad2483b18db32abc70c]))) (.tip
    ([0x2d51212463accdaf2aac70c])))) (.fork (.fork (.fork (.tip ([0x4850ad22f3b18db32ab470c])) (.tip
    ([0x2b512122d3b18daf2acc70c]))) (.fork (.tip ([0x2d51212463aacdb32abc70c])) (.tip
    ([0x2d50ad2483b18db32abc70c])))) (.fork (.fork (.tip ([0x2b50b52463accdc82abc70c])) (.tip
    ([0x2b50bd2483b18db32ab470c]))) (.tip ([0x2d512122b3accdaf2b1870c])))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2b51212463ab4daf2acc70c])) (.tip ([0x2b51212463accdaf2ab470c]))) (.fork (.tip
    ([0x2b50bd2463b20db32ab470c])) (.tip ([0x2b51212463abcdb32ab470c])))) (.fork (.fork (.tip
    ([0x2b51192483accdad2abc70c])) (.tip ([0x2b51212463accdaf2ab470c]))) (.fork (.tip
    ([0x2b51212333b18daf2ab470c])) (.tip ([0x2b51212463accdad2abc70c]))))) (.fork (.fork (.fork
    (.tip ([0x2b51192483ab4db32abc70c])) (.tip ([0x2b50b52463abcdb32b2070c]))) (.fork (.tip
    ([0x2b51212463accdaf2ab470c])) (.tip ([0x2b50bd2463accdc82ab470c])))) (.fork (.fork (.tip
    ([0x2b512122d3accdc62abc70c])) (.tip ([0x2b51212333b18daf2ab470c]))) (.tip
    ([0x2b50b52483accdaf2b1870c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2b512122d3b18daf2acc70c])) (.tip ([0x2b50b52483b18db32abc70c]))) (.fork (.tip
    ([0x2b51212463ab4db32abc70c])) (.tip ([0x2b50b52463abcdb32b2070c])))) (.fork (.fork (.tip
    ([0x2b51192483accdad2abc70c])) (.tip ([0x2b50b52463accdc82abc70c]))) (.fork (.tip
    ([0x2b51192483abcdb32ab470c])) (.tip ([0x2b50b52483b18db32abc70c]))))) (.fork (.fork (.fork
    (.tip ([0x2b51192483ab4db32abc70c])) (.tip ([0x2b51192483abcdb32ab470c]))) (.fork (.tip
    ([0x2b512122d3b18daf2acc70c])) (.tip ([0x2b50b522f3b18db32b2070c])))) (.fork (.fork (.tip
    ([0x2b51212333b18daf2ab470c])) (.tip ([0x2b512122f3b18db32ab470c]))) (.tip
    ([0x2b51212463accdad2abc70c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2b51212463ab4db32abc70c])) (.tip ([0x2b50bd2483accdc62ab470c]))) (.fork (.tip
    ([0x2b51212333b18dad2abc70c])) (.tip ([0x2b512122d3accdc62abc70c])))) (.fork (.fork (.tip
    ([0x2b512122d3accdaf2b1870c])) (.tip ([0x2b512122d3abcdb32b1870c]))) (.fork (.tip
    ([0x2b50b52483b18daf2acc70c])) (.tip ([0x2b512122d3accdaf2b1870c]))))) (.fork (.fork (.fork
    (.tip ([0x2b50b52463b20daf2acc70c])) (.tip ([0x2b50bd2333b18dc82ab470c]))) (.fork (.tip
    ([0x2b50bd2483b18db32ab470c])) (.tip ([0x2b51212463accdaf2ab470c])))) (.fork (.fork (.tip
    ([0x2b50cd2463b20dad2abc70c])) (.tip ([0x2b51212463accdaf2ab470c]))) (.tip
    ([0x2b50cd2483b18daf2ab470c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2b51212463accdad2abc70c])) (.tip ([0x2b512122f3accdc62ab470c]))) (.fork (.tip
    ([0x2b51212463accdad2abc70c])) (.tip ([0x2b51212463abcdb32ab470c])))) (.fork (.fork (.tip
    ([0x2b50cd2463b20daf2ab470c])) (.tip ([0x2b50b52483abcdb32b1870c]))) (.fork (.tip
    ([0x2b512122d3accdc62abc70c])) (.tip ([0x2b512122d3accdaf2b1870c]))))) (.fork (.fork (.fork
    (.tip ([0x2b50b522f3b18db32b2070c])) (.tip ([0x2b51212463abcdb32ab470c]))) (.fork (.tip
    ([0x2b50b52483b18db32abc70c])) (.tip ([0x2b51212333b18daf2ab470c])))) (.fork (.fork (.tip
    ([0x2b51212463ab4db32abc70c])) (.tip ([0x2b50b52483b18db32abc70c]))) (.tip
    ([0x2b512122f3b18db32ab470c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2b50b52483accdc62abc70c])) (.tip ([0x2b50b52463accdc82abc70c]))) (.fork (.tip
    ([0x2b512122f3b18db32ab470c])) (.tip ([0x2b51212463abcdb32ab470c])))) (.fork (.fork (.tip
    ([0x2b51192483accdad2abc70c])) (.tip ([0x2b50bd2463accdc82ab470c]))) (.fork (.tip
    ([0x2b51212463ab4daf2acc70c])) (.tip ([0x2b50b522f3b18db32b2070c]))))) (.fork (.fork (.fork
    (.tip ([0x2b51192483ab4db32abc70c])) (.tip ([0x2b51212463accdaf2ab470c]))) (.fork (.tip
    ([0x2b512122d3b18db32abc70c])) (.tip ([0x2b51192483accdaf2ab470c])))) (.fork (.fork (.tip
    ([0x2b51212463accdaf2ab470c])) (.tip ([0x2b50b52483accdc62abc70c]))) (.tip
    ([0x2b50b52463abcdb32b2070c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2b51212463abcdb32ab470c])) (.tip ([0x2b50b52463abcdb32b2070c]))) (.fork (.tip
    ([0x2b50b52483b18daf2acc70c])) (.tip ([0x2b50bd2483accdc62ab470c])))) (.fork (.fork (.tip
    ([0x2b50b522f3accdc62b2070c])) (.tip ([0x2b512122f3b18db32ab470c]))) (.fork (.tip
    ([0x2b51192483accdad2abc70c])) (.tip ([0x2b512122d3accdc62abc70c]))))) (.fork (.fork (.fork
    (.tip ([0x2b51212333b18dad2abc70c])) (.tip ([0x2b51212463accdad2abc70c]))) (.fork (.tip
    ([0x2b50cd2463b20daf2ab470c])) (.tip ([0x2b512122d3b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2b50b52463accdc82abc70c])) (.tip ([0x2b51212333b18dad2abc70c]))) (.tip
    ([0x2b51212463accdad2abc70c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2b50b522f3accdc62b2070c])) (.tip ([0x2b50cd2483b18dad2abc70c]))) (.fork (.tip
    ([0x2b512122f3accdc62ab470c])) (.tip ([0x2b512122d3b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2b512122d3b18db32abc70c])) (.tip ([0x2b50bd2483accdc62ab470c]))) (.fork (.tip
    ([0x2b50b52463b20db32abc70c])) (.tip ([0x2b50b52483accdaf2b1870c]))))) (.fork (.fork (.fork
    (.tip ([0x2b51192483accdad2abc70c])) (.tip ([0x2b50b52483accdc62abc70c]))) (.fork (.tip
    ([0x2b51212463abcdb32ab470c])) (.tip ([0x2b512122f3b18db32ab470c])))) (.fork (.fork (.tip
    ([0x2b50b52463b20db32abc70c])) (.tip ([0x2b50b52463accdaf2b2070c]))) (.tip
    ([0x2b512122d3b18db32abc70c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2b51212463abcdb32ab470c])) (.tip ([0x2b50b52463b20db32abc70c]))) (.fork (.tip
    ([0x2b51192483accdaf2ab470c])) (.tip ([0x2b50b52483accdc62abc70c])))) (.fork (.fork (.tip
    ([0x2b50cd2483b18dad2abc70c])) (.tip ([0x2b51212463accdaf2ab470c]))) (.tip
    ([0x2b50cd2463b20daf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2b50b52483b18daf2acc70c])) (.tip
    ([0x2b50b52483accdaf2b1870c]))) (.fork (.tip ([0x2b51192483accdaf2ab470c])) (.tip
    ([0x2b50b52463accdc82abc70c])))) (.fork (.fork (.tip ([0x2b51192483abcdb32ab470c])) (.tip
    ([0x2b51212463accdaf2ab470c]))) (.tip ([0x2b50b52483abcdb32b1870c])))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x2b50bd2463b20db32ab470c])) (.tip
    ([0x2b51212463ab4db32abc70c]))) (.fork (.tip ([0x2b50b52463b20db32abc70c])) (.tip
    ([0x2b512122f3b18db32ab470c])))) (.fork (.fork (.tip ([0x2b51192483ab4db32abc70c])) (.tip
    ([0x2b50b52483b18daf2acc70c]))) (.fork (.tip ([0x2b512122d3b18db32abc70c])) (.tip
    ([0x2b50bd2483b18db32ab470c]))))) (.fork (.fork (.fork (.tip ([0x2b51192483ab4daf2acc70c]))
    (.tip ([0x2b512122d3accdaf2b1870c]))) (.fork (.tip ([0x2b512122d3abcdb32b1870c])) (.tip
    ([0x2b512122d3abcdb32b1870c])))) (.fork (.fork (.tip ([0x2b50b52483accdc62abc70c])) (.tip
    ([0x2b51212333b18daf2ab470c]))) (.tip ([0x2b512122d3b18daf2acc70c]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x2b51192483ab4db32abc70c])) (.tip ([0x2b50b52483abcdb32b1870c]))) (.fork (.tip
    ([0x2b50b52483b18db32abc70c])) (.tip ([0x2b512122f3b18db32ab470c])))) (.fork (.fork (.tip
    ([0x2b512122d3b18daf2acc70c])) (.tip ([0x2b50bd2333b18dc82ab470c]))) (.fork (.tip
    ([0x2b51192483abcdb32ab470c])) (.tip ([0x2b51212463accdaf2ab470c]))))) (.fork (.fork (.fork
    (.tip ([0x2b51192483abcdb32ab470c])) (.tip ([0x2b51212463ab4db32abc70c]))) (.fork (.tip
    ([0x2b50b52333b18daf2b2070c])) (.tip ([0x2b50b52333b18dc82abc70c])))) (.fork (.fork (.tip
    ([0x2b50bd2463accdc82ab470c])) (.tip ([0x2b512122d3b18db32abc70c]))) (.tip
    ([0x2b512122d3accdc62abc70c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2b51212463accdaf2ab470c])) (.tip ([0x2b51192483accdaf2ab470c]))) (.fork (.tip
    ([0x2b512122d3accdaf2b1870c])) (.tip ([0x2b50bd2463accdc82ab470c])))) (.fork (.fork (.tip
    ([0x2b50b52463b20db32abc70c])) (.tip ([0x2b50bd2463b20db32ab470c]))) (.fork (.tip
    ([0x2b50bd2463b20db32ab470c])) (.tip ([0x2b50b52483accdc62abc70c]))))) (.fork (.fork (.fork
    (.tip ([0x2b50b52483b18db32abc70c])) (.tip ([0x2b50cd2483b18daf2ab470c]))) (.fork (.tip
    ([0x2b50cd2463b20dad2abc70c])) (.tip ([0x2b50b52463accdaf2b2070c])))) (.fork (.fork (.tip
    ([0x2b51192483accdaf2ab470c])) (.tip ([0x2b50bd2483b18db32ab470c]))) (.tip
    ([0x2b512122f3b18db32ab470c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2b51192483ab4db32abc70c])) (.tip ([0x2b51212463accdad2abc70c]))) (.fork (.tip
    ([0x2b51212463ab4db32abc70c])) (.tip ([0x2b512122d3b18db32abc70c])))) (.fork (.fork (.tip
    ([0x2b50b52463b20daf2acc70c])) (.tip ([0x2b50b52483b18db32abc70c]))) (.fork (.tip
    ([0x2b50cd2483b18daf2ab470c])) (.tip ([0x2b50cd2483b18daf2ab470c]))))) (.fork (.fork (.fork
    (.tip ([0x2b50b52483accdc62abc70c])) (.tip ([0x2b50b52463b20db32abc70c]))) (.fork (.tip
    ([0x2b50b52483b18db32abc70c])) (.tip ([0x2b51212463abcdb32ab470c])))) (.fork (.fork (.tip
    ([0x2b51192483abcdb32ab470c])) (.tip ([0x2b50bd2483b18db32ab470c]))) (.tip
    ([0x2b50b52463accdaf2b2070c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2b51192483ab4daf2acc70c])) (.tip ([0x2b50bd2463b20db32ab470c]))) (.fork (.tip
    ([0x2b51212463accdad2abc70c])) (.tip ([0x2b51212463accdaf2ab470c])))) (.fork (.fork (.tip
    ([0x2b51192483accdad2abc70c])) (.tip ([0x2b50b52483b18db32abc70c]))) (.fork (.tip
    ([0x2b51212463accdaf2ab470c])) (.tip ([0x2b51212463accdad2abc70c]))))) (.fork (.fork (.fork
    (.tip ([0x2b51192483accdaf2ab470c])) (.tip ([0x2b50bd2483b18db32ab470c]))) (.fork (.tip
    ([0x2b512122f3accdc62ab470c])) (.tip ([0x2b50b52463accdaf2b2070c])))) (.fork (.fork (.tip
    ([0x2b51212333b18daf2ab470c])) (.tip ([0x2b50b52463accdc82abc70c]))) (.tip
    ([0x2b51212463ab4db32abc70c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2b51212463ab4daf2acc70c])) (.tip ([0x2b50cd2463b20daf2ab470c]))) (.fork (.tip
    ([0x2b50cd2483b18dad2abc70c])) (.tip ([0x2b50b52483accdaf2b1870c])))) (.fork (.fork (.tip
    ([0x2b50bd2483accdc62ab470c])) (.tip ([0x2b50b52333b18daf2b2070c]))) (.fork (.tip
    ([0x2b50b52463accdaf2b2070c])) (.tip ([0x2b50b52483b18db32abc70c]))))) (.fork (.fork (.fork
    (.tip ([0x2b50cd2483b18dad2abc70c])) (.tip ([0x2b50bd2483b18db32ab470c]))) (.fork (.tip
    ([0x2b51212463abcdb32ab470c])) (.tip ([0x2b51212463accdaf2ab470c])))) (.fork (.fork (.tip
    ([0x2b51212463ab4daf2acc70c])) (.tip ([0x2b51212333b18dad2abc70c]))) (.tip
    ([0x2b51192483accdaf2ab470c])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x2b50bd2463accdc82ab470c])) (.tip ([0x2b51212463abcdb32ab470c]))) (.fork (.tip
    ([0x2b51212463abcdb32ab470c])) (.tip ([0x2b50bd2483b18db32ab470c])))) (.fork (.fork (.tip
    ([0x2b50bd2483b18db32ab470c])) (.tip ([0x2b50bd2483accdc62ab470c]))) (.fork (.tip
    ([0x2b50b52483accdc62abc70c])) (.tip ([0x2b51212463accdaf2ab470c]))))) (.fork (.fork (.fork
    (.tip ([0x2b51212463ab4db32abc70c])) (.tip ([0x2b50cd2483b18daf2ab470c]))) (.fork (.tip
    ([0x2b51192483accdad2abc70c])) (.tip ([0x2b51212463accdaf2ab470c])))) (.fork (.fork (.tip
    ([0x2b51212463accdaf2ab470c])) (.tip ([0x2b50b52483abcdb32b1870c]))) (.tip
    ([0x2b51192483accdaf2ab470c]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x2b50bd2463b20db32ab470c])) (.tip ([0x2b51212463accdaf2ab470c]))) (.fork (.tip
    ([0x2b51192483accdaf2ab470c])) (.tip ([0x2b50b52333b18dc82abc70c])))) (.fork (.fork (.tip
    ([0x2b512122d3abcdb32b1870c])) (.tip ([0x2b512122f3accdc62ab470c]))) (.tip
    ([0x2b50cd2483b18daf2ab470c])))) (.fork (.fork (.fork (.tip ([0x2b51212333b18daf2ab470c])) (.tip
    ([0x2b50b52483accdaf2b1870c]))) (.fork (.tip ([0x2b51212333b18daf2ab470c])) (.tip
    ([0x2b512122f3accdc62ab470c])))) (.fork (.fork (.tip ([0x2b51212463abcdb32ab470c])) (.tip
    ([0x2b50b52483b18db32abc70c]))) (.tip ([0x2b50b522f3accdc62b2070c]))))))))) i)

end KnightMoveScan

end Knot
