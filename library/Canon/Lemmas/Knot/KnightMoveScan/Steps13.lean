/-
Checks of step 25 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data10
import Canon.Lemmas.Knot.KnightMoveScan.Data11
import Canon.Lemmas.Knot.KnightMoveScan.Data12
import Canon.Lemmas.Knot.KnightMoveScan.Equations25
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of step 25 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The stage with 26 crossings scanned passes its check. -/
theorem stageOK_stage26 : stageOK 76 38 stage26 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 109 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 144 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 131 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 106 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 101 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 111 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 25 splits.** -/
theorem exists_isSplit_step25 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage25 = true)
    (hdd : ∀ i p v, v ∈ stage25.complex 38 π i p →
      stage25.diff 38 (stage25.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage25.diff 38) (stage25.complex 38 π) (stage26.diff 38)
      (stage26.complex 38 π) ι :=
  Step.exists_isSplit (X := step25) hπ hT stageOK_stage26
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 99 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 123 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 139 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 68 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 111 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 55 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 77 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 434 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 314 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 232 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 209 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 187 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 152 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 126 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 166 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 175 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 161 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 141 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 400 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 400 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step25Keep) (by decide +kernel)
    chainOK_step25 pivotOK_step25 hdd

end KnightMoveScan

end Knot
