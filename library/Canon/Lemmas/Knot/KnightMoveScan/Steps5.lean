/-
Checks of step 15 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data2
import Canon.Lemmas.Knot.KnightMoveScan.Data3
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of step 15 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 15 hold. -/
theorem chainOK_step15 :
    (List.range stage16.size).all (step15.chainOK stage15 stage16 step15Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 30 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 37 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 36 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 30 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 15 hold. -/
theorem pivotOK_step15 :
    (List.range step15.numPivots).all (step15.pivotOK stage15 step15Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 108 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The stage with 16 crossings scanned passes its check. -/
theorem stageOK_stage16 : stageOK 76 38 stage16 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 165 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 15 splits.** -/
theorem exists_isSplit_step15 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage15 = true)
    (hdd : ∀ i p v, v ∈ stage15.complex 38 π i p →
      stage15.diff 38 (stage15.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage15.diff 38) (stage15.complex 38 π) (stage16.diff 38)
      (stage16.complex 38 π) ι :=
  Step.exists_isSplit (X := step15) hπ hT stageOK_stage16
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 250 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 203 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step15Keep) (by decide +kernel)
    chainOK_step15 pivotOK_step15 hdd

end KnightMoveScan

end Knot
