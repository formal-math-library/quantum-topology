/-
Checks of step 36 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data23
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of step 36 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 36 hold. -/
theorem chainOK_step36 :
    (List.range stage37.size).all (step36.chainOK stage36 stage37 step36Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 16 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 18 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 16 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 36 hold. -/
theorem pivotOK_step36 :
    (List.range step36.numPivots).all (step36.pivotOK stage36 step36Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 47 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 42 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 36 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The stage with 37 crossings scanned passes its check. -/
theorem stageOK_stage37 : stageOK 76 38 stage37 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 205 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 36 splits.** -/
theorem exists_isSplit_step36 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage36 = true)
    (hdd : ∀ i p v, v ∈ stage36.complex 38 π i p →
      stage36.diff 38 (stage36.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage36.diff 38) (stage36.complex 38 π) (stage37.diff 38)
      (stage37.complex 38 π) ι :=
  Step.exists_isSplit (X := step36) hπ hT stageOK_stage37
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 168 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (all_range_of_range' <|
      all_range'_split 244 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step36Keep) (by decide +kernel)
    chainOK_step36 pivotOK_step36 hdd

end KnightMoveScan

end Knot
