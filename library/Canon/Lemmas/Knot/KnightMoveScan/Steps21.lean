/-
Checks of step 37 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data23
import Canon.Lemmas.Knot.KnightMoveScan.Data24
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of step 37 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 37 hold. -/
theorem chainOK_step37 :
    (List.range stage38.size).all (step37.chainOK stage37 stage38 step37Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 16 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 37 hold. -/
theorem pivotOK_step37 :
    (List.range step37.numPivots).all (step37.pivotOK stage37 step37Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 48 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 44 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 45 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 41 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 41 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 34 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 30 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 38 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 22 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 20 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 16 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The stage with 38 crossings scanned passes its check. -/
theorem stageOK_stage38 : stageOK 76 38 stage38 = true :=
  stageOK_intro (by decide +kernel) (by decide +kernel)

/-- **Step 37 splits.** -/
theorem exists_isSplit_step37 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage37 = true)
    (hdd : ∀ i p v, v ∈ stage37.complex 38 π i p →
      stage37.diff 38 (stage37.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage37.diff 38) (stage37.complex 38 π) (stage38.diff 38)
      (stage38.complex 38 π) ι :=
  Step.exists_isSplit (X := step37) hπ hT stageOK_stage38
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 87 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 96 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 385 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 187 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 62 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 231 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 194 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 165 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel) (all_range_of_range' <|
      all_range'_split 400 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step37Keep) (by decide +kernel)
    chainOK_step37 pivotOK_step37 hdd

end KnightMoveScan

end Knot
