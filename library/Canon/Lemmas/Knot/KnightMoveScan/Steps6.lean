/-
Checks of step 16 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data3
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of step 16 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 16 hold. -/
theorem chainOK_step16 :
    (List.range stage17.size).all (step16.chainOK stage16 stage17 step16Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 30 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 37 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 36 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 16 hold. -/
theorem pivotOK_step16 :
    (List.range step16.numPivots).all (step16.pivotOK stage16 step16Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 102 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 73 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The stage with 17 crossings scanned passes its check. -/
theorem stageOK_stage17 : stageOK 76 38 stage17 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 153 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 161 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 16 splits.** -/
theorem exists_isSplit_step16 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage16 = true)
    (hdd : ∀ i p v, v ∈ stage16.complex 38 π i p →
      stage16.diff 38 (stage16.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage16.diff 38) (stage16.complex 38 π) (stage17.diff 38)
      (stage17.complex 38 π) ι :=
  Step.exists_isSplit (X := step16) hπ hT stageOK_stage17
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 261 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 163 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 202 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step16Keep) (by decide +kernel)
    chainOK_step16 pivotOK_step16 hdd

end KnightMoveScan

end Knot
