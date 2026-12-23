/-
Checks of steps 11 to 12 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data1
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of steps 11 to 12 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 11 hold. -/
theorem chainOK_step11 :
    (List.range stage12.size).all (step11.chainOK stage11 stage12 step11Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 36 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 40 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 11 hold. -/
theorem pivotOK_step11 :
    (List.range step11.numPivots).all (step11.pivotOK stage11 step11Keep) = true :=
  (by decide +kernel)

/-- The stage with 12 crossings scanned passes its check. -/
theorem stageOK_stage12 : stageOK 76 38 stage12 = true :=
  stageOK_intro (by decide +kernel) (by decide +kernel)

/-- **Step 11 splits.** -/
theorem exists_isSplit_step11 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage11 = true)
    (hdd : ∀ i p v, v ∈ stage11.complex 38 π i p →
      stage11.diff 38 (stage11.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage11.diff 38) (stage11.complex 38 π) (stage12.diff 38)
      (stage12.complex 38 π) ι :=
  Step.exists_isSplit (X := step11) hπ hT stageOK_stage12
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step11Keep) (by decide +kernel)
    chainOK_step11 pivotOK_step11 hdd

/-- The equations of the new generators of step 12 hold. -/
theorem chainOK_step12 :
    (List.range stage13.size).all (step12.chainOK stage12 stage13 step12Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 38 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 36 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 37 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 44 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 12 hold. -/
theorem pivotOK_step12 :
    (List.range step12.numPivots).all (step12.pivotOK stage12 step12Keep) = true :=
  (by decide +kernel)

/-- The stage with 13 crossings scanned passes its check. -/
theorem stageOK_stage13 : stageOK 76 38 stage13 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 188 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 12 splits.** -/
theorem exists_isSplit_step12 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage12 = true)
    (hdd : ∀ i p v, v ∈ stage12.complex 38 π i p →
      stage12.diff 38 (stage12.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage12.diff 38) (stage12.complex 38 π) (stage13.diff 38)
      (stage13.complex 38 π) ι :=
  Step.exists_isSplit (X := step12) hπ hT stageOK_stage13
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step12Keep) (by decide +kernel)
    chainOK_step12 pivotOK_step12 hdd

end KnightMoveScan

end Knot
