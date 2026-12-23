/-
Checks of steps 0 to 10 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Khovanov.ColourScan.Initial
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data1
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of steps 0 to 10 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 0 hold. -/
theorem chainOK_step0 :
    (List.range stage1.size).all (step0.chainOK initialStage stage1 step0Keep) = true :=
  (by decide +kernel)

/-- The boundaries of the pivots of step 0 hold. -/
theorem pivotOK_step0 :
    (List.range step0.numPivots).all (step0.pivotOK initialStage step0Keep) = true :=
  (by decide +kernel)

/-- The stage with 1 crossings scanned passes its check. -/
theorem stageOK_stage1 : stageOK 76 38 stage1 = true :=
  stageOK_intro (by decide +kernel) (by decide +kernel)

/-- **Step 0 splits.** -/
theorem exists_isSplit_step0 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 initialStage = true)
    (hdd : ∀ i p v, v ∈ initialStage.complex 38 π i p →
      initialStage.diff 38 (initialStage.diff 38 v) = 0) :
    ∃ ι, IsSplit (initialStage.diff 38) (initialStage.complex 38 π) (stage1.diff 38)
      (stage1.complex 38 π) ι :=
  Step.exists_isSplit (X := step0) hπ hT stageOK_stage1
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step0Keep) (by decide +kernel)
    chainOK_step0 pivotOK_step0 hdd

/-- The equations of the new generators of step 1 hold. -/
theorem chainOK_step1 :
    (List.range stage2.size).all (step1.chainOK stage1 stage2 step1Keep) = true :=
  (by decide +kernel)

/-- The boundaries of the pivots of step 1 hold. -/
theorem pivotOK_step1 :
    (List.range step1.numPivots).all (step1.pivotOK stage1 step1Keep) = true :=
  (by decide +kernel)

/-- The stage with 2 crossings scanned passes its check. -/
theorem stageOK_stage2 : stageOK 76 38 stage2 = true :=
  stageOK_intro (by decide +kernel) (by decide +kernel)

/-- **Step 1 splits.** -/
theorem exists_isSplit_step1 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage1 = true)
    (hdd : ∀ i p v, v ∈ stage1.complex 38 π i p →
      stage1.diff 38 (stage1.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage1.diff 38) (stage1.complex 38 π) (stage2.diff 38)
      (stage2.complex 38 π) ι :=
  Step.exists_isSplit (X := step1) hπ hT stageOK_stage2
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step1Keep) (by decide +kernel)
    chainOK_step1 pivotOK_step1 hdd

/-- The equations of the new generators of step 2 hold. -/
theorem chainOK_step2 :
    (List.range stage3.size).all (step2.chainOK stage2 stage3 step2Keep) = true :=
  (by decide +kernel)

/-- The boundaries of the pivots of step 2 hold. -/
theorem pivotOK_step2 :
    (List.range step2.numPivots).all (step2.pivotOK stage2 step2Keep) = true :=
  (by decide +kernel)

/-- The stage with 3 crossings scanned passes its check. -/
theorem stageOK_stage3 : stageOK 76 38 stage3 = true :=
  stageOK_intro (by decide +kernel) (by decide +kernel)

/-- **Step 2 splits.** -/
theorem exists_isSplit_step2 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage2 = true)
    (hdd : ∀ i p v, v ∈ stage2.complex 38 π i p →
      stage2.diff 38 (stage2.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage2.diff 38) (stage2.complex 38 π) (stage3.diff 38)
      (stage3.complex 38 π) ι :=
  Step.exists_isSplit (X := step2) hπ hT stageOK_stage3
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step2Keep) (by decide +kernel)
    chainOK_step2 pivotOK_step2 hdd

/-- The equations of the new generators of step 3 hold. -/
theorem chainOK_step3 :
    (List.range stage4.size).all (step3.chainOK stage3 stage4 step3Keep) = true :=
  (by decide +kernel)

/-- The boundaries of the pivots of step 3 hold. -/
theorem pivotOK_step3 :
    (List.range step3.numPivots).all (step3.pivotOK stage3 step3Keep) = true :=
  (by decide +kernel)

/-- The stage with 4 crossings scanned passes its check. -/
theorem stageOK_stage4 : stageOK 76 38 stage4 = true :=
  stageOK_intro (by decide +kernel) (by decide +kernel)

/-- **Step 3 splits.** -/
theorem exists_isSplit_step3 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage3 = true)
    (hdd : ∀ i p v, v ∈ stage3.complex 38 π i p →
      stage3.diff 38 (stage3.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage3.diff 38) (stage3.complex 38 π) (stage4.diff 38)
      (stage4.complex 38 π) ι :=
  Step.exists_isSplit (X := step3) hπ hT stageOK_stage4
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step3Keep) (by decide +kernel)
    chainOK_step3 pivotOK_step3 hdd

/-- The equations of the new generators of step 4 hold. -/
theorem chainOK_step4 :
    (List.range stage5.size).all (step4.chainOK stage4 stage5 step4Keep) = true :=
  (by decide +kernel)

/-- The boundaries of the pivots of step 4 hold. -/
theorem pivotOK_step4 :
    (List.range step4.numPivots).all (step4.pivotOK stage4 step4Keep) = true :=
  (by decide +kernel)

/-- The stage with 5 crossings scanned passes its check. -/
theorem stageOK_stage5 : stageOK 76 38 stage5 = true :=
  stageOK_intro (by decide +kernel) (by decide +kernel)

/-- **Step 4 splits.** -/
theorem exists_isSplit_step4 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage4 = true)
    (hdd : ∀ i p v, v ∈ stage4.complex 38 π i p →
      stage4.diff 38 (stage4.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage4.diff 38) (stage4.complex 38 π) (stage5.diff 38)
      (stage5.complex 38 π) ι :=
  Step.exists_isSplit (X := step4) hπ hT stageOK_stage5
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step4Keep) (by decide +kernel)
    chainOK_step4 pivotOK_step4 hdd

/-- The equations of the new generators of step 5 hold. -/
theorem chainOK_step5 :
    (List.range stage6.size).all (step5.chainOK stage5 stage6 step5Keep) = true :=
  (by decide +kernel)

/-- The boundaries of the pivots of step 5 hold. -/
theorem pivotOK_step5 :
    (List.range step5.numPivots).all (step5.pivotOK stage5 step5Keep) = true :=
  (by decide +kernel)

/-- The stage with 6 crossings scanned passes its check. -/
theorem stageOK_stage6 : stageOK 76 38 stage6 = true :=
  stageOK_intro (by decide +kernel) (by decide +kernel)

/-- **Step 5 splits.** -/
theorem exists_isSplit_step5 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage5 = true)
    (hdd : ∀ i p v, v ∈ stage5.complex 38 π i p →
      stage5.diff 38 (stage5.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage5.diff 38) (stage5.complex 38 π) (stage6.diff 38)
      (stage6.complex 38 π) ι :=
  Step.exists_isSplit (X := step5) hπ hT stageOK_stage6
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step5Keep) (by decide +kernel)
    chainOK_step5 pivotOK_step5 hdd

/-- The equations of the new generators of step 6 hold. -/
theorem chainOK_step6 :
    (List.range stage7.size).all (step6.chainOK stage6 stage7 step6Keep) = true :=
  (by decide +kernel)

/-- The boundaries of the pivots of step 6 hold. -/
theorem pivotOK_step6 :
    (List.range step6.numPivots).all (step6.pivotOK stage6 step6Keep) = true :=
  (by decide +kernel)

/-- The stage with 7 crossings scanned passes its check. -/
theorem stageOK_stage7 : stageOK 76 38 stage7 = true :=
  stageOK_intro (by decide +kernel) (by decide +kernel)

/-- **Step 6 splits.** -/
theorem exists_isSplit_step6 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage6 = true)
    (hdd : ∀ i p v, v ∈ stage6.complex 38 π i p →
      stage6.diff 38 (stage6.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage6.diff 38) (stage6.complex 38 π) (stage7.diff 38)
      (stage7.complex 38 π) ι :=
  Step.exists_isSplit (X := step6) hπ hT stageOK_stage7
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step6Keep) (by decide +kernel)
    chainOK_step6 pivotOK_step6 hdd

/-- The equations of the new generators of step 7 hold. -/
theorem chainOK_step7 :
    (List.range stage8.size).all (step7.chainOK stage7 stage8 step7Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 44 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 7 hold. -/
theorem pivotOK_step7 :
    (List.range step7.numPivots).all (step7.pivotOK stage7 step7Keep) = true :=
  (by decide +kernel)

/-- The stage with 8 crossings scanned passes its check. -/
theorem stageOK_stage8 : stageOK 76 38 stage8 = true :=
  stageOK_intro (by decide +kernel) (by decide +kernel)

/-- **Step 7 splits.** -/
theorem exists_isSplit_step7 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage7 = true)
    (hdd : ∀ i p v, v ∈ stage7.complex 38 π i p →
      stage7.diff 38 (stage7.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage7.diff 38) (stage7.complex 38 π) (stage8.diff 38)
      (stage8.complex 38 π) ι :=
  Step.exists_isSplit (X := step7) hπ hT stageOK_stage8
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step7Keep) (by decide +kernel)
    chainOK_step7 pivotOK_step7 hdd

/-- The equations of the new generators of step 8 hold. -/
theorem chainOK_step8 :
    (List.range stage9.size).all (step8.chainOK stage8 stage9 step8Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 42 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 8 hold. -/
theorem pivotOK_step8 :
    (List.range step8.numPivots).all (step8.pivotOK stage8 step8Keep) = true :=
  (by decide +kernel)

/-- The stage with 9 crossings scanned passes its check. -/
theorem stageOK_stage9 : stageOK 76 38 stage9 = true :=
  stageOK_intro (by decide +kernel) (by decide +kernel)

/-- **Step 8 splits.** -/
theorem exists_isSplit_step8 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage8 = true)
    (hdd : ∀ i p v, v ∈ stage8.complex 38 π i p →
      stage8.diff 38 (stage8.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage8.diff 38) (stage8.complex 38 π) (stage9.diff 38)
      (stage9.complex 38 π) ι :=
  Step.exists_isSplit (X := step8) hπ hT stageOK_stage9
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step8Keep) (by decide +kernel)
    chainOK_step8 pivotOK_step8 hdd

/-- The equations of the new generators of step 9 hold. -/
theorem chainOK_step9 :
    (List.range stage10.size).all (step9.chainOK stage9 stage10 step9Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 41 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 9 hold. -/
theorem pivotOK_step9 :
    (List.range step9.numPivots).all (step9.pivotOK stage9 step9Keep) = true :=
  (by decide +kernel)

/-- The stage with 10 crossings scanned passes its check. -/
theorem stageOK_stage10 : stageOK 76 38 stage10 = true :=
  stageOK_intro (by decide +kernel) (by decide +kernel)

/-- **Step 9 splits.** -/
theorem exists_isSplit_step9 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage9 = true)
    (hdd : ∀ i p v, v ∈ stage9.complex 38 π i p →
      stage9.diff 38 (stage9.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage9.diff 38) (stage9.complex 38 π) (stage10.diff 38)
      (stage10.complex 38 π) ι :=
  Step.exists_isSplit (X := step9) hπ hT stageOK_stage10
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step9Keep) (by decide +kernel)
    chainOK_step9 pivotOK_step9 hdd

/-- The equations of the new generators of step 10 hold. -/
theorem chainOK_step10 :
    (List.range stage11.size).all (step10.chainOK stage10 stage11 step10Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 43 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 47 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 10 hold. -/
theorem pivotOK_step10 :
    (List.range step10.numPivots).all (step10.pivotOK stage10 step10Keep) = true :=
  (by decide +kernel)

/-- The stage with 11 crossings scanned passes its check. -/
theorem stageOK_stage11 : stageOK 76 38 stage11 = true :=
  stageOK_intro (by decide +kernel) (by decide +kernel)

/-- **Step 10 splits.** -/
theorem exists_isSplit_step10 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage10 = true)
    (hdd : ∀ i p v, v ∈ stage10.complex 38 π i p →
      stage10.diff 38 (stage10.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage10.diff 38) (stage10.complex 38 π) (stage11.diff 38)
      (stage11.complex 38 π) ι :=
  Step.exists_isSplit (X := step10) hπ hT stageOK_stage11
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step10Keep) (by decide +kernel)
    chainOK_step10 pivotOK_step10 hdd

end KnightMoveScan

end Knot
