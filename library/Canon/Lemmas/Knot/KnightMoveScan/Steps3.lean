/-
Checks of step 13 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data1
import Canon.Lemmas.Knot.KnightMoveScan.Data2
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of step 13 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 13 hold. -/
theorem chainOK_step13 :
    (List.range stage14.size).all (step13.chainOK stage13 stage14 step13Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 35 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 34 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 13 hold. -/
theorem pivotOK_step13 :
    (List.range step13.numPivots).all (step13.pivotOK stage13 step13Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 101 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The stage with 14 crossings scanned passes its check. -/
theorem stageOK_stage14 : stageOK 76 38 stage14 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 179 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 13 splits.** -/
theorem exists_isSplit_step13 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage13 = true)
    (hdd : ∀ i p v, v ∈ stage13.complex 38 π i p →
      stage13.diff 38 (stage13.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage13.diff 38) (stage13.complex 38 π) (stage14.diff 38)
      (stage14.complex 38 π) ι :=
  Step.exists_isSplit (X := step13) hπ hT stageOK_stage14
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (all_range_of_range' <|
      all_range'_split 217 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step13Keep) (by decide +kernel)
    chainOK_step13 pivotOK_step13 hdd

end KnightMoveScan

end Knot
