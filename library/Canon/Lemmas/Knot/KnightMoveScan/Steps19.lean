/-
Checks of step 35 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data22
import Canon.Lemmas.Knot.KnightMoveScan.Data23
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of step 35 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 35 hold. -/
theorem chainOK_step35 :
    (List.range stage36.size).all (step35.chainOK stage35 stage36 step35Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 35 hold. -/
theorem pivotOK_step35 :
    (List.range step35.numPivots).all (step35.pivotOK stage35 step35Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 42 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 41 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 37 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 34 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 18 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 19 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The stage with 36 crossings scanned passes its check. -/
theorem stageOK_stage36 : stageOK 76 38 stage36 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 193 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 35 splits.** -/
theorem exists_isSplit_step35 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage35 = true)
    (hdd : ∀ i p v, v ∈ stage35.complex 38 π i p →
      stage35.diff 38 (stage35.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage35.diff 38) (stage35.complex 38 π) (stage36.diff 38)
      (stage36.complex 38 π) ι :=
  Step.exists_isSplit (X := step35) hπ hT stageOK_stage36
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 54 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 45 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 51 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 59 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 275 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 105 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 206 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 161 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel) (all_range_of_range' <|
      all_range'_split 400 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step35Keep) (by decide +kernel)
    chainOK_step35 pivotOK_step35 hdd

end KnightMoveScan

end Knot
