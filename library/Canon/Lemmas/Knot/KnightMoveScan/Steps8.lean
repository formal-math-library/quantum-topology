/-
Checks of step 18 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data4
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of step 18 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 18 hold. -/
theorem chainOK_step18 :
    (List.range stage19.size).all (step18.chainOK stage18 stage19 step18Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 30 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 35 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 34 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 37 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 18 hold. -/
theorem pivotOK_step18 :
    (List.range step18.numPivots).all (step18.pivotOK stage18 step18Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 102 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 81 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The stage with 19 crossings scanned passes its check. -/
theorem stageOK_stage19 : stageOK 76 38 stage19 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 161 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 152 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 18 splits.** -/
theorem exists_isSplit_step18 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage18 = true)
    (hdd : ∀ i p v, v ∈ stage18.complex 38 π i p →
      stage18.diff 38 (stage18.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage18.diff 38) (stage18.complex 38 π) (stage19.diff 38)
      (stage19.complex 38 π) ι :=
  Step.exists_isSplit (X := step18) hπ hT stageOK_stage19
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 243 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 168 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 206 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step18Keep) (by decide +kernel)
    chainOK_step18 pivotOK_step18 hdd

end KnightMoveScan

end Knot
