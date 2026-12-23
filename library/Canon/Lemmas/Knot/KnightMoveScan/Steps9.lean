/-
Checks of step 19 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data4
import Canon.Lemmas.Knot.KnightMoveScan.Data5
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of step 19 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 19 hold. -/
theorem chainOK_step19 :
    (List.range stage20.size).all (step19.chainOK stage19 stage20 step19Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 35 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 35 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 38 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 25 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 20 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 25 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 19 hold. -/
theorem pivotOK_step19 :
    (List.range step19.numPivots).all (step19.pivotOK stage19 step19Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 99 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 77 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The stage with 20 crossings scanned passes its check. -/
theorem stageOK_stage20 : stageOK 76 38 stage20 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 150 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 156 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 19 splits.** -/
theorem exists_isSplit_step19 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage19 = true)
    (hdd : ∀ i p v, v ∈ stage19.complex 38 π i p →
      stage19.diff 38 (stage19.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage19.diff 38) (stage19.complex 38 π) (stage20.diff 38)
      (stage20.complex 38 π) ι :=
  Step.exists_isSplit (X := step19) hπ hT stageOK_stage20
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 256 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 165 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 196 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 181 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step19Keep) (by decide +kernel)
    chainOK_step19 pivotOK_step19 hdd

end KnightMoveScan

end Knot
