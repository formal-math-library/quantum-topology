/-
Checks of step 14 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data2
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of step 14 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 14 hold. -/
theorem chainOK_step14 :
    (List.range stage15.size).all (step14.chainOK stage14 stage15 step14Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 35 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 37 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 34 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 14 hold. -/
theorem pivotOK_step14 :
    (List.range step14.numPivots).all (step14.pivotOK stage14 step14Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 102 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The stage with 15 crossings scanned passes its check. -/
theorem stageOK_stage15 : stageOK 76 38 stage15 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 173 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 14 splits.** -/
theorem exists_isSplit_step14 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage14 = true)
    (hdd : ∀ i p v, v ∈ stage14.complex 38 π i p →
      stage14.diff 38 (stage14.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage14.diff 38) (stage14.complex 38 π) (stage15.diff 38)
      (stage15.complex 38 π) ι :=
  Step.exists_isSplit (X := step14) hπ hT stageOK_stage15
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (Step.linksOK_intro (by decide +kernel) (all_range_of_range' <|
      all_range'_split 213 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep := step14Keep) (by decide +kernel)
    chainOK_step14 pivotOK_step14 hdd

end KnightMoveScan

end Knot
