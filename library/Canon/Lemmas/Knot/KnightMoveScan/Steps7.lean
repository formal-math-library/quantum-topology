/-
Checks of step 17 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data3
import Canon.Lemmas.Knot.KnightMoveScan.Data4
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of step 17 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 17 hold. -/
theorem chainOK_step17 :
    (List.range stage18.size).all (step17.chainOK stage17 stage18 step17Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 37 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 37 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 17 hold. -/
theorem pivotOK_step17 :
    (List.range step17.numPivots).all (step17.pivotOK stage17 step17Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 104 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 78 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The stage with 18 crossings scanned passes its check. -/
theorem stageOK_stage18 : stageOK 76 38 stage18 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 164 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 145 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 17 splits.** -/
theorem exists_isSplit_step17 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage17 = true)
    (hdd : ∀ i p v, v ∈ stage17.complex 38 π i p →
      stage17.diff 38 (stage17.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage17.diff 38) (stage17.complex 38 π) (stage18.diff 38)
      (stage18.complex 38 π) ι :=
  Step.exists_isSplit (X := step17) hπ hT stageOK_stage18
    (Step.shapeOK_intro (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 213 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 167 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 201 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step17Keep) (by decide +kernel)
    chainOK_step17 pivotOK_step17 hdd

end KnightMoveScan

end Knot
