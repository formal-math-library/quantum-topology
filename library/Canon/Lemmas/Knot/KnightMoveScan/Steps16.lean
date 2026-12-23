/-
Checks of steps 29 to 30 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data16
import Canon.Lemmas.Knot.KnightMoveScan.Data17
import Canon.Lemmas.Knot.KnightMoveScan.Data18
import Canon.Lemmas.Knot.KnightMoveScan.Equations29
import Canon.Lemmas.Knot.KnightMoveScan.Equations30
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of steps 29 to 30 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The stage with 30 crossings scanned passes its check. -/
theorem stageOK_stage30 : stageOK 76 38 stage30 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 137 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 103 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 99 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 29 splits.** -/
theorem exists_isSplit_step29 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage29 = true)
    (hdd : ∀ i p v, v ∈ stage29.complex 38 π i p →
      stage29.diff 38 (stage29.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage29.diff 38) (stage29.complex 38 π) (stage30.diff 38)
      (stage30.complex 38 π) ι :=
  Step.exists_isSplit (X := step29) hπ hT stageOK_stage30
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 149 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 122 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 106 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 183 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 163 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 151 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step29Keep) (by decide +kernel)
    chainOK_step29 pivotOK_step29 hdd

/-- The stage with 31 crossings scanned passes its check. -/
theorem stageOK_stage31 : stageOK 76 38 stage31 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 129 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 109 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 98 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 30 splits.** -/
theorem exists_isSplit_step30 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage30 = true)
    (hdd : ∀ i p v, v ∈ stage30.complex 38 π i p →
      stage30.diff 38 (stage30.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage30.diff 38) (stage30.complex 38 π) (stage31.diff 38)
      (stage31.complex 38 π) ι :=
  Step.exists_isSplit (X := step30) hπ hT stageOK_stage31
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 131 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 109 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 99 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 282 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 196 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 159 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 156 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step30Keep) (by decide +kernel)
    chainOK_step30 pivotOK_step30 hdd

end KnightMoveScan

end Knot
