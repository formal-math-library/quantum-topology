/-
Checks of step 24 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data8
import Canon.Lemmas.Knot.KnightMoveScan.Data9
import Canon.Lemmas.Knot.KnightMoveScan.Data10
import Canon.Lemmas.Knot.KnightMoveScan.Equations24
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of step 24 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The stage with 25 crossings scanned passes its check. -/
theorem stageOK_stage25 : stageOK 76 38 stage25 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 117 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 118 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 121 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 137 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 103 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 121 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 95 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 121 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 24 splits.** -/
theorem exists_isSplit_step24 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage24 = true)
    (hdd : ∀ i p v, v ∈ stage24.complex 38 π i p →
      stage24.diff 38 (stage24.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage24.diff 38) (stage24.complex 38 π) (stage25.diff 38)
      (stage25.complex 38 π) ι :=
  Step.exists_isSplit (X := step24) hπ hT stageOK_stage25
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 250 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 259 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 257 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 210 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 154 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 178 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 170 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 161 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 137 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step24Keep) (by decide +kernel)
    chainOK_step24 pivotOK_step24 hdd

end KnightMoveScan

end Knot
