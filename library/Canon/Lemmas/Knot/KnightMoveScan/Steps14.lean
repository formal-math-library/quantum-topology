/-
Checks of step 26 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data12
import Canon.Lemmas.Knot.KnightMoveScan.Data13
import Canon.Lemmas.Knot.KnightMoveScan.Data14
import Canon.Lemmas.Knot.KnightMoveScan.Equations26
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of step 26 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The stage with 27 crossings scanned passes its check. -/
theorem stageOK_stage27 : stageOK 76 38 stage27 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 112 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 105 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 104 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 140 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 90 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 103 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 84 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 95 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 26 splits.** -/
theorem exists_isSplit_step26 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage26 = true)
    (hdd : ∀ i p v, v ∈ stage26.complex 38 π i p →
      stage26.diff 38 (stage26.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage26.diff 38) (stage26.complex 38 π) (stage27.diff 38)
      (stage27.complex 38 π) ι :=
  Step.exists_isSplit (X := step26) hπ hT stageOK_stage27
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 181 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 171 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 176 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 140 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 357 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 189 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 146 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 146 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 162 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 167 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 142 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 126 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 400 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step26Keep) (by decide +kernel)
    chainOK_step26 pivotOK_step26 hdd

end KnightMoveScan

end Knot
