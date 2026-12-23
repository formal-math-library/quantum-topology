/-
Checks of steps 27 to 28 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data14
import Canon.Lemmas.Knot.KnightMoveScan.Data15
import Canon.Lemmas.Knot.KnightMoveScan.Data16
import Canon.Lemmas.Knot.KnightMoveScan.Equations27
import Canon.Lemmas.Knot.KnightMoveScan.Equations28
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of steps 27 to 28 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The stage with 28 crossings scanned passes its check. -/
theorem stageOK_stage28 : stageOK 76 38 stage28 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 132 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 109 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 98 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 84 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 27 splits.** -/
theorem exists_isSplit_step27 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage27 = true)
    (hdd : ∀ i p v, v ∈ stage27.complex 38 π i p →
      stage27.diff 38 (stage27.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage27.diff 38) (stage27.complex 38 π) (stage28.diff 38)
      (stage28.complex 38 π) ι :=
  Step.exists_isSplit (X := step27) hπ hT stageOK_stage28
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 69 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 57 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 57 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 43 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 37 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 48 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 396 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 279 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 131 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 68 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 204 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 184 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 169 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 135 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 95 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 65 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 173 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 147 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 400 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 400 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step27Keep) (by decide +kernel)
    chainOK_step27 pivotOK_step27 hdd

/-- The stage with 29 crossings scanned passes its check. -/
theorem stageOK_stage29 : stageOK 76 38 stage29 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 140 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 101 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 92 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 28 splits.** -/
theorem exists_isSplit_step28 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage28 = true)
    (hdd : ∀ i p v, v ∈ stage28.complex 38 π i p →
      stage28.diff 38 (stage28.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage28.diff 38) (stage28.complex 38 π) (stage29.diff 38)
      (stage29.complex 38 π) ι :=
  Step.exists_isSplit (X := step28) hπ hT stageOK_stage29
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 150 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 97 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 113 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 302 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 192 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 168 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 145 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step28Keep) (by decide +kernel)
    chainOK_step28 pivotOK_step28 hdd

end KnightMoveScan

end Knot
