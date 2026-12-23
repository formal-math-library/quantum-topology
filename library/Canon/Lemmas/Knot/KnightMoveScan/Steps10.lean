/-
Checks of steps 20 to 21 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data5
import Canon.Lemmas.Knot.KnightMoveScan.Data6
import Canon.Lemmas.Knot.KnightMoveScan.Equations20
import Canon.Lemmas.Knot.KnightMoveScan.Equations21
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of steps 20 to 21 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The stage with 21 crossings scanned passes its check. -/
theorem stageOK_stage21 : stageOK 76 38 stage21 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 142 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 155 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 122 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 20 splits.** -/
theorem exists_isSplit_step20 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage20 = true)
    (hdd : ∀ i p v, v ∈ stage20.complex 38 π i p →
      stage20.diff 38 (stage20.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage20.diff 38) (stage20.complex 38 π) (stage21.diff 38)
      (stage21.complex 38 π) ι :=
  Step.exists_isSplit (X := step20) hπ hT stageOK_stage21
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 253 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 163 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 191 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 184 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step20Keep) (by decide +kernel)
    chainOK_step20 pivotOK_step20 hdd

/-- The stage with 22 crossings scanned passes its check. -/
theorem stageOK_stage22 : stageOK 76 38 stage22 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 141 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 146 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 124 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 21 splits.** -/
theorem exists_isSplit_step21 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage21 = true)
    (hdd : ∀ i p v, v ∈ stage21.complex 38 π i p →
      stage21.diff 38 (stage21.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage21.diff 38) (stage21.complex 38 π) (stage22.diff 38)
      (stage22.complex 38 π) ι :=
  Step.exists_isSplit (X := step21) hπ hT stageOK_stage22
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 209 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 207 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 180 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 128 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 189 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 179 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step21Keep) (by decide +kernel)
    chainOK_step21 pivotOK_step21 hdd

end KnightMoveScan

end Knot
