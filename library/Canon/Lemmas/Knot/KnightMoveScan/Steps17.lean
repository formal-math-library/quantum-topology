/-
Checks of steps 31 to 32 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data18
import Canon.Lemmas.Knot.KnightMoveScan.Data19
import Canon.Lemmas.Knot.KnightMoveScan.Data20
import Canon.Lemmas.Knot.KnightMoveScan.Equations31
import Canon.Lemmas.Knot.KnightMoveScan.Equations32
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of steps 31 to 32 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The stage with 32 crossings scanned passes its check. -/
theorem stageOK_stage32 : stageOK 76 38 stage32 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 131 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 111 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 103 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 31 splits.** -/
theorem exists_isSplit_step31 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage31 = true)
    (hdd : ∀ i p v, v ∈ stage31.complex 38 π i p →
      stage31.diff 38 (stage31.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage31.diff 38) (stage31.complex 38 π) (stage32.diff 38)
      (stage32.complex 38 π) ι :=
  Step.exists_isSplit (X := step31) hπ hT stageOK_stage32
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 142 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 136 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 183 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 162 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 158 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step31Keep) (by decide +kernel)
    chainOK_step31 pivotOK_step31 hdd

/-- The stage with 33 crossings scanned passes its check. -/
theorem stageOK_stage33 : stageOK 76 38 stage33 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 124 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 69 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 106 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 101 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 32 splits.** -/
theorem exists_isSplit_step32 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage32 = true)
    (hdd : ∀ i p v, v ∈ stage32.complex 38 π i p →
      stage32.diff 38 (stage32.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage32.diff 38) (stage32.complex 38 π) (stage33.diff 38)
      (stage33.complex 38 π) ι :=
  Step.exists_isSplit (X := step32) hπ hT stageOK_stage33
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 136 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 97 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 108 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 118 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 196 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 151 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 137 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 133 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step32Keep) (by decide +kernel)
    chainOK_step32 pivotOK_step32 hdd

end KnightMoveScan

end Knot
