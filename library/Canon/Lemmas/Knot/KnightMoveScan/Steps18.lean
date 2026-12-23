/-
Checks of steps 33 to 34 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data20
import Canon.Lemmas.Knot.KnightMoveScan.Data21
import Canon.Lemmas.Knot.KnightMoveScan.Data22
import Canon.Lemmas.Knot.KnightMoveScan.Equations33
import Canon.Lemmas.Knot.KnightMoveScan.Equations34
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of steps 33 to 34 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The stage with 34 crossings scanned passes its check. -/
theorem stageOK_stage34 : stageOK 76 38 stage34 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 112 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 119 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 116 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 33 splits.** -/
theorem exists_isSplit_step33 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage33 = true)
    (hdd : ∀ i p v, v ∈ stage33.complex 38 π i p →
      stage33.diff 38 (stage33.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage33.diff 38) (stage33.complex 38 π) (stage34.diff 38)
      (stage34.complex 38 π) ι :=
  Step.exists_isSplit (X := step33) hπ hT stageOK_stage34
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 78 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 43 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 72 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 51 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 60 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 354 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 142 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 223 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 191 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 155 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 158 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 400 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step33Keep) (by decide +kernel)
    chainOK_step33 pivotOK_step33 hdd

/-- The stage with 35 crossings scanned passes its check. -/
theorem stageOK_stage35 : stageOK 76 38 stage35 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 117 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 126 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 116 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 34 splits.** -/
theorem exists_isSplit_step34 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage34 = true)
    (hdd : ∀ i p v, v ∈ stage34.complex 38 π i p →
      stage34.diff 38 (stage34.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage34.diff 38) (stage34.complex 38 π) (stage35.diff 38)
      (stage35.complex 38 π) ι :=
  Step.exists_isSplit (X := step34) hπ hT stageOK_stage35
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 118 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 113 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 93 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 262 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 188 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 167 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step34Keep) (by decide +kernel)
    chainOK_step34 pivotOK_step34 hdd

end KnightMoveScan

end Knot
