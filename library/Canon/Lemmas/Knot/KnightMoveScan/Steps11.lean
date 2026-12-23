/-
Checks of steps 22 to 23 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveDiagram
import Canon.Lemmas.Knot.KnightMoveScan.Data6
import Canon.Lemmas.Knot.KnightMoveScan.Data7
import Canon.Lemmas.Knot.KnightMoveScan.Data8
import Canon.Lemmas.Knot.KnightMoveScan.Equations22
import Canon.Lemmas.Knot.KnightMoveScan.Equations23
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Checks of steps 22 to 23 of the scan of the diagram with 38 crossings

Each step is checked by computation, so it splits the stage before it onto the stage after it.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The stage with 23 crossings scanned passes its check. -/
theorem stageOK_stage23 : stageOK 76 38 stage23 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 132 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 150 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 122 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 120 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 22 splits.** -/
theorem exists_isSplit_step22 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage22 = true)
    (hdd : ∀ i p v, v ∈ stage22.complex 38 π i p →
      stage22.diff 38 (stage22.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage22.diff 38) (stage22.complex 38 π) (stage23.diff 38)
      (stage23.complex 38 π) ι :=
  Step.exists_isSplit (X := step22) hπ hT stageOK_stage23
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 236 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 223 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 170 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 181 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 180 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 167 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step22Keep) (by decide +kernel)
    chainOK_step22 pivotOK_step22 hdd

/-- The stage with 24 crossings scanned passes its check. -/
theorem stageOK_stage24 : stageOK 76 38 stage24 = true :=
  stageOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 131 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 139 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 118 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 118 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- **Step 23 splits.** -/
theorem exists_isSplit_step23 {π : (ℕ → Bool) → Equiv.Perm (Fin 76)}
    (hπ : IsSetting 38 knightMoveTable π) (hT : stageOK 76 38 stage23 = true)
    (hdd : ∀ i p v, v ∈ stage23.complex 38 π i p →
      stage23.diff 38 (stage23.diff 38 v) = 0) :
    ∃ ι, IsSplit (stage23.diff 38) (stage23.complex 38 π) (stage24.diff 38)
      (stage24.complex 38 π) ι :=
  Step.exists_isSplit (X := step23) hπ hT stageOK_stage24
    (Step.shapeOK_intro (by decide +kernel) (all_range_of_range' <|
    all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel) (all_range_of_range' <|
    all_range'_split 900 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel))
    (all_range_of_range' <|
    all_range'_split 258 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 246 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (by decide +kernel)
    (all_range_of_range' <|
    all_range'_split 176 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)
    (Step.linksOK_intro (all_range_of_range' <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 500 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 177 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 176 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 159 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (by decide +kernel))
    (Step.rolesOK_intro (all_range_of_range' <|
      all_range'_split 700 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      all_range'_split 300 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel) (all_range_of_range' <|
      all_range'_split 160 (by decide +kernel) (by decide +kernel) <|
      by decide +kernel))
    (keep := step23Keep) (by decide +kernel)
    chainOK_step23 pivotOK_step23 hdd

end KnightMoveScan

end Knot
