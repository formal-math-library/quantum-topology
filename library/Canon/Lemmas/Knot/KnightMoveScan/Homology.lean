/-
Khovanov homology and Lee's second differential of the diagram with 38 crossings.
-/
import Canon.Lemmas.Knot.KnightMoveScan.Certificate

/-!
# What the scan says about the diagram of the counterexample

With 20 positive and 18 negative crossings the bidegree `(h, p)` of the diagram is the height
`h + 18` and the degree `p + 16` of the scan.

* `Knot.subsingleton_homology_knightMoveDiagram`: no homology in `(0, -3)` and in `(2, 5)`.
* `Knot.nontrivial_homology_knightMoveDiagram`: homology in `(1, 1)`.
* `Knot.leePageDifferential_knightMoveDiagram_ne_zero`: the second Lee differential from `(1, 1)`.
-/

namespace Knot

open KhovanovB KhovanovB.ColourScan

/-- **No homology in the bidegrees `(0, -3)` and `(2, 5)`.** -/
theorem subsingleton_homology_knightMoveDiagram (o : knightMoveDiagram.Orientation) :
    Subsingleton (KhovanovB.homology ℚ knightMoveDiagram o 0 (-3)) ∧
      Subsingleton (KhovanovB.homology ℚ knightMoveDiagram o 2 5) := by
  obtain ⟨hpos, hneg⟩ := card_sign_knightMoveDiagram o
  obtain ⟨ι, hι⟩ := exists_isSplit_knightMoveLastStage
  obtain ⟨h0, h2⟩ := noGenAt_knightMoveLastStage
  constructor
  · refine subsingleton_homology_of_isSplit (h' := 18) (p' := 13) rfl
      (fun c => (knightMovePoints_a_b c).1) (fun c => (knightMovePoints_a_b c).2) hι
      isFiltered_knightMoveLastStage (by omega) (by omega) ?_
    exact Stage.complex_le_of_noGenAt isSetting_knightMoveTable lastOK_knightMoveLastStage h0
  · refine subsingleton_homology_of_isSplit (h' := 20) (p' := 21) rfl
      (fun c => (knightMovePoints_a_b c).1) (fun c => (knightMovePoints_a_b c).2) hι
      isFiltered_knightMoveLastStage (by omega) (by omega) ?_
    exact Stage.complex_le_of_noGenAt isSetting_knightMoveTable lastOK_knightMoveLastStage h2

/-- **Homology in the bidegree `(1, 1)`.** -/
theorem nontrivial_homology_knightMoveDiagram (o : knightMoveDiagram.Orientation) :
    Nontrivial (KhovanovB.homology ℚ knightMoveDiagram o 1 1) := by
  obtain ⟨hpos, hneg⟩ := card_sign_knightMoveDiagram o
  obtain ⟨ι, hι⟩ := exists_isSplit_knightMoveLastStage
  obtain ⟨g, hg⟩ := classAt_knightMoveLastStage
  refine nontrivial_homology_of_isSplit (h' := 19) (p' := 17) rfl
    (fun c => (knightMovePoints_a_b c).1) (fun c => (knightMovePoints_a_b c).2) hι
    isFiltered_knightMoveLastStage (by omega) (by omega) ?_
  exact Stage.exists_class_of_classAt isSetting_knightMoveTable lastOK_knightMoveLastStage hg

/-- **Lee's second differential from the bidegree `(1, 1)` is not zero.** -/
theorem leePageDifferential_knightMoveDiagram_ne_zero (o : knightMoveDiagram.Orientation) :
    leePageDifferential knightMoveDiagram o 2 1 1 ≠ 0 := by
  obtain ⟨hpos, hneg⟩ := card_sign_knightMoveDiagram o
  obtain ⟨ι, hι⟩ := exists_isSplit_knightMoveLastStage
  obtain ⟨φ, g, hg⟩ := shiftAt_knightMoveLastStage
  refine leePageDifferential_two_ne_zero_of_isSplit (h' := 19) (p' := 17) rfl
    (fun c => (knightMovePoints_a_b c).1) (fun c => (knightMovePoints_a_b c).2) hι
    isFiltered_knightMoveLastStage (by omega) (by omega) ?_
  exact Stage.exists_shift_of_shiftAt isSetting_knightMoveTable lastOK_knightMoveLastStage hg

end Knot
