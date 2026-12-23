/-
The moves of the basic forms give equivalences.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstMove
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiBigon
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelMove
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMove
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceOfMoves

/-!
# The basic forms of moves

The curls, the two second moves and the third move with three positive crossings are the forms to
which every move reduces.

* `GlFoam.gradedHomotopyEquivalent_of_basicForm`: each gives an equivalence, the third one when
  the cubes in the ambient diagram match.
-/

namespace GlFoam

open Diagram

/-- **The basic forms.**  Two diagrams that differ by a curl, by a second move or by the third move
with three positive crossings are homotopy equivalent, the cubes of the ambient diagram matched. -/
theorem gradedHomotopyEquivalent_of_basicForm {N : ℕ} (hN : 2 ≤ N)
    (hcubes : ∀ {D D' Dp : DrawnDiagram}, (∀ x, D.colour x = 1) → ∀ (hDp : ∀ x, Dp.colour x = 1)
      (m : DrawnDiagram.ThirdMatch D D' true), (∀ i, D.IsPositive (m.corner i)) →
      ∀ (b : DrawnDiagram.BigonInsertion D Dp (m.corner 2, true) (m.corner 1, true)) {p : ℕ}
      (g : Fin p ⊕ Fin 5 ≃ Fin Dp.numCrossings), (∀ a, g (.inr a) = ![b.crossing (m.corner 0),
        b.crossing (m.corner 1), b.crossing (m.corner 2), b.near, b.far] a) →
      ∀ hlo hup, DrawnDiagram.HasMatchedCubes hDp g N hlo hup)
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    (hτ : τ ∈ Set.range Sum.inl ∪ PD.braidlikeForms) (D D' : DrawnDiagram) (P P' : PD)
    (o : P.Orientation) (o' : P'.Orientation) (hD : ∀ e, D.colour e = 1)
    (hD' : ∀ e, D'.colour e = 1) (hP : D.IsCodedBy P o) (hP' : D'.IsCodedBy P' o')
    (hm : PD.IsOrientedMove τ ⟨P, o⟩ ⟨P', o'⟩) (hl : PD.LoopsAmong ⟨P', o'⟩ ⟨P, o⟩) :
    DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' := by
  rcases hτ with ⟨t, rfl⟩ | rfl | ⟨⟨parallel, s⟩, rfl⟩
  · exact gradedHomotopyEquivalent_of_first hN hD hD' hP hP' hm
  · exact DrawnDiagram.gradedHomotopyEquivalent_of_flips hcubes hD hD' hP hP' hm
  · cases parallel
    · exact gradedHomotopyEquivalent_of_secondAntiMove hN hD hD' hP hP' hm
    · exact gradedHomotopyEquivalent_of_secondParallel N hD hD' hP hP' hm hl

end GlFoam
