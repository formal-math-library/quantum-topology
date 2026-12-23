/-
The braid-like third move on coded diagrams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdLocalCode
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdAmbient

/-!
# The third move with three positive crossings

Two coded diagrams that differ by the braid-like third move with three positive crossings have
both sides in one ambient diagram, so they are homotopy equivalent as soon as the two cubes there
split and match.

* `GlFoam.DrawnDiagram.HasMatchedCubes`: the two cubes in an ambient diagram split and match.
* `GlFoam.DrawnDiagram.gradedHomotopyEquivalent_of_flips`: the equivalence.
-/

namespace GlFoam

open Diagram

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

/-- The lower and the upper three of five local crossings give cubes that split and match. -/
def HasMatchedCubes {Dp : DrawnDiagram} (hDp : ∀ x, Dp.colour x = 1) {p : ℕ}
    (g : Fin p ⊕ Fin 5 ≃ Fin Dp.numCrossings) (N : ℕ)
    (hlo : ∀ i, Dp.IsPositive (g (.inr (lowerThree i))))
    (hup : ∀ i, Dp.IsPositive (g (.inr (upperThree i)))) : Prop :=
  ∃ (S : CubeSplitting (hD := hDp) (e := g) (ι := lowerThree) N ℤ hlo)
    (S' : CubeSplitting (hD := hDp) (e := g) (ι := upperThree) N ℤ hup)
    (m : ∀ o, BraidCube.Match (S.cube o) (S'.cube o)),
    BraidCube.Match.IsNatural (cubeFamily hDp g lowerThree N ℤ) (cubeFamily hDp g upperThree N ℤ)
      (cubeStep hDp g lowerThree N ℤ) (cubeStep hDp g upperThree N ℤ) m

/-- Both sides of a move with positive crossings give an equivalence, if their cubes match in
every ambient diagram. -/
theorem gradedHomotopyEquivalent_of_thirdMatch {N : ℕ}
    (hcubes : ∀ {D D' Dp : DrawnDiagram}, (∀ x, D.colour x = 1) → ∀ (hDp : ∀ x, Dp.colour x = 1)
      (m : ThirdMatch D D' true), (∀ i, D.IsPositive (m.corner i)) →
      ∀ (b : BigonInsertion D Dp (m.corner 2, true) (m.corner 1, true)) {p : ℕ}
      (g : Fin p ⊕ Fin 5 ≃ Fin Dp.numCrossings), (∀ a, g (.inr a) = ![b.crossing (m.corner 0),
        b.crossing (m.corner 1), b.crossing (m.corner 2), b.near, b.far] a) →
      ∀ hlo hup, HasMatchedCubes hDp g N hlo hup)
    {D D' : DrawnDiagram} (hD : ∀ x, D.colour x = 1) (hD' : ∀ x, D'.colour x = 1) {P : PD}
    {o : P.Orientation} (h : D.IsCodedBy P o) (m : ThirdMatch D D' true)
    (hpos : ∀ i, D.IsPositive (m.corner i)) : GradedHomotopyEquivalent N ℤ D D' := by
  obtain ⟨Dp, hDp, ⟨b⟩⟩ := h.exists_bigonInsertion m.triangle
  obtain ⟨p, e, e', g, hga, hlo, hup, hsign, hK, hL⟩ := m.exists_cubes hD hD' hDp hpos b N
  obtain ⟨S, S', mm, hm⟩ := hcubes hD hDp m hpos b g hga hlo hup
  exact gradedHomotopyEquivalent_of_cubes hD hD' hDp e e' g strictMono_lowerThree
    strictMono_upperThree hsign hK hL S S' hm

/-- **The braid-like third move.** -/
theorem gradedHomotopyEquivalent_of_flips {N : ℕ}
    (hcubes : ∀ {D D' Dp : DrawnDiagram}, (∀ x, D.colour x = 1) → ∀ (hDp : ∀ x, Dp.colour x = 1)
      (m : ThirdMatch D D' true), (∀ i, D.IsPositive (m.corner i)) →
      ∀ (b : BigonInsertion D Dp (m.corner 2, true) (m.corner 1, true)) {p : ℕ}
      (g : Fin p ⊕ Fin 5 ≃ Fin Dp.numCrossings), (∀ a, g (.inr a) = ![b.crossing (m.corner 0),
        b.crossing (m.corner 1), b.crossing (m.corner 2), b.near, b.far] a) →
      ∀ hlo hup, HasMatchedCubes hDp g N hlo hup)
    {D D' : DrawnDiagram} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    (hD : ∀ x, D.colour x = 1) (hD' : ∀ x, D'.colour x = 1) (h : D.IsCodedBy P o)
    (h' : D'.IsCodedBy P' o')
    (hm : PD.IsOrientedMove (.inr (.inr (true, true, true))) ⟨P, o⟩ ⟨P', o'⟩) :
    GradedHomotopyEquivalent N ℤ D D' := by
  rcases exists_thirdMatch_of_flips h h' hm with ⟨m, hp⟩ | ⟨m, hp⟩
  · exact gradedHomotopyEquivalent_of_thirdMatch hcubes hD hD' h m hp
  · exact (gradedHomotopyEquivalent_of_thirdMatch hcubes hD' hD h' m hp).symm

end DrawnDiagram

end GlFoam
