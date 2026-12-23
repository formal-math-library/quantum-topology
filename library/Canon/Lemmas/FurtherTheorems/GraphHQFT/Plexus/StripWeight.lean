/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheorems.GraphHQFT.StateSum

/-!
# The weights of the strips of a plexus

In the scalar of a colouring of the faces every half of an arc has a weight: the trace of the
composite of the vectors at its switches.

## Main definitions

* `FurtherTheory.GraphHQFT.PlexusPresentation.stripWeight`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.PlexusPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : PlexusPresentation P}
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {C : Type u} [Category.{v} C]
  {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  (c : Q.Face → C) {γ : Grading G C} [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S)
  {U : P.graph.Leg → γ.GCentre} {V : Fin P.graph.arcs → γ.GCentre} (g : P.graph.Leg → G)
  (ψ : ∀ l, signed (l.tip.2 != false) (V l.tip.1) ⟶
    (S.action.F (g l)⁻¹).obj (signed (l.tip.2 != false) (U l)))

open scoped Classical in
/-- The **weight of the switches** between a coupon and the middle of an arc, for the states `s` of
the triangles, `m` of the arcs in their middles and `o` of the arcs at the coupons. -/
def stripWeight (s : Q.Side → ℕ) (m : Fin P.graph.arcs → ℕ) (o : P.graph.Leg → ℕ)
    (l : P.graph.Leg) : k :=
  let y L R := fromMiddle k (Grading.GCentre.forget γ) (V l.tip.1) (m l.tip.1) L R l.tip.2
  let κ A := if h : γ.component (g l) A then A ◁ (ψ l).f ≫ (hS.enhancedBraiding h _).inv else 0
  let L := c (Q.beside l true)
  let R := c (Q.beside l false)
  StateSum.sphericalTrace k L <|
    𝟙 L ⊗≫ strand k c s y κ (List.ofFn (Q.strip l)) (𝟙_ C) L R (𝟙_ C) ⊗≫
      covec k L ((signed (l.tip.2 != false) (U l)).1 ⊗ R) (o l)

/-- The scalar of a colouring of the faces. -/
theorem scalar_eq (f : ∀ d : Fin P.graph.coupons,
    tensorObj (fun i => signed (((P.graph.legs d false).get i).2 != false) (U ⟨d, false, i⟩)) ⟶
      tensorObj fun i => signed (((P.graph.legs d true).get i).2 != true) (U ⟨d, true, i⟩))
    {n : G → ℕ} {I : ∀ a, Fin (n a) → C} (c : Q.FaceColouring φ I) :
    scalar hS g ψ f c = ∑ᶠ (s : {s : Q.Side → ℕ // ∀ t ∉ Q.switches, s (t, false) = s (t, true)})
      (m : Fin P.graph.arcs → ℕ) (o : P.graph.Leg → ℕ),
      (∏ t : Q.T.Simplex 3,
        let ob i j := c.1 (Quot.mk _ (Q.side t i, j))
        sixJ k (Q.sign t = -1) (ob 3 2) (ob 3 1) (ob 3 0) (ob 0 0) (ob 0 1) (ob 1 1)
          fun i => s.1 (Q.side t i)) *
      (∏ l, stripWeight c.1 hS g ψ s.1 m o l) *
      ∏ d, couponWeight k (Grading.GCentre.forget γ) (f d) (around c.1 d false) (around c.1 d true)
        (fun i => vec k _ _ (o ⟨d, false, i⟩)) fun i => asOutput _ _ _ (vec k _ _ (o ⟨d, true, i⟩)) :=
  rfl

end FurtherTheory.GraphHQFT.PlexusPresentation
