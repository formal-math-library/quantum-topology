import Canon.Lemmas.FurtherTheory.TuraevViro.Oriented
import Canon.Lemmas.FurtherTheory.TuraevViro.TriangulatedUnion
import Canon.Lemmas.FurtherTheory.TuraevViro.UnionColourings
import Canon.Lemmas.Manifold.FundamentalCycleSum

/-!
# The colourings of a triangulated disjoint union

A colouring of a triangulated disjoint union is one of each part.

* `FurtherTheory.isGluing_sum`: the complex of a disjoint union.
* `FurtherTheory.sign_simplex_sum`: its signs.
* `FurtherTheory.bijective_restrictEnd`: its colourings.
-/

open CategoryTheory MonoidalCategory DefectTQFT PreAbstractSimplicialComplex
open FurtherTheory.StateSumBases

universe u v u₁ w

noncomputable section

namespace FurtherTheory

/-- The edges of a triangulated subspace. -/
theorem ordEdgeEquiv_endEdge {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z]
    {T₀ : TriangulationB S} {T : TriangulationB Z} {j : C(S, Z)}
    {ι : Fin T₀.numVertices → Fin T.numVertices} (h : IsSubtriangulation T₀ T j ι)
    (e : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    T.ordEdgeEquiv (endEdge h.isEnd e) = h.simplex (T₀.ordEdgeEquiv e) :=
  Subtype.ext (show ({ι e.1.1, ι e.1.2} : Finset (Fin T.numVertices)) =
    ({e.1.1, e.1.2} : Finset (Fin T₀.numVertices)).image ι by
      rw [Finset.image_insert, Finset.image_singleton])

section Parts

variable {X Y : BordismB.ClosedOrientedManifold 2} {τ₁ : OrderedTriangulation X}
  {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation (X ⊗ Y)}
  {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  (h : τ.IsSum τ₁ τ₂ f₁ f₂)
include h

/-- The parts of a triangulated disjoint union have no vertices in common. -/
theorem ne_of_isSum (a : Fin τ₁.toTriangulation.numVertices)
    (b : Fin τ₂.toTriangulation.numVertices) : f₁ a ≠ f₂ b := fun hab => by
  have e := (isSubtriangulation_inl h).vertex_eq a
  rw [hab, (isSubtriangulation_inr h).vertex_eq] at e
  exact Sum.inr_ne_inl e

/-- **The complex of a triangulated disjoint union** is the union of those of the parts. -/
theorem isGluing_sum : IsDisjointUnion τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex
    τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex
    τ.toTriangulation.complex.toPreAbstractSimplicialComplex f₁ f₂ :=
  (isSubtriangulation_inl h).isGluing_bot (isSubtriangulation_inr h)
    (fun
      | .inl x => Or.inl ⟨x, rfl⟩
      | .inr y => Or.inr ⟨y, rfl⟩) fun _ _ => Sum.inl_ne_inr

/-- The chain of a triangulated disjoint union is the sum of those of the parts. -/
theorem sign_simplex_sum :
    (∀ r, τ.sign ((isSubtriangulation_inl h).simplex r) = τ₁.sign r) ∧
      ∀ r, τ.sign ((isSubtriangulation_inr h).simplex r) = τ₂.sign r := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := Manifold.IsFundamentalCycle.exists_sum (o := X.orientation)
    (o' := Y.orientation) τ.isFundamentalCycle
  constructor
  · have h₁ := (isSubtriangulation_inl h).eq_sum_single (c := fun s => (τ.sign s : ℤ))
      (fun σ => singularChainPush_apply_eq_zero (fun _ _ => Sum.inl_ne_inr) c₂ σ) hc
    exact fun r => Units.ext (eq_sign_of_isFundamentalCycle τ₁ (h₁ ▸ hc₁) r)
  · have h₂ := (isSubtriangulation_inr h).eq_sum_single (c := fun s => (τ.sign s : ℤ))
      (fun σ => singularChainPush_apply_eq_zero (fun _ _ => Sum.inr_ne_inl) c₁ σ)
      (hc.trans (add_comm _ _))
    exact fun r => Units.ext (eq_sign_of_isFundamentalCycle τ₂ (h₂ ▸ hc₂) r)

end Parts

section Colourings

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {J : Type w} [Fintype J] {S : J → {Y : C // IsSimpleObject k Y}}

variable {X Y : BordismB.ClosedOrientedManifold 2} {τ₁ : OrderedTriangulation X}
  {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation (X ⊗ Y)}
  {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}

variable (k S) in
/-- **A colouring of a triangulated disjoint union is one of each part.** -/
theorem bijective_restrictEnd (h : τ.IsSum τ₁ τ₂ f₁ f₂) : Function.Bijective
    fun c : Colouring k S τ.toTriangulation.complex.toPreAbstractSimplicialComplex
        fun _ => Finset.univ =>
      (restrictEnd (isSubtriangulation_inl h).isEnd c,
        restrictEnd (isSubtriangulation_inr h).isEnd c) :=
  (isGluing_sum h).bijective_restrictEnd k S

end Colourings

end FurtherTheory

end
