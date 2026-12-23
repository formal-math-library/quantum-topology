/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Composition

/-!
# The joins of composed upright graphs

Where the arcs of two graphs go on in one another, the composed graph has a coupon with one input
and one output.  Its morphism is an isomorphism, also in a refinement of the composed graph.

## Main results

* `FurtherTheorems.GraphHQFT.UprightBordism.Composition.isIso_hom`: the morphisms of the joins.
-/

open Set CategoryTheory TensorCat

universe w w' v' v u

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A coupon with an isomorphism has one in every refinement. -/
theorem UprightGraph.Refinement.ColouringIso.isIso_hom_coupon {V W : HQFT.Cobordism.{0} 2}
    {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W} {F : Γ'.Refinement Γ j}
    {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)} {hg : Refinement.Agree j g' g}
    {u' : Γ'.Colouring φ g' S} {u : Γ.Colouring φ g S} (Φ : F.ColouringIso hg u' u) {c : Γ.Coupon}
    (hc : IsIso (u.hom c)) : IsIso (u'.hom (F.coupon c)) := by
  have h : u'.hom (F.coupon c) = (F.baseIso hg Φ.iso (τ := u.couponTrack) c false).hom ≫
      (S.action.F _).map (u.hom c) ≫ (F.baseIso hg Φ.iso c true).inv := by
    rw [← Category.assoc, ← Φ.hom_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

/-- **The joins of a composed graph carry isomorphisms**, also in a refinement. -/
theorem UprightBordism.Composition.isIso_hom {M N L : LabelledSurface S φ}
    {P₀ : UprightBordism M N} {P₁ : UprightBordism N L} {P : UprightBordism M L}
    (F : P₀.Composition P₁ P) {P' : UprightBordism M L} (R : P'.Refinement P) {c : P.graph.Coupon}
    (hc : c ∉ range (Sum.elim F.left.coupon F.right.coupon)) :
    IsIso (P'.colouring.hom (R.refines.coupon c)) := by
  obtain ⟨a, rfl⟩ : c ∈ range F.join := F.range_join ▸ hc
  obtain ⟨_, _, -, -, h⟩ := F.exists_hom_eq a
  exact R.colouringIso.isIso_hom_coupon (h ▸ inferInstance)

end FurtherTheorems.GraphHQFT
