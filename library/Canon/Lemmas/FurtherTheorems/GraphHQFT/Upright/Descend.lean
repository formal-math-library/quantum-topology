/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.ColouringIso

/-!
# Colourings of a refinement as colourings of the graph

If the new coupons of a refinement carry the isomorphisms that the colours of their arcs prescribe,
then its colouring is that of the graph.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.descend`: the colouring of the graph with given
  tracks and colours.
* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.descendIso`: the colouring of the refinement is
  this one.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.exists_colouring_of_bijective`: the case without
  new coupons.
-/

open Set CategoryTheory MonoidalCategory TensorCat FurtherTheory.GraphHQFT
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph.Refinement

variable {V W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W}
  (E : Γ'.Refinement Γ j) {X : Type v'} [TopologicalSpace X] {x : X}
  {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)} (hg : Agree j g' g)
  {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} (hE : E.arc.Surjective) (u' : Γ'.Colouring φ g' S)
  (ρ : ∀ r, Path.Homotopic.Quotient x (g (Γ.front r 1)))
  (τ : ∀ c, Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf)))) {U : Γ.Arc → C}
  (κ : ∀ r, u'.colour r ≅
    (S.action.F (E.arcElem hg φ rfl (u'.track r) (ρ (E.arc r)))).obj (U (E.arc r)))

/-- The colouring of the graph with given tracks and colours. -/
def descend : Γ.Colouring φ g S where
  track := ρ
  couponTrack := τ
  colour := U
  colour_mem r := by
    obtain ⟨r, rfl⟩ := hE r
    have := S.grading.isClosedUnderIsomorphisms (degree φ (ρ (E.arc r)))
    have h := S.map_component (E.arcElem hg φ rfl (u'.track r) (ρ (E.arc r)))⁻¹ _ _
      (u'.colour_mem r)
    rw [E.degree_eq hg φ rfl (u'.track r) (ρ (E.arc r))] at h
    refine ObjectProperty.prop_of_iso _ ((S.action.F _).mapIso (κ r) ≪≫
      (S.action.compInvIso _).app _) ?_
    convert h using 1
    group
  hom c := (S.action.F (E.couponElem hg φ (u'.couponTrack (E.coupon c)) (τ c))).preimage
    ((E.baseIso hg κ c false).inv ≫ u'.hom (E.coupon c) ≫ (E.baseIso hg κ c true).hom)

/-- The colouring of the refinement is this one. -/
def descendIso (H : ∀ c hc, u'.hom c = (E.insertedIso hg κ hc).hom) :
    E.ColouringIso hg u' (E.descend hg hE u' ρ τ κ) where
  iso := κ
  hom_comp c := by simp [descend]
  hom_inserted := H

omit u' κ in
/-- If the graph has the same arcs and coupons as its refinement, then every colouring of the latter
is one of the graph. -/
theorem exists_colouring_of_bijective (hE : E.arc.Bijective) (hc : E.coupon.Surjective)
    (u' : Γ'.Colouring φ g' S) : ∃ u : Γ.Colouring φ g S, Nonempty (E.ColouringIso hg u' u) := by
  let e := Equiv.ofBijective _ hE
  let ρ r := (u'.track (e.symm r)).trans (E.arcClass hg (e.apply_symm_apply r))
  have key : ∀ {r r'} (_ : e.symm r = r') (hr : E.arc r' = r),
      1 = E.arcElem hg φ hr (u'.track r') (ρ r) := by
    rintro r _ rfl hr
    exact (FurtherTheory.GraphHQFT.quot_self _ _).symm
  exact ⟨_, ⟨E.descendIso hg hE.2 u' ρ
    (fun c => (u'.couponTrack (E.coupon c)).trans (E.couponClass hg c))
    (U := fun r => u'.colour (e.symm r)) (fun r => eqToIso (congrArg u'.colour
      (e.symm_apply_apply r).symm) ≪≫ (S.action.unitIso.app _).symm ≪≫
        (S.action.congrIso (key (e.symm_apply_apply r) rfl)).app _) fun c hc' => (hc' (hc c)).elim⟩⟩

end FurtherTheorems.GraphHQFT.UprightGraph.Refinement

end
