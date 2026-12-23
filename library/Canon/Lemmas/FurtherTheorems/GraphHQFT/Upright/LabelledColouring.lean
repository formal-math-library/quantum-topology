/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.ColouringIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Embedding
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Labelled
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Portion

/-!
# Coloured coupons as morphisms between tensor products of moved objects

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Colouring.labelled`: the morphism of a coupon.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.ColouringIso.exists_rel`,
  `Portion.ColouringIso.rel`: the morphisms of a coupon in two graphs correspond to each other.
-/

open Set CategoryTheory MonoidalCategory TensorCat FurtherTheory.GraphHQFT
open TensorCat.GroupAction (Labelled)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph

variable {V W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V} {X : Type v'}
  [TopologicalSpace X] {x : X} {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)} {k : Type w}
  [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {u' : Γ'.Colouring φ g' S} {u : Γ.Colouring φ g S}

/-- The morphism of a coupon, between tensor products of the moved colours of its arcs. -/
def Colouring.labelled (u : Γ.Colouring φ g S) (c : Γ.Coupon) : S.action.Labelled where
  size := Γ.size c
  elem top i := elem φ (a := ⟨c, i⟩) (u.couponTrack c) (u.track (Γ.leg top ⟨c, i⟩))
  obj top i := u.colour (Γ.leg top ⟨c, i⟩)
  hom := u.hom c

/-- The arcs at a coupon, for any name of this coupon. -/
theorem Refinement.arc_leg_of_eq {j : V.W → W.W} (F : Γ'.Refinement Γ j) {c : Γ.Coupon}
    {c' : Γ'.Coupon} (hc : F.coupon c = c') (top : Bool) (i : Fin (Γ'.size c')) :
    F.arc (Γ'.leg top ⟨c', i⟩) = Γ.leg top ⟨c, i.cast (hc ▸ F.size_eq c)⟩ := by
  subst hc
  exact F.arc_leg top c i

namespace Refinement.ColouringIso

variable {j : V.W → W.W} {F : Γ'.Refinement Γ j} {hg : Agree j g' g} (κ : F.ColouringIso hg u' u)

/-- The isomorphism of the colours, as a morphism over an element. -/
def arrow {r' : Γ'.Arc} {r : Γ.Arc} (hr : F.arc r' = r) :
    (⟨u'.colour r'⟩ : S.action.Total) ⟶ ⟨u.colour r⟩ :=
  S.action.arrow (F.arcIso hg κ.iso hr)

/-- The morphisms of a coupon of both graphs correspond to each other. -/
theorem exists_rel {c : Γ.Coupon} {c' : Γ'.Coupon} (hc : F.coupon c = c') :
    ∃ b, Labelled.Rel (u'.labelled c') (u.labelled c) b (hc ▸ F.size_eq c)
      fun top i => κ.arrow (F.arc_leg_of_eq hc top i) := by
  subst hc
  exact ⟨_, fun top i => (F.elem_mul_arcElem hg φ top c i _ _ _ _).symm, κ.hom_comp c⟩

/-- The morphism of a coupon that is new in the refinement corresponds to an identity. -/
theorem rel_inserted {c : Γ'.Coupon} (hc : c ∉ range F.coupon) {r : Γ.Arc}
    (hr : ∀ top i, F.arc (Γ'.leg top ⟨c, i⟩) = r) :
    ∃ d, Labelled.Rel (u'.labelled c) (Labelled.straight d (u.colour r)) 1 (F.size_inserted c hc)
      fun top i => κ.arrow (hr top i) := by
  have hs : ∀ i i' : Fin (Γ'.size c), i = i' := fun i i' => Fin.ext (by
    have := F.size_inserted c hc
    omega)
  have i₀ : Fin (Γ'.size c) := ⟨0, Γ'.size_pos c⟩
  have H : ∀ top i, (u'.labelled c).elem top i * (κ.arrow (hr top i)).elem =
      (u'.labelled c).elem false i₀ * (κ.arrow (hr false i₀)).elem := fun top i => by
    cases top
    · rw [hs i i₀]
    · exact F.elem_mul_arcElem_inserted hg φ hc i i₀ (hr true i) (hr false i₀) _ _ _ _
  refine ⟨_, Labelled.rel_of_eq (K := u'.labelled c) (F.size_inserted c hc) _ H ?_⟩
  refine (κ.hom_inserted c hc).trans (congrArg (fun f => (FurtherTheory.GraphHQFT.tensorIso (𝟭 C)
    (X := fun i => (S.action.F ((u'.labelled c).elem false i)).obj ((u'.labelled c).obj false i))
    (Y := fun i => (S.action.F ((u'.labelled c).elem true i)).obj ((u'.labelled c).obj true i))
    rfl f).hom) (funext fun i => ?_))
  obtain rfl := hs i i₀
  exact F.slotIso_congr hg κ.iso hc i _ _ (hr false i) (hr true i)

end Refinement.ColouringIso

namespace Portion.ColouringIso

variable {F : Γ.Portion Γ'} {hg : Refinement.Agree F.map g' g} (κ : F.ColouringIso hg u' u)

/-- The isomorphism of the colours, as a morphism over an element. -/
def arrow {r : Γ.Arc} {r' : Γ'.Arc} (hr : F.arc r = r') :
    (⟨u'.colour r'⟩ : S.action.Total) ⟶ ⟨u.colour r⟩ :=
  S.action.arrow (F.arcIso hg κ.iso hr)

/-- The morphisms of a coupon of both graphs correspond to each other. -/
theorem rel (c : Γ.Coupon) : Labelled.Rel (u'.labelled (F.coupon c)) (u.labelled c)
    (F.couponElem hg φ (u'.couponTrack _) (u.couponTrack c)) (F.size_eq c).symm
      fun top i => κ.arrow (F.arc_leg top c i) :=
  ⟨fun top i => (F.elem_mul_arcElem hg φ top c i _ _ _ _).symm, κ.hom_comp c⟩

end Portion.ColouringIso

/-- Isomorphisms of the colours of an embedded graph carry the morphism of a coupon to that of the
same coupon if these morphisms correspond to each other over any element. -/
theorem Embedding.hom_comp_of_rel (F : Γ.Embedding Γ') (hg : Refinement.Agree F.map g' g)
    (κ : ∀ r, u'.colour (F.arc r) ≅
      (S.action.F (F.arcElem hg φ rfl (u'.track (F.arc r)) (u.track r))).obj (u.colour r))
    {c : Γ.Coupon} {b : G} (h : Labelled.Rel (u'.labelled (F.coupon c)) (u.labelled c) b
      (F.size_eq c).symm fun top i => S.action.arrow (F.arcIso hg κ (F.arc_leg top c i))) :
    u'.hom (F.coupon c) ≫ (F.baseIso hg κ c true).hom =
      (F.baseIso hg κ (τ := u.couponTrack) c false).hom ≫ (S.action.F _).map (u.hom c) := by
  obtain ⟨H, h⟩ := h
  have i : Fin (Γ'.size (F.coupon c)) := ⟨0, Γ'.size_pos _⟩
  obtain rfl : b = F.couponElem hg φ (u'.couponTrack _) (u.couponTrack c) := mul_right_cancel
    ((H true i).trans (F.elem_mul_arcElem hg φ true c i _ _ _ _))
  exact h

end FurtherTheorems.GraphHQFT.UprightGraph

end
