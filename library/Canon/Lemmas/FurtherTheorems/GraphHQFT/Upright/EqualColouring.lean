/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.ColouringIso

/-!
# Upright graphs with the same colouring

If a refinement of an upright graph has no new coupons and the same tracks, colours and morphisms,
then its colouring is isomorphic to that of the graph.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.ColouringIso.ofEq`: the isomorphism.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat FurtherTheory.GraphHQFT
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C)

/-- The unit of the action, moved by an element, is the unit. -/
theorem moveIso_unitIso {a : G} (h : 1 * a = a * 1) (Y : C) :
    T.moveIso h (T.unitIso.app Y).symm = (T.unitIso.app ((T.F a).obj Y)).symm := by
  refine T.compIso_left_inj (one_mul a) (Iso.refl _) ?_
  exact (T.compIso_moveIso h _ (one_mul a) (mul_one a)).trans
    ((T.compIso_unitIso (mul_one a) _).trans (T.unitIso_compIso (one_mul a) _).symm)

/-- The unit of the action is compatible with tensor products. -/
theorem tensorIso_unitIso_symm {n : ℕ} (Y : Fin n → C) :
    FurtherTheory.GraphHQFT.tensorIso (T.F 1) rfl (fun i => (T.unitIso.app (Y i)).symm) =
      (T.unitIso.app (FurtherTheory.GraphHQFT.tensorObj Y)).symm := by
  refine T.compIso_left_inj (one_mul 1) (FurtherTheory.GraphHQFT.tensorIso (T.F 1) (Y := Y) rfl
    fun i => (T.unitIso.app (Y i)).symm) ?_
  refine Eq.trans ?_ (T.unitIso_compIso (one_mul 1) _).symm
  refine (tensorIso_transIso (T.mulIso (one_mul 1)) rfl rfl rfl _ _).symm.trans ?_
  exact congrArg (FurtherTheory.GraphHQFT.tensorIso _ rfl)
    (funext fun i => T.unitIso_compIso (one_mul 1) _)

/-- The condition on the morphism of a coupon, if both graphs have the same tracks and colours
there. -/
theorem hom_comp_of_heq {m n : ℕ} (h : m = n) {a' b : Bool → Fin m → G} {a : Bool → Fin n → G}
    {c : G} {Y' : Bool → Fin m → C} {Y : Bool → Fin n → C}
    (hY : ∀ top i, Y' top i = Y top (i.cast h)) (hb : ∀ top i, b top i = 1) (hc : c = 1)
    {κ : ∀ top i, Y' top i ≅ (T.F (b top i)).obj (Y top (i.cast h))}
    (hκ : ∀ top i, κ top i = eqToIso (hY top i) ≪≫ (T.unitIso.app _).symm ≪≫
      eqToIso (by rw [hb]))
    {e : ∀ top i, c * a top (i.cast h) = a' top i * b top i}
    {f' : (FurtherTheory.GraphHQFT.tensorObj fun i => (T.F (a' false i)).obj (Y' false i)) ⟶
      FurtherTheory.GraphHQFT.tensorObj fun i => (T.F (a' true i)).obj (Y' true i)}
    {f : (FurtherTheory.GraphHQFT.tensorObj fun i => (T.F (a false i)).obj (Y false i)) ⟶
      FurtherTheory.GraphHQFT.tensorObj fun i => (T.F (a true i)).obj (Y true i)}
    (hf : f' ≍ f) :
    f' ≫ (FurtherTheory.GraphHQFT.tensorIso (T.F c) (Y := fun i => (T.F (a true i)).obj (Y true i))
      h fun i => T.moveIso (e true i) (κ true i)).hom =
    (FurtherTheory.GraphHQFT.tensorIso (T.F c) (Y := fun i => (T.F (a false i)).obj (Y false i)) h
      fun i => T.moveIso (e false i) (κ false i)).hom ≫ (T.F c).map f := by
  subst h hc
  obtain rfl : Y' = Y := funext₂ hY
  obtain rfl : b = fun _ _ => 1 := funext₂ hb
  obtain rfl : a' = a := funext₂ fun top i => by simpa using (e top i).symm
  obtain rfl := eq_of_heq hf
  have hm : ∀ top i, T.moveIso (e top i) (κ top i) =
      (T.unitIso.app ((T.F (a' top i)).obj (Y' top i))).symm := fun top i => by
    refine Eq.trans (congrArg (T.moveIso (e top i)) ?_) (T.moveIso_unitIso (e top i) (Y' top i))
    rw [hκ]
    ext
    simp
  have ht : ∀ top, (FurtherTheory.GraphHQFT.tensorIso (T.F 1)
      (Y := fun i => (T.F (a' top i)).obj (Y' top i)) rfl fun i =>
        T.moveIso (e top i) (κ top i)) = (T.unitIso.app _).symm := fun top =>
    (congrArg (FurtherTheory.GraphHQFT.tensorIso (T.F 1) rfl) (funext (hm top))).trans
      (T.tensorIso_unitIso_symm _)
  rw [ht true, ht false]
  exact T.unitIso.inv.naturality f'

end TensorCat.GroupAction

namespace FurtherTheorems.GraphHQFT.UprightGraph.Refinement

variable {V W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W}
  (F : Γ'.Refinement Γ j) {X : Type v'} [TopologicalSpace X] {x : X}
  {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)} (hg : Agree j g' g)
  {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {u' : Γ'.Colouring φ g' S} {u : Γ.Colouring φ g S}

/-- Colourings with the same tracks, colours and morphisms, if there are no new coupons. -/
def ColouringIso.ofEq (hF : F.coupon.Surjective)
    (hA : ∀ r, F.arcElem hg φ rfl (u'.track r) (u.track (F.arc r)) = 1)
    (hT : ∀ c, F.couponElem hg φ (u'.couponTrack (F.coupon c)) (u.couponTrack c) = 1)
    (hU : ∀ r, u'.colour r = u.colour (F.arc r)) (hf : ∀ c, u'.hom (F.coupon c) ≍ u.hom c) :
    F.ColouringIso hg u' u where
  iso r := eqToIso (hU r) ≪≫ (S.action.unitIso.app _).symm ≪≫ eqToIso (by rw [hA])
  hom_comp c := by
    have aux : ∀ {r' : Γ'.Arc} {r : Γ.Arc} (hr : F.arc r' = r), ∃ (h₁ : u'.colour r' = u.colour r)
        (h₂ : F.arcElem hg φ hr (u'.track r') (u.track r) = 1), F.arcIso hg (fun r =>
          eqToIso (hU r) ≪≫ (S.action.unitIso.app _).symm ≪≫ eqToIso (by rw [hA])) hr =
            eqToIso h₁ ≪≫ (S.action.unitIso.app _).symm ≪≫ eqToIso (by rw [h₂]) := by
      rintro r' _ rfl
      exact ⟨hU r', hA r', rfl⟩
    exact S.action.hom_comp_of_heq (F.size_eq c)
      (a' := fun top i => elem φ (top := top) (a := ⟨F.coupon c, i⟩) (u'.couponTrack (F.coupon c))
        (u'.track (Γ'.leg top ⟨F.coupon c, i⟩)))
      (a := fun top i => elem φ (top := top) (a := ⟨c, i⟩) (u.couponTrack c)
        (u.track (Γ.leg top ⟨c, i⟩)))
      (Y' := fun top i => u'.colour (Γ'.leg top ⟨F.coupon c, i⟩))
      (Y := fun top i => u.colour (Γ.leg top ⟨c, i⟩)) (fun top i => (aux (F.arc_leg top c i)).1)
      (fun top i => (aux (F.arc_leg top c i)).2.1) (hT c)
      (fun top i => (aux (F.arc_leg top c i)).2.2) (hf c)
  hom_inserted c hc := (hc (hF c)).elim

end FurtherTheorems.GraphHQFT.UprightGraph.Refinement

end
