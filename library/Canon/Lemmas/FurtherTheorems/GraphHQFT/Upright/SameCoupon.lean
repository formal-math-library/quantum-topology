/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.ColouringIso

/-!
# A coupon in two refinements of one graph

Two refinements of an upright graph are coloured like this graph.  The morphisms of a coupon of both
then differ by isomorphisms of the colours of its arcs.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Colouring.label`, `labelObj`: the arcs at a coupon with the
  elements that move their colours, and the moved colours.
* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.ColouringIso.transfer`: the isomorphism of the
  moved colours of two arcs that run on one arc.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.ColouringIso.hom_comp_baseIso`: the morphisms of a
  coupon in two refinements.
-/

open Set CategoryTheory MonoidalCategory TensorCat FurtherTheory.GraphHQFT
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph

variable {V W W₁ : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ₁ : UprightGraph W₁}
  {Γ : UprightGraph V} {j : V.W → W.W} {j₁ : V.W → W₁.W} {X : Type v'} [TopologicalSpace X] {x : X}
  {g' : C(↥Γ'.supportᶜ, X)} {g₁ : C(↥Γ₁.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)} {k : Type w} [Field k]
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}

section

variable (u : Γ.Colouring φ g S)

/-- The colour of an arc, moved by an element. -/
abbrev Colouring.labelObj (a : G × Γ.Arc) : C :=
  (S.action.F a.1).obj (u.colour a.2)

/-- The arc at a coupon and the element by which their tracks differ. -/
abbrev Colouring.label (top : Bool) (a : Γ.Slot) : G × Γ.Arc :=
  (elem φ (u.couponTrack a.1) (u.track (Γ.leg top a)), Γ.leg top a)

end

namespace Refinement.ColouringIso

variable {F : Γ'.Refinement Γ j} {F₁ : Γ₁.Refinement Γ j₁} {hg : Agree j g' g} {hg₁ : Agree j₁ g₁ g}
  {u' : Γ'.Colouring φ g' S} {u₁ : Γ₁.Colouring φ g₁ S} {u : Γ.Colouring φ g S}
  (κ : F.ColouringIso hg u' u) (κ₁ : F₁.ColouringIso hg₁ u₁ u)

variable (F hg u' u) in
/-- The arc on which an arc of the refinement runs, and the element that moves its colour. -/
def under (a : G × Γ'.Arc) : G × Γ.Arc :=
  (a.1 * F.arcElem hg φ rfl (u'.track a.2) (u.track _), F.arc a.2)

theorem under_eq {a : G × Γ'.Arc} {r : Γ.Arc} (hr : F.arc a.2 = r) {d : G}
    (hd : a.1 * F.arcElem hg φ hr (u'.track a.2) (u.track r) = d) :
    under F hg u' u a = (d, r) := by
  subst hr hd
  rfl

/-- The moved colours of an arc of the refinement and of the arc on which it runs. -/
def underIso (a : G × Γ'.Arc) : u'.labelObj a ≅ u.labelObj (under F hg u' u a) :=
  S.action.compIso rfl (Iso.refl _) (κ.iso a.2)

theorem compIso_eq {a : G × Γ'.Arc} {r : Γ.Arc} (hr : F.arc a.2 = r) {d : G} (hd) :
    S.action.compIso (a := a.1) (c := d) hd (Iso.refl _) (F.arcIso hg κ.iso hr) =
      κ.underIso a ≪≫ eqToIso (congrArg u.labelObj (under_eq hr hd)) := by
  subst hr hd
  exact (Iso.trans_refl _).symm

/-- **The moved colours of two arcs that run on one arc.** -/
def transfer {a₁ : G × Γ₁.Arc} {a : G × Γ'.Arc}
    (h : under F₁ hg₁ u₁ u a₁ = under F hg u' u a) : u₁.labelObj a₁ ≅ u'.labelObj a :=
  κ₁.underIso a₁ ≪≫ eqToIso (congrArg u.labelObj h) ≪≫ (κ.underIso a).symm

theorem under_leg (top : Bool) (c : Γ.Coupon) (i : Fin (Γ'.size (F.coupon c))) {b : G}
    (hb : F.couponElem hg φ (u'.couponTrack (F.coupon c)) (u.couponTrack c) = b) :
    under F hg u' u (u'.label top ⟨F.coupon c, i⟩) =
      (b * (u.label top ⟨c, i.cast (F.size_eq c)⟩).1, Γ.leg top ⟨c, i.cast (F.size_eq c)⟩) :=
  under_eq (F.arc_leg top c i)
    ((F.elem_mul_arcElem hg φ top c i _ _ _ _).trans (congrArg (· * _) hb))

/-- The colour of an arc at a coupon of both graphs, for any name `b` of the element by which the
tracks of the coupon differ. -/
def legIso {c : Γ.Coupon} {b : G}
    (hb : F.couponElem hg φ (u'.couponTrack (F.coupon c)) (u.couponTrack c) = b) (top : Bool)
    (i : Fin (Γ'.size (F.coupon c))) : u'.labelObj (u'.label top ⟨F.coupon c, i⟩) ≅
      (S.action.F b).obj (u.labelObj (u.label top ⟨c, i.cast (F.size_eq c)⟩)) :=
  κ.underIso _ ≪≫ eqToIso (congrArg u.labelObj (under_leg top c i hb)) ≪≫ S.action.splitIso rfl _

theorem hom_comp_legIso (c : Γ.Coupon) {b : G}
    (hb : F.couponElem hg φ (u'.couponTrack (F.coupon c)) (u.couponTrack c) = b) :
    u'.hom (F.coupon c) ≫ (tensorIso (S.action.F b) (F.size_eq c) (κ.legIso hb true)).hom =
      (tensorIso (S.action.F b) (F.size_eq c) (κ.legIso hb false)).hom ≫
        (S.action.F b).map (u.hom c) := by
  subst hb
  have aux : ∀ {a a' b b' d : G} {Y Y' : C} (f : Y ≅ (S.action.F a').obj Y') (h₁ : a * a' = d)
      (h₂ : b * b' = d), S.action.moveIso (h₂.trans h₁.symm) f =
        S.action.compIso h₁ (Iso.refl _) f ≪≫ S.action.splitIso h₂ Y' := by
    rintro _ _ _ _ _ _ _ _ rfl _
    rfl
  have key : ∀ top i, S.action.moveIso (F.elem_mul_arcElem hg φ top c i _ _ _ _).symm
      (F.arcIso hg κ.iso (F.arc_leg top c i)) = κ.legIso (c := c) rfl top i := fun top i =>
    (aux _ (F.elem_mul_arcElem hg φ top c i _ _ _ _) rfl).trans ((congrArg (· ≪≫ _)
      (κ.compIso_eq (a := u'.label top ⟨_, i⟩) _ _)).trans (Iso.trans_assoc _ _ _))
  exact (congrArg (fun f => u'.hom _ ≫ (tensorIso _ (F.size_eq c) f).hom)
    (funext (key true))).symm.trans ((κ.hom_comp c).trans
      (congrArg (fun f => (tensorIso _ (F.size_eq c) f).hom ≫ _) (funext (key false))))

theorem under_inserted {c : Γ'.Coupon} (hc : c ∉ range F.coupon) (i : Fin (Γ'.size c)) :
    under F hg u' u (u'.label false ⟨c, i⟩) = under F hg u' u (u'.label true ⟨c, i⟩) :=
  (under_eq (F.arc_inserted c hc i i) (F.elem_mul_arcElem_inserted hg φ hc i i
    (F.arc_inserted c hc i i) rfl _ _ _ _)).symm

theorem slotIso_eq {c : Γ'.Coupon} (hc : c ∉ range F.coupon) (i : Fin (Γ'.size c)) :
    F.slotIso hg (τ' := u'.couponTrack) κ.iso hc i rfl (F.arc_inserted c hc i i) =
      κ.transfer κ (under_inserted hc i) := by
  have h₀ := κ.compIso_eq (a := u'.label false ⟨c, i⟩) rfl rfl
  have h₁ := κ.compIso_eq (a := u'.label true ⟨c, i⟩) (F.arc_inserted c hc i i)
    (F.elem_mul_arcElem_inserted hg φ hc i i (F.arc_inserted c hc i i) rfl _ _ (u'.track _) _)
  refine (congrArg₂ (fun f f' => f ≪≫ f'.symm) h₀ h₁).trans ?_
  ext
  simp [transfer]

section Two

variable {c₁ : Γ₁.Coupon} {c : Γ'.Coupon} (hs : Γ₁.size c₁ = Γ'.size c)
  (hf : ∀ top i, under F₁ hg₁ u₁ u (u₁.label top ⟨c₁, i⟩) =
    under F hg u' u (u'.label top ⟨c, i.cast hs⟩))

/-- The isomorphism of the objects of the bases of a coupon in two refinements. -/
def baseIso (top : Bool) : base φ S u₁.track u₁.colour (u₁.couponTrack c₁) top ≅
    base φ S u'.track u'.colour (u'.couponTrack c) top :=
  tensorIso (𝟭 C) hs fun i => κ.transfer κ₁ (hf top i)

/-- **The morphisms of a coupon in two refinements.** -/
theorem hom_comp_baseIso (hc : (∃ c₀, F₁.coupon c₀ = c₁ ∧ F.coupon c₀ = c) ∨
    c₁ ∉ range F₁.coupon ∧ c ∉ range F.coupon) :
    u₁.hom c₁ ≫ (κ.baseIso κ₁ hs hf true).hom = (κ.baseIso κ₁ hs hf false).hom ≫ u'.hom c := by
  have aux : ∀ {Y₁ Y₁' Y Y' Z Z' : C} {α : Y₁ ≅ Y} {α' : Y₁' ≅ Y'} {β : Y ≅ Z} {β' : Y' ≅ Z'}
      {β₁ : Y₁ ≅ Z} {β₁' : Y₁' ≅ Z'} {f₁ : Y₁ ⟶ Y₁'} {f : Y ⟶ Y'} {m : Z ⟶ Z'} (_ : α ≪≫ β = β₁)
      (_ : α' ≪≫ β' = β₁') (_ : f₁ ≫ β₁'.hom = β₁.hom ≫ m) (_ : f ≫ β'.hom = β.hom ≫ m),
      f₁ ≫ α'.hom = α.hom ≫ f := by
    rintro _ _ _ _ _ _ α α' β β' _ _ f₁ f m rfl rfl h₁ h
    rw [← cancel_mono β'.hom, Category.assoc, Category.assoc, h]
    simpa using h₁
  rcases hc with ⟨c₀, rfl, rfl⟩ | ⟨h₁, h⟩
  · have hb : F₁.couponElem hg₁ φ (u₁.couponTrack (F₁.coupon c₀)) (u.couponTrack c₀) =
        F.couponElem hg φ (u'.couponTrack (F.coupon c₀)) (u.couponTrack c₀) :=
      mul_right_cancel (congrArg Prod.fst ((under_leg true c₀ ⟨0, Γ₁.size_pos _⟩ rfl).symm.trans
        ((hf true _).trans (under_leg true c₀ _ rfl))))
    generalize hb' : F.couponElem hg φ (u'.couponTrack (F.coupon c₀)) (u.couponTrack c₀) = b at hb
    have key : ∀ top, κ.baseIso κ₁ hs hf top ≪≫ tensorIso (S.action.F b)
        (Y := fun i => u.labelObj (u.label top ⟨c₀, i⟩)) (F.size_eq c₀) (κ.legIso hb' top) =
          tensorIso (S.action.F b) (F₁.size_eq c₀) (κ₁.legIso hb top) := fun top =>
      (tensorIso_trans (S.action.F b) (Z := fun i => u.labelObj (u.label top ⟨c₀, i⟩)) hs
        (F.size_eq c₀) _ (κ.legIso hb' top)).trans (congrArg (tensorIso _ _) (funext fun i => by
          ext
          simp [legIso, transfer]))
    exact aux (key _) (key _) (κ₁.hom_comp_legIso c₀ hb) (κ.hom_comp_legIso c₀ hb')
  · rw [κ₁.hom_inserted c₁ h₁, κ.hom_inserted c h, ← Iso.trans_hom, ← Iso.trans_hom]
    refine congrArg Iso.hom (((tensorIso_trans (𝟭 C) rfl hs _ _).trans ?_).trans
      (tensorIso_trans (𝟭 C) hs rfl _ _).symm)
    refine congrArg (tensorIso _ _) (funext fun i => ?_)
    rw [κ.slotIso_eq h, κ₁.slotIso_eq h₁]
    ext
    simp [transfer]

end Two

end Refinement.ColouringIso

end FurtherTheorems.GraphHQFT.UprightGraph

end
