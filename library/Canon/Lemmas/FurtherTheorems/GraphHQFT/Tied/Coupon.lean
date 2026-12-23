/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Colouring

/-!
# The morphisms of coupons of coloured graphs without coupons that carry no arcs

## Main results

* `FurtherTheory.GraphHQFT.Colouring.hom_tied_comp`: corresponding morphisms of coupons correspond
  in the reduced graphs.
-/

open Set CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open GGraph

/-- A tensor product of isomorphisms between equal families of objects. -/
theorem tensorIso_comp_eqToHom {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : C ⥤ C)
    [F.Monoidal] {m n : ℕ} (h : m = n) {X X' : Fin m → C} {Y Y' : Fin n → C} (hX : X = X')
    (hY : Y = Y') {f : ∀ i, X i ≅ F.obj (Y (i.cast h))} {f' : ∀ i, X' i ≅ F.obj (Y' (i.cast h))}
    (hf : ∀ i, f i ≍ f' i) :
    (tensorIso F h f).hom ≫ F.map (eqToHom (congrArg tensorObj hY)) =
      eqToHom (congrArg tensorObj hX) ≫ (tensorIso F h f').hom := by
  subst hX hY
  obtain rfl : f = f' := funext fun i => eq_of_heq (hf i)
  simp

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {T : PointedEilenbergMacLaneOne G X x}

/-- Corresponding morphisms of coupons correspond in the reduced graphs. -/
theorem Colouring.hom_tied_comp {P Q : GGraph X x} (F : C ⥤ C) [F.Monoidal]
    (v : Colouring S T.fundamentalGroupEquiv P) (u : Colouring S T.fundamentalGroupEquiv Q)
    {q : (Q.tied T).Point} {c' : Fin (Q.tied T).graph.coupons} {γ' : (Q.tied T).Track q (.inr c')}
    {p : (P.tied T).Point} {c : Fin (P.tied T).graph.coupons} {γ : (P.tied T).Track p (.inr c)}
    {h : ∀ top, ((Q.tied T).graph.legs c' top).length = ((P.tied T).graph.legs c top).length}
    {e' : ∀ top i, signed ((((Q.tied T).graph.legs c' top).get i).2 != top)
      (u.tied.colour (leg γ' top i)) ≅ F.obj (signed ((((P.tied T).graph.legs c top).get
        (i.cast (h top))).2 != top) (v.tied.colour (leg γ top (i.cast (h top)))))}
    {e : ∀ top i, signed ((((Q.tied T).graph.legs c' top).get i).2 != top)
      (u.colour (leg (liftCoupon γ') top i)) ≅ F.obj (signed ((((P.tied T).graph.legs c top).get
        (i.cast (h top))).2 != top) (v.colour (leg (liftCoupon γ) top (i.cast (h top)))))}
    (he : ∀ top i, e' top i ≍ e top i)
    (H : u.hom (liftCoupon γ') ≫ (tensorIso F (h true) (e true)).hom =
      (tensorIso F (h false) (e false)).hom ≫ F.map (v.hom (liftCoupon γ))) :
    u.tied.hom γ' ≫ (tensorIso F (h true) (e' true)).hom =
      (tensorIso F (h false) (e' false)).hom ≫ F.map (v.tied.hom γ) := by
  have key : ∀ top, (tensorIso F (h top) (e' top)).hom ≫ F.map (eqToHom (v.base_tied γ top)) =
      eqToHom (u.base_tied γ' top) ≫ (tensorIso F (h top) (e top)).hom := fun top =>
    tensorIso_comp_eqToHom F (h top) (funext (u.signed_tied γ' top)) (funext (v.signed_tied γ top))
      (he top)
  exact comp_eq_comp_of_eqToHom (v.base_tied γ false) (v.base_tied γ true) (u.base_tied γ' false)
    (u.base_tied γ' true) (key false) (key true) H

end FurtherTheory.GraphHQFT
