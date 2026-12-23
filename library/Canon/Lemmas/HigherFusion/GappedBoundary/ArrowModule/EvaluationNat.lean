/-
Evaluation at a generator, composition and the right action, as comparisons of functors.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.RegularHom
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Composition under evaluation at a generator

For a `Vect`–`C` bimodule category `M` free on an object, composition with endofunctors of `M` is,
naturally in both variables, the action of `C` on values; on endofunctors of `M` it is the tensor
product of `C` in the opposite order.  In a bicategory the endomorphisms of an object act on its
1-morphisms by composition.

* `HigherFusion.ArrowModule.precompAction`: the action by composition.
* `HigherFusion.ArrowModule.evalCompNatIso`, `HigherFusion.ArrowModule.coordCompNatIso`: the two
  comparisons.
-/

open CategoryTheory TensorCat MonoidalOpposite

noncomputable section

namespace HigherFusion.ArrowModule

universe w₂ v₂ u₂ w

section Bicat

open Bicategory

variable {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- The endomorphisms of `x`, in the opposite order, act on the 1-morphisms out of `x` from the
right by composition. -/
@[reducible]
def precompAction (x y : B) : MonoidalCategory.MonoidalRightAction (EndMonoidal x)ᴹᵒᵖ (x ⟶ y) where
  actionObj m a := a.unmop ≫ m
  actionHomLeft f a := a.unmop ◁ f
  actionHomRight m _ _ g := g.unmop ▷ m
  actionAssocIso m a b := α_ b.unmop a.unmop m
  actionUnitIso m := λ_ m
  actionHom_def _ _ := rfl
  actionHomRight_id a m := id_whiskerRight a.unmop m
  id_actionHomLeft a m := whiskerLeft_id a.unmop m
  actionHom_comp f₁ f₂ g₁ g₂ := by
    change _ ◁ (f₁ ≫ f₂) ≫ (g₁.unmop ≫ g₂.unmop) ▷ _ =
      (_ ◁ f₁ ≫ g₁.unmop ▷ _) ≫ _ ◁ f₂ ≫ g₂.unmop ▷ _
    simp [Bicategory.whisker_exchange_assoc]
  actionAssocIso_hom_naturality f g h := by
    change (_ ◁ f ≫ (h.unmop ▷ _ ≫ _ ◁ g.unmop) ▷ _) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ _ ◁ (_ ◁ f ≫ g.unmop ▷ _) ≫ h.unmop ▷ _
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whisker_assoc,
      Iso.inv_hom_id_assoc, associator_naturality_right_assoc, associator_naturality_left,
      ← whisker_exchange]
  actionUnitIso_hom_naturality f := (leftUnitor_naturality f).symm
  actionHomRight_whiskerRight g a m := by
    change (a.unmop ◁ g.unmop) ▷ m = (α_ _ _ _).hom ≫ a.unmop ◁ (g.unmop ▷ m) ≫ (α_ _ _ _).inv
    simp
  whiskerRight_actionHomLeft a _ _ g m := by
    change (g.unmop ▷ a.unmop) ▷ m = (α_ _ _ _).hom ≫ g.unmop ▷ (a.unmop ≫ m) ≫ (α_ _ _ _).inv
    simp
  actionHom_associator a b c m := by
    change (α_ c.unmop b.unmop a.unmop).inv ▷ m ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).hom =
      (α_ c.unmop (b.unmop ≫ a.unmop) m).hom ≫ c.unmop ◁ (α_ _ _ _).hom
    simp
  actionHom_leftUnitor a m := by
    change (ρ_ a.unmop).hom ▷ m = (α_ _ _ _).hom ≫ a.unmop ◁ (λ_ m).hom
    simp
  actionHom_rightUnitor a m := by
    change (λ_ a.unmop).hom ▷ m = (α_ _ _ _).hom ≫ (λ_ (a.unmop ≫ m)).hom
    simp

variable (x y : B)

attribute [local instance] precompAction

/-- The action by composition is composition. -/
def precompActionNatIso :
    (mopFunctor (EndMonoidal x)).prod (𝟭 (x ⟶ y)) ⋙
        Functor.uncurry.obj
          (MonoidalCategory.MonoidalRightAction.curriedAction (EndMonoidal x)ᴹᵒᵖ (x ⟶ y)) ≅
      Functor.uncurry.obj (Bicategory.precomposing x x y) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

end Bicat

open MonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {M : FinBimodCat k (FinTensorCat.vect k) C} (N : FinBimodCat k (FinTensorCat.vect k) C)
  (o : M.carrier) [(orbit o).IsEquivalence]

/-- Composition with endofunctors is, naturally, the action on values. -/
def evalCompNatIso :
    Functor.uncurry.obj (Bicategory.precomposing M M N) ⋙ evalAt N o ≅
      (endCoord o).prod (evalAt N o) ⋙
        Functor.uncurry.obj (MonoidalRightAction.curriedAction C.carrier N.carrier) :=
  NatIso.ofComponents (fun p => evalCompIso o p.1 p.2) fun {p _} u =>
    (evalCompIso_naturality o u.1 u.2).trans
      (congrArg ((evalCompIso o p.1 p.2).hom ≫ ·) (MonoidalRightAction.action_exchange ..).symm)

/-- An endofunctor of `M` has as value the orbit of its coordinate. -/
def evalIso : endCoord o ⋙ orbit o ≅ evalAt M o :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (orbit o).asEquivalence.counitIso ≪≫
    Functor.rightUnitor _

/-- Acting on an orbit is acting by the tensor product. -/
def orbitActIso :
    (𝟭 C.carrier).prod (orbit o) ⋙
        Functor.uncurry.obj (MonoidalRightAction.curriedAction C.carrier M.carrier) ≅
      CategoryTheory.Prod.swap C.carrier C.carrier ⋙ tensor C.carrier ⋙ orbit o :=
  NatIso.ofComponents (fun p => (αᵣ o p.2 p.1).symm) fun {p q} u => by
    change ((o ⊙ᵣ p.2) ⊴ᵣ u.1 ≫ (o ⊴ᵣ u.2) ⊵ᵣ q.1) ≫ (αᵣ o q.2 q.1).inv =
      (αᵣ o p.2 p.1).inv ≫ o ⊴ᵣ (u.2 ⊗ₘ u.1)
    rw [MonoidalRightAction.action_exchange, MonoidalCategory.tensorHom_def,
      MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHomRight_whiskerRight,
      MonoidalRightAction.whiskerRight_actionHomLeft]
    simp

/-- On endofunctors composition is the tensor product in the opposite order. -/
def coordCompNatIso :
    Functor.uncurry.obj (Bicategory.precomposing M M M) ⋙ endCoord o ≅
      (endCoord o).prod (endCoord o) ⋙ CategoryTheory.Prod.swap C.carrier C.carrier ⋙
        tensor C.carrier :=
  Functor.fullyFaithfulCancelRight (orbit o) <|
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (evalIso o) ≪≫ evalCompNatIso M o ≪≫
      Functor.isoWhiskerRight (NatIso.prod (Iso.refl (endCoord o)) (evalIso o).symm) _ ≪≫
      NatIso.ofComponents (fun p => (orbitActIso o).app
          ((endCoord o).obj p.1, (endCoord o).obj p.2))
        (fun {_ _} u => (orbitActIso o).hom.naturality
          ((endCoord o).map u.1 ×ₘ (endCoord o).map u.2))

end HigherFusion.ArrowModule
