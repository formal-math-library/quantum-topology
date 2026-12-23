/-
The unit with its unitors on charts.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.ChartAssociator
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.InverseLift

/-!
# The unit on charts

The inverse of the right unitor lifts to charts so that the unit, the counit and the naturality
squares are cells. So charts have a unit whose right unitor, with its inverse, lies over those
of the bicategory and of graded 2-vector spaces.

## Main definitions and results

* `HigherFusion.IsSimpleGroup.CoherentLifts.exists_rightInvLift`: the lifts of the inverse.
* `HigherFusion.IsSimpleGroup.CoherentLifts.chartTensorUnit`: the unit on charts.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion

open GradedTwoVect

variable {D : Type u} [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] {MD : MonoidalBicategory D}
  {G : Type} [Group G] {X : G → D}

namespace IsSimpleGroup.CoherentLifts

variable {hS : IsSimpleGroup k MD X} {hM : MD.IsLinear k} (L : hS.CoherentLifts hM)

/-- The inverse of the right unitor has lifts for which the unit, the counit and the naturality
squares are cells. -/
theorem exists_rightInvLift :
    ∃ r : ∀ a : Chart k X, Chart.LiftOver (A := a) (B := (hS.rightUnitFunctor hM).obj a)
        (MD.tensorUnit.rInvApp a.obj) ((tensorUnit k G).rInvApp a.shape),
      (∀ a, Chart.IsOver ((r a).lift ≫ L.rightTrans.app a) (𝟙 a)
          (MD.tensorUnit.rCounitIso a.obj).hom ((tensorUnit k G).rCounitIso a.shape).hom ∧
        Chart.IsOver (𝟙 _) (L.rightTrans.app a ≫ (r a).lift)
          (MD.tensorUnit.rUnitIso a.obj).inv ((tensorUnit k G).rUnitIso a.shape).inv) ∧
      ∀ {a b : Chart k X} (f : a ⟶ b),
        Chart.IsOver (f ≫ (r b).lift) ((r a).lift ≫ (hS.rightUnitFunctor hM).map f)
          (MD.tensorUnit.rightUnitor.inv.naturality f.hom).hom
          ((tensorUnit k G).rightUnitor.inv.naturality f.shape).hom := by
  choose r hε hη using fun a : Chart k X => Chart.exists_liftOver_inverse hS.isSimpleFamily
    (L.rightTrans.app a) (MD.tensorUnit.rInvApp a.obj) ((tensorUnit k G).rInvApp a.shape)
    (MD.tensorUnit.rUnitIso a.obj).symm (MD.tensorUnit.rCounitIso a.obj)
    ((tensorUnit k G).rUnitIso a.shape).symm ((tensorUnit k G).rCounitIso a.shape)
    (congrArg (fun m => m.as.app a.obj) MD.tensorUnit.rightUnitor.left_triangle_hom)
    (congrArg (fun m => m.as.app a.shape) (tensorUnit k G).rightUnitor.left_triangle_hom)
  refine ⟨r, fun a => ⟨hε a, hη a⟩, fun {a b} f => ?_⟩
  obtain ⟨τ, hτ⟩ := Chart.Cell.exists_of_hom hS.isSimpleFamily
    (f ≫ (r b).lift) ((r a).lift ≫ (hS.rightUnitFunctor hM).map f)
    (MD.tensorUnit.rightUnitor.inv.naturality f.hom).hom
  suffices hs : Chart.Cell.shape τ = ((tensorUnit k G).rightUnitor.inv.naturality f.shape).hom by
    rw [← hτ, ← hs]
    exact τ.over
  let εc := fun c : Chart k X => (⟨_, _, hε c⟩ : (r c).lift ≫ L.rightTrans.app c ⟶ 𝟙 c)
  have h : f ◁ εc b ≫ ((ρ_ f).hom ≫ (λ_ f).inv) =
      ((α_ _ _ _).inv ≫ τ ▷ L.rightTrans.app b ≫ (α_ _ _ _).hom ≫
        (r a).lift ◁ (L.rightTrans.naturality f).hom ≫ (α_ _ _ _).inv) ≫ εc a ▷ f :=
    Chart.Cell.ext_hom hS.isSimpleFamily (by
      change _ = (_ ≫ Chart.Cell.hom τ ▷ _ ≫ _) ≫ _
      rw [hτ]
      exact MD.tensorUnit.rightUnitor.counit.hom.as.naturality f.hom)
  have h' := congrArg Chart.Cell.shape h
  have h₀ := (tensorUnit k G).rightUnitor.counit.hom.as.naturality f.shape
  have e := h'.symm.trans h₀
  change ((α_ _ _ _).inv ≫ Chart.Cell.shape τ ▷ (tensorUnit k G).rApp b.shape ≫ (α_ _ _ _).hom ≫
      (tensorUnit k G).rInvApp a.shape ◁ ((tensorUnit k G).rNat f.shape).hom ≫ (α_ _ _ _).inv) ≫
        ((tensorUnit k G).rCounitIso a.shape).hom ▷ f.shape =
    ((α_ _ _ _).inv ≫ ((tensorUnit k G).rightUnitor.inv.naturality f.shape).hom ▷
        (tensorUnit k G).rApp b.shape ≫
      (α_ _ _ _).hom ≫ (tensorUnit k G).rInvApp a.shape ◁ ((tensorUnit k G).rNat f.shape).hom ≫
          (α_ _ _ _).inv) ≫
        ((tensorUnit k G).rCounitIso a.shape).hom ▷ f.shape at e
  exact (postcompEquivalenceOfIso ((tensorUnit k G).rUnitIso b.shape).symm
      ((tensorUnit k G).rCounitIso b.shape)
    a.shape).functor.map_injective
      ((cancel_mono ((α_ _ _ _).hom ≫
        (tensorUnit k G).rInvApp a.shape ◁ ((tensorUnit k G).rNat f.shape).hom ≫ (α_ _ _ _).inv)).1
          ((cancel_epi (α_ _ _ _).inv).1
            ((cancel_mono (((tensorUnit k G).rCounitIso a.shape).hom ▷ f.shape)).1 e)))

/-- The right unitor on charts with its adjoint inverse. -/
@[implicit_reducible]
def chartRightUnitor :
    Bicategory.Equivalence (hS.rightUnitFunctor hM) (Pseudofunctor.id (Chart k X)) where
  hom := L.rightTrans
  inv :=
    { app := fun a => (L.exists_rightInvLift.choose a).lift
      naturality := fun f => Chart.isoMk (MD.tensorUnit.rightUnitor.inv.naturality f.hom)
        ((tensorUnit k G).rightUnitor.inv.naturality f.shape) (L.exists_rightInvLift.choose_spec.2
            f)
      naturality_naturality := fun {_ _ f g} η => Chart.Cell.ext_shape
        ((tensorUnit k G).rightUnitor.inv.naturality_naturality (f := f.shape) (g := g.shape)
            η.shape)
      naturality_id := fun a => Chart.Cell.ext_shape
        ((tensorUnit k G).rightUnitor.inv.naturality_id a.shape)
      naturality_comp := fun f g => Chart.Cell.ext_shape
        ((tensorUnit k G).rightUnitor.inv.naturality_comp f.shape g.shape) }
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun a => Chart.isoMk (MD.tensorUnit.rUnitIso a.obj).symm ((tensorUnit k G).rUnitIso
        a.shape).symm
      (L.exists_rightInvLift.choose_spec.1 a).2)
    fun f => Chart.Cell.ext_shape ((tensorUnit k G).rightUnitor.unit.hom.as.naturality f.shape)
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun a => Chart.isoMk (MD.tensorUnit.rCounitIso a.obj) ((tensorUnit k G).rCounitIso a.shape)
      (L.exists_rightInvLift.choose_spec.1 a).1)
    fun f => Chart.Cell.ext_shape ((tensorUnit k G).rightUnitor.counit.hom.as.naturality f.shape)
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun a =>
    Chart.Cell.ext_shape
      (congrArg (fun m => m.as.app a.shape) (tensorUnit k G).rightUnitor.left_triangle_hom))

theorem isEquivalence_leftTrans : Bicategory.IsEquivalence L.leftTrans :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun a =>
    Chart.isEquivalence_of_hom hS.isSimpleFamily (isEquivalence_lApp a.obj)

/-- The unit chart with its unitors. -/
@[implicit_reducible]
def chartTensorUnit : TensorUnit L.chartAssociator where
  unit := hS.unitChart
  leftUnitor := Bicategory.Equivalence.mkOfAdjointifyCounit (f := L.leftTrans)
    L.isEquivalence_leftTrans.choose_spec.1.some L.isEquivalence_leftTrans.choose_spec.2.some
  rightUnitor := L.chartRightUnitor

end IsSimpleGroup.CoherentLifts

end HigherFusion

end
