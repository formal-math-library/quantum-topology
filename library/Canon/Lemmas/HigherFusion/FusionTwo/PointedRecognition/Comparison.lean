/-
The monoidal comparison cells of the charts of given shapes.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Normalise
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.ShapeLift

/-!
# Comparison cells on charts

Over the identity monoidal homomorphism of graded 2-vector spaces lie comparison cells of the
pseudofunctor of charts of given shapes. They satisfy the axioms of a monoidal homomorphism, as
a cell is determined by its natural transformation.

## Main definitions and results

* `HigherFusion.IsSimpleGroup.CoherentLifts.shapeComparison`: the comparison of tensor products.
* `HigherFusion.IsSimpleGroup.CoherentLifts.shape_hta1`,
  `HigherFusion.IsSimpleGroup.CoherentLifts.shape_hta2`: the two axioms.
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

/-- The lift of the identity between the two charts over a product of shapes. -/
@[implicit_reducible]
def shapeComparison : (Pseudofunctor.prod hS.shapeFunctor hS.shapeFunctor).comp
    L.chartAssociator.tensor ⟶ (tensorAssociator k G).tensor.comp hS.shapeFunctor where
  app P := Chart.shapeLift (hS.tensorChart hM (hS.shapeChart P.1) (hS.shapeChart P.2))
    (hS.shapeChart (GradedTwoVect.tensorObj P.1 P.2)) (𝟙 _)
  naturality f := Chart.Cell.isoOfShape hS.isSimpleFamily _ _
    (ρ_ ((SymBicatId.lhs (tensorAssociator k G)).map f) ≪≫
        (λ_ ((SymBicatId.rhs (tensorAssociator k G)).map f)).symm)
  naturality_naturality η := Chart.Cell.ext_shape
    (SymBicatId.law_chiHom_naturality_naturality (S := tensorAssociator k G) η)
  naturality_id P := Chart.Cell.ext_shape (SymBicatId.law_chiHom_naturality_id
      (S := tensorAssociator k G) P)
  naturality_comp f g := Chart.Cell.ext_shape
    (SymBicatId.law_chiHom_naturality_comp (S := tensorAssociator k G) f g)

/-- The lift of the identity between the two charts over the unit. -/
@[implicit_reducible]
def shapeUnit : L.chartTensorUnit.unit ⟶ hS.shapeFunctor.obj (tensorUnit k G).unit :=
  Chart.shapeLift hS.unitChart (hS.shapeChart (tensorUnit k G).unit) (𝟙 _)

/-- The associativity cells. -/
@[implicit_reducible]
def shapeAssocCell (A B C : GradedTwoVect k G) :
    TensorComparison.AssocCell L.shapeComparison A B C :=
  Chart.Cell.isoOfShape hS.isSimpleFamily _ _ (SymBicatId.omega (S := tensorAssociator k G) A B C)

/-- The left unit cells. -/
@[implicit_reducible]
def shapeLeftCell (A : GradedTwoVect k G) :
    TensorComparison.LeftUnitCell (U := tensorUnit k G) (U' := L.chartTensorUnit) L.shapeComparison
        L.shapeUnit A :=
  Chart.Cell.isoOfShape hS.isSimpleFamily _ _ (SymBicatId.gamma (U := tensorUnit k G) A)

/-- The right unit cells. -/
@[implicit_reducible]
def shapeRightCell (A : GradedTwoVect k G) :
    TensorComparison.RightUnitCell (U := tensorUnit k G) (U' := L.chartTensorUnit)
        L.shapeComparison L.shapeUnit A :=
  Chart.Cell.isoOfShape hS.isSimpleFamily _ _ (SymBicatId.delta (U := tensorUnit k G) A)

theorem shapeAssocCell_natural :
    TensorComparison.AssocCellNatural L.shapeComparison L.shapeAssocCell := fun f g h =>
  Chart.Cell.ext_shape (SymBicatId.law_omega_naturality (S := tensorAssociator k G) f g h)

theorem shapeLeftCell_natural :
    TensorComparison.LeftUnitCellNatural (U := tensorUnit k G) (U' := L.chartTensorUnit)
        L.shapeComparison L.shapeUnit
      L.shapeLeftCell := fun f =>
  Chart.Cell.ext_shape (SymBicatId.law_gamma_naturality (U := tensorUnit k G) f)

theorem shapeRightCell_natural :
    TensorComparison.RightUnitCellNatural (U := tensorUnit k G) (U' := L.chartTensorUnit)
        L.shapeComparison L.shapeUnit
      L.shapeRightCell := fun f =>
  Chart.Cell.ext_shape (SymBicatId.law_delta_naturality (U := tensorUnit k G) f)

variable (hl : ∀ a b : G, L.chartLambda a b = 1) (hm : ∀ a b : G, L.chartMu a b = 1)
  (hr : ∀ a b : G, L.chartRho a b = 1)

/-- The 2-unitors on charts over those of graded 2-vector spaces. -/
@[implicit_reducible]
def normalTwoUnitors : TwoUnitors L.chartTensorUnit where
  lambda A B := Chart.isoMk (MD.twoUnitors.lambda A.obj B.obj)
    ((GradedTwoVect.twoUnitors k G).lambda A.shape B.shape) fun g u => by
      have e : ((GradedTwoVect.twoUnitors k G).lambda A.shape B.shape).hom =
          ((scalarTwoUnitors L.chartLambda 1 1).lambda A.shape B.shape).hom :=
        monoHom_congr (hs := lambdaEquiv_src _ _) (ht := lambdaEquiv_tgt _ _)
            (hs' := lambdaEquiv_src _ _)
          (ht' := lambdaEquiv_tgt _ _) (fun _ => rfl)
          fun _ => (congrArg Units.val (hl _ _)).symm
      rw [e]
      exact L.exists_isOver_lambda.choose_spec A B g u
  lambda_naturality f g := Chart.Cell.ext_shape
    ((GradedTwoVect.twoUnitors k G).lambda_naturality f.shape g.shape)
  mu A B := Chart.isoMk (MD.twoUnitors.mu A.obj B.obj)
    ((GradedTwoVect.twoUnitors k G).mu A.shape B.shape) fun g u => by
      have e : ((GradedTwoVect.twoUnitors k G).mu A.shape B.shape).hom =
          ((scalarTwoUnitors 1 L.chartMu 1).mu A.shape B.shape).hom :=
        monoHom_congr (hs := muEquiv_src _ _) (ht := muEquiv_tgt _ _) (hs' := muEquiv_src _ _)
          (ht' := muEquiv_tgt _ _) (fun _ => rfl)
          fun _ => (congrArg Units.val (hm _ _)).symm
      rw [e]
      exact L.exists_isOver_mu.choose_spec A B g u
  mu_naturality f g := Chart.Cell.ext_shape
    ((GradedTwoVect.twoUnitors k G).mu_naturality f.shape g.shape)
  rho A B := Chart.isoMk (MD.twoUnitors.rho A.obj B.obj)
    ((GradedTwoVect.twoUnitors k G).rho A.shape B.shape) fun g u => by
      have e : ((GradedTwoVect.twoUnitors k G).rho A.shape B.shape).hom =
          ((scalarTwoUnitors 1 1 L.chartRho).rho A.shape B.shape).hom :=
        monoHom_congr (hs := rhoEquiv_src _ _) (ht := rhoEquiv_tgt _ _) (hs' := rhoEquiv_src _ _)
          (ht' := rhoEquiv_tgt _ _) (fun _ => rfl)
          fun _ => (congrArg Units.val (hr _ _)).symm
      rw [e]
      exact L.exists_isOver_rho.choose_spec A B g u
  rho_naturality f g := Chart.Cell.ext_shape
    ((GradedTwoVect.twoUnitors k G).rho_naturality f.shape g.shape)

/-- The comparison cells satisfy (HTA1). -/
theorem shape_hta1 (hω : IsNormalizedCocycle L.chartOmega) :
    TensorComparison.HTA1 L.shapeComparison L.shapeAssocCell
      (GradedTwoVect.pentagonator L.chartOmega) L.chartPentagonator := fun A B C E =>
  Chart.Cell.ext_shape
    (SymBicatId.monoidalId_hta1 (GradedTwoVect.monoidal L.chartOmega hω) A B C E)

/-- The comparison cells satisfy (HTA2). -/
theorem shape_hta2 (hω : IsNormalizedCocycle L.chartOmega) :
    TensorComparison.HTA2 L.shapeComparison L.shapeUnit L.shapeAssocCell L.shapeLeftCell
      L.shapeRightCell (GradedTwoVect.twoUnitors k G) (L.normalTwoUnitors hl hm hr) := fun A B =>
  Chart.Cell.ext_shape
    (SymBicatId.monoidalId_hta2 (GradedTwoVect.monoidal L.chartOmega hω) A B)

end IsSimpleGroup.CoherentLifts

end HigherFusion

end
