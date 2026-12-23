/-
The monoidal homomorphism from twisted graded 2-vector spaces.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Comparison

/-!
# The monoidal homomorphism of a simple group

The objects of charts of given shapes form a monoidal homomorphism from graded 2-vector spaces,
twisted by the cocycle of normalised coherent lifts, to the monoidal 2-category.

## Main definitions

* `HigherFusion.IsSimpleGroup.CoherentLifts.homomorphism`: the homomorphism.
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

variable (hS) in
/-- The pseudofunctor to the 2-category. -/
abbrev objFunctor : GradedTwoVect k G ⥤ᵖ D :=
  Chart.projectFunctor hS.shapeFunctor

/-- The comparison of tensor products in the 2-category. -/
@[implicit_reducible]
def objComparison :
    (Pseudofunctor.prod (objFunctor hS) (objFunctor hS)).comp MD.tensor ⟶
      (tensorAssociator k G).tensor.comp (objFunctor hS) where
  app P := (L.shapeComparison.app P).hom
  naturality f := Chart.homIso (L.shapeComparison.naturality f)
  naturality_naturality η := congrArg Chart.Cell.hom (L.shapeComparison.naturality_naturality η)
  naturality_id P := congrArg Chart.Cell.hom (L.shapeComparison.naturality_id P)
  naturality_comp f g := congrArg Chart.Cell.hom (L.shapeComparison.naturality_comp f g)

theorem isEquivalence_objComparison : Bicategory.IsEquivalence L.objComparison :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun _ =>
    Chart.isEquivalence_shapeLift hS.isSimpleFamily (ψ := 𝟙 _) (λ_ _).symm (λ_ _)

theorem isEquivalence_objUnit : Bicategory.IsEquivalence L.shapeUnit.hom :=
  Chart.isEquivalence_shapeLift hS.isSimpleFamily (ψ := 𝟙 _) (λ_ _).symm (λ_ _)

/-- The comparison cells in the 2-category are natural. -/
theorem objAssocCell_natural :
    TensorComparison.AssocCellNatural L.objComparison
      (fun A B C => Chart.homIso (L.shapeAssocCell A B C)) := fun f g h =>
  congrArg Chart.Cell.hom (L.shapeAssocCell_natural f g h)

/-- The left side of (HTA1) in the 2-category lies under that on charts. -/
theorem hta1Left_eq (A B C E : GradedTwoVect k G) :
    TensorComparison.hta1Left L.objComparison (fun A B C => Chart.homIso (L.shapeAssocCell A B C))
        MD.pentagonator A B C E =
      Chart.Cell.hom (TensorComparison.hta1Left L.shapeComparison L.shapeAssocCell
        L.chartPentagonator A B C E) := by
  unfold TensorComparison.hta1Left
  rfl

/-- The right side of (HTA1) in the 2-category lies under that on charts. -/
theorem hta1Right_eq (A B C E : GradedTwoVect k G) :
    TensorComparison.hta1Right L.objComparison (fun A B C => Chart.homIso (L.shapeAssocCell A B C))
        (GradedTwoVect.pentagonator L.chartOmega) A B C E =
      Chart.Cell.hom (TensorComparison.hta1Right L.shapeComparison L.shapeAssocCell
        (GradedTwoVect.pentagonator L.chartOmega) A B C E) := by
  unfold TensorComparison.hta1Right
  rfl

/-- The right side of (HTA2) in the 2-category lies under that on charts. -/
theorem hta2Right_eq (A B : GradedTwoVect k G) :
    TensorComparison.hta2Right L.objComparison (GradedTwoVect.twoUnitors k G) A B =
      Chart.Cell.hom (TensorComparison.hta2Right L.shapeComparison
        (GradedTwoVect.twoUnitors k G) A B) := by
  unfold TensorComparison.hta2Right
  rfl

variable (hl : ∀ a b : G, L.chartLambda a b = 1) (hm : ∀ a b : G, L.chartMu a b = 1)
  (hr : ∀ a b : G, L.chartRho a b = 1)

/-- The left side of (HTA2) in the 2-category lies under that on charts. -/
theorem hta2Left_eq (A B : GradedTwoVect k G) :
    TensorComparison.hta2Left (U := tensorUnit k G) (U' := MD.tensorUnit) L.objComparison
        L.shapeUnit.hom
        (fun A B C => Chart.homIso (L.shapeAssocCell A B C))
        (fun A => Chart.homIso (L.shapeLeftCell A)) (fun A => Chart.homIso (L.shapeRightCell A))
        MD.twoUnitors A B =
      Chart.Cell.hom (TensorComparison.hta2Left L.shapeComparison L.shapeUnit L.shapeAssocCell
        L.shapeLeftCell L.shapeRightCell (L.normalTwoUnitors hl hm hr) A B) := by
  unfold TensorComparison.hta2Left
  rfl

/-- The monoidal homomorphism from twisted graded 2-vector spaces. -/
def homomorphism :
    MonoidalHomomorphism
      (GradedTwoVect.monoidal L.chartOmega (L.isNormalizedCocycle_chartOmega hl hm hr)) MD where
  toPseudofunctor := objFunctor hS
  χ := Bicategory.Equivalence.mkOfAdjointifyCounit (f := L.objComparison)
    L.isEquivalence_objComparison.choose_spec.1.some
    L.isEquivalence_objComparison.choose_spec.2.some
  ι := Bicategory.Equivalence.mkOfAdjointifyCounit (f := L.shapeUnit.hom)
    L.isEquivalence_objUnit.choose_spec.1.some L.isEquivalence_objUnit.choose_spec.2.some
  ω A B C := Chart.homIso (L.shapeAssocCell A B C)
  ω_naturality f g h := L.objAssocCell_natural f g h
  γ A := Chart.homIso (L.shapeLeftCell A)
  γ_naturality f := congrArg Chart.Cell.hom (L.shapeLeftCell_natural f)
  δ A := Chart.homIso (L.shapeRightCell A)
  δ_naturality f := congrArg Chart.Cell.hom (L.shapeRightCell_natural f)
  hta1 A B C E := (L.hta1Left_eq A B C E).trans ((congrArg Chart.Cell.hom
    (L.shape_hta1 (L.isNormalizedCocycle_chartOmega hl hm hr) A B C E)).trans
      (L.hta1Right_eq A B C E).symm)
  hta2 A B := (L.hta2Left_eq hl hm hr A B).trans ((congrArg Chart.Cell.hom
    (L.shape_hta2 hl hm hr (L.isNormalizedCocycle_chartOmega hl hm hr) A B)).trans
      (L.hta2Right_eq A B).symm)

end IsSimpleGroup.CoherentLifts

end HigherFusion

end
