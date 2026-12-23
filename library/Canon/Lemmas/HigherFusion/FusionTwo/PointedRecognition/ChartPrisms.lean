/-
The prism axioms on charts and the equations between the coefficients.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.ChartAssociahedron
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.ChartTwoUnitors

/-!
# The prism axioms on charts

The 2-unitors of charts satisfy the two prism axioms. On shapes these relate the function of
four degrees of the pentagonator to the three functions of two degrees of the 2-unitors.

## Main definitions and results

* `HigherFusion.IsSimpleGroup.CoherentLifts.chartTwoUnitors`: the 2-unitors on charts.
* `HigherFusion.IsSimpleGroup.CoherentLifts.chartOmega_unit₂`,
  `HigherFusion.IsSimpleGroup.CoherentLifts.chartOmega_unit₃`: the equations.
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

namespace GradedTwoVect

/-- The prism axiom for `A, I, C, D` at points. -/
theorem eq_of_unitPrism₂ {ω : (Fin 4 → G) → kˣ} {l m r : G → G → kˣ}
    (H : (scalarTwoUnitors l m r).UnitPrism₂ (pentagonator ω)) (a c d : G) :
    l c d * ω ![a, 1, c, d] * (m a (c * d))⁻¹ = (m a c)⁻¹ := by
  have h := H (point a) (point c) (point d)
  simp only [bicategoricalComp, BicategoricalCoherence.iso, pentagonator, scalarTwoUnitors,
    TwoUnitors.leftApp, TwoUnitors.middleApp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorHomIso_hom, tensorHomIso_inv, tensorIdIso_eq,
    tensorator_eq, assocNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq,
    id_eq_monoHom, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
    monoHom_comp] at h
  have h' := coefficient_eq_of_monoHom_eq _ _ _
    (injective_src_comp Function.injective_id Function.injective_id) h
    (Meet.mk (Meet.mk ((((), ()), ()), ()) (((), ((), ())), ()) rfl)
      ((), (((), ()), ())) rfl)
  simp only [Units.val_one, inv_one, one_mul, mul_one] at h'
  refine Units.ext ?_
  simp only [Units.val_mul, mul_assoc] at h' ⊢
  exact h'

/-- The prism axiom for `A, B, I, D` at points. -/
theorem eq_of_unitPrism₃ {ω : (Fin 4 → G) → kˣ} {l m r : G → G → kˣ}
    (H : (scalarTwoUnitors l m r).UnitPrism₃ (pentagonator ω)) (a b d : G) :
    m b d * ω ![a, b, 1, d] = (r a b)⁻¹ * m (a * b) d := by
  have h := H (point a) (point b) (point d)
  simp only [bicategoricalComp, BicategoricalCoherence.iso, pentagonator, scalarTwoUnitors,
    TwoUnitors.middleApp, TwoUnitors.rightApp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorHomIso_hom, tensorHomIso_inv, tensorIdIso_eq,
    tensorator_eq, assocNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq,
    id_eq_monoHom, whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom,
    monoHom_comp] at h
  have h' := coefficient_eq_of_monoHom_eq _ _ _
    (injective_src_comp (injective_src_comp Function.injective_id Function.injective_id)
      Function.injective_id) h
    (Meet.mk (Meet.mk ((((), ()), ()), ()) (((), ((), ())), ()) rfl)
      ((), (((), ()), ())) rfl)
  simp only [Units.val_one, inv_one, one_mul, mul_one] at h'
  refine Units.ext ?_
  simp only [Units.val_mul] at h' ⊢
  exact h'

end GradedTwoVect

namespace IsSimpleGroup.CoherentLifts

variable {hS : IsSimpleGroup k MD X} {hM : MD.IsLinear k} (L : hS.CoherentLifts hM)

/-- The coefficient of `λ` on shapes. -/
def chartLambda : G → G → kˣ := L.exists_isOver_lambda.choose

/-- The coefficient of `μ` on shapes. -/
def chartMu : G → G → kˣ := L.exists_isOver_mu.choose

/-- The coefficient of `ρ` on shapes. -/
def chartRho : G → G → kˣ := L.exists_isOver_rho.choose

/-- The 2-unitors on charts. -/
@[implicit_reducible]
def chartTwoUnitors : TwoUnitors L.chartTensorUnit where
  lambda A B := Chart.isoMk (MD.twoUnitors.lambda A.obj B.obj)
    ((scalarTwoUnitors L.chartLambda 1 1).lambda A.shape B.shape)
    (L.exists_isOver_lambda.choose_spec A B)
  lambda_naturality f g := Chart.Cell.ext_shape
    ((scalarTwoUnitors L.chartLambda 1 1).lambda_naturality f.shape g.shape)
  mu A B := Chart.isoMk (MD.twoUnitors.mu A.obj B.obj)
    ((scalarTwoUnitors 1 L.chartMu 1).mu A.shape B.shape) (L.exists_isOver_mu.choose_spec A B)
  mu_naturality f g := Chart.Cell.ext_shape
    ((scalarTwoUnitors 1 L.chartMu 1).mu_naturality f.shape g.shape)
  rho A B := Chart.isoMk (MD.twoUnitors.rho A.obj B.obj)
    ((scalarTwoUnitors 1 1 L.chartRho).rho A.shape B.shape) (L.exists_isOver_rho.choose_spec A B)
  rho_naturality f g := Chart.Cell.ext_shape
    ((scalarTwoUnitors 1 1 L.chartRho).rho_naturality f.shape g.shape)

theorem chartTwoUnitors_unitPrism₂ : L.chartTwoUnitors.UnitPrism₂ L.chartPentagonator :=
  fun A C E => Chart.Cell.ext_hom hS.isSimpleFamily (MD.unitPrism₂ A.obj C.obj E.obj)

theorem chartTwoUnitors_unitPrism₃ : L.chartTwoUnitors.UnitPrism₃ L.chartPentagonator :=
  fun A B E => Chart.Cell.ext_hom hS.isSimpleFamily (MD.unitPrism₃ A.obj B.obj E.obj)

/-- The prism axiom for `A, I, C, D` on shapes. -/
theorem scalarTwoUnitors_unitPrism₂ :
    (scalarTwoUnitors L.chartLambda L.chartMu L.chartRho).UnitPrism₂
      (GradedTwoVect.pentagonator L.chartOmega) := fun A C E =>
  congrArg Chart.Cell.shape (L.chartTwoUnitors_unitPrism₂ (hS.shapeChart A) (hS.shapeChart C)
    (hS.shapeChart E))

/-- The prism axiom for `A, B, I, D` on shapes. -/
theorem scalarTwoUnitors_unitPrism₃ :
    (scalarTwoUnitors L.chartLambda L.chartMu L.chartRho).UnitPrism₃
      (GradedTwoVect.pentagonator L.chartOmega) := fun A B E =>
  congrArg Chart.Cell.shape (L.chartTwoUnitors_unitPrism₃ (hS.shapeChart A) (hS.shapeChart B)
    (hS.shapeChart E))

/-- The pentagonator coefficient with second entry `1`. -/
theorem chartOmega_unit₂ (a c d : G) :
    L.chartLambda c d * L.chartOmega ![a, 1, c, d] * (L.chartMu a (c * d))⁻¹ =
      (L.chartMu a c)⁻¹ :=
  eq_of_unitPrism₂ L.scalarTwoUnitors_unitPrism₂ a c d

/-- The pentagonator coefficient with third entry `1`. -/
theorem chartOmega_unit₃ (a b d : G) :
    L.chartMu b d * L.chartOmega ![a, b, 1, d] = (L.chartRho a b)⁻¹ * L.chartMu (a * b) d :=
  eq_of_unitPrism₃ L.scalarTwoUnitors_unitPrism₃ a b d

end IsSimpleGroup.CoherentLifts

end HigherFusion

end
