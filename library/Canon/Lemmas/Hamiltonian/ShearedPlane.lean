/-
The additive group acting on the symplectic plane by shears.
-/
import Canon.Lemmas.Hamiltonian.Level
import Canon.Lemmas.Hopf.AdditiveGroupCoordinate
import Mathlib.RingTheory.Smooth.Basic

/-!
# The sheared plane

The additive group moves the plane with `{x, y} = 1` by the shears `t ∙ (x, y) = (x + t y, y)`;
the comoment map sends the generator of the Lie algebra to `y² / 2`.

## Main definitions

* `HamiltonianWitness.additiveGroup`: the group `𝔾_a` over `ℂ`.
* `HamiltonianWitness.additiveAction`: the Hamiltonian action on the plane.
-/

noncomputable section

open Coalgebra TensorProduct HopfAlgebra MvPolynomial

namespace HamiltonianWitness

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra

/-- The additive group over `ℂ`. -/
def additiveGroup : ComplexAlgebraicGroup where
  functions := Polynomial ℂ

/-- The functions on the additive group are smooth. -/
theorem smooth_additiveGroup : Algebra.Smooth ℂ additiveGroup.functions :=
  (⟨inferInstance, inferInstance⟩ : Algebra.Smooth ℂ (Polynomial ℂ))

/-- The coordinate of the additive group. -/
def coordinate : additiveGroup.functions := (Polynomial.X : Polynomial ℂ)

/-- The coordinate is primitive. -/
theorem comul_coordinate :
    comul (R := ℂ) coordinate = coordinate ⊗ₜ[ℂ] (1 : additiveGroup.functions) + 1 ⊗ₜ coordinate :=
  HopfPoint.AdditiveGroup.comul_X ℂ

/-- The coordinate vanishes at the unit. -/
theorem counit_coordinate : counit (R := ℂ) coordinate = 0 :=
  HopfPoint.AdditiveGroup.counit_X ℂ

/-- The tangent vector along the coordinate. -/
theorem exists_tangent_coordinate : ∃ ξ : additiveGroup.LieAlg,
    PointDerivation.toForm ℂ _ ξ coordinate = 1 := by
  let E : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval 0
  let F : Polynomial ℂ →ₗ[ℂ] ℂ := E.toLinearMap ∘ₗ Polynomial.derivative
  have hE : ∀ a : Polynomial ℂ, counit (R := ℂ) a = E a := fun a ↦
    DFunLike.congr_fun (Polynomial.algHom_ext (f := Bialgebra.counitAlgHom ℂ (Polynomial ℂ))
      (g := E) (by simp [E, HopfPoint.AdditiveGroup.counit_X])) a
  have hF : ∀ u w, F (u * w) = counit (R := ℂ) u * F w + F u * counit (R := ℂ) w := fun u w ↦ by
    simp [F, hE, Polynomial.derivative_mul, add_comm]
  refine ⟨PointDerivation.mk (H := additiveGroup.functions) F hF, ?_⟩
  change F Polynomial.X = 1
  simp [F]

/-- The adjoint action does not move the value of a tangent vector at the coordinate. -/
theorem adjoint_coordinate (g : additiveGroup.Point) (ξ : additiveGroup.LieAlg) :
    PointDerivation.toForm ℂ _ (PointDerivation.adjoint g ξ) coordinate =
      PointDerivation.toForm ℂ _ ξ coordinate := by
  have hR : ∀ h : additiveGroup.Point, rightShift h coordinate = coordinate + h coordinate • 1 :=
    fun h ↦ by simp [rightShift, comul_coordinate]
  have hL : ∀ h : additiveGroup.Point, leftShift h coordinate = h coordinate • 1 + coordinate :=
    fun h ↦ by simp [leftShift, comul_coordinate]
  rw [PointDerivation.adjoint_apply, pointConjugation, AlgHom.comp_apply, hR, map_add, map_smul,
    map_one, hL, map_add, map_add, map_smul, map_smul, PointDerivation.toForm_one]
  simp

/-- The coaction `x ↦ x ⊗ 1 - y ⊗ t`, `y ↦ y ⊗ 1` on the plane. -/
def additiveCoact : PoissonPlane.Plane ℂ →ₐ[ℂ] PoissonPlane.Plane ℂ ⊗[ℂ] additiveGroup.functions :=
  aeval ![X 0 ⊗ₜ 1 - X 1 ⊗ₜ coordinate, X 1 ⊗ₜ 1]

/-- The coaction on the first coordinate. -/
theorem additiveCoact_X_zero : additiveCoact (X 0) = X 0 ⊗ₜ 1 - X 1 ⊗ₜ coordinate := by
  simp [additiveCoact]

/-- The coaction on the second coordinate. -/
theorem additiveCoact_X_one : additiveCoact (X 1) = X 1 ⊗ₜ 1 := by simp [additiveCoact]

/-- The comodule of the additive group on the plane. -/
def additiveComodule : RightComodule ℂ additiveGroup.functions (PoissonPlane.Plane ℂ) :=
  RightComodule.ofAlgHom additiveCoact
    (by
      have key : ((Algebra.TensorProduct.assoc ℂ ℂ ℂ (PoissonPlane.Plane ℂ)
            additiveGroup.functions additiveGroup.functions).toAlgHom.comp
          (Algebra.TensorProduct.map additiveCoact (AlgHom.id ℂ _))).comp additiveCoact =
          (Algebra.TensorProduct.map (AlgHom.id ℂ (PoissonPlane.Plane ℂ))
            (Bialgebra.comulAlgHom ℂ additiveGroup.functions)).comp additiveCoact :=
        MvPolynomial.algHom_ext fun i ↦ by
          fin_cases i
          · simp [additiveCoact_X_zero, additiveCoact_X_one, comul_coordinate, sub_tmul, tmul_add,
              Algebra.TensorProduct.one_def]
            abel
          · simp [additiveCoact_X_one, Algebra.TensorProduct.one_def]
      exact LinearMap.ext fun p ↦ DFunLike.congr_fun key p)
    (by
      have key : ((Algebra.TensorProduct.rid ℂ ℂ (PoissonPlane.Plane ℂ)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id ℂ (PoissonPlane.Plane ℂ))
            (Bialgebra.counitAlgHom ℂ additiveGroup.functions))).comp additiveCoact =
          AlgHom.id ℂ _ :=
        MvPolynomial.algHom_ext fun i ↦ by
          fin_cases i <;>
            simp [additiveCoact_X_zero, additiveCoact_X_one, counit_coordinate]
      exact LinearMap.ext fun p ↦ DFunLike.congr_fun key p)

/-- The comoment map `ξ ↦ ξ(t) y² / 2`. -/
def additiveComoment : additiveGroup.LieAlg →ₗ[ℂ] PoissonPlane.Plane ℂ :=
  ((LinearMap.applyₗ coordinate) ∘ₗ PointDerivation.toForm ℂ _).smulRight ((2⁻¹ : ℂ) • X 1 ^ 2)

/-- The comoment map at a vector. -/
theorem additiveComoment_apply (ξ : additiveGroup.LieAlg) :
    additiveComoment ξ = PointDerivation.toForm ℂ _ ξ coordinate • (2⁻¹ : ℂ) • X 1 ^ 2 :=
  rfl

/-- A point as an automorphism of the plane. -/
def shearAct (g : additiveGroup.Point) : PoissonPlane.Plane ℂ →ₐ[ℂ] PoissonPlane.Plane ℂ :=
  aeval ![X 0 - C (g coordinate) * X 1, X 1]

/-- The action of a point is the shear. -/
theorem formAction_shear (g : additiveGroup.Point) (f : PoissonPlane.Plane ℂ) :
    additiveComodule.formAction g.toLinearMap f = shearAct g f := by
  have key : ((Algebra.TensorProduct.rid ℂ ℂ (PoissonPlane.Plane ℂ)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) g)).comp additiveCoact = shearAct g :=
    MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i <;> simp [shearAct, additiveCoact_X_zero, additiveCoact_X_one, smul_eq_C_mul]
  rw [← key, RightComodule.formAction_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom]
  change TensorProduct.rid ℂ _ (g.toLinearMap.lTensor _ (additiveCoact f)) = _
  induction additiveCoact f using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp

/-- The derivatives of a sheared function. -/
theorem pderiv_shearAct (g : additiveGroup.Point) (f : PoissonPlane.Plane ℂ) :
    pderiv 0 (shearAct g f) = shearAct g (pderiv 0 f) ∧
      pderiv 1 (shearAct g f) =
        shearAct g (pderiv 1 f) - C (g coordinate) * shearAct g (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [shearAct]
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2, true_and]
    ring
  | mul_X p i h =>
    rw [map_mul, pderiv_mul, pderiv_mul, pderiv_mul, pderiv_mul, h.1, h.2]
    simp only [map_add, map_mul]
    fin_cases i <;> constructor <;> simp [shearAct] <;> ring

/-- The shears preserve the bracket. -/
theorem shearAct_bracket (g : additiveGroup.Point) (a b : PoissonPlane.Plane ℂ) :
    shearAct g (planePoisson.bracket a b) =
      planePoisson.bracket (shearAct g a) (shearAct g b) := by
  simp only [PoissonPlane.planeBracket_apply, one_mul, map_sub, map_mul,
    (pderiv_shearAct g a).1, (pderiv_shearAct g a).2, (pderiv_shearAct g b).1,
    (pderiv_shearAct g b).2]
  ring

/-- The infinitesimal action is the bracket with the comoment. -/
theorem bracket_additiveComoment (ξ : additiveGroup.LieAlg) (a : PoissonPlane.Plane ℂ) :
    planePoisson.bracket (additiveComoment ξ) a =
      additiveComodule.formAction (PointDerivation.toForm ℂ _ ξ) a := by
  have hA : additiveComodule.IsAlgebraCoaction := ⟨map_one additiveCoact, map_mul additiveCoact⟩
  have hp : RightComodule.IsPointDerivation
      (PointDerivation.toForm ℂ additiveGroup.functions ξ) := PointDerivation.toForm_mul ξ
  have hmul : ∀ p q, additiveComodule.formAction (PointDerivation.toForm ℂ _ ξ) (p * q) =
      additiveComodule.formAction (PointDerivation.toForm ℂ _ ξ) p * q +
        p * additiveComodule.formAction (PointDerivation.toForm ℂ _ ξ) q :=
    hA.infinitesimal_mul hp
  induction a using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.C_eq_smul_one, map_smul, map_smul, RightComodule.formAction_apply,
      hA.coact_one, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      PointDerivation.toForm_one]
    simp [PoissonPlane.planeBracket_apply]
  | add p q hp' hq => simp only [map_add, hp', hq]
  | mul_X p i h =>
    refine (planePoisson.leibniz _ p (X i)).trans (Eq.trans ?_ (hmul p (X i)).symm)
    refine congrArg₂ (· + ·) (congrArg (· * X i) h) (congrArg (p * ·) ?_)
    rw [RightComodule.formAction_apply]
    fin_cases i
    · refine Eq.trans ?_ (congrArg (fun u ↦ TensorProduct.rid ℂ _ (LinearMap.lTensor _
        (PointDerivation.toForm ℂ additiveGroup.functions ξ) u)) additiveCoact_X_zero).symm
      simp [additiveComoment_apply, PoissonPlane.planeBracket_apply, PointDerivation.toForm_one,
        ← ofNat_smul_eq_nsmul ℂ, smul_smul]
    · refine Eq.trans ?_ (congrArg (fun u ↦ TensorProduct.rid ℂ _ (LinearMap.lTensor _
        (PointDerivation.toForm ℂ additiveGroup.functions ξ) u)) additiveCoact_X_one).symm
      simp [additiveComoment_apply, PoissonPlane.planeBracket_apply, PointDerivation.toForm_one]

/-- The comoment map is a homomorphism of Lie algebras. -/
theorem additiveComoment_lie (ξ η : additiveGroup.LieAlg) :
    additiveComoment ⁅ξ, η⁆ = planePoisson.bracket (additiveComoment ξ) (additiveComoment η) := by
  rw [additiveComoment_apply, additiveComoment_apply, additiveComoment_apply,
    map_smul (planePoisson.bracket _), map_smul planePoisson.bracket, LinearMap.smul_apply,
    planePoisson.bracket_self, smul_zero, smul_zero, PointDerivation.toForm_lie,
    LinearMap.convMul_apply, LinearMap.convMul_apply, comul_coordinate]
  simp [PointDerivation.toForm_one]

/-- The additive group acts on the symplectic plane by `t ∙ (x, y) = (x + t y, y)`, with comoment
map `y² / 2`. -/
def additiveAction : HamiltonianAction planePoisson additiveGroup where
  coaction := additiveComodule
  coact_one := map_one additiveCoact
  coact_mul := map_mul additiveCoact
  act_bracket g a b := by
    rw [formAction_shear, formAction_shear, formAction_shear]
    exact shearAct_bracket g a b
  comoment := additiveComoment
  comoment_lie := additiveComoment_lie
  comoment_adjoint g ξ := by
    rw [formAction_shear, additiveComoment_apply, additiveComoment_apply, adjoint_coordinate]
    simp [shearAct]
  bracket_comoment := bracket_additiveComoment

end HamiltonianWitness

end
