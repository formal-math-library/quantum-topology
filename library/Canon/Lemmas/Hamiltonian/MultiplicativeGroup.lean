/-
The multiplicative group acting on the symplectic plane.
-/
import Canon.Lemmas.Hamiltonian.TrivialAction
import Canon.Lemmas.InvariantTheory.Comodule.Infinitesimal
import Canon.Lemmas.Poisson.PlaneBracket
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The multiplicative group and the symplectic plane

The torus `t ∙ (x, y) = (t x, t⁻¹ y)` acts on the plane with `{x, y} = 1`; the comoment map sends
the generator of the Lie algebra to `x y`.

## Main definitions

* `HamiltonianWitness.multiplicativeGroup`: the group `𝔾_m` over `ℂ`.
* `HamiltonianWitness.planeAction`: the Hamiltonian action on the plane.
* `HamiltonianWitness.levelAction c`: the point with comoment map `c` times the standard form.
-/

noncomputable section

open Coalgebra TensorProduct HopfAlgebra MvPolynomial

namespace HamiltonianWitness

/-- The multiplicative group over `ℂ`. -/
def multiplicativeGroup : ComplexAlgebraicGroup where
  functions := AddMonoidAlgebra ℂ ℤ

/-- The character `t ↦ tⁿ` as a function. -/
def character (n : ℤ) : multiplicativeGroup.functions := AddMonoidAlgebra.single n 1

/-- Characters multiply by adding exponents. -/
theorem character_mul (m n : ℤ) : character m * character n = character (m + n) :=
  AddMonoidAlgebra.single_mul_single .. |>.trans (by rw [mul_one]; rfl)

/-- The trivial character is one. -/
theorem character_zero : character 0 = 1 := rfl

/-- Characters are group-like. -/
theorem comul_character (n : ℤ) :
    comul (R := ℂ) (character n) = character n ⊗ₜ[ℂ] character n := by
  exact (AddMonoidAlgebra.comul_single n 1).trans (by simp [character]; rfl)

/-- The counit of a character is one. -/
theorem counit_character (n : ℤ) : counit (R := ℂ) (character n) = 1 :=
  (AddMonoidAlgebra.counit_single n 1).trans (CommSemiring.counit_apply _ _)

/-- Algebra maps from the functions agree if they agree on characters. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : multiplicativeGroup.functions →ₐ[ℂ] A} (h : ∀ n, f (character n) = g (character n)) :
    f = g :=
  AddMonoidAlgebra.algHom_ext h (Subsingleton.elim _ _)

/-- The point with parameter a unit. -/
def point (t : ℂˣ) : multiplicativeGroup.Point :=
  AddMonoidAlgebra.lift ℂ ℂ ℤ ((Units.coeHom ℂ).comp (zpowersHom ℂˣ t))

/-- The value of a point at a character. -/
theorem point_character (t : ℂˣ) (n : ℤ) : point t (character n) = ((t ^ n : ℂˣ) : ℂ) :=
  (AddMonoidAlgebra.lift_single ..).trans (by simp)

/-- Every point sends a character to a unit, inverse to that of the opposite character. -/
theorem point_mul_neg (g : multiplicativeGroup.Point) (n : ℤ) :
    g (character n) * g (character (-n)) = 1 := by
  rw [← map_mul, character_mul, add_neg_cancel, character_zero, map_one]

/-- A point derivation is linear in the exponent. -/
theorem toForm_character (ξ : multiplicativeGroup.LieAlg) (n : ℤ) :
    PointDerivation.toForm ℂ _ ξ (character n) =
      n * PointDerivation.toForm ℂ _ ξ (character 1) := by
  have hadd : ∀ m l, PointDerivation.toForm ℂ _ ξ (character (m + l)) =
      PointDerivation.toForm ℂ _ ξ (character l) + PointDerivation.toForm ℂ _ ξ (character m) :=
    fun m l ↦ by
      rw [← character_mul, PointDerivation.toForm_mul, counit_character, counit_character,
        one_mul, mul_one]
  induction n using Int.induction_on with
  | zero => simp [character_zero, PointDerivation.toForm_one]
  | succ i hi => rw [hadd, hi]; push_cast; ring
  | pred i hi =>
    have h := hadd (-(i : ℤ) - 1) 1
    rw [sub_add_cancel, hi] at h
    push_cast at h ⊢
    linear_combination -h

/-- The linear form `tⁿ ↦ n c`. -/
def derivativeForm (c : ℂ) : AddMonoidAlgebra ℂ ℤ →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun n : ℤ ↦ (n : ℂ) * c) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- The value of the form at a multiple of a character. -/
theorem derivativeForm_single (c : ℂ) (n : ℤ) (r : ℂ) :
    derivativeForm c (AddMonoidAlgebra.single n r) = r * (n * c) :=
  (Finsupp.linearCombination_single ℂ r n).trans (smul_eq_mul ..)

/-- The counit of a multiple of a character. -/
theorem counit_single (n : ℤ) (r : ℂ) :
    counit (R := ℂ) (A := AddMonoidAlgebra ℂ ℤ) (AddMonoidAlgebra.single n r) = r :=
  (AddMonoidAlgebra.counit_single n r).trans (CommSemiring.counit_apply _ _)

/-- The form satisfies the Leibniz rule at the unit. -/
theorem derivativeForm_mul (c : ℂ) (a b : AddMonoidAlgebra ℂ ℤ) :
    derivativeForm c (a * b) =
      counit (R := ℂ) a * derivativeForm c b + derivativeForm c a * counit (R := ℂ) b := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]; ring
  | single m r =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]; ring
    | single n s =>
      rw [AddMonoidAlgebra.single_mul_single, derivativeForm_single, derivativeForm_single,
        derivativeForm_single, counit_single, counit_single]
      push_cast
      ring

/-- The tangent vector with value `c` at the identity character. -/
def tangent (c : ℂ) : multiplicativeGroup.LieAlg :=
  PointDerivation.mk (derivativeForm c) (derivativeForm_mul c)

/-- The value of a tangent vector at the identity character. -/
theorem toForm_tangent (c : ℂ) : PointDerivation.toForm ℂ _ (tangent c) (character 1) = c :=
  (derivativeForm_single c 1 1).trans (by simp)

/-- Two tangent vectors with one value at the identity character are equal. -/
theorem tangent_ext {ξ η : multiplicativeGroup.LieAlg}
    (h : PointDerivation.toForm ℂ _ ξ (character 1) =
      PointDerivation.toForm ℂ _ η (character 1)) : ξ = η := by
  refine PointDerivation.ext fun a ↦ ?_
  have key : ∀ a : AddMonoidAlgebra ℂ ℤ,
      ((PointDerivation.toForm ℂ multiplicativeGroup.functions ξ) :
        AddMonoidAlgebra ℂ ℤ →ₗ[ℂ] ℂ) a =
      ((PointDerivation.toForm ℂ multiplicativeGroup.functions η) :
        AddMonoidAlgebra ℂ ℤ →ₗ[ℂ] ℂ) a := by
    intro a
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
    | single n r =>
      have hs : AddMonoidAlgebra.single n r =
          r • (AddMonoidAlgebra.single n 1 : AddMonoidAlgebra ℂ ℤ) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hs]
      refine (map_smul _ r _).trans (Eq.trans ?_ (map_smul _ r _).symm)
      exact congrArg (r • ·) ((toForm_character ξ n).trans
        (by rw [h]; exact (toForm_character η n).symm))
  exact key a

/-- The adjoint action of the torus is trivial. -/
theorem adjoint_eq (g : multiplicativeGroup.Point) (ξ : multiplicativeGroup.LieAlg) :
    PointDerivation.adjoint g ξ = ξ := by
  refine tangent_ext ?_
  rw [PointDerivation.adjoint_apply]
  congr 1
  have hR : ∀ h : multiplicativeGroup.Point, rightShift h (character 1) =
      h (character 1) • character 1 := fun h ↦ by
    simp [rightShift, comul_character]
  have hL : ∀ h : multiplicativeGroup.Point, leftShift h (character 1) =
      h (character 1) • character 1 := fun h ↦ by
    simp [leftShift, comul_character]
  have hi : pointInv g (character 1) * g (character 1) = 1 := by
    rw [pointInv, AlgHom.comp_apply, ← map_mul]
    have := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℂ) (character 1)
    rw [comul_character, LinearMap.rTensor_tmul, LinearMap.mul'_apply, counit_character,
      map_one] at this
    exact (congrArg g this).trans (map_one g)
  rw [pointConjugation, AlgHom.comp_apply, hR, map_smul, hL, smul_smul, hi, one_smul]

/-- The coaction `x ↦ x ⊗ t⁻¹`, `y ↦ y ⊗ t` on the plane. -/
def planeCoact : PoissonPlane.Plane ℂ →ₐ[ℂ] PoissonPlane.Plane ℂ ⊗[ℂ] multiplicativeGroup.functions :=
  aeval ![X 0 ⊗ₜ character (-1), X 1 ⊗ₜ character 1]

/-- The coaction on the first coordinate. -/
theorem planeCoact_X_zero : planeCoact (X 0) = X 0 ⊗ₜ character (-1) := by simp [planeCoact]

/-- The coaction on the second coordinate. -/
theorem planeCoact_X_one : planeCoact (X 1) = X 1 ⊗ₜ character 1 := by simp [planeCoact]

/-- The comodule of the torus on the plane. -/
def planeComodule : RightComodule ℂ multiplicativeGroup.functions (PoissonPlane.Plane ℂ) :=
  RightComodule.ofAlgHom planeCoact
    (by
      have key : ((Algebra.TensorProduct.assoc ℂ ℂ ℂ (PoissonPlane.Plane ℂ)
            multiplicativeGroup.functions multiplicativeGroup.functions).toAlgHom.comp
          (Algebra.TensorProduct.map planeCoact (AlgHom.id ℂ _))).comp planeCoact =
          (Algebra.TensorProduct.map (AlgHom.id ℂ (PoissonPlane.Plane ℂ))
            (Bialgebra.comulAlgHom ℂ multiplicativeGroup.functions)).comp planeCoact :=
        MvPolynomial.algHom_ext fun i ↦ by
          fin_cases i <;>
            simp [planeCoact_X_zero, planeCoact_X_one, comul_character]
      exact LinearMap.ext fun p ↦ DFunLike.congr_fun key p)
    (by
      have key : ((Algebra.TensorProduct.rid ℂ ℂ (PoissonPlane.Plane ℂ)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id ℂ (PoissonPlane.Plane ℂ))
            (Bialgebra.counitAlgHom ℂ multiplicativeGroup.functions))).comp planeCoact =
          AlgHom.id ℂ _ :=
        MvPolynomial.algHom_ext fun i ↦ by
          fin_cases i <;>
            simp [planeCoact_X_zero, planeCoact_X_one, counit_character]
      exact LinearMap.ext fun p ↦ DFunLike.congr_fun key p)

/-- The symplectic bracket of the plane. -/
abbrev planePoisson : PoissonAlgebra ℂ (PoissonPlane.Plane ℂ) := PoissonPlane.planeBracket 1

/-- The comoment map `ξ ↦ ξ(t) x y`. -/
def planeComoment : multiplicativeGroup.LieAlg →ₗ[ℂ] PoissonPlane.Plane ℂ :=
  ((LinearMap.applyₗ (character 1)) ∘ₗ PointDerivation.toForm ℂ _).smulRight (X 0 * X 1)

/-- The comoment map at a vector. -/
theorem planeComoment_apply (ξ : multiplicativeGroup.LieAlg) :
    planeComoment ξ = PointDerivation.toForm ℂ _ ξ (character 1) • (X 0 * X 1) :=
  rfl

/-- A point as an automorphism of the plane. -/
def planeAct (g : multiplicativeGroup.Point) : PoissonPlane.Plane ℂ →ₐ[ℂ] PoissonPlane.Plane ℂ :=
  aeval ![g (character (-1)) • X 0, g (character 1) • X 1]

/-- The action of a point scales the coordinates. -/
theorem formAction_point (g : multiplicativeGroup.Point) (f : PoissonPlane.Plane ℂ) :
    planeComodule.formAction g.toLinearMap f = planeAct g f := by
  have key : ((Algebra.TensorProduct.rid ℂ ℂ (PoissonPlane.Plane ℂ)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) g)).comp planeCoact = planeAct g :=
    MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i <;> simp [planeAct, planeCoact_X_zero, planeCoact_X_one]
  rw [← key, RightComodule.formAction_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom]
  change TensorProduct.rid ℂ _ (g.toLinearMap.lTensor _ (planeCoact f)) = _
  induction planeCoact f using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp

/-- The derivatives commute with the scaling up to its weights. -/
theorem pderiv_planeAct (g : multiplicativeGroup.Point) (f : PoissonPlane.Plane ℂ) :
    pderiv 0 (planeAct g f) = g (character (-1)) • planeAct g (pderiv 0 f) ∧
      pderiv 1 (planeAct g f) = g (character 1) • planeAct g (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [planeAct]
  | add p q hp hq => simp only [map_add, smul_add, hp.1, hp.2, hq.1, hq.2, and_self]
  | mul_X p i h =>
    fin_cases i <;>
      simp [planeAct, map_add, smul_eq_C_mul] at h ⊢ <;>
      rw [h.1, h.2] <;> constructor <;> ring

/-- The scaling of a point preserves the bracket. -/
theorem planeAct_bracket (g : multiplicativeGroup.Point) (a b : PoissonPlane.Plane ℂ) :
    planeAct g (planePoisson.bracket a b) =
      planePoisson.bracket (planeAct g a) (planeAct g b) := by
  simp only [PoissonPlane.planeBracket_apply, one_mul, map_sub, map_mul,
    (pderiv_planeAct g a).1, (pderiv_planeAct g a).2, (pderiv_planeAct g b).1,
    (pderiv_planeAct g b).2]
  have h : (C (g (character (-1))) : PoissonPlane.Plane ℂ) * C (g (character 1)) = 1 := by
    rw [← C_mul, mul_comm, point_mul_neg, C_1]
  simp only [smul_eq_C_mul]
  linear_combination -(planeAct g (pderiv 0 a) * planeAct g (pderiv 1 b) -
    planeAct g (pderiv 1 a) * planeAct g (pderiv 0 b)) * h

/-- The torus fixes `x y`. -/
theorem planeAct_comoment (g : multiplicativeGroup.Point) (ξ : multiplicativeGroup.LieAlg) :
    planeAct g (planeComoment ξ) = planeComoment ξ := by
  rw [planeComoment_apply, map_smul]
  simp only [planeAct, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_C_mul]
  have h : (C (g (character (-1))) : PoissonPlane.Plane ℂ) * C (g (character 1)) = 1 := by
    rw [← C_mul, mul_comm, point_mul_neg, C_1]
  linear_combination C (PointDerivation.toForm ℂ _ ξ (character 1)) * X 0 * X 1 * h

/-- The infinitesimal action on the first coordinate. -/
theorem infinitesimal_X_zero (ξ : multiplicativeGroup.LieAlg) :
    planeComodule.formAction (PointDerivation.toForm ℂ _ ξ) (X 0) =
      -(PointDerivation.toForm ℂ _ ξ (character 1)) • (X 0 : PoissonPlane.Plane ℂ) := by
  rw [RightComodule.formAction_apply, show planeComodule.coact (X 0) = _ from planeCoact_X_zero,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul, toForm_character ξ (-1)]
  simp

/-- The infinitesimal action on the second coordinate. -/
theorem infinitesimal_X_one (ξ : multiplicativeGroup.LieAlg) :
    planeComodule.formAction (PointDerivation.toForm ℂ _ ξ) (X 1) =
      PointDerivation.toForm ℂ _ ξ (character 1) • (X 1 : PoissonPlane.Plane ℂ) := by
  rw [RightComodule.formAction_apply, show planeComodule.coact (X 1) = _ from planeCoact_X_one,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- The infinitesimal action is the bracket with the comoment. -/
theorem bracket_planeComoment (ξ : multiplicativeGroup.LieAlg) (a : PoissonPlane.Plane ℂ) :
    planePoisson.bracket (planeComoment ξ) a =
      planeComodule.formAction (PointDerivation.toForm ℂ _ ξ) a := by
  have hA : planeComodule.IsAlgebraCoaction := ⟨map_one planeCoact, map_mul planeCoact⟩
  have hp : RightComodule.IsPointDerivation
      (PointDerivation.toForm ℂ multiplicativeGroup.functions ξ) := PointDerivation.toForm_mul ξ
  have hmul : ∀ p q, planeComodule.formAction (PointDerivation.toForm ℂ _ ξ) (p * q) =
      planeComodule.formAction (PointDerivation.toForm ℂ _ ξ) p * q +
        p * planeComodule.formAction (PointDerivation.toForm ℂ _ ξ) q :=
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
    fin_cases i
    · exact Eq.trans (by simp [planeComoment_apply, PoissonPlane.planeBracket_apply]) (infinitesimal_X_zero ξ).symm
    · exact Eq.trans (by simp [planeComoment_apply, PoissonPlane.planeBracket_apply]) (infinitesimal_X_one ξ).symm

/-- The comoment map is a homomorphism of Lie algebras. -/
theorem planeComoment_lie (ξ η : multiplicativeGroup.LieAlg) :
    planeComoment ⁅ξ, η⁆ = planePoisson.bracket (planeComoment ξ) (planeComoment η) := by
  rw [planeComoment_apply, planeComoment_apply, planeComoment_apply, map_smul, map_smul,
    LinearMap.smul_apply, planePoisson.bracket_self, smul_zero, smul_zero,
    PointDerivation.toForm_lie, LinearMap.convMul_apply, LinearMap.convMul_apply,
    comul_character]
  simp [mul_comm]

/-- The torus acts on the symplectic plane by `t ∙ (x, y) = (t x, t⁻¹ y)`, with comoment map
`x y`. -/
def planeAction : HamiltonianAction planePoisson multiplicativeGroup where
  coaction := planeComodule
  coact_one := map_one planeCoact
  coact_mul := map_mul planeCoact
  act_bracket g a b := by
    rw [formAction_point, formAction_point, formAction_point]
    exact planeAct_bracket g a b
  comoment := planeComoment
  comoment_lie := planeComoment_lie
  comoment_adjoint g ξ := by
    rw [adjoint_eq, formAction_point]
    exact planeAct_comoment g ξ
  bracket_comoment := bracket_planeComoment

/-- The value of a tangent vector at the standard character, times `c`. -/
def levelComoment (c : ℂ) : multiplicativeGroup.LieAlg →ₗ[ℂ] ℂ :=
  c • ((LinearMap.applyₗ (character 1)) ∘ₗ PointDerivation.toForm ℂ _)

/-- The level at a tangent vector. -/
theorem levelComoment_apply (c : ℂ) (ξ : multiplicativeGroup.LieAlg) :
    levelComoment c ξ = c * PointDerivation.toForm ℂ _ ξ (character 1) :=
  rfl

/-- The point with the comoment map of level `c`. -/
def levelAction (c : ℂ) :
    HamiltonianAction (PoissonPlane.zeroBracket ℂ ℂ) multiplicativeGroup :=
  { trivialAction (PoissonPlane.zeroBracket ℂ ℂ) multiplicativeGroup with
    comoment := levelComoment c
    comoment_lie := fun ξ η ↦ by
      rw [levelComoment_apply, PoissonPlane.zeroBracket_apply, PointDerivation.toForm_lie,
        LinearMap.convMul_apply, LinearMap.convMul_apply, comul_character]
      simp [mul_comm]
    comoment_adjoint := fun g ξ ↦ by
      rw [adjoint_eq]
      simp [trivialAction, formAction_trivialAlgebra]
    bracket_comoment := fun ξ a ↦ by
      simp [trivialAction, formAction_trivialAlgebra, PointDerivation.toForm_one,
        PoissonPlane.zeroBracket_apply] }

/-- The action of a point on the point of any level is trivial. -/
theorem act_levelAction (c : ℂ) (g : multiplicativeGroup.Point) (a : ℂ) :
    (levelAction c).act g a = a := by
  rw [HamiltonianAction.act_apply]
  simp [levelAction, trivialAction, formAction_trivialAlgebra]

end HamiltonianWitness

end
