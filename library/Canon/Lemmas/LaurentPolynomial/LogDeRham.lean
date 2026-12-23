import Canon.Lemmas.LaurentPolynomial.Derivative
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# De Rham cohomology of the multiplicative group

The de Rham complex of `𝔾ₘ` over a commutative `ℚ`-algebra `R` is `θ = T d/dT` on `R[T;T⁻¹]`, in
the frame `dT/T` of the one-forms. It is homotopy equivalent to `R →0 R`: dividing the coefficient
of `T ^ n` by `n ≠ 0` contracts the rest. Hence after tensoring with any module `N` the
horizontal sections are `N` and the classes of one-forms are `N`, by the coefficient of `dT/T`,
compatibly with change of `N`. This is the base change which computes crystals on the classifying
stack of `𝔾ₘ` by comonadic descent from a point.

## Main definitions

* `LaurentPolynomial.logDeriv`: the operator `T d/dT`.
* `LaurentPolynomial.logDerivInv`: the contraction.
* `LaurentPolynomial.constantCoeff`: the coefficient of `T ^ 0`.

## Main results

* `LaurentPolynomial.logDeriv_comp_inv`, `LaurentPolynomial.logDerivInv_comp`: the homotopy.
* `LaurentPolynomial.lTensor_C_injective`, `LaurentPolynomial.exact_lTensor_C_logDeriv`,
  `LaurentPolynomial.exact_lTensor_logDeriv_constantCoeff`,
  `LaurentPolynomial.lTensor_constantCoeff_surjective`: the exact sequence with coefficients.
-/

noncomputable section

open scoped LaurentPolynomial

universe u v

namespace LaurentPolynomial

variable (R : Type u) [CommRing R]

/-- The invariant derivation `T d/dT`. -/
def logDeriv : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  LinearMap.mulLeft R (T 1) ∘ₗ derivative

/-- The constant Laurent polynomials, as a linear map. -/
def constants : R →ₗ[R] R[T;T⁻¹] :=
  AddMonoidAlgebra.lsingle 0

/-- The coefficient of `T ^ 0`: the residue of `f · dT/T`. -/
def constantCoeff : R[T;T⁻¹] →ₗ[R] R :=
  Finsupp.lapply 0 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The value of `T d/dT` on a monomial. -/
@[simp]
theorem logDeriv_single (n : ℤ) (a : R) :
    logDeriv R (AddMonoidAlgebra.single n a) = AddMonoidAlgebra.single n ((n : R) * a) := by
  rw [logDeriv, LinearMap.comp_apply, derivative_singleB, LinearMap.mulLeft_apply, T,
    AddMonoidAlgebra.single_mul_single]
  simp [-single_eq_C_mul_T, zsmul_eq_mul]

/-- The value of the inclusion of constants. -/
@[simp]
theorem constants_apply (a : R) : constants R a = AddMonoidAlgebra.single 0 a := rfl

/-- The constant coefficient of a monomial. -/
@[simp]
theorem constantCoeff_single (n : ℤ) (a : R) :
    constantCoeff R (AddMonoidAlgebra.single n a) = if n = 0 then a else 0 := by
  simp [-single_eq_C_mul_T, constantCoeff, Finsupp.single_apply]

/-- Constants have constant coefficient themselves. -/
theorem constantCoeff_comp_constants : constantCoeff R ∘ₗ constants R = LinearMap.id :=
  LinearMap.ext fun a => by simp [-single_eq_C_mul_T]

/-- Constants are horizontal. -/
theorem logDeriv_comp_constants : logDeriv R ∘ₗ constants R = 0 :=
  LinearMap.ext fun a => by simp [-single_eq_C_mul_T]

/-- Exact one-forms have no residue. -/
theorem constantCoeff_comp_logDeriv : constantCoeff R ∘ₗ logDeriv R = 0 := by
  apply AddMonoidAlgebra.lhom_ext'
  intro n
  refine LinearMap.ext fun a => ?_
  by_cases h : n = 0 <;> simp [-single_eq_C_mul_T, h]

variable [Algebra ℚ R]

/-- The contraction: the coefficient of `T ^ n` is divided by `n`, and that of `T ^ 0` dropped. -/
def logDerivInv : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  (Finsupp.lsum R fun n : ℤ =>
      algebraMap ℚ R (n : ℚ)⁻¹ • AddMonoidAlgebra.lsingle (R := R) n) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The value of the contraction on a monomial. -/
@[simp]
theorem logDerivInv_single (n : ℤ) (a : R) :
    logDerivInv R (AddMonoidAlgebra.single n a) =
      AddMonoidAlgebra.single n (algebraMap ℚ R (n : ℚ)⁻¹ * a) := by
  simp [-single_eq_C_mul_T, logDerivInv, Algebra.smul_def]

/-- The homotopy on one-forms. -/
theorem logDeriv_comp_inv :
    logDeriv R ∘ₗ logDerivInv R + constants R ∘ₗ constantCoeff R = LinearMap.id := by
  apply AddMonoidAlgebra.lhom_ext'
  intro n
  refine LinearMap.ext fun a => ?_
  by_cases h : n = 0
  · simp [-single_eq_C_mul_T, h]
  · have : (n : R) * algebraMap ℚ R (n : ℚ)⁻¹ = 1 := by
      rw [← map_intCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ (by exact_mod_cast h), map_one]
    simp [-single_eq_C_mul_T, h, ← mul_assoc, this]

/-- The homotopy on functions. -/
theorem logDerivInv_comp :
    logDerivInv R ∘ₗ logDeriv R + constants R ∘ₗ constantCoeff R = LinearMap.id := by
  apply AddMonoidAlgebra.lhom_ext'
  intro n
  refine LinearMap.ext fun a => ?_
  by_cases h : n = 0
  · simp [-single_eq_C_mul_T, h]
  · have : algebraMap ℚ R (n : ℚ)⁻¹ * (n : R) = 1 := by
      rw [← map_intCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast h), map_one]
    simp [-single_eq_C_mul_T, h, ← mul_assoc, this]

variable (N : Type v) [AddCommGroup N] [Module R N]

omit [Algebra ℚ R] in
/-- With any coefficients, constants inject. -/
theorem lTensor_C_injective : Function.Injective ((constants R).lTensor N) := by
  refine Function.LeftInverse.injective (g := (constantCoeff R).lTensor N) fun x => ?_
  rw [← LinearMap.lTensor_comp_apply, constantCoeff_comp_constants, LinearMap.lTensor_id]
  rfl

omit [Algebra ℚ R] in
/-- With any coefficients, every class of one-forms is a multiple of `dT/T`. -/
theorem lTensor_constantCoeff_surjective :
    Function.Surjective ((constantCoeff R).lTensor N) := fun x =>
  ⟨(constants R).lTensor N x, by
    rw [← LinearMap.lTensor_comp_apply, constantCoeff_comp_constants, LinearMap.lTensor_id]
    rfl⟩

/-- With any coefficients, the horizontal functions are the constants. -/
theorem exact_lTensor_C_logDeriv :
    Function.Exact ((constants R).lTensor N) ((logDeriv R).lTensor N) := by
  intro x
  constructor
  · intro hx
    have h := LinearMap.congr_fun (congrArg (LinearMap.lTensor N) (logDerivInv_comp R)) x
    rw [LinearMap.lTensor_add, LinearMap.lTensor_id, LinearMap.add_apply,
      LinearMap.lTensor_comp_apply, hx, map_zero, zero_add, LinearMap.lTensor_comp_apply] at h
    exact ⟨_, h⟩
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.lTensor_comp_apply, logDeriv_comp_constants, LinearMap.lTensor_zero]
    rfl

/-- With any coefficients, a one-form is exact exactly when its residue vanishes. -/
theorem exact_lTensor_logDeriv_constantCoeff :
    Function.Exact ((logDeriv R).lTensor N) ((constantCoeff R).lTensor N) := by
  intro x
  constructor
  · intro hx
    have h := LinearMap.congr_fun (congrArg (LinearMap.lTensor N) (logDeriv_comp_inv R)) x
    rw [LinearMap.lTensor_add, LinearMap.lTensor_id, LinearMap.add_apply,
      LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply, hx, map_zero, add_zero] at h
    exact ⟨_, h⟩
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.lTensor_comp_apply, constantCoeff_comp_logDeriv, LinearMap.lTensor_zero]
    rfl

end LaurentPolynomial
