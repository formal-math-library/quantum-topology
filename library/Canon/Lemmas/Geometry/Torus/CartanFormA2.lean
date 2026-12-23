/-
The lattice `ℤ²` with the form of the Cartan matrix of `A₂`, and values of the character `e`.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The form of `A₂` on `ℤ²` and values of `e(x) = exp(2πi x)`

* `CartanFormA2.form`: the symmetric bilinear form on `ℤ²` of the Cartan matrix of `A₂`;
  `CartanFormA2.upper`: the bilinear form of its upper triangular half, with
  `upper x y + upper y x = form x y`.
* `e(x + n) = e(x)` for an integer `n`, `e(1 / 2) = -1`, `e(1 / 4) = i`, `e(-1 / 4) = -i`.
* In `ℝ ⊗ ℤ²` the points `1 ⊗ (1, 0)` and `1 ⊗ (0, 1)` are different.
-/

namespace CartanFormA2

open scoped TensorProduct

/-- The symmetric bilinear form on `ℤ²` of the Cartan matrix of `A₂`. -/
def form : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  Matrix.toBilin' !![2, 1; 1, 2]

/-- The bilinear form on `ℤ²` of the upper triangular half of the Cartan matrix of `A₂`. -/
def upper : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  Matrix.toBilin' !![1, 1; 0, 1]

/-- The values of the form of `A₂`. -/
theorem form_apply (x y : Fin 2 → ℤ) :
    form x y = 2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 := by
  simp [form, Matrix.toBilin'_apply, Fin.sum_univ_two]
  ring

/-- The values of the upper triangular half of the form of `A₂`. -/
theorem upper_apply (x y : Fin 2 → ℤ) : upper x y = x 0 * y 0 + x 0 * y 1 + x 1 * y 1 := by
  simp [upper, Matrix.toBilin'_apply, Fin.sum_univ_two]

/-- The form of `A₂` is symmetric. -/
theorem form_isSymm : form.IsSymm :=
  ⟨fun x y => by simp only [form_apply]; ring⟩

/-- The upper triangular half and its transpose add up to the form of `A₂`. -/
theorem upper_add_flip (x y : Fin 2 → ℤ) : upper x y + upper y x = form x y := by
  rw [upper_apply, upper_apply, form_apply]
  ring

/-- `e(n) = 1` for an integer `n`. -/
theorem fourierChar_intCast (n : ℤ) : Real.fourierChar (n : ℝ) = 1 := by
  apply Circle.ext
  rw [Real.fourierChar_apply, Circle.coe_one, ← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

/-- `e(x + n) = e(x)` for an integer `n`. -/
theorem fourierChar_add_intCast (x : ℝ) (n : ℤ) :
    Real.fourierChar (x + n) = Real.fourierChar x := by
  rw [AddChar.map_add_eq_mul, fourierChar_intCast, mul_one]

/-- `e(1 / 2) = -1`. -/
theorem fourierChar_half : (Real.fourierChar (1 / 2) : ℂ) = -1 := by
  rw [Real.fourierChar_apply, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

/-- `e(1 / 4) = i`. -/
theorem fourierChar_quarter : (Real.fourierChar (1 / 4) : ℂ) = Complex.I := by
  rw [Real.fourierChar_apply]
  have h : ((2 * Real.pi * (1 / 4) : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
    congr 1
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- `e(-1 / 4) = -i`. -/
theorem fourierChar_neg_quarter : (Real.fourierChar (-1 / 4) : ℂ) = -Complex.I := by
  rw [Real.fourierChar_apply]
  have h : ((2 * Real.pi * (-1 / 4) : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) := by
    congr 1
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- The linear map `ℝ ⊗ ℤ² → ℝ` that sends `r ⊗ x` to `r x₁`. -/
noncomputable def fstCoord : ℝ ⊗[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℝ :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun (r : ℝ) (x : Fin 2 → ℤ) => r * (x 0 : ℝ))
    (fun r s x => add_mul r s _) (fun c r x => by simp [mul_assoc])
    (fun r x y => by simp [mul_add]) (fun c r x => by simp; ring))

/-- The map `fstCoord` sends `r ⊗ x` to `r x₁`. -/
theorem fstCoord_tmul (r : ℝ) (x : Fin 2 → ℤ) : fstCoord (r ⊗ₜ[ℤ] x) = r * (x 0 : ℝ) :=
  rfl

/-- In `ℝ ⊗ ℤ²` the points `1 ⊗ (0, 1)` and `1 ⊗ (1, 0)` are different. -/
theorem one_tmul_ne : (1 : ℝ) ⊗ₜ[ℤ] (![0, 1] : Fin 2 → ℤ) ≠ (1 : ℝ) ⊗ₜ[ℤ] ![1, 0] := by
  intro h
  have h1 := congrArg fstCoord h
  simp [fstCoord_tmul] at h1

end CartanFormA2
