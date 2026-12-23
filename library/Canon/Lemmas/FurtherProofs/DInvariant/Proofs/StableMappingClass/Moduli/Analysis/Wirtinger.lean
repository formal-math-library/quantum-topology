import Canon.Lemmas.HeegaardFloer.PlaneModel
import Mathlib.RingTheory.Complex

/-!
# Wirtinger derivatives

For a function `f : ℂ → ℂ` with real derivative `L` at `z`, `∂f = (L 1 - i L i) / 2` and
`∂̄f = (L 1 + i L i) / 2`, so `L v = ∂f v + ∂̄f v̄`.

## Main definitions

* `FurtherProofs.DInvariant.StableMappingClass.Moduli.wirtinger`: the derivative `∂f`.
* `FurtherProofs.DInvariant.StableMappingClass.Moduli.wirtingerBar`: the derivative `∂̄f`.
-/

open Complex Set Topology

open scoped ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.StableMappingClass.Moduli

variable {f g : ℂ → ℂ} {z : ℂ}

/-- The Wirtinger derivative `∂f = (∂ₓf - i ∂ᵧf) / 2`. -/
def wirtinger (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2

/-- The Wirtinger derivative `∂̄f = (∂ₓf + i ∂ᵧf) / 2`. -/
def wirtingerBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

/-- The partial derivative along the real axis from the Wirtinger derivatives. -/
theorem fderiv_apply_one_eq (f : ℂ → ℂ) (z : ℂ) :
    fderiv ℝ f z 1 = wirtinger f z + wirtingerBar f z := by
  rw [wirtinger, wirtingerBar]; ring

/-- The partial derivative along the imaginary axis from the Wirtinger derivatives. -/
theorem fderiv_apply_I_eq (f : ℂ → ℂ) (z : ℂ) :
    fderiv ℝ f z I = I * (wirtinger f z - wirtingerBar f z) := by
  rw [wirtinger, wirtingerBar]
  linear_combination (fderiv ℝ f z I) * I_mul_I

/-- The Wirtinger derivatives are determined by the form of the real derivative. -/
theorem eq_wirtinger_of_fderiv_apply {a b : ℂ}
    (h : ∀ v, fderiv ℝ f z v = a * v + b * conj v) :
    wirtinger f z = a ∧ wirtingerBar f z = b := by
  constructor <;> simp only [wirtinger, wirtingerBar, h, conj_I, map_one]
  · linear_combination (-(a - b) / 2) * I_mul_I
  · linear_combination ((a - b) / 2) * I_mul_I

/-- A complex differentiable function has `∂ = deriv` and `∂̄ = 0`. -/
theorem wirtinger_of_differentiableAt (h : DifferentiableAt ℂ f z) :
    wirtinger f z = deriv f z ∧ wirtingerBar f z = 0 := by
  refine eq_wirtinger_of_fderiv_apply fun v => ?_
  rw [h.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars',
    fderiv_eq_smul_deriv, smul_eq_mul]
  ring

/-- The determinant of the real derivative is `|∂f|² - |∂̄f|²`. -/
theorem det_fderiv (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = normSq (wirtinger f z) - normSq (wirtingerBar f z) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_coe]
  rw [fderiv_apply_one_eq, fderiv_apply_I_eq]
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im]
  ring

end FurtherProofs.DInvariant.StableMappingClass.Moduli
