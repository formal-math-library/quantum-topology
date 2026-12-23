/-
The equations of invariant kernel elements on the base of Seifert blocks.
-/
import Canon.Lemmas.Gauge.SeifertFlow.LineKernel

/-!
# The equations on the base

A pair of an invariant one-form and an invariant three-form with values in a line is on the chart
given by the value `f` on the fibre, the function `h` of the three-form and the values `u`, `v` on
the horizontal lifts of `1` and `I`. It is in the kernel of the horizontal part exactly if
`∇ h η = ∇ f (I η)` and the form `(u, v)` is closed and coclosed, that is, exactly if `h + I f` and
`u - I v` are holomorphic and `h - I f` and `u + I v` antiholomorphic.

* `Gauge.SeifertFlow.covariantDeriv`: the covariant derivative on the base.
* `Gauge.SeifertFlow.covariantDeriv_rotate_iff`: the equation of `f` and `h`.
* `Gauge.SeifertFlow.covariantDeriv_closed_coclosed_iff`: the equations of `(u, v)`.
-/

noncomputable section

namespace Gauge.SeifertFlow

variable (A : ℂ → ℂ →L[ℝ] ℝ) {f h u v : ℂ → ℂ} {z : ℂ}

/-- The covariant derivative of a section for the connection form `A`. -/
def covariantDeriv (S : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ S z + (A z).smulRight (Complex.I * S z)

/-- The values of the covariant derivative. -/
theorem covariantDeriv_apply (S : ℂ → ℂ) (η : ℂ) :
    covariantDeriv A S z η = fderiv ℝ S z η + A z η * Complex.I * S z := by
  simp [covariantDeriv, Complex.real_smul, mul_assoc]

/-- The covariant derivative is linear over the complex numbers. -/
theorem covariantDeriv_add_const_mul (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z)
    (c : ℂ) (η : ℂ) :
    covariantDeriv A (fun y => h y + c * f y) z η =
      covariantDeriv A h z η + c * covariantDeriv A f z η := by
  rw [covariantDeriv_apply, covariantDeriv_apply, covariantDeriv_apply,
    fderiv_fun_add hh (hf.const_mul c), fderiv_const_mul hf]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Covariantly holomorphic sections in terms of the derivative along `1` and `I`. -/
theorem isCovariantHolomorphicAt_iff (S : ℂ → ℂ) :
    IsCovariantHolomorphicAt A S z ↔ DifferentiableAt ℝ S z ∧
      covariantDeriv A S z Complex.I = Complex.I * covariantDeriv A S z 1 := by
  refine and_congr_right fun _ => ⟨fun h => by simpa [covariantDeriv_apply] using h 1,
    fun h η => ?_⟩
  rw [← covariantDeriv_apply, ← covariantDeriv_apply,
    show η = η.re • (1 : ℂ) + η.im • Complex.I by simp]
  simp only [mul_add, mul_smul_comm, mul_one, Complex.I_mul_I, map_add, map_smul, map_neg, h]
  simp only [Complex.real_smul]
  linear_combination -(η.im : ℂ) * covariantDeriv A S z 1 * Complex.I_mul_I

/-- Covariantly antiholomorphic sections in terms of the derivative along `1` and `I`. -/
theorem isCovariantAntiholomorphicAt_iff (S : ℂ → ℂ) :
    IsCovariantAntiholomorphicAt A S z ↔ DifferentiableAt ℝ S z ∧
      covariantDeriv A S z Complex.I = -(Complex.I * covariantDeriv A S z 1) := by
  refine and_congr_right fun _ => ⟨fun h => by simpa [covariantDeriv_apply] using h 1,
    fun h η => ?_⟩
  rw [← covariantDeriv_apply, ← covariantDeriv_apply,
    show η = η.re • (1 : ℂ) + η.im • Complex.I by simp]
  simp only [mul_add, mul_smul_comm, mul_one, Complex.I_mul_I, map_add, map_smul, map_neg, h]
  simp only [Complex.real_smul]
  linear_combination -(η.im : ℂ) * covariantDeriv A S z 1 * Complex.I_mul_I

/-- Two numbers agree exactly if their two combinations with `I` do. -/
private theorem combination_iff {a b : ℂ} :
    a = 0 ∧ b = 0 ↔ a + Complex.I * b = 0 ∧ a - Complex.I * b = 0 := by
  refine ⟨fun h => by simp [h.1, h.2], fun h => ?_⟩
  have ha : a = 0 := by linear_combination (h.1 + h.2) / 2
  exact ⟨ha, by simpa [ha] using h.1⟩

/-- **The equation of the fibre components.** The derivative of `h` is that of `f` turned exactly
if `h + I f` is holomorphic and `h - I f` antiholomorphic. -/
theorem covariantDeriv_rotate_iff (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) :
    (∀ η, covariantDeriv A h z η = covariantDeriv A f z (Complex.I * η)) ↔
      IsCovariantHolomorphicAt A (fun y => h y + Complex.I * f y) z ∧
        IsCovariantAntiholomorphicAt A (fun y => h y + -Complex.I * f y) z := by
  simp only [isCovariantHolomorphicAt_iff, isCovariantAntiholomorphicAt_iff,
    covariantDeriv_add_const_mul A hf hh,
    show DifferentiableAt ℝ (fun y => h y + Complex.I * f y) z from hh.add (hf.const_mul _),
    show DifferentiableAt ℝ (fun y => h y + -Complex.I * f y) z from hh.add (hf.const_mul _),
    true_and]
  constructor
  · intro e
    have e1 := e 1
    have eI := e Complex.I
    rw [mul_one] at e1
    rw [Complex.I_mul_I, map_neg] at eI
    constructor <;> rw [e1, eI]
    · linear_combination -covariantDeriv A f z 1 * Complex.I_mul_I
    · linear_combination -covariantDeriv A f z 1 * Complex.I_mul_I
  · rintro ⟨e, e'⟩ η
    obtain ⟨e1, eI⟩ := (combination_iff
      (a := covariantDeriv A h z Complex.I + covariantDeriv A f z 1)
      (b := covariantDeriv A f z Complex.I - covariantDeriv A h z 1)).mpr
        ⟨by linear_combination e + covariantDeriv A f z 1 * Complex.I_mul_I,
          by linear_combination e' + covariantDeriv A f z 1 * Complex.I_mul_I⟩
    rw [show η = η.re • (1 : ℂ) + η.im • Complex.I by simp]
    simp only [mul_add, mul_smul_comm, mul_one, Complex.I_mul_I, map_add, map_smul, map_neg,
      eq_neg_of_add_eq_zero_left e1, sub_eq_zero.mp eI]

/-- **The equations of the horizontal components.** The form with the values `u`, `v` on `1`, `I`
is closed and coclosed exactly if `u - I v` is holomorphic and `u + I v` antiholomorphic. -/
theorem covariantDeriv_closed_coclosed_iff (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    (covariantDeriv A v z 1 - covariantDeriv A u z Complex.I = 0 ∧
        covariantDeriv A u z 1 + covariantDeriv A v z Complex.I = 0) ↔
      IsCovariantHolomorphicAt A (fun y => u y + -Complex.I * v y) z ∧
        IsCovariantAntiholomorphicAt A (fun y => u y + Complex.I * v y) z := by
  simp only [isCovariantHolomorphicAt_iff, isCovariantAntiholomorphicAt_iff,
    covariantDeriv_add_const_mul A hv hu,
    show DifferentiableAt ℝ (fun y => u y + Complex.I * v y) z from hu.add (hv.const_mul _),
    show DifferentiableAt ℝ (fun y => u y + -Complex.I * v y) z from hu.add (hv.const_mul _),
    true_and]
  rw [combination_iff]
  constructor
  · intro e
    refine ⟨?_, ?_⟩
    · linear_combination -e.1 + covariantDeriv A v z 1 * Complex.I_mul_I
    · linear_combination -e.2 + covariantDeriv A v z 1 * Complex.I_mul_I
  · intro e
    refine ⟨?_, ?_⟩
    · linear_combination -e.1 + covariantDeriv A v z 1 * Complex.I_mul_I
    · linear_combination -e.2 + covariantDeriv A v z 1 * Complex.I_mul_I

end Gauge.SeifertFlow
