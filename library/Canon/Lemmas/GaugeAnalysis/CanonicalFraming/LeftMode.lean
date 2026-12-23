/-
The holomorphic coordinate of the cylinder and the solutions of one degree of a scalar end
equation.
-/
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.LeftMode.Basic
import Canon.Lemmas.FloerApplications.Taubes.Independence.Notions
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Solutions of one degree

With `z = exp (2π (s + i t))` and `c` the mean of `σ`, the field
`leftMode σ n = exp (-c s + i (∫₀ᵗ σ - c t)) zⁿ` is periodic, has no zeros and solves
`∂ₛ + i ∂ₜ + σ`.  Every periodic field that solves this equation on a set is such a field times a
function that satisfies the Cauchy-Riemann equation there.

## Main results

* `GaugeAnalysis.hasDerivAt_discPoint_fst`, `hasDerivAt_discPoint_snd`.
* `GaugeAnalysis.hasDerivAt_leftMode_fst`, `hasDerivAt_leftMode_snd`, `dbarField_leftMode`.
-/

open scoped ContDiff
open Set Filter FarFloer.Taubes

noncomputable section

namespace GaugeAnalysis

/-- The coordinate is `exp (2π (s + i t))`. -/
theorem discPoint_eq_exp (s t : ℝ) :
    discPoint s t = Complex.exp ((2 * Real.pi : ℝ) * ((s : ℂ) + (t : ℂ) * Complex.I)) := by
  simp only [discPoint, phase]
  congr 1
  push_cast
  ring

/-- The coordinate has no zeros. -/
theorem discPoint_ne_zero (s t : ℝ) : discPoint s t ≠ 0 := Complex.exp_ne_zero _

/-- Its norm is `exp (2π s)`. -/
theorem norm_discPoint (s t : ℝ) : ‖discPoint s t‖ = Real.exp (2 * Real.pi * s) := by
  rw [discPoint, norm_phase]
  congr 1
  ring

/-- It has period one along the circle. -/
theorem periodic_discPoint (s : ℝ) : Function.Periodic (discPoint s) 1 := fun t => by
  simp only [discPoint]
  rw [← phase_add_one (-s) (-(t + 1))]
  congr 1
  ring

/-- The coordinate is smooth. -/
theorem contDiff_discPoint {n : WithTop ℕ∞} :
    ContDiff ℝ n fun q : ℝ × ℝ => discPoint q.1 q.2 := by
  simp only [discPoint_eq_exp]
  exact (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))).cexp

/-- Its derivative along the axis. -/
theorem hasDerivAt_discPoint_fst (s t : ℝ) :
    HasDerivAt (fun s' => discPoint s' t) ((2 * Real.pi : ℝ) * discPoint s t) s := by
  simp only [discPoint_eq_exp]
  have h := ((((hasDerivAt_id s).ofReal_comp).add_const ((t : ℂ) * Complex.I)).const_mul
    ((2 * Real.pi : ℝ) : ℂ)).cexp
  exact h.congr_deriv (by simp only [id, Complex.ofReal_one]; ring)

/-- Its derivative along the circle. -/
theorem hasDerivAt_discPoint_snd (s t : ℝ) :
    HasDerivAt (discPoint s) ((2 * Real.pi : ℝ) * Complex.I * discPoint s t) t := by
  rw [show discPoint s = fun t' : ℝ =>
    Complex.exp ((2 * Real.pi : ℝ) * ((s : ℂ) + (t' : ℂ) * Complex.I)) from
      funext (discPoint_eq_exp s)]
  have h := (((((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).const_add (s : ℂ)).const_mul
    ((2 * Real.pi : ℝ) : ℂ)).cexp
  exact h.congr_deriv (by simp only [id, Complex.ofReal_one]; ring)

/-- An integral power of the coordinate is the coordinate with `n` times the exponent. -/
theorem discPoint_zpow (s t : ℝ) (n : ℤ) :
    discPoint s t ^ n =
      Complex.exp (n * ((2 * Real.pi : ℝ) * ((s : ℂ) + (t : ℂ) * Complex.I))) := by
  rw [discPoint_eq_exp, ← Complex.exp_int_mul]

variable {σ : ℝ → ℝ}

/-- The exponent of a solution of one degree. -/
theorem leftMode_eq_exp (σ : ℝ → ℝ) (n : ℤ) (s t : ℝ) :
    leftMode σ n s t = Complex.exp ((((2 * Real.pi * n - mean σ) * s : ℝ) : ℂ) +
      (((∫ x in (0 : ℝ)..t, σ x) + (2 * Real.pi * n - mean σ) * t : ℝ) : ℂ) * Complex.I) := by
  rw [leftMode, discPoint_zpow, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- It has no zeros. -/
theorem leftMode_ne_zero (σ : ℝ → ℝ) (n : ℤ) (s t : ℝ) : leftMode σ n s t ≠ 0 := by
  rw [leftMode_eq_exp]
  exact Complex.exp_ne_zero _

/-- Its norm depends on `s` alone. -/
theorem norm_leftMode (σ : ℝ → ℝ) (n : ℤ) (s t : ℝ) :
    ‖leftMode σ n s t‖ = Real.exp ((2 * Real.pi * n - mean σ) * s) := by
  rw [leftMode_eq_exp, Complex.norm_exp]
  simp

/-- Solutions of two degrees differ by a power of the coordinate. -/
theorem leftMode_add (σ : ℝ → ℝ) (n : ℤ) (j : ℕ) (s t : ℝ) :
    leftMode σ (n + j) s t = leftMode σ n s t * discPoint s t ^ j := by
  simp only [leftMode, zpow_add₀ (discPoint_ne_zero s t), zpow_natCast, mul_assoc]

/-- A primitive of a smooth function is smooth. -/
theorem contDiff_primitive (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ fun t => ∫ x in (0 : ℝ)..t, σ x := by
  have hd : ∀ t, HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, σ x) (σ t) t := fun t =>
    hσ.continuous.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun t => (hd t).differentiableAt, by rwa [funext fun t => (hd t).deriv]⟩

/-- Its derivative along the axis. -/
theorem hasDerivAt_leftMode_fst (σ : ℝ → ℝ) (n : ℤ) (s t : ℝ) :
    HasDerivAt (fun s' => leftMode σ n s' t)
      (((2 * Real.pi * n - mean σ : ℝ) : ℂ) * leftMode σ n s t) s := by
  simp only [leftMode_eq_exp]
  have h := ((((hasDerivAt_id s).const_mul (2 * Real.pi * n - mean σ)).ofReal_comp).add_const
    ((((∫ x in (0 : ℝ)..t, σ x) + (2 * Real.pi * n - mean σ) * t : ℝ) : ℂ) * Complex.I)).cexp
  exact h.congr_deriv (by simp only [id, mul_one]; ring)

/-- Its derivative along the circle. -/
theorem hasDerivAt_leftMode_snd (hσ : Continuous σ) (n : ℤ) (s t : ℝ) :
    HasDerivAt (leftMode σ n s)
      (((σ t + (2 * Real.pi * n - mean σ) : ℝ) : ℂ) * Complex.I * leftMode σ n s t) t := by
  have e : leftMode σ n s = fun t' => Complex.exp ((((2 * Real.pi * n - mean σ) * s : ℝ) : ℂ) +
      (((∫ x in (0 : ℝ)..t', σ x) + (2 * Real.pi * n - mean σ) * t' : ℝ) : ℂ) * Complex.I) :=
    funext (leftMode_eq_exp σ n s)
  rw [e]
  have h := (((((hσ.integral_hasStrictDerivAt 0 t).hasDerivAt.fun_add
    ((hasDerivAt_id t).const_mul (2 * Real.pi * n - mean σ))).ofReal_comp).mul_const
      Complex.I).const_add (((2 * Real.pi * n - mean σ) * s : ℝ) : ℂ)).cexp
  exact h.congr_deriv (by simp only [id, mul_one]; ring)

/-- It solves the equation of `σ`. -/
theorem dbarField_leftMode (hσ : Continuous σ) (n : ℤ) (s t : ℝ) :
    dbarField (leftMode σ n) s t = -(σ t : ℂ) * leftMode σ n s t := by
  rw [dbarField, timeDerivative, circleDerivative, (hasDerivAt_leftMode_fst σ n s t).deriv,
    (hasDerivAt_leftMode_snd hσ n s t).deriv]
  push_cast
  linear_combination (((σ t : ℂ) + (2 * (Real.pi : ℂ) * n - (mean σ : ℂ))) *
    leftMode σ n s t) * Complex.I_mul_I

/-- A solution of one degree is a periodic field. -/
theorem isPeriodicField_leftMode (hσ : ContDiff ℝ ∞ σ) (hp : Function.Periodic σ 1) (n : ℤ) :
    IsPeriodicField (leftMode σ n) := by
  refine ⟨?_, fun s t => ?_⟩
  · simp only [leftMode_eq_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).add
      ((Complex.ofRealCLM.contDiff.comp (((contDiff_primitive hσ).comp contDiff_snd).add
        (contDiff_const.mul contDiff_snd))).mul contDiff_const)).cexp
  · have hi : ∀ a b, IntervalIntegrable σ MeasureTheory.volume a b := fun a b =>
      hσ.continuous.intervalIntegrable a b
    have e : ∫ x in (0 : ℝ)..(t + 1), σ x = (∫ x in (0 : ℝ)..t, σ x) + mean σ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (t + 1)),
        hp.intervalIntegral_add_eq t 0, zero_add, mean]
    rw [leftMode_eq_exp, leftMode_eq_exp, e]
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩

/-- The equation of the inverse of a field without zeros at a point. -/
theorem dbarField_inv {f : ℝ → ℝ → ℂ} {s t : ℝ} (h : f s t ≠ 0)
    (hf : DifferentiableAt ℝ (fun s' => f s' t) s) (hf' : DifferentiableAt ℝ (f s) t) :
    dbarField (fun s t => (f s t)⁻¹) s t = -dbarField f s t / f s t ^ 2 := by
  simp only [dbarField, timeDerivative, circleDerivative]
  rw [(hf.hasDerivAt.fun_inv h).deriv, (hf'.hasDerivAt.fun_inv h).deriv]
  ring

/-- A function of the coordinate satisfies the Cauchy-Riemann equation. -/
theorem dbarField_comp_discPoint {h : ℂ → ℂ} {s t : ℝ}
    (hh : DifferentiableAt ℂ h (discPoint s t)) :
    HasDerivAt (fun s' => h (discPoint s' t))
        (deriv h (discPoint s t) * ((2 * Real.pi : ℝ) * discPoint s t)) s ∧
      HasDerivAt (fun t' => h (discPoint s t'))
        (deriv h (discPoint s t) * ((2 * Real.pi : ℝ) * Complex.I * discPoint s t)) t ∧
      dbarField (fun s t => h (discPoint s t)) s t = 0 := by
  have h1 := hh.hasDerivAt.comp s (hasDerivAt_discPoint_fst s t)
  have h2 := hh.hasDerivAt.comp t (hasDerivAt_discPoint_snd s t)
  refine ⟨h1, h2, ?_⟩
  rw [dbarField, timeDerivative, circleDerivative]
  erw [h1.deriv, h2.deriv]
  linear_combination (deriv h (discPoint s t) * ((2 * Real.pi : ℝ) : ℂ) * discPoint s t) *
    Complex.I_mul_I

end GaugeAnalysis

end
