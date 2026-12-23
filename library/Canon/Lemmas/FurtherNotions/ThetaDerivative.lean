/-
The derivatives of theta functions in genus one.
-/
import Canon.Geometry.Manifold.RiemannSurface.ThetaFunction
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The derivatives of theta functions with characteristics in genus one

## Main results

* `FurtherNotions.ThetaDerivative.iteratedDeriv_theta`: the derivatives of the theta function, term by
  term.
-/

noncomputable section

open Set RiemannSurface
open scoped Real

namespace FurtherNotions.ThetaDerivative

variable {τ : ℂ} (μ ν : Fin 1 → ℂ)

/-- The terms are those of Jacobi's theta function, up to a factor. -/
theorem thetaTerm_eq (w : ℂ) (p : Fin 1 → ℤ) : thetaTerm !![τ] μ ν (fun _ => w) p =
    Complex.exp (π * Complex.I * μ 0 ^ 2 * τ + 2 * π * Complex.I * μ 0 * (w + ν 0)) *
      jacobiTheta₂_term (p 0) (w + ν 0 + μ 0 * τ) τ := by
  rw [thetaTerm, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  simp [Matrix.mulVec, dotProduct]
  ring

/-- The derivatives of a term. -/
theorem hasDerivAt_term (d : ℕ) (p : Fin 1 → ℤ) (w : ℂ) :
    HasDerivAt (fun w => thetaTerm !![τ] μ ν (fun _ => w) p * (2 * π * Complex.I * (p 0 + μ 0)) ^ d)
      (thetaTerm !![τ] μ ν (fun _ => w) p * (2 * π * Complex.I * (p 0 + μ 0)) ^ (d + 1)) w := by
  have h : ∀ w, thetaTerm !![τ] μ ν (fun _ => w) p =
      Complex.exp (2 * π * Complex.I * (p 0 + μ 0) * w +
        (π * Complex.I * (p 0 + μ 0) ^ 2 * τ +
          2 * π * Complex.I * (p 0 + μ 0) * ν 0)) := fun w => by
    rw [thetaTerm]
    congr 1
    simp [Matrix.mulVec, dotProduct]
    ring
  simp only [h]
  refine ((((hasDerivAt_id w).const_mul
    (2 * π * Complex.I * (p 0 + μ 0))).add_const _).cexp.mul_const _).congr_deriv ?_
  simp only [id, mul_one, pow_succ]
  ring

/-- The terms and their derivatives are bounded on balls by a convergent series. -/
theorem exists_summable (hτ : 0 < τ.im) (d : ℕ) (z : ℂ) : ∃ u : (Fin 1 → ℤ) → ℝ, Summable u ∧
    ∀ p, ∀ w ∈ Metric.ball z 1,
      ‖thetaTerm !![τ] μ ν (fun _ => w) p * (2 * π * Complex.I * (p 0 + μ 0)) ^ d‖ ≤ u p := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall z 1).exists_bound_of_continuousOn
    (f := fun w => Complex.exp (π * Complex.I * μ 0 ^ 2 * τ + 2 * π * Complex.I * μ 0 * (w + ν 0)))
    (Continuous.continuousOn (by fun_prop))
  set S := |(z + ν 0 + μ 0 * τ).im| + 1
  have h1 := fun k => summable_pow_mul_jacobiTheta₂_term_bound S hτ k
  refine ⟨fun p => C * (|p 0| ^ d * Real.exp (-π * (τ.im * p 0 ^ 2 - 2 * S * |p 0|)) +
    ‖μ 0‖ ^ d * (|p 0| ^ 0 * Real.exp (-π * (τ.im * p 0 ^ 2 - 2 * S * |p 0|)))) *
      ((2 * π) ^ d * 2 ^ (d - 1)), ?_, fun p w hw => ?_⟩
  · exact (Equiv.funUnique (Fin 1) ℤ).summable_iff.2
      ((((h1 d).add ((h1 0).mul_left _)).mul_left C).mul_right _)
  · have h2 := hC w (Metric.ball_subset_closedBall hw)
    have h3 : ‖jacobiTheta₂_term (p 0) (w + ν 0 + μ 0 * τ) τ‖ ≤
        Real.exp (-π * (τ.im * p 0 ^ 2 - 2 * S * |p 0|)) := by
      refine norm_jacobiTheta₂_term_le hτ ?_ le_rfl _
      have h4 := (Complex.abs_im_le_norm (w - z)).trans (mem_ball_iff_norm.1 hw).le
      have h5 := abs_add_le (z + ν 0 + μ 0 * τ).im (w - z).im
      rw [← Complex.add_im, show z + ν 0 + μ 0 * τ + (w - z) = w + ν 0 + μ 0 * τ by ring] at h5
      exact h5.trans (add_le_add_right h4 _)
    have h4 : ‖(2 * π * Complex.I * (p 0 + μ 0)) ^ d‖ ≤
        (2 * π) ^ d * (2 ^ (d - 1) * (|p 0| ^ d + ‖μ 0‖ ^ d)) := by
      have h4 : ‖2 * π * Complex.I * (p 0 + μ 0)‖ ≤ 2 * π * (|p 0| + ‖μ 0‖) := by
        rw [norm_mul]
        refine mul_le_mul (by simp [abs_of_pos Real.pi_pos]) ((norm_add_le _ _).trans_eq ?_)
          (norm_nonneg _) (by positivity)
        rw [Complex.norm_intCast, Int.cast_abs]
      rw [norm_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) h4 d).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (add_pow_le (by positivity) (norm_nonneg _) d) (by positivity)
    rw [thetaTerm_eq, norm_mul, norm_mul]
    have h5 := mul_le_mul (mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2)) h4
      (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans h2) (Real.exp_pos _).le)
    refine h5.trans_eq ?_
    ring

/-- The derivatives of the theta function, term by term. -/
theorem iteratedDeriv_theta (hτ : 0 < τ.im) (d : ℕ) (z : ℂ) :
    iteratedDeriv d (fun w => thetaWithCharacteristic !![τ] μ ν fun _ => w) z =
      ∑' p, thetaTerm !![τ] μ ν (fun _ => z) p * (2 * π * Complex.I * (p 0 + μ 0)) ^ d := by
  induction d generalizing z with
  | zero => simp [thetaWithCharacteristic]
  | succ d ih =>
    obtain ⟨u, hu, hle⟩ := exists_summable μ ν hτ d z
    rw [iteratedDeriv_succ,
      show iteratedDeriv d (fun w => thetaWithCharacteristic !![τ] μ ν fun _ => w) = fun w =>
        ∑' p, thetaTerm !![τ] μ ν (fun _ => w) p * (2 * π * Complex.I * (p 0 + μ 0)) ^ d from
          funext ih]
    refine (Complex.hasSum_deriv_of_summable_norm hu (fun p w _ =>
      (hasDerivAt_term μ ν d p w).differentiableAt.differentiableWithinAt) Metric.isOpen_ball hle
        (Metric.mem_ball_self one_pos)).tsum_eq.symm.trans ?_
    exact tsum_congr fun p => (hasDerivAt_term μ ν d p z).deriv

end FurtherNotions.ThetaDerivative

end
