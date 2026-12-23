/-
State integrals in one variable are holomorphic in their parameter.
-/
import Canon.Lemmas.AndersenKashaev.Parameter
import Canon.Lemmas.FurtherTheorems.StateIntegral.OneVariable

/-!
# State integrals in one variable as functions of their parameter

## Main result

* `Supplements.StateIntegral.exists_differentiableOn_value`: for `0 < A < B` the state integral in
  one variable is a holomorphic function of `τ = b ^ 2` in the plane without `(-∞, 0]`.
-/

noncomputable section

open Complex Filter MeasureTheory

open scoped Real Topology

namespace Supplements.StateIntegral

open FurtherTheorems.StateIntegral

variable {A : ℝ} {B : ℕ} {b : ℂ} {ε δ : ℝ}

/-- For `0 < A < B` the exponent tends to `-∞` at both ends, uniformly for bounded frequencies. -/
theorem exists_exponent_le (hA : 0 < A) (hAB : A < B) (hε : 0 ≤ ε) (hδ : 0 < δ) (K : ℝ) :
    ∃ c D : ℝ, 0 < c ∧ ∀ ω : ℂ, ‖ω‖ ≤ K → ∀ t : ℝ, exponent A B ω ε δ t ≤ D - c * t ^ 2 := by
  have hκ : 0 < min A (B - A) := lt_min hA (sub_pos.2 hAB)
  set κ := min A (B - A) with hκ'
  have hc : 0 < κ * δ / 2 := by positivity
  refine ⟨κ * δ / 2, K * ε + (K * (1 + δ)) ^ 2 / (4 * (κ * δ / 2)), hc, fun ω hω t => ?_⟩
  have h₁ : A * t - B * max t 0 ≤ -(κ * |t|) := by
    rcases le_total 0 t with h | h
    · rw [max_eq_left h, abs_of_nonneg h]
      linarith [mul_le_mul_of_nonneg_right (min_le_right A (B - A)) h]
    · rw [max_eq_right h, abs_of_nonpos h]
      linarith [mul_le_mul_of_nonneg_right (min_le_left A (B - A)) (neg_nonneg.2 h)]
  have h₂ : 0 ≤ ε + δ * |t| := by positivity
  have h₃ := mul_le_mul_of_nonneg_right h₁ h₂
  have h₄ : ω.re * t ≤ K * |t| := (le_abs_self _).trans (abs_mul ω.re t ▸
    mul_le_mul_of_nonneg_right ((abs_re_le_norm ω).trans hω) (abs_nonneg t))
  have h₅ : -ω.im * (ε + δ * |t|) ≤ K * (ε + δ * |t|) := mul_le_mul_of_nonneg_right
    ((neg_le_abs _).trans ((abs_im_le_norm ω).trans hω)) h₂
  have h₆ : K * (1 + δ) * |t| - κ * δ / 2 * t ^ 2 ≤ (K * (1 + δ)) ^ 2 / (4 * (κ * δ / 2)) := by
    rw [le_div_iff₀ (by positivity), ← sq_abs t]
    linarith [sq_nonneg (2 * (κ * δ / 2) * |t| - K * (1 + δ))]
  have h₇ : 0 ≤ κ * |t| * ε := by positivity
  generalize (K * (1 + δ)) ^ 2 / (4 * (κ * δ / 2)) = D at h₆ ⊢
  rw [exponent]
  linarith [congrArg (κ * δ * ·) (sq_abs t)]

/-- For `0 < A < B` the integral over a line with turned up ends is holomorphic in `b`. -/
theorem differentiableAt_integral_turnedIntegrand (hA : 0 < A) (hAB : A < B) (hb : 0 < b.re)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (h : δ * |b.im| < b.re)
    (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) (l m : ℂ) :
    DifferentiableAt ℂ (fun b => ∫ t, turnedIntegrand A B b (l * b - m / b) ε δ t) b := by
  obtain ⟨C, hC⟩ := exists_norm_turnedIntegrand hb hε hδ.le h h' A B
  obtain ⟨c, D, hc, hD⟩ := exists_exponent_le hA hAB hε hδ (‖l * b - m / b‖ + 1)
  have hω : ContinuousAt (fun b : ℂ => ‖l * b - m / b‖) b :=
    ((continuousAt_const.mul continuousAt_id).sub
      (continuousAt_const.div continuousAt_id (ne_zero_of_re_pos hb))).norm
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hC.and
    ((eventually_below_poles hb h h').and (hω.eventually_lt continuousAt_const (lt_add_one _))))
  refine AndersenKashaev.differentiableAt_integral_of_dominated hr (bound := fun t =>
    Real.exp C * (Real.exp (2 * π * D) * Real.exp (-(2 * π * c) * t ^ 2)))
    (fun a ha => ?_) ?_ fun t a ha => ?_
  · obtain ⟨-, ⟨hb, h, h'⟩, -⟩ := hball a ha
    exact aestronglyMeasurable_turnedIntegrand hb hδ.le h h'
  · exact ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).const_mul _
  · obtain ⟨hC, ⟨hb, h, h'⟩, hω⟩ := hball a ha
    constructor
    · have h₁ := DifferentiableAt.comp (f := fun a : ℂ => (a, (t : ℂ) + (ε + δ * |t|) * I)) a
        (FurtherNotions.differentiableAt_faddeevPhiC hb (ne_pole hb hδ.le h h' (by simp)))
          (differentiableAt_id.prodMk (differentiableAt_const _))
      have h₂ : DifferentiableAt ℂ (fun a : ℂ => l * a - m / a) a :=
        (differentiableAt_id.const_mul l).sub
          ((differentiableAt_const m).div differentiableAt_id (ne_zero_of_re_pos hb))
      exact ((h₁.pow B).mul_const _).mul ((((h₂.const_mul (2 * π)).mul_const _).const_add _).cexp)
    · refine ((hC _ t).2).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith [mul_le_mul_of_nonneg_left (hD _ hω.le t) Real.two_pi_pos.le]

/-- **For `0 < A < B` the state integral in one variable is a holomorphic function** of `τ = b ^ 2`
in the plane without `(-∞, 0]`. -/
theorem exists_differentiableOn_value (hA : 0 < A) (hAB : A < B) (l m : ℂ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F slitPlane ∧ ∀ b : ℂ, 0 < b.re →
      HasStateIntegral (fun _ _ : Unit => (A : ℂ)) (fun _ => B) (fun _ => l) (fun _ => m) b
        (F (b ^ 2)) := by
  choose! G hG using fun (b : ℂ) (hb : 0 < b.re) => exists_hasStateIntegral_unit hA hAB hb l m
  have hd (b : ℂ) (hb : 0 < b.re) : DifferentiableAt ℂ G b := by
    obtain ⟨ε, δ, h₁, -, h₂, h₃, h₄⟩ := exists_turned_line hb one_pos
    refine (differentiableAt_integral_turnedIntegrand hA hAB hb h₁.le h₂ h₃ h₄ l
      m).congr_of_eventuallyEq ?_
    filter_upwards [eventually_below_poles hb h₃ h₄] with a ⟨hb, h₃, h₄⟩
    have h := (hasStateIntegral_unit_iff (A := A) (B := B) (l := l) (m := m) rfl).2
      ⟨hb, ε, δ, ⟨h₁, h₂.le, h₃, h₄⟩,
      (integrable_turnedIntegrand_iff hb h₁.le h₂.le h₃ h₄).2
        ⟨.inl (mul_neg_of_neg_of_pos (sub_neg.2 hAB) h₂), .inl (mul_pos hA h₂)⟩, rfl⟩
    obtain ⟨p, hp⟩ := h.2.1
    exact ((hG a hb).2.2 p hp).symm.trans (h.2.2 p hp)
  have hre (τ : ℂ) (hτ : τ ∈ slitPlane) : 0 < (τ ^ (2⁻¹ : ℂ)).re := by
    rw [cpow_inv_two_re, Real.sqrt_pos]
    rcases hτ with h | h
    · positivity
    · linarith [neg_abs_le τ.re, abs_re_lt_norm.2 h]
  refine ⟨fun τ => G (τ ^ (2⁻¹ : ℂ)), fun τ hτ => ?_, fun b hb => ?_⟩
  · exact ((hd _ (hre τ hτ)).comp τ (differentiableAt_id.cpow_const hτ)).differentiableWithinAt
  · exact (congrArg (HasStateIntegral _ _ _ _ b) (congrArg G (sq_cpow_two_inv hb))).mpr (hG b hb)

end Supplements.StateIntegral

end
