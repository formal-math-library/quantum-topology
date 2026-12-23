/-
Solutions on the cylinder that extend smoothly over the origin of the plane.
-/
import Canon.Lemmas.FloerApplications.Taubes.CylinderCauchy
import Canon.Lemmas.FloerApplications.Taubes.CylinderEstimate
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Canon.Lemmas.FloerAnalysis.LP.LineRemovable
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerApplications.Taubes.CylinderEstimate.Basic

/-!
# Extension over the origin

For `w = exp (2π (s + i t))` a solution of `∂ₛ u + i ∂ₜ u = 2π w̄ (f w - μ w ū)` that grows slowly
at the bottom of the cylinder is the pullback of a solution on the plane.  Cauchy's formula on the
cylinder, applied to differences along the circles, bounds both derivatives by `exp (3π s / 2)`,
so the function on the plane is continuous at the origin with derivatives in `L³`, and interior
regularity applies.

## Main result

* `FarFloer.Taubes.exists_contDiff_of_cylinder`
-/

open scoped ContDiff ComplexConjugate Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarFloer.Taubes

namespace PlaneRegularity

/-- The point `exp (2π (s + i t))` of the plane. -/
private theorem phase_neg_neg (s t : ℝ) :
    phase (-s) (-t) =
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * ((s : ℂ) + (t : ℂ) * Complex.I)) := by
  rw [phase]
  push_cast
  ring_nf

private theorem norm_phase_neg_neg (s t : ℝ) :
    ‖phase (-s) (-t)‖ = Real.exp (2 * Real.pi * s) := by
  rw [norm_phase, mul_neg, neg_neg]

private theorem phase_mem_ball {s : ℝ} (hs : s ≤ 0) (t : ℝ) :
    phase (-s) (-t) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_phase_neg_neg, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hs

private theorem exp_sub_le {ε s : ℝ} (hε' : ε ≤ 1 / 2) (hs : s ≤ 0) :
    Real.exp ((2 * Real.pi - ε) * s) ≤ Real.exp (3 * Real.pi / 2 * s) := by
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right ?_ hs)
  linarith [Real.pi_gt_three]

/-- Away from the circle the kernel and an exponential gain are below the band weight. -/
theorem exp_div_sqrt_min_le {y : ℝ} (hy : 0 < y) :
    Real.exp (-(Real.pi / 2 * y)) / Real.sqrt (min y 1) ≤ 8 * bandWeight 1 y := by
  have h0 : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have h2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  rw [bandWeight, div_one, mul_one_div,
    div_le_div_iff₀ (Real.sqrt_pos.2 (lt_min hy one_pos)) (by positivity)]
  rcases le_total y 1 with h | h
  · rw [min_eq_left h]
    have h1 : Real.sqrt y ≤ 1 := Real.sqrt_le_one.2 h
    have he : Real.exp (-(Real.pi / 2 * y)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    refine (mul_le_of_le_one_left (by positivity) he).trans ?_
    nlinarith [pow_le_pow_left₀ (by positivity) (show 1 + Real.sqrt y ≤ 2 by linarith) 2]
  · rw [min_eq_right h, Real.sqrt_one, mul_one]
    have h1 : 1 ≤ Real.sqrt y := Real.one_le_sqrt.2 h
    have h3 : (1 + Real.sqrt y) ^ 2 ≤ 4 * y := by nlinarith
    have h4 : Real.sqrt y ≤ y := by nlinarith
    have h5 : 2 * Real.sqrt y * (1 + Real.sqrt y) ^ 2 ≤ 8 * y ^ 2 := by
      nlinarith [mul_le_mul h4 h3 (by positivity) hy.le]
    have h6 : y ^ 2 ≤ Real.exp (Real.pi / 2 * y) := by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Real.pi / 2 * y by positivity)
      nlinarith [mul_nonneg (sq_nonneg y)
          (show 0 ≤ Real.pi ^ 2 - 8 by nlinarith [Real.pi_gt_three]),
        Real.pi_pos]
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith

/-- Cauchy's formula for a field of mean zero below the height `b`. -/
theorem norm_le_of_dbar_le {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u) {σ b ε M C D : ℝ}
    (hmean : mode u 0 σ = 0) (hσ : σ ≤ b - 1) (hε : ε ≤ 1 / 2) (hD : 0 ≤ D)
    (hM : ∀ t, ‖u b t‖ ≤ M) (hC : ∀ s t, s ≤ σ → ‖u s t‖ ≤ C * Real.exp (-ε * s))
    (hd : ∀ s t, s ≤ b → ‖dbarField u s t‖ ≤ D * Real.exp (3 * Real.pi / 2 * s)) :
    ‖u σ 0‖ ≤ 4 * Real.exp (2 * Real.pi) * M * Real.exp (-(3 * Real.pi / 2 * (b - σ))) +
      64 * Real.exp (2 * Real.pi) * D * Real.exp (3 * Real.pi / 2 * σ) := by
  set c := 3 * Real.pi / 2 with hc
  set E := Real.exp (2 * Real.pi) with hE
  have hπ := Real.pi_gt_three
  set N := 32 * E * D * Real.exp (c * σ)
  set φ := fun s => 32 * E * D * Real.exp (c * σ) * bandWeight 1 |s - σ|
  have hband : ContinuousOn φ {s | s ≠ σ} := by
    refine continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun s hs => ?_)
    have : 0 < Real.sqrt |s - σ| := Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 hs))
    positivity
  have hN : ∀ x y, x ≤ y → σ ∉ Icc x y → ∫ s in x..y, φ s ≤ N := fun x y hxy hne => by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_of_le_one_right (by positivity)
      ((integral_bandWeight_le one_pos hxy hne).trans_eq Real.sqrt_one)
  have hφ : ∀ s, s ≤ b → s ≠ σ →
      ∫ t in (0 : ℝ)..1, ‖dbarField u s t‖ * ‖cauchyKernel (s - σ) t‖ ≤ φ s := fun s hs hne => by
    have hk := continuous_cauchyKernel (sub_ne_zero.2 hne)
    have hi : IntervalIntegrable (fun t => ‖dbarField u s t‖ * ‖cauchyKernel (s - σ) t‖)
        volume 0 1 :=
      ((((continuous_dbarField hu).comp (Continuous.prodMk_right s)).norm).mul
        hk.norm).intervalIntegrable _ _
    have hy : 0 < |s - σ| := abs_pos.2 (sub_ne_zero.2 hne)
    refine (intervalIntegral.integral_mono_on zero_le_one hi
      ((hk.norm.intervalIntegrable _ _).const_mul (D * Real.exp (c * s))) fun t _ =>
        mul_le_mul_of_nonneg_right (hd s t hs) (norm_nonneg _)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_norm_cauchyKernel_le (sub_ne_zero.2 hne))
      (by positivity)).trans ?_
    have he : Real.exp (c * s) * Real.exp (-(2 * Real.pi * |s - σ|)) ≤
        Real.exp (c * σ) * Real.exp (-(Real.pi / 2 * |s - σ|)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [le_abs_self (s - σ), Real.pi_pos]
    calc D * Real.exp (c * s) *
          (4 * E * Real.exp (-(2 * Real.pi * |s - σ|)) / Real.sqrt (min |s - σ| 1))
        = 4 * E * D * (Real.exp (c * s) * Real.exp (-(2 * Real.pi * |s - σ|))) /
            Real.sqrt (min |s - σ| 1) := by ring
      _ ≤ 4 * E * D * (Real.exp (c * σ) * Real.exp (-(Real.pi / 2 * |s - σ|))) /
            Real.sqrt (min |s - σ| 1) := by gcongr
      _ = 4 * E * D * Real.exp (c * σ) *
            (Real.exp (-(Real.pi / 2 * |s - σ|)) / Real.sqrt (min |s - σ| 1)) := by ring
      _ ≤ 4 * E * D * Real.exp (c * σ) * (8 * bandWeight 1 |s - σ|) := by
          gcongr
          exact exp_div_sqrt_min_le hy
      _ = φ s := by ring
  have hlim : Tendsto (fun n : ℝ => C * Real.exp (-ε * σ) * (4 * E) *
      Real.exp (-((2 * Real.pi - ε) * n)) + 4 * E * M * Real.exp (-(c * (b - σ))) + 2 * N) atTop
      (𝓝 (0 + 4 * E * M * Real.exp (-(c * (b - σ))) + 2 * N)) := by
    refine (Tendsto.add_const _ ?_).add_const _
    have h := ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (show 0 < 2 * Real.pi - ε by linarith)))).const_mul
        (C * Real.exp (-ε * σ) * (4 * E)))
    simpa [Function.comp_def] using h
  rw [show 4 * E * M * Real.exp (-(c * (b - σ))) + 64 * E * D * Real.exp (c * σ) =
    0 + 4 * E * M * Real.exp (-(c * (b - σ))) + 2 * N by simp only [N]; ring]
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := norm_sub_mode_le hu (a := σ - n) (b := b) (by linarith) (by linarith) hband
    (fun s hs hne => hφ s hs.2 hne) (fun x y _ hxy _ hne => hN x y hxy hne)
  rw [hmean, sub_zero] at h
  refine h.trans ?_
  have p1 : ‖cauchyPairing u σ (σ - n)‖ ≤
      C * Real.exp (-ε * σ) * (4 * E) * Real.exp (-((2 * Real.pi - ε) * n)) := by
    refine (norm_cauchyPairing_le hu (by linarith) fun t => hC (σ - n) t (by linarith)).trans_eq ?_
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (lt_of_lt_of_le one_pos hn), min_eq_right hn,
      Real.sqrt_one, div_one, show C * Real.exp (-ε * (σ - n)) * (4 * Real.exp (2 * Real.pi) *
        Real.exp (-(2 * Real.pi * n))) = C * (4 * E) *
          (Real.exp (-ε * (σ - n)) * Real.exp (-(2 * Real.pi * n))) by ring,
      ← Real.exp_add, show -ε * (σ - n) + -(2 * Real.pi * n) =
        -ε * σ + -((2 * Real.pi - ε) * n) by ring, Real.exp_add]
    ring
  have p2 : ‖cauchyPairing u σ b‖ ≤ 4 * E * M * Real.exp (-(c * (b - σ))) := by
    refine (norm_cauchyPairing_le hu (by linarith) hM).trans ?_
    rw [abs_of_pos (show 0 < b - σ by linarith), min_eq_right (show 1 ≤ b - σ by linarith),
      Real.sqrt_one, div_one]
    have : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    rw [show M * (4 * Real.exp (2 * Real.pi) * Real.exp (-(2 * Real.pi * (b - σ)))) =
      4 * E * M * Real.exp (-(2 * Real.pi * (b - σ))) by ring]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith [Real.pi_pos]
  linarith

variable {f μ : ℂ → ℂ} {u : ℝ → ℝ → ℂ} {ε C : ℝ}

private theorem isPeriodicField_difference (hu : IsPeriodicField u) (p q : ℝ) :
    IsPeriodicField fun s t => u s (t + p) - u s (t + q) :=
  ⟨(hu.smooth.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))).sub
    (hu.smooth.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))), fun s t => by
      simp only [add_right_comm t 1 _, hu.periodic s _]⟩

private theorem dbarField_difference (hu : IsPeriodicField u) (p q s t : ℝ) :
    dbarField (fun s t => u s (t + p) - u s (t + q)) s t =
      dbarField u s (t + p) - dbarField u s (t + q) := by
  have h1 := fun r => (hu.hasDerivAt_fst s r).differentiableAt
  have h2 := fun r => (hu.hasDerivAt_snd s r).differentiableAt
  have h3 := fun r => HasDerivAt.comp_add_const t r (h2 (t + r)).hasDerivAt
  simp only [dbarField, timeDerivative, circleDerivative,
    ((h1 (t + p)).hasDerivAt.fun_sub (h1 (t + q)).hasDerivAt).deriv,
    ((h3 p).fun_sub (h3 q)).deriv]
  ring

private theorem mode_difference (hu : IsPeriodicField u) (p q σ : ℝ) :
    mode (fun s t => u s (t + p) - u s (t + q)) 0 σ = 0 := by
  have e : ∀ r, ∫ t in (0 : ℝ)..1, u σ (t + r) = ∫ t in (0 : ℝ)..1, u σ t := fun r => by
    have h := (hu.periodic σ).intervalIntegral_add_eq r 0
    rw [zero_add] at h
    rw [intervalIntegral.integral_comp_add_right (u σ) r, zero_add, add_comm (1 : ℝ), h]
  have hi : ∀ r, IntervalIntegrable (fun t => u σ (t + r)) volume 0 1 := fun r =>
    ((hu.continuous_right σ).comp (continuous_add_const r)).intervalIntegrable _ _
  rw [mode_zero, intervalIntegral.integral_sub (hi p) (hi q), e, e, sub_self]

/-- The derivative along the circles decays at the bottom. -/
theorem exists_norm_circleDerivative_le (hf : ContDiff ℝ ∞ f) (hμ : ContDiff ℝ ∞ μ)
    (hu : IsPeriodicField u) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (hb : ∀ s t, s ≤ 0 → ‖u s t‖ ≤ C * Real.exp (-ε * s))
    (heq : ∀ s t, dbarField u s t = ((2 * Real.pi : ℝ) : ℂ) * conj (phase (-s) (-t)) *
      (f (phase (-s) (-t)) - μ (phase (-s) (-t)) * conj (u s t))) :
    ∃ K, ∀ s t, s ≤ 0 → ‖circleDerivative u s t‖ ≤ K * Real.exp (3 * Real.pi / 2 * s) := by
  set c := 3 * Real.pi / 2 with hc
  have hc0 : 0 < c := by positivity
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (by simpa using hb 0 0 le_rfl)
  set E := Real.exp (2 * Real.pi) with hE
  have hball : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  obtain ⟨Lf, hLf⟩ := (hf.of_le (m := 1) (by simp)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : ℂ) 1) hball
  obtain ⟨Lμ, hLμ⟩ := (hμ.of_le (m := 1) (by simp)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : ℂ) 1) hball
  obtain ⟨Bf, hBf⟩ := hball.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨Bμ, hBμ⟩ := hball.exists_bound_of_continuousOn hμ.continuous.continuousOn
  have hBf0 : 0 ≤ Bf := (norm_nonneg _).trans (hBf 0 (by simp))
  have hBμ0 : 0 ≤ Bμ := (norm_nonneg _).trans (hBμ 0 (by simp))
  set P := 2 * Real.pi * (2 * Real.pi * (Bf + Lf + Bμ + Lμ) + Bμ) + 1
  have hP : 1 ≤ P := le_add_of_nonneg_left (by positivity)
  have hdiff : ∀ s t hh, s ≤ 0 → ‖dbarField u s (t + hh) - dbarField u s t‖ ≤
      P * Real.exp (2 * Real.pi * s) *
        (|hh| * (1 + ‖u s (t + hh)‖) + ‖u s (t + hh) - u s t‖) := by
    intro s t hh hs
    set z := phase (-s) (-t) with hz
    set z' := phase (-s) (-(t + hh)) with hz'
    set x := u s t
    set x' := u s (t + hh)
    have hδ : ‖z' - z‖ ≤ ‖z‖ * (2 * Real.pi * |hh|) := by
      rw [hz, hz', phase_neg_neg, phase_neg_neg, show ((2 * Real.pi : ℝ) : ℂ) *
        ((s : ℂ) + ((t + hh : ℝ) : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) *
          ((s : ℂ) + (t : ℂ) * Complex.I) + Complex.I * ((2 * Real.pi * hh : ℝ) : ℂ) by
        push_cast; ring, Complex.exp_add, ← mul_sub_one, norm_mul]
      refine mul_le_mul_of_nonneg_left (Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_)
        (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
    have hn : ‖z‖ = Real.exp (2 * Real.pi * s) := norm_phase_neg_neg s t
    have hn1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 (phase_mem_ball hs t)
    have h1 : ‖f z' - f z‖ ≤ Lf * (2 * Real.pi * |hh|) := by
      refine (hLf.norm_sub_le (phase_mem_ball hs _) (phase_mem_ball hs _)).trans ?_
      exact mul_le_mul_of_nonneg_left (hδ.trans (mul_le_of_le_one_left (by positivity) hn1))
        Lf.coe_nonneg
    have h2 : ‖μ z' - μ z‖ ≤ Lμ * (2 * Real.pi * |hh|) := by
      refine (hLμ.norm_sub_le (phase_mem_ball hs _) (phase_mem_ball hs _)).trans ?_
      exact mul_le_mul_of_nonneg_left (hδ.trans (mul_le_of_le_one_left (by positivity) hn1))
        Lμ.coe_nonneg
    have hA : ‖f z' - μ z' * conj x'‖ ≤ Bf + Bμ * ‖x'‖ := by
      refine (norm_sub_le _ _).trans (add_le_add (hBf _ (phase_mem_ball hs _)) ?_)
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hBμ _ (phase_mem_ball hs _)) (norm_nonneg _)
    have hA' : ‖(f z' - μ z' * conj x') - (f z - μ z * conj x)‖ ≤
        Lf * (2 * Real.pi * |hh|) + Lμ * (2 * Real.pi * |hh|) * ‖x'‖ + Bμ * ‖x' - x‖ := by
      rw [show (f z' - μ z' * conj x') - (f z - μ z * conj x) =
        (f z' - f z) - (μ z' - μ z) * conj x' - μ z * conj (x' - x) by rw [map_sub]; ring]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 ?_)) ?_)
      · rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      · rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hBμ _ (phase_mem_ball hs _)) (norm_nonneg _)
    rw [heq, heq, ← hz, ← hz', mul_assoc, mul_assoc, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.two_pi_pos,
      show conj z' * (f z' - μ z' * conj x') - conj z * (f z - μ z * conj x) =
        conj (z' - z) * (f z' - μ z' * conj x') +
          conj z * ((f z' - μ z' * conj x') - (f z - μ z * conj x)) by rw [map_sub]; ring]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      (norm_mul_le_of_le ((Complex.norm_conj _).trans_le hδ) hA)
      (norm_mul_le_of_le (Complex.norm_conj z).le hA'))) Real.two_pi_pos.le).trans ?_
    rw [← hn]
    have h0 : 0 ≤ ‖z‖ * (|hh| * (1 + ‖x'‖) + ‖x' - x‖) := by positivity
    have e1 : 0 ≤ ‖z‖ * |hh| * (2 * Real.pi * (2 * Real.pi)) *
        ((Bμ + Lμ) + (Bf + Lf) * ‖x'‖) := by positivity
    have e2 : 0 ≤ ‖z‖ * (|hh| * (1 + ‖x'‖)) * (2 * Real.pi * Bμ) := by positivity
    have e3 : 0 ≤ ‖z‖ * ‖x' - x‖ * (2 * Real.pi * (2 * Real.pi)) *
        (Bf + Lf + Bμ + Lμ) := by positivity
    simp only [P]
    nlinarith
  -- the height below which the integral against the kernel absorbs
  set b := min 0 (Real.log (1 / (128 * E * P)) / c)
  have hb0 : b ≤ 0 := min_le_left _ _
  have habs : 64 * E * P * Real.exp (c * b) ≤ 1 / 2 := by
    have h : Real.exp (c * b) ≤ 1 / (128 * E * P) := by
      refine (Real.exp_le_exp.2 (show c * b ≤ Real.log (1 / (128 * E * P)) from ?_)).trans_eq
        (Real.exp_log (by positivity))
      have := mul_le_mul_of_nonneg_left (min_le_right 0 (Real.log (1 / (128 * E * P)) / c)) hc0.le
      rwa [mul_div_cancel₀ _ hc0.ne'] at this
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    have : E ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    ring
  obtain ⟨L, hL⟩ := hu.circleDerivative.exists_bound (1 - b)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 0 (by rw [abs_zero]; linarith))
  set Q := 8 * E * L + (1 + C + L)
  set K := 4 * E * Real.exp (-(c * b)) * L + 64 * E * P * (1 + C + L + Q)
  have key : ∀ hh σ τ, σ ≤ b - 1 → ‖u σ (τ + hh) - u σ τ‖ ≤ K * Real.exp (c * σ) * |hh| := by
    intro hh
    set S := (fun q : ℝ × ℝ => Real.exp (ε * q.1) * ‖u q.1 (q.2 + hh) - u q.1 q.2‖) ''
      {q | q.1 ≤ b - 1}
    have hS : BddAbove S := by
      refine ⟨2 * C, ?_⟩
      rintro _ ⟨⟨s, t⟩, hs, rfl⟩
      have hs0 : s ≤ 0 := by have : s ≤ b - 1 := hs; linarith
      refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hb _ _ hs0) (hb _ _ hs0))) (Real.exp_pos _).le).trans_eq ?_
      rw [show Real.exp (ε * s) * (C * Real.exp (-ε * s) + C * Real.exp (-ε * s)) =
        2 * C * (Real.exp (ε * s) * Real.exp (-ε * s)) by ring, ← Real.exp_add]
      simp
    set G := sSup S
    have hG0 : 0 ≤ G := le_csSup_of_le hS ⟨(b - 1, 0), le_refl (b - 1), rfl⟩ (by positivity)
    have hband : ∀ s t, b - 1 ≤ s → s ≤ b → ‖u s (t + hh) - u s t‖ ≤ L * |hh| := fun s t h1 h2 => by
      have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := u s) (f' := circleDerivative u s) (fun r _ =>
          ((hu.hasDerivAt_snd s r).differentiableAt.hasDerivAt).hasDerivWithinAt)
        (fun r _ => hL s r (abs_le.2 ⟨by linarith, by linarith⟩)) (mem_univ t) (mem_univ (t + hh))
      simpa using this
    have hall : ∀ s t, s ≤ b →
        ‖u s (t + hh) - u s t‖ ≤ Real.exp (-ε * s) * (G + L * |hh|) := fun s t hs => by
      rcases le_or_gt s (b - 1) with h | h
      · have h1 : Real.exp (ε * s) * ‖u s (t + hh) - u s t‖ ≤ G :=
          le_csSup hS ⟨(s, t), h, rfl⟩
        calc ‖u s (t + hh) - u s t‖
            = Real.exp (-ε * s) * (Real.exp (ε * s) * ‖u s (t + hh) - u s t‖) := by
              rw [← mul_assoc, ← Real.exp_add]; simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_right (by positivity)))
              (Real.exp_pos _).le
      · refine (hband s t h.le hs).trans (le_trans (le_add_of_nonneg_left hG0) ?_)
        exact le_mul_of_one_le_left (by positivity)
          (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)))
    have main : ∀ σ τ, σ ≤ b - 1 → ‖u σ (τ + hh) - u σ τ‖ ≤
        (4 * E * Real.exp (-(c * b)) * (L * |hh|) +
          64 * E * (P * (|hh| * (1 + C + L) + G))) * Real.exp (c * σ) := by
      intro σ τ hσ
      have h := norm_le_of_dbar_le (isPeriodicField_difference hu (τ + hh) τ) (σ := σ) (b := b)
        (ε := ε) (M := L * |hh|) (C := G + L * |hh|)
        (D := P * (|hh| * (1 + C + L) + G)) (mode_difference hu _ _ σ) hσ hε'
        (by positivity) (fun t => by
          rw [← add_assoc]; exact hband b _ (by linarith) le_rfl)
        (fun s t hs => by
          rw [← add_assoc]; exact (hall s _ (by linarith)).trans_eq (mul_comm _ _))
        (fun s t hs => by
          rw [dbarField_difference hu, ← add_assoc]
          refine (hdiff s _ hh (hs.trans hb0)).trans ?_
          have he := exp_sub_le hε' (hs.trans hb0)
          have h1 : 1 ≤ Real.exp (-ε * s) :=
            Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by linarith) (hs.trans hb0))
          have hx := hb s (t + τ + hh) (hs.trans hb0)
          calc P * Real.exp (2 * Real.pi * s) * (|hh| * (1 + ‖u s (t + τ + hh)‖) +
                ‖u s (t + τ + hh) - u s (t + τ)‖)
              ≤ P * Real.exp (2 * Real.pi * s) *
                  (Real.exp (-ε * s) * (|hh| * (1 + C + L) + G)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                nlinarith [hall s (t + τ) hs, mul_le_mul_of_nonneg_left hx (abs_nonneg hh),
                  mul_le_mul_of_nonneg_left h1 (abs_nonneg hh)]
            _ = P * (|hh| * (1 + C + L) + G) * Real.exp ((2 * Real.pi - ε) * s) := by
                rw [show (2 * Real.pi - ε) * s = 2 * Real.pi * s + -ε * s by ring, Real.exp_add]
                ring
            _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity))
      simp only [zero_add] at h
      refine h.trans_eq ?_
      rw [← hE, show -(c * (b - σ)) = -(c * b) + c * σ by ring, Real.exp_add]
      ring
    have hGle : G ≤ Q * |hh| := by
      suffices G ≤ 4 * E * L * |hh| + (|hh| * (1 + C + L) + G) / 2 by
        simp only [Q]; nlinarith
      refine csSup_le (Set.Nonempty.image _ ⟨(b - 1, 0), le_refl (b - 1)⟩) ?_
      rintro _ ⟨⟨s, t⟩, hs, rfl⟩
      have hs' : s ≤ b - 1 := hs
      have h1 : Real.exp (ε * s) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hε (by linarith))
      refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ((main s t hs').trans ?_)
      have h2 : Real.exp (c * s) ≤ Real.exp (c * b) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hc0.le)
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      rw [add_mul, show 4 * E * Real.exp (-(c * b)) * (L * |hh|) * Real.exp (c * b) =
        4 * E * L * |hh| * (Real.exp (-(c * b)) * Real.exp (c * b)) by ring, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, mul_one]
      refine add_le_add le_rfl ?_
      have := mul_le_mul_of_nonneg_right habs (show 0 ≤ |hh| * (1 + C + L) + G by positivity)
      linarith
    intro σ τ hσ
    refine (main σ τ hσ).trans ?_
    rw [mul_right_comm K]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h0 : 0 ≤ 64 * E * P := by positivity
    simp only [K]
    nlinarith [mul_le_mul_of_nonneg_left hGle h0]
  have hlow : ∀ σ τ, σ ≤ b - 1 → ‖circleDerivative u σ τ‖ ≤ K * Real.exp (c * σ) :=
    fun σ τ hσ => by
      refine ((hu.hasDerivAt_snd σ τ).differentiableAt.hasDerivAt).le_of_lip' (by positivity)
        (Eventually.of_forall fun x => ?_)
      have := key (x - τ) σ τ hσ
      rwa [add_sub_cancel, ← Real.norm_eq_abs] at this
  refine ⟨max K (L * Real.exp (-(c * (b - 1)))), fun s t hs => ?_⟩
  rcases le_or_gt s (b - 1) with h | h
  · exact (hlow s t h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add]
    refine (hL s t (abs_le.2 ⟨by linarith, by linarith⟩)).trans ?_
    refine le_mul_of_one_le_right hL0 (Real.one_le_exp ?_)
    nlinarith

/-- Both derivatives decay and the field has a limit at the bottom. -/
theorem exists_derivative_bound (hf : ContDiff ℝ ∞ f) (hμ : ContDiff ℝ ∞ μ)
    (hu : IsPeriodicField u) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (hb : ∀ s t, s ≤ 0 → ‖u s t‖ ≤ C * Real.exp (-ε * s))
    (heq : ∀ s t, dbarField u s t = ((2 * Real.pi : ℝ) : ℂ) * conj (phase (-s) (-t)) *
      (f (phase (-s) (-t)) - μ (phase (-s) (-t)) * conj (u s t))) :
    ∃ (k₀ : ℂ) (K : ℝ), ∀ s t, s ≤ 0 →
      ‖timeDerivative u s t‖ + ‖circleDerivative u s t‖ ≤ K * Real.exp (3 * Real.pi / 2 * s) ∧
        ‖u s t - k₀‖ ≤ K * Real.exp (3 * Real.pi / 2 * s) := by
  set c := 3 * Real.pi / 2 with hc
  have hc0 : 0 < c := by positivity
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (by simpa using hb 0 0 le_rfl)
  obtain ⟨K₁, hK₁⟩ := exists_norm_circleDerivative_le hf hμ hu hε hε' hb heq
  have hball : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  obtain ⟨Bf, hBf⟩ := hball.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨Bμ, hBμ⟩ := hball.exists_bound_of_continuousOn hμ.continuous.continuousOn
  have hBμ0 : 0 ≤ Bμ := (norm_nonneg _).trans (hBμ 0 (by simp))
  have hBf0 : 0 ≤ Bf := (norm_nonneg _).trans (hBf 0 (by simp))
  set K₂ := 2 * Real.pi * (Bf + Bμ * C) + K₁
  have hK0 : 0 ≤ K₁ := by
    have := (norm_nonneg _).trans (hK₁ 0 0 le_rfl)
    simpa using this
  have htime : ∀ s t, s ≤ 0 → ‖timeDerivative u s t‖ ≤ K₂ * Real.exp (c * s) := fun s t hs => by
    have h : timeDerivative u s t = dbarField u s t - Complex.I * circleDerivative u s t := by
      simp [dbarField]
    rw [h]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul Complex.I, Complex.norm_I, one_mul, add_mul]
    refine add_le_add ?_ (hK₁ s t hs)
    have h1 : 1 ≤ Real.exp (-ε * s) :=
      Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by linarith) hs)
    rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos,
      Complex.norm_conj, norm_phase_neg_neg]
    calc 2 * Real.pi * Real.exp (2 * Real.pi * s) *
          ‖f (phase (-s) (-t)) - μ (phase (-s) (-t)) * conj (u s t)‖
        ≤ 2 * Real.pi * Real.exp (2 * Real.pi * s) * (Real.exp (-ε * s) * (Bf + Bμ * C)) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
          rw [norm_mul, Complex.norm_conj, mul_add]
          refine add_le_add ((hBf _ (phase_mem_ball hs t)).trans (le_mul_of_one_le_left hBf0 h1)) ?_
          refine (mul_le_mul (hBμ _ (phase_mem_ball hs t)) (hb s t hs) (norm_nonneg _)
            hBμ0).trans_eq ?_
          ring
      _ = 2 * Real.pi * (Bf + Bμ * C) * Real.exp ((2 * Real.pi - ε) * s) := by
          rw [show (2 * Real.pi - ε) * s = 2 * Real.pi * s + -ε * s by ring, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_sub_le hε' hs) (by positivity)
  have hK₂ : 0 ≤ K₂ := by positivity
  have hstep : ∀ x y, x ≤ y → y ≤ 0 → ‖u y 0 - u x 0‖ ≤ K₂ / c * Real.exp (c * y) :=
    fun x y hxy hy => by
      have hd : ∀ r, HasDerivAt (fun r => u r 0) (timeDerivative u r 0) r := fun r =>
        (hu.hasDerivAt_fst r 0).differentiableAt.hasDerivAt
      have hi : ∀ a b, IntervalIntegrable (fun r => timeDerivative u r 0) volume a b := fun a b =>
        (hu.timeDerivative.continuous.comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable a b
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hi x y)]
      refine (intervalIntegral.norm_integral_le_of_norm_le hxy (Eventually.of_forall fun r hr =>
        htime r 0 (hr.2.trans hy)) ((Continuous.intervalIntegrable (by fun_prop) _ _))).trans ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hc0.ne',
        integral_exp, smul_eq_mul, div_eq_mul_inv K₂, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc0.le)) hK₂
      linarith [Real.exp_pos (c * x)]
  have hcs : CauchySeq fun n : ℕ => u (-(n : ℝ)) 0 := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => K₂ / c * Real.exp (c * -(N : ℝ)))
      (fun n m N hn hm => ?_) ?_
    · have aux : ∀ i j : ℕ, N ≤ i → i ≤ j →
          dist (u (-(i : ℝ)) 0) (u (-(j : ℝ)) 0) ≤ K₂ / c * Real.exp (c * -(N : ℝ)) := by
        intro i j hi hij
        rw [dist_eq_norm]
        refine (hstep _ _ (neg_le_neg (Nat.cast_le.2 hij)) (by simp)).trans ?_
        gcongr
      rcases le_total n m with h | h
      · exact aux n m hn h
      · rw [dist_comm]; exact aux m n hm h
    · simpa using ((Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        tendsto_natCast_atTop_atTop).const_mul_atBot hc0)).const_mul (K₂ / c))
  obtain ⟨k₀, hk₀⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨k₀, max (K₂ + K₁) (K₁ + K₂ / c), fun s t hs => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    rw [add_mul]
    exact add_le_add (htime s t hs) (hK₁ s t hs)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [add_mul]
    have h0 : ‖u s 0 - k₀‖ ≤ K₂ / c * Real.exp (c * s) := by
      refine le_of_tendsto (hk₀.const_sub (u s 0)).norm ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (-s)
      filter_upwards [eventually_ge_atTop N] with n hn
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      exact hstep _ s (by linarith) hs
    have h1 : ‖u s t - u s 0‖ ≤ K₁ * Real.exp (c * s) := by
      have hfr : u s t = u s (Int.fract t) := by
        rw [Int.fract, ← mul_one ((⌊t⌋ : ℤ) : ℝ)]
        exact ((hu.periodic s).sub_int_mul_eq ⌊t⌋).symm
      rw [hfr]
      refine (norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun r => u s (r * Int.fract t))
        (f' := fun r => Int.fract t • circleDerivative u s (r * Int.fract t))
        (fun r _ => ?_) (C := K₁ * Real.exp (c * s)) (fun r _ => ?_)).trans' (by simp)
      · exact (((hu.hasDerivAt_snd s _).differentiableAt.hasDerivAt).scomp r
          (hasDerivAt_mul_const (Int.fract t))).hasDerivWithinAt
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one t).le).trans (hK₁ _ _ hs)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h0)

/-- The function on the plane of a periodic field, with a value at the origin. -/
def planeFunction (u : ℝ → ℝ → ℂ) (k₀ : ℂ) (w : ℂ) : ℂ :=
  if w = 0 then k₀ else u (Real.log ‖w‖ / (2 * Real.pi)) (w.arg / (2 * Real.pi))

theorem planeFunction_phase (hu : IsPeriodicField u) (k₀ : ℂ) (s t : ℝ) :
    planeFunction u k₀ (phase (-s) (-t)) = u s t := by
  set w := phase (-s) (-t) with hw
  rw [phase_neg_neg] at hw
  have h0 : w ≠ 0 := hw ▸ Complex.exp_ne_zero _
  have h1 := hw.symm.trans (Complex.exp_log h0).symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have hre := congrArg Complex.re hn
  have him := congrArg Complex.im hn
  simp [Complex.log_re, Complex.log_im] at hre him
  rw [planeFunction, if_neg h0, ← hre,
    show w.arg = 2 * Real.pi * t - n * (2 * Real.pi) by linarith,
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
    show (2 * Real.pi * t - n * (2 * Real.pi)) / (2 * Real.pi) = t - n * 1 by field_simp]
  exact (hu.periodic s).sub_int_mul_eq n

/-- The derivative off the origin. -/
theorem hasFDerivAt_planeFunction (hu : IsPeriodicField u) (k₀ : ℂ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (planeFunction u k₀) w ∧ ∃ s t : ℝ, phase (-s) (-t) = w ∧
      planeFunction u k₀ w = u s t ∧ ∀ v : ℂ, fderiv ℝ (planeFunction u k₀) w v =
        ((v / (((2 * Real.pi : ℝ) : ℂ) * w)).re : ℂ) * timeDerivative u s t +
          ((v / (((2 * Real.pi : ℝ) : ℂ) * w)).im : ℂ) * circleDerivative u s t := by
  set d : ℂ := ((2 * Real.pi : ℝ) : ℂ) with hd
  have hd0 : d ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  set z₀ := Complex.log w / d
  have hphase : ∀ z : ℂ, phase (-z.re) (-z.im) = Complex.exp (d * z) := fun z => by
    rw [phase_neg_neg, Complex.re_add_im]
  have hz₀ : phase (-z₀.re) (-z₀.im) = w := by
    rw [hphase, mul_div_cancel₀ _ hd0, Complex.exp_log hw]
  set ζ := fun v : ℂ => Complex.log (v / w) / d + z₀ with hζdef
  have hζw : ζ w = z₀ := by simp [hζdef, hw]
  have hev : planeFunction u k₀ =ᶠ[𝓝 w] fun v => u (ζ v).re (ζ v).im := by
    filter_upwards [isOpen_ne.mem_nhds hw] with v hv
    rw [← planeFunction_phase hu k₀, hphase, mul_add, mul_div_cancel₀ _ hd0,
      mul_div_cancel₀ _ hd0, Complex.exp_add, Complex.exp_log (div_ne_zero hv hw),
      Complex.exp_log hw, div_mul_cancel₀ _ hw]
  have hslit : w / w ∈ Complex.slitPlane := by rw [div_self hw]; exact Complex.one_mem_slitPlane
  refine ⟨?_, z₀.re, z₀.im, hz₀, by rw [← planeFunction_phase hu k₀, hz₀], ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContDiffAt ℝ ∞ ζ w :=
      ((((Complex.contDiffAt_log hslit).restrict_scalars ℝ).comp (f := fun v : ℂ => v / w) w
        ((contDiffAt_id (𝕜 := ℝ) (E := ℂ)).div_const w)).div_const d).add contDiffAt_const
    exact hu.smooth.contDiffAt.comp (f := fun v => ((ζ v).re, (ζ v).im)) w
      ((Complex.reCLM.contDiff.contDiffAt.comp w h1).prodMk
        (Complex.imCLM.contDiff.contDiffAt.comp w h1))
  · intro v
    have h1 : HasDerivAt ζ (1 / (d * w)) w := by
      refine ((((Complex.hasStrictDerivAt_log hslit).hasDerivAt.comp w (h := fun v : ℂ => v / w)
        ((hasDerivAt_id' w).div_const w)).div_const d).add_const z₀).congr_deriv ?_
      rw [div_self hw, inv_one, one_mul]
      field_simp
    have h2 : HasFDerivAt (fun v => ((ζ v).re, (ζ v).im))
        (Complex.equivRealProdCLM.toContinuousLinearMap.comp
          ((ContinuousLinearMap.toSpanSingleton ℂ (1 / (d * w))).restrictScalars ℝ)) w :=
      Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt.comp w
        (h1.hasFDerivAt.restrictScalars ℝ)
    have h3 := (((hu.smooth.differentiable (by simp) _).hasFDerivAt).comp w
      h2).congr_of_eventuallyEq hev
    rw [h3.fderiv]
    simp only [hζw, ContinuousLinearMap.comp_apply]
    rw [show timeDerivative u z₀.re z₀.im = _ from (hu.hasDerivAt_fst _ _).deriv,
      show circleDerivative u z₀.re z₀.im = _ from (hu.hasDerivAt_snd _ _).deriv]
    have hv : Complex.equivRealProdCLM.toContinuousLinearMap
        ((ContinuousLinearMap.toSpanSingleton ℂ (1 / (d * w))).restrictScalars ℝ v) =
        (v / (d * w)).re • ((1, 0) : ℝ × ℝ) + (v / (d * w)).im • ((0, 1) : ℝ × ℝ) := by
      rw [div_eq_mul_one_div v]
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

end PlaneRegularity

open PlaneRegularity in
/-- A solution on the cylinder that grows less than `exp (-s / 2)` at the bottom is the pullback
of a smooth solution on the plane by `w = exp (2π (s + i t))`. -/
theorem exists_contDiff_of_cylinder {f μ : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hμ : ContDiff ℝ ∞ μ)
    {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u) {ε C : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (hb : ∀ s t, s ≤ 0 → ‖u s t‖ ≤ C * Real.exp (-ε * s))
    (heq : ∀ s t, dbarField u s t = ((2 * Real.pi : ℝ) : ℂ) * conj (phase (-s) (-t)) *
      (f (phase (-s) (-t)) - μ (phase (-s) (-t)) * conj (u s t))) :
    ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧ (∀ s t, h (phase (-s) (-t)) = u s t) ∧
      ∀ w, fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I + μ w * conj (h w) = f w := by
  obtain ⟨k₀, K, hK⟩ := exists_derivative_bound hf hμ hu hε hε' hb heq
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (by simpa using (hK 0 0 le_rfl).2)
  set h := planeFunction u k₀
  have hoff : ∀ w : ℂ, w ≠ 0 → fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I =
      f w - μ w * conj (h w) := fun w hw => by
    obtain ⟨-, s, t, hst, hhw, hd⟩ := hasFDerivAt_planeFunction hu k₀ hw
    rw [hd, hd, show h w = u s t from hhw]
    have e := heq s t
    rw [hst, dbarField] at e
    set q := 1 / (((2 * Real.pi : ℝ) : ℂ) * w) with hq
    rw [show Complex.I / (((2 * Real.pi : ℝ) : ℂ) * w) = Complex.I * q by rw [hq]; ring]
    calc _ = conj q * (timeDerivative u s t + Complex.I * circleDerivative u s t) := by
          rw [Complex.I_mul_re, Complex.I_mul_im]
          push_cast
          rw [← Complex.re_add_im q, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
            Complex.conj_I]
          simp
          linear_combination
            ((q.im : ℂ) * circleDerivative u s t) * Complex.I_mul_I
      _ = _ := by
          rw [e, hq, map_div₀, map_one, map_mul, Complex.conj_ofReal]
          have := (map_ne_zero (starRingEnd ℂ)).2 hw
          have := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
          field_simp
  -- decay at the origin
  have hnear : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → ‖h w - k₀‖ ≤ K * ‖w‖ ^ (3 / 4 : ℝ) ∧
      ∀ v : ℂ, ‖fderiv ℝ h w v‖ ≤ K * ‖v‖ * ‖w‖ ^ (-(1 / 4) : ℝ) := fun w hw h1 => by
    obtain ⟨-, s, t, hst, hhw, hd⟩ := hasFDerivAt_planeFunction hu k₀ hw
    have hn : ‖w‖ = Real.exp (2 * Real.pi * s) := by rw [← hst, norm_phase, mul_neg, neg_neg]
    have hs : s ≤ 0 := by
      rw [hn, Real.exp_le_one_iff] at h1
      nlinarith [Real.pi_pos]
    have he : ∀ p : ℝ, ‖w‖ ^ p = Real.exp (2 * Real.pi * s * p) := fun p => by
      rw [hn, ← Real.exp_mul]
    refine ⟨?_, fun v => ?_⟩
    · rw [show h w = u s t from hhw, he,
        show 2 * Real.pi * s * (3 / 4) = 3 * Real.pi / 2 * s by ring]
      exact (hK s t hs).2
    · rw [hd]
      set q := v / (((2 * Real.pi : ℝ) : ℂ) * w)
      have hq : ‖q‖ ≤ ‖v‖ * ‖w‖⁻¹ := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos,
          div_eq_mul_inv, mul_inv]
        refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) ?_) (norm_nonneg _)
        exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      calc ‖q.re‖ * ‖timeDerivative u s t‖ + ‖q.im‖ * ‖circleDerivative u s t‖
          ≤ ‖v‖ * ‖w‖⁻¹ * (‖timeDerivative u s t‖ + ‖circleDerivative u s t‖) := by
            rw [mul_add]
            exact add_le_add
              (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm q).trans hq) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm q).trans hq) (norm_nonneg _))
        _ ≤ ‖v‖ * ‖w‖⁻¹ * (K * Real.exp (3 * Real.pi / 2 * s)) := by
            gcongr
            exact (hK s t hs).1
        _ = _ := by
            rw [show 3 * Real.pi / 2 * s = 2 * Real.pi * s * (3 / 4) by ring, ← he,
              ← Real.rpow_neg_one, show (-(1 / 4) : ℝ) = -1 + 3 / 4 by norm_num,
              Real.rpow_add (norm_pos_iff.2 hw)]
            ring
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · have h0 : h 0 = k₀ := if_pos rfl
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (show Tendsto (fun w : ℂ => K * ‖w‖ ^ (3 / 4 : ℝ)) (𝓝 0) (𝓝 0) by
          simpa using ((continuous_norm.rpow_const fun _ =>
            Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 4)).tendsto (0 : ℂ)).const_mul K)
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with w hw1
      rcases eq_or_ne w 0 with rfl | hw
      · simp [h0]
      · rw [h0]; exact (hnear w hw (mem_closedBall_zero_iff.1 hw1)).1
    · exact (hasFDerivAt_planeFunction hu k₀ hw).1.continuousAt
  set e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm with hedef
  have he1 : ∀ z : ℝ × ℝ, (e z).re = z.1 := fun z => by simp [hedef]
  have he0 : e (1, 0) = 1 ∧ e (0, 1) = Complex.I := by
    constructor <;> apply Complex.ext <;> simp [hedef]
  set H := h ∘ e
  have hH : ∀ z, e z ≠ 0 → ContDiffAt ℝ ∞ H z := fun z hz =>
    (hasFDerivAt_planeFunction hu k₀ hz).1.comp z e.contDiff.contDiffAt
  have hder : ∀ z v, fderiv ℝ H z v = fderiv ℝ h (e z) (e v) := fun z v => by
    rw [show H = h ∘ e from rfl, e.comp_right_fderiv]
    rfl
  have hfst : ∀ z : ℝ × ℝ, z.1 ≠ 0 → e z ≠ 0 := fun z hz hz0 => hz (by rw [← he1 z, hz0]; simp)
  have hae : ∀ᵐ z : ℝ × ℝ, z.1 ≠ 0 := by
    rw [ae_iff]
    have : {z : ℝ × ℝ | ¬z.1 ≠ 0} = ({0} : Set ℝ) ×ˢ univ := by ext; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hmem : ∀ v : ℝ × ℝ, ∀ S : Set (ℝ × ℝ), IsCompact S →
      MemLp (fun z => fderiv ℝ H z v) 3 (volume.restrict S) := fun v S hS => by
    have hm : AEStronglyMeasurable (fun z => fderiv ℝ H z v) (volume.restrict S) :=
      (measurable_fderiv_apply_const ℝ H v).aestronglyMeasurable
    obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : ℝ × ℝ)
    -- a bound away from the origin
    obtain ⟨B, hB⟩ : ∃ B, ∀ z ∈ S, 1 ≤ ‖e z‖ → ‖fderiv ℝ H z v‖ ≤ B := by
      have hc : IsCompact (S ∩ {z | 1 ≤ ‖e z‖}) :=
        hS.inter_right (isClosed_le continuous_const e.continuous.norm)
      have hne : ∀ z ∈ S ∩ {z | 1 ≤ ‖e z‖}, e z ≠ 0 := fun z hz h0 => by
        have := hz.2
        rw [mem_ofPred_eq, h0, norm_zero] at this
        linarith
      obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (f := fun z => fderiv ℝ H z v)
        fun z hz => (((hH z (hne z hz)).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
          continuousAt_const).continuousWithinAt
      exact ⟨B, fun z hz h1 => hB z ⟨hz, h1⟩⟩
    set A := K * ‖e v‖ + max B 0
    set g := fun z : ℝ × ℝ => A ^ 3 * (|z.1| ^ (-(3 / 4) : ℝ) + 1)
    have hg : IntegrableOn g (Icc (-|R|) |R| ×ˢ Icc (-|R|) |R|) := by
      have h1 : IntegrableOn (fun x : ℝ => A ^ 3 * (|x| ^ (-(3 / 4) : ℝ) + 1))
          (Icc (-|R|) |R|) := by
        have hp : ∀ a, IntervalIntegrable (fun x : ℝ => |x| ^ (-(3 / 4) : ℝ)) volume 0 a := by
          have hpos : ∀ a, 0 ≤ a →
              IntervalIntegrable (fun x : ℝ => |x| ^ (-(3 / 4) : ℝ)) volume 0 a := fun a ha =>
            (intervalIntegral.intervalIntegrable_rpow' (r := -(3 / 4)) (by norm_num)).congr
              fun x hx => by
              rw [uIoc_of_le ha] at hx
              simp [abs_of_pos hx.1]
          intro a
          rcases le_total 0 a with ha | ha
          · exact hpos a ha
          · simpa using (IntervalIntegrable.iff_comp_neg (by finiteness)).1
              (hpos (-a) (by linarith))
        have := ((((hp (-|R|)).symm.trans (hp |R|)).add
          (intervalIntegrable_const (c := (1 : ℝ)))).const_mul (A ^ 3))
        rwa [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [abs_nonneg R])] at this
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have : IsFiniteMeasure (volume.restrict (Icc (-|R|) |R|)) :=
        isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
      exact h1.comp_fst _
    refine (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).1 ?_
    have hsub : S ⊆ Icc (-|R|) |R| ×ˢ Icc (-|R|) |R| := fun z hz => by
      have h1 := mem_closedBall_zero_iff.1 (hR hz)
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h1
      exact ⟨abs_le.1 (h1.1.trans (le_abs_self R)), abs_le.1 (h1.2.trans (le_abs_self R))⟩
    refine Integrable.mono' (hg.mono_set hsub)
      (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS.measurableSet, ae_restrict_of_ae hae] with z hz hz1
    have hA : 0 ≤ A := by positivity
    have h2 : 0 ≤ |z.1| ^ (-(3 / 4) : ℝ) := by positivity
    norm_num
    rcases le_or_gt 1 ‖e z‖ with h1 | h1
    · refine (pow_le_pow_left₀ (norm_nonneg _) ((hB z hz h1).trans ((le_max_left _ 0).trans
        (le_add_of_nonneg_left (by positivity)))) 3).trans
        (le_mul_of_one_le_right (by positivity) ?_)
      linarith
    · rw [hder]
      have h3 := (hnear _ (hfst z hz1) h1.le).2 (e v)
      have h4 : ‖e z‖ ^ (-(1 / 4) : ℝ) ≤ |z.1| ^ (-(1 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (abs_pos.2 hz1)
          (by rw [← he1]; exact Complex.abs_re_le_norm _) (by norm_num)
      have h5 : ‖fderiv ℝ h (e z) (e v)‖ ≤ A * |z.1| ^ (-(1 / 4) : ℝ) :=
        h3.trans (mul_le_mul (le_add_of_nonneg_right (le_max_right _ _)) h4 (by positivity) hA)
      refine (pow_le_pow_left₀ (norm_nonneg _) h5 3).trans ?_
      rw [mul_pow, ← Real.rpow_mul_natCast (abs_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      norm_num
  have hloc : ∀ v, LocallyIntegrable fun z => fderiv ℝ H z v := fun v =>
    locallyIntegrable_iff.2 fun S hS => by
      have : Fact (volume S < ⊤) := ⟨hS.measure_lt_top⟩
      exact (hmem v S hS).integrable (by norm_num)
  have hw : ∀ v, FloerAnalysis.HasWeakPartial univ v H fun z => fderiv ℝ H z v := fun v => by
    refine FloerAnalysis.LP.hasWeakPartial_univ_of_continuous (hcont.comp e.continuous) (hloc v)
      (FloerAnalysis.hasWeakPartial_fderiv ?_) (FloerAnalysis.hasWeakPartial_fderiv ?_)
    all_goals
      intro z hz
      refine ((hH z (hfst z ?_)).of_le (by simp)).contDiffWithinAt
      have := interior_subset hz
    · exact this.1.ne'
    · exact this.1.ne
  obtain ⟨hsm, hev⟩ := FloerAnalysis.contDiffOn_of_weak_quasilinear (p := 3)
    (by norm_num) (by norm_num) isOpen_univ
    (isOpen_univ : IsOpen (univ : Set ((ℝ × ℝ) × ℂ)))
    (A := fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ)
    (B := fun x => f (e x.1) - μ (e x.1) * conj x.2)
    contDiffOn_const
    ((hf.comp (e.contDiff.comp contDiff_fst)).sub ((hμ.comp (e.contDiff.comp contDiff_fst)).mul
      (Complex.conjCLE.contDiff.comp contDiff_snd))).contDiffOn
    (fun _ _ v => by simp [← mul_assoc])
    (hcont.comp e.continuous).continuousOn (fun _ _ => mem_univ _)
    (fun S _ hS => hmem (1, 0) S hS) (fun S _ hS => hmem (0, 1) S hS) (hw (1, 0)) (hw (0, 1))
    (by
      filter_upwards [ae_restrict_of_ae hae] with z hz
      simpa [hder, he0, H] using hoff (e z) (hfst z hz))
  rw [contDiffOn_univ] at hsm
  refine ⟨h, ?_, planeFunction_phase hu k₀, fun w => ?_⟩
  · simpa [H, Function.comp_def] using hsm.comp e.symm.contDiff
  · have := hev (e.symm w) (mem_univ _)
    simp [hder, he0, H] at this
    linear_combination this

end FarFloer.Taubes
