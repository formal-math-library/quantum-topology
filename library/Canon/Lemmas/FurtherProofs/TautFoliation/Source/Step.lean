/-
Smooth steps up and down, and the way from one homeomorphism of the line to another.
-/
import Canon.Lemmas.Analysis.SmoothTransitionBound
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Interpolation
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.TwistMaps
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Steps

The two weights in the twist of a foliation: a smooth step across the leaf loop, up or down, and a
piecewise linear one along it.

## Main definitions

* `FurtherProofs.TautFoliation.step σ κ`: the step, up for `σ = 1` and down for `σ = -1`.
* `FurtherProofs.TautFoliation.turning f k r`: the way from `k` to `f`.
-/

open Set Filter
open scoped Topology NNReal ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

variable {σ κ y : ℝ}

variable (σ κ y) in
/-- A smooth step in the interval from `-κ / 2` to `κ / 2`, up for `σ = 1` and down for `σ = -1`. -/
def step : ℝ := Real.smoothTransition (1 / 2 + σ * y / κ)

theorem contDiff_step : ContDiff ℝ ∞ (step σ κ) := by
  unfold step
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem step_mem_Icc : step σ κ y ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem exists_lipschitzWith_step : ∃ D, LipschitzWith D (step σ κ) := by
  have h : LipschitzWith ‖σ / κ‖₊ fun y : ℝ => 1 / 2 + σ * y / κ :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, coe_nnnorm, Real.norm_eq_abs, ← abs_mul]
      exact (congrArg abs (by ring)).le
  exact ⟨_, Real.smoothTransition.lipschitzWith.comp h⟩

theorem hasDerivAt_step : HasDerivAt (step σ κ)
    (deriv Real.smoothTransition (1 / 2 + σ * y / κ) * (σ / κ)) y := by
  have h : HasDerivAt (fun y : ℝ => 1 / 2 + σ * y / κ) (σ / κ) y := by
    simpa [mul_div_right_comm] using ((hasDerivAt_id y).const_mul (σ / κ)).const_add (1 / 2)
  exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp y h

/-- The step is monotone. -/
theorem mul_deriv_step_nonneg (hκ : 0 < κ) : 0 ≤ σ * deriv (step σ κ) y := by
  rw [hasDerivAt_step.deriv, show σ * (deriv Real.smoothTransition (1 / 2 + σ * y / κ) * (σ / κ)) =
    deriv Real.smoothTransition (1 / 2 + σ * y / κ) * (σ ^ 2 / κ) by ring]
  exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity)

/-- On one side the step is zero. -/
theorem step_eq_zero (hκ : 0 < κ) (h : σ * y ≤ -(κ / 2)) : step σ κ y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : σ * y / κ ≤ -(1 / 2) := by rw [div_le_iff₀ hκ]; linarith
  linarith

/-- On the other side the step is one. -/
theorem step_eq_one (hκ : 0 < κ) (h : κ / 2 ≤ σ * y) : step σ κ y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 1 / 2 ≤ σ * y / κ := by rw [le_div_iff₀ hκ]; linarith
  linarith

/-- Off the interval the step is constant. -/
theorem deriv_step_eq_zero (hκ : 0 < κ) (h : κ / 2 < |σ * y|) : deriv (step σ κ) y = 0 := by
  have hc : ContinuousAt (fun y => σ * y) y := by fun_prop
  rcases lt_abs.1 h with h | h
  · have h1 : step σ κ =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy using step_eq_one hκ hy.le
    rw [h1.deriv_eq, deriv_const]
  · have h1 : step σ κ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hc.eventually (gt_mem_nhds (lt_neg.1 h))] with y hy
        using step_eq_zero hκ hy.le
    rw [h1.deriv_eq, deriv_const]

/-- Somewhere the step has a positive slope. -/
theorem exists_mul_deriv_step_pos (hκ : 0 < κ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ y ∈ Ioo (-κ) κ, 0 < σ * deriv (step σ κ) y := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨y, hy, h⟩ := exists_deriv_eq_slope (step σ κ) (by linarith : -(κ / 2) < κ / 2)
    contDiff_step.continuous.continuousOn
    (contDiff_step.differentiable (by simp)).differentiableOn
  refine ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  rw [h]
  rcases hσ with rfl | rfl
  · rw [step_eq_one hκ (by linarith), step_eq_zero hκ (by linarith)]
    have : 0 < κ / 2 - -(κ / 2) := by linarith
    positivity
  · rw [step_eq_zero hκ (by linarith), step_eq_one hκ (by linarith)]
    have : 0 < κ / 2 - -(κ / 2) := by linarith
    rw [show -1 * ((0 - 1) / (κ / 2 - -(κ / 2))) = 1 / (κ / 2 - -(κ / 2)) by ring]
    positivity

variable {r t t' x : ℝ}

variable (r t) in
/-- A weight that is zero up to `2 r` and one from `3 r` on. -/
def ramp : ℝ := max 0 (min 1 ((t - 2 * r) / r))

theorem ramp_mem_Icc : ramp r t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_eq_zero (hr : 0 < r) (h : t ≤ 2 * r) : ramp r t = 0 :=
  max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le))

theorem ramp_eq_one (hr : 0 < r) (h : 3 * r ≤ t) : ramp r t = 1 := by
  have h1 : 1 ≤ (t - 2 * r) / r := by rw [le_div_iff₀ hr]; linarith
  rw [ramp, min_eq_left h1, max_eq_right zero_le_one]

theorem ramp_eq (hr : 0 < r) (h : t ∈ Icc (2 * r) (3 * r)) : ramp r t = (t - 2 * r) / r := by
  have h1 : (t - 2 * r) / r ≤ 1 := by rw [div_le_iff₀ hr]; linarith [h.2]
  rw [ramp, min_eq_right h1, max_eq_right (div_nonneg (by linarith [h.1]) hr.le)]

theorem ramp_mono (hr : 0 < r) (h : t ≤ t') : ramp r t ≤ ramp r t' :=
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hr.le))

theorem exists_lipschitzWith_ramp : ∃ D, LipschitzWith D (ramp r) := by
  have h : LipschitzWith ‖1 / r‖₊ fun t : ℝ => (t - 2 * r) / r :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, coe_nnnorm, Real.norm_eq_abs, ← abs_mul]
      exact (congrArg abs (by ring)).le
  exact ⟨_, (h.const_min 1).const_max 0⟩

variable {g f k : ℝ ≃o ℝ} {J : Set ℝ}

/-- The way from the map `k`, for small `t`, to the map `f`. -/
def turning (f k : ℝ ≃o ℝ) (r t x : ℝ) : ℝ := (1 - ramp r t) * k x + ramp r t * f x

theorem turning_of_le (hr : 0 < r) (h : t ≤ 2 * r) : turning f k r t x = k x := by
  rw [turning, ramp_eq_zero hr h]
  ring

theorem turning_of_ge (hr : 0 < r) (h : 3 * r ≤ t) : turning f k r t x = f x := by
  rw [turning, ramp_eq_one hr h]
  ring

namespace IsTwist

variable (hT : IsTwist g κ f k σ J)

include hT

/-- A small interval is preserved by both maps. -/
theorem mem_Ioo (hx : x ∈ Ioo (-κ) κ) : f x ∈ Ioo (-κ) κ ∧ k x ∈ Ioo (-κ) κ := by
  obtain ⟨h1, h2⟩ := hT.apply_eq (-κ) fun h => (hT.subset h).1.false
  obtain ⟨h3, h4⟩ := hT.apply_eq κ fun h => (hT.subset h).2.false
  exact ⟨⟨h1 ▸ f.strictMono hx.1, (f.strictMono hx.2).trans_eq h3⟩,
    h2 ▸ k.strictMono hx.1, (k.strictMono hx.2).trans_eq h4⟩

/-- A small interval is preserved on the way. -/
theorem turning_mem_Ioo (hx : x ∈ Ioo (-κ) κ) : turning f k r t x ∈ Ioo (-κ) κ := by
  obtain ⟨h1, h2⟩ := hT.mem_Ioo hx
  obtain ⟨h3, h4⟩ := ramp_mem_Icc (r := r) (t := t)
  exact convex_Ioo (-κ) κ h2 h1 (sub_nonneg.2 h4) h3 (by ring)

/-- Off a small set nothing moves. -/
theorem turning_eq_self (hx : x ∉ J) : turning f k r t x = x := by
  obtain ⟨h1, h2⟩ := hT.apply_eq x hx
  rw [turning, h1, h2]
  ring

/-- The maps on the way are a bilipschitz family. -/
theorem isBilipschitzFamily_turning (hκ : 0 < κ) : IsBilipschitzFamily (turning f k r) := by
  obtain ⟨L, h1, h2, h3, h4⟩ := hT.exists_lipschitzWith
  obtain ⟨D, hD⟩ := exists_lipschitzWith_ramp (r := r)
  refine IsBilipschitzFamily.interpolate (B := (2 * κ).toNNReal) (.of_orderIso h3 h4)
    (.of_orderIso h1 h2) hD (fun _ => ramp_mem_Icc) fun _ x => ?_
  rw [Real.coe_toNNReal _ (by linarith)]
  by_cases hx : x ∈ J
  · obtain ⟨h5, h6⟩ := hT.mem_Ioo (hT.subset hx)
    exact abs_le.2 ⟨by linarith [h5.1, h6.2], by linarith [h5.2, h6.1]⟩
  · obtain ⟨h5, h6⟩ := hT.apply_eq x hx
    rw [h5, h6, sub_self, abs_zero]
    linarith

omit hT in
/-- The way goes in one direction. -/
theorem mul_turning_sub : σ * (turning f k r t x - turning f k r t' x) =
    (ramp r t' - ramp r t) * (σ * (k x - f x)) := by
  simp only [turning]
  ring

end IsTwist

end FurtherProofs.TautFoliation
