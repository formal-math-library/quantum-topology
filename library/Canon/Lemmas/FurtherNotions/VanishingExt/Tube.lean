/-
The tube about the zeros of a holomorphic function, its two flows and its collapse.
-/
import Canon.Lemmas.FurtherNotions.VanishingCycles.Lojasiewicz.Gradient
import Canon.Lemmas.FurtherNotions.VanishingExt.FlowField

/-!
# The tube about the zeros of a holomorphic function

A tube about the zeros of `f` near `x` consists of two flows that multiply the values of `f` by
`exp t` and by `exp (i t)` and that are slow near the zeros.  Every holomorphic function has tubes,
and the flow towards the zeros collapses a tube to the zeros.

## Main definitions

* `FurtherNotions.VanishingExt.Tube`: tubes.
* `FurtherNotions.VanishingExt.Tube.limit`: the limit of a point, defined for all points.

## Main results

* `FurtherNotions.VanishingExt.exists_tube`: small tubes exist if `‖f‖ ^ θ ≤ C ‖df‖` for some `θ < 1`.
* `FurtherNotions.VanishingExt.exists_tube_of_analyticAt`: holomorphic functions have small tubes.
* `FurtherNotions.VanishingExt.Tube.norm_limit_sub_stretch_le`: how fast a point of the core comes close
  to its limit.
* `FurtherNotions.VanishingExt.Tube.continuousOn_limit`: the limit is continuous on the core.
-/

open Set Filter Topology Metric

namespace FurtherNotions.VanishingExt

section Existence

variable {E : Type*} [NormedAddCommGroup E]

/-- A **tube** about the zeros of `f` near `x`: two flows, one that stretches and one that turns the
values of `f` on a ball about `x`, which move a point `b` by at most a constant times
`‖f b‖ ^ κ`. -/
structure Tube (f : E → ℂ) (x : E) where
  /-- The exponent of the displacement. -/
  κ : ℝ
  /-- The constant of the displacement. -/
  K : ℝ
  /-- The radius of the ball. -/
  r : ℝ
  /-- The flow that multiplies `f` by `exp t`. -/
  stretch : ℝ → E → E
  /-- The flow that multiplies `f` by `exp (i t)`. -/
  turn : ℝ → E → E
  κ_pos : 0 < κ
  K_nonneg : 0 ≤ K
  r_pos : 0 < r
  map_center : f x = 0
  continuousOn : ContinuousOn f (ball x r)
  continuous_stretch : Continuous fun p : ℝ × E => stretch p.1 p.2
  continuous_turn : Continuous fun p : ℝ × E => turn p.1 p.2
  stretch_zero : ∀ b, stretch 0 b = b
  turn_zero : ∀ b, turn 0 b = b
  stretch_add : ∀ s t b, stretch (s + t) b = stretch s (stretch t b)
  turn_add : ∀ s t b, turn (s + t) b = turn s (turn t b)
  norm_stretch_sub_le : ∀ t, ∀ b ∈ ball x r,
    ‖stretch t b - b‖ ≤ K * |Real.exp (κ * t) - 1| * ‖f b‖ ^ κ
  norm_turn_sub_le : ∀ t, ∀ b ∈ ball x r, ‖turn t b - b‖ ≤ K * |t| * ‖f b‖ ^ κ
  map_stretch : ∀ t b, ‖b - x‖ + K * |Real.exp (κ * t) - 1| * ‖f b‖ ^ κ < r →
    f (stretch t b) = Real.exp t * f b
  map_turn : ∀ t b, ‖b - x‖ + K * |t| * ‖f b‖ ^ κ < r →
    f (turn t b) = Complex.exp (t * Complex.I) * f b

/-- **Tubes exist**: a holomorphic function with `‖f‖ ^ θ ≤ C ‖df‖` near a zero, `θ < 1`, has a tube
about its zeros in every neighbourhood of the point. -/
theorem exists_tube [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : E → ℂ} {x : E} {θ C : ℝ}
    (hf : AnalyticAt ℂ f x) (h0 : f x = 0) (hθ : θ < 1)
    (h : ∀ᶠ b in 𝓝 x, ‖f b‖ ^ θ ≤ C * ‖fderiv ℂ f b‖) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ T : Tube f x, ball x T.r ⊆ U := by
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1
    ((hf.eventually_analyticAt.and h).and (eventually_mem_set.2 hU))
  have hκ : 0 < 1 - θ := by linarith
  obtain ⟨K, hK, H⟩ := exists_flow_mul (κ := 1 - θ) hr hκ (fun b hb => (hrs b hb).1.1)
    fun b hb => by simpa using (hrs b hb).1.2
  set κ := 1 - θ
  obtain ⟨R, hRc, hR0, hRa, hRn, hRm⟩ := H 1 (by simp) (fun t => (Real.exp (κ * t) - 1) / κ)
    (by simp) fun t => by
      refine ((((hasDerivAt_id t).const_mul κ).exp.sub_const 1).div_const κ).congr_deriv ?_
      simp only [id, Complex.one_re, mul_one]
      field_simp
  obtain ⟨A, hAc, hA0, hAa, hAn, hAm⟩ := H Complex.I (by simp) id rfl fun t => by
    simpa using hasDerivAt_id t
  have h1 : ∀ t b, K * |(Real.exp (κ * t) - 1) / κ| * ‖f b‖ ^ κ ≤
      (K / κ + K) * |Real.exp (κ * t) - 1| * ‖f b‖ ^ κ := fun t b => by
    rw [abs_div, abs_of_pos hκ, ← mul_div_assoc, mul_div_right_comm]
    gcongr
    linarith
  have h2 : ∀ (t : ℝ) b, K * |t| * ‖f b‖ ^ κ ≤ (K / κ + K) * |t| * ‖f b‖ ^ κ := fun t b => by
    have : 0 ≤ K / κ := by positivity
    gcongr
    linarith
  refine ⟨⟨κ, K / κ + K, r / 4, R, A, hκ, by positivity, by positivity, h0, fun b hb => ?_, hRc,
    hAc, hR0, hA0, hRa, hAa, fun t b hb => (hRn t b hb).trans (h1 t b),
    fun t b hb => (hAn t b hb).trans (h2 t b), fun t b hb => ?_, fun t b hb => ?_⟩, ?_⟩
  · exact (hrs b (ball_subset_ball (by linarith) hb)).1.1.continuousAt.continuousWithinAt
  · rw [hRm t b (lt_of_le_of_lt (add_le_add_right (h1 t b) _) hb), one_mul, Complex.ofReal_exp]
  · rw [hAm t b (lt_of_le_of_lt (add_le_add_right (h2 t b) _) hb), mul_comm Complex.I]
  · exact fun b hb => (hrs b (ball_subset_ball (by linarith) hb)).2

end Existence

/-- **Every holomorphic function has a tube about its zeros**, in every neighbourhood of a zero. -/
theorem exists_tube_of_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (h0 : f x = 0) {U : Set E}
    (hU : U ∈ 𝓝 x) : ∃ T : Tube f x, ball x T.r ⊆ U := by
  obtain ⟨θ, -, hθ, h⟩ := VanishingCycles.exists_eventually_rpow_le hf h0
  exact exists_tube hf h0 hθ (C := 1) (by simpa only [one_mul] using h) hU

/-! ### The collapse of the tube

The flow of a tube that makes the values of `f` small moves every point of the core of the tube to a
zero of `f`, its limit. The limit depends continuously on the point, since the point moves by at
most `K ‖f‖ ^ κ`. -/

namespace Tube

variable {E : Type*} [NormedAddCommGroup E] {f : E → ℂ} {x : E} (T : Tube f x)

/-- A power of the absolute value of a number stretched by `exp t`. -/
theorem norm_exp_mul_rpow (t κ : ℝ) (z : ℂ) :
    ‖(Real.exp t : ℂ) * z‖ ^ κ = Real.exp (κ * t) * ‖z‖ ^ κ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
    Real.mul_rpow (Real.exp_pos t).le (norm_nonneg z), ← Real.exp_mul, mul_comm t]

/-- The distance from the centre that a point can reach under the flow towards the zeros. -/
noncomputable def weight (b : E) : ℝ := ‖b - x‖ + T.K * ‖f b‖ ^ T.κ

/-- The **core** of a tube: the points that the flow towards the zeros keeps in the ball. -/
def core : Set E := {b | T.weight b < T.r}

/-- A point is at most as far from the centre as the flow towards the zeros may lead it. -/
theorem norm_sub_le_weight (b : E) : ‖b - x‖ ≤ T.weight b :=
  le_add_of_nonneg_right (mul_nonneg T.K_nonneg (by positivity))

/-- The core of a tube lies in the ball of the tube. -/
theorem core_subset_ball : T.core ⊆ ball x T.r := fun b hb =>
  mem_ball_iff_norm.2 (lt_of_le_of_lt (T.norm_sub_le_weight b) hb)

/-- The bound for the distance from the centre is continuous on the ball. -/
theorem continuousOn_weight : ContinuousOn T.weight (ball x T.r) :=
  ((continuous_id.sub continuous_const).norm.continuousOn).add
    (continuousOn_const.mul (T.continuousOn.norm.rpow_const fun _ _ => Or.inr T.κ_pos.le))

/-- The core of a tube is open. -/
theorem isOpen_core : IsOpen T.core := by
  convert T.continuousOn_weight.isOpen_inter_preimage isOpen_ball isOpen_Iio (t := Iio T.r) using 1
  ext b
  exact ⟨fun hb => ⟨T.core_subset_ball hb, hb⟩, fun hb => hb.2⟩

section Nonpos

variable {T} {t : ℝ} {b : E}

/-- The absolute value of `exp (κ t) - 1` is `1 - exp (κ t)` for `t ≤ 0`. -/
theorem abs_exp_sub_one (ht : t ≤ 0) : |Real.exp (T.κ * t) - 1| = 1 - Real.exp (T.κ * t) := by
  rw [abs_sub_comm, abs_of_nonneg]
  exact sub_nonneg.2 (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos T.κ_pos.le ht))

/-- The flow towards the zeros stretches the value of `f` at the points of the core. -/
theorem map_stretch_of_nonpos (ht : t ≤ 0) (hb : b ∈ T.core) :
    f (T.stretch t b) = Real.exp t * f b := by
  refine T.map_stretch t b (lt_of_le_of_lt (add_le_add_right ?_ _) hb)
  rw [abs_exp_sub_one ht]
  have h1 := Real.exp_pos (T.κ * t)
  have h2 : 0 ≤ ‖f b‖ ^ T.κ := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right T.K_nonneg (by linarith)) h2

/-- The flow towards the zeros moves a point of the core at most as far as `K ‖f‖ ^ κ` decreases. -/
theorem norm_stretch_sub_le_of_nonpos (ht : t ≤ 0) (hb : b ∈ T.core) :
    ‖T.stretch t b - b‖ ≤ T.K * ‖f b‖ ^ T.κ - T.K * ‖f (T.stretch t b)‖ ^ T.κ := by
  refine (T.norm_stretch_sub_le t b (T.core_subset_ball hb)).trans (le_of_eq ?_)
  rw [map_stretch_of_nonpos ht hb, norm_exp_mul_rpow, abs_exp_sub_one ht]
  ring

/-- The bound for the distance from the centre does not grow under the flow towards the zeros. -/
theorem weight_stretch_le (ht : t ≤ 0) (hb : b ∈ T.core) :
    T.weight (T.stretch t b) ≤ T.weight b := by
  have h1 := norm_stretch_sub_le_of_nonpos ht hb
  have h2 := norm_add_le (T.stretch t b - b) (b - x)
  rw [sub_add_sub_cancel] at h2
  simp only [weight]
  linarith

/-- The flow towards the zeros preserves the core. -/
theorem stretch_mem_core (ht : t ≤ 0) (hb : b ∈ T.core) : T.stretch t b ∈ T.core :=
  lt_of_le_of_lt (weight_stretch_le ht hb) hb

/-- The points of a curve of the flow towards the zeros are close to each other. -/
theorem norm_stretch_sub_stretch_le {s : ℝ} (hst : s ≤ t) (ht : t ≤ 0) (hb : b ∈ T.core) :
    ‖T.stretch s b - T.stretch t b‖ ≤ T.K * Real.exp (T.κ * t) * ‖f b‖ ^ T.κ := by
  have h1 := norm_stretch_sub_le_of_nonpos (sub_nonpos.2 hst) (stretch_mem_core ht hb)
  rw [← T.stretch_add, sub_add_cancel] at h1
  refine h1.trans ?_
  rw [map_stretch_of_nonpos ht hb, norm_exp_mul_rpow, mul_assoc]
  exact sub_le_self _ (mul_nonneg T.K_nonneg (by positivity))

end Nonpos

/-- The **collapse** of a tube: the limit of a point under the flow towards the zeros. -/
noncomputable def limit (b : E) : E := limUnder atBot fun t => T.stretch t b

/-- The points of a curve of the flow have the same limit. -/
theorem limit_stretch (t : ℝ) (b : E) : T.limit (T.stretch t b) = T.limit b := by
  simp only [limit, limUnder, ← T.stretch_add]
  congr 1
  rw [← Function.comp_def (fun s => T.stretch s b) fun s => s + t, ← Filter.map_map]
  congr 1
  exact (OrderIso.addRight t).map_atBot

variable {T} {t : ℝ} {b : E}

section Complete

variable [CompleteSpace E]

/-- A point of the core has a limit under the flow towards the zeros. -/
theorem tendsto_stretch (hb : b ∈ T.core) :
    Tendsto (fun t => T.stretch t b) atBot (𝓝 (T.limit b)) := by
  suffices h : ∃ a, Tendsto (fun t => T.stretch t b) atBot (𝓝 a) from tendsto_nhds_limUnder h
  have h1 : CauchySeq fun u : ℝ => T.stretch (-max u 0) b := by
    refine cauchySeq_of_le_tendsto_0'
      (fun u : ℝ => T.K * Real.exp (T.κ * -max u 0) * ‖f b‖ ^ T.κ) (fun n m hnm => ?_) ?_
    · rw [dist_comm, dist_eq_norm]
      exact norm_stretch_sub_stretch_le (neg_le_neg (max_le_max_right 0 hnm))
        (neg_nonpos.2 (le_max_right _ _)) hb
    · have h2 : Tendsto (fun u : ℝ => Real.exp (T.κ * -max u 0)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot T.κ_pos ?_)
        exact tendsto_neg_atTop_atBot.comp
          (tendsto_atTop_mono (fun u => le_max_left u 0) tendsto_id)
      simpa using (h2.const_mul T.K).mul_const (‖f b‖ ^ T.κ)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete h1
  refine ⟨a, (ha.comp tendsto_neg_atBot_atTop).congr' ?_⟩
  filter_upwards [eventually_le_atBot 0] with u hu
  simp [max_eq_left (neg_nonneg.2 hu)]

/-- A point of the core, moved by the flow towards the zeros, is close to its limit. -/
theorem norm_limit_sub_stretch_le (ht : t ≤ 0) (hb : b ∈ T.core) :
    ‖T.limit b - T.stretch t b‖ ≤ T.K * Real.exp (T.κ * t) * ‖f b‖ ^ T.κ := by
  refine le_of_tendsto ((tendsto_stretch hb).sub_const _).norm ?_
  filter_upwards [eventually_le_atBot t] with s hs
  exact norm_stretch_sub_stretch_le hs ht hb

/-- A point `b` of the core is at most `K ‖f b‖ ^ κ` away from its limit. -/
theorem norm_limit_sub_le (hb : b ∈ T.core) : ‖T.limit b - b‖ ≤ T.K * ‖f b‖ ^ T.κ := by
  simpa [T.stretch_zero] using norm_limit_sub_stretch_le le_rfl hb

/-- The limit of a point of the core is no farther from the centre than the bound for this point. -/
theorem norm_limit_sub_center_le (hb : b ∈ T.core) : ‖T.limit b - x‖ ≤ T.weight b := by
  have h1 := norm_add_le (T.limit b - b) (b - x)
  rw [sub_add_sub_cancel] at h1
  have h2 := norm_limit_sub_le hb
  simp only [weight]
  linarith

/-- The limit of a point of the core lies in the ball. -/
theorem limit_mem_ball (hb : b ∈ T.core) : T.limit b ∈ ball x T.r :=
  mem_ball_iff_norm.2 (lt_of_le_of_lt (norm_limit_sub_center_le hb) hb)

/-- The limit of a point of the core is a zero of `f`. -/
theorem map_limit (hb : b ∈ T.core) : f (T.limit b) = 0 := by
  have h1 := (T.continuousOn.continuousAt (isOpen_ball.mem_nhds (limit_mem_ball hb))).tendsto.comp
    (tendsto_stretch hb)
  refine tendsto_nhds_unique h1 ?_
  have h2 : Tendsto (fun t : ℝ => (Real.exp t : ℂ) * f b) atBot (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot).mul_const (f b)
  refine h2.congr' ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  exact (map_stretch_of_nonpos ht hb).symm

/-- The collapse is continuous on the core. -/
theorem continuousOn_limit : ContinuousOn T.limit T.core := by
  have h1 : TendstoUniformlyOn (fun t b => T.stretch t b) T.limit atBot T.core := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have h2 : Tendsto (fun t => Real.exp (T.κ * t) * T.r) atBot (𝓝 (0 * T.r)) :=
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot T.κ_pos tendsto_id)).mul_const _
    rw [zero_mul] at h2
    filter_upwards [eventually_le_atBot 0, h2.eventually (gt_mem_nhds hε)] with t ht ht' b hb
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((norm_limit_sub_stretch_le ht hb).trans ?_) ht'
    have h3 : ‖b - x‖ + T.K * ‖f b‖ ^ T.κ < T.r := hb
    have h4 : T.K * ‖f b‖ ^ T.κ ≤ T.r := by linarith [norm_nonneg (b - x)]
    calc T.K * Real.exp (T.κ * t) * ‖f b‖ ^ T.κ
        = Real.exp (T.κ * t) * (T.K * ‖f b‖ ^ T.κ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
  exact h1.continuousOn (Frequently.of_forall fun t =>
    (T.continuous_stretch.comp (Continuous.prodMk_right t)).continuousOn)

end Complete

end Tube

end FurtherNotions.VanishingExt
