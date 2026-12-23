/-
Maps of class `W^{1,p}` of the plane are differentiable almost everywhere.
-/
import Canon.Lemmas.Links2.PuncturedStrip.Morrey
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Derivatives of maps of Sobolev class

A map of the plane of class `W^{1,p}` with `p > 2` has a derivative at almost every point, and there
it is the weak one.  For an affine map with this derivative Morrey's inequality bounds the rest on a
small ball by the mean of the difference of the derivatives, which tends to zero at almost every
point.

## Main results

* `Published2.Sobolev.ae_tendsto_average_rpow`: the points of Lebesgue of a function in `L^p`.
* `Published2.Sobolev.ae_differentiableAt`: the derivative almost everywhere.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

noncomputable section

namespace Published2.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {V : Type*} [NormedAddCommGroup V] [SecondCountableTopology V] {p : ℝ≥0∞}

omit [SecondCountableTopology V] in
/-- Powers are convex. -/
theorem norm_sub_rpow_le {q : ℝ} (hq : 1 ≤ q) (a b c : V) :
    ‖a - b‖ ^ q ≤ 2 ^ (q - 1) * (‖a - c‖ ^ q + ‖b - c‖ ^ q) := by
  have h : ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := by
    simpa [dist_eq_norm] using dist_triangle_right a b c
  refine (Real.rpow_le_rpow (norm_nonneg _) h (by linarith)).trans ?_
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ‖a - c‖₊ ‖b - c‖₊ hq

/-- **Lebesgue points.**  For almost every point `x` the mean of `‖g - g x‖ ^ p` over small balls
around `x` tends to zero. -/
theorem ae_tendsto_average_rpow (hp : 1 ≤ p) (hp' : p ≠ ∞) {g : E → V} (hg : MemLp g p μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in closedBall x r, ‖g y - g x‖ ^ p.toReal ∂μ) (𝓝[>] 0)
      (𝓝 0) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hq : 1 ≤ p.toReal := by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp').2 hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense V
  have hfin : ∀ (x : E) (r : ℝ), IsFiniteMeasure (μ.restrict (closedBall x r)) := fun x r =>
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hint : ∀ c : V, ∀ x r, IntegrableOn (fun y => ‖g y - c‖ ^ p.toReal) (closedBall x r) μ :=
    fun c x r => ((hg.restrict _).sub (memLp_const c)).integrable_norm_rpow hp0 hp'
  have h1 : ∀ᵐ x ∂μ, ∀ c ∈ S, Tendsto (fun r => ⨍ y in closedBall x r, ‖g y - c‖ ^ p.toReal ∂μ)
      (𝓝[>] 0) (𝓝 (‖g x - c‖ ^ p.toReal)) := by
    refine (ae_ball_iff hS).2 fun c _ => ?_
    have h2 : LocallyIntegrable (fun y => ‖g y - c‖ ^ p.toReal) μ := fun x =>
      ⟨closedBall x 1, closedBall_mem_nhds x one_pos, hint c x 1⟩
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average μ h2 1] with x hx
    refine hx (fun _ => x) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using (le_of_lt hr : (0 : ℝ) ≤ r)
  filter_upwards [h1] with x hx
  set A := (2 : ℝ) ^ (p.toReal - 1)
  have hA : 0 < A := by positivity
  have h3 : ∀ c ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ), ⨍ y in closedBall x r, ‖g y - g x‖ ^ p.toReal ∂μ ≤
      A * (⨍ y in closedBall x r, ‖g y - c‖ ^ p.toReal ∂μ + ‖g x - c‖ ^ p.toReal) := fun c _ => by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hm : 0 < μ.real (closedBall x r) := ENNReal.toReal_pos
      (measure_closedBall_pos μ x hr).ne' measure_closedBall_lt_top.ne
    have h4 : ∫ y in closedBall x r, ‖g y - g x‖ ^ p.toReal ∂μ ≤
        ∫ y in closedBall x r, A * (‖g y - c‖ ^ p.toReal + ‖g x - c‖ ^ p.toReal) ∂μ :=
      setIntegral_mono (hint _ _ _) (((hint _ _ _).add (integrable_const _)).const_mul A)
        fun y => norm_sub_rpow_le hq _ _ _
    rw [integral_const_mul, integral_add (hint _ _ _) (integrable_const _), setIntegral_const] at h4
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, inv_mul_le_iff₀ hm]
    refine h4.trans_eq ?_
    rw [smul_eq_mul]
    field_simp
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- a point of the dense set near the value
  have h5 : Tendsto (fun c => A * (‖g x - c‖ ^ p.toReal + ‖g x - c‖ ^ p.toReal)) (𝓝 (g x))
      (𝓝 0) := by
    have : ContinuousAt (fun c => A * (‖g x - c‖ ^ p.toReal + ‖g x - c‖ ^ p.toReal)) (g x) := by
      have h : ContinuousAt (fun c => ‖g x - c‖ ^ p.toReal) (g x) :=
        (continuous_const.sub continuous_id).norm.continuousAt.rpow_const (Or.inr (by linarith))
      exact continuousAt_const.mul (h.add h)
    have h0 := this.tendsto
    simpa [Real.zero_rpow (by linarith : p.toReal ≠ 0)] using h0
  obtain ⟨c, hcS, hc⟩ := hSd.inter_nhds_nonempty (h5 (Iio_mem_nhds hε))
  have h6 : Tendsto (fun r => A * (⨍ y in closedBall x r, ‖g y - c‖ ^ p.toReal ∂μ +
      ‖g x - c‖ ^ p.toReal)) (𝓝[>] 0) (𝓝 (A * (‖g x - c‖ ^ p.toReal + ‖g x - c‖ ^ p.toReal))) :=
    ((hx c hcS).add tendsto_const_nhds).const_mul A
  filter_upwards [h3 c hcS, h6 (Iio_mem_nhds hc)] with r h7 h8
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · exact h7.trans_lt h8
  · exact integral_nonneg fun y => by positivity

/-- The `L^p` norm on a set, divided by that of the constant one, is a mean. -/
theorem measure_rpow_mul_eLpNorm {α : Type*} [MeasurableSpace α] {ν : Measure α} {F : Type*}
    [NormedAddCommGroup F] (hp : p ≠ 0) (hp' : p ≠ ∞) {D : Set α} (h0 : ν D ≠ 0) (h1 : ν D ≠ ∞)
    {f : α → F} (hf : MemLp f p (ν.restrict D)) :
    ν D ^ (-(1 / p.toReal)) * eLpNorm f p (ν.restrict D) =
      ENNReal.ofReal ((⨍ y in D, ‖f y‖ ^ p.toReal ∂ν) ^ (1 / p.toReal)) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  rw [hf.eLpNorm_eq_integral_rpow_norm hp hp', setAverage_eq, smul_eq_mul,
    Real.mul_rpow (by positivity) (integral_nonneg fun y => by positivity),
    ENNReal.ofReal_mul (by positivity), one_div, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), measureReal_def,
    ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos h0 h1), ENNReal.ofReal_toReal h1]

section Plane

open FloerAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [SecondCountableTopology V]

attribute [local instance] LP.isAddHaarMeasure_volume_plane

/-- **Maps of class `W^{1,p}` of the plane, `2 < p < ∞`, are differentiable almost everywhere**, and
their derivative is the weak one. -/
theorem ae_differentiableAt {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hp : 2 < p) (hp' : p ≠ ∞)
    {u g₁ g₂ : ℝ × ℝ → V} (hc : ContinuousOn u U) (hg₁ : MemLp g₁ p (volume.restrict U))
    (hg₂ : MemLp g₂ p (volume.restrict U)) (h₁ : HasWeakPartial U (1, 0) u g₁)
    (h₂ : HasWeakPartial U (0, 1) u g₂) :
    ∀ᵐ x ∂volume.restrict U, DifferentiableAt ℝ u x ∧ fderiv ℝ u x (1, 0) = g₁ x ∧
      fderiv ℝ u x (0, 1) = g₂ x := by
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp').2 hp
  have hi : ∀ {g : ℝ × ℝ → V}, MemLp g p (volume.restrict U) → MemLp (U.indicator g) p volume :=
    fun h => (memLp_indicator_iff_restrict hU.measurableSet).2 h
  filter_upwards [ae_restrict_of_ae (ae_tendsto_average_rpow hp1 hp' (hi hg₁)),
    ae_restrict_of_ae (ae_tendsto_average_rpow hp1 hp' (hi hg₂)),
    ae_restrict_mem hU.measurableSet] with x hx₁ hx₂ hx
  set L : ℝ × ℝ →L[ℝ] V := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (g₁ x) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (g₂ x)
  have hL₁ : L (1, 0) = g₁ x := by simp [L]
  have hL₂ : L (0, 1) = g₂ x := by simp [L]
  suffices h : HasFDerivAt u L x from ⟨h.differentiableAt, h.fderiv.symm ▸ hL₁, h.fderiv.symm ▸ hL₂⟩
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
  set U' := ball x (R / 2)
  have hU'c : closedBall x (R / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hR)).trans hRU
  have hU' : U' ⊆ U := ball_subset_closedBall.trans hU'c
  -- the difference to the affine map
  set w : ℝ × ℝ → V := fun y => u y - L y
  have hwc : ContinuousOn w U := hc.sub L.continuous.continuousOn
  have hUm : volume.restrict U' ≤ volume.restrict U := Measure.restrict_mono_set _ hU'
  have hfin : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict U') :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hwm : MemLp w p (volume.restrict U') := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall x (R / 2)).exists_bound_of_continuousOn (hwc.mono hU'c)
    refine MemLp.of_bound ((hwc.mono hU').aestronglyMeasurable measurableSet_ball) C ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hC y (ball_subset_closedBall hy)
  have hgm : ∀ {g : ℝ × ℝ → V} (c : V), MemLp g p (volume.restrict U) →
      MemLp (fun y => g y - c) p (volume.restrict U') := fun c h =>
    (h.mono_measure hUm).sub (memLp_const c)
  have hw : ∀ {v : ℝ × ℝ} {g : ℝ × ℝ → V}, HasWeakPartial U v u g →
      HasWeakPartial U' v w fun y => g y - L v := fun {v g} h => by
    have h3 := (h.mono hU').add
      ((hasWeakPartial_fderiv (U := U') (v := v) L.contDiff.contDiffOn).const_smul (-1))
    refine h3.congr (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · simp [w, sub_eq_add_neg]
    · simp [sub_eq_add_neg]
  have key : ∀ y, 0 < ‖y - x‖ → ‖y - x‖ < R / 2 → ‖w y - w x‖ ≤ 8 * (p.toReal / (p.toReal - 2)) *
      ((⨍ z in closedBall x ‖y - x‖, ‖g₁ z - g₁ x‖ ^ p.toReal) ^ (1 / p.toReal) +
        (⨍ z in closedBall x ‖y - x‖, ‖g₂ z - g₂ x‖ ^ p.toReal) ^ (1 / p.toReal)) * ‖y - x‖ := by
    intro y hy hy'
    set s := ‖y - x‖
    have hD0 : (interior (closedBall x s)).Nonempty := by
      rw [interior_closedBall x hy.ne']
      exact nonempty_ball.2 hy
    have hDU : closedBall x s ⊆ interior U' := by
      rw [isOpen_ball.interior_eq]
      exact closedBall_subset_ball hy'
    have hDR : ∀ a ∈ closedBall x s, ∀ b ∈ closedBall x s, ‖b - a‖ ≤ 2 * s := fun a ha b hb => by
      have := dist_triangle_right b a x
      rw [dist_eq_norm] at this
      linarith [mem_closedBall.1 ha, mem_closedBall.1 hb]
    have hmor := (Published2.PuncturedStrip.Morrey.morrey_of_hasWeakPartial measurableSet_ball
      (isCompact_closedBall x s) (convex_closedBall x s) hD0 hDU hDR hp hp'
      (hwc.mono ((hDU.trans interior_subset).trans hU')) hwm (hgm (g₁ x) hg₁) (hgm (g₂ x) hg₂)
      (by simpa only [hL₁] using hw h₁) (by simpa only [hL₂] using hw h₂)).2 x
      (mem_closedBall_self hy.le) y (by simp [s, dist_eq_norm])
    have hv0 := (measure_closedBall_pos (volume : Measure (ℝ × ℝ)) x hy).ne'
    have hv1 : volume (closedBall x s) ≠ ∞ := measure_closedBall_lt_top.ne
    have hr : volume.restrict (closedBall x s) ≤ volume.restrict U' :=
      Measure.restrict_mono_set _ (hDU.trans interior_subset)
    have hm : ∀ g : ℝ × ℝ → V, ∀ c, 0 ≤ (⨍ z in closedBall x s, ‖g z - c‖ ^ p.toReal) ^
        (1 / p.toReal) := fun g c =>
      Real.rpow_nonneg (integral_nonneg fun z => by positivity) _
    have hc0 : 0 ≤ p.toReal / (p.toReal - 2) := div_nonneg (by linarith) (by linarith)
    rw [mul_assoc, mul_add, measure_rpow_mul_eLpNorm hp0 hp' hv0 hv1 ((hgm _ hg₁).mono_measure hr),
      measure_rpow_mul_eLpNorm hp0 hp' hv0 hv1 ((hgm _ hg₂).mono_measure hr),
      ← ENNReal.ofReal_add (hm _ _) (hm _ _), ← ENNReal.ofReal_mul (by positivity),
      ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (by positivity) (add_nonneg (hm _ _) (hm _ _)))] at hmor
    have hs2 : (2 * s) ^ (2 / p.toReal) * s ^ (1 - 2 / p.toReal) ≤ 2 * s := by
      rw [Real.mul_rpow zero_le_two hy.le, mul_assoc, ← Real.rpow_add hy, add_sub_cancel,
        Real.rpow_one]
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two
        ((div_le_one (by linarith)).2 hq.le)).trans_eq (Real.rpow_one _)
    have hT := add_nonneg (hm g₁ (g₁ x)) (hm g₂ (g₂ x))
    refine hmor.trans (le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left hs2
      (mul_nonneg (mul_nonneg zero_le_four hc0) hT)).trans_eq ?_)) <;> ring
  have hT : Tendsto (fun r => 8 * (p.toReal / (p.toReal - 2)) *
      ((⨍ z in closedBall x r, ‖g₁ z - g₁ x‖ ^ p.toReal) ^ (1 / p.toReal) +
        (⨍ z in closedBall x r, ‖g₂ z - g₂ x‖ ^ p.toReal) ^ (1 / p.toReal))) (𝓝[>] 0) (𝓝 0) := by
    have h4 : ∀ {g : ℝ × ℝ → V}, Tendsto (fun r => ⨍ y in closedBall x r,
        ‖U.indicator g y - U.indicator g x‖ ^ p.toReal) (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun r => (⨍ y in closedBall x r, ‖g y - g x‖ ^ p.toReal) ^ (1 / p.toReal))
          (𝓝[>] 0) (𝓝 0) := fun {g} h => by
      have h5 := h.rpow_const (p := 1 / p.toReal) (Or.inr (by positivity))
      rw [Real.zero_rpow (one_div_pos.2 (by linarith)).ne'] at h5
      refine h5.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr
      congr 1
      refine setAverage_congr_fun measurableSet_closedBall (Eventually.of_forall fun y hy => ?_)
      rw [indicator_of_mem (hRU (closedBall_subset_ball hr hy)), indicator_of_mem hx]
    simpa using ((h4 hx₁).add (h4 hx₂)).const_mul (8 * (p.toReal / (p.toReal - 2)))
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  obtain ⟨ρ, hρ, h6⟩ := Metric.mem_nhdsWithin_iff.1 (hT (Iio_mem_nhds hc))
  filter_upwards [ball_mem_nhds x hρ, ball_mem_nhds x (half_pos hR)] with y hy hy'
  rw [mem_ball, dist_eq_norm] at hy hy'
  rcases (norm_nonneg (y - x)).eq_or_lt with h0 | h0
  · rw [sub_eq_zero.1 (norm_eq_zero.1 h0.symm)]
    simp
  · have h7 := h6 ⟨by simpa [abs_of_pos h0] using hy, h0⟩
    rw [show u y - u x - L (y - x) = w y - w x by simp only [w, map_sub]; abel]
    exact (key y h0 hy').trans (mul_le_mul_of_nonneg_right (le_of_lt h7) h0.le)

end Plane

end Published2.Sobolev
