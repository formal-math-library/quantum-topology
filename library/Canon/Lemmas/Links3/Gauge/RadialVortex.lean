/-
Radially symmetric vortices: positivity, regularity at the origin, existence and uniqueness.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.VortexRegularity
import Canon.Published3.Gauge.Vortex

/-!
# Radially symmetric vortices

The functions `f` and `a` of a radially symmetric vortex are determined by `log (f² / σ ^ N)` as a
function of `σ = r²`.  This turns the equations into those of `SeibergWitten.SolidTorus`, for which
existence and uniqueness are known.

## Main results

* `Published3.Gauge.IsRadialVortex.pos`: the norm of the section is positive outside the origin.
* `Published3.Gauge.IsRadialVortex.exists_tendsto`: the section vanishes to the order `N` at the
  origin.
* `Published3.Gauge.IsRadialVortex.exists_isRadialVortex_sq`, and
  `Published3.Gauge.isRadialVortex_of_sq`: the equations in terms of `σ = r²`.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace Published3.Gauge

variable {ρ : ℝ → ℝ} {N : ℕ} {f a : ℝ → ℝ}

/-- The norm of the section of a radially symmetric vortex is positive outside the origin. -/
theorem IsRadialVortex.pos (h : IsRadialVortex ρ N f a) {r : ℝ} (hr : 0 < r) : 0 < f r := by
  set c : ℝ → ℝ := fun t => (N - a t) / t with hc
  have hcc : ContinuousOn c (Ioi 0) := fun t ht =>
    ((continuousAt_const.sub (h.hasDerivAt_form t ht).continuousAt).div continuousAt_id
      (ne_of_gt ht)).continuousWithinAt
  set C : ℝ → ℝ := fun t => ∫ s in r..t, c s with hC
  have hCd : ∀ t, 0 < t → HasDerivAt C (c t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right
      (hcc.mono fun s hs => lt_of_lt_of_le (lt_min hr ht) hs.1).intervalIntegrable
      (hcc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hcc.continuousAt (Ioi_mem_nhds ht))
  have hg : ∀ t, 0 < t → HasDerivAt (fun t => f t * Real.exp (-C t)) 0 t := fun t ht => by
    refine ((h.hasDerivAt_section t ht).mul (hCd t ht).neg.exp).congr_deriv ?_
    simp only [hc]
    ring
  have hconst : ∀ t, 0 < t → f t * Real.exp (-C t) = f r := fun t ht => by
    have h1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs => (hg s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hg s hs).deriv) (mem_Ioi.2 ht) (mem_Ioi.2 hr)
    simpa [hC] using h1
  obtain ⟨t, ht, ht0⟩ := ((h.tendsto_one.eventually (lt_mem_nhds one_pos)).and
    (eventually_gt_atTop 0)).exists
  rw [← hconst t ht0]
  exact mul_pos ht (Real.exp_pos _)

/-- The derivative of `log (f / r ^ N)`. -/
theorem IsRadialVortex.hasDerivAt_log (h : IsRadialVortex ρ N f a) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => Real.log (f r) - N * Real.log r) (-(a r / r)) r := by
  refine (((h.hasDerivAt_section r hr).log (h.pos hr).ne').sub
    ((Real.hasDerivAt_log hr.ne').const_mul (N : ℝ))).congr_deriv ?_
  have := (h.pos hr).ne'
  field_simp
  ring

/-- If the metric is bounded at the origin, then the section of a radially symmetric vortex of
degree `N` vanishes there exactly to the order `N`. -/
theorem IsRadialVortex.exists_tendsto (h : IsRadialVortex ρ N f a) {C : ℝ}
    (hC : ∀ᶠ r in 𝓝[>] 0, |ρ r| ≤ C) :
    ∃ L, Tendsto (fun r => Real.log (f r) - N * Real.log r) (𝓝[>] 0) (𝓝 L) := by
  set H : ℝ → ℝ := fun r => Real.log (f r) - N * Real.log r
  have ha : ∀ᶠ r in 𝓝[>] 0, a r ≤ 1 / 2 :=
    (h.tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun r hr => hr.le
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((ha.and hC).and (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hsub ⟨hδ, le_rfl⟩).1.2
  -- first bound of the section
  have hmono : MonotoneOn (fun r => H r + 1 / 2 * Real.log r) (Ioc 0 δ) := by
    have hd : ∀ r, 0 < r → HasDerivAt (fun r => H r + 1 / 2 * Real.log r)
        (-(a r / r) + 1 / 2 * r⁻¹) r := fun r hr =>
      (h.hasDerivAt_log hr).add ((Real.hasDerivAt_log hr.ne').const_mul _)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 δ)
      (fun r hr => (hd r hr.1).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr).1).hasDerivWithinAt) fun r hr => ?_
    have hr := interior_subset hr
    have h1 := mul_nonneg (sub_nonneg.2 (hsub hr).1.1) (inv_nonneg.2 hr.1.le)
    rw [div_eq_mul_inv]
    linarith
  set M := Real.exp (2 * (H δ + 1 / 2 * Real.log δ))
  have hM : ∀ r ∈ Ioc 0 δ, r * f r ^ 2 ≤ M := fun r hr => by
    have hf := h.pos hr.1
    have h1 := hmono hr ⟨hδ, le_rfl⟩ hr.2
    have h2 : (N : ℝ) * Real.log r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos N.cast_nonneg
      (Real.log_nonpos hr.1.le (hsub hr).2.le)
    rw [← Real.exp_log (mul_pos hr.1 (pow_pos hf 2)), Real.log_mul hr.1.ne' (pow_pos hf 2).ne',
      Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    simp only [H] at h1 ⊢
    push_cast
    linarith
  -- the connection is of the order of `r`
  set K := C / 2 * (1 + M)
  have hK0 : 0 ≤ K := mul_nonneg (by linarith) (by positivity)
  have haK : ∀ r ∈ Ioc 0 δ, |ρ r / 2 * r * (1 - f r ^ 2)| ≤ K := fun r hr => by
    have h1 : |r - r * f r ^ 2| ≤ 1 + M := by
      have := hM r hr
      have h3 : r < 1 := (hsub hr).2
      have h4 := hr.1
      have h5 : 0 ≤ r * f r ^ 2 := by positivity
      have h6 : 0 < M := Real.exp_pos _
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [mul_assoc, mul_sub, mul_one, abs_mul, abs_div, abs_two]
    exact mul_le_mul (div_le_div_of_nonneg_right (hsub hr).1.2 zero_le_two) h1 (abs_nonneg _)
      (by linarith)
  have hle : ∀ r ∈ Ioc 0 δ, |a r| ≤ K * r := fun r hr => by
    have h1 : ∀ᶠ s in 𝓝[>] 0, |a r - a s| ≤ K * |r - s| := by
      filter_upwards [Ioc_mem_nhdsGT hδ] with s hs
      exact (convex_Ioc 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (h.hasDerivAt_form t ht.1).hasDerivWithinAt) haK hs hr
    have h2 := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub h.tendsto_zero).abs)
      ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).abs.const_mul K) h1
    simpa [abs_of_pos hr.1] using h2
  -- the logarithm is Lipschitz continuous
  have hlip : LipschitzOnWith K.toNNReal H (Ioc 0 δ) :=
    (convex_Ioc 0 δ).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun r hr => (h.hasDerivAt_log hr.1).hasDerivWithinAt) fun r hr => by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal K hK0, coe_nnnorm, norm_neg, Real.norm_eq_abs,
          abs_div, abs_of_pos hr.1]
        exact (div_le_iff₀ hr.1).2 (hle r hr)
  obtain ⟨g, hg, hgH⟩ := hlip.extend_real
  exact ⟨g 0, ((hg.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
    (Filter.mem_of_superset (Ioc_mem_nhdsGT hδ) fun r hr => (hgH hr).symm)⟩

/-- The connection of a radially symmetric vortex is determined by the section. -/
theorem IsRadialVortex.eqOn_form {ρ' f' a' : ℝ → ℝ} (h : IsRadialVortex ρ N f a)
    (h' : IsRadialVortex ρ' N f' a') (he : EqOn f f' (Ioi 0)) : EqOn a a' (Ioi 0) := fun r hr => by
  have h1 := ((h'.hasDerivAt_section r hr).congr_of_eventuallyEq
    (he.eventuallyEq_of_mem (Ioi_mem_nhds hr))).unique (h.hasDerivAt_section r hr)
  rw [← he hr, div_left_inj' (ne_of_gt hr)] at h1
  linarith [mul_right_cancel₀ (h.pos hr).ne' h1]

/-- For a section of norm at most one the form `a` tends to the degree at infinity, that is, the
curvature of the vortex has the integral `2 π N`. -/
theorem IsRadialVortex.tendsto_form (h : IsRadialVortex ρ N f a) (hρ : ∀ r, 0 < r → 0 ≤ ρ r)
    (hf : ∀ r, 0 < r → f r ≤ 1) : Tendsto a atTop (𝓝 N) := by
  have hmono : MonotoneOn a (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun r hr => (h.hasDerivAt_form r hr).continuousAt.continuousWithinAt)
      (fun r hr => (h.hasDerivAt_form r (interior_subset hr)).hasDerivWithinAt) fun r hr => ?_
    have hr : 0 < r := interior_subset (s := Ioi (0 : ℝ)) hr
    exact mul_nonneg (mul_nonneg (div_nonneg (hρ r hr) zero_le_two) hr.le)
      (sub_nonneg.2 ((sq_le_one_iff₀ (h.pos hr).le).2 (hf r hr)))
  have hlog : Tendsto (fun r => Real.log (f r)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h.tendsto_one
  have hd : ∀ (c r : ℝ), 0 < r → HasDerivAt (fun r => Real.log (f r) - c * Real.log r)
      ((N - a r - c) / r) r := fun c r hr => by
    refine (((h.hasDerivAt_section r hr).log (h.pos hr).ne').sub
      ((Real.hasDerivAt_log hr.ne').const_mul c)).congr_deriv ?_
    have := (h.pos hr).ne'
    field_simp
  -- the form is at most `N`, because otherwise the section tends to zero
  have hle : ∀ r, 0 < r → a r ≤ N := fun r hr => by
    by_contra hlt
    push Not at hlt
    have h1 : AntitoneOn (fun t => Real.log (f t) - (N - a r) * Real.log t) (Ici r) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici r)
        (fun t ht => (hd _ t (hr.trans_le ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hd _ t (hr.trans_le (interior_subset ht))).hasDerivWithinAt) fun t ht => ?_
      have ht := interior_subset ht
      have := hmono hr (hr.trans_le ht) ht
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hr.trans_le ht).le
    have h2 : Tendsto (fun t => (N - a r) * Real.log t +
        (Real.log (f r) - (N - a r) * Real.log r)) atTop atBot :=
      (Real.tendsto_log_atTop.const_mul_atTop_of_neg (sub_neg.2 hlt)).atBot_add tendsto_const_nhds
    refine not_tendsto_nhds_of_tendsto_atBot (tendsto_atBot_mono' atTop ?_ h2) 0 hlog
    filter_upwards [eventually_ge_atTop r] with t ht
    have := h1 self_mem_Ici ht ht
    simp only at this
    linarith
  -- it comes close to `N`, because otherwise the section tends to infinity
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · by_contra hne
    have hab : ∀ r, 0 < r → a r ≤ b := fun r hr => by
      by_contra hlt
      refine hne ?_
      filter_upwards [eventually_ge_atTop r] with t ht
      exact (not_le.1 hlt).trans_le (hmono hr (hr.trans_le ht) ht)
    have h1 : MonotoneOn (fun t => Real.log (f t) - (N - b) * Real.log t) (Ioi 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
        (fun t ht => (hd _ t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd _ t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
      have ht : 0 < t := interior_subset (s := Ioi (0 : ℝ)) ht
      exact div_nonneg (by linarith [hab t ht]) ht.le
    have h2 : Tendsto (fun t => (N - b) * Real.log t + Real.log (f 1)) atTop atTop :=
      (Real.tendsto_log_atTop.const_mul_atTop (sub_pos.2 hb)).atTop_add tendsto_const_nhds
    refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' atTop ?_ h2) 0 hlog
    filter_upwards [eventually_ge_atTop 1] with t ht
    have := h1 (mem_Ioi.2 one_pos) (mem_Ioi.2 (one_pos.trans_le ht)) ht
    simp only [Real.log_one] at this
    linarith
  · filter_upwards [eventually_gt_atTop 0] with r hr using (hle r hr).trans_lt hb

open SeibergWitten

private theorem tendsto_sq_nhdsGT : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hr => mem_Ioi.2 (pow_pos hr 2))

private theorem tendsto_sqrt_nhdsGT : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Real.continuous_sqrt.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hr => Real.sqrt_pos.2 hr)

/-- The squared norm of the section in terms of `σ = r²`. -/
theorem sq_pow_mul_exp (r x : ℝ) (N : ℕ) :
    (r ^ N * Real.exp (x / 2)) ^ 2 = (r ^ 2) ^ N * Real.exp x := by
  rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul, ← pow_mul, mul_comm N 2, Nat.cast_two,
    mul_div_cancel₀ _ two_ne_zero]

/-- A solution of the equations in terms of `σ = r²` gives a radially symmetric vortex. -/
theorem isRadialVortex_of_sq {q v w : ℝ → ℝ} (h : SolidTorus.IsRadialVortex q N v w) :
    IsRadialVortex (fun r => 4 * q (r ^ 2)) N (fun r => r ^ N * Real.exp (v (r ^ 2) / 2))
      fun r => -w (r ^ 2) where
  hasDerivAt_section r hr := by
    have h1 := HasDerivAt.comp (h := fun r => r ^ 2) r (h.hasDerivAt (r ^ 2) (pow_pos hr 2))
      (hasDerivAt_pow 2 r)
    refine ((hasDerivAt_pow N r).mul (h1.div_const 2).exp).congr_deriv ?_
    have h2 : (N : ℝ) * r ^ (N - 1) * r = N * r ^ N := by
      rcases N with _ | n
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    simp only [Function.comp_apply]
    rw [eq_div_iff hr.ne']
    field_simp
    linear_combination 2 * r * h2
  hasDerivAt_form r hr := by
    refine (HasDerivAt.comp (h := fun r => r ^ 2) r (h.hasDerivAt_flux (r ^ 2) (pow_pos hr 2))
      (hasDerivAt_pow 2 r)).neg.congr_deriv ?_
    rw [sq_pow_mul_exp]
    push_cast
    ring
  tendsto_zero := by
    simpa using (h.tendsto_zero.comp tendsto_sq_nhdsGT).neg
  tendsto_one := by
    have h1 := ((Real.continuous_sqrt.tendsto 1).comp
      (h.tendsto_one.comp (tendsto_pow_atTop two_ne_zero)))
    rw [Real.sqrt_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    simp only [Function.comp_apply]
    rw [← sq_pow_mul_exp, Real.sqrt_sq (by positivity)]

/-- If the metric is bounded at the origin, then the functions of a radially symmetric vortex come
from a solution of the equations in terms of `σ = r²`. -/
theorem IsRadialVortex.exists_isRadialVortex_sq (h : IsRadialVortex ρ N f a) {C : ℝ}
    (hC : ∀ᶠ r in 𝓝[>] 0, |ρ r| ≤ C) :
    ∃ v w : ℝ → ℝ, SolidTorus.IsRadialVortex (fun σ => ρ (Real.sqrt σ) / 4) N v w ∧
      ∀ r, 0 < r → f r = r ^ N * Real.exp (v (r ^ 2) / 2) ∧ a r = -w (r ^ 2) := by
  obtain ⟨L, hL⟩ := h.exists_tendsto hC
  set H : ℝ → ℝ := fun r => Real.log (f r) - N * Real.log r with hH
  set v : ℝ → ℝ := fun σ => if 0 < σ then 2 * H (Real.sqrt σ) else 2 * L with hv
  have hvσ : ∀ σ, 0 < σ → v σ = 2 * H (Real.sqrt σ) := fun σ hσ => if_pos hσ
  have hf : ∀ r, 0 < r → f r = r ^ N * Real.exp (v (r ^ 2) / 2) := fun r hr => by
    rw [hvσ _ (pow_pos hr 2), Real.sqrt_sq hr.le, mul_div_cancel_left₀ _ two_ne_zero, hH,
      Real.exp_sub, Real.exp_log (h.pos hr), Real.exp_nat_mul, Real.exp_log hr]
    field_simp
  refine ⟨v, fun σ => -a (Real.sqrt σ), ⟨?_, fun σ hσ => ?_, fun σ hσ => ?_, ?_, ?_⟩,
    fun r hr => ⟨hf r hr, by rw [neg_neg, Real.sqrt_sq hr.le]⟩⟩
  · have h0 : v 0 = 2 * L := if_neg (lt_irrefl 0)
    rw [← Ioi_insert, continuousWithinAt_insert_self, ContinuousWithinAt, h0]
    exact ((hL.comp tendsto_sqrt_nhdsGT).const_mul 2).congr'
      (eventually_nhdsWithin_of_forall fun σ hσ => (hvσ σ hσ).symm)
  · have hs := Real.sqrt_pos.2 hσ
    have h1 := (HasDerivAt.comp σ (h.hasDerivAt_log hs) (Real.hasDerivAt_sqrt hσ.ne')).const_mul 2
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hσ] with t ht using hvσ t ht
    · have h2 := Real.mul_self_sqrt hσ.le
      field_simp
      linear_combination a (Real.sqrt σ) * h2
  · have hs := Real.sqrt_pos.2 hσ
    refine (HasDerivAt.comp σ (h.hasDerivAt_form _ hs)
      (Real.hasDerivAt_sqrt hσ.ne')).neg.congr_deriv ?_
    have h1 : f (Real.sqrt σ) ^ 2 = σ ^ N * Real.exp (v σ) := by
      rw [hf _ hs, sq_pow_mul_exp, Real.sq_sqrt hσ.le]
    rw [h1]
    field_simp
    ring
  · simpa using (h.tendsto_zero.comp tendsto_sqrt_nhdsGT).neg
  · have h1 := (h.tendsto_one.comp Real.tendsto_sqrt_atTop).pow 2
    rw [one_pow] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    simp only [Function.comp_apply]
    rw [hf _ (Real.sqrt_pos.2 hσ), sq_pow_mul_exp, Real.sq_sqrt hσ.le]

end Published3.Gauge
