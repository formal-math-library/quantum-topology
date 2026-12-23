/-
The region under an arc of the half plane as the image of a half disc.
-/
import Canon.Lemmas.FurtherTheory.CurveFloer.ArcMap

/-!
# Half discs

The region under an arc of the closed half plane is the image of the half disc with the same ends
under a smooth map that keeps the orientation and takes the semicircle to the arc and the diameter
to the interval.

## Main definitions

* `FurtherTheory.CurveFloer.semicircle`: the semicircle.

## Main results

* `FurtherTheory.CurveFloer.IsUpperArc.exists_halfDiscMap`.
-/

open Complex Set Metric FloerAnalysis.CPT Jordan
open scoped ContDiff Real

noncomputable section

namespace FurtherTheory.CurveFloer

/-- The upper semicircle about `m` of radius `c`, from left to right. -/
def semicircle (m c : ℝ) (τ : ℝ) : ℂ := m + c * exp ((π * (1 - τ) : ℝ) * I)

/-- The real part along the semicircle. -/
theorem semicircle_re (m c τ : ℝ) : (semicircle m c τ).re = m + c * Real.cos (π * (1 - τ)) := by
  rw [semicircle, add_re, ofReal_re, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- The height along the semicircle. -/
theorem semicircle_im (m c τ : ℝ) : (semicircle m c τ).im = c * Real.sin (π * (1 - τ)) := by
  rw [semicircle, add_im, ofReal_im, im_ofReal_mul, exp_ofReal_mul_I_im, zero_add]

/-- The velocity of the semicircle. -/
theorem hasDerivAt_semicircle (m c τ : ℝ) :
    HasDerivAt (semicircle m c) (c * (exp ((π * (1 - τ) : ℝ) * I) * ((-π : ℝ) * I))) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => ((π * (1 - τ) : ℝ) : ℂ) * I) ((-π : ℝ) * I) τ := by
    have h2 : HasDerivAt (fun τ : ℝ => π * (1 - τ)) (-π) τ := by
      simpa using ((hasDerivAt_id τ).const_sub 1).const_mul π
    exact h2.ofReal_comp.mul_const I
  exact (h1.cexp.const_mul (c : ℂ)).const_add (m : ℂ)

/-- The semicircle is an arc of the half plane. -/
theorem isUpperArc_semicircle {m c : ℝ} (hc : 0 < c) : IsUpperArc (semicircle m c) 0 1 := by
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hmem : ∀ τ ∈ uIcc (0 : ℝ) 1, π * (1 - τ) ∈ Icc 0 π := fun τ hτ => by
    rw [uIcc_of_le zero_le_one] at hτ
    exact ⟨mul_nonneg Real.pi_pos.le (by linarith [hτ.2]),
      mul_le_of_le_one_right Real.pi_pos.le (by linarith [hτ.1])⟩
  refine ⟨?_, fun τ hτ σ hσ h => ?_, fun τ _ => ?_, fun τ hτ => ?_, zero_ne_one, ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun τ : ℝ => π * (1 - τ) := by fun_prop
    exact contDiff_const.add (contDiff_const.mul
      ((ofRealCLM.contDiff.comp h1).mul contDiff_const).cexp)
  · have h1 := congrArg Complex.re h
    rw [semicircle_re, semicircle_re, add_right_inj, mul_right_inj' hc.ne'] at h1
    have h2 := Real.injOn_cos (hmem τ hτ) (hmem σ hσ) h1
    have h3 := mul_left_cancel₀ Real.pi_ne_zero h2
    linarith
  · rw [(hasDerivAt_semicircle m c τ).deriv]
    exact mul_ne_zero hc0 (mul_ne_zero (exp_ne_zero _)
      (mul_ne_zero (ofReal_ne_zero.2 (neg_ne_zero.2 Real.pi_ne_zero)) I_ne_zero))
  · rw [uIoo_of_lt zero_lt_one] at hτ
    rw [semicircle_im]
    refine mul_pos hc (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith [hτ.2])) ?_)
    exact mul_lt_of_lt_one_right Real.pi_pos (by linarith [hτ.1])
  · simp [semicircle_im]
  · simp [semicircle_im]
  · rw [(hasDerivAt_semicircle m c 0).deriv, im_ofReal_mul]
    simp [exp_pi_mul_I, hc.ne', Real.pi_ne_zero]
  · rw [(hasDerivAt_semicircle m c 1).deriv, im_ofReal_mul]
    simp [hc.ne', Real.pi_ne_zero]

/-- The points of the semicircle. -/
theorem mem_image_semicircle {m c : ℝ} (hc : 0 < c) {w : ℂ} :
    w ∈ semicircle m c '' uIcc 0 1 ↔ 0 ≤ w.im ∧ ‖w - m‖ = c := by
  constructor
  · rintro h
    refine ⟨(isUpperArc_semicircle hc).image_subset_closedUpper h, ?_⟩
    obtain ⟨τ, -, rfl⟩ := h
    rw [semicircle, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg hc.le]
  · rintro ⟨h0, h1⟩
    have h2 : 0 ≤ arg (w - m) := arg_nonneg_iff.2 (by simpa using h0)
    refine ⟨1 - arg (w - m) / π, ?_, ?_⟩
    · rw [uIcc_of_le zero_le_one]
      have h3 : arg (w - m) / π ≤ 1 := (div_le_one Real.pi_pos).2 (arg_le_pi _)
      exact ⟨by linarith, by linarith [div_nonneg h2 Real.pi_pos.le]⟩
    · have h3 := norm_mul_exp_arg_mul_I (w - m)
      rw [h1] at h3
      rw [semicircle, sub_sub_cancel, mul_div_cancel₀ _ Real.pi_ne_zero, h3, add_sub_cancel]

/-- **The half disc over an arc.**  The half disc with the ends of an arc goes onto the region under
the arc, the semicircle to the arc and the diameter to the interval. -/
theorem IsUpperArc.exists_halfDiscMap {u : ℝ → ℂ} {s t : ℝ} (hu : IsUpperArc u s t)
    (hlt : (u s).re < (u t).re) {m c : ℝ} (hm : m = ((u s).re + (u t).re) / 2)
    (hc : c = ((u t).re - (u s).re) / 2) :
    ∃ G : ℂ → ℂ, ContDiff ℝ ∞ G ∧ G (u s) = u s ∧ G (u t) = u t ∧
      ∀ w : ℂ, 0 ≤ w.im → ‖w - m‖ ≤ c → 0 < planeDet (fderiv ℝ G w) ∧ 0 ≤ (G w).im ∧
        (w.im = 0 → (G w).im = 0 ∧ (G w).re ∈ Icc (u s).re (u t).re) ∧
        (G w ∈ u '' uIcc s t ↔ ‖w - m‖ = c) := by
  have hc0 : 0 < c := by rw [hc]; linarith
  have h₀ := isUpperArc_semicircle (m := m) hc0
  have hs : u s = semicircle m c 0 := by
    refine Complex.ext ?_ (hu.start_im.trans h₀.start_im.symm)
    rw [semicircle_re, sub_zero, mul_one, Real.cos_pi, hm, hc]
    ring
  have ht : u t = semicircle m c 1 := by
    refine Complex.ext ?_ (hu.end_im.trans h₀.end_im.symm)
    rw [semicircle_re, sub_self, mul_zero, Real.cos_zero, hm, hc]
    ring
  obtain ⟨G₀, hG₀, h1, h2, h3, h4⟩ :=
    exists_cellMap_arcs h₀ hu hs ht (by rw [← hs, ← ht]; exact hlt)
  rw [← hs, ← ht] at h4
  rw [← hs] at h1
  rw [← ht] at h2
  set J := upperCurve (semicircle m c) 0 1
  have hJ : IsJordanCurve J := h₀.isJordanCurve
  obtain ⟨O, hO, hJO, hGO⟩ := hG₀.exists_contDiffOn
  obtain ⟨G, hG, he⟩ := exists_contDiff_eq_near hJ.isCompact_cell hO hJO
    fun z hz => hGO.contDiffAt (hO.mem_nhds hz)
  -- the half disc lies in the region under the semicircle
  have hcell : ∀ w : ℂ, 0 ≤ w.im → ‖w - m‖ ≤ c → w ∈ cell J := fun w hw hwc => by
    rcases hwc.eq_or_lt with h | h
    · exact .inr (.inl ((mem_image_semicircle hc0).2 ⟨hw, h⟩))
    have hup : Convex ℝ closedUpper :=
      convex_halfSpace_ge (f := fun w : ℂ => w.im) ⟨fun _ _ => by simp, fun _ _ => by simp⟩ 0
    refine h₀.isArcRegion.subset_of_isPreconnected (closedUpper ∩ ball (m : ℂ) c)
      (hup.inter (convex_ball _ _)).isPreconnected inter_subset_left
      (disjoint_left.2 fun v hv hv' => ?_) ⟨m, ⟨(ofReal_im m).ge, mem_ball_self hc0⟩, ?_⟩
      ⟨hw, mem_ball_iff_norm.2 h⟩
    · exact (mem_ball_iff_norm.1 hv.2).ne ((mem_image_semicircle hc0).1 hv').2
    · rw [h₀.isArcRegion.mem_axis _ (ofReal_im m), ← hs, ← ht, ofReal_re, uIcc_of_lt hlt]
      constructor <;> linarith
  have hJs : ∀ {w}, w ∈ segment ℝ (u t) (u s) → w ∈ cell J := fun {w} hw => by
    rw [hs, ht] at hw
    exact .inr (.inr hw)
  refine ⟨G, hG, ?_, ?_, fun w hw hwc => ?_⟩
  · rw [(he _ (hJs (right_mem_segment ℝ _ _))).self_of_nhds, h1]
  · rw [(he _ (hJs (left_mem_segment ℝ _ _))).self_of_nhds, h2]
  have hwJ := hcell w hw hwc
  have hGw := he w hwJ
  have hmem : G₀ w ∈ cell (upperCurve u s t) := hG₀.image_cell hJ ▸ mem_image_of_mem G₀ hwJ
  rw [hGw.fderiv_eq, hGw.self_of_nhds]
  refine ⟨hG₀.planeDet_pos w hwJ, hu.isArcRegion.subset_closedUpper hmem, fun h0 => ?_, ?_⟩
  · have h6 : w ∈ segment ℝ (u t) (u s) := by
      refine (mem_segment_iff hu.end_im hu.start_im).2 ⟨h0, ?_⟩
      have h7 := (abs_le.1 ((abs_re_le_norm (w - m)).trans hwc))
      rw [sub_re, ofReal_re] at h7
      rw [uIcc_of_gt hlt]
      constructor <;> linarith
    have h8 := (mem_segment_iff hu.end_im hu.start_im).1 (h4 w h6)
    exact ⟨h8.1, uIcc_of_gt hlt ▸ h8.2⟩
  · rw [← h3, hG₀.injOn.mem_image_iff ((subset_union_left.trans (subset_cell J))) hwJ,
      mem_image_semicircle hc0, and_iff_right hw]

end FurtherTheory.CurveFloer
