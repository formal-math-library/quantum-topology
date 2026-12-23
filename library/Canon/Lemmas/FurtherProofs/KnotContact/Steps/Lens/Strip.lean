/-
Holomorphic functions on the closed strip.
-/
import Canon.Lemmas.KnotContact.HalfPlane.StripBound
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.PlaneDiscs
import Mathlib.Analysis.Complex.Schwarz

/-!
# Holomorphic functions on the closed strip

The real part of a holomorphic function that is smooth up to the edges of the strip is largest on an
edge, if at all, and there its derivative does not vanish.

## Main results

* `KnotContact.le_re_of_re_pos`: functions with positive real part near the boundary of a disc.
* `KnotContact.eq_of_re_le`: the lemma of Hopf for the strip.
-/

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate

noncomputable section

namespace KnotContact

theorem interior_endStrip : interior endStrip = Complex.im ⁻¹' Ioo 0 Real.pi := by
  rw [show endStrip = Complex.im ⁻¹' Icc 0 Real.pi from rfl, Complex.interior_preimage_im,
    interior_Icc]

/-- Functions that are continuous on the strip and holomorphic inside. -/
theorem diffContOnCl_of_strip {f : ℂ → ℂ} (hf : ContinuousOn f endStrip)
    (hd : DifferentiableOn ℂ f (interior endStrip)) :
    DiffContOnCl ℂ f (Complex.im ⁻¹' Ioo 0 Real.pi) :=
  ⟨interior_endStrip ▸ hd, closure_strip ▸ hf⟩

/-- A holomorphic function with positive real part on a disc: at the distance `s` from the circle
the real part is at least a multiple of `s`. -/
theorem le_re_of_re_pos {h : ℂ → ℂ} {c w : ℂ} {r : ℝ} (hd : DifferentiableOn ℂ h (ball c r))
    (hpos : ∀ z ∈ ball c r, 0 < (h z).re) (hw : w ∈ ball c r) :
    (1 - ‖w - c‖ / r) * ((h c).re / 4) ≤ (h w).re := by
  have hr : 0 < r := nonempty_ball.1 ⟨w, hw⟩
  have hb := hpos c (mem_ball_self hr)
  set b := h c
  have hre (z : ℂ) (hz : z ∈ ball c r) : b.re ≤ ‖h z + conj b‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.conj_re]
    linarith [hpos z hz]
  have hsq (z : ℂ) : ‖h z + conj b‖ ^ 2 - ‖h z - b‖ ^ 2 = 4 * ((h z).re * b.re) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun z => (h z - b) / (h z + conj b))
    (R₂ := 1) ((hd.sub_const b).div (hd.add_const _) fun z hz h0 => ?_) (fun z hz => ?_) hw
  · have h2 : ‖h w - b‖ / ‖h w + conj b‖ ≤ ‖w - c‖ / r := by
      simpa [b, dist_eq_norm, div_eq_inv_mul] using h1
    set t := ‖w - c‖ / r
    have ht : t ≤ 1 := (div_le_one hr).2 (mem_ball_iff_norm.1 hw).le
    have ht0 : 0 ≤ t := by positivity
    rw [div_le_iff₀ (hb.trans_le (hre w hw))] at h2
    have h3 : ‖h w - b‖ ^ 2 ≤ t * ‖h w + conj b‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have h4 : (1 - t) * b.re ^ 2 ≤ (1 - t) * ‖h w + conj b‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le (hre w hw) 2) (sub_nonneg.2 ht)
    refine le_of_mul_le_mul_right (?_ : _ * (4 * b.re) ≤ _) (by positivity)
    linarith [hsq w]
  · have := hre z hz
    rw [h0, norm_zero] at this
    linarith
  · have h2 : ‖h z - b‖ ≤ ‖h z + conj b‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
      linarith [hsq z, mul_pos (hpos z hz) hb])
    simpa [b, norm_div] using div_le_one_of_le₀ h2 (norm_nonneg _)

variable {f : ℂ → ℂ}

theorem interior_endStrip_subset_closure : endStrip ⊆ closure (interior endStrip) := by
  rw [interior_endStrip, closure_strip]

/-- The equations of Cauchy and Riemann up to the edges. -/
theorem fderivWithin_I_of_strip (hf : ContDiffOn ℝ ∞ f endStrip)
    (hd : DifferentiableOn ℂ f (interior endStrip)) {w : ℂ} (hw : w ∈ endStrip) :
    fderivWithin ℝ f endStrip w Complex.I = Complex.I * fderivWithin ℝ f endStrip w 1 := by
  have hc := hf.continuousOn_fderivWithin uniqueDiffOn_endStrip (by simp)
  refine EqOn.of_subset_closure (s := interior endStrip) (t := endStrip)
    (f := fun w => fderivWithin ℝ f endStrip w Complex.I)
    (g := fun w => Complex.I * fderivWithin ℝ f endStrip w 1) (fun w hw => ?_)
    (hc.clm_apply continuousOn_const) (continuousOn_const.mul (hc.clm_apply continuousOn_const))
    interior_subset interior_endStrip_subset_closure hw
  have h1 : HasFDerivAt f _ w :=
    ((hd.differentiableAt (isOpen_interior.mem_nhds hw)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  simp only [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hw), h1.fderiv]
  simp

/-- **Hopf's lemma.**  A holomorphic function on the strip whose real part is largest at one point,
and whose derivative vanishes there if the point is on an edge, is constant. -/
theorem eq_of_re_le (hf : ContDiffOn ℝ ∞ f endStrip) (hd : DifferentiableOn ℂ f (interior endStrip))
    {w₀ : ℂ} (hw₀ : w₀ ∈ endStrip) (hmax : ∀ w ∈ endStrip, (f w).re ≤ (f w₀).re)
    (h0 : w₀ ∉ interior endStrip → fderivWithin ℝ f endStrip w₀ 1 = 0) :
    ∀ w ∈ endStrip, f w = f w₀ := by
  by_cases h : ∃ w ∈ interior endStrip, (f w).re = (f w₀).re
  · obtain ⟨w₁, hw₁, h1⟩ := h
    have hc : IsPreconnected (interior endStrip) := by
      rw [interior_endStrip]
      exact ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt Real.pi)).isPreconnected
    rcases (hd.analyticOnNhd isOpen_interior).is_constant_or_isOpen hc with ⟨c, hc⟩ | ho
    · have h2 : EqOn f (fun _ => c) endStrip := EqOn.of_subset_closure hc hf.continuousOn
        continuousOn_const interior_subset interior_endStrip_subset_closure
      exact fun w hw => (h2 hw).trans (h2 hw₀).symm
    · have h2 := Complex.isOpenMap_re _ (ho _ subset_rfl isOpen_interior)
      obtain ⟨y, hy, hy'⟩ := ((frequently_gt_nhds (f w₀).re).and_eventually
        (h2.mem_nhds ⟨_, ⟨w₁, hw₁, rfl⟩, h1⟩)).exists
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hy'
      exact absurd hy (hmax w (interior_subset hw)).not_gt
  · push Not at h
    have h1 (w : ℂ) (hw : w ∈ interior endStrip) : 0 < (f w₀ - f w).re := by
      rw [Complex.sub_re, sub_pos]
      exact (hmax w (interior_subset hw)).lt_of_ne (h w hw)
    have hi : w₀ ∉ interior endStrip := fun hw => h w₀ hw rfl
    -- the disc that touches both edges of the strip
    set c : ℂ := w₀.re + (Real.pi / 2 : ℝ) * Complex.I with hc
    have hcw : ‖c - w₀‖ = Real.pi / 2 := by
      have h2 : c - w₀ = (Real.pi / 2 - w₀.im : ℝ) * Complex.I :=
        Complex.ext (by simp [hc]) (by simp [hc])
      rw [h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [interior_endStrip] at hi
      rcases hw₀.1.eq_or_lt with h3 | h3
      · rw [← h3, sub_zero, abs_of_pos (by positivity)]
      · rw [hw₀.2.antisymm (not_lt.1 fun h4 => hi ⟨h3, h4⟩), abs_of_neg (by linarith [Real.pi_pos])]
        ring
    have hball : ball c (Real.pi / 2) ⊆ interior endStrip := fun z hz => by
      have h2 := (Complex.abs_im_le_norm (z - c)).trans_lt (mem_ball_iff_norm.1 hz)
      have h3 : (z - c).im = z.im - Real.pi / 2 := by simp [hc]
      rw [h3, abs_lt] at h2
      rw [interior_endStrip]
      exact ⟨by linarith, by linarith⟩
    have hD : HasFDerivWithinAt f (0 : ℂ →L[ℝ] ℂ) endStrip w₀ := by
      have h2 : fderivWithin ℝ f endStrip w₀ = 0 := by
        rw [← derivMap_self (fderivWithin ℝ f endStrip w₀), fderivWithin_I_of_strip hf hd hw₀,
          h0 hi, mul_zero]
        ext
        simp [derivMap_apply]
      exact h2 ▸ ((hf w₀ hw₀).differentiableWithinAt (by simp)).hasFDerivWithinAt
    set A := (f w₀ - f c).re / 4 with hA
    have hA0 : 0 < A := div_pos (h1 c (hball (mem_ball_self (by positivity)))) four_pos
    have hlow (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : w₀ + s * (c - w₀) ∈ ball c (Real.pi / 2) ∧
        s * A ≤ ‖f (w₀ + s * (c - w₀)) - f w₀‖ := by
      have h2 : ‖w₀ + s * (c - w₀) - c‖ = (1 - s) * (Real.pi / 2) := by
        rw [show w₀ + s * (c - w₀) - c = -((1 - s : ℝ) * (c - w₀)) by push_cast; ring, norm_neg,
          norm_mul, hcw, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2])]
      have h3 : w₀ + s * (c - w₀) ∈ ball c (Real.pi / 2) := by
        rw [mem_ball_iff_norm, h2]
        exact mul_lt_of_lt_one_left (by positivity) (by linarith [hs.1])
      refine ⟨h3, ?_⟩
      have h4 := le_re_of_re_pos (h := fun z => f w₀ - f z) ((hd.mono hball).const_sub _)
        (fun z hz => h1 z (hball hz)) h3
      rw [h2, mul_div_cancel_right₀ _ (by positivity), sub_sub_cancel] at h4
      rw [norm_sub_rev]
      exact h4.trans (Complex.re_le_norm _)
    have htend : Tendsto (fun s : ℝ => w₀ + s * (c - w₀)) (𝓝[>] 0) (𝓝[endStrip] w₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Continuous fun s : ℝ => w₀ + s * (c - w₀) := by fun_prop
        simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
        exact interior_subset (hball (hlow s hs).1)
    obtain ⟨s, h2, hs⟩ := ((htend.eventually (hD.isLittleO.def (c := A / Real.pi)
      (by positivity))).and (Ioo_mem_nhdsGT one_pos)).exists
    have h3 := (hlow s hs).2.trans (by simpa using h2)
    rw [hcw, abs_of_pos hs.1] at h3
    have h4 : A / Real.pi * (s * (Real.pi / 2)) = s * A / 2 := by
      field_simp
    linarith [mul_pos hs.1 hA0]

theorem exists_abs_re_le {p : ℂ → Prop} (htop : ∀ᶠ w in comap Complex.re atTop ⊓ 𝓟 endStrip, p w)
    (hbot : ∀ᶠ w in comap Complex.re atBot ⊓ 𝓟 endStrip, p w) :
    ∃ R : ℝ, ∀ w ∈ endStrip, R ≤ |w.re| → p w := by
  rw [eventually_inf_principal, eventually_comap] at htop hbot
  obtain ⟨R, hR⟩ := eventually_atTop.1 htop
  obtain ⟨R', hR'⟩ := eventually_atBot.1 hbot
  refine ⟨max R (-R'), fun w hw h => ?_⟩
  rcases le_abs'.1 h with h | h
  · exact hR' w.re (by linarith [le_max_right R (-R')]) w rfl hw
  · exact hR w.re (by linarith [le_max_left R (-R')]) w rfl hw

theorem mem_endStrip_ofReal (x : ℝ) : (x : ℂ) ∈ endStrip :=
  ⟨by simp, by simp [Real.pi_pos.le]⟩

theorem tendsto_ofReal_strip (l : Filter ℝ) : Tendsto (fun x : ℝ => (x : ℂ)) l
    (comap Complex.re l ⊓ 𝓟 endStrip) :=
  tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id,
    tendsto_principal.2 (.of_forall mem_endStrip_ofReal)⟩

theorem isCompact_inter_strip (M : ℝ) : IsCompact (endStrip ∩ {w | |w.re| ≤ M}) := by
  have h := (isCompact_Icc (a := -M) (b := M)).reProdIm (isCompact_Icc (a := 0) (b := Real.pi))
  convert h using 1
  ext w
  rw [Complex.mem_reProdIm, mem_Icc, ← abs_le, and_comm]
  rfl

end KnotContact
