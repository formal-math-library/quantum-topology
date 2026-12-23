/-
A flow of four-space that ends in the collapse of a collar onto the unit sphere.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.RadialPush

/-!
# Flows into radial collapses

With `0 < a < b ≤ 1` and a width `δ` there is a moving radial map of `ℝ⁴` that never moves the ball
of radius `a`, moves nothing at times up to `0`, and from time `1` on is, off the ball of radius
`b`, the radial collapse.  Its differential is as large as the image allows.

## Main definitions and results

* `Lasagna.GlTwo.FlowData`: the radii and the width.
* `FlowData.profile`, `FlowData.map`: the moving profile and the moving map.
* `FlowData.exists_fderiv_map`: the differential.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The radii and the width of a flow into a collapse. -/
structure FlowData where
  /-- Nothing within this radius moves. -/
  inner : ℝ
  /-- From this radius on the collapse is total at time `1`. -/
  rim : ℝ
  /-- The width of the collapse. -/
  width : ℝ
  /-- The inner radius is positive. -/
  inner_pos : 0 < inner
  /-- The radii increase. -/
  inner_lt_rim : inner < rim
  /-- They are at most `1`. -/
  rim_le_one : rim ≤ 1
  /-- The width is positive. -/
  width_pos : 0 < width

namespace FlowData

variable (d : FlowData) {s r : ℝ} {y : E4}

/-- How much of the collapse is made. -/
def weight (s r : ℝ) : ℝ :=
  Real.smoothTransition s * Real.smoothTransition ((r - d.inner) / (d.rim - d.inner))

/-- The moving profile. -/
def profile (s r : ℝ) : ℝ := r + d.weight s r * (pushProfile d.width r - r)

/-- The moving map. -/
def map (x : ℝ × E4) : E4 := (d.profile x.1 ‖x.2‖ * ‖x.2‖⁻¹) • x.2

theorem weight_mem (s r : ℝ) : d.weight s r ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem weight_of_le (hr : r ≤ d.inner) : d.weight s r = 0 := by
  rw [weight, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 hr) (sub_nonneg.2 d.inner_lt_rim.le)), mul_zero]

theorem weight_of_ge (hr : d.rim ≤ r) : d.weight s r = Real.smoothTransition s := by
  have h : 1 ≤ (r - d.inner) / (d.rim - d.inner) := by
    rw [one_le_div (sub_pos.2 d.inner_lt_rim)]; exact sub_le_sub hr le_rfl
  rw [weight, Real.smoothTransition.one_of_one_le h, mul_one]

theorem profile_of_le (hr : r ≤ d.inner) : d.profile s r = r := by
  simp [profile, d.weight_of_le hr]

theorem profile_of_nonpos (hs : s ≤ 0) : d.profile s r = r := by
  simp [profile, weight, Real.smoothTransition.zero_of_nonpos hs]

theorem profile_of_one_le (hs : 1 ≤ s) (hr : d.rim ≤ r) :
    d.profile s r = pushProfile d.width r := by
  simp [profile, d.weight_of_ge hr, Real.smoothTransition.one_of_one_le hs]

theorem profile_of_far (hr : 1 + d.width ≤ r) : d.profile s r = r := by
  simp [profile, pushProfile_of_le d.width_pos hr]

theorem profile_one (s : ℝ) : d.profile s 1 = 1 := by
  simp [profile, pushProfile_of_le_one d.width_pos le_rfl]

theorem le_profile (hr : r ≤ 1) : r ≤ d.profile s r ∧ d.profile s r ≤ 1 := by
  obtain ⟨h0, h1⟩ := d.weight_mem s r
  rw [profile, pushProfile_of_le_one d.width_pos hr]
  constructor <;> nlinarith

theorem profile_le_max (s r : ℝ) : d.profile s r ≤ max 1 r := by
  obtain ⟨h0, h1⟩ := d.weight_mem s r
  rw [profile]
  nlinarith [pushProfile_le d.width_pos r, le_max_right (1 : ℝ) r]

theorem one_lt_profile (hr : 1 < r) : 1 < d.profile s r := by
  obtain ⟨h0, h1⟩ := d.weight_mem s r
  have hp : 1 < pushProfile d.width r := by
    simp only [pushProfile, lt_add_iff_pos_right]
    exact mul_pos (sub_pos.2 hr)
      (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 hr) d.width_pos))
  rw [profile]
  rcases h1.eq_or_lt with h | h
  · rw [h]; linarith
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 hp.le)]

theorem profile_pos (hr : 0 < r) : 0 < d.profile s r := by
  rcases le_or_gt r 1 with h | h
  · exact hr.trans_le (d.le_profile h).1
  · exact zero_lt_one.trans (d.one_lt_profile h)

theorem inner_le_profile (hr : d.inner ≤ r) : d.inner ≤ d.profile s r := by
  rcases le_or_gt r 1 with h | h
  · exact hr.trans (d.le_profile h).1
  · linarith [d.one_lt_profile (s := s) h, d.inner_lt_rim, d.rim_le_one]

theorem contDiff_profile : ContDiff ℝ ∞ fun q : ℝ × ℝ => d.profile q.1 q.2 := by
  have hP : ContDiff ℝ ∞ fun q : ℝ × ℝ => pushProfile d.width q.2 :=
    contDiff_const.add ((contDiff_snd.sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_snd.sub contDiff_const).div_const _)))
  exact contDiff_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_snd.sub contDiff_const).div_const _))).mul
      (hP.sub contDiff_snd))

theorem norm_map (x : ℝ × E4) : ‖d.map x‖ = d.profile x.1 ‖x.2‖ := by
  rcases eq_or_ne x.2 0 with h | h
  · simp [map, h, d.profile_of_le d.inner_pos.le]
  · have hn := norm_pos_iff.2 h
    rw [map, norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg (d.profile_pos hn).le,
      inv_mul_cancel_right₀ hn.ne']

theorem map_of_profile_eq {x : ℝ × E4} (h : d.profile x.1 ‖x.2‖ = ‖x.2‖) : d.map x = x.2 := by
  rcases eq_or_ne x.2 0 with h0 | h0
  · simp [map, h0]
  · rw [map, h, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]

theorem map_of_le (hy : ‖y‖ ≤ d.inner) : d.map (s, y) = y :=
  d.map_of_profile_eq (d.profile_of_le hy)

theorem map_of_far (hy : 1 + d.width ≤ ‖y‖) : d.map (s, y) = y :=
  d.map_of_profile_eq (d.profile_of_far hy)

theorem map_of_nonpos (hs : s ≤ 0) : d.map (s, y) = y :=
  d.map_of_profile_eq (d.profile_of_nonpos hs)

theorem map_of_norm_eq_one (hy : ‖y‖ = 1) : d.map (s, y) = y :=
  d.map_of_profile_eq (show d.profile s ‖y‖ = ‖y‖ by rw [hy, d.profile_one])

theorem map_of_one_le (hs : 1 ≤ s) (hy : d.rim ≤ ‖y‖) :
    d.map (s, y) = radialPush (fun _ : ℝ => d.width) (s, y) := by
  simp only [map, radialPush, d.profile_of_one_le hs hy]

theorem contDiff_map : ContDiff ℝ ∞ d.map := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases h : ‖x.2‖ < d.inner
  · exact contDiffAt_snd.congr_of_eventuallyEq (eventually_of_mem
      ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds h) fun z hz =>
        d.map_of_le (s := z.1) (le_of_lt hz))
  · have h0 : x.2 ≠ 0 := fun e => h (by rw [e, norm_zero]; exact d.inner_pos)
    have hn : ContDiffAt ℝ ∞ (fun z : ℝ × E4 => ‖z.2‖) x := contDiffAt_snd.norm ℝ h0
    exact ((d.contDiff_profile.contDiffAt.comp x (contDiffAt_fst.prodMk hn)).mul
      (hn.inv (norm_ne_zero_iff.2 h0))).smul contDiffAt_snd

/-- Where the profile stands still the image is on the unit sphere. -/
theorem profile_eq_one_of_deriv_eq_zero (h : deriv (d.profile s) r = 0) : d.profile s r = 1 := by
  obtain ⟨h0, h1⟩ := d.weight_mem s r
  have hσ : DifferentiableAt ℝ (fun t => d.weight s t) r :=
    ((Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_id.sub contDiff_const).div_const _)).differentiable (by simp) r |>.const_mul _
  have hP : DifferentiableAt ℝ (pushProfile d.width) r := by
    unfold pushProfile
    exact (differentiableAt_const _).add ((differentiableAt_id.sub (differentiableAt_const _)).mul
      (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).comp r
        ((differentiableAt_id.sub (differentiableAt_const _)).div_const _)))
  have hd : HasDerivAt (d.profile s) (1 + (deriv (fun t => d.weight s t) r *
      (pushProfile d.width r - r) + d.weight s r * (deriv (pushProfile d.width) r - 1))) r :=
    (hasDerivAt_id' r).add (hσ.hasDerivAt.mul (hP.hasDerivAt.sub (hasDerivAt_id' r)))
  rw [hd.deriv] at h
  have hw' : 0 ≤ deriv (fun t => d.weight s t) r :=
    ((Real.smoothTransition.monotone.comp fun u v huv =>
      div_le_div_of_nonneg_right (sub_le_sub_right huv _)
        (sub_nonneg.2 d.inner_lt_rim.le)).const_mul (Real.smoothTransition.nonneg s)).deriv_nonneg
  rcases le_or_gt r 1 with hr | hr
  · have hP0 : deriv (pushProfile d.width) r = 0 := by
      rcases hr.lt_or_eq with hlt | rfl
      · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
          (eventually_of_mem (Iio_mem_nhds hlt) fun t ht =>
            pushProfile_of_le_one d.width_pos (le_of_lt ht)), deriv_const]
      · have := hP.hasDerivAt.hasDerivWithinAt (s := Iic (1 : ℝ))
        exact (uniqueDiffWithinAt_Iic _).eq_deriv _ this
          ((hasDerivWithinAt_const (1 : ℝ) _ (1 : ℝ)).congr
            (fun t ht => pushProfile_of_le_one d.width_pos ht)
            (pushProfile_of_le_one d.width_pos le_rfl))
    rw [pushProfile_of_le_one d.width_pos hr, hP0] at h
    have : d.weight s r = 1 := by nlinarith [mul_nonneg hw' (sub_nonneg.2 hr)]
    simp [profile, this, pushProfile_of_le_one d.width_pos hr]
  · have hw0 : deriv (fun t => d.weight s t) r = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ => Real.smoothTransition s)
        (eventually_of_mem (Ioi_mem_nhds hr) fun t ht =>
          d.weight_of_ge (d.rim_le_one.trans (le_of_lt ht))), deriv_const]
    rw [hw0, zero_mul, zero_add] at h
    have hP1 := deriv_pushProfile_pos d.width_pos hr
    exfalso
    rcases h1.eq_or_lt with h' | h'
    · rw [h'] at h; linarith
    · nlinarith [mul_nonneg h0 hP1.le]

/-- **The differential is as large as the image allows.** -/
theorem exists_fderiv_map {u : E4} (hu : ‖d.map (s, y)‖ = 1 → ⟪y, u⟫ = 0) :
    ∃ v, fderiv ℝ (fun x => d.map (s, x)) y v = u ∧ (⟪y, u⟫ = 0 → ‖y‖ = 1 → v = u) := by
  by_cases hy : ‖y‖ < d.inner
  · refine ⟨u, ?_, fun _ _ => rfl⟩
    rw [((hasFDerivAt_id y).congr_of_eventuallyEq (f₁ := fun x => d.map (s, x))
      (eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hy)
        fun z hz => d.map_of_le (s := s) (le_of_lt hz))).fderiv]
    rfl
  · have h0 : y ≠ 0 := fun e => hy (by rw [e, norm_zero]; exact d.inner_pos)
    have hg : DifferentiableAt ℝ (d.profile s) ‖y‖ :=
      (d.contDiff_profile.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    by_cases hc : ‖y‖ = 1 ∧ ⟪y, u⟫ = 0
    · refine ⟨u, ?_, fun _ _ => rfl⟩
      have hd := ((hg.hasDerivAt.mul (hasDerivAt_inv (norm_ne_zero_iff.2 h0))).comp_hasFDerivAt y
        (hasFDerivAt_norm_of_ne h0)).smul (hasFDerivAt_id y)
      rw [show fderiv ℝ (fun x => d.map (s, x)) y = _ from hd.fderiv]
      simp [hc.1, hc.2, d.profile_one]
    · obtain ⟨v, hv⟩ := exists_fderiv_radial h0 hg (d.profile_pos (norm_pos_iff.2 h0))
        fun h => hu ((d.norm_map _).trans (d.profile_eq_one_of_deriv_eq_zero h))
      exact ⟨v, hv, fun h1 h2 => absurd ⟨h2, h1⟩ hc⟩

end FlowData

end Lasagna.GlTwo

end
