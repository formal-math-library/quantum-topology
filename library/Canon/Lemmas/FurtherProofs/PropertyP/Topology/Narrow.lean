/-
Maps of the circle to itself that turn once near one and are constant elsewhere.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Narrow maps of the circle

For `1 ≤ c` the map `narrow c` of the circle to itself turns once near `1` and is `-1` at all points
with `1 ≤ c * (1 - re z)`.  It moves each point by an angle that is a smooth function of the plane,
and no point but `1` passes through `1` when this angle grows from zero.

## Main definitions and results

* `FurtherProofs.PropertyP.narrowAngle`, `FurtherProofs.PropertyP.narrow`
* `FurtherProofs.PropertyP.eq_one_of_exp_narrowAngle`
* `FurtherProofs.PropertyP.exists_narrow_speed`
-/

noncomputable section

open Complex Filter Topology
open scoped ContDiff

namespace FurtherProofs.PropertyP

/-- The angle by which `narrow c` moves the point `z`. -/
def narrowAngle (c : ℝ) (z : ℂ) : ℝ :=
  -(Real.smoothTransition (2 * c * z.im ^ 2 - 2 * z.re - 1) * arg (-z))

/-- The map of the circle to itself that turns once near `1` and is `-1` elsewhere. -/
def narrow (c : ℝ) (z : ℂ) : ℂ := exp (narrowAngle c z * I) * z

variable {c t : ℝ} {z : ℂ}

/-- Next to the positive real axis no point moves. -/
theorem narrowAngle_eventuallyEq (h : 0 ≤ z.re) (h' : z.im = 0) : narrowAngle c =ᶠ[𝓝 z] 0 := by
  have h1 : ContinuousAt (fun z : ℂ => 2 * c * z.im ^ 2 - 2 * z.re - 1) z := by fun_prop
  filter_upwards [h1.eventually_lt_const (show 2 * c * z.im ^ 2 - 2 * z.re - 1 < 0 by
    rw [h']; linarith)] with w hw
  rw [narrowAngle, Real.smoothTransition.zero_of_nonpos hw.le, zero_mul, neg_zero, Pi.zero_apply]

/-- The angle is a smooth function of the plane. -/
theorem contDiff_narrowAngle : ContDiff ℝ ∞ (narrowAngle c) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases h : -z ∈ slitPlane
  · have h1 : ContDiffAt ℝ ∞ (fun w => (log (-w)).im) z := imCLM.contDiff.contDiffAt.comp z
      (((contDiffAt_log h).restrict_scalars ℝ).comp z contDiffAt_id.neg)
    simp only [log_im] at h1
    have h2 : ContDiff ℝ ∞ fun w : ℂ => 2 * c * w.im ^ 2 - 2 * w.re - 1 :=
      ((contDiff_const.mul (imCLM.contDiff.pow 2)).sub
        (contDiff_const.mul reCLM.contDiff)).sub contDiff_const
    exact ((Real.smoothTransition.contDiffAt.comp z h2.contDiffAt).mul h1).neg
  · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
    exact contDiffAt_const.congr_of_eventuallyEq
      (narrowAngle_eventuallyEq (by simpa using h.1) (by simpa using h.2))

/-- The map is smooth. -/
theorem contDiff_narrow : ContDiff ℝ ∞ (narrow c) :=
  (((ofRealCLM.contDiff.comp contDiff_narrowAngle).mul contDiff_const).cexp).mul contDiff_id

/-- The map keeps the distance from the origin. -/
theorem norm_narrow : ‖narrow c z‖ = ‖z‖ := by
  rw [narrow, norm_mul, norm_exp_ofReal_mul_I, one_mul]

/-- A point of the circle in terms of its angle from `-1`. -/
private theorem eq_neg_exp (hz : ‖z‖ = 1) : z = -exp (arg (-z) * I) := by
  have h := norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg, hz, ofReal_one, one_mul] at h
  rw [h, neg_neg]

/-- The points on the way. -/
private theorem exp_mul_eq (hz : ‖z‖ = 1) : exp (t * narrowAngle c z * I) * z =
    -exp (((1 - t * Real.smoothTransition (2 * c * z.im ^ 2 - 2 * z.re - 1)) * arg (-z) : ℝ) *
      I) := by
  nth_rw 2 [eq_neg_exp hz]
  rw [mul_neg, ← exp_add, narrowAngle]
  push_cast
  ring_nf

/-- While the points move, only `1` is at `1`. -/
theorem eq_one_of_exp_narrowAngle (hz : ‖z‖ = 1) (ht : t ∈ Set.Icc 0 1)
    (h : exp (t * narrowAngle c z * I) * z = 1) : z = 1 := by
  rw [exp_mul_eq hz, neg_eq_iff_eq_neg] at h
  set s := Real.smoothTransition (2 * c * z.im ^ 2 - 2 * z.re - 1)
  have hs : s ∈ Set.Icc 0 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h1 : t * s ∈ Set.Icc 0 1 := ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
  set u := arg (-z)
  have hu : |u| ≤ Real.pi := abs_arg_le_pi _
  have h2 : |(1 - t * s) * u| ≤ |u| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h1.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [h1.1])
  have h3 : |(1 - t * s) * u| = Real.pi := by
    refine Real.injOn_cos ⟨abs_nonneg _, h2.trans hu⟩ ⟨Real.pi_pos.le, le_rfl⟩ ?_
    rw [Real.cos_abs, Real.cos_pi, ← exp_ofReal_mul_I_re, h, neg_re, one_re]
  have h4 : u = Real.pi := by
    rcases (abs_eq Real.pi_pos.le).1 (le_antisymm hu (h3 ▸ h2)) with h5 | h5
    · exact h5
    · exact absurd h5 (neg_pi_lt_arg _).ne'
  rw [eq_neg_exp hz]
  change -exp (u * I) = 1
  rw [h4, exp_pi_mul_I, neg_neg]

/-- Far from `1` the value is `-1`. -/
theorem narrow_eq_neg_one (hz : ‖z‖ = 1) (h : 1 ≤ c * (1 - z.re)) : narrow c z = -1 := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  have h2 : 1 ≤ 2 * c * z.im ^ 2 - 2 * z.re - 1 := by
    have h3 : 0 ≤ 1 + z.re := by linarith [neg_le_of_abs_le ((abs_re_le_norm z).trans_eq hz)]
    rw [show z.im ^ 2 = (1 + z.re) * (1 - z.re) by linear_combination h1]
    linarith [mul_le_mul_of_nonneg_left h h3]
  have h3 := exp_mul_eq (c := c) (t := 1) hz
  rw [Real.smoothTransition.one_of_one_le h2] at h3
  simpa [narrow] using h3

/-- **The speed of the map.** -/
theorem exists_narrow_speed (hc : 1 ≤ c) (hz : ‖z‖ = 1) :
    ∃ k : ℝ, fderiv ℝ (narrowAngle c) z (I * z) = k - 1 ∧ (narrow c z = -1 → k = 0) ∧
      (narrow c z ≠ -1 → 0 < k) := by
  by_cases h1 : z = 1
  · have h2 : narrowAngle c =ᶠ[𝓝 z] fun _ => 0 :=
      narrowAngle_eventuallyEq (by simp [h1]) (by simp [h1])
    have h3 : narrow c z = 1 := by rw [narrow, h2.self_of_nhds, h1]; simp
    refine ⟨1, by rw [h2.fderiv_eq]; simp, fun h4 => ?_, fun _ => one_pos⟩
    norm_num [h3] at h4
  have hz' := eq_neg_exp hz
  have hn := exp_mul_eq (c := c) (t := 1) hz
  set u := arg (-z)
  have hu : |u| < Real.pi := by
    refine (abs_arg_le_pi _).lt_of_ne fun h2 => h1 ?_
    have h3 : u = Real.pi := ((abs_eq Real.pi_pos.le).1 h2).resolve_right (neg_pi_lt_arg _).ne'
    rw [hz', h3, exp_pi_mul_I, neg_neg]
  set G : ℝ → ℝ := fun s => 2 * c * Real.sin s ^ 2 + 2 * Real.cos s - 1
  have hG : 2 * c * z.im ^ 2 - 2 * z.re - 1 = G u := by
    rw [hz', neg_im, neg_re, exp_ofReal_mul_I_im, exp_ofReal_mul_I_re]
    ring
  rw [hG] at hn
  -- the angle along the circle
  have hl : HasDerivAt (fun s : ℝ => narrowAngle c (-exp (s * I)))
      (fderiv ℝ (narrowAngle c) z (I * z)) u := by
    have h2 : HasDerivAt (fun s : ℝ => -exp (s * I)) (I * z) u := by
      rw [hz']
      simpa [mul_comm] using (((hasDerivAt_id u).ofReal_comp.mul_const I).cexp).fun_neg
    have h3 : HasFDerivAt (narrowAngle c) (fderiv ℝ (narrowAngle c) z) (-exp (u * I)) := by
      rw [← hz']
      exact (contDiff_narrowAngle.differentiable (by simp) z).hasFDerivAt
    exact h3.comp_hasDerivAt u h2
  have hr : HasDerivAt (fun s : ℝ => narrowAngle c (-exp (s * I)))
      (-(deriv Real.smoothTransition (G u) * (2 * Real.sin u * (2 * c * Real.cos u - 1)) * u +
        Real.smoothTransition (G u) * 1)) u := by
    have h2 : HasDerivAt G (2 * Real.sin u * (2 * c * Real.cos u - 1)) u := by
      have h3 := ((((Real.hasDerivAt_sin u).pow 2).const_mul (2 * c)).add
        ((Real.hasDerivAt_cos u).const_mul 2)).sub_const 1
      refine h3.congr_deriv ?_
      simp
      ring
    have h3 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (G u)) (G u) :=
      (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero (G u)).hasDerivAt
    refine (((h3.comp u h2).mul (hasDerivAt_id u)).neg).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const hu] with s hs
    have h4 : arg (exp (s * I)) = s := by
      rw [exp_mul_I, arg_cos_add_sin_mul_I ⟨(abs_lt.1 hs).1, (abs_lt.1 hs).2.le⟩]
    rw [narrowAngle, neg_neg, h4, neg_im, neg_re, exp_ofReal_mul_I_im, exp_ofReal_mul_I_re,
      show 2 * c * (-Real.sin s) ^ 2 - 2 * -Real.cos s - 1 = G s by simp only [G]; ring]
    rfl
  have hiff : narrow c z = -1 ↔ 1 ≤ G u := by
    have h2 : narrow c z = -exp (((1 - Real.smoothTransition (G u)) * u : ℝ) * I) := by
      simpa [narrow] using hn
    rw [h2, neg_inj]
    refine ⟨fun h3 => ?_, fun h3 => by simp [Real.smoothTransition.one_of_one_le h3]⟩
    have h4 : |(1 - Real.smoothTransition (G u)) * u| ≤ |u| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [Real.smoothTransition.nonneg (G u)])
    have h5 := abs_lt.1 (h4.trans_lt hu)
    have h6 : (1 - Real.smoothTransition (G u)) * u = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1
        (by rw [← exp_ofReal_mul_I_re, h3, one_re])
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exact Real.smoothTransition.eq_one_iff_one_le.1 (sub_eq_zero.1 h7).symm
    · simp only [G, h7, Real.sin_zero, Real.cos_zero]
      norm_num
  refine ⟨1 - Real.smoothTransition (G u) -
    deriv Real.smoothTransition (G u) * (2 * Real.sin u * (2 * c * Real.cos u - 1)) * u, ?_, ?_, ?_⟩
  · rw [hl.unique hr]
    ring
  · intro h2
    have h3 := Real.smoothTransition.one_of_one_le (hiff.1 h2)
    have h4 : IsLocalMax Real.smoothTransition (G u) :=
      Eventually.of_forall fun s => (Real.smoothTransition.le_one s).trans h3.ge
    rw [h3, IsLocalMax.deriv_eq_zero h4]
    ring
  · intro h2
    have h3 : G u < 1 := not_le.1 fun h3 => h2 (hiff.2 h3)
    have h4 := Real.smoothTransition.lt_one_of_lt_one h3
    have h5 : 0 ≤ deriv Real.smoothTransition (G u) := Real.smoothTransition.monotone.deriv_nonneg
    have h6 : 0 ≤ u * Real.sin u := by
      obtain ⟨h7, h8⟩ := abs_lt.1 hu
      rcases le_total 0 u with h9 | h9
      · exact mul_nonneg h9 (Real.sin_nonneg_of_nonneg_of_le_pi h9 h8.le)
      · exact mul_nonneg_of_nonpos_of_nonpos h9 (Real.sin_nonpos_of_nonpos_of_neg_pi_le h9 h7.le)
    have h7 : c * (1 + Real.cos u) < 1 := by
      by_contra! h8
      have h9 := mul_le_mul_of_nonneg_left h8 (sub_nonneg.2 (Real.cos_le_one u))
      simp only [G, Real.sin_sq] at h3
      linarith
    have h8 : 0 ≤ deriv Real.smoothTransition (G u) * (u * Real.sin u) *
        (1 - 2 * c * Real.cos u) := mul_nonneg (mul_nonneg h5 h6) (by linarith)
    linarith

end FurtherProofs.PropertyP

end
