/-
Harmonic functions on a punctured disc with a one-sided bound.
-/
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Order

/-!
# Harmonic functions with a one-sided bound near a puncture

The derivative `∂u/∂x - √-1 ∂u/∂y` of a harmonic function `u` is holomorphic.  If `-u` is at most a
multiple of `1 / |z|²` on a punctured disc, the derivative is meromorphic at the puncture.  If the
pole is at most simple, `u` is a multiple of `log |z|` up to a bounded function; otherwise `-u` is
at least a multiple of `1 / |z|` in some sector.

## Main results

* `FurtherNotions.HitchinFormula.meromorphicAt_complexPartial`
* `FurtherNotions.HitchinFormula.exists_log_or_exists_sector`
-/

open Complex Filter InnerProductSpace Metric Set Topology

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- The derivative of type `(1, 0)` of a real function: for the real part of a holomorphic function
it is the derivative of that function. -/
def complexPartial (u : ℂ → ℝ) (z : ℂ) : ℂ := fderiv ℝ u z 1 - I * fderiv ℝ u z I

/-- The derivative along a vector in terms of that of type `(1, 0)`. -/
theorem fderiv_apply_eq_re (u : ℂ → ℝ) (z v : ℂ) :
    fderiv ℝ u z v = (complexPartial u z * v).re := by
  have h : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  simp [complexPartial]
  ring

/-- The derivative of type `(1, 0)` of the real part of a holomorphic function. -/
theorem complexPartial_eq_deriv {u : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (h : (fun y => (f y).re) =ᶠ[𝓝 z] u) : complexPartial u z = deriv f z := by
  have h1 : HasFDerivAt (fun y => (f y).re)
      (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ)) z :=
    reCLM.hasFDerivAt.comp z (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [complexPartial, ← h.fderiv_eq, h1.fderiv]
  apply Complex.ext <;> simp

/-- A bound for the derivative of a harmonic function that is bounded below. -/
theorem norm_complexPartial_le {u : ℂ → ℝ} {a : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hu : HarmonicOnNhd u (ball a ρ)) (hM : ∀ z ∈ ball a ρ, -u z ≤ M) (ha : 0 < M + u a) :
    ‖complexPartial u a‖ ≤ 4 * (M + u a) / ρ := by
  obtain ⟨F, hF, hFu⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have hmem : ∀ z ∈ ball (0 : ℂ) ρ, a + z ∈ ball a ρ := fun z hz => by
    simpa [mem_ball_iff_norm] using hz
  set G : ℂ → ℂ := fun z => F a - F (a + z) with hG
  have hGd : DifferentiableOn ℂ G (ball 0 ρ) := fun z hz =>
    ((hF _ (hmem z hz)).differentiableAt.comp z (by fun_prop)).const_sub _
      |>.differentiableWithinAt
  have hGM : MapsTo G (ball 0 ρ) {z | z.re ≤ M + u a} := fun z hz => by
    have h1 := hFu (hmem z hz)
    have h2 := hFu (mem_ball_self hρ)
    have h3 := hM _ (hmem z hz)
    simp only at h1 h2
    simp only [hG, mem_ofPred_eq, sub_re, h1, h2]
    linarith
  have hG2 : ∀ z ∈ sphere (0 : ℂ) (ρ / 2), ‖G z‖ ≤ 2 * (M + u a) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    refine (borelCaratheodory_zero ha hGd hGM hρ (by simp [hz, hρ]) (by simp [hG])).trans_eq ?_
    rw [hz]
    field_simp
    ring
  have h := norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hρ)
    ((hGd.mono (closedBall_subset_ball (half_lt_self hρ))).diffContOnCl_ball Subset.rfl) hG2
  have hd : deriv G 0 = -deriv F a := by
    have h1 : HasDerivAt F (deriv F a) (a + 0) := by
      rw [add_zero]
      exact (hF a (mem_ball_self hρ)).differentiableAt.hasDerivAt
    exact ((h1.comp_const_add a 0).const_sub _).deriv
  rw [hd, norm_neg, ← complexPartial_eq_deriv (hF a (mem_ball_self hρ)).differentiableAt
    (eventuallyEq_of_mem (ball_mem_nhds a hρ) hFu)] at h
  refine h.trans_eq ?_
  field_simp
  ring

/-- The derivative of a function along a ray. -/
theorem hasDerivAt_ray {u : ℂ → ℝ} {e : ℂ} {t : ℝ} (h : DifferentiableAt ℝ u (t * e)) :
    HasDerivAt (fun s : ℝ => u (s * e)) (complexPartial u (t * e) * e).re t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * e) e t := by
    simpa using (hasDerivAt_id t).ofReal_comp.mul_const e
  rw [← fderiv_apply_eq_re]
  exact h.hasFDerivAt.comp_hasDerivAt t h1

/-- A function with nonnegative derivative on an open interval is monotone. -/
theorem monotoneOn_Ioo {a b : ℝ} {φ φ' : ℝ → ℝ} (h : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t)
    (h0 : ∀ t ∈ Ioo a b, 0 ≤ φ' t) : MonotoneOn φ (Ioo a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ') (convex_Ioo a b)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Ioo]
  exacts [fun t ht => (h t ht).hasDerivWithinAt, h0]

section Bound

variable {u : ℂ → ℝ} {R K : ℝ}

/-- The gradient of a harmonic function with `-u ≤ K / |z|²`. -/
theorem norm_complexPartial_le_of_bound (hK : 0 < K) (hu : HarmonicOnNhd u (ball 0 R \ {0}))
    (hb : ∀ z ∈ ball 0 R \ {0}, -u z ≤ K / ‖z‖ ^ 2) {z : ℂ} (hz : ‖z‖ < R / 2) (hz0 : z ≠ 0) :
    ‖complexPartial u z‖ ≤ 8 * (4 * K / ‖z‖ ^ 2 + u z) / ‖z‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hball : ∀ w ∈ ball z (‖z‖ / 2), ‖z‖ / 2 ≤ ‖w‖ ∧ w ∈ ball (0 : ℂ) R \ {0} := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    have h1 := norm_sub_norm_le z w
    have h2 := norm_sub_norm_le w z
    rw [norm_sub_rev] at h1
    refine ⟨by linarith, by rw [mem_ball_zero_iff]; linarith, fun h => ?_⟩
    rw [mem_singleton_iff.1 h, zero_sub, norm_neg] at hw
    linarith
  have h := norm_complexPartial_le (M := 4 * K / ‖z‖ ^ 2) (half_pos hn)
    (fun w hw => hu w (hball w hw).2) (fun w hw => ?_) ?_
  · refine h.trans_eq ?_
    field_simp
    ring
  · refine (hb w (hball w hw).2).trans ?_
    calc K / ‖w‖ ^ 2 ≤ K / (‖z‖ / 2) ^ 2 := by gcongr; exact (hball w hw).1
      _ = 4 * K / ‖z‖ ^ 2 := by field_simp; ring
  · have h1 := hb z (hball z (mem_ball_self (half_pos hn))).2
    have h2 : 0 < K / ‖z‖ ^ 2 := by positivity
    have h3 : 4 * K / ‖z‖ ^ 2 = 4 * (K / ‖z‖ ^ 2) := by ring
    linarith

/-- A harmonic function with `-u ≤ K / |z|²` has polynomial growth. -/
theorem exists_le_div_pow (hR : 0 < R) (hK : 0 < K) (hu : HarmonicOnNhd u (ball 0 R \ {0}))
    (hb : ∀ z ∈ ball 0 R \ {0}, -u z ≤ K / ‖z‖ ^ 2) :
    ∃ B : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R / 4 → u z ≤ B / ‖z‖ ^ 8 := by
  have hmem : ∀ z : ℂ, z ≠ 0 → ‖z‖ < R / 2 → z ∈ ball (0 : ℂ) R \ {0} := fun z h0 hz =>
    ⟨by rw [mem_ball_zero_iff]; linarith, h0⟩
  have hc : ContinuousOn u (sphere 0 (R / 4)) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    refine (hu z (hmem z ?_ (by linarith))).1.continuousAt.continuousWithinAt
    rintro rfl
    rw [norm_zero] at hz
    linarith
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) (R / 4)).bddAbove_image hc
  refine ⟨(R / 4) ^ 8 * M + 6 * K * (R / 4) ^ 6, fun z h0 hz => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  set e : ℂ := z / ‖z‖ with he
  have he1 : ‖e‖ = 1 := by simp [he, hn.ne']
  have hze : (‖z‖ : ℂ) * e = z := by
    rw [he, mul_div_assoc', mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hn.ne')]
  have hne : ∀ t : ℝ, 0 < t → ‖(t : ℂ) * e‖ = t := fun t ht => by simp [he1, abs_of_pos ht]
  have h1 : ∀ t ∈ Ioo 0 (R / 2), HasDerivAt (fun t : ℝ => t ^ 8 * u (t * e) + 6 * K * t ^ 6)
      (8 * t ^ 7 * u (t * e) + t ^ 8 * (complexPartial u (t * e) * e).re + 6 * K * (6 * t ^ 5))
      t := fun t ht => by
    have hm := hmem (t * e) (norm_pos_iff.1 (by rw [hne t ht.1]; exact ht.1))
      (by rw [hne t ht.1]; exact ht.2)
    have hd : DifferentiableAt ℝ u (t * e) := (hu _ hm).1.differentiableAt two_ne_zero
    simpa using ((hasDerivAt_pow 8 t).fun_mul (hasDerivAt_ray hd)).fun_add
      ((hasDerivAt_pow 6 t).const_mul (6 * K))
  have hmono := monotoneOn_Ioo h1 fun t ht => ?_
  · have h := hmono ⟨hn, by linarith⟩ ⟨by positivity, by linarith⟩ hz
    simp only [hze] at h
    have h2 : u ((R / 4 : ℝ) * e) ≤ M := hM ⟨_, by
      rw [mem_sphere_zero_iff_norm, hne _ (by positivity)], rfl⟩
    rw [le_div_iff₀ (by positivity), mul_comm]
    have h3 : 0 < 6 * K * ‖z‖ ^ 6 := by positivity
    have h4 : (R / 4) ^ 8 * u ((R / 4 : ℝ) * e) ≤ (R / 4) ^ 8 * M := by gcongr
    linarith
  · have ht0 := ht.1
    have h2 := norm_complexPartial_le_of_bound hK hu hb (z := t * e) (by rw [hne t ht0]; exact ht.2)
      (norm_pos_iff.1 (by rw [hne t ht0]; exact ht0))
    rw [hne t ht0] at h2
    have h3 : -(8 * (4 * K / t ^ 2 + u (t * e)) / t) ≤ (complexPartial u (t * e) * e).re := by
      refine (neg_le_neg ?_).trans (neg_le_of_abs_le (abs_re_le_norm _))
      rwa [norm_mul, he1, mul_one]
    have h4 : t ^ 8 * -(8 * (4 * K / t ^ 2 + u (t * e)) / t) =
        -(32 * K * t ^ 5 + 8 * t ^ 7 * u (t * e)) := by
      field_simp
      ring
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ t ^ 8)
    rw [h4] at h5
    have h6 : 0 < K * t ^ 5 := by positivity
    nlinarith

/-- The derivative of a harmonic function with `-u ≤ K / |z|²` has no essential singularity. -/
theorem meromorphicAt_complexPartial (hR : 0 < R) (hK : 0 < K)
    (hu : HarmonicOnNhd u (ball 0 R \ {0}))
    (hb : ∀ z ∈ ball 0 R \ {0}, -u z ≤ K / ‖z‖ ^ 2) : MeromorphicAt (complexPartial u) 0 := by
  obtain ⟨B, hB⟩ := exists_le_div_pow hR hK hu hb
  refine ⟨10, analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_⟩
  · have h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) R \ {0} :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hR)) self_mem_nhdsWithin
    filter_upwards [h] with z hz
    exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (z - 0) ^ 10) z).smul
      (HarmonicAt.differentiableAt_complex_partial (hu z hz))
  · have h0 : Tendsto (fun z : ℂ => 8 * (4 * K * ‖z‖ ^ 7 + B * ‖z‖)) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun z : ℂ => 8 * (4 * K * ‖z‖ ^ 7 + B * ‖z‖) := by fun_prop
      simpa using h.tendsto 0
    rw [ContinuousAt, sub_zero, zero_pow (by norm_num), zero_smul]
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [ball_mem_nhds (0 : ℂ) (by positivity : 0 < R / 4)] with z hz
    rw [mem_ball_zero_iff] at hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [sub_zero, norm_smul, norm_pow]
    calc ‖z‖ ^ 10 * ‖complexPartial u z‖
        ≤ ‖z‖ ^ 10 * (8 * (4 * K / ‖z‖ ^ 2 + B / ‖z‖ ^ 8) / ‖z‖) := by
          gcongr
          refine (norm_complexPartial_le_of_bound hK hu hb (by linarith) hz0).trans ?_
          gcongr
          exact hB z hz0 hz.le
      _ = 8 * (4 * K * ‖z‖ ^ 7 + B * ‖z‖) := by
          field_simp

end Bound

/-- If the derivative has at most a simple pole, the function is a multiple of the logarithm up to a
bounded function. -/
theorem exists_abs_sub_log_le_of_mul_eq {u : ℂ → ℝ} {R : ℝ} {g : ℂ → ℂ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball 0 R \ {0})) (hg : DifferentiableAt ℂ g 0)
    (h : ∀ᶠ z in 𝓝[≠] 0, complexPartial u z * z = g z) :
    ∃ a C : ℝ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), |u z - a * Real.log ‖z‖| ≤ C := by
  obtain ⟨B, hB⟩ := hg.isBigO_sub.bound
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((h.and hB).and (ball_mem_nhds (0 : ℂ) hR))
  set a := (g 0).re
  have hc : ContinuousOn (fun z => |u z - a * Real.log ‖z‖|) (sphere 0 (δ / 2)) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; positivity)
    have h1 := (hu z ⟨(hball z (by rw [mem_ball_zero_iff, hz]; linarith)).2, hz0⟩).1.continuousAt
    have h2 : ContinuousAt (fun z : ℂ => Real.log ‖z‖) z :=
      continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hz0)
    exact (h1.sub (h2.const_mul a)).abs.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) (δ / 2)).bddAbove_image hc
  refine ⟨a, M + |B| * δ, ?_⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) (half_pos hδ)))
    self_mem_nhdsWithin] with z hz
  have hzδ : ‖z‖ < δ / 2 := mem_ball_zero_iff.1 hz.1
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2
  set e : ℂ := z / ‖z‖ with he
  have he1 : ‖e‖ = 1 := by simp [he, hn.ne']
  have hze : (‖z‖ : ℂ) * e = z := by
    rw [he, mul_div_assoc', mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hn.ne')]
  have hne : ∀ t : ℝ, 0 < t → ‖(t : ℂ) * e‖ = t := fun t ht => by simp [he1, abs_of_pos ht]
  have h1 : ∀ t ∈ Icc ‖z‖ (δ / 2), HasDerivWithinAt (fun t : ℝ => u (t * e) - a * Real.log t)
      ((complexPartial u (t * e) * e).re - a * t⁻¹) (Icc ‖z‖ (δ / 2)) t := fun t ht => by
    have ht0 : 0 < t := hn.trans_le ht.1
    have hd : DifferentiableAt ℝ u (t * e) := (hu _ ⟨(hball _ (by
      rw [mem_ball_zero_iff, hne t ht0]; linarith [ht.2])).2, norm_pos_iff.1 (by
        rw [hne t ht0]; exact ht0)⟩).1.differentiableAt two_ne_zero
    exact ((hasDerivAt_ray hd).sub ((Real.hasDerivAt_log ht0.ne').const_mul a)).hasDerivWithinAt
  have h2 : ∀ t ∈ Icc ‖z‖ (δ / 2), ‖(complexPartial u (t * e) * e).re - a * t⁻¹‖ ≤ |B| :=
    fun t ht => by
    have ht0 : 0 < t := hn.trans_le ht.1
    have h3 := (hball (t * e) (by rw [mem_ball_zero_iff, hne t ht0]; linarith [ht.2])).1
    have h4 : (complexPartial u (t * e) * e).re = (g (t * e)).re * t⁻¹ := by
      rw [← h3.1 (norm_pos_iff.1 (by rw [hne t ht0]; exact ht0)), mul_left_comm, re_ofReal_mul]
      field_simp
    rw [h4, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ht0), ← sub_re,
      ← div_eq_mul_inv, div_le_iff₀ ht0]
    refine (abs_re_le_norm _).trans (h3.2.trans ?_)
    rw [sub_zero, hne t ht0]
    gcongr
    exact le_abs_self B
  have h3 := (convex_Icc ‖z‖ (δ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2
    (right_mem_Icc.2 hzδ.le) (left_mem_Icc.2 hzδ.le)
  rw [hze, Real.norm_eq_abs, Real.norm_eq_abs] at h3
  have h4 : |u ((δ / 2 : ℝ) * e) - a * Real.log (δ / 2)| ≤ M := hM ⟨(δ / 2 : ℝ) * e, by
    rw [mem_sphere_zero_iff_norm, hne _ (half_pos hδ)], by simp only [hne _ (half_pos hδ)]⟩
  have h5 : |‖z‖ - δ / 2| ≤ δ := by
    rw [abs_le]
    constructor <;> linarith
  have h6 := abs_sub_abs_le_abs_sub (u z - a * Real.log ‖z‖)
    (u ((δ / 2 : ℝ) * e) - a * Real.log (δ / 2))
  have h7 : |B| * |‖z‖ - δ / 2| ≤ |B| * δ := by gcongr
  linarith

/-- A point of a narrow sector lies near the axis of the sector. -/
theorem norm_div_norm_sub_lt {e z : ℂ} {σ : ℝ} (he : ‖e‖ = 1)
    (hz : |(z / e).im| < σ * (z / e).re) (hσ : 0 < σ) : ‖z / ‖z‖ - e‖ < 2 * σ := by
  have he0 : e ≠ 0 := norm_pos_iff.1 (by rw [he]; exact one_pos)
  set ζ := z / e with hζ
  have hzζ : z = ζ * e := by rw [hζ, div_mul_cancel₀ _ he0]
  have hre : 0 < ζ.re := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hz) hσ.le
  have hle : ζ.re ≤ ‖ζ‖ := re_le_norm ζ
  have hn : 0 < ‖ζ‖ := hre.trans_le hle
  have hnz : ‖z‖ = ‖ζ‖ := by rw [hzζ, norm_mul, he, mul_one]
  have h1 : z / ‖z‖ - e = (ζ - ‖ζ‖) * (e / ‖ζ‖) := by
    rw [hnz, hzζ]
    have : (‖ζ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hn.ne'
    field_simp
  have h2 : ‖ζ - ‖ζ‖‖ ≤ 2 * |ζ.im| := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have h3 := norm_le_abs_re_add_abs_im ζ
    rw [abs_of_pos hre] at h3
    rw [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  rw [h1, norm_mul, norm_div e, he, norm_real, norm_norm, ← div_eq_mul_one_div, div_lt_iff₀ hn]
  have h3 : σ * ζ.re ≤ σ * ‖ζ‖ := by gcongr
  linarith

/-- If the pole of the derivative is not simple, the function is at most a negative multiple of
`1 / |z|` in some sector. -/
theorem exists_sector {u : ℂ → ℝ} {R : ℝ} {g : ℂ → ℂ} {m : ℕ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball 0 R \ {0})) (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0)
    (h : ∀ᶠ z in 𝓝[≠] 0, complexPartial u z * z ^ (m + 2) = g z) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∃ σ > 0, ∃ κ > 0, ∀ᶠ z in 𝓝 (0 : ℂ),
      |(z / e).im| < σ * (z / e).re → u z ≤ -(κ / ‖z‖) := by
  have hc : 0 < ‖g 0‖ := norm_pos_iff.2 hg0
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (g 0 / ‖g 0‖) m.succ_pos
  have he1 : ‖e‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg e) m.succ_ne_zero, ← norm_pow, he]
    simp [hc.ne']
  have he0 : e ≠ 0 := norm_pos_iff.1 (by rw [he1]; exact one_pos)
  have hq : ContinuousAt (fun p : ℂ × ℂ => (g p.1 / p.2 ^ (m + 1)).re) (0, e) :=
    reCLM.continuous.continuousAt.comp ((hg.comp (x := ((0, e) : ℂ × ℂ)) continuousAt_fst).div
      (continuousAt_snd.pow _) (pow_ne_zero _ he0))
  have hq0 : ‖g 0‖ / 2 < (g 0 / e ^ (m + 1)).re := by
    rw [← Nat.succ_eq_add_one, he, div_div_cancel₀ hg0, ofReal_re]
    linarith
  obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.1 (hq.eventually (lt_mem_nhds hq0))
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hR1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) R ∧ z ∈ ball (0 : ℂ) 1 :=
    inter_mem (ball_mem_nhds 0 hR) (ball_mem_nhds 0 one_pos)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.1 ((h.and hs).and hR1)
  have hcu : ContinuousOn u (sphere 0 (δ / 2)) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact (hu z ⟨(hδb z (by rw [mem_ball_zero_iff, hz]; linarith)).2.1, norm_pos_iff.1 (by
      rw [hz]; positivity)⟩).1.continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) (δ / 2)).bddAbove_image hcu
  set κ := ‖g 0‖ / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨e, he1, ε / 2, half_pos hε, κ / 2, half_pos hκ0, ?_⟩
  have hN : 0 < |M + κ / (δ / 2)| + 1 := by positivity
  filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hδ),
    ball_mem_nhds (0 : ℂ) (div_pos (half_pos hκ0) hN)] with z hz hz' hsec
  rw [mem_ball_zero_iff] at hz hz'
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hsec
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set d : ℂ := z / ‖z‖ with hd
  have hd1 : ‖d‖ = 1 := by simp [hd, hn.ne']
  have hd0 : d ≠ 0 := norm_pos_iff.1 (by rw [hd1]; exact one_pos)
  have hdt : d ∈ t := hball (by
    rw [mem_ball_iff_norm]
    exact (norm_div_norm_sub_lt he1 hsec (half_pos hε)).trans_eq (by ring))
  have hzd : (‖z‖ : ℂ) * d = z := by
    rw [hd, mul_div_assoc', mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hn.ne')]
  have hne : ∀ t : ℝ, 0 < t → ‖(t : ℂ) * d‖ = t := fun t ht => by simp [hd1, abs_of_pos ht]
  have h1 : ∀ t ∈ Ioo 0 δ, HasDerivAt (fun t : ℝ => u (t * d) + κ * t⁻¹)
      ((complexPartial u (t * d) * d).re + κ * -(t ^ 2)⁻¹) t := fun t ht => by
    have hdu : DifferentiableAt ℝ u (t * d) := (hu _ ⟨(hδb _ (by
      rw [mem_ball_zero_iff, hne t ht.1]; exact ht.2)).2.1, norm_pos_iff.1 (by
        rw [hne t ht.1]; exact ht.1)⟩).1.differentiableAt two_ne_zero
    exact (hasDerivAt_ray hdu).fun_add ((hasDerivAt_inv ht.1.ne').const_mul κ)
  have hmono := monotoneOn_Ioo h1 fun t ht => ?_
  · have h2 := hmono ⟨hn, by linarith⟩ ⟨half_pos hδ, half_lt_self hδ⟩ hz.le
    simp only [hzd] at h2
    have h3 : u ((δ / 2 : ℝ) * d) ≤ M := hM ⟨_, by
      rw [mem_sphere_zero_iff_norm, hne _ (half_pos hδ)], rfl⟩
    have h4 : M + κ * (δ / 2)⁻¹ ≤ κ / 2 / ‖z‖ := by
      rw [lt_div_iff₀ hN] at hz'
      rw [le_div_iff₀ hn, ← div_eq_mul_inv]
      nlinarith [le_abs_self (M + κ / (δ / 2))]
    have h5 : κ * ‖z‖⁻¹ = κ / 2 / ‖z‖ + κ / 2 / ‖z‖ := by
      field_simp
      ring
    linarith
  · have ht0 := ht.1
    have htd := hδb (t * d) (by rw [mem_ball_zero_iff, hne t ht0]; exact ht.2)
    have ht1 : t < 1 := by simpa [hd1, abs_of_pos ht0] using htd.2.2
    have h2 := htd.1.1 (norm_pos_iff.1 (by rw [hne t ht0]; exact ht0))
    have h3 : κ < (g (t * d) / d ^ (m + 1)).re := hst (mk_mem_prod htd.1.2 hdt)
    have h4 : complexPartial u (t * d) * d =
        ((t ^ (m + 2) : ℝ) : ℂ)⁻¹ * (g (t * d) / d ^ (m + 1)) := by
      have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
      rw [← h2]
      push_cast
      field_simp
      ring
    rw [h4, ← ofReal_inv, re_ofReal_mul]
    have h5 : (t ^ 2)⁻¹ ≤ (t ^ (m + 2))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_of_le_one ht0.le ht1.le (by omega))
    have h6 : (t ^ 2)⁻¹ * κ ≤ (t ^ (m + 2))⁻¹ * (g (t * d) / d ^ (m + 1)).re := by gcongr
    linarith

/-- A harmonic function with `-u ≤ K / |z|²` near a puncture is a multiple of the logarithm up to a
bounded function, or at most a negative multiple of `1 / |z|` in some sector. -/
theorem exists_log_or_exists_sector {u : ℂ → ℝ} {R K : ℝ} (hR : 0 < R) (hK : 0 < K)
    (hu : HarmonicOnNhd u (ball 0 R \ {0})) (hb : ∀ z ∈ ball 0 R \ {0}, -u z ≤ K / ‖z‖ ^ 2) :
    (∃ a C : ℝ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), |u z - a * Real.log ‖z‖| ≤ C) ∨
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∃ σ > 0, ∃ κ > 0, ∀ᶠ z in 𝓝 (0 : ℂ),
      |(z / e).im| < σ * (z / e).re → u z ≤ -(κ / ‖z‖) := by
  have hm := meromorphicAt_complexPartial hR hK hu hb
  rcases eq_or_ne (meromorphicOrderAt (complexPartial u) 0) ⊤ with h | h
  · refine Or.inl (exists_abs_sub_log_le_of_mul_eq hR hu (differentiableAt_const (0 : ℂ)) ?_)
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 h] with z hz
    rw [hz, zero_mul]
  obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_ne_top_iff hm).1 h
  set n := (meromorphicOrderAt (complexPartial u) 0).untop₀
  have hz0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  rcases lt_or_ge n (-1) with hn | hn
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m + 2 : ℕ) := ⟨(-n - 2).toNat, by omega⟩
    refine Or.inr (exists_sector (m := m) hR hu hg.continuousAt hg0 ?_)
    filter_upwards [hfg, hz0] with z hz h0
    rw [hz, hm, sub_zero, zpow_neg, zpow_natCast, smul_eq_mul]
    field_simp
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m - 1 := ⟨(n + 1).toNat, by omega⟩
    refine Or.inl (exists_abs_sub_log_le_of_mul_eq hR hu (g := fun z => z ^ m * g z)
      ((differentiableAt_id.pow m).mul hg.differentiableAt) ?_)
    filter_upwards [hfg, hz0] with z hz h0
    rw [hz, hm, sub_zero, zpow_sub_one₀ h0, zpow_natCast, smul_eq_mul]
    field_simp

end FurtherNotions.HitchinFormula
