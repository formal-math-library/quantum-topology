/-
The curl shrunk to a point: a continuous family of smooth knots without vertical tangent lines
from the curl to the plane circle.
-/
import Canon.Lemmas.Knot.Curl
import Mathlib.Topology.Order.ProjIcc

/-!
# A continuous family of knots in which a kink disappears

The curl `t ↦ (cos t, sin 2t, sin t)` and the plane circle both carry the constant vertical field
as a framing, and as framed knots they are not isotopic.  In a family of smooth knots that is only
continuous, jointly in the parameter and the point of the circle, the kink of the curl can shrink
to a point, although no knot of the family has a vertical tangent line.  The family is
`(cos t, sin t · (1 + cos t - a) / ((1 - a) (1 + cos t) + a / 2), a sin t)`, with `a` going from `1`
to `0`.

## Main results

* `Knot.exists_continuous_family_curlCurve_unknotCurve`: smooth embedded closed curves without
  vertical tangent lines, depending continuously on a parameter, that join the curl to the plane
  circle.
-/

open Set Filter Function
open scoped ContDiff Topology Real

namespace Knot

/-- Smooth embedded closed curves in `ℝ³`, depending continuously on a parameter `u` jointly with
the point of the circle, join the curl to the plane circle, and the horizontal part of their
velocity vanishes nowhere. -/
theorem exists_continuous_family_curlCurve_unknotCurve :
    ∃ f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
      (∀ u, ContDiff ℝ ∞ (f u) ∧ Periodic (f u) (2 * π) ∧
        (∀ t, deriv (f u) t 0 ≠ 0 ∨ deriv (f u) t 1 ≠ 0) ∧
        ∀ s t, f u s = f u t → ∃ k : ℤ, s - t = k * (2 * π)) ∧
      f 0 = curlCurve ∧ f 1 = unknotCurve := by
  let h : ℝ → ℝ → ℝ := fun a t =>
    (1 + Real.cos t - a) / ((1 - a) * (1 + Real.cos t) + a / 2)
  let g : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun a t =>
    !₂[Real.cos t, Real.sin t * h a t, a * Real.sin t]
  have hcos : ∀ t, 0 ≤ 1 + Real.cos t := fun t => by linarith [Real.neg_one_le_cos t]
  have hpos : ∀ a ∈ Icc (0 : ℝ) 1, a ≠ 0 → ∀ t, 0 < (1 - a) * (1 + Real.cos t) + a / 2 :=
    fun a ha h0 t => add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ha.2]) (hcos t))
      (half_pos (lt_of_le_of_ne ha.1 h0.symm))
  have g0 : g 0 = unknotCurve := by
    funext t
    rcases eq_or_ne (1 + Real.cos t) 0 with h1 | h1
    · have hs : Real.sin t = 0 := by
        have := Real.sin_sq_add_cos_sq t
        rw [show Real.cos t = -1 by linarith] at this
        nlinarith
      simp [g, unknotCurve, hs]
    · simp [g, h, unknotCurve, h1]
  have g1 : g 1 = curlCurve := by
    funext t
    simp only [g, h, curlCurve, Real.sin_two_mul]
    congr 3
    all_goals ring_nf
  have hh : ∀ a ∈ Icc (0 : ℝ) (1 / 2), ∀ t, |h a t| ≤ 2 := by
    intro a ha t
    have hD : 0 ≤ (1 - a) * (1 + Real.cos t) + a / 2 := by
      nlinarith [hcos t, ha.1, ha.2]
    rw [abs_div, abs_of_nonneg hD]
    refine div_le_of_le_mul₀ hD zero_le_two (abs_le.2 ⟨?_, ?_⟩) <;>
      nlinarith [hcos t, ha.1, ha.2]
  have hgc : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2 * h p.1 p.2) (Icc 0 1 ×ˢ univ) := by
    rintro ⟨a, t⟩ ⟨ha, -⟩
    rcases eq_or_ne ((1 - a) * (1 + Real.cos t) + a / 2) 0 with h0 | h0
    · have ha0 : a = 0 := by
        by_contra h1
        exact (hpos a ha h1 t).ne' h0
      have hs : Real.sin t = 0 := by
        rw [ha0] at h0
        have := Real.sin_sq_add_cos_sq t
        rw [show Real.cos t = -1 by linarith] at this
        nlinarith
      have hlim : Tendsto (fun p : ℝ × ℝ => |Real.sin p.2| * 2) (𝓝[Icc 0 1 ×ˢ univ] (a, t))
          (𝓝 0) := by
        have h1 : Continuous fun p : ℝ × ℝ => |Real.sin p.2| * 2 := by fun_prop
        exact (h1.tendsto' (a, t) 0 (by simp [hs])).mono_left nhdsWithin_le_nhds
      have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝[Icc 0 1 ×ˢ univ] (a, t), p.1 ∈ Icc (0 : ℝ) (1 / 2) := by
        have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, t), p.1 < 1 / 2 :=
          continuous_fst.continuousAt.eventually_lt continuousAt_const (by simp [ha0])
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with p hp hp'
        exact ⟨hp'.1.1, hp.le⟩
      rw [ContinuousWithinAt, hs, zero_mul]
      refine squeeze_zero_norm' (hnear.mono fun p hp => ?_) hlim
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hh _ hp _) (abs_nonneg _)
    · refine ContinuousAt.continuousWithinAt ?_
      refine (Real.continuous_sin.comp continuous_snd).continuousAt.mul (ContinuousAt.div ?_ ?_ h0)
      all_goals fun_prop
  have hg : ∀ a ∈ Icc (0 : ℝ) 1, ContDiff ℝ ∞ (g a) ∧ Periodic (g a) (2 * π) ∧
      (∀ t, deriv (g a) t 0 ≠ 0 ∨ deriv (g a) t 1 ≠ 0) ∧
      ∀ s t, g a s = g a t → ∃ k : ℤ, s - t = k * (2 * π) := by
    intro a ha
    rcases eq_or_ne a 0 with rfl | h0
    · rw [g0]
      refine ⟨contDiff_unknotCurve, periodic_unknotCurve, fun t => ?_,
        fun s t => unknotCurve_injective⟩
      rw [(hasDerivAt_unknotCurve t).deriv]
      by_contra! h1
      have h2 : -Real.sin t = 0 := h1.1
      have h3 : Real.cos t = 0 := h1.2
      nlinarith [Real.sin_sq_add_cos_sq t]
    · have hs : ContDiff ℝ ∞ (h a) :=
        ContDiff.div (by fun_prop) (by fun_prop) fun t => (hpos a ha h0 t).ne'
      refine ⟨?_, fun t => ?_, fun t => ?_, fun s t hst => ?_⟩
      · rw [contDiff_euclidean]
        intro i
        fin_cases i
        · exact Real.contDiff_cos
        · exact Real.contDiff_sin.mul hs
        · exact contDiff_const.mul Real.contDiff_sin
      · simp [g, h]
      · have hd : HasDerivAt (g a) !₂[-Real.sin t,
            Real.cos t * h a t + Real.sin t * deriv (h a) t, a * Real.cos t] t := by
          rw [hasDerivAt_euclidean_iff]
          intro i
          fin_cases i
          · exact Real.hasDerivAt_cos t
          · exact (Real.hasDerivAt_sin t).mul (hs.differentiable (by simp) t).hasDerivAt
          · exact (Real.hasDerivAt_sin t).const_mul a
        rw [hd.deriv]
        by_contra! h1
        have h2 : -Real.sin t = 0 := h1.1
        have h3 : Real.cos t * h a t + Real.sin t * deriv (h a) t = 0 := h1.2
        rw [neg_eq_zero] at h2
        have h4 := Real.sin_sq_add_cos_sq t
        rw [h2, zero_mul, add_zero, mul_eq_zero, div_eq_zero_iff,
          or_iff_left (hpos a ha h0 t).ne'] at h3
        rcases h3 with h3 | h3
        · rw [h2, h3] at h4
          norm_num at h4
        · rw [h2, show Real.cos t = a - 1 by linarith] at h4
          rcases mul_eq_zero.1 (show a * (a - 2) = 0 by linarith) with h5 | h5
          · exact h0 h5
          · linarith [ha.2]
      · have h1 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp hst) 0
        have h2 : a * Real.sin s = a * Real.sin t := congrFun (congrArg WithLp.ofLp hst) 2
        exact exists_int_sub_eq_of_cos_eq_of_sin_eq h1 (mul_left_cancel₀ h0 h2)
  let c : ℝ → ℝ := fun u => projIcc (0 : ℝ) 1 zero_le_one (1 - u)
  have hc : ∀ u, c u ∈ Icc (0 : ℝ) 1 := fun u => (projIcc (0 : ℝ) 1 zero_le_one (1 - u)).2
  have hcc : Continuous c :=
    continuous_subtype_val.comp (continuous_projIcc.comp (continuous_const.sub continuous_id))
  refine ⟨fun u => g (c u), ?_, fun u => hg _ (hc u), ?_, ?_⟩
  · have h2 := hgc.comp_continuous ((hcc.comp continuous_fst).prodMk continuous_snd)
      fun p => ⟨hc _, mem_univ _⟩
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos.comp continuous_snd
    · exact h2
    · exact (hcc.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
  · simpa [c] using g1
  · simpa [c] using g0

end Knot
