/-
Changes of parameter of the circle that slide the points of an arc along the arc and fix the
rest of the circle.
-/
import Canon.Lemmas.Knot.Reparam
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sliding an arc of the circle along itself

For a smooth `2π`-periodic function `g` there is a smooth family `φ u` of changes of parameter of
the circle `ℝ / 2πℤ` (positive derivative, `φ u (t + 2π) = φ u t + 2π`) that starts at the
identity, fixes at every time the parameters where `g ≤ 0`, and at the time `1` moves every
parameter where `g > 0` forwards, by at most `1`
(`Knot.Link.exists_slide`).  Reparametrizing a knot by `φ u` gives an isotopy of the knot that
slides the points of the arcs `{g > 0}` along the knot and moves nothing else.
-/

open scoped Manifold ContDiff Topology

namespace Knot

namespace Link

/-- **Sliding the arcs where `g > 0`.**  For a smooth `2π`-periodic function `g` there is a
jointly smooth family `φ u` of maps of the line with positive derivative that commute with the
translation by `2π`, with `φ 0` the identity, such that `φ u` fixes every parameter where
`g ≤ 0`, and `φ 1` moves every parameter where `g > 0` forwards, by at most `1`. -/
theorem exists_slide {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∃ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => φ p.1 p.2) ∧
      (∀ u t, 0 < deriv (φ u) t) ∧ (∀ u t, φ u (t + 2 * Real.pi) = φ u t + 2 * Real.pi) ∧
      (∀ t, φ 0 t = t) ∧ (∀ u t, g t ≤ 0 → φ u t = t) ∧
      ∀ t, 0 < g t → t < φ 1 t ∧ φ 1 t ≤ t + 1 := by
  have hβ : ContDiff ℝ ∞ fun t => Real.smoothTransition (g t) :=
    Real.smoothTransition.contDiff.comp hg
  have hβper : Function.Periodic (fun t => Real.smoothTransition (g t)) (2 * Real.pi) :=
    fun t => by
      show Real.smoothTransition (g (t + 2 * Real.pi)) = Real.smoothTransition (g t)
      rw [hper t]
  have hdper : Function.Periodic (deriv fun t => Real.smoothTransition (g t)) (2 * Real.pi) := by
    intro x
    have e : (fun y => (fun t => Real.smoothTransition (g t)) (y + 2 * Real.pi)) =
        fun t => Real.smoothTransition (g t) := funext hβper
    rw [← deriv_comp_add_const, e]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hβ.continuous_deriv (by simp)).continuousOn (s := Set.Icc (0 : ℝ) (2 * Real.pi))
  have hM' : ∀ t, |deriv (fun t => Real.smoothTransition (g t)) t| ≤ M := by
    intro t
    have h := hM (t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi))
      ⟨Int.sub_floor_div_mul_nonneg t Real.two_pi_pos,
        (Int.sub_floor_div_mul_lt t Real.two_pi_pos).le⟩
    rwa [hdper.sub_int_mul_eq, Real.norm_eq_abs] at h
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  have hc : (0 : ℝ) < 1 / (M + 1) := by positivity
  have hc1 : 1 / (M + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hcM : 1 / (M + 1) * M < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
    linarith
  refine ⟨fun u t => t + Real.smoothTransition u * (1 / (M + 1) * Real.smoothTransition (g t)),
    ?_, fun u t => ?_, fun u t => ?_, fun t => ?_, fun u t ht => ?_, fun t ht => ?_⟩
  · exact contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_const.mul (hβ.comp contDiff_snd)))
  · have hd : HasDerivAt
        (fun t => t + Real.smoothTransition u * (1 / (M + 1) * Real.smoothTransition (g t)))
        (1 + Real.smoothTransition u *
          (1 / (M + 1) * deriv (fun t => Real.smoothTransition (g t)) t)) t :=
      (hasDerivAt_id t).add
        ((((hβ.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul _).const_mul _)
    rw [hd.deriv]
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have h2 : |1 / (M + 1) * deriv (fun t => Real.smoothTransition (g t)) t| ≤
        1 / (M + 1) * M := by
      rw [abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (hM' t) hc.le
    have h3 := (abs_le.1 h2).1
    have h4 : 0 ≤ 1 / (M + 1) * M := mul_nonneg hc.le hM0
    nlinarith [mul_le_mul_of_nonneg_left h3 h0, mul_nonneg h4 (sub_nonneg.2 h1)]
  · show t + 2 * Real.pi + Real.smoothTransition u *
        (1 / (M + 1) * Real.smoothTransition (g (t + 2 * Real.pi))) = _
    rw [hper t]
    ring
  · show t + Real.smoothTransition 0 * (1 / (M + 1) * Real.smoothTransition (g t)) = t
    rw [Real.smoothTransition.zero]
    ring
  · show t + Real.smoothTransition u * (1 / (M + 1) * Real.smoothTransition (g t)) = t
    rw [Real.smoothTransition.zero_of_nonpos ht]
    ring
  · show t < t + Real.smoothTransition 1 * (1 / (M + 1) * Real.smoothTransition (g t)) ∧
      t + Real.smoothTransition 1 * (1 / (M + 1) * Real.smoothTransition (g t)) ≤ t + 1
    rw [Real.smoothTransition.one, one_mul]
    have hp := Real.smoothTransition.pos_of_pos ht
    have hl := Real.smoothTransition.le_one (g t)
    constructor
    · have := mul_pos hc hp
      linarith
    · have := mul_le_mul hc1 hl hp.le zero_le_one
      linarith

end Link

end Knot
