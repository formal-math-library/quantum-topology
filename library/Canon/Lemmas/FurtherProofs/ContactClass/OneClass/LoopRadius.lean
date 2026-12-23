/-
The radius of a loop that runs out of a disc through a band and back.
-/
import Canon.Lemmas.Manifold.HalfLineShrink

/-!
# The radius of a loop

A loop through the middle of a band comes from the centre of a disc and returns to it.  At the time
`v` from its middle it has a radius in the disc that falls from `√5` to zero at time `1 / 2`, and
goes on falling after that.

## Main definitions

* `FurtherProofs.ContactClass.loopRadius v`: the radius.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- The radius of a loop at the time `v` from its middle. -/
def loopRadius (v : ℝ) : ℝ :=
  (1 - Real.smoothTransition (8 * v - 1)) * √(5 - v) -
    Real.smoothTransition (8 * v - 1) * SmoothReparam.shrink 1 (v - 1 / 2)

variable {v : ℝ}

theorem loopRadius_of_le (h : v ≤ 1 / 8) : loopRadius v = √(5 - v) := by
  rw [loopRadius, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem loopRadius_of_ge (h : 1 / 4 ≤ v) : loopRadius v = -SmoothReparam.shrink 1 (v - 1 / 2) := by
  rw [loopRadius, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem loopRadius_eq_sub (h : 1 / 4 ≤ v) (h' : v ≤ 3 / 4) : loopRadius v = 1 / 2 - v := by
  rw [loopRadius_of_ge h, SmoothReparam.shrink_of_le one_pos (by linarith)]
  ring

theorem contDiff_loopRadius : ContDiff ℝ ∞ loopRadius := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  have hs : ContDiff ℝ ∞ fun v : ℝ => SmoothReparam.shrink 1 (v - 1 / 2) :=
    (SmoothReparam.contDiff_shrink 1).comp (by fun_prop)
  have hχ : ContDiff ℝ ∞ fun v : ℝ => Real.smoothTransition (8 * v - 1) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  rcases lt_or_ge v 5 with h | h
  · exact ((contDiff_const.sub hχ).contDiffAt.mul ((contDiffAt_const.sub contDiffAt_id).sqrt
      (sub_pos.2 h).ne')).sub (hχ.mul hs).contDiffAt
  · exact hs.neg.contDiffAt.congr_of_eventuallyEq (eventually_of_mem
      (Ioi_mem_nhds (show (1 / 4 : ℝ) < v by linarith)) fun w hw => loopRadius_of_ge (le_of_lt hw))

/-- The radius falls. -/
theorem deriv_loopRadius_neg (h : 0 < v) : deriv loopRadius v < 0 := by
  rcases lt_or_ge v (1 / 2) with h1 | h1
  · have h8 : HasDerivAt (fun v : ℝ => 8 * v - 1) 8 v := by
      simpa using ((hasDerivAt_id v).const_mul 8).sub_const 1
    have hχ : HasDerivAt (Real.smoothTransition ∘ fun v => 8 * v - 1)
        (deriv Real.smoothTransition (8 * v - 1) * 8) v :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp v h8
    have h2 : loopRadius =ᶠ[𝓝 v] fun v => (1 - Real.smoothTransition (8 * v - 1)) * √(5 - v) -
        Real.smoothTransition (8 * v - 1) * (v - 1 / 2) := by
      filter_upwards [Iio_mem_nhds h1] with w hw
      rw [loopRadius, SmoothReparam.shrink_of_le one_pos (by linarith [mem_Iio.1 hw])]
    have h5 : (5 : ℝ) - v ≠ 0 := by linarith
    have h3 := ((hχ.const_sub 1).mul (((hasDerivAt_id v).const_sub 5).sqrt h5)).sub
      (hχ.mul ((hasDerivAt_id v).sub_const (1 / 2)))
    refine (h2.deriv_eq.trans (HasDerivAt.deriv h3)).trans_lt ?_
    simp only [Function.comp_apply, id]
    have h4 : 0 ≤ deriv Real.smoothTransition (8 * v - 1) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hs : 1 ≤ √(5 - v) := Real.one_le_sqrt.2 (by linarith)
    have ha : 0 < 1 / (2 * √(5 - v)) := by positivity
    have h6 := Real.smoothTransition.nonneg (8 * v - 1)
    have h7 := Real.smoothTransition.le_one (8 * v - 1)
    rw [neg_div]
    generalize 1 / (2 * √(5 - v)) = a at *
    generalize deriv Real.smoothTransition (8 * v - 1) = D at *
    generalize Real.smoothTransition (8 * v - 1) = χ at *
    have h9 : 0 ≤ D * (√(5 - v) + v - 1 / 2) := mul_nonneg h4 (by linarith)
    have h10 : 0 < (1 - χ) * a + χ := by nlinarith [mul_nonneg (sub_nonneg.2 h7) ha.le]
    linarith
  · have h2 : loopRadius =ᶠ[𝓝 v] fun v => -SmoothReparam.shrink 1 (v - 1 / 2) := by
      filter_upwards [Ioi_mem_nhds (show (1 / 4 : ℝ) < v by linarith)] with w hw
      exact loopRadius_of_ge (le_of_lt hw)
    rw [h2.deriv_eq, deriv.fun_neg, deriv_comp_sub_const, neg_lt_zero]
    exact SmoothReparam.deriv_shrink_pos one_pos _

theorem strictAntiOn_loopRadius : StrictAntiOn loopRadius (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) contDiff_loopRadius.continuous.continuousOn fun v hv =>
    deriv_loopRadius_neg (by simpa using hv)

theorem loopRadius_half : loopRadius (1 / 2) = 0 := by
  rw [loopRadius_eq_sub (by norm_num) (by norm_num), sub_self]

theorem loopRadius_pos (h : 0 ≤ v) (h' : v < 1 / 2) : 0 < loopRadius v :=
  loopRadius_half.symm.trans_lt (strictAntiOn_loopRadius h (by norm_num) h')

theorem loopRadius_nonneg (h : 0 ≤ v) (h' : v ≤ 1 / 2) : 0 ≤ loopRadius v :=
  loopRadius_half.ge.trans (strictAntiOn_loopRadius.antitoneOn h (by norm_num) h')

/-- The radius stays in the disc. -/
theorem sq_loopRadius_lt (h : 0 < v) : loopRadius v ^ 2 < 5 := by
  have h1 : loopRadius v < √5 := by
    simpa [loopRadius_of_le] using strictAntiOn_loopRadius self_mem_Ici h.le h
  have h2 : -1 < loopRadius v := by
    rcases lt_or_ge v (1 / 2) with h2 | h2
    · linarith [loopRadius_pos h.le h2]
    · rw [loopRadius_of_ge (by linarith), neg_lt_neg_iff]
      exact SmoothReparam.shrink_lt one_pos _
  have h3 : 1 ≤ √5 := Real.one_le_sqrt.2 (by norm_num)
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), mul_pos (sub_pos.2 h1)
    (show 0 < √5 + loopRadius v by linarith)]

/-- Each radius is taken. -/
theorem exists_loopRadius_eq {r : ℝ} (hr : 0 ≤ r) (h : r ^ 2 < 5) :
    ∃ v, 0 < v ∧ v ≤ 1 / 2 ∧ loopRadius v = r := by
  have h1 : 0 < min (1 / 8) (5 - r ^ 2) := lt_min (by norm_num) (by linarith)
  have h2 : min (1 / 8) (5 - r ^ 2) ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc' h2 contDiff_loopRadius.continuous.continuousOn
    (show r ∈ Icc _ _ from ⟨loopRadius_half.trans_le hr, by
      rw [loopRadius_of_le (min_le_left _ _)]
      exact Real.le_sqrt_of_sq_le (by linarith [min_le_right (1 / 8) (5 - r ^ 2)])⟩)
  exact ⟨v, h1.trans_le hv.1, hv.2, rfl⟩

end FurtherProofs.ContactClass
