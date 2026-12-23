/-
The staircase that the collapse makes of a turn.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Resolve

/-!
# The staircase of a window

A turn `x` plus the collapse of its point of the circle is a smooth staircase: it rises by one in
each window about a whole number and is whole outside.  A resolution of two maps with given turns
turns by the sum of their staircases and a half.

## Main definitions

* `FloerLinks.GrigsbyNi.stair`

## Main results

* `FloerLinks.GrigsbyNi.stair_eq_window`, `FloerLinks.GrigsbyNi.deriv_stair_nonneg`
* `FloerLinks.GrigsbyNi.deriv_stair_pos`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Canon.Sutured Manifold3.DoubleSum

/-- A turn after the collapse into the window of half width `w`. -/
def stair (w x : ℝ) : ℝ := x + collapse w (Circle.exp (2 * π * x) : ℂ)

/-- The staircase is smooth. -/
theorem contDiff_stair (w : ℝ) : ContDiff ℝ ∞ (stair w) := by
  have h : ContDiff ℝ ∞ fun x : ℝ => (Circle.exp (2 * π * x) : ℂ) := by
    simp only [Circle.coe_exp]
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul contDiff_const)
  exact contDiff_id.add ((contDiff_collapse w).comp h)

/-- The collapsed point has the staircase as turn. -/
theorem exp_stair (w x : ℝ) : (Circle.exp (2 * π * stair w x) : ℂ) =
    Circle.exp (2 * π * x) * Circle.exp (2 * π * collapse w (Circle.exp (2 * π * x) : ℂ)) := by
  rw [stair, mul_add, Circle.exp_add, Circle.coe_mul]

/-- The staircase, of a map with turn `x` at a point, is the turn of the collapsed map. -/
theorem collapsed_eq_exp_stair {N : Type} {w x : ℝ} {φ : N → ℂ} {p : N}
    (h : φ p = (Circle.exp (2 * π * x) : ℂ)) :
    collapsed w φ p = (Circle.exp (2 * π * stair w x) : ℂ) := by
  rw [exp_stair, ← h]; rfl

/-- Near a whole number the staircase is the step of the window. -/
theorem stair_eq_window {w x : ℝ} {m : ℤ} (hw : IsWindow w) (hx : |x - m| ≤ 1 / 6) :
    stair w x = m + windowStep w (x - m) := by
  have he : Circle.exp (2 * π * x) = Circle.exp (2 * π * (x - m)) :=
    exp_two_pi_eq_iff.2 ⟨m, by ring⟩
  have hb : |2 * π * (x - m)| ≤ π / 3 := by
    rw [abs_mul, abs_of_pos two_pi_pos]
    nlinarith [pi_pos]
  have hre : 1 / 4 ≤ (Circle.exp (2 * π * (x - m)) : ℂ).re := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← cos_abs]
    have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hb
    rw [cos_pi_div_three] at h
    linarith
  rw [stair, he, hw.collapse_eq (Circle.norm_coe _) hre, nearTurn_eq hre,
    signedTurn_exp (hx.trans_lt (by norm_num))]
  ring

/-- Outside the windows the staircase is whole. -/
theorem exists_int_stair {w x : ℝ} (hw : IsWindow w) (hx : ∀ m : ℤ, w ≤ |x - m|) :
    ∃ j : ℤ, stair w x = j := by
  have h1 : collapsed w (fun t : ℝ => (Circle.exp (2 * π * t) : ℂ)) x = 1 := by
    refine collapsed_eq_one hw (Circle.norm_coe _) fun ⟨h78, hlt⟩ => ?_
    rw [nearTurn_eq (by linarith)] at hlt
    obtain ⟨j, hj⟩ := exp_two_pi_eq_iff.1 (Subtype.ext (exp_signedTurn
      (Circle.norm_coe (Circle.exp (2 * π * x))) (by linarith)))
    have := hx (-j)
    rw [Int.cast_neg, sub_neg_eq_add, ← hj] at this
    exact this.not_gt hlt
  rw [collapsed_eq_exp_stair (φ := fun t : ℝ => (Circle.exp (2 * π * t) : ℂ)) rfl,
    Circle.coe_eq_one, ← Circle.exp_zero, ← mul_zero (2 * π)] at h1
  obtain ⟨j, hj⟩ := exp_two_pi_eq_iff.1 h1
  exact ⟨j, by rw [hj, zero_add]⟩

/-- The derivative of the staircase is that of the step in a window and none outside. -/
theorem deriv_stair_eq {w x : ℝ} (hw : IsWindow w) :
    (∃ m : ℤ, |x - m| < 1 / 6 ∧ deriv (stair w) x = deriv (windowStep w) (x - m)) ∨
      deriv (stair w) x = 0 := by
  by_cases h : ∃ m : ℤ, |x - m| < 1 / 6
  · obtain ⟨m, hm⟩ := h
    refine Or.inl ⟨m, hm, ?_⟩
    have hev : stair w =ᶠ[𝓝 x] fun y => windowStep w (y - m) + m := by
      filter_upwards [(isOpen_lt ((continuous_sub_right (m : ℝ)).abs)
        continuous_const).mem_nhds (show |x - m| < 1 / 6 from hm)] with y hy
      rw [stair_eq_window hw (le_of_lt hy), add_comm]
    rw [hev.deriv_eq, deriv_add_const, deriv_comp_sub_const]
  push Not at h
  refine Or.inr ?_
  -- away from the windows the staircase is whole, hence constant
  obtain ⟨j, hj⟩ := exists_int_stair hw fun m => le_trans (hw.2.trans (by norm_num)) (h m)
  have hev : stair w =ᶠ[𝓝 x] fun _ => (j : ℝ) := by
    have h1 : ∀ᶠ y in 𝓝 x, |y - x| < 1 / 20 :=
      (isOpen_lt ((continuous_sub_right x).abs) continuous_const).mem_nhds
        (show |x - x| < 1 / 20 by norm_num)
    have h2 : ∀ᶠ y in 𝓝 x, |stair w y - j| < 1 / 2 := by
      refine (isOpen_lt ((contDiff_stair w).continuous.sub continuous_const).abs
        continuous_const).mem_nhds ?_
      show |stair w x - j| < 1 / 2
      rw [hj, sub_self, abs_zero]
      norm_num
    filter_upwards [h1, h2] with y hy hy'
    obtain ⟨i, hi⟩ := exists_int_stair hw (x := y) fun m => by
      have h3 := abs_sub_abs_le_abs_sub (x - (m : ℝ)) (y - m)
      have h4 : |x - (m : ℝ) - (y - m)| < 1 / 20 := by
        rw [show x - (m : ℝ) - (y - m) = -(y - x) by ring, abs_neg]; exact hy
      linarith [h m, hw.2]
    rw [hi] at hy' ⊢
    have hlt : |i - j| < 1 := by exact_mod_cast lt_trans hy' (by norm_num : (1 : ℝ) / 2 < 1)
    rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 hlt)]
  rw [hev.deriv_eq, deriv_const]

/-- The staircase does not fall. -/
theorem deriv_stair_nonneg {w : ℝ} (hw : IsWindow w) (x : ℝ) : 0 ≤ deriv (stair w) x := by
  rcases deriv_stair_eq (x := x) hw with ⟨m, -, h⟩ | h <;> rw [h]
  rw [(hasDerivAt_windowStep w _).deriv]
  exact div_nonneg (smoothTransition.monotone.deriv_nonneg) (by linarith [hw.1])

/-- Inside a window the staircase rises. -/
theorem deriv_stair_pos {w x : ℝ} {m : ℤ} (hw : IsWindow w) (hx : |x - m| < w) :
    0 < deriv (stair w) x := by
  have hev : stair w =ᶠ[𝓝 x] fun y => windowStep w (y - m) + m := by
    filter_upwards [(isOpen_lt ((continuous_sub_right (m : ℝ)).abs)
      continuous_const).mem_nhds (show |x - m| < w from hx)] with y hy
    rw [stair_eq_window hw (le_of_lt (lt_of_lt_of_le hy (hw.2.trans (by norm_num)))), add_comm]
  rw [hev.deriv_eq, deriv_add_const, deriv_comp_sub_const, (hasDerivAt_windowStep w _).deriv]
  exact deriv_windowStep_pos hx

/-- Where the staircase is not whole the turn is inside a window. -/
theorem exists_window_of_ne_int {w x : ℝ} (hw : IsWindow w) (hx : ∀ j : ℤ, stair w x ≠ j) :
    ∃ m : ℤ, |x - m| < w := by
  by_contra! h
  obtain ⟨j, hj⟩ := exists_int_stair hw h
  exact hx j hj

end GrigsbyNi

end FloerLinks

end
