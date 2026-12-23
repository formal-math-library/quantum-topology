import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The cylinder as a quotient of the plane

The map `z ↦ exp (2πiz)` identifies the quotient of the complex plane by the integers with the plane
without the origin.  Branches of the logarithm are its local inverses.

## Main definitions

* `FurtherTheory.SuperCylinder.wind`: the map.
* `FurtherTheory.SuperCylinder.branch a`: its inverse with values in the strip of width one around
  `a`.
* `FurtherTheory.SuperCylinder.height`: the imaginary part of `z` as a function on the cylinder.
-/

open Complex Set Filter
open scoped Real ContDiff Topology

noncomputable section

namespace FurtherTheory.SuperCylinder

/-- The map of the plane to the cylinder `ℤ\ℂ`, which is the complex plane without the origin. -/
def wind (z : ℂ) : ℂ := exp (2 * π * I * z)

theorem wind_ne_zero (z : ℂ) : wind z ≠ 0 := exp_ne_zero _

theorem wind_add (z z' : ℂ) : wind (z + z') = wind z * wind z' := by
  rw [wind, mul_add, exp_add]
  rfl

theorem wind_neg_mul (z : ℂ) : wind (-z) * wind z = 1 := by
  rw [← wind_add, neg_add_cancel, wind, mul_zero, exp_zero]

theorem norm_wind (z : ℂ) : ‖wind z‖ = Real.exp (-(2 * π * z.im)) := by
  rw [wind, norm_exp]
  congr 1
  simp

theorem wind_eq_iff {z z' : ℂ} : wind z = wind z' ↔ ∃ n : ℤ, z = z' + n := by
  rw [wind, wind, exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  have h : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  rw [show 2 * π * I * z' + n * (2 * π * I) = 2 * π * I * (z' + n) by ring, mul_right_inj' h]

/-- The inverse of `wind` with values in the strip of width one around the real number `a`. -/
def branch (a : ℝ) (w : ℂ) : ℂ := a + log (w * wind (-a)) / (2 * π * I)

theorem wind_div (x : ℂ) : wind (x / (2 * π * I)) = exp x := by
  rw [wind, mul_div_cancel₀ _ two_pi_I_ne_zero]

theorem wind_branch (a : ℝ) {w : ℂ} (hw : w ≠ 0) : wind (branch a w) = w := by
  rw [branch, wind_add, wind_div, exp_log (mul_ne_zero hw (wind_ne_zero _)), mul_left_comm,
    mul_comm (wind a), wind_neg_mul, mul_one]

theorem re_div_two_pi_I (x : ℂ) : (x / (2 * π * I)).re = x.im / (2 * π) := by
  have h : x / (2 * π * I) = -(I * x) / (2 * π : ℝ) := by
    push_cast
    field_simp
    rw [I_sq]
    ring
  rw [h, div_ofReal_re]
  simp

theorem wind_mul_wind_neg (z : ℂ) (a : ℝ) : wind z * wind (-a) = exp (2 * π * I * (z - a)) := by
  rw [← wind_add, ← sub_eq_add_neg]
  rfl

theorem abs_im_lt {a : ℝ} {z : ℂ} (hz : |z.re - a| < 1 / 2) : |(2 * π * I * (z - a)).im| < π := by
  have h : (2 * π * I * (z - a)).im = 2 * π * (z.re - a) := by simp
  rw [h, abs_mul, abs_of_pos Real.two_pi_pos]
  calc 2 * π * |z.re - a| < 2 * π * (1 / 2) := by gcongr
    _ = π := by ring

theorem branch_wind {a : ℝ} {z : ℂ} (hz : |z.re - a| < 1 / 2) : branch a (wind z) = z := by
  have h := abs_lt.1 (abs_im_lt hz)
  rw [branch, wind_mul_wind_neg, log_exp h.1 h.2.le, mul_div_cancel_left₀ _ two_pi_I_ne_zero,
    add_sub_cancel]

theorem wind_mem_slitPlane {a : ℝ} {z : ℂ} (hz : |z.re - a| < 1 / 2) :
    wind z * wind (-a) ∈ slitPlane := by
  have h := abs_lt.1 (abs_im_lt hz)
  rw [wind_mul_wind_neg, mem_slitPlane_iff_arg]
  refine ⟨fun h' => h.2.ne ?_, exp_ne_zero _⟩
  rw [← log_im, log_exp h.1 h.2.le] at h'
  exact h'

theorem abs_re_branch {a : ℝ} {w : ℂ} (hw : w * wind (-a) ∈ slitPlane) :
    |(branch a w).re - a| < 1 / 2 := by
  have h : (branch a w).re - a = arg (w * wind (-a)) / (2 * π) := by
    rw [branch, add_re, ofReal_re, re_div_two_pi_I, log_im, add_sub_cancel_left]
  rw [h, abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
  calc |arg (w * wind (-a))| < π := abs_lt.2 ⟨neg_pi_lt_arg _,
        (arg_le_pi _).lt_of_ne (slitPlane_arg_ne_pi hw)⟩
    _ = 1 / 2 * (2 * π) := by ring

theorem contDiffAt_branch {a : ℝ} {w : ℂ} (hw : w * wind (-a) ∈ slitPlane) :
    ContDiffAt ℝ ∞ (branch a) w :=
  ((contDiffAt_const.add (((contDiffAt_log hw).comp w
    (contDiffAt_id.mul contDiffAt_const)).div_const _)).restrict_scalars ℝ)

/-- Two continuous functions with the same image in the cylinder differ, near each point, by an
integer. -/
theorem exists_int_add {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {y : X}
    (hf : ContinuousAt f y) (hg : ContinuousAt g y) (h : ∀ᶠ x in 𝓝 y, wind (g x) = wind (f x)) :
    ∃ n : ℤ, ∀ᶠ x in 𝓝 y, g x = n + f x := by
  obtain ⟨n, hn⟩ := wind_eq_iff.1 h.self_of_nhds
  have hc : ∀ᶠ x in 𝓝 y, dist (g x - f x) n < 1 :=
    (hg.sub hf).eventually (Metric.isOpen_ball.mem_nhds (by simp [hn]))
  refine ⟨n, (h.and hc).mono fun x ⟨h₁, h₂⟩ => ?_⟩
  obtain ⟨m, hm⟩ := wind_eq_iff.1 h₁
  rw [hm, add_sub_cancel_left, dist_eq] at h₂
  have : |m - n| < 1 := by exact_mod_cast h₂
  rw [hm, add_comm, sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]

/-- The imaginary part of the points of the plane over a point of the cylinder. -/
def height (w : ℂ) : ℝ := -Real.log ‖w‖ / (2 * π)

theorem height_wind (z : ℂ) : height (wind z) = z.im := by
  rw [height, norm_wind, Real.log_exp, neg_neg, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

theorem height_eq (a : ℝ) {w : ℂ} (hw : w ≠ 0) : height w = (branch a w).im := by
  conv_lhs => rw [← wind_branch a hw, height_wind]

theorem continuousOn_height : ContinuousOn height {0}ᶜ := fun _ hw =>
  ((Real.continuousAt_log (norm_ne_zero_iff.2 hw)).comp continuous_norm.continuousAt).neg.div_const
    _ |>.continuousWithinAt

end FurtherTheory.SuperCylinder

end
