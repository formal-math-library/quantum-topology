/-
The points where the twisted upper circle meets the lower circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.SlabTwist
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.SlantRotation
import Mathlib.LinearAlgebra.Lagrange

/-!
# The crossings of the two meridians

The twist moves the upper circle over the lower circle, once or several times. The crossings are
near the fibre over `(0, -1, 0)`, and the two circles pass them in the same order.

## Main definitions

* `lowerAngle y`, `upperAngle y`: the angles of the points of the two circles with the first
  coordinate `y` near that fibre.

## Main results

* `twist_circleAt`, `exists_eq_lowerAngle`: the crossings.
* `exists_slope`: a slope for which the two circles cross perpendicularly.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Kuperberg Kuperberg.SphereCircle

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

/-- The angle of the point of the lower circle with the first coordinate `y` and a negative second
coordinate. -/
def lowerAngle (y : ℝ) : ℝ := 2 * π - Real.arccos y

/-- The angle of the point of the upper circle with the first coordinate `y` and a negative second
coordinate. -/
def upperAngle (y : ℝ) : ℝ := π - Real.arccos y

variable {y : ℝ}

theorem arccos_mem_Ioo (hy : |y| < 1 / 7) : Real.arccos y ∈ Ioo 0 π := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  refine ⟨Real.arccos_pos.2 (by linarith), (Real.arccos_le_pi y).lt_of_ne fun h => ?_⟩
  linarith [Real.arccos_eq_pi.1 h]

theorem cos_lowerAngle (hy : |y| < 1 / 7) : Real.cos (lowerAngle y) = y := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  rw [lowerAngle, Real.cos_two_pi_sub, Real.cos_arccos (by linarith) (by linarith)]

theorem sin_lowerAngle : Real.sin (lowerAngle y) = -√(1 - y ^ 2) := by
  rw [lowerAngle, Real.sin_two_pi_sub, Real.sin_arccos]

theorem cos_upperAngle (hy : |y| < 1 / 7) : Real.cos (upperAngle y) = -y := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  rw [upperAngle, Real.cos_pi_sub, Real.cos_arccos (by linarith) (by linarith)]

theorem sin_upperAngle : Real.sin (upperAngle y) = √(1 - y ^ 2) := by
  rw [upperAngle, Real.sin_pi_sub, Real.sin_arccos]

theorem lt_sqrt (hy : |y| < 1 / 7) : 97 / 100 < √(1 - y ^ 2) := by
  refine Real.lt_sqrt_of_sq_lt ?_
  nlinarith [sq_abs y, abs_nonneg y]

theorem circleDir_lowerAngle (hy : |y| < 1 / 7) :
    circleDir 1 (lowerAngle y) = !₂[y, -√(1 - y ^ 2), 0] := by
  rw [circleDir, cos_lowerAngle hy, sin_lowerAngle, one_mul, one_mul]

theorem circleDir_upperAngle (hy : |y| < 1 / 7) :
    circleDir (-1) (upperAngle y) = !₂[y, -√(1 - y ^ 2), 0] := by
  rw [circleDir, cos_upperAngle hy, sin_upperAngle, neg_mul_neg, one_mul, neg_one_mul]

variable {G : ℝ → ℝ} {d : ℕ} {x : Fin d → ℝ}

/-- The twist carries a point of the upper circle over `x i` to the lower circle. -/
theorem twist_circleAt (h : IsTwistProfile G x) (i : Fin d) :
    twist G (circleAt 8 (-1) (Circle.exp (upperAngle (x i)))) =
      circleAt 7 1 (Circle.exp (lowerAngle (x i))) := by
  have hx := h.abs_point_lt i
  obtain ⟨m, hm⟩ := (h.exp_iff _).2 ⟨i, rfl⟩
  have hn : ‖circleDir 1 (lowerAngle (x i))‖ = 1 := norm_circleDir (by norm_num) _
  rw [circleAt_exp, circleAt_exp, circleDir_upperAngle hx, ← circleDir_lowerAngle hx]
  have hne : circleDir 1 (lowerAngle (x i)) ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact one_pos)
  have h1 : ‖(8 : ℝ) • circleDir 1 (lowerAngle (x i))‖⁻¹ *
      ((8 : ℝ) • circleDir 1 (lowerAngle (x i))) 0 = x i := by
    rw [norm_smul, hn, circleDir_lowerAngle hx]
    simp
  rw [twist_proj (smul_ne_zero (by norm_num) hne), stretch, h1, smul_smul, hm, mul_smul,
    proj_zpow_smul (smul_ne_zero (by norm_num) hne)]
  rw [circleDir_lowerAngle hx]
  have := lt_sqrt hx
  simp
  linarith

/-- These are all the points of the lower circle on the twisted upper circle. -/
theorem exists_eq_lowerAngle (h : IsTwistProfile G x) {z w : Circle}
    (hzw : circleAt 7 1 z = twist G (circleAt 8 (-1) w)) :
    ∃ i, z = Circle.exp (lowerAngle (x i)) := by
  obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
  obtain ⟨u, rfl⟩ : ∃ u, Circle.exp u = w := ⟨_, Circle.exp_arg w⟩
  have h1 : 0 < Real.sin u := by
    by_contra hc
    refine lowerCircle_ne_upperCircle 0 0 (Circle.exp s) (Circle.exp u) (hzw.trans (if_neg ?_))
    rw [circleAt_fst (by norm_num) (by norm_num)]
    simp [circleDir]
    linarith
  have hd : circleDir 1 s = circleDir (-1) u := by
    rw [← circleAt_fst (R := 7) (by norm_num) (by norm_num), hzw, twist_fst,
      circleAt_fst (by norm_num) (by norm_num)]
  have hs : Real.sin s = -Real.sin u := by simpa [circleDir] using congrArg (· 1) hd
  have hn : ‖circleDir 1 s‖ = 1 := norm_circleDir (by norm_num) _
  have hne : circleDir 1 s ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact one_pos)
  have hn8 : ‖(8 : ℝ) • circleDir 1 s‖ = 8 := by
    rw [norm_smul, hn]
    norm_num
  rw [circleAt_exp, circleAt_exp, ← hd, twist_proj (smul_ne_zero (by norm_num) hne) (by
    simp [circleDir]
    linarith)] at hzw
  obtain ⟨m, hm⟩ := (proj_eq_proj_iff (smul_ne_zero (by norm_num) hne)
    (stretch_ne_zero (smul_ne_zero (by norm_num) hne))).1 hzw
  have h3 := congrArg norm hm
  have h4 : (8 : ℝ)⁻¹ * ((8 : ℝ) • circleDir 1 s) 0 = Real.cos s := by simp [circleDir]
  rw [norm_stretch, hn8, h4, norm_smul, norm_smul, hn, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (zpow_pos (by norm_num) m), abs_of_pos (by norm_num)] at h3
  obtain ⟨i, hx⟩ := (h.exp_iff _).1 ⟨m, h3⟩
  refine ⟨i, Circle.ext (Complex.ext ?_ ?_)⟩
  · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
      cos_lowerAngle (h.abs_point_lt i), hx]
  · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_lowerAngle, hx]
    rw [← Real.sin_sq, Real.sqrt_sq_eq_abs, hs, abs_neg, abs_of_pos h1]

/-- **A slope for which the two circles cross perpendicularly.** Its sign `σ` at the crossings is
opposite to the one of the slope of the twist. -/
theorem exists_slope (h : IsTwistProfile G x) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hG : ∀ i, σ * deriv G (x i) ≤ -3) : ∃ f : ℝ → ℝ, Continuous f ∧
      ∀ i, 0 < σ * f (x i) ∧ f (x i) * (f (x i) + deriv G (x i)) * (1 - x i ^ 2) = -1 := by
  have h1 : ∀ i, ∃ v : ℝ, 0 < σ * v ∧ v * (v + deriv G (x i)) * (1 - x i ^ 2) = -1 := fun i => by
    have hx := h.abs_point_lt i
    have hg := hG i
    have hc : 97 / 100 < 1 - x i ^ 2 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
    have hc' : 0 < 1 - x i ^ 2 := by linarith
    have hD : 0 ≤ (σ * deriv G (x i)) ^ 2 - 4 / (1 - x i ^ 2) := by
      rw [sub_nonneg, div_le_iff₀ hc']
      nlinarith
    have hr := Real.sq_sqrt hD
    have hr0 := Real.sqrt_nonneg ((σ * deriv G (x i)) ^ 2 - 4 / (1 - x i ^ 2))
    generalize √((σ * deriv G (x i)) ^ 2 - 4 / (1 - x i ^ 2)) = r at hr hr0
    refine ⟨σ * ((-(σ * deriv G (x i)) + r) / 2), ?_, ?_⟩
    · rw [← mul_assoc, ← sq, hσ]
      linarith
    · have e : σ * ((-(σ * deriv G (x i)) + r) / 2) *
          (σ * ((-(σ * deriv G (x i)) + r) / 2) + deriv G (x i)) = -1 / (1 - x i ^ 2) := by
        linear_combination ((-(σ * deriv G (x i)) + r) / 2) ^ 2 * hσ + hr / 4
      rw [e, div_mul_cancel₀ _ hc'.ne']
  choose v hv using h1
  refine ⟨fun t => (Lagrange.interpolate Finset.univ x v).eval t, by fun_prop, fun i => ?_⟩
  have h2 := Lagrange.eval_interpolate_at_node v h.strictMono.injective.injOn (Finset.mem_univ i)
  simpa only [h2] using hv i

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
