/-
Plane vectors which turn by half a turn.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleLift

/-!
# Half turns

A plane vector `T` moves from the right to the left half plane. A second plane vector `w` avoids the
positive half axis, and the product `T w` stays on one side of the axis. Then `T` turns by half a
turn, in a known direction.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isAngle_of_notMem_ray`: the angle.
-/

open Set Kuperberg
open scoped Real

namespace FurtherProofs.KuperbergFramed

/-- An angle of a vector of the right half plane. -/
theorem abs_lt_of_isAngle {x y a : ℝ} (h : IsAngle x y a) (hx : 0 < x) (ha : |a| < 1 / 2) :
    |a| < 1 / 4 := by
  obtain ⟨r, hr, h1⟩ := isAngle_iff_exists.1 h
  have h2 := congrArg Complex.re h1
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h2
  have h3 : 0 < Real.cos (2 * π * a) := pos_of_mul_pos_right (h2 ▸ hx) hr.le
  by_contra! h4
  rw [← Real.cos_abs, abs_mul, abs_of_pos Real.two_pi_pos] at h3
  exact h3.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos]))

/-- The angle of the opposite vector. -/
theorem isAngle_neg {x y a ε : ℝ} (h : IsAngle x y a) (hε : ε = 1 ∨ ε = -1) :
    IsAngle (-x) (-y) (a - ε / 2) := by
  have h1 : Real.cos (2 * π * (a - ε / 2)) = -Real.cos (2 * π * a) ∧
      Real.sin (2 * π * (a - ε / 2)) = -Real.sin (2 * π * a) := by
    rcases hε with rfl | rfl
    · rw [show 2 * π * (a - 1 / 2) = 2 * π * a - π by ring]
      exact ⟨Real.cos_sub_pi _, Real.sin_sub_pi _⟩
    · rw [show 2 * π * (a - -1 / 2) = 2 * π * a + π by ring]
      exact ⟨Real.cos_add_pi _, Real.sin_add_pi _⟩
  rw [IsAngle, h1.1, h1.2]
  simpa only [neg_mul_neg, IsAngle] using h

/-- **A half turn.** -/
theorem exists_isAngle_of_notMem_ray {T w : ℝ → ℂ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hT : ContinuousOn T (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1))
    (hray : ∀ θ ∈ Icc (0 : ℝ) 1, 0 ≤ (w θ).re → (w θ).im ≠ 0)
    (hTw : ∀ θ ∈ Icc (0 : ℝ) 1, ε * (T θ * w θ).im < 0) (h0 : 0 < (T 0).re)
    (hw0 : ε * (w 0).im < 0) (h1 : (T 1).re < 0) (hw1 : 0 < ε * (w 1).im) :
    ∃ a : ℝ → ℝ, ContinuousOn a (Icc 0 1) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, IsAngle (T θ).re (T θ).im (a θ)) ∧ |a 0| < 1 / 4 ∧
        |a 1 - ε / 2| < 1 / 4 := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let z : ℝ → ℂ := fun θ => T θ * w θ * (ε * Complex.I)
  have hz : ∀ θ ∈ Icc (0 : ℝ) 1, 0 < (z θ).re := fun θ hθ => by
    have h2 : (z θ).re = -(ε * (T θ * w θ).im) := by simp [z, Complex.mul_re]; ring
    rw [h2]
    linarith [hTw θ hθ]
  have hslit : ∀ θ ∈ Icc (0 : ℝ) 1, -w θ ∈ Complex.slitPlane := fun θ hθ => by
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_pos, neg_ne_zero]
    by_contra! h2
    exact hray θ hθ h2.1 h2.2
  let a : ℝ → ℝ := fun θ => ε / 4 - (-w θ).arg / (2 * π) + (z θ).arg / (2 * π)
  have ha : ∀ θ ∈ Icc (0 : ℝ) 1, IsAngle (T θ).re (T θ).im (a θ) := fun θ hθ => by
    have hw2 : -w θ ≠ 0 := Complex.slitPlane_ne_zero (hslit θ hθ)
    have hz2 : z θ ≠ 0 := fun h2 => (hz θ hθ).ne' (by rw [h2]; rfl)
    refine isAngle_iff_exists.2 ⟨‖z θ‖ / ‖-w θ‖, div_pos (norm_pos_iff.2 hz2) (norm_pos_iff.2 hw2),
      ?_⟩
    have h2 : 2 * π * a θ = ε * (π / 2) - (-w θ).arg + (z θ).arg := by
      simp only [a]
      field_simp
      ring
    have h3 : Complex.exp (ε * (π / 2) * Complex.I) = ε * Complex.I := by
      rcases hε with rfl | rfl
      · simp [Complex.exp_pi_div_two_mul_I]
      · rw [show ((-1 : ℝ) : ℂ) * (π / 2) = -π / 2 by push_cast; ring,
          Complex.exp_neg_pi_div_two_mul_I]
        push_cast
        ring
    have h4 : Complex.exp ((2 * π * a θ : ℝ) * Complex.I) = Complex.exp (ε * (π / 2) * Complex.I) *
        Complex.exp ((z θ).arg * Complex.I) / Complex.exp ((-w θ).arg * Complex.I) := by
      rw [h2, ← Complex.exp_add, ← Complex.exp_sub]
      push_cast
      congr 1
      ring
    have h5 := Complex.norm_mul_exp_arg_mul_I (z θ)
    have h6 := Complex.norm_mul_exp_arg_mul_I (-w θ)
    have h7 : (ε : ℂ) * ε = 1 := by exact_mod_cast hε2
    rw [Complex.eta, h4, h3, Complex.ofReal_div, div_mul_div_comm, h6, eq_div_iff hw2]
    calc T θ * -w θ = T θ * w θ * (ε * Complex.I) * (ε * Complex.I) := by
          linear_combination -T θ * w θ * ε * ε * Complex.I_sq + T θ * w θ * h7
      _ = z θ * (ε * Complex.I) := rfl
      _ = _ := by linear_combination -(ε * Complex.I) * h5
  have hb : ∀ θ ∈ Icc (0 : ℝ) 1, |(z θ).arg / (2 * π)| < 1 / 4 := fun θ hθ => by
    have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (hz θ hθ))
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
    linarith
  have hpos : ∀ {u : ℂ}, 0 < u.im → 0 < u.arg / (2 * π) ∧ u.arg / (2 * π) < 1 / 2 := by
    intro u hu
    have h2 : u.arg < π := Complex.arg_lt_pi_iff.2 (.inr hu.ne')
    have h3 : 0 < u.arg := (Complex.arg_nonneg_iff.2 hu.le).lt_of_ne' fun h3 =>
      hu.ne' (Complex.arg_eq_zero_iff.1 h3).2
    rw [div_lt_iff₀ Real.two_pi_pos]
    exact ⟨div_pos h3 Real.two_pi_pos, by linarith⟩
  have hneg : ∀ {u : ℂ}, u.im < 0 → -(1 / 2) < u.arg / (2 * π) ∧ u.arg / (2 * π) < 0 := by
    intro u hu
    have h2 := Complex.neg_pi_lt_arg u
    rw [lt_div_iff₀ Real.two_pi_pos]
    exact ⟨by linarith, div_neg_of_neg_of_pos (Complex.arg_neg_iff.2 hu) Real.two_pi_pos⟩
  have hb0 := abs_lt.1 (hb 0 (by simp))
  have hb1 := abs_lt.1 (hb 1 (by simp))
  refine ⟨a, fun θ hθ => ?_, ha, abs_lt_of_isAngle (ha 0 (by simp)) h0 (abs_lt.2 ?_),
    abs_lt_of_isAngle (isAngle_neg (ha 1 (by simp)) hε) (neg_pos.2 h1) (abs_lt.2 ?_)⟩
  · have h2 : ContinuousWithinAt z (Icc 0 1) θ :=
      ((hT θ hθ).mul (hw θ hθ)).mul continuousWithinAt_const
    have h3 := (Complex.continuousAt_arg (hslit θ hθ)).comp_continuousWithinAt
      (f := fun θ => -w θ) (hw θ hθ).neg
    have h4 := (Complex.continuousAt_arg (.inl (hz θ hθ))).comp_continuousWithinAt h2
    exact (continuousWithinAt_const.sub (h3.div_const _)).add (h4.div_const _)
  · rcases hε with rfl | rfl
    · have h2 := hpos (u := -w 0) (by rw [Complex.neg_im]; linarith)
      constructor <;> simp only [a] <;> linarith
    · have h2 := hneg (u := -w 0) (by rw [Complex.neg_im]; linarith)
      constructor <;> simp only [a] <;> linarith
  · rcases hε with rfl | rfl
    · have h2 := hneg (u := -w 1) (by rw [Complex.neg_im]; linarith)
      constructor <;> simp only [a] <;> linarith
    · have h2 := hpos (u := -w 1) (by rw [Complex.neg_im]; linarith)
      constructor <;> simp only [a] <;> linarith

end FurtherProofs.KuperbergFramed
