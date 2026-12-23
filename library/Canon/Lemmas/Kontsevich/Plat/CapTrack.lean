/-
The horizontal profile of the round track of a plat.
-/
import Canon.Lemmas.Kontsevich.Plat.CapProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The track of a plat on a round turn

A strand of a plat all of whose tips are at the heights `±2` may be parametrized by an angle
`θ`: it is at the height `-2 cos θ`, ascending for `θ` between `0` and `π` and descending for
`θ` between `π` and `2π`.  The legs of the caps and cups have the profile
`Kontsevich.Plat.capProfile` of the distance to the tip; as a function of the angle the side of
the strand, `1` on the ascending vertical part and `-1` on the descending one, is the smooth
function `capTrack θ = capShape (2 sin (θ / 2)) * capShape (2 cos (θ / 2))`.

## Main definitions

* `Kontsevich.Plat.capTrack`.

## Main statements

* `capTrack_of_mem_Icc_zero_pi`, `capTrack_of_mem_Icc_pi_two_pi`: the track in terms of the
  cap profile at the distances `2 - 2 cos θ` and `2 + 2 cos θ` from the two tips.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Plat

/-- The side of a strand on a round turn with tips at the heights `±2`, as a function of the
angle: `1` on the ascending vertical part, `-1` on the descending one, through `0` at the tips
with the shape of the caps. -/
def capTrack (θ : ℝ) : ℝ :=
  capShape (2 * Real.sin (θ / 2)) * capShape (2 * Real.cos (θ / 2))

/-- The track is smooth. -/
theorem contDiff_capTrack : ContDiff ℝ ∞ capTrack := by
  have h : ContDiff ℝ ∞ fun θ : ℝ => θ / 2 := contDiff_id.div_const 2
  exact (contDiff_capShape.comp (contDiff_const.mul (Real.contDiff_sin.comp h))).mul
    (contDiff_capShape.comp (contDiff_const.mul (Real.contDiff_cos.comp h)))

/-- The track has the period `2π`. -/
theorem capTrack_add_two_pi (θ : ℝ) : capTrack (θ + 2 * Real.pi) = capTrack θ := by
  unfold capTrack
  rw [show (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi by ring, Real.sin_add_pi, Real.cos_add_pi,
    mul_neg, mul_neg, capShape_neg, capShape_neg, neg_mul_neg]

/-- The track is odd. -/
theorem capTrack_neg (θ : ℝ) : capTrack (-θ) = -capTrack θ := by
  unfold capTrack
  rw [neg_div, Real.sin_neg, Real.cos_neg, mul_neg, capShape_neg, neg_mul]

/-- The square of twice the sine of the half angle. -/
theorem two_mul_sin_half_sq (θ : ℝ) : (2 * Real.sin (θ / 2)) ^ 2 = 2 - 2 * Real.cos θ := by
  have h := Real.cos_sq_add_sin_sq (θ / 2)
  have h2 := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h2
  nlinarith

/-- The square of twice the cosine of the half angle. -/
theorem two_mul_cos_half_sq (θ : ℝ) : (2 * Real.cos (θ / 2)) ^ 2 = 2 + 2 * Real.cos θ := by
  have h2 := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h2
  nlinarith

/-- At every angle one of the two tips is at a distance at least `1`: one of the two profiles
is `1`. -/
theorem capProfile_eq_one_or (θ : ℝ) :
    capProfile (2 - 2 * Real.cos θ) = 1 ∨ capProfile (2 + 2 * Real.cos θ) = 1 := by
  rcases le_total (Real.cos θ) 0 with h | h
  · exact Or.inl (capProfile_of_one_le (by linarith))
  · exact Or.inr (capProfile_of_one_le (by linarith))

/-- On the ascending half of the turn the track is given by the profiles of the cup below and of
the cap above. -/
theorem capTrack_of_mem_Icc_zero_pi {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    capTrack θ = capProfile (2 - 2 * Real.cos θ) + capProfile (2 + 2 * Real.cos θ) - 1 := by
  have hs : 0 ≤ 2 * Real.sin (θ / 2) :=
    mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
      (by linarith [hθ.2, Real.pi_pos]))
  have hc : 0 ≤ 2 * Real.cos (θ / 2) :=
    mul_nonneg zero_le_two (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩)
  unfold capTrack
  rw [← capProfile_sq hs, ← capProfile_sq hc, two_mul_sin_half_sq, two_mul_cos_half_sq]
  rcases capProfile_eq_one_or θ with h | h <;> rw [h] <;> ring

/-- On the descending half of the turn the track is the opposite of the sum of the profiles of
the cap above and of the cup below. -/
theorem capTrack_of_mem_Icc_pi_two_pi {θ : ℝ} (hθ : θ ∈ Set.Icc Real.pi (2 * Real.pi)) :
    capTrack θ = -(capProfile (2 - 2 * Real.cos θ) + capProfile (2 + 2 * Real.cos θ) - 1) := by
  have hs : 0 ≤ 2 * Real.sin (θ / 2) :=
    mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1, Real.pi_pos])
      (by linarith [hθ.2]))
  have hc : 0 ≤ -(2 * Real.cos (θ / 2)) := by
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := θ / 2) (by linarith [hθ.1])
      (by linarith [hθ.2, Real.pi_pos])
    linarith
  have h1 : capShape (2 * Real.cos (θ / 2)) = -capShape (-(2 * Real.cos (θ / 2))) := by
    rw [capShape_neg, neg_neg]
  unfold capTrack
  rw [h1, ← capProfile_sq hs, ← capProfile_sq hc, neg_sq, two_mul_sin_half_sq,
    two_mul_cos_half_sq]
  rcases capProfile_eq_one_or θ with h | h <;> rw [h] <;> ring

/-- The track is positive where the sine of the angle is: on the ascending side. -/
theorem capTrack_pos {θ : ℝ} (h : 0 < Real.sin θ) : 0 < capTrack θ := by
  have h2 := Real.sin_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h2
  have hprod : 0 < Real.sin (θ / 2) * Real.cos (θ / 2) := by nlinarith
  unfold capTrack
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨hs, hc⟩ | ⟨hs, hc⟩
  · exact mul_pos (capShape_pos (by linarith)) (capShape_pos (by linarith))
  · have h3 : capShape (2 * Real.sin (θ / 2)) = -capShape (-(2 * Real.sin (θ / 2))) := by
      rw [capShape_neg, neg_neg]
    have h4 : capShape (2 * Real.cos (θ / 2)) = -capShape (-(2 * Real.cos (θ / 2))) := by
      rw [capShape_neg, neg_neg]
    rw [h3, h4, neg_mul_neg]
    exact mul_pos (capShape_pos (by linarith)) (capShape_pos (by linarith))

/-- On the ascending side, away from the tips, the track is `1`: the strand is vertical at the
heights between `-1` and `1`. -/
theorem capTrack_eq_one {θ : ℝ} (h : 0 < Real.sin θ) (hc : |Real.cos θ| ≤ 1 / 2) :
    capTrack θ = 1 := by
  have h2 := Real.sin_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h2
  have hprod : 0 < Real.sin (θ / 2) * Real.cos (θ / 2) := by nlinarith
  have hs2 := two_mul_sin_half_sq θ
  have hc2 := two_mul_cos_half_sq θ
  obtain ⟨hc1, hc3⟩ := abs_le.1 hc
  unfold capTrack
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨hs, hc'⟩ | ⟨hs, hc'⟩
  · rw [capShape_of_one_le (by nlinarith), capShape_of_one_le (by nlinarith), one_mul]
  · have h3 : capShape (2 * Real.sin (θ / 2)) = -capShape (-(2 * Real.sin (θ / 2))) := by
      rw [capShape_neg, neg_neg]
    have h4 : capShape (2 * Real.cos (θ / 2)) = -capShape (-(2 * Real.cos (θ / 2))) := by
      rw [capShape_neg, neg_neg]
    rw [h3, h4, capShape_of_one_le (by nlinarith), capShape_of_one_le (by nlinarith)]
    norm_num

end Plat

end Kontsevich

end
