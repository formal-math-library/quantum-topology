/-
The disc with two holes of the proofs and the model pair of pants.
-/
import Canon.Other.Proofs.Lemmas.Manifold.TwoHoledDisc
import Canon.Skein.MultiCurve.DehnThurston

/-!
# The disc with two holes

The proofs use the disc of radius `3` with two holes of radius `1 / 2` about `1` and `-1`.  The
official pair of pants `DehnThurston.pants` is the disc of radius `4` with two holes of radius `1`
about `2` and `-2`.  A homeomorphism of the plane that stretches along the rays from the origin
takes the first to the second, and each of the three boundary circles to the corresponding one.

## Main results

* `Published2.Links.TwoHoledDisc.stretch`: the homeomorphism of the plane.
* `Published2.Links.TwoHoledDisc.preimage_pants`: it takes one surface to the other.
* `Published2.Links.TwoHoledDisc.spaceHomeomorph`: the surfaces as spaces.
* `Published2.Links.TwoHoledDisc.preimage_sphere_zero`,
  `Published2.Links.TwoHoledDisc.preimage_sphere`: the boundary circles.
-/

open Set Metric

noncomputable section

namespace Published2.Links.TwoHoledDisc

/-- The homeomorphism of the plane that doubles the distance from the origin up to the distance
`3 / 2` and takes the circle of radius `3` to that of radius `4`. -/
def stretch : ℂ ≃ₜ ℂ where
  toFun z := (2 / 3 + 2 / max ‖z‖ (3 / 2)) • z
  invFun w := (3 / 2 - 3 / max ‖w‖ 3) • w
  left_inv z := by
    have h0 : 0 < max ‖z‖ (3 / 2) := lt_max_of_lt_right (by norm_num)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
    convert one_smul ℝ z using 2
    rcases le_total ‖z‖ (3 / 2) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      norm_num
    · have h' : 0 < ‖z‖ := by linarith
      rw [max_eq_left h, show (2 / 3 + 2 / ‖z‖) * ‖z‖ = 2 / 3 * ‖z‖ + 2 by field_simp,
        max_eq_left (by linarith)]
      field_simp
      ring
  right_inv w := by
    have h0 : 0 < max ‖w‖ 3 := lt_max_of_lt_right (by norm_num)
    have h1 : 0 ≤ 3 / 2 - 3 / max ‖w‖ 3 := by
      have := div_le_one_of_le₀ (le_max_right ‖w‖ 3) h0.le
      linarith
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg h1, smul_smul]
    convert one_smul ℝ w using 2
    rcases le_total ‖w‖ 3 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      norm_num
    · have h' : 0 < ‖w‖ := by linarith
      have h2 : ‖w‖ - 2 ≠ 0 := by linarith
      rw [max_eq_left h, show (3 / 2 - 3 / ‖w‖) * ‖w‖ = 3 / 2 * (‖w‖ - 2) by field_simp,
        max_eq_left (by linarith)]
      field_simp
      ring
  continuous_toFun := (continuous_const.add (continuous_const.div
    (continuous_norm.max continuous_const)
      fun _ => (lt_max_of_lt_right (by norm_num)).ne')).smul continuous_id
  continuous_invFun := (continuous_const.sub (continuous_const.div
    (continuous_norm.max continuous_const)
      fun _ => (lt_max_of_lt_right (by norm_num)).ne')).smul continuous_id

/-- Near the origin the homeomorphism doubles all points. -/
theorem stretch_of_le {z : ℂ} (h : ‖z‖ ≤ 3 / 2) : stretch z = 2 * z := by
  show (2 / 3 + 2 / max ‖z‖ (3 / 2)) • z = 2 * z
  rw [max_eq_right h, Complex.real_smul]
  norm_num

/-- The distance from the origin after the stretching. -/
theorem norm_stretch_of_ge {z : ℂ} (h : 3 / 2 ≤ ‖z‖) : ‖stretch z‖ = 2 / 3 * ‖z‖ + 2 := by
  have h' : 0 < ‖z‖ := by linarith
  show ‖(2 / 3 + 2 / max ‖z‖ (3 / 2)) • z‖ = _
  rw [max_eq_left h, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- The distance from the centre of a hole: it is doubled near the origin and stays large
elsewhere. -/
theorem norm_stretch_sub (z : ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    ‖stretch z - 2 * c‖ = 2 * ‖z - c‖ ∨ 1 < ‖stretch z - 2 * c‖ ∧ 1 / 2 < ‖z - c‖ := by
  rcases le_or_gt ‖z‖ (3 / 2) with h | h
  · left
    rw [stretch_of_le h, ← mul_sub, norm_mul, Complex.norm_ofNat]
  · right
    have h1 := norm_sub_norm_le (stretch z) (2 * c)
    have h2 := norm_sub_norm_le z c
    rw [norm_stretch_of_ge h.le, norm_mul, hc, Complex.norm_ofNat] at h1
    constructor <;> linarith

/-- **The surfaces agree**: the stretching takes the disc with two holes of the proofs to the
official pair of pants. -/
theorem preimage_pants : stretch ⁻¹' DehnThurston.pants = Canon.TwoHoledDisc.carrier := by
  ext z
  have h (c : ℂ) (hc : ‖c‖ = 1) : 1 ≤ ‖stretch z - 2 * c‖ ↔ 1 / 2 ≤ ‖z - c‖ := by
    rcases norm_stretch_sub z hc with h | ⟨h1, h2⟩
    · rw [h]
      constructor <;> intro h <;> linarith
    · exact iff_of_true h1.le h2.le
  have h0 : ‖stretch z‖ ≤ 4 ↔ ‖z‖ ≤ 3 := by
    rcases le_total ‖z‖ (3 / 2) with h | h
    · rw [stretch_of_le h, norm_mul, Complex.norm_ofNat]
      exact iff_of_true (by linarith) (by linarith)
    · rw [norm_stretch_of_ge h]
      constructor <;> intro h <;> linarith
  have h1 := h 1 norm_one
  have h2 := h (-1) (by rw [norm_neg, norm_one])
  rw [mul_one] at h1
  rw [mul_neg_one, sub_neg_eq_add, sub_neg_eq_add] at h2
  simp only [DehnThurston.pants, mem_preimage, mem_sdiff, mem_closedBall_zero_iff, mem_union,
    mem_ball, dist_eq_norm, sub_neg_eq_add, not_or, not_lt, Canon.TwoHoledDisc.carrier,
    mem_ofPred_eq, h0, h1, h2]
  exact and_congr_right fun _ => and_comm

/-- The disc with two holes and the official pair of pants as spaces. -/
def spaceHomeomorph : Canon.TwoHoledDisc.Space ≃ₜ DehnThurston.pants :=
  stretch.sets preimage_pants.symm

/-- The outer boundary circles correspond. -/
theorem preimage_sphere_zero : stretch ⁻¹' sphere 0 4 = sphere 0 3 := by
  ext z
  rw [mem_preimage, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
  rcases le_total ‖z‖ (3 / 2) with h | h
  · rw [stretch_of_le h, norm_mul, Complex.norm_ofNat]
    exact iff_of_false (by linarith) (by linarith)
  · rw [norm_stretch_of_ge h]
    constructor <;> intro h <;> linarith

/-- The boundary circles of the holes correspond: `c` is `1` or `-1`. -/
theorem preimage_sphere {c : ℂ} (hc : ‖c‖ = 1) :
    stretch ⁻¹' sphere (2 * c) 1 = sphere c (1 / 2) := by
  ext z
  rw [mem_preimage, mem_sphere, mem_sphere, dist_eq_norm, dist_eq_norm]
  rcases norm_stretch_sub z hc with h | ⟨h1, h2⟩
  · rw [h]
    constructor <;> intro h <;> linarith
  · exact iff_of_false h1.ne' h2.ne'

end Published2.Links.TwoHoledDisc
