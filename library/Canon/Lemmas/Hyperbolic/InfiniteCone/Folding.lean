/-
The folding map of the cone of infinite angle and rotations.
-/
import Canon.Lemmas.Hyperbolic.ConeHolonomy
import Canon.Lemmas.Hyperbolic.InfiniteCone.Punctured

/-!
# The folding map and rotations

The folding map carries balls onto balls and turns the rotation through `a` about the axis into
the rotation through `a` about the vertical geodesic.
-/

open Real Set Metric

noncomputable section

namespace Hyperbolic.InfiniteCone

open ConeModel

/-- Cylindrical coordinates are periodic in the angle. -/
theorem fermiPolar_add_int_mul_two_pi (r θ ζ : ℝ) (k : ℤ) :
    fermiPolar r (θ + k * (2 * π)) ζ = fermiPolar r θ ζ := by
  refine UpperHalfSpace.ext ?_ (by rw [fermiPolar_t, fermiPolar_t])
  rw [fermiPolar_z, fermiPolar_z]
  push_cast
  rw [add_mul, Complex.exp_add,
    show (k : ℂ) * (2 * π) * Complex.I = k * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A point of hyperbolic space is the image of one as near to a given point of the cone as it is
to the image of that point. -/
theorem exists_toHalfSpace_near (p : InfiniteCone) (u : UpperHalfSpace) :
    ∃ q, toHalfSpace q = u ∧ dist p q = dist (toHalfSpace p) u := by
  obtain ⟨r, θ, ζ, hr, -, rfl⟩ := exists_fermiPolar_eq u
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |θ + k * (2 * π) - p.ang| ≤ π := by
    refine ⟨round ((p.ang - θ) / (2 * π)), ?_⟩
    have h := abs_sub_round ((p.ang - θ) / (2 * π))
    rw [show θ + round ((p.ang - θ) / (2 * π)) * (2 * π) - p.ang =
      -(((p.ang - θ) / (2 * π) - round ((p.ang - θ) / (2 * π))) * (2 * π)) by
        have := pi_pos; field_simp; ring, abs_neg, abs_mul, abs_of_pos two_pi_pos]
    linarith [mul_le_mul_of_nonneg_right h two_pi_pos.le]
  have hu : toHalfSpace (ofPolar r (θ + k * (2 * π)) ζ hr) = fermiPolar r θ ζ := by
    rcases eq_or_ne r 0 with rfl | hr0
    · exact UpperHalfSpace.ext (by simp [toHalfSpace, ofPolar, fermiPolar_z])
        (by simp [toHalfSpace, ofPolar, fermiPolar_t])
    · simpa [toHalfSpace, ofPolar, hr0] using fermiPolar_add_int_mul_two_pi r θ ζ k
  refine ⟨_, hu, ?_⟩
  rw [← hu]
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [← arcosh_cosh (dist_nonneg (x := p)), ← arcosh_cosh (dist_nonneg (x := toHalfSpace p)),
      cosh_dist, toHalfSpace, toHalfSpace, cosh_dist_fermiPolar, InfiniteCone.coshDist]
    simp [ofPolar, cylCosh]
  · refine (dist_toHalfSpace_of_abs_le ?_).symm
    simpa [ofPolar, hr0, abs_sub_comm] using hk

/-- The folding map carries a ball onto a ball. -/
theorem image_toHalfSpace_ball (p : InfiniteCone) (η : ℝ) :
    toHalfSpace '' ball p η = ball (toHalfSpace p) η := by
  refine Subset.antisymm (image_subset_iff.2 fun q hq => ?_) fun u hu => ?_
  · exact (dist_toHalfSpace_le q p).trans_lt hq
  · obtain ⟨q, rfl, hq⟩ := exists_toHalfSpace_near p u
    exact ⟨q, by rw [mem_ball, dist_comm, hq, dist_comm]; exact hu, rfl⟩

/-- The folding map turns rotations into rotations about the vertical geodesic. -/
theorem toHalfSpace_shift (a : ℝ) (p : InfiniteCone) :
    toHalfSpace (shift a p) = moebius (axisRotation a) (toHalfSpace p) := by
  rw [toHalfSpace, toHalfSpace, moebius_axisRotation_fermiPolar, shift_apply]
  by_cases h : p.rad = 0
  · exact UpperHalfSpace.ext (by simp [ofPolar, h, fermiPolar_z])
      (by simp [ofPolar, h, fermiPolar_t])
  · simp [ofPolar, h]

/-- A rotation through at most `π` moves a point as far as it moves its image. -/
theorem dist_shift_eq {a : ℝ} (ha : |a| ≤ π) (p : InfiniteCone) :
    dist p (shift a p) = dist (toHalfSpace p) (moebius (axisRotation a) (toHalfSpace p)) := by
  rw [← toHalfSpace_shift]
  refine (dist_toHalfSpace_of_abs_le ?_).symm
  by_cases h : p.rad = 0
  · simp [shift_apply, ofPolar, h, p.ang_eq_zero h, pi_pos.le]
  · rwa [ang_shift h, sub_add_cancel_left, abs_neg]

end Hyperbolic.InfiniteCone
