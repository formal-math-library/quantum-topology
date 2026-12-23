/-
The half twist of two holes after a full turn, deformed to a point reflection of the plane.
-/
import Canon.Lemmas.Bordism.StereographicMotion
import Canon.Lemmas.FurtherTheory.SMoveTorus.Disc

/-!
# From the half twist to the point reflection

In the plane with holes of radius `1/2` about `-1` and `1` the half twist, after the full turn of
a collar of the left hole, is joined to the point reflection `z ↦ -z` by homeomorphisms which
exchange the two holes and respect the reflection `z ↦ -conj z` on their circles.  So the whole
motion descends to the surface in which the two circles are glued by this reflection.

## Main results

* `FurtherTheory.SMoveTorus.holeMove`: the motion.
* `FurtherTheory.SMoveTorus.holeMove_zero`, `holeMove_one`: its ends.
* `FurtherTheory.SMoveTorus.holeMove_left`, `holeMove_right`: its values on the holes.
-/

open Set Function Metric Topology Filter
open scoped unitInterval ComplexConjugate
open Surface.Planar (profile turn turnHomeo halfTwist halfTwistHomeo)

noncomputable section

namespace FurtherTheory.SMoveTorus

/-- The rotation about `0` by the angle `θ` inside the disc of radius `8/5` and by `t θ` outside
the disc of radius `2`. -/
def spin (θ t : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp ((θ * (t + (1 - t) * profile (8 / 5) 2 ‖z‖) : ℝ) * Complex.I)

/-- The rotation keeps the distance from `0`. -/
theorem norm_spin (θ t : ℝ) (z : ℂ) : ‖spin θ t z‖ = ‖z‖ := by
  rw [spin, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The rotation by the opposite angle undoes it. -/
theorem spin_neg (θ t : ℝ) (z : ℂ) : spin (-θ) t (spin θ t z) = z := by
  rw [spin, norm_spin, spin, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    neg_mul, add_neg_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

/-- The rotations form a continuous family. -/
theorem continuous_spin_family (θ : ℝ) : Continuous fun p : ℝ × ℂ => spin θ p.1 p.2 := by
  have := Surface.Planar.continuous_profile (8 / 5) 2
  unfold spin
  fun_prop

/-- The rotation as a homeomorphism. -/
def spinHomeo (θ t : ℝ) : ℂ ≃ₜ ℂ where
  toFun := spin θ t
  invFun := spin (-θ) t
  left_inv := spin_neg θ t
  right_inv z := by simpa using spin_neg (-θ) t z
  continuous_toFun := (continuous_spin_family θ).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_spin_family (-θ)).comp (continuous_const.prodMk continuous_id)

/-- Inside the smaller disc the rotation by `π` is the point reflection. -/
theorem spin_pi_of_le (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 8 / 5) : spin Real.pi t z = -z := by
  rw [spin, Surface.Planar.profile_eq_one (by norm_num) hz, mul_one, add_sub_cancel, mul_one,
    Complex.exp_pi_mul_I, mul_neg, mul_one]

/-- At the time `0` the rotation is damped to the identity. -/
theorem spin_zero (θ : ℝ) (z : ℂ) : spin θ 0 z = turn 0 θ (8 / 5) 2 z := by
  simp [spin, turn]

/-- At the time `1` the rotation by `π` is the point reflection. -/
theorem spin_pi_one (z : ℂ) : spin Real.pi 1 z = -z := by
  simp [spin, Complex.exp_pi_mul_I]

/-- The motion from the half twist, after a full turn of the collar of the left hole, to the point
reflection. -/
def holeMove (t : ℝ) : ℂ ≃ₜ ℂ :=
  ((turnHomeo 1 (-((1 - t) * Real.pi)) (1 / 2) (3 / 5)).trans
    (turnHomeo (-1) ((1 - t) * Real.pi) (1 / 2) (3 / 5))).trans (spinHomeo Real.pi t)

/-- The motion at a point. -/
theorem holeMove_apply (t : ℝ) (z : ℂ) :
    holeMove t z = spin Real.pi t (turn (-1) ((1 - t) * Real.pi) (1 / 2) (3 / 5)
      (turn 1 (-((1 - t) * Real.pi)) (1 / 2) (3 / 5) z)) :=
  rfl

/-- The motion is continuous in time and space. -/
theorem continuous_holeMove : Continuous fun p : ℝ × ℂ => holeMove p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × ℂ =>
      turn 1 (-((1 - p.1) * Real.pi)) (1 / 2) (3 / 5) p.2 := by
    have := Surface.Planar.continuous_profile (1 / 2) (3 / 5)
    unfold turn
    fun_prop
  have h2 : Continuous fun p : ℝ × ℂ =>
      turn (-1) ((1 - p.1) * Real.pi) (1 / 2) (3 / 5) p.2 := by
    have := Surface.Planar.continuous_profile (1 / 2) (3 / 5)
    unfold turn
    fun_prop
  exact (continuous_spin_family Real.pi).comp
    (continuous_fst.prodMk (h2.comp (continuous_fst.prodMk h1)))

/-- The motion ends at the point reflection. -/
theorem holeMove_one (z : ℂ) : holeMove 1 z = -z := by
  simp [holeMove_apply, spin_pi_one, turn]

/-- Two turns about the same point add their angles. -/
theorem turn_turn (a : ℂ) (θ θ' r s : ℝ) (z : ℂ) :
    turn a θ r s (turn a θ' r s z) = turn a (θ + θ') r s z := by
  rw [turn, Surface.Planar.norm_turn_sub, turn, add_sub_cancel_left, mul_assoc, ← Complex.exp_add,
    turn]
  push_cast
  ring_nf

/-- Turns in disjoint discs commute. -/
theorem turn_comm {a b : ℂ} {θ θ' r s : ℝ} (hrs : r < s) (hab : 2 * s ≤ ‖a - b‖) (z : ℂ) :
    turn a θ r s (turn b θ' r s z) = turn b θ' r s (turn a θ r s z) := by
  have key : ∀ {a b : ℂ} {θ θ' : ℝ}, 2 * s ≤ ‖a - b‖ → ‖z - b‖ ≤ s →
      turn a θ r s (turn b θ' r s z) = turn b θ' r s (turn a θ r s z) := by
    intro a b θ θ' hab hz
    have far : ∀ w : ℂ, ‖w - b‖ ≤ s → s ≤ ‖w - a‖ := fun w hw => by
      have h := norm_sub_le (w - b) (w - a)
      rw [show w - b - (w - a) = a - b by ring] at h
      linarith
    rw [Surface.Planar.turn_of_ge hrs (far _ (by rwa [Surface.Planar.norm_turn_sub])),
      Surface.Planar.turn_of_ge hrs (far _ hz)]
  rcases le_total ‖z - b‖ s with h | h
  · exact key hab h
  · rcases le_total ‖z - a‖ s with h' | h'
    · exact (key (norm_sub_rev a b ▸ hab) h').symm
    · rw [Surface.Planar.turn_of_ge hrs h, Surface.Planar.turn_of_ge hrs h',
        Surface.Planar.turn_of_ge hrs h]

/-- The motion starts at the half twist after a full turn of the collar of the left hole. -/
theorem holeMove_zero (z : ℂ) :
    holeMove 0 z = halfTwist (turn (-1) (2 * Real.pi) (1 / 2) (3 / 5) z) := by
  rw [holeMove_apply, spin_zero, halfTwist, Function.comp_apply, Function.comp_apply,
    turn_comm (a := 1) (b := -1) (by norm_num) (by norm_num), turn_turn]
  ring_nf

/-- The motion carries the left hole onto the right one. -/
theorem holeMove_left (t : ℝ) {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    holeMove t (-1 + u) = 1 - u * Complex.exp (((1 - t) * Real.pi : ℝ) * Complex.I) := by
  have h1 : turn 1 (-((1 - t) * Real.pi)) (1 / 2) (3 / 5) (-1 + u) = -1 + u := by
    refine Surface.Planar.turn_of_ge (by norm_num) ?_
    have h := norm_sub_norm_le (2 : ℂ) u
    rw [Complex.norm_ofNat, ← norm_neg (2 - u), show -(2 - u) = -1 + u - 1 by ring] at h
    linarith
  have h2 : turn (-1) ((1 - t) * Real.pi) (1 / 2) (3 / 5) (-1 + u) =
      -1 + u * Complex.exp (((1 - t) * Real.pi : ℝ) * Complex.I) := by
    rw [Surface.Planar.turn_of_le (by norm_num) (by simpa using hu)]
    ring_nf
  rw [holeMove_apply, h1, h2, spin_pi_of_le]
  · ring
  · refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I]
    linarith

/-- The motion carries the right hole onto the left one. -/
theorem holeMove_right (t : ℝ) {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    holeMove t (1 + u) = -1 - u * Complex.exp ((-((1 - t) * Real.pi) : ℝ) * Complex.I) := by
  have h1 : turn 1 (-((1 - t) * Real.pi)) (1 / 2) (3 / 5) (1 + u) =
      1 + u * Complex.exp ((-((1 - t) * Real.pi) : ℝ) * Complex.I) := by
    rw [Surface.Planar.turn_of_le (by norm_num) (by simpa using hu)]
    ring_nf
  have hn : ‖u * Complex.exp ((-((1 - t) * Real.pi) : ℝ) * Complex.I)‖ ≤ 1 / 2 := by
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [holeMove_apply, h1, Surface.Planar.turn_of_ge (by norm_num), spin_pi_of_le]
  · ring
  · refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith
  · have h := norm_sub_norm_le (2 : ℂ)
      (-(u * Complex.exp ((-((1 - t) * Real.pi) : ℝ) * Complex.I)))
    rw [Complex.norm_ofNat, norm_neg] at h
    refine le_trans (by linarith) (h.trans_eq ?_)
    congr 1
    ring

/-- Far out the motion keeps the distance from `0`. -/
theorem norm_holeMove (t : ℝ) {z : ℂ} (hz : 2 ≤ ‖z‖) : ‖holeMove t z‖ = ‖z‖ := by
  have h1 : 3 / 5 ≤ ‖z - 1‖ := by
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    linarith
  have h2 : 3 / 5 ≤ ‖z - -1‖ := by
    have := norm_sub_norm_le z (-1)
    rw [norm_neg, norm_one] at this
    linarith
  rw [holeMove_apply, norm_spin, Surface.Planar.turn_of_ge (by norm_num) h1,
    Surface.Planar.turn_of_ge (by norm_num) h2]

end FurtherTheory.SMoveTorus

end
