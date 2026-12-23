import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.Topology.DiscTwist

/-!
# Half twists of the plane

The half turn of two neighbouring points among `1, …, n`, as a path of ordered configurations of the
plane, and the twist of the plane that carries the points along.
-/

open unitInterval

noncomputable section

namespace Published3

/-- The twist of the plane about the centre `c` with radius `1` and angle `a`, as a homeomorphism:
it rotates the disc of radius `1 / 2` about `c` counterclockwise by `a` and fixes every point at
distance at least `1` from `c`. -/
def discTwistHomeo (c : ℂ) (a : ℝ) : ℂ ≃ₜ ℂ where
  toFun := DiscTwist.rotate c 1 a
  invFun := DiscTwist.rotate c 1 (-a)
  left_inv z := by rw [DiscTwist.rotate_rotate, neg_add_cancel, DiscTwist.rotate_zero]
  right_inv z := by rw [DiscTwist.rotate_rotate, add_neg_cancel, DiscTwist.rotate_zero]
  continuous_toFun := DiscTwist.continuous_rotate c 1 a
  continuous_invFun := DiscTwist.continuous_rotate c 1 (-a)

/-- The motion of the points `1, …, n` of the plane in which the points `j + 1` and `j + 2` make a
counterclockwise half turn about their midpoint and the others stay: the half twist
`Braid.halfTwistLoop j` with the points numbered. -/
def halfTwistMotion {n : ℕ} (j : Fin (n - 1)) : C(I, TopCat.configurationSpace (Fin n) ℂ) where
  toFun t := ⟨Braid.halfTwistPoints j t, Braid.halfTwistPoints_injective j t⟩
  continuous_toFun :=
    UnorderedConfigurationSpace.continuous_tuple fun k => Braid.continuous_halfTwistPoints j k

/-- At every time the twist of the plane about the midpoint of the points `j + 1` and `j + 2`
carries the points `1, …, n` to their positions in the half twist. -/
theorem discTwistHomeo_halfTwistPoints {n : ℕ} (j : Fin (n - 1)) (t : ℝ) (k : Fin n) :
    discTwistHomeo (Braid.slot j + 1 / 2) (Real.pi * t) (Braid.halfTwistPoints j 0 k) =
      Braid.halfTwistPoints j t k := by
  change DiscTwist.rotate (Braid.slot j + 1 / 2) 1 (Real.pi * t) _ = _
  have hπ : ((Real.pi * t : ℝ) : ℂ) * Complex.I = Real.pi * t * Complex.I := by push_cast; ring
  unfold Braid.halfTwistPoints
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  split_ifs with h h'
  · rw [DiscTwist.rotate_of_le_half one_pos, hπ]
    · ring
    · rw [show Braid.slot j + 1 / 2 - 1 / 2 - (Braid.slot j + 1 / 2) = -(1 / 2) by ring, norm_neg]
      norm_num
  · rw [DiscTwist.rotate_of_le_half one_pos, hπ]
    · ring
    · rw [add_sub_cancel_left]
      norm_num
  · refine DiscTwist.rotate_of_le one_pos _ ?_
    rw [show Braid.slot k - (Braid.slot j + 1 / 2) = (((k : ℝ) - j - 1 / 2 : ℝ) : ℂ) by
      simp only [Braid.slot]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne h with hk | hk
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have : (j : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : (j : ℕ) + 2 ≤ k)
      rw [abs_of_nonneg (by linarith)]
      linarith

end Published3
