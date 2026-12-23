import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.Links2.Proofs.PuncturedPlane.HalfTurn
import Canon.Other.Proofs.Lemmas.FactorizationHomology.HalfPlaneTuples

/-!
# The half turn of two neighbours in a tuple of points

The proofs move tuples of points of the upper half plane; the half turn of two neighbours runs from
the points `k + I` in one order to the same points in the order with the two exchanged. Without the
order, and moved by `1 - I`, it is the official loop of configurations of the half twist. With the
order, it is the motion of the punctures of the disc under the isotopy of twists from the identity
to the official half twist.

## Main results

* `Published2.Links.PuncturedPlane.configuration_halfTurn`: the half turn is the official loop
  `Braid.halfTwistLoop`.
* `Published2.Links.PuncturedPlane.halfTurn_eq_discChart`: the half turn is the motion of the
  punctures under the twists that lead to the official half twist `Braid.halfTwist`.
-/

noncomputable section

open Complex Metric
open Canon (HalfPlaneTuple)

namespace Published2.Links.PuncturedPlane

variable {r : ℕ}

/-- The unordered configuration of a tuple of points of the upper half plane, moved by `1 - I`. -/
def configuration (r : ℕ) : C(HalfPlaneTuple r, UnorderedConfigurationSpace (Fin r) ℂ) :=
  ⟨fun z => UnorderedConfigurationSpace.mk
      ⟨fun i => z.1 i + (1 - I), (add_left_injective (1 - I)).comp z.2.1⟩,
    UnorderedConfigurationSpace.continuous_mk.comp <| UnorderedConfigurationSpace.continuous_tuple
      fun i => ((continuous_apply i).comp continuous_subtype_val).add continuous_const⟩

/-- The points of the half turn are those of the official half twist, in the order of the start. -/
theorem halfTurn_apply_add (ν : Equiv.Perm (Fin r)) (m m' : Fin r) (hm : (m' : ℕ) = m + 1)
    (t : unitInterval) (i : Fin r) :
    (HalfPlaneTuple.halfTurn ν m m' hm t).1 i + (1 - I) =
      Braid.halfTwistPoints ⟨m, by omega⟩ t (ν.symm i) := by
  change HalfPlaneTuple.halfTurnPoint ν m m' t i + (1 - I) = _
  have h₁ : ν.symm i = m ↔ (ν.symm i : ℕ) = m := Fin.ext_iff
  have h₂ : ν.symm i = m' ↔ (ν.symm i : ℕ) = m + 1 := by rw [Fin.ext_iff, hm]
  simp only [HalfPlaneTuple.halfTurnPoint, Braid.halfTwistPoints, h₁, h₂,
    HalfPlaneTuple.halfTurnOffset, Braid.slot, ofReal_mul]
  split_ifs <;> ring

/-- **The half turn of two neighbours is the official half twist**, as a loop of unordered
configurations: forget the order of the points and move them by `1 - I`. -/
theorem configuration_halfTurn (ν : Equiv.Perm (Fin r)) (m m' : Fin r) (hm : (m' : ℕ) = m + 1)
    (t : unitInterval) :
    configuration r (HalfPlaneTuple.halfTurn ν m m' hm t) =
      Braid.halfTwistLoop ⟨m, by omega⟩ t :=
  UnorderedConfigurationSpace.mk_eq_mk_iff.2
    ⟨ν, funext fun i => by simp [halfTurn_apply_add]⟩

/-- The half turn of two neighbours is the motion of the punctures of the disc under the twists by
the angles from `0` to `π`, of which the last is the official half twist: at the time `t` the point
that started at `k + I` is over the image of the puncture `k`. -/
theorem halfTurn_eq_discChart (ν : Equiv.Perm (Fin r)) (m m' : Fin r) (hm : (m' : ℕ) = m + 1)
    (t : unitInterval) (i : Fin r) :
    (HalfPlaneTuple.halfTurn ν m m' hm t).1 i =
      discChart r (DiscTwist.rotate (Braid.standardMid r m) (2 / ((r : ℝ) + 1)) (t * Real.pi)
        (Braid.standardCoord r (ν.symm i))) + I := by
  have hn : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  change HalfPlaneTuple.halfTurnPoint ν m m' t i = _
  by_cases hj : (ν.symm i : ℕ) = m ∨ (ν.symm i : ℕ) = m + 1
  · have hr : ‖(Braid.standardCoord r (ν.symm i) : ℂ) - Braid.standardMid r m‖ ≤
        2 / ((r : ℝ) + 1) / 2 := by
      rw [Braid.norm_standardCoord_sub_standardMid, show 2 / ((r : ℝ) + 1) / 2 = 1 / (r + 1) by
        ring, div_le_div_iff_of_pos_right hn]
      rcases hj with h | h <;> rw [h] <;> norm_num
    have hc := discChart_sub r (DiscTwist.rotate (Braid.standardMid r m) (2 / ((r : ℝ) + 1))
      (t * Real.pi) (Braid.standardCoord r (ν.symm i))) (Braid.standardMid r m)
    rw [DiscTwist.rotate_of_le_half (by positivity) _ hr, add_sub_cancel_left, ← mul_assoc,
      ← discChart_sub, discChart_standardMid, discChart_standardCoord, sub_eq_iff_eq_add] at hc
    rw [DiscTwist.rotate_of_le_half (by positivity) _ hr, hc]
    have he : exp (((t : ℝ) * Real.pi : ℝ) * I) = exp ((Real.pi * (t : ℝ) : ℝ) * I) := by
      rw [mul_comm (t : ℝ)]
    rcases hj with h | h
    · rw [HalfPlaneTuple.halfTurnPoint, if_pos (Fin.ext h), HalfPlaneTuple.halfTurnOffset, he, h,
        Canon.AxisPunctures.centre]
      push_cast
      ring
    · rw [HalfPlaneTuple.halfTurnPoint, if_neg (fun e => by simp [e] at h),
        if_pos (Fin.ext (h.trans hm.symm)), HalfPlaneTuple.halfTurnOffset, he, h,
        Canon.AxisPunctures.centre]
      push_cast
      ring
  · push Not at hj
    rw [Braid.rotate_standardCoord_of_ne r hj.1 hj.2 (by positivity) (Braid.two_div_le_three_div r),
      discChart_standardCoord, HalfPlaneTuple.halfTurnPoint, if_neg (fun e => hj.1 (by rw [e])),
      if_neg (fun e => hj.2 (by rw [e, hm]))]

/-- The last of these twists is the official half twist. -/
theorem halfTwist_apply (i : Fin (r - 1)) (z : closedBall (0 : ℂ) 1) :
    ((Braid.halfTwist r i).1 z : ℂ) = DiscTwist.rotate (Braid.standardMid r i) (2 / ((r : ℝ) + 1))
      ((1 : unitInterval) * Real.pi) z := by
  rw [Set.Icc.coe_one, one_mul]
  rfl

end Published2.Links.PuncturedPlane
