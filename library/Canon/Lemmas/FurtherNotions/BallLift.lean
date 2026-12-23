/-
Homeomorphisms of the unit ball that move the centre and fix the sphere.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lifting the centre of the ball

For a vector `v` with `‖v‖ < 1` the map `x ↦ x + (1 - ‖x‖) • v` carries the closed unit ball
bijectively onto itself. It fixes the sphere, moves the centre to `v`, and carries each segment
from the centre to a point of the sphere onto the segment from `v` to that point. So it carries a
flat disc through the centre onto a cone.

## Main definitions and results

* `FurtherNotions.BallLift.lift`: the map.
* `FurtherNotions.BallLift.homeomorph`: the homeomorphism of the closed unit ball.
* `FurtherNotions.BallLift.exists_inverse`: its inverse, continuous on the ball.
-/

open Metric Set

noncomputable section

namespace FurtherNotions.BallLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v x : E}

/-- The map that moves the centre of the unit ball to `v` and fixes the unit sphere. -/
def lift (v x : E) : E := x + (1 - ‖x‖) • v

/-- The map is continuous in both arguments. -/
theorem continuous_lift : Continuous fun p : E × E => lift p.1 p.2 := by
  unfold lift
  fun_prop

/-- Points of the sphere are fixed. -/
theorem lift_of_norm_eq (hx : ‖x‖ = 1) : lift v x = x := by simp [lift, hx]

/-- Nothing moves for `v = 0`. -/
@[simp] theorem lift_zero_left : lift 0 x = x := by simp [lift]

/-- The map is injective. -/
theorem injective_lift (hv : ‖v‖ < 1) : Function.Injective (lift v) := fun x y h => by
  have h1 : x - y = (‖x‖ - ‖y‖) • v := by
    have h2 : x - y = (1 - ‖y‖) • v - (1 - ‖x‖) • v := by
      rw [sub_eq_sub_iff_add_eq_add]
      exact (show x + (1 - ‖x‖) • v = y + (1 - ‖y‖) • v from h).trans (add_comm _ _)
    rw [h2, ← sub_smul]
    congr 1
    ring
  have h2 := congrArg norm h1
  rw [norm_smul, Real.norm_eq_abs] at h2
  have h3 := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y) (norm_nonneg v)
  refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (le_of_not_gt fun h4 => ?_) (norm_nonneg _)))
  nlinarith

/-- The ball is mapped to itself. -/
theorem mapsTo_lift (hv : ‖v‖ < 1) : MapsTo (lift v) (closedBall 0 1) (closedBall 0 1) :=
  fun x hx => by
  rw [mem_closedBall_zero_iff] at hx ⊢
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith

/-- The ball is mapped onto itself. -/
theorem surjOn_lift : SurjOn (lift v) (closedBall 0 1) (closedBall 0 1) := fun y hy => by
  rw [mem_closedBall_zero_iff] at hy
  have hc : ContinuousOn (fun s : ℝ => s - 1 + ‖y - s • v‖) (Icc 0 1) := by fun_prop
  obtain ⟨s, hs, h⟩ := intermediate_value_Icc zero_le_one hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hy, by simp⟩)
  have hn : ‖y - s • v‖ = 1 - s := by linarith
  exact ⟨y - s • v, mem_closedBall_zero_iff.2 (by linarith [hs.1]), by
    rw [lift, hn, sub_sub_cancel, sub_add_cancel]⟩

/-- The map as a homeomorphism of the closed unit ball. -/
def homeomorph [ProperSpace E] (v : E) (hv : ‖v‖ < 1) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 :=
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun x : closedBall (0 : E) 1 => (⟨lift v x, mapsTo_lift hv x.2⟩ : closedBall (0 : E) 1))
    ⟨fun _ _ h => Subtype.ext (injective_lift hv (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, h⟩ := surjOn_lift y.2
      exact ⟨⟨x, hx⟩, Subtype.ext h⟩⟩)
    (Continuous.subtype_mk
      (continuous_lift.comp (continuous_const.prodMk continuous_subtype_val)) _)

/-- The values of the homeomorphism. -/
@[simp] theorem coe_homeomorph [ProperSpace E] (hv : ‖v‖ < 1) (x : closedBall (0 : E) 1) :
    (homeomorph v hv x : E) = lift v x := rfl

/-- The inverse, as a map of the whole space. -/
theorem exists_inverse [ProperSpace E] (hv : ‖v‖ < 1) :
    ∃ φ : E → E, ContinuousOn φ (closedBall 0 1) ∧ MapsTo φ (closedBall 0 1) (closedBall 0 1) ∧
      ∀ x ∈ closedBall (0 : E) 1, φ (lift v x) = x ∧ lift v (φ x) = x := by
  classical
  let φ : E → E := fun x =>
    if h : x ∈ closedBall (0 : E) 1 then (homeomorph v hv).symm ⟨x, h⟩ else x
  have hφ : ∀ x (h : x ∈ closedBall (0 : E) 1), φ x = (homeomorph v hv).symm ⟨x, h⟩ :=
    fun x h => dif_pos h
  refine ⟨φ, ?_, fun x hx => hφ x hx ▸ Subtype.coe_prop _, fun x hx => ⟨?_, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (homeomorph v hv).symm.continuous).congr fun x =>
      (hφ x x.2).symm
  · rw [hφ _ (mapsTo_lift hv hx)]
    exact congrArg Subtype.val ((homeomorph v hv).symm_apply_apply ⟨x, hx⟩)
  · rw [hφ x hx, ← coe_homeomorph hv, Homeomorph.apply_symm_apply]

end FurtherNotions.BallLift

end
