/-
The cyclic order of points on the unit circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.PathConnected

/-!
# The cyclic order of points on the circle

The angle `Circle.angleDiff x y` from `x` to `y` determines the cyclic order. It is additive, and
the order does not change while points move along the circle without meeting.

## Main results

* `Circle.angleDiff_add_of_le`: the angle from `x` to `z` is the sum of the angles from `x` to `y`
  and from `y` to `z` if `y` comes first.
* `Circle.angleDiff_le_angleDiff_of_forall_ne`: the order of moving points.
-/

open Set Real

namespace Circle

variable {x y z : Circle}

theorem angleDiff_eq_of_exp_mul {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 2 * π) (h : exp r * x = y) :
    angleDiff x y = r :=
  exp_injOn_Ico (a := 0) (b := 2 * π) (by simp) ⟨angleDiff_nonneg _ _, angleDiff_lt_two_pi _ _⟩
    ⟨h0, h1⟩ (mul_right_cancel (exp_angleDiff_mul.trans h.symm))

theorem angleDiff_exp {α β : ℝ} (h0 : α ≤ β) (h1 : β < α + 2 * π) :
    angleDiff (exp α) (exp β) = β - α :=
  angleDiff_eq_of_exp_mul (by linarith) (by linarith) (by rw [← exp_add, sub_add_cancel])

theorem angleDiff_exp_of_lt {α β : ℝ} (h0 : β < α) (h1 : α ≤ β + 2 * π) :
    angleDiff (exp α) (exp β) = β + 2 * π - α := by
  rw [← exp_add_two_pi β, angleDiff_exp h1 (by linarith)]

theorem angleDiff_self (x : Circle) : angleDiff x x = 0 :=
  angleDiff_eq_of_exp_mul le_rfl two_pi_pos (by simp)

theorem angleDiff_left_injective (h : angleDiff x z = angleDiff y z) : x = y := by
  have h1 : exp (angleDiff y z) * x = exp (angleDiff y z) * y := by
    rw [exp_angleDiff_mul, ← h, exp_angleDiff_mul]
  exact mul_left_cancel h1

/-- The angle from `x` to `z` is the sum of those from `x` to `y` and from `y` to `z` if `y` comes
before `z`. -/
theorem angleDiff_add_of_le (h : angleDiff x y ≤ angleDiff x z) :
    angleDiff x y + angleDiff y z = angleDiff x z := by
  rw [angleDiff_eq_of_exp_mul (x := y) (y := z) (sub_nonneg.2 h), add_sub_cancel]
  · linarith [angleDiff_nonneg x y, angleDiff_lt_two_pi x z]
  · rw [exp_sub, div_mul_eq_mul_div, div_eq_iff_eq_mul, mul_comm _ y, mul_comm z]
    nth_rw 1 [← exp_angleDiff_mul (x := x) (y := y)]
    rw [mul_assoc, mul_comm x, exp_angleDiff_mul]

theorem angleDiff_le_comm (hxy : x ≠ y) (hzy : z ≠ y) :
    angleDiff x y ≤ angleDiff z y ↔ angleDiff y z ≤ angleDiff y x := by
  have h1 := angleDiff_add_angleDiff hxy
  have h2 := angleDiff_add_angleDiff hzy
  constructor <;> intro h <;> linarith

theorem angleDiff_eq_arg (h : x ≠ y) : angleDiff x y = Complex.arg (-(y / x) : Circle) + π := by
  have h1 : -(y / x) = exp (angleDiff x y - π) := by
    have h2 : exp π = -1 := Circle.ext (by simp)
    rw [exp_sub, h2, div_neg, div_one, neg_inj, div_eq_iff_eq_mul, exp_angleDiff_mul]
  rw [h1, arg_exp]
  · ring
  · have := angleDiff_pos h
    linarith
  · have := angleDiff_lt_two_pi x y
    linarith

section Moving

variable {X : Type*} [TopologicalSpace X] {u v w : X → Circle}

theorem continuous_angleDiff (hu : Continuous u) (hv : Continuous v) (h : ∀ t, u t ≠ v t) :
    Continuous fun t => angleDiff (u t) (v t) := by
  simp only [angleDiff_eq_arg (h _)]
  refine Continuous.add (continuous_iff_continuousAt.2 fun t => ?_) continuous_const
  refine (Complex.continuousAt_arg ?_).comp (continuous_subtype_val.comp (by fun_prop)).continuousAt
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun h' => h t ?_, coe_ne_zero _⟩
  have h1 := angleDiff_eq_arg (h t)
  have h2 := angleDiff_lt_two_pi (u t) (v t)
  rw [h', ← two_mul] at h1
  exact absurd h1 h2.ne

/-- While three points move along the circle without meeting, their cyclic order does not change. -/
theorem angleDiff_le_angleDiff_of_forall_ne [PreconnectedSpace X] (hu : Continuous u)
    (hv : Continuous v) (hw : Continuous w) (huv : ∀ t, u t ≠ v t) (huw : ∀ t, u t ≠ w t)
    (hvw : ∀ t, v t ≠ w t) {s t : X} (h : angleDiff (u s) (w s) ≤ angleDiff (v s) (w s)) :
    angleDiff (u t) (w t) ≤ angleDiff (v t) (w t) := by
  by_contra h'
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge
    ((continuous_angleDiff hu hw huw).sub (continuous_angleDiff hv hw hvw)) (c := 0)
    ⟨s, sub_nonpos.2 h⟩ ⟨t, sub_nonneg.2 (not_le.1 h').le⟩
  exact huv r (angleDiff_left_injective (sub_eq_zero.1 hr))

end Moving

end Circle
