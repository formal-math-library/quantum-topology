/-
A function that depends on the sign of a continuous function without zeros is locally constant.
-/
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Locally constant functions from signs

* `Published2.LocalGauges.isLocallyConstant_ite_pos`: for a continuous function without zeros the
  function with one value where it is positive and another one elsewhere is locally constant.
-/

open Filter Topology

namespace Published2.LocalGauges

/-- For a continuous function without zeros the function with one value where it is positive and
another one elsewhere is locally constant. -/
theorem isLocallyConstant_ite_pos {S A R : Type*} [TopologicalSpace S] [TopologicalSpace R]
    [LinearOrder R] [OrderClosedTopology R] [Zero R] {f : S → R} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) (a b : A) :
    IsLocallyConstant fun x => if 0 < f x then a else b := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  rcases lt_or_gt_of_ne (h x) with hx | hx
  · filter_upwards [hf.continuousAt.eventually_lt_const hx] with y hy
    rw [if_neg hx.not_gt, if_neg hy.not_gt]
  · filter_upwards [hf.continuousAt.eventually_const_lt hx] with y hy
    rw [if_pos hx, if_pos hy]

end Published2.LocalGauges
