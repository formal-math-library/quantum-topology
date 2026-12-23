import Canon.Lemmas.Gauge.CylinderDecay.Fibre
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The adjoint of a rotation is its inverse

* `Gauge.CylinderDecay.IsRot.surjective`: a rotation is surjective.
* `Gauge.CylinderDecay.IsRot.star_mul_self`: the adjoint of a rotation is a left inverse.
* `Gauge.CylinderDecay.IsRot.self_mul_star`: the adjoint of a rotation is a right inverse.
-/

open scoped RealInnerProductSpace Topology
open Filter Set ContinuousLinearMap

noncomputable section

namespace Gauge.CylinderDecay

namespace IsRot

variable {L : Fib →L[ℝ] Fib}

/-- A rotation is surjective. -/
theorem surjective (h : IsRot L) : Function.Surjective L :=
  LinearMap.surjective_of_injective (f := L.toLinearMap) h.injective

/-- The adjoint of a rotation is a left inverse. -/
theorem star_mul_self (h : IsRot L) : star L * L = 1 := by
  ext v : 1
  refine ext_inner_right ℝ fun w => ?_
  simp [star_eq_adjoint, adjoint_inner_left, h.inner_map]

/-- The adjoint of a rotation is a right inverse. -/
theorem self_mul_star (h : IsRot L) : L * star L = 1 := by
  ext v : 1
  obtain ⟨u, rfl⟩ := h.surjective v
  simpa using congr(L ($(h.star_mul_self) u))

end IsRot

end Gauge.CylinderDecay

end
