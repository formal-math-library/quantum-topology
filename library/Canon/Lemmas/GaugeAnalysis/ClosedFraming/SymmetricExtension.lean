/-
Extensions of symmetric operators to the completion.
-/
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Extensions of symmetric operators to the completion

* `FarTopology.InstantonClosed.Cylinder.inner_extension`: the extension of a symmetric operator to
  the completion is symmetric.
-/

open Module UniformSpace
open scoped RealInnerProductSpace

namespace FarTopology.InstantonClosed.Cylinder

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The extension of a symmetric operator is symmetric. -/
theorem inner_extension {P : End ℝ S} {L : Completion S →L[ℝ] Completion S}
    (hL : ∀ u : S, L u = (P u : Completion S)) (hP : P.IsSymmetric) (x y : Completion S) :
    ⟪L x, y⟫ = ⟪x, L y⟫ := by
  revert y
  refine fun y => Completion.induction_on₂ x y ?_ fun u v => ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [hL, hL, Completion.inner_coe, Completion.inner_coe, hP]

end FarTopology.InstantonClosed.Cylinder
