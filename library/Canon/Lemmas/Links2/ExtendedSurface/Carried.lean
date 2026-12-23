/-
Subspaces carried through equivalent bordisms.
-/
import Canon.Lemmas.CGP.CylinderPullLagrangian

/-!
# Subspaces carried through equivalent bordisms

Equivalent bordisms carry a subspace of the first real cohomology of one end to the same subspace
for the other end.  So the subspaces depend only on the morphism of the bordism category.

## Main results

* `Published2.ExtendedSurface.pushLagrangian_eq_of_equiv`
* `Published2.ExtendedSurface.pullLagrangian_eq_of_equiv`
-/

open AlgebraicTopology BordismB

namespace Published2.ExtendedSurface

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W W' : BordismB M N}

/-- Equivalent bordisms carry a subspace forwards to the same subspace. -/
theorem pushLagrangian_eq_of_equiv (h : W.Equiv W')
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    W.pushLagrangian L = W'.pushLagrangian L := by
  obtain ⟨ψ, hψ⟩ := h
  exact CGP.IsBordismEquiv.pushLagrangian_eq (e := ψ) hψ L

/-- Equivalent bordisms carry a subspace back to the same subspace. -/
theorem pullLagrangian_eq_of_equiv (h : W.Equiv W')
    (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    W.pullLagrangian L = W'.pullLagrangian L := by
  obtain ⟨ψ, hψ⟩ := h
  exact CGP.IsBordismEquiv.pullLagrangian_eq (e := ψ) hψ L

end Published2.ExtendedSurface
