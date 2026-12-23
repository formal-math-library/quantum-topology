import Canon.Lemmas.Links2.Proofs.Subfactor.TraceSpace
import Canon.Other.Proofs.Subfactor.BasicConstruction
import Canon.Published2.BasicConstruction

/-!
# The Jones projection of a subfactor

For a subfactor `N` of a II₁ factor `M` the closed subspace `L²(N)` of `L²(M)` and the projection
onto it are, in the proofs and officially, the same, for the trace of `M`.

## Main results

* `Published2.Links.Subfactor.map_l2Subspace`: the subspace `L²(N)`.
* `Published2.Links.Subfactor.l2Equiv_jonesProjection`: the Jones projection.
-/

open Canon FiniteVonNeumannAlgebra

universe u

namespace Published2.Links.Subfactor

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  (N : Canon.Subfactor M)

/-- The isomorphism of the Hilbert space `L²(M)` of the proofs with the official one carries the
closed subspace `L²(N)` of the proofs onto the official one. -/
theorem map_l2Subspace : N.l2Subspace.map (l2Equiv M).toLinearEquiv.toLinearMap =
    (traceState M).l2Subspace N.toStarSubalgebra := by
  refine SetLike.coe_injective ?_
  have h1 : ((N.l2Subspace.map (l2Equiv M).toLinearEquiv.toLinearMap : Submodule ℂ _) : Set _) =
      l2Equiv M '' closure (Set.range N.toL2Sub) := by
    rw [← N.l2Subspace_eq_closure]
    rfl
  rw [h1, TracialState.l2Subspace, Submodule.topologicalClosure_coe]
  refine ((l2Equiv M).toHomeomorph.image_closure _).trans (congrArg closure ?_)
  ext ξ
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, a.2, (l2Equiv_toL2 M a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨⟨a, ha⟩, rfl⟩, l2Equiv_toL2 M a⟩

/-- The isomorphism of the Hilbert space `L²(M)` of the proofs with the official one carries the
Jones projection of the proofs to the official one. -/
theorem l2Equiv_jonesProjection (ξ : L2 M) : l2Equiv M (N.jonesProjection ξ) =
    (traceState M).jonesProjection N.toStarSubalgebra (l2Equiv M ξ) := by
  simp only [TracialState.jonesProjection, ← map_l2Subspace]
  rw [Submodule.starProjection_map_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

end Published2.Links.Subfactor
