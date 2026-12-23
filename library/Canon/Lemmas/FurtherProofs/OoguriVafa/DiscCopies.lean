/-
Copies of the disc on the toric brane.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Curve
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism

/-!
# Copies of the disc on the toric brane

## Main result

* `SkeinCount.ToricDisc.mem_reduced_of_isIsomorphic_bareDisc`: they have no closed components.
-/

open Canon.Models.CayleyDisc Set
open scoped Manifold

noncomputable section

namespace SkeinCount.ToricDisc

/-- A copy of the disc has no closed components. -/
theorem mem_reduced_of_isIsomorphic_bareDisc {u : BareMap (range torus)}
    (h : u.IsIsomorphic bareDisc) : u ∈ BareMap.reduced (range torus) := fun p => by
  obtain ⟨e, -, -⟩ := h
  have h1 : PreconnectedSpace Surface := inferInstance
  have : ConnectedSpace bareDisc.carrier := { h1 with toNonempty := ⟨discLoop 0⟩ }
  have := e.symm.surjective.connectedSpace e.symm.continuous
  refine ⟨e.symm (discLoop 0), PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ _, ?_⟩
  exact (BorderedRiemannSurface.apply_mem_boundary_iff e.symm _).2 (discLoop_mem_boundary 0)

end SkeinCount.ToricDisc
