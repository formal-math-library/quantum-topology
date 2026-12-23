import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Sets.Opens

/-!
# The linking form of a disjoint union

Let a closed oriented manifold be the union of finitely many disjoint open subsets.  The sum of
the images of fundamental cycles of the pieces is a fundamental cycle, so linking values on the
pieces add up to a linking value on the manifold.  In degree one, every class is a sum of classes
of the connected components, which are open when the manifold is locally connected.
-/

open TopologicalSpace

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

variable {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]

/-- The open connected component with a given name. -/
@[reducible] def componentOpens (a : ConnectedComponents X) : Opens X :=
  ⟨ConnectedComponents.mk ⁻¹' {a}, by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent⟩

end FurtherProofs.DInvariant.AlgebraicTopology

end
