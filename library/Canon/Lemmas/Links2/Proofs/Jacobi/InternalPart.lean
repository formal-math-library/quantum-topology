/-
The part of given internal degree of the space of uni-trivalent graphs in the two forms.
-/
import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Vertices
import Canon.Published2.LegPairing

/-!
# Graphs with a given number of trivalent vertices

Graphs with named legs modulo AS and IHX form the spaces `Jacobi.Space R L` and
`Canon.FiniteType.LeggedSpace R L`, which are isomorphic by the map that keeps every graph.  In both
spaces the graphs with exactly `d` trivalent vertices span a part, and these parts agree.

## Main statement

* `Published2.Links.InternalPart.map_legged_internalPart`: the parts of internal degree `d`.
-/

namespace Published2.Links.InternalPart

open Canon.FiniteType (LeggedGraph)
open Jacobi (Space Diagram)

variable (R L : Type) [CommRing R] [DecidableEq L] [Fintype L]

/-- The isomorphism of the spaces of graphs with named legs carries the official part of internal
degree `d` onto the part of the proofs with `d` vertices. -/
theorem map_legged_internalPart (d : ℕ) :
    (LegPairing.internalPart R L d).map (Space.legged R L).toLinearMap =
      LeggedGraph.vertexPart R L d := by
  have key : ∀ D : Diagram (Fin d) L,
      Space.legged R L (Space.of R d D) = LeggedGraph.cls R D.toLegged := fun D => by
    rw [← Diagram.cls_fin, Space.legged_cls]
  rw [LegPairing.internalPart, Space.trivalentPart, Submodule.map_span, LeggedGraph.vertexPart,
    ← Set.range_comp]
  refine congrArg _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨D, rfl⟩
    exact ⟨D.toLegged, (key D).symm⟩
  · rintro _ ⟨G, rfl⟩
    exact ⟨Diagram.ofLegged G, key _⟩

/-- A combination of graphs has internal degree `d` exactly when its image has `d` vertices. -/
theorem legged_mem_vertexPart_iff (d : ℕ) (x : Space R L) :
    Space.legged R L x ∈ LeggedGraph.vertexPart R L d ↔ x ∈ LegPairing.internalPart R L d := by
  rw [← map_legged_internalPart]
  exact (Space.legged R L).injective.mem_set_image

end Published2.Links.InternalPart
