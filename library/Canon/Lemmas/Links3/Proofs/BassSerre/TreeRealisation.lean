/-
The realisations of a graph of groups on its tree agree.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.OwnTree
import Canon.Lemmas.Links3.BassSerre.IsoRealisation
import Canon.Lemmas.Links3.Proofs.BassSerre.Tree

/-!
# The realisation of a graph of groups on its tree

A graph of groups is realised by its group, which acts on the tree of the graph.  The realisation of
the proofs consists of a vertex over each vertex of the graph, an element of the group for each dart
and the inclusions of the vertex groups.  The isomorphisms of the trees and groups carry these data
to those of the official realisation.

## Main results

* `Published3.Links.GraphGroups.treeRealisation_correspond`.
-/

namespace Published3.Links.GraphGroups

open LowDimensionalTopology Published3.BassSerre

variable {K : Type} [Group K] {V D : Type} {Γ : GraphGroup K V D} {O : Set D}
  (hO : IsOrientation Γ O)

/-- **The realisation on the tree.**  The chosen vertices, the elements of the edges, run in both
directions, and the isomorphisms from the vertex groups to the stabilizers correspond. -/
theorem treeRealisation_correspond :
    (∀ v, vertexEquiv hO (Γ.treeRealisation.pos v) =
      (treeRealisation (Γ := graph hO) (isMaximalTree_tree hO)).vertex v) ∧
    (∀ x, groupEquiv hO (Γ.treeRealisation.elem (dart Γ x)) =
      (treeRealisation (Γ := graph hO) (isMaximalTree_tree hO)).letter x) ∧
    ∀ v g, groupEquiv hO (Γ.treeRealisation.incl v g) =
      (treeRealisation (Γ := graph hO) (isMaximalTree_tree hO)).vertexIso v g := by
  refine ⟨fun v => ?_, fun x => ?_, fun v g => groupEquiv_vert hO v g⟩
  · exact (vertexEquiv_mk hO v 1).trans (by rw [map_one]; rfl)
  · refine (groupEquiv_dart hO x).trans ?_
    obtain ⟨e, _ | _⟩ := x <;> rfl

end Published3.Links.GraphGroups
