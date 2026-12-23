/-
The trees of free products in two versions.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.CoprodTree
import Canon.Lemmas.Links2.Proofs.Graph.FreeTree
import Canon.Published2.Graph.BassSerre

/-!
# The trees of free products

The proofs about words in free products construct the tree on which a free product acts, and the
tree of a free product with an infinite cyclic group as an HNN extension.  They are the published
Bass–Serre trees.

## Main results

* `Published2.Links.BassSerreTree.vertex_eq`
* `Published2.Links.BassSerreTree.ends_eq`
* `Published2.Links.BassSerreTree.tree_eq`
* `Published2.Links.BassSerreTree.hnnTree_eq`
-/

namespace Published2.Links.BassSerreTree

open Published2.BassSerreTree TreeSpelling

variable (A B : Type*) [Group A] [Group B]

/-- The vertices of the two trees of a free product are the same. -/
theorem vertex_eq : CoprodTree.Vertex A B = Vertex A B :=
  rfl

/-- The ends of the edges of the two trees of a free product are the same. -/
theorem ends_eq (g : Monoid.Coprod A B) :
    ends A B g = (CoprodTree.edgeEnds g false, CoprodTree.edgeEnds g true) :=
  rfl

/-- The two trees of a free product are the same graph. -/
theorem tree_eq : tree A B = Graph.ofEnds (CoprodTree.tree A B).ends :=
  rfl

/-- The two trees of the free product of a group with an infinite cyclic group, as an HNN extension,
are the same graph. -/
theorem hnnTree_eq : hnnTree A = Graph.ofEnds (CoprodInt.tree A).ends :=
  rfl

end Published2.Links.BassSerreTree
