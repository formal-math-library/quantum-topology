import Canon.Lemmas.Cluster.MutationFinite.Exceptional

/-!
# The arrows of the representatives of the exceptional types

The classification of the mutation-finite quivers works with one quiver `Cluster.Quiv.rep t` for
each exceptional type `t`, given by its list of arrows.  Without their directions the arrows are the
edges of the official diagram of the type.
-/

namespace Published3.Links.ExceptionalArrows

open Cluster Cluster.Quiv

/-- **The arrows of the representative** that join two vertices, in whichever direction, are as many
as the edges of the diagram between them. -/
theorem repArrows_agreement (t : ExceptionalType) :
    (Matrix.of fun i j : Fin t.rank => (repArrows t).count ((i : ℕ), (j : ℕ)) +
      (repArrows t).count ((j : ℕ), (i : ℕ))) = t.graph := by
  have h : ∀ i < t.rank, ∀ j < t.rank, (repArrows t).count (i, j) + (repArrows t).count (j, i) =
      t.edges.count (i, j) + t.edges.count (j, i) := by
    cases t <;> decide +kernel
  exact Matrix.ext fun i j => h i i.2 j j.2

end Published3.Links.ExceptionalArrows
