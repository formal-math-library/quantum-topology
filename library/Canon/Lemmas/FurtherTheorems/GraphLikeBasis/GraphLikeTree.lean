/-
Lollipop trees, and planar trees in genus zero.
-/
import Canon.FurtherTheorems.GraphLikeBasis

/-!
# Lollipop trees and planar trees

In genus zero no lollipop tree has univalent vertices: there is no loop from which a trunk could
part them.  The graph-like basis of a sphere with coloured points belongs to a planar tree.

## Main definition

* `FurtherTheorems.GraphLikeBasis.IsGraphLikeTree G loop`: a lollipop tree, in genus zero a planar
  tree.
-/

open WRT

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)

/-- The banded graph `G` is a lollipop tree, or a planar tree when `g = 0`: a graph with univalent
and trivalent vertices or with a single vertex onto which its surface, an open disc, retracts by
deformation. -/
def IsGraphLikeTree : Prop :=
  IsLollipopTree G loop ∨ g = 0 ∧ Nonempty (F ≃ₜ interior (Manifold3.discWithHoles 0)) ∧
    Topology.IsDeformationRetract G.support ∧
      (nV = 1 ∧ nE = 0 ∨ ∀ v, (G.halfEdges v).card = 3 ∨ (G.halfEdges v).card = 1)

end FurtherTheorems.GraphLikeBasis
