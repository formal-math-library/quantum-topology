import Canon.Lemmas.Links2.Proofs.Surface.SphereGraph
import Canon.Lemmas.Links2.Proofs.Surface.ThickVertices
import Canon.Published2.FatSphereGraph

/-!
# The point sets of graphs in the sphere with fat vertices

The point set `Canon.PropertyR.SphereGraph.carrier` of a graph of the proofs consists of the discs
of its vertices and of its edges.  It is the official point set of a graph with fat vertices.

## Main results

* `exists_carrier_eq`: the point set of every graph of the proofs is an official one.
* `exists_eq_carrier`: the official point sets of radius `1 / 2` are those of graphs of the proofs.
-/

open Set Metric

namespace Published2.Links.SphereGraph

variable {V D : Type*}

/-- The official point set is the graph with the discs of its vertices. -/
theorem carrier_eq_union (G : Surface.EmbeddedSphereGraph V D) {r : ℝ} (hr : 0 ≤ r) :
    FatSphereGraph.carrier G r = (⋃ v, G.chart v '' closedBall 0 r) ∪ G.carrier := by
  rw [FatSphereGraph.carrier, G.carrier_eq, ← union_assoc]
  refine congrArg (· ∪ _) (union_eq_left.2 ?_).symm
  rintro _ ⟨v, rfl⟩
  exact mem_iUnion.2 ⟨v, 0, mem_closedBall_self hr, rfl⟩

/-- **Point sets with fat vertices.**  The point set of a graph of the proofs is the official one of
a graph with the same vertices, darts, directions and rotation, with vertices of radius `1`.  The
coordinates about its vertices are those of the given graph, which reach beyond this radius. -/
theorem exists_carrier_eq (G : Canon.PropertyR.SphereGraph V D) :
    ∃ G' : Surface.EmbeddedSphereGraph V D, G'.chart = G.chart ∧ G'.base = G.base ∧
      (∀ d, (G'.direction d : ℂ) = G.point d) ∧ G'.flip = G.flip ∧ G'.rotation = G.rotation ∧
        G.carrier = FatSphereGraph.carrier G' 1 := by
  obtain ⟨G', h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := exists_embeddedSphereGraph G
  exact ⟨G', h₁, h₂, h₃, h₄, h₅, by rw [carrier_eq_union G' zero_le_one, h₁, h₆]⟩

/-- Every official graph, with vertices of radius `1 / 2`, has the point set of a graph of the
proofs with the same vertices, darts, directions and rotation. -/
theorem exists_eq_carrier (G : Surface.EmbeddedSphereGraph V D) :
    ∃ G' : Canon.PropertyR.SphereGraph V D, G'.base = G.base ∧
      (∀ d, G'.point d = G.direction d) ∧ G'.flip = G.flip ∧ G'.rotation = G.rotation ∧
        G'.carrier = FatSphereGraph.carrier G (1 / 2) := by
  obtain ⟨G', -, h₂, h₃, h₄, h₅, h₆, -⟩ := exists_sphereGraph G
  exact ⟨G', h₂, h₃, h₄, h₅, by rw [carrier_eq_union G (by norm_num), h₆]⟩

end Published2.Links.SphereGraph
