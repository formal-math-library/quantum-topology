import Canon.Lemmas.Cluster.MutationClass.Exceptional

/-!
# The edge lists of the exceptional quivers

The computation of the mutation classes lists the edges of the eleven exceptional diagrams with
their multiplicities.  The diagram of each list, the symmetric matrix of the numbers of edges
between two vertices, is the official diagram `Cluster.ExceptionalType.graph` of its type.
-/

namespace Published3.Links.ExceptionalEdges

open Cluster Cluster.MutationClass

/-- The diagram of a list of edges with multiplicities: the numbers of edges between the vertices.
-/
def diagram {m : ℕ} (es : List Arc) : Matrix (Fin m) (Fin m) ℕ :=
  Matrix.of fun i j => count es i j + count es j i

/-- Two diagrams agree when the numbers of edges between the first vertices do. -/
theorem diagram_eq {t : ExceptionalType} {es : List Arc}
    (h : ∀ i < t.rank, ∀ j < t.rank,
      count es i j + count es j i = t.edges.count (i, j) + t.edges.count (j, i)) :
    diagram es = t.graph :=
  Matrix.ext fun i j => h i i.2 j j.2

/-- **The edges of the elliptic diagrams** `E₆^(1,1)`, `E₇^(1,1)`, `E₈^(1,1)`. -/
theorem ellipticEdges_agreement :
    diagram ellipticE6Edges = ExceptionalType.ellipticE₆.graph ∧
      diagram ellipticE7Edges = ExceptionalType.ellipticE₇.graph ∧
      diagram ellipticE8Edges = ExceptionalType.ellipticE₈.graph :=
  ⟨diagram_eq (by decide +kernel), diagram_eq (by decide +kernel), diagram_eq (by decide +kernel)⟩

/-- **The edges of the diagrams of Derksen and Owen**, `X₆` and `X₇`. -/
theorem derksenOwenEdges_agreement :
    diagram x6Edges = ExceptionalType.X₆.graph ∧ diagram x7Edges = ExceptionalType.X₇.graph :=
  ⟨diagram_eq (by decide +kernel), diagram_eq (by decide +kernel)⟩

/-- **The edges of the Dynkin diagrams** `E₆`, `E₇`, `E₈`. -/
theorem dynkinEdges_agreement :
    diagram e6Edges = ExceptionalType.E₆.graph ∧ diagram e7Edges = ExceptionalType.E₇.graph ∧
      diagram e8Edges = ExceptionalType.E₈.graph :=
  ⟨diagram_eq (by decide +kernel), diagram_eq (by decide +kernel), diagram_eq (by decide +kernel)⟩

/-- **The edges of the affine diagrams** `Ẽ₆`, `Ẽ₇`, `Ẽ₈`. -/
theorem affineEdges_agreement :
    diagram affineE6Edges = ExceptionalType.affineE₆.graph ∧
      diagram affineE7Edges = ExceptionalType.affineE₇.graph ∧
      diagram affineE8Edges = ExceptionalType.affineE₈.graph :=
  ⟨diagram_eq (by decide +kernel), diagram_eq (by decide +kernel), diagram_eq (by decide +kernel)⟩

end Published3.Links.ExceptionalEdges
