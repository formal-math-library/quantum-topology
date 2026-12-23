import Canon.Cluster.ExchangeMatrix
import Canon.Lemmas.Links2.Proofs.TriangleGluing.Surface
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.FlipPath
import Canon.Surface.IdealTriangulation.SkewAdjacency

/-!
# The principal matrix of a triangle gluing

For a set `M` of edges the proofs use the matrix `Canon.TriangleGluing.principalMatrix` of a
triangle gluing. It is the official principal part `Cluster.principalPart` of the skew-adjacency
matrix of the ideal triangulation, when the columns of this matrix are those of the edges in `M`.
This holds for all gluings of finitely many triangles and all finite sets of edges.
-/

namespace Published2.Links.TriangleGluing

variable {E F : Type*} [DecidableEq E] [Fintype F]

/-- The official skew-adjacency matrix of the surface glued from the triangles is the negative of
the skew adjacency matrix of the proofs. -/
theorem skewAdjacency_toSurface (G : Canon.TriangleGluing E F) (i j : E) :
    (toSurface G).skewAdjacency i j = -G.skewAdjacency i j := by
  rw [G.skewAdjacency_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Canon.TriangleGluing.faceSkew, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_sub]
  simp only [and_comm]
  rfl

/-- The principal matrix of a triangle gluing on a set `M` of edges is the official principal part
of the skew-adjacency matrix with the columns in `M`. -/
theorem principalMatrix_eq (G : Canon.TriangleGluing E F) (M : Finset E) :
    G.principalMatrix M = Cluster.principalPart (p := (· ∈ M))
      ((toSurface G).skewAdjacency.submatrix id Subtype.val) := by
  ext i j
  exact (skewAdjacency_toSurface G i j).symm

end Published2.Links.TriangleGluing
