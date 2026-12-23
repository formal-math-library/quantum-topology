/-
The arrows of a triangulated triangle, read on weights of vertices.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideIso
import Canon.Published3.Cluster.TriangleQuiver

/-!
# The arrows of a triangulated triangle

In the proofs about Donaldson-Thomas transformations the vertices of an `m`-triangulated triangle
are given by weights (`Cluster.TriangleVertex`).  This file compares the arrows inside the triangle
and along its sides on these vertices with those of `Published3.triangleExchange` and
`Published3.sideExchange`.

## Main results

* `Published3.Links.TriangleQuiver.innerArrows_eq`: the arrows inside the triangle.
* `Published3.Links.TriangleQuiver.sideArrow_eq`: the arrows along a side.
-/

open GarsideBaxter.DonaldsonThomas

namespace Published3.Links.TriangleQuiver

/-- The arrows inside the triangle are those of its exchange matrix. -/
theorem innerArrows_eq (m : ℕ) :
    innerArrows m = (Published3.triangleExchange m).submatrix (toSmallVertexEquiv m)
      (toSmallVertexEquiv m) :=
  rfl

/-- The arrows along the side `k` are those of the exchange matrix of this side. -/
theorem sideArrow_eq {m : ℕ} (k : Fin 3) (p r : Cluster.TriangleVertex m) :
    sideArrow k p r =
      Published3.sideExchange m k (toSmallVertexEquiv m p) (toSmallVertexEquiv m r) := by
  have hw : ∀ (q : Cluster.TriangleVertex m) (k : Fin 3),
      ((toSmallVertexEquiv m q).1 k : ℕ) = Cluster.faceWeight q k :=
    fun q k => by fin_cases k <;> rfl
  have := sum_faceWeight p k
  have := sum_faceWeight r k
  simp only [Published3.sideExchange, Matrix.of_apply, Surface.SmallVertex.IsArrow, hw, sideArrow]
  split_ifs <;> omega

end Published3.Links.TriangleQuiver
