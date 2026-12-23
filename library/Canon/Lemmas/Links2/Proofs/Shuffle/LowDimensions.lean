import Canon.Lemmas.Links2.Shuffle.Boundary
import Canon.Lemmas.SingularHomology.TupleProduct

/-!
# The products of edges and triangles are cross products

`TupleComplex` writes the product of an edge or a triangle with an edge or a triangle as an explicit
sum of lists of vertices.  The official cross product sums over all shuffles.  The two agree for all
vertices.

## Main results

* `Published2.Links.Shuffle.prodEdgeEdge_eq`
* `Published2.Links.Shuffle.prodEdgeTriangle_eq`
* `Published2.Links.Shuffle.prodTriangleEdge_eq`
* `Published2.Links.Shuffle.prodTriangleTriangle_eq`
-/

noncomputable section

open Finset ChainFactorization.EilenbergZilber TupleComplex Published2.Shuffle

namespace Published2.Links.Shuffle

variable {V W : Type*}

/-- The product of two edges is their official cross product. -/
theorem prodEdgeEdge_eq (v : Fin 2 → V) (w : Fin 2 → W) : prodEdgeEdge v w = crossProduct v w := by
  have h : (range (1 + 1)).powersetCard 1 = {{0}, {1}} := by decide
  rw [crossProduct_eq_sum, h, sum_pair (by decide), prodEdgeEdge, sub_eq_add_neg,
    ← Finsupp.single_neg]
  congr 2 <;> funext t <;> fin_cases t <;> rfl

/-- The product of an edge and a triangle is their official cross product. -/
theorem prodEdgeTriangle_eq (v : Fin 2 → V) (w : Fin 3 → W) :
    prodEdgeTriangle v w = crossProduct v w := by
  have h : (range (1 + 2)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  rw [crossProduct_eq_sum, h, sum_insert (by decide), sum_pair (by decide), prodEdgeTriangle,
    sub_eq_add_neg, ← Finsupp.single_neg, add_assoc]
  congr 3 <;> funext t <;> fin_cases t <;> rfl

/-- The product of a triangle and an edge is their official cross product. -/
theorem prodTriangleEdge_eq (v : Fin 3 → V) (w : Fin 2 → W) :
    prodTriangleEdge v w = crossProduct v w := by
  have h : (range (2 + 1)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
  rw [crossProduct_eq_sum, h, sum_insert (by decide), sum_pair (by decide), prodTriangleEdge,
    sub_eq_add_neg, ← Finsupp.single_neg, add_assoc]
  congr 3 <;> funext t <;> fin_cases t <;> rfl

/-- The product of two triangles is their official cross product. -/
theorem prodTriangleTriangle_eq (v : Fin 3 → V) (w : Fin 3 → W) :
    prodTriangleTriangle v w = crossProduct v w := by
  have h : (range (2 + 2)).powersetCard 2 = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
    decide
  rw [crossProduct_eq_sum, h, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide), prodTriangleTriangle]
  simp only [sub_eq_add_neg, ← Finsupp.single_neg, add_assoc]
  congr 6 <;> funext t <;> fin_cases t <;> rfl

end Published2.Links.Shuffle
