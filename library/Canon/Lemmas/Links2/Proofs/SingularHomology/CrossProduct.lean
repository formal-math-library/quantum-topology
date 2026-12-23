import Canon.Lemmas.Links2.SingularHomology.CrossProduct
import Canon.Lemmas.SingularHomology.ChainProduct

/-!
# Products of singular chains in low degrees

The proofs multiply singular chains by templates, chains of tuples of pairs of points of standard
simplices. With the sum over the shuffles as a template this is the official cross product, in all
dimensions; the templates of the proofs for a vertex, an edge or a triangle are such sums.

## Main results

* `Published2.Links.CrossProduct.chainProduct_eq`: the product given by the sum over the shuffles.
* `Published2.Links.CrossProduct.vertexTriangle_eq`, `edgeEdge_eq`, `edgeTriangle_eq`: the products
  in low dimensions.
-/

noncomputable section

namespace Published2.Links.CrossProduct

open AlgebraicTopology CategoryTheory Finset Simplicial SingularSubdivision
open ChainFactorization.EilenbergZilber
open Published2.SingularHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q n : ℕ}

/-- A tuple of pairs of vertices, read through two simplices. -/
theorem prodReal_vertices (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋q⦌) (t : Fin (n + 1) → Fin (p + 1) × Fin (q + 1))
    (c : ℤ) :
    prodReal σ τ n (Finsupp.single (fun i => (vertices p (t i).1, vertices q (t i).2)) c) =
      readProduct ℤ σ τ n (Finsupp.single t c) := by
  rw [prodReal_single, readProduct_single]
  refine congrArg (Finsupp.single · c) (SingularSimplex.ext_toMap fun z => ?_)
  rw [SingularSimplex.toMap_ofMap]
  exact Prod.ext (congrArg (SingularSimplex.toMap σ) (map_eq_affine (Prod.fst ∘ t) z).symm)
    (congrArg (SingularSimplex.toMap τ) (map_eq_affine (Prod.snd ∘ t) z).symm)

/-- **The product given by the sum over the shuffles is the official cross product.** -/
theorem chainProduct_eq (h : p + q = n) :
    chainProduct (Shuffle.cross h (vertices p) (vertices q)) = crossTo ℤ X Y h := by
  refine chain_bilinear_ext fun σ τ => ?_
  rw [chainProduct_single, crossTo_single]
  refine congrArg ((1 * 1 : ℤ) • ·) ?_
  refine (congrArg (prodReal σ τ n) (cross_comp h id id (vertices p) (vertices q))).trans ?_
  generalize Shuffle.cross h (id : Fin (p + 1) → _) (id : Fin (q + 1) → _) = c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single t r =>
    rw [Finsupp.mapDomain_single]
    exact prodReal_vertices σ τ t r

/-- **A vertex times a triangle.** -/
theorem vertexTriangle_eq (a : singularChain X 0) (b : singularChain Y 2) :
    vertexTriangle a b = crossProduct ℤ 0 2 a b := by
  have h : Shuffle.cross (zero_add 2) (vertices 0) (vertices 2) =
      Finsupp.single (fun i => (vertices 0 0, vertices 2 i)) 1 := by
    rw [Shuffle.cross_eq_sum, powersetCard_zero, sum_singleton]
    refine (one_smul ℤ _).trans (congrArg (Finsupp.single · 1) (funext fun t => ?_))
    fin_cases t <;> rfl
  rw [vertexTriangle, ← h, chainProduct_eq]
  rfl

/-- **An edge times an edge.** -/
theorem edgeEdge_eq (a : singularChain X 1) (b : singularChain Y 1) :
    edgeEdge a b = crossProduct ℤ 1 1 a b := by
  have h : Shuffle.cross (one_add_one_eq_two) (vertices 1) (vertices 1) =
      TupleComplex.prodEdgeEdge (vertices 1) (vertices 1) := by
    rw [Shuffle.cross_eq_sum, show (range 2).powersetCard 1 = {{0}, {1}} by decide,
      sum_pair (by decide), show EZ.sgn 1 {0} = 1 from rfl, show EZ.sgn 1 {1} = -1 from rfl,
      one_smul, neg_one_smul, ← sub_eq_add_neg, TupleComplex.prodEdgeEdge]
    congr 2 <;> funext t <;> fin_cases t <;> rfl
  rw [edgeEdge, ← h, chainProduct_eq]
  rfl

/-- **An edge times a triangle.** -/
theorem edgeTriangle_eq (a : singularChain X 1) (b : singularChain Y 2) :
    edgeTriangle a b = crossProduct ℤ 1 2 a b := by
  have h : Shuffle.cross (show 1 + 2 = 3 from rfl) (vertices 1) (vertices 2) =
      TupleComplex.prodEdgeTriangle (vertices 1) (vertices 2) := by
    rw [Shuffle.cross_eq_sum, show (range 3).powersetCard 1 = {{0}, {1}, {2}} by decide,
      sum_insert (by decide), sum_pair (by decide), show EZ.sgn 1 {0} = 1 from rfl,
      show EZ.sgn 1 {1} = -1 from rfl, show EZ.sgn 1 {2} = 1 from rfl, one_smul, neg_one_smul,
      one_smul, ← add_assoc, ← sub_eq_add_neg, TupleComplex.prodEdgeTriangle]
    congr 3 <;> funext t <;> fin_cases t <;> rfl
  rw [edgeTriangle, ← h, chainProduct_eq]
  rfl

end Published2.Links.CrossProduct
