import Canon.Lemmas.Jacobi.Triangle

/-!
# The triangle with a triangle in place of a vertex

The graph obtained by inserting the triangle at a vertex of the triangle has five trivalent
vertices and three legs. Its class is the square of the class of the triangle in Vogel's `Λ`. The
weight system of the alternating tensor on three colours takes the value `1` on it, so that this
class does not vanish.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

section internal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]

/-- The state sum as a sum over the colourings of the internal edges: if `q` maps the half-edges
onto the disjoint union of a set `K` and the legs, every leg to itself, so that two half-edges
have the same image exactly when they are equal or partners, then the admissible colourings
with the colours `c` on the legs are the colourings of `K`. -/
theorem stateSum_eq_sum_internal {K : Type*} [Fintype K] [DecidableEq K] (f : ι → ι → ι → R)
    (D : Diagram V L) (c : L → ι) (q : HalfEdge V L → K ⊕ L) (hq : Function.Surjective q)
    (hq' : ∀ x y, q x = q y ↔ y = x ∨ y = D.pair x) (hl : ∀ l, q (Sum.inr l) = Sum.inr l) :
    stateSum f D c = ∑ k : K → ι, vertexProd f (Sum.elim k c ∘ q) := by
  rw [stateSum_eq_sum_comp f D c q hq hq',
    ← (Equiv.sumArrowEquivProdArrow K L ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single c]
  · rw [if_pos]
    · rfl
    · intro l
      rw [hl]
      rfl
  · intro d _ hd
    rw [if_neg]
    intro h
    refine hd (funext fun l => ?_)
    have h1 := h l
    rw [hl] at h1
    exact h1
  · intro h
    exact absurd (Finset.mem_univ c) h

end internal

/-- The pairing of the triangle with a triangle in place of its first vertex. -/
def triangleSquareFun : HalfEdge (Fin 5) (Fin 3) → HalfEdge (Fin 5) (Fin 3)
  | Sum.inl (v, i) =>
    ![![Sum.inr 0, Sum.inl (1, 2), Sum.inl (2, 1)],
      ![Sum.inl (3, 2), Sum.inl (2, 2), Sum.inl (0, 1)],
      ![Sum.inl (4, 1), Sum.inl (0, 2), Sum.inl (1, 1)],
      ![Sum.inr 1, Sum.inl (4, 2), Sum.inl (1, 0)],
      ![Sum.inr 2, Sum.inl (2, 0), Sum.inl (3, 1)]] v i
  | Sum.inr l => ![Sum.inl (0, 0), Sum.inl (3, 0), Sum.inl (4, 0)] l

/-- The pairing of the triangle with a triangle in place of its first vertex is an
involution. -/
theorem triangleSquareFun_involutive : Function.Involutive triangleSquareFun := by
  intro x; revert x; decide

/-- The triangle with a triangle in place of its first vertex: the vertices `0`, `1`, `2` form
the inserted triangle, with first half-edges on the leg `0` and on the vertices `3` and `4`; the
vertices `3` and `4`, joined by an edge, carry the legs `1` and `2`. -/
def triangleSquare : Diagram (Fin 5) (Fin 3) where
  pair := triangleSquareFun_involutive.toPerm
  pair_pair := triangleSquareFun_involutive
  pair_ne := by decide

/-- The vertices of the triangle with the triangle inserted at its first vertex, numbered: the
vertices of the inserted triangle keep their numbers and the other two vertices become `3`
and `4`. -/
def triangleSquareVertexEquiv : Fin 3 ⊕ {u : Fin 3 // u ≠ 0} ≃ Fin 5 where
  toFun := Sum.elim (Fin.castLE (by decide)) fun u => if (u : Fin 3) = 1 then 3 else 4
  invFun v := if h : (v : ℕ) < 3 then Sum.inl ⟨v, h⟩ else
    if (v : ℕ) = 3 then Sum.inr ⟨1, by decide⟩ else Sum.inr ⟨2, by decide⟩
  left_inv := by decide
  right_inv := by decide

/-- The triangle with the triangle inserted at its first vertex is `triangleSquare`. -/
theorem triangle_replaceVertex_triangle :
    (triangle.replaceVertex 0 triangle triangle_legsOnVertices).relabel triangleSquareVertexEquiv =
      triangleSquare := by
  have key : ∀ x : HalfEdge (Fin 5) (Fin 3),
      ((triangle.replaceVertex 0 triangle triangle_legsOnVertices).relabel
        triangleSquareVertexEquiv).pair x = triangleSquare.pair x := by
    decide
  exact Diagram.ext key

/-- The edges of `triangleSquare`, as a colouring of its half-edges: the six internal edges are
numbered and every leg is its own edge. -/
def triangleSquareEdge : HalfEdge (Fin 5) (Fin 3) → Fin 6 ⊕ Fin 3
  | Sum.inl (v, i) =>
    ![![Sum.inr 0, Sum.inl 0, Sum.inl 2], ![Sum.inl 3, Sum.inl 1, Sum.inl 0],
      ![Sum.inl 4, Sum.inl 2, Sum.inl 1], ![Sum.inr 1, Sum.inl 5, Sum.inl 3],
      ![Sum.inr 2, Sum.inl 4, Sum.inl 5]] v i
  | Sum.inr l => Sum.inr l

/-- The state sum of the alternating tensor on `triangleSquare` whose legs carry the colours
`0`, `1`, `2` in their order. -/
theorem stateSum_epsilonInt_triangleSquare :
    triangleSquare.stateSum epsilonInt (fun l : Fin 3 => l) = 1 := by
  rw [stateSum_eq_sum_internal epsilonInt triangleSquare _ triangleSquareEdge (by decide)
    (by decide) (by decide)]
  have h (k : Fin 6 → Fin 3) :
      vertexProd epsilonInt (Sum.elim k (fun l : Fin 3 => l) ∘ triangleSquareEdge) =
        epsilonInt 0 (k 0) (k 2) * epsilonInt (k 3) (k 1) (k 0) * epsilonInt (k 4) (k 2) (k 1) *
          epsilonInt 1 (k 5) (k 3) * epsilonInt 2 (k 4) (k 5) := Fin.prod_univ_five _
  simp only [h, sum_fin_succ_fun, sum_fin_zero_fun]
  change ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, epsilonInt 0 a c * epsilonInt d b a * epsilonInt e c b *
    epsilonInt 1 f d * epsilonInt 2 e f = 1
  decide

/-- The class of `triangleSquare` does not vanish over a nontrivial ring. -/
theorem cls_triangleSquare_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    triangleSquare.cls R ≠ 0 := by
  intro h
  have h1 := Space.epsilonWeight_cls R (fun l : Fin 3 => l) triangleSquare
  rw [h, map_zero, stateSum_epsilonInt_triangleSquare] at h1
  norm_num at h1

end Diagram

end Jacobi
