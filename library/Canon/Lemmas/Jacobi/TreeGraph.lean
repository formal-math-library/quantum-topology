import Canon.Lemmas.Jacobi.StateSumInsert
import Canon.Lemmas.Jacobi.StateSumValues

/-!
# Contraction of a tensor into a vertex of a diagram, and the tree with two vertices

The state sum of a diagram in which a graph with three legs is inserted at a vertex is the
contraction of the state sums of the graph into that vertex. The tree with two trivalent vertices
and four legs is connected.

## Main definitions

* `Jacobi.Diagram.contractAt`: the contraction of a tensor with three factors into a vertex.
* `Jacobi.Diagram.treeGraph`: the tree with two trivalent vertices and four legs.
-/

namespace Jacobi

namespace Diagram

section Tripod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The state sum of a tensor on the tripod is the tensor itself. -/
theorem stateSum_tripod (f : ι → ι → ι → R) (c : Fin 3 → ι) :
    tripod.stateSum f c = f (c 0) (c 1) (c 2) := by
  rw [stateSum_eq_sum_comp f tripod c tripodEdge (by decide) (by decide)]
  have h : ∀ k : Fin 3 → ι, (∀ l, k (tripodEdge (Sum.inr l)) = c l) ↔ k = c := fun k =>
    ⟨fun hk => funext hk, fun hk l => congrFun hk l⟩
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [vertexProd, Fintype.prod_unique]
  rfl

end Tripod

section Contract

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The contraction of a tensor with three factors into the vertex `v` of a diagram `D`: the sum
over the colourings of `D` of the product of the values of `F` at the other vertices and the
coefficient of the tensor at the colours of the three half-edges of `v`. -/
def contractAt (F : ι → ι → ι → K) {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (v : Fin n) (a : Fin m → ι) : ((Fin 3 → ι) → K) →ₗ[K] K :=
  ∑ col : HalfEdge (Fin n) (Fin m) → ι,
    if D.IsColoring col ∧ ∀ l, col (Sum.inr l) = a l then
      (∏ u : {u : Fin n // u ≠ v}, F (col (Sum.inl (u.1, 0))) (col (Sum.inl (u.1, 1)))
        (col (Sum.inl (u.1, 2)))) •
        LinearMap.proj (R := K) (φ := fun _ : Fin 3 → ι => K) (fun k => col (Sum.inl (v, k)))
    else 0

/-- The value of the contraction `contractAt`. -/
theorem contractAt_apply (F : ι → ι → ι → K) {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (v : Fin n) (a : Fin m → ι) (f : (Fin 3 → ι) → K) :
    contractAt F D v a f = ∑ col : HalfEdge (Fin n) (Fin m) → ι,
      if D.IsColoring col ∧ ∀ l, col (Sum.inr l) = a l then
        (∏ u : {u : Fin n // u ≠ v}, F (col (Sum.inl (u.1, 0))) (col (Sum.inl (u.1, 1)))
          (col (Sum.inl (u.1, 2)))) * f (fun k => col (Sum.inl (v, k)))
      else 0 := by
  unfold contractAt
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun col _ => ?_
  split_ifs
  · rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  · rw [LinearMap.zero_apply]

/-- Gluing. The state sum of `D` with a graph `E` inserted at the vertex `v` is the contraction
of the state sums of `E` into the vertex `v` of `D`. -/
theorem stateSum_replaceVertex_eq_contractAt {W : Type*} [Fintype W] [DecidableEq W]
    (F : ι → ι → ι → K) {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (v : Fin n)
    (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices) (a : Fin m → ι) :
    stateSum F (D.replaceVertex v E hE) a = contractAt F D v a (fun d => stateSum F E d) := by
  rw [stateSum_replaceVertex, contractAt_apply]
  refine Finset.sum_congr rfl fun col _ => ?_
  split_ifs <;> rfl

end Contract

section Tree

/-- The pairing of the tree with two trivalent vertices and four legs: the legs `0` and `1` are
joined to the first two half-edges of the vertex `0`, the legs `2` and `3` to the last two
half-edges of the vertex `1`, and the remaining half-edges of the two vertices to each other. -/
def treeFun : HalfEdge (Fin 2) (Fin 4) → HalfEdge (Fin 2) (Fin 4)
  | Sum.inl (v, i) =>
    if v = 0 then (if i = 0 then Sum.inr 0 else if i = 1 then Sum.inr 1 else Sum.inl (1, 0))
    else (if i = 0 then Sum.inl (0, 2) else if i = 1 then Sum.inr 2 else Sum.inr 3)
  | Sum.inr l =>
    if l = 0 then Sum.inl (0, 0) else if l = 1 then Sum.inl (0, 1)
    else if l = 2 then Sum.inl (1, 1) else Sum.inl (1, 2)

/-- The pairing of the tree is an involution. -/
theorem treeFun_involutive : Function.Involutive treeFun := by
  intro x; revert x; decide

/-- The tree with two trivalent vertices and four legs. -/
def treeGraph : Diagram (Fin 2) (Fin 4) where
  pair := treeFun_involutive.toPerm
  pair_pair := treeFun_involutive
  pair_ne := by decide

/-- The tree with two trivalent vertices is connected. -/
theorem treeGraph_connected : treeGraph.Connected := by
  have h01 : treeGraph.Linked (Sum.inl 0) (Sum.inl 1) :=
    Relation.ReflTransGen.single ⟨Sum.inl (0, 2), rfl, rfl⟩
  have key : ∀ a : Fin 2 ⊕ Fin 4, treeGraph.Linked (Sum.inl 0) a := by
    rintro (v | l)
    · fin_cases v
      · exact Linked.refl _ _
      · exact h01
    · fin_cases l
      · exact Relation.ReflTransGen.single ⟨Sum.inl (0, 0), rfl, rfl⟩
      · exact Relation.ReflTransGen.single ⟨Sum.inl (0, 1), rfl, rfl⟩
      · exact h01.trans (Relation.ReflTransGen.single ⟨Sum.inl (1, 1), rfl, rfl⟩)
      · exact h01.trans (Relation.ReflTransGen.single ⟨Sum.inl (1, 2), rfl, rfl⟩)
  exact ⟨⟨Sum.inl 0⟩, fun a b => (key a).symm.trans (key b)⟩

end Tree

end Diagram

end Jacobi
