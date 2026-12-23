import Canon.Lemmas.LieSuper.SuperInsert
import Canon.Lemmas.LieSuper.SuperSchur
import Canon.Lemmas.Jacobi.TreeGraph

/-!
# Insertion at the two vertices of the tree

For a metrized Lie superalgebra, the tensor of the tree with two trivalent vertices and four legs
in which a diagram with three legs is put in place of a vertex: the state sum of the tree with
the vertex cut out is computed from the crossings of its edges, and the tensor of the inserted
diagram is contracted with the tensor of the bracket.

## Main results

* `Jacobi.Diagram.edgeWeight_eq_prod_filter`: the weight of a labelling as a product over the
  crossing pairs of edges and over the edges.
* `Jacobi.Diagram.cutSum_treeGraph`, `Jacobi.Diagram.cutSum_treeGraph_swap`: the state sums of
  the tree with a vertex cut out.
* `LieSuperalgebraB.tensorCoeff_replaceVertex_treeGraph`,
  `LieSuperalgebraB.tensorCoeff_replaceVertex_treeGraph_swap`: the tensor of the tree with a diagram in
  place of its first or of its second vertex.
-/

namespace Jacobi

namespace Diagram

open Function

section Filter

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The weight of a labelling of matched points as a product over the crossing pairs and over
the edges. -/
theorem edgeWeight_eq_prod_filter {H : Type*} [Fintype H] [DecidableEq H] {r : H → ℕ}
    (hr : Injective r) (π : Equiv.Perm H) (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x)
    (p : ι → ZMod 2) (Ω : ι → ι → R) (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (l : H → ι) :
    edgeWeight p Ω r π l =
      (∏ z ∈ (Finset.univ ×ˢ Finset.univ).filter (fun z : H × H => Crossing r π z.1 z.2),
        ksgn R (p (l z.1)) (p (l z.2))) *
      ∏ x ∈ Finset.univ.filter (fun x => r x < r (π x)), Ω (l x) (l (π x)) := by
  rw [edgeWeight_eq_crossSign_mul hr π hπ hπ' p Ω hΩ0 l, crossSign_eq_prod_crossFactor,
    Finset.prod_filter, Finset.prod_filter, Finset.prod_product]
  congr 1
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  unfold crossFactor ksgn
  by_cases hc : Crossing r π a b
  · simp [hc]
  · simp [hc]

end Filter

section Tree

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
  (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R)

/-- The second vertex of a diagram with two vertices. -/
def vertexOne : {u : Fin (1 + 1) // u ≠ 0} := ⟨1, by decide⟩

/-- The second vertex is the only vertex other than the first. -/
@[reducible] def uniqueVertexOne : Unique {u : Fin (1 + 1) // u ≠ 0} where
  default := vertexOne
  uniq := by
    rintro ⟨u, hu⟩
    apply Subtype.ext
    fin_cases u
    · exact absurd rfl hu
    · rfl

set_option maxRecDepth 100000 in
/-- The first ends of the edges of the tree with its first vertex cut out. -/
theorem filter_lt_treeGraph :
    (Finset.univ.filter fun x : Fin 3 ⊕ HalfEdge {u : Fin (1 + 1) // u ≠ 0} (Fin 4) =>
      rowD (rankX 1 4) x < rowD (rankX 1 4) (treeGraph.pairAt 0 x)) =
    {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr (Sum.inl (vertexOne, 1)),
      Sum.inr (Sum.inl (vertexOne, 2))} := by
  decide

set_option maxRecDepth 100000 in
/-- The crossing pairs of edges of the tree with its first vertex cut out. -/
theorem filter_crossing_treeGraph :
    ((Finset.univ ×ˢ Finset.univ).filter
      fun z : (Fin 3 ⊕ HalfEdge {u : Fin (1 + 1) // u ≠ 0} (Fin 4)) ×
          (Fin 3 ⊕ HalfEdge {u : Fin (1 + 1) // u ≠ 0} (Fin 4)) =>
        Crossing (rowD (rankX 1 4)) (treeGraph.pairAt 0) z.1 z.2) =
    {(Sum.inl 0, Sum.inl 1), (Sum.inl 0, Sum.inr (Sum.inl (vertexOne, 1))),
      (Sum.inl 0, Sum.inr (Sum.inl (vertexOne, 2))),
      (Sum.inl 1, Sum.inr (Sum.inl (vertexOne, 1))),
      (Sum.inl 1, Sum.inr (Sum.inl (vertexOne, 2))),
      (Sum.inr (Sum.inl (vertexOne, 1)), Sum.inr (Sum.inl (vertexOne, 2)))} := by
  decide

/-- The row of the half-edges of a diagram with its first vertex cut out has no repetitions. -/
theorem rowD_rankX_injective (n m : ℕ) : Injective (rowD (rankX n m)) := by
  intro x y h
  rcases x with i | b <;> rcases y with j | c <;> simp only [rowD, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · have := i.is_lt
    omega
  · have := j.is_lt
    omega
  · exact congrArg Sum.inr (rankX_injective n m (by omega))

/-- The state sum of the tree with its first vertex cut out. -/
theorem cutSum_treeGraph (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (a : Fin 4 → ι) (e : Fin 3 → ι) :
    cutSum p Ω F treeGraph 0 (rankX 1 4) a e =
      ∑ s : Fin 3 → ι,
        ksgn R (p (e 0)) (p (e 1)) * ksgn R (p (e 0)) (p (s 1)) * ksgn R (p (e 0)) (p (s 2)) *
          ksgn R (p (e 1)) (p (s 1)) * ksgn R (p (e 1)) (p (s 2)) *
          ksgn R (p (s 1)) (p (s 2)) *
          (Ω (e 0) (a 0) * Ω (e 1) (a 1) * Ω (e 2) (s 0) * Ω (s 1) (a 2) * Ω (s 2) (a 3)) *
          F (s 0) (s 1) (s 2) := by
  let _ := uniqueVertexOne
  rw [cutSum, ← Equiv.sum_comp (Equiv.arrowCongr
    (Equiv.uniqueProd (Fin 3) {u : Fin (1 + 1) // u ≠ 0}).symm (Equiv.refl ι))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.prod_unique, edgeWeight_eq_prod_filter (rowD_rankX_injective 1 4) _
    (treeGraph.pairAt_pairAt 0) (treeGraph.pairAt_ne 0) p Ω hΩ0, filter_lt_treeGraph,
    filter_crossing_treeGraph]
  have h0 : treeGraph.pairAt 0 (Sum.inl 0) = Sum.inr (Sum.inr 0) := by decide
  have h1 : treeGraph.pairAt 0 (Sum.inl 1) = Sum.inr (Sum.inr 1) := by decide
  have h2 : treeGraph.pairAt 0 (Sum.inl 2) = Sum.inr (Sum.inl (vertexOne, 0)) := by decide
  have h3 : treeGraph.pairAt 0 (Sum.inr (Sum.inl (vertexOne, 1))) = Sum.inr (Sum.inr 2) := by
    decide
  have h4 : treeGraph.pairAt 0 (Sum.inr (Sum.inl (vertexOne, 2))) = Sum.inr (Sum.inr 3) := by
    decide
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    h0, h1, h2, h3, h4]
  have hs : ∀ (u : {u : Fin (1 + 1) // u ≠ 0}) (k : Fin 3),
      (Equiv.arrowCongr (Equiv.uniqueProd (Fin 3) {u : Fin (1 + 1) // u ≠ 0}).symm
        (Equiv.refl ι)) s (u, k) = s k := fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, hs]
  ring

set_option maxRecDepth 100000 in
/-- The first ends of the edges of the tree with its second vertex cut out. -/
theorem filter_lt_treeGraph_swap :
    (Finset.univ.filter fun x : Fin 3 ⊕ HalfEdge {u : Fin (1 + 1) // u ≠ 0} (Fin 4) =>
      rowD (rankX 1 4) x <
        rowD (rankX 1 4) ((treeGraph.relabel (Equiv.swap 0 1)).pairAt 0 x)) =
    {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr (Sum.inl (vertexOne, 0)),
      Sum.inr (Sum.inl (vertexOne, 1))} := by
  decide

set_option maxRecDepth 100000 in
/-- The crossing pairs of edges of the tree with its second vertex cut out. -/
theorem filter_crossing_treeGraph_swap :
    ((Finset.univ ×ˢ Finset.univ).filter
      fun z : (Fin 3 ⊕ HalfEdge {u : Fin (1 + 1) // u ≠ 0} (Fin 4)) ×
          (Fin 3 ⊕ HalfEdge {u : Fin (1 + 1) // u ≠ 0} (Fin 4)) =>
        Crossing (rowD (rankX 1 4)) ((treeGraph.relabel (Equiv.swap 0 1)).pairAt 0) z.1 z.2) =
    {(Sum.inl 0, Sum.inl 1), (Sum.inl 0, Sum.inl 2),
      (Sum.inl 0, Sum.inr (Sum.inl (vertexOne, 0))),
      (Sum.inl 0, Sum.inr (Sum.inl (vertexOne, 1))),
      (Sum.inl 1, Sum.inl 2),
      (Sum.inr (Sum.inl (vertexOne, 0)), Sum.inr (Sum.inl (vertexOne, 1)))} := by
  decide

/-- The state sum of the tree with its second vertex cut out: the two vertices are exchanged
first. -/
theorem cutSum_treeGraph_swap (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (a : Fin 4 → ι)
    (e : Fin 3 → ι) :
    cutSum p Ω F (treeGraph.relabel (Equiv.swap 0 1)) 0 (rankX 1 4) a e =
      ∑ s : Fin 3 → ι,
        ksgn R (p (e 0)) (p (e 1)) * ksgn R (p (e 0)) (p (e 2)) * ksgn R (p (e 0)) (p (s 0)) *
          ksgn R (p (e 0)) (p (s 1)) * ksgn R (p (e 1)) (p (e 2)) *
          ksgn R (p (s 0)) (p (s 1)) *
          (Ω (e 0) (s 2) * Ω (e 1) (a 2) * Ω (e 2) (a 3) * Ω (s 0) (a 0) * Ω (s 1) (a 1)) *
          F (s 0) (s 1) (s 2) := by
  let _ := uniqueVertexOne
  rw [cutSum, ← Equiv.sum_comp (Equiv.arrowCongr
    (Equiv.uniqueProd (Fin 3) {u : Fin (1 + 1) // u ≠ 0}).symm (Equiv.refl ι))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.prod_unique, edgeWeight_eq_prod_filter (rowD_rankX_injective 1 4) _
    ((treeGraph.relabel (Equiv.swap 0 1)).pairAt_pairAt 0)
    ((treeGraph.relabel (Equiv.swap 0 1)).pairAt_ne 0) p Ω hΩ0, filter_lt_treeGraph_swap,
    filter_crossing_treeGraph_swap]
  have h0 : (treeGraph.relabel (Equiv.swap 0 1)).pairAt 0 (Sum.inl 0) =
      Sum.inr (Sum.inl (vertexOne, 2)) := by decide
  have h1 : (treeGraph.relabel (Equiv.swap 0 1)).pairAt 0 (Sum.inl 1) =
      Sum.inr (Sum.inr 2) := by decide
  have h2 : (treeGraph.relabel (Equiv.swap 0 1)).pairAt 0 (Sum.inl 2) =
      Sum.inr (Sum.inr 3) := by decide
  have h3 : (treeGraph.relabel (Equiv.swap 0 1)).pairAt 0 (Sum.inr (Sum.inl (vertexOne, 0))) =
      Sum.inr (Sum.inr 0) := by decide
  have h4 : (treeGraph.relabel (Equiv.swap 0 1)).pairAt 0 (Sum.inr (Sum.inl (vertexOne, 1))) =
      Sum.inr (Sum.inr 1) := by decide
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    h0, h1, h2, h3, h4]
  have hs : ∀ (u : {u : Fin (1 + 1) // u ≠ 0}) (k : Fin 3),
      (Equiv.arrowCongr (Equiv.uniqueProd (Fin 3) {u : Fin (1 + 1) // u ≠ 0}).symm
        (Equiv.refl ι)) s (u, k) = s k := fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, hs]
  ring

end Tree

section Contract

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
  (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R) (Bm : ι → ι → R)

omit [Fintype ι] in
/-- In a product of three coefficients `Ω`, which vanish between indices of different degrees,
the degrees of the first indices may be replaced by the degrees of the second ones. -/
theorem prod_mul_apply_degree (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (e x : Fin 3 → ι)
    (f : (Fin 3 → ZMod 2) → R) :
    (∏ i, Ω (e i) (x i)) * f (fun i => p (e i)) = (∏ i, Ω (e i) (x i)) * f (fun i => p (x i)) := by
  by_cases h : ∀ i, p (e i) = p (x i)
  · rw [funext h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hΩ0 _ _ hi), zero_mul, zero_mul]

/-- The contraction of a tensor into the first vertex of a diagram whose state sum with this
vertex cut out is a sum of products in which the three labels `e` of the cut half-edges enter
through three coefficients `Ω (e i) (x s i)` and through their degrees: the tensor is evaluated at
the indices `x s`. -/
theorem insertFunctional_eq_of_cutSum [DecidableEq ι] (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (hinv : ∀ i j, ∑ c, Bm i c * Ω c j = if i = j then 1 else 0) {n m : ℕ}
    (D : Diagram (Fin (n + 1)) (Fin m)) (a : Fin m → ι)
    (S : (Fin 3 → ZMod 2) → (Fin 3 → ι) → R) (x : (Fin 3 → ι) → Fin 3 → ι)
    (W : (Fin 3 → ι) → R)
    (hcut : ∀ e, cutSum p Ω F D 0 (rankX n m) a e =
      ∑ s, S (fun i => p (e i)) s * (∏ i, Ω (e i) (x s i)) * W s)
    (T : (Fin 3 → ι) → R) :
    insertFunctional p Ω F Bm D a T =
      ∑ s, ksgn R (p (x s 0)) (p (x s 1)) * ksgn R (p (x s 0)) (p (x s 2)) *
        ksgn R (p (x s 1)) (p (x s 2)) * S (fun i => p (x s i)) s * W s * T (x s) := by
  rw [insertFunctional_apply]
  simp only [hcut, Finset.mul_sum, Finset.sum_mul]
  have key : ∀ s c : Fin 3 → ι, ∑ e : Fin 3 → ι,
      ksgn R (p (e 0)) (p (e 1)) * ksgn R (p (e 0)) (p (e 2)) * ksgn R (p (e 1)) (p (e 2)) *
        (S (fun i => p (e i)) s * (∏ i, Ω (e i) (x s i)) * W s) * (∏ i, Bm (c i) (e i)) * T c =
      if c = x s then ksgn R (p (x s 0)) (p (x s 1)) * ksgn R (p (x s 0)) (p (x s 2)) *
        ksgn R (p (x s 1)) (p (x s 2)) * S (fun i => p (x s i)) s * W s * T (x s) else 0 := by
    intro s c
    have h1 : ∀ e : Fin 3 → ι,
        ksgn R (p (e 0)) (p (e 1)) * ksgn R (p (e 0)) (p (e 2)) * ksgn R (p (e 1)) (p (e 2)) *
          (S (fun i => p (e i)) s * (∏ i, Ω (e i) (x s i)) * W s) * (∏ i, Bm (c i) (e i)) * T c =
        (ksgn R (p (x s 0)) (p (x s 1)) * ksgn R (p (x s 0)) (p (x s 2)) *
          ksgn R (p (x s 1)) (p (x s 2)) * S (fun i => p (x s i)) s * W s * T c) *
          ((∏ i, Bm (c i) (e i)) * ∏ i, Ω (e i) (x s i)) := by
      intro e
      have h2 := prod_mul_apply_degree p Ω hΩ0 e (x s)
        (fun q => ksgn R (q 0) (q 1) * ksgn R (q 0) (q 2) * ksgn R (q 1) (q 2) * S q s)
      linear_combination (W s * (∏ i, Bm (c i) (e i)) * T c) * h2
    rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.mul_sum, sum_prod_mul_prod Bm Ω hinv c (x s)]
    split_ifs with hc
    · rw [hc, mul_one]
    · rw [mul_zero]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl fun c _ => key s c, Finset.sum_ite_eq']
  simp

/-- The contraction of a tensor into the first vertex of the tree. -/
theorem insertFunctional_treeGraph [DecidableEq ι] (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (hinv : ∀ i j, ∑ c, Bm i c * Ω c j = if i = j then 1 else 0) (a : Fin 4 → ι)
    (T : (Fin 3 → ι) → R) :
    insertFunctional p Ω F Bm treeGraph a T =
      ∑ s : Fin 3 → ι, ksgn R (p (a 0)) (p (a 1)) * ksgn R (p (a 0)) (p (s 0)) *
        ksgn R (p (a 1)) (p (s 0)) *
        (ksgn R (p (a 0)) (p (a 1)) * ksgn R (p (a 0)) (p (s 1)) * ksgn R (p (a 0)) (p (s 2)) *
          ksgn R (p (a 1)) (p (s 1)) * ksgn R (p (a 1)) (p (s 2)) * ksgn R (p (s 1)) (p (s 2))) *
        (Ω (s 1) (a 2) * Ω (s 2) (a 3) * F (s 0) (s 1) (s 2)) * T ![a 0, a 1, s 0] := by
  rw [insertFunctional_eq_of_cutSum p Ω F Bm hΩ0 hinv treeGraph a
    (fun q s => ksgn R (q 0) (q 1) * ksgn R (q 0) (p (s 1)) * ksgn R (q 0) (p (s 2)) *
      ksgn R (q 1) (p (s 1)) * ksgn R (q 1) (p (s 2)) * ksgn R (p (s 1)) (p (s 2)))
    (fun s => ![a 0, a 1, s 0]) (fun s => Ω (s 1) (a 2) * Ω (s 2) (a 3) * F (s 0) (s 1) (s 2))
    (fun e => by
      rw [cutSum_treeGraph p Ω F hΩ0]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- The contraction of a tensor into the second vertex of the tree. -/
theorem insertFunctional_treeGraph_swap [DecidableEq ι] (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (hinv : ∀ i j, ∑ c, Bm i c * Ω c j = if i = j then 1 else 0) (a : Fin 4 → ι)
    (T : (Fin 3 → ι) → R) :
    insertFunctional p Ω F Bm (treeGraph.relabel (Equiv.swap 0 1)) a T =
      ∑ s : Fin 3 → ι, ksgn R (p (s 2)) (p (a 2)) * ksgn R (p (s 2)) (p (a 3)) *
        ksgn R (p (a 2)) (p (a 3)) *
        (ksgn R (p (s 2)) (p (a 2)) * ksgn R (p (s 2)) (p (a 3)) * ksgn R (p (s 2)) (p (s 0)) *
          ksgn R (p (s 2)) (p (s 1)) * ksgn R (p (a 2)) (p (a 3)) * ksgn R (p (s 0)) (p (s 1))) *
        (Ω (s 0) (a 0) * Ω (s 1) (a 1) * F (s 0) (s 1) (s 2)) * T ![s 2, a 2, a 3] := by
  rw [insertFunctional_eq_of_cutSum p Ω F Bm hΩ0 hinv (treeGraph.relabel (Equiv.swap 0 1)) a
    (fun q s => ksgn R (q 0) (q 1) * ksgn R (q 0) (q 2) * ksgn R (q 0) (p (s 0)) *
      ksgn R (q 0) (p (s 1)) * ksgn R (q 1) (q 2) * ksgn R (p (s 0)) (p (s 1)))
    (fun s => ![s 2, a 2, a 3]) (fun s => Ω (s 0) (a 0) * Ω (s 1) (a 1) * F (s 0) (s 1) (s 2))
    (fun e => by
      rw [cutSum_treeGraph_swap p Ω F hΩ0]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

end Contract

end Diagram

end Jacobi

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}

omit [Fintype ι] in
/-- The matrix of the form is a left inverse of the matrix of the Casimir coefficients. -/
theorem sum_form_basis_mul_casimirMatrix [Fintype ι] (b : Module.Basis ι R L)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b B).det) (i j : ι) :
    ∑ c, B (b i) (b c) * casimirMatrix B b c j = if i = j then 1 else 0 := by
  have h1 := Matrix.mul_nonsing_inv (LinearMap.BilinForm.toMatrix b B) hG
  have h2 := congrFun (congrFun h1 i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  simpa [casimirMatrix, LinearMap.BilinForm.toMatrix_apply] using h2

/-- The sign of the contraction into the first vertex of the tree. -/
theorem ksgn_tree_zero (x₀ x₁ x₂ x₃ : ZMod 2) :
    ksgn R x₀ x₁ * ksgn R x₀ (x₂ + x₃) * ksgn R x₁ (x₂ + x₃) *
      (ksgn R x₀ x₁ * ksgn R x₀ x₂ * ksgn R x₀ x₃ * ksgn R x₁ x₂ * ksgn R x₁ x₃ *
        ksgn R x₂ x₃) = ksgn R x₂ x₃ := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h x₀ with rfl | rfl <;> rcases h x₁ with rfl | rfl <;> rcases h x₂ with rfl | rfl <;>
    rcases h x₃ with rfl | rfl <;> simp [ksgn]

/-- The sign of the contraction into the second vertex of the tree. -/
theorem ksgn_tree_one (x₀ x₁ x₂ x₃ : ZMod 2) :
    ksgn R (x₀ + x₁) x₂ * ksgn R (x₀ + x₁) x₃ * ksgn R x₂ x₃ *
      (ksgn R (x₀ + x₁) x₂ * ksgn R (x₀ + x₁) x₃ * ksgn R (x₀ + x₁) x₀ * ksgn R (x₀ + x₁) x₁ *
        ksgn R x₂ x₃ * ksgn R x₀ x₁) = -ksgn R (x₀ + 1) (x₁ + 1) := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h x₀ with rfl | rfl <;> rcases h x₁ with rfl | rfl <;> rcases h x₂ with rfl | rfl <;>
    rcases h x₃ with rfl | rfl <;> simp [ksgn, h11]

/-- Of three degrees that add up to zero, the first is the sum of the other two. -/
theorem eq_add_of_add_add_eq_zero {x y z : ZMod 2} (h : x + y + z = 0) : x = y + z := by
  revert x y z
  decide

/-- The tensor of the tree with a diagram `E` with three legs in place of its first vertex, as a
sum over three indices. -/
theorem tensorCoeff_replaceVertex_treeGraph_sum (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) {k : ℕ}
    (E : Diagram (Fin k) (Fin 3)) (hE : E.LegsOnVertices) (a : Fin 4 → ι) :
    g.tensorCoeff B b ((treeGraph.replaceVertex 0 E hE).relabel (insertEquiv k 1)) a =
      ksgn R (b.degree (a 2)) (b.degree (a 3)) * ∑ s : Fin 3 → ι,
        g.tensorCoeff B b E ![a 0, a 1, s 0] *
          -B (g.bracket (b.basis (s 0)) (b.basis (s 1))) (b.basis (s 2)) *
          casimirMatrix B b.basis (s 1) (a 2) * casimirMatrix B b.basis (s 2) (a 3) := by
  have hΩ0 : ∀ i j, b.degree i ≠ b.degree j → casimirMatrix B b.basis i j = 0 :=
    fun _ _ hij => casimirMatrix_eq_zero h b.mem_part hG hij
  rw [tensorCoeff_replaceVertex h b hG treeGraph (by decide) E hE a, tensorInsert,
    insertFunctional_treeGraph b.degree (casimirMatrix B b.basis) _ _ hΩ0
      (sum_form_basis_mul_casimirMatrix b.basis hG) a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : b.degree (s 1) = b.degree (a 2)
  · by_cases h2 : b.degree (s 2) = b.degree (a 3)
    · by_cases h3 : b.degree (s 0) + b.degree (s 1) + b.degree (s 2) = 0
      · have h4 := eq_add_of_add_add_eq_zero h3
        rw [h4, h1, h2, ksgn_tree_zero]
        ring
      · rw [structure_eq_zero h b.mem_part h3]
        ring
    · rw [hΩ0 _ _ h2]
      ring
  · rw [hΩ0 _ _ h1]
    ring

/-- The tensor of the tree, its two vertices exchanged, with a diagram `E` with three legs in
place of the second vertex, as a sum over three indices. -/
theorem tensorCoeff_replaceVertex_treeGraph_swap_sum (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) {k : ℕ}
    (E : Diagram (Fin k) (Fin 3)) (hE : E.LegsOnVertices) (a : Fin 4 → ι) :
    g.tensorCoeff B b
        (((treeGraph.relabel (Equiv.swap 0 1)).replaceVertex 0 E hE).relabel (insertEquiv k 1)) a =
      -ksgn R (b.degree (a 0) + 1) (b.degree (a 1) + 1) * ∑ s : Fin 3 → ι,
        g.tensorCoeff B b E ![s 2, a 2, a 3] *
          -B (g.bracket (b.basis (s 0)) (b.basis (s 1))) (b.basis (s 2)) *
          casimirMatrix B b.basis (s 0) (a 0) * casimirMatrix B b.basis (s 1) (a 1) := by
  have hΩ0 : ∀ i j, b.degree i ≠ b.degree j → casimirMatrix B b.basis i j = 0 :=
    fun _ _ hij => casimirMatrix_eq_zero h b.mem_part hG hij
  rw [tensorCoeff_replaceVertex h b hG (treeGraph.relabel (Equiv.swap 0 1)) (by decide) E hE a,
    tensorInsert,
    insertFunctional_treeGraph_swap b.degree (casimirMatrix B b.basis) _ _ hΩ0
      (sum_form_basis_mul_casimirMatrix b.basis hG) a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : b.degree (s 0) = b.degree (a 0)
  · by_cases h2 : b.degree (s 1) = b.degree (a 1)
    · by_cases h3 : b.degree (s 0) + b.degree (s 1) + b.degree (s 2) = 0
      · have h4 : b.degree (s 2) = b.degree (s 0) + b.degree (s 1) := by
          have h5 : ∀ x y z : ZMod 2, x + y + z = 0 → z = x + y := by decide
          exact h5 _ _ _ h3
        rw [h4, h1, h2, ksgn_tree_one]
        ring
      · rw [structure_eq_zero h b.mem_part h3]
        ring
    · rw [hΩ0 _ _ h2]
      ring
  · rw [hΩ0 _ _ h1]
    ring

omit [DecidableEq ι] in
/-- A sum over the functions on three points is a sum over three indices. -/
theorem sum_fin_three {M : Type*} [AddCommMonoid M] (f : ι → ι → ι → M) :
    ∑ s : Fin 3 → ι, f (s 0) (s 1) (s 2) = ∑ i, ∑ j, ∑ k, f i j k := by
  let e : (Fin 3 → ι) ≃ ι × ι × ι :=
    { toFun := fun s => (s 0, s 1, s 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun s => by
        funext i
        fin_cases i <;> rfl
      right_inv := fun t => rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- **Insertion at the first vertex of the tree.** The tensor of the tree with a diagram `E`
with three legs in place of its first vertex: the third index of the tensor of `E` is contracted
with the tensor of the bracket, whose other two indices are raised. -/
theorem tensorCoeff_replaceVertex_treeGraph (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) {k : ℕ}
    (E : Diagram (Fin k) (Fin 3)) (hE : E.LegsOnVertices) (a : Fin 4 → ι) :
    g.tensorCoeff B b ((treeGraph.replaceVertex 0 E hE).relabel (insertEquiv k 1)) a =
      ksgn R (b.degree (a 2)) (b.degree (a 3)) * ∑ e, g.tensorCoeff B b E ![a 0, a 1, e] *
        -B (g.bracket (b.basis e) (dualVec B b.basis (a 2))) (dualVec B b.basis (a 3)) := by
  rw [tensorCoeff_replaceVertex_treeGraph_sum h b hG E hE a,
    sum_fin_three fun i j k => g.tensorCoeff B b E ![a 0, a 1, i] *
      -B (g.bracket (b.basis i) (b.basis j)) (b.basis k) * casimirMatrix B b.basis j (a 2) *
      casimirMatrix B b.basis k (a 3)]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [form_bracket_dualVec_right, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Insertion at the second vertex of the tree.** The tensor of the tree, its two vertices
exchanged, with a diagram `E` with three legs in place of the second vertex: the first index of
the tensor of `E` is contracted with the tensor of the bracket, whose other two indices are
raised. -/
theorem tensorCoeff_replaceVertex_treeGraph_swap (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) {k : ℕ}
    (E : Diagram (Fin k) (Fin 3)) (hE : E.LegsOnVertices) (a : Fin 4 → ι) :
    g.tensorCoeff B b
        (((treeGraph.relabel (Equiv.swap 0 1)).replaceVertex 0 E hE).relabel (insertEquiv k 1)) a =
      -ksgn R (b.degree (a 0) + 1) (b.degree (a 1) + 1) * ∑ e,
        g.tensorCoeff B b E ![e, a 2, a 3] *
          -B (g.bracket (dualVec B b.basis (a 0)) (dualVec B b.basis (a 1))) (b.basis e) := by
  rw [tensorCoeff_replaceVertex_treeGraph_swap_sum h b hG E hE a,
    sum_fin_three fun i j k => g.tensorCoeff B b E ![k, a 2, a 3] *
      -B (g.bracket (b.basis i) (b.basis j)) (b.basis k) * casimirMatrix B b.basis i (a 0) *
      casimirMatrix B b.basis j (a 1)]
  congr 1
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm, form_bracket_dualVec_left, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end LieSuperalgebraB
