/-
Edges and boundaries of squares of the cubical lattice as cubical chains.
-/
import Canon.Lemmas.Grid.CubicalTiles.Curve
import Canon.Lemmas.Links3.Proofs.Grid.CubicalSquares
import Canon.Published3.Topology.CubicalChain

/-!
# Edges and boundaries of squares as cubical chains

The proofs on grid diagrams write a chain of lattice edges as an antisymmetric function of the two
ends of an edge.  This is the function of the values of a cubical chain on the oriented edges
(`edgeValue`), which determines the chain.

* `edgeChain_eq_iff`: the function of an edge is that of the oriented edge.
* `boundary_eq`: the function of the boundary circle of a square is that of the boundary of the
  elementary square.
-/

open Grid.Cubical

namespace Published3.Links.CubicalChains

open ElementaryCube CubicalSquares

/-- The coordinates of a vertex of the lattice. -/
def point (v : Vertex) : Fin 3 → ℤ := ![v.x, v.y, v.z]

/-- Different vertices have different coordinates. -/
theorem point_injective : Function.Injective point := fun _ _ h =>
  Vertex.ext (congrFun h 0) (congrFun h 1) (congrFun h 2)

/-- The value of a cubical chain on the oriented edge from `u` to `v`: its coefficient at this
edge, with the sign of the direction, and zero if no edge joins the two points. -/
noncomputable def edgeValue (c : ElementaryCube 3 →₀ ℤ) (u v : Vertex) : ℤ :=
  c.sum fun Q n => n * orientedEdge (point u) (point v) Q

/-- The coefficients of an oriented edge. -/
theorem orientedEdge_apply {d : ℕ} (a b v : Fin d → ℤ) (i : Fin d) :
    orientedEdge a b ⟨v, {i}⟩ = (if a = v ∧ b = v + Pi.single i 1 then 1 else 0) -
      if b = v ∧ a = v + Pi.single i 1 then 1 else 0 := by
  classical
  have h : ∀ x y : Fin d → ℤ, ∀ j, (if y = x + Pi.single j 1 then
      Finsupp.single (⟨x, {j}⟩ : ElementaryCube d) (1 : ℤ) else 0) ⟨v, {i}⟩ =
      if j = i ∧ x = v ∧ y = v + Pi.single i 1 then 1 else 0 := by
    intro x y j
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, rfl, -⟩ := h2
      exact Finsupp.single_eq_same
    · refine Finsupp.single_eq_of_ne fun h => h2 ?_
      rw [ElementaryCube.mk.injEq, Finset.singleton_inj] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, h1⟩
    · obtain ⟨rfl, rfl, h3⟩ := h2
      exact absurd h3 h1
    · rfl
  rw [orientedEdge, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Finsupp.sub_apply, h, h]
    simp
  · intro j _ hj
    rw [Finsupp.sub_apply, h, h]
    simp [hj]
  · simp

private theorem orientedEdge_add_single {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    orientedEdge v (v + Pi.single i 1) = Finsupp.single ⟨v, {i}⟩ 1 := by
  classical
  have h : ∀ j, v ≠ v + Pi.single i 1 + Pi.single j 1 := by
    intro j h
    have := congrFun h i
    by_cases hij : i = j
    · subst hij
      simp at this
      omega
    · simp [Pi.single_eq_of_ne hij] at this
  rw [orientedEdge, Finset.sum_eq_single i]
  · simp [h]
  · intro j _ hj
    rw [if_neg, if_neg (h j), sub_zero]
    intro h
    have := congrFun (add_left_cancel h) i
    simp [Pi.single_eq_of_ne hj.symm] at this
  · simp

private theorem orientedEdge_swap {d : ℕ} (a b : Fin d → ℤ) :
    orientedEdge b a = -orientedEdge a b := by
  simp [orientedEdge]

/-- The vertices joined by an edge are those that differ by one in one coordinate. -/
theorem adjacent_iff {a b : Vertex} : Adjacent a b ↔
    ∃ i, point b = point a + Pi.single i 1 ∨ point a = point b + Pi.single i 1 := by
  have h : ∀ u v : Vertex, ∀ i, point v = point u + Pi.single i 1 ↔
      v.x = u.x + (if i = 0 then 1 else 0) ∧ v.y = u.y + (if i = 1 then 1 else 0) ∧
        v.z = u.z + if i = 2 then 1 else 0 := by
    intro u v i
    fin_cases i <;>
      simp [funext_iff, Fin.forall_fin_succ, point, Matrix.vecHead, Matrix.vecTail]
  simp only [h, Adjacent]
  constructor
  · intro h1
    by_cases hx : a.x = b.x
    · by_cases hy : a.y = b.y
      · exact ⟨2, by simp; omega⟩
      · exact ⟨1, by simp; omega⟩
    · exact ⟨0, by simp; omega⟩
  · rintro ⟨i, h1⟩
    fin_cases i <;> simp at h1 <;> omega

/-- The function of an edge is that of the oriented edge, for neighbouring vertices. -/
theorem edgeChain_eq {a b : Vertex} (h : Adjacent a b) (u v : Vertex) :
    edgeChain a b u v = edgeValue (orientedEdge (point a) (point b)) u v := by
  have key : ∀ a b : Vertex, ∀ i, point b = point a + Pi.single i 1 →
      edgeChain a b u v = edgeValue (orientedEdge (point a) (point b)) u v := by
    intro a b i hi
    rw [hi, orientedEdge_add_single, edgeValue, Finsupp.sum_single_index (by simp),
      one_mul, orientedEdge_apply, ← hi, edgeChain]
    simp only [point_injective.eq_iff]
    congr 2
    rw [and_comm]
  obtain ⟨i, hi | hi⟩ := adjacent_iff.1 h
  · exact key a b i hi
  · rw [edgeChain_swap, key b a i hi, orientedEdge_swap (point b), edgeValue,
      edgeValue, Finsupp.sum_neg_index (by simp)]
    simp [Finsupp.sum]

/-- **The function of an edge** is that of the oriented edge exactly when the two vertices are
neighbours, or equal. -/
theorem edgeChain_eq_iff {a b : Vertex} :
    (∀ u v, edgeChain a b u v = edgeValue (orientedEdge (point a) (point b)) u v) ↔
      Adjacent a b ∨ a = b := by
  constructor
  · intro h
    by_contra hab
    rw [not_or, adjacent_iff] at hab
    have h0 : orientedEdge (point a) (point b) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [if_neg fun hi => hab.1 ⟨i, Or.inl hi⟩, if_neg fun hi => hab.1 ⟨i, Or.inr hi⟩, sub_zero]
    have h1 := h a b
    rw [h0, edgeValue, Finsupp.sum_zero_index, edgeChain, if_pos ⟨rfl, rfl⟩,
      if_neg fun e => hab.2 e.1] at h1
    norm_num at h1
  · rintro (h | rfl) u v
    · exact edgeChain_eq h u v
    · rw [self_eq_neg.1 (orientedEdge_swap (point a) (point a)), edgeValue, Finsupp.sum_zero_index,
        edgeChain, sub_self]

/-- The values of a sum of chains. -/
theorem edgeValue_add (c c' : ElementaryCube 3 →₀ ℤ) (u v : Vertex) :
    edgeValue (c + c') u v = edgeValue c u v + edgeValue c' u v :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

/-- A chain of edges is determined by its values on the oriented edges. -/
theorem edgeValue_eq_apply (c : ElementaryCube 3 →₀ ℤ) {u v : Vertex} {i : Fin 3}
    (h : point v = point u + Pi.single i 1) : edgeValue c u v = c ⟨point u, {i}⟩ := by
  classical
  rw [edgeValue, h, orientedEdge_add_single]
  simp only [Finsupp.sum, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finsupp.mem_support_iff, ite_not]
  split_ifs with h0
  exacts [h0.symm, rfl]

/-- The boundary of a unit square runs once around it. -/
private theorem boundary_square {d : ℕ} (v : Fin d → ℤ) {i j : Fin d} (hij : i < j) :
    boundary (Finsupp.single ⟨v, {i, j}⟩ 1) =
      orientedEdge v (v + Pi.single i 1) +
        orientedEdge (v + Pi.single i 1) (v + Pi.single i 1 + Pi.single j 1) +
        orientedEdge (v + Pi.single i 1 + Pi.single j 1) (v + Pi.single j 1) +
        orientedEdge (v + Pi.single j 1) v := by
  have h0 : ({i, j} : Finset (Fin d)).filter (· < i) = ∅ := by
    rw [Finset.filter_insert, Finset.filter_singleton, if_neg (lt_irrefl i), if_neg hij.not_gt]
  have h1 : ({i, j} : Finset (Fin d)).filter (· < j) = {i} := by
    rw [Finset.filter_insert, Finset.filter_singleton, if_pos hij, if_neg (lt_irrefl j)]
    rfl
  have e0 : ({i, j} : Finset (Fin d)).erase i = {j} := Finset.erase_insert (by simp [hij.ne])
  have e1 : ({i, j} : Finset (Fin d)).erase j = {i} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simp [hij.ne'])]
  rw [orientedEdge_swap v, orientedEdge_swap (v + Pi.single j 1), add_right_comm v (Pi.single i 1),
    orientedEdge_add_single, orientedEdge_add_single, add_right_comm v (Pi.single j 1),
    orientedEdge_add_single, orientedEdge_add_single, boundary, Finsupp.linearCombination_single,
    one_smul, Finset.sum_pair hij.ne]
  simp only [h0, h1, face, e0, e1, Pi.single_zero, add_zero, Finset.card_empty, pow_zero, one_smul,
    Finset.card_singleton, pow_one, neg_smul]
  abel

/-- **The boundary circle of a square** has the function of the boundary of the elementary
square. -/
theorem boundary_eq (s : Square) (u v : Vertex) :
    s.boundary u v = edgeValue (boundary (Finsupp.single (toCube s) 1)) u v := by
  have key : ∀ i j : Fin 3, i < j → directions s.plane = {i, j} →
      point s.middle₁ = point s.base + Pi.single i 1 →
      point s.middle₂ = point s.base + Pi.single j 1 →
      point s.top = point s.base + Pi.single i 1 + Pi.single j 1 →
      s.boundary u v = edgeValue (boundary (Finsupp.single (toCube s) 1)) u v := by
    intro i j hij hd h1 h2 h3
    have e : toCube s = ⟨point s.base, {i, j}⟩ := by rw [← hd]; rfl
    rw [e, boundary_square _ hij, ← h3, ← h1, ← h2,
      edgeValue_add, edgeValue_add, edgeValue_add, ← edgeChain_eq, ← edgeChain_eq, ← edgeChain_eq,
      ← edgeChain_eq, Square.boundary]
    · exact adjacent_iff.2 ⟨j, Or.inr h2⟩
    · exact adjacent_iff.2 ⟨i, Or.inr (by rw [h3, h2, add_right_comm])⟩
    · exact adjacent_iff.2 ⟨j, Or.inl (by rw [h3, h1])⟩
    · exact adjacent_iff.2 ⟨i, Or.inl h1⟩
  obtain ⟨b, _ | _ | _⟩ := s
  · exact key 0 1 (by decide) rfl (by ext i; fin_cases i <;> simp [point, Square.middle₁])
      (by ext i; fin_cases i <;> simp [point, Square.middle₂])
      (by ext i; fin_cases i <;> simp [point, Square.top, Matrix.vecHead, Matrix.vecTail])
  · exact key 0 2 (by decide) rfl (by ext i; fin_cases i <;> simp [point, Square.middle₁])
      (by ext i; fin_cases i <;> simp [point, Square.middle₂])
      (by ext i; fin_cases i <;> simp [point, Square.top, Matrix.vecHead, Matrix.vecTail])
  · exact key 1 2 (by decide) rfl (by ext i; fin_cases i <;> simp [point, Square.middle₁])
      (by ext i; fin_cases i <;> simp [point, Square.middle₂])
      (by ext i; fin_cases i <;> simp [point, Square.top, Matrix.vecHead, Matrix.vecTail])

end Published3.Links.CubicalChains
