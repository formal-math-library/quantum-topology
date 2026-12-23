import Canon.Lemmas.Jacobi.TreeWord

/-!
# A tree has two more legs than trivalent vertices

The reading of a tree from one of its half-edges meets one more leg than trivalent vertices; the
readings through the two halves of an edge meet every leg and every trivalent vertex once. So a
tree with `n + 1` legs has `n - 1` trivalent vertices, and its degree, half the number of all
vertices, is `n`.
-/

namespace Jacobi

namespace Diagram

variable {V L : Type*}

/-- The trivalent vertices met by the reading through `x` to the depth `n`, with multiplicity. -/
def nodes (D : Diagram V L) : ℕ → HalfEdge V L → Multiset V
  | 0, _ => 0
  | n + 1, x =>
    match D.pair x with
    | Sum.inr _ => 0
    | Sum.inl (v, i) => {v} + nodes D n (Sum.inl (v, i + 1)) + nodes D n (Sum.inl (v, i + 2))

theorem nodes_succ_of_inr (D : Diagram V L) {x : HalfEdge V L} {l : L} (n : ℕ)
    (h : D.pair x = Sum.inr l) : D.nodes (n + 1) x = 0 := by
  unfold nodes
  rw [h]

theorem nodes_succ_of_inl (D : Diagram V L) {x : HalfEdge V L} {v : V} {i : Fin 3} (n : ℕ)
    (h : D.pair x = Sum.inl (v, i)) :
    D.nodes (n + 1) x =
      {v} + D.nodes n (Sum.inl (v, i + 1)) + D.nodes n (Sum.inl (v, i + 2)) := by
  conv_lhs => unfold nodes
  rw [h]

/-- A complete reading meets one more leg than trivalent vertices. -/
theorem card_leaves_eq_card_nodes_add_one (D : Diagram V L) (n : ℕ) (x : HalfEdge V L)
    (h : D.Reads n x) :
    Multiset.card (D.leaves n x) = Multiset.card (D.nodes n x) + 1 := by
  induction n generalizing x with
  | zero => exact absurd h (by unfold Reads; exact not_false)
  | succ n ih =>
    rcases hx : D.pair x with ⟨v, i⟩ | l
    · rw [reads_succ_iff_of_inl _ hx] at h
      rw [leaves_succ_of_inl D n hx, nodes_succ_of_inl D n hx, Multiset.card_add,
        Multiset.card_add, Multiset.card_add, Multiset.card_singleton, ih _ h.1, ih _ h.2]
      omega
    · rw [leaves_succ_of_inr D n hx, nodes_succ_of_inr D n hx, Multiset.card_singleton,
        Multiset.card_zero]

/-- Once the reading is complete, its trivalent vertices do not change with the depth. -/
theorem nodes_eq_of_reads (D : Diagram V L) {n m : ℕ} {x : HalfEdge V L}
    (h : D.Reads n x) (hnm : n ≤ m) : D.nodes m x = D.nodes n x := by
  induction n generalizing m x with
  | zero => exact absurd h (by unfold Reads; exact not_false)
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases hx : D.pair x with ⟨v, i⟩ | l
    · rw [reads_succ_iff_of_inl _ hx] at h
      rw [nodes_succ_of_inl D m hx, nodes_succ_of_inl D n hx, ih h.1 (by omega),
        ih h.2 (by omega)]
    · rw [nodes_succ_of_inr D m hx, nodes_succ_of_inr D n hx]

/-- A trivalent vertex met by the reading through `x` is the end of a walk that starts with
`x`. -/
theorem exists_walk_of_mem_nodes (D : Diagram V L) {n : ℕ} {x : HalfEdge V L} {v : V}
    (h : v ∈ D.nodes n x) :
    ∃ z, Relation.ReflTransGen D.Step x z ∧ vertexOf (D.pair z) = Sum.inl v := by
  induction n generalizing x with
  | zero => exact absurd h (by unfold nodes; exact Multiset.notMem_zero v)
  | succ n ih =>
    rcases hx : D.pair x with ⟨u, i⟩ | l
    · rw [nodes_succ_of_inl D n hx, Multiset.mem_add, Multiset.mem_add,
        Multiset.mem_singleton] at h
      rcases h with (rfl | h) | h
      · exact ⟨x, Relation.ReflTransGen.refl, by rw [hx]; rfl⟩
      · obtain ⟨z, hz, hz'⟩ := ih h
        exact ⟨z, Relation.ReflTransGen.head (step_add_one hx) hz, hz'⟩
      · obtain ⟨z, hz, hz'⟩ := ih h
        exact ⟨z, Relation.ReflTransGen.head (step_add_two hx) hz, hz'⟩
    · rw [nodes_succ_of_inr D n hx] at h
      exact absurd h (Multiset.notMem_zero v)

/-- In a graph without cycles the reading through a half-edge at a trivalent vertex does not
meet that vertex. -/
theorem notMem_nodes_inl {D : Diagram V L} (hD : ¬ D.HasCycle) (n : ℕ) (v : V) (i : Fin 3) :
    v ∉ D.nodes n (Sum.inl (v, i)) := fun h => by
  obtain ⟨z, hz, hz'⟩ := exists_walk_of_mem_nodes D h
  by_cases hp : D.pair z = Sum.inl (v, i)
  · exact hD (HasCycle.of_reflTransGen_of_pair_eq D hz hp)
  · have hstep : D.Step z (Sum.inl (v, i)) := ⟨hz'.symm, fun e => hp e.symm⟩
    exact hD ⟨Sum.inl (v, i), Relation.TransGen.tail' hz hstep⟩

section Finite

variable [Fintype V] [Fintype L]

/-- The trivalent vertices met by the complete readings through the two halves of the edge of
`x`. -/
def edgeNodes (D : Diagram V L) (x : HalfEdge V L) : Multiset V :=
  D.nodes (Fintype.card (HalfEdge V L)) x + D.nodes (Fintype.card (HalfEdge V L)) (D.pair x)

theorem edgeNodes_pair (D : Diagram V L) (x : HalfEdge V L) :
    D.edgeNodes (D.pair x) = D.edgeNodes x := by
  rw [edgeNodes, edgeNodes, D.pair_pair, add_comm]

/-- A complete reading gives the trivalent vertices of the reading to the depth of the number
of half-edges. -/
theorem nodes_eq_card {D : Diagram V L} (hD : ¬ D.HasCycle) {n : ℕ} {x : HalfEdge V L}
    (h : D.Reads n x) : D.nodes n x = D.nodes (Fintype.card (HalfEdge V L)) x := by
  rcases le_total n (Fintype.card (HalfEdge V L)) with hnm | hmn
  · exact (nodes_eq_of_reads D h hnm).symm
  · exact nodes_eq_of_reads D (reads_card hD x) hmn

/-- In a graph without cycles, the trivalent vertices met from the far end of the edge at slot
`i` of a trivalent vertex are that vertex and those met through its slots `i + 1` and `i + 2`. -/
theorem nodes_card_of_pair_eq_inl {D : Diagram V L} (hD : ¬ D.HasCycle) {x : HalfEdge V L}
    {v : V} {i : Fin 3} (h : D.pair x = Sum.inl (v, i)) :
    D.nodes (Fintype.card (HalfEdge V L)) x =
      {v} + D.nodes (Fintype.card (HalfEdge V L)) (Sum.inl (v, i + 1)) +
        D.nodes (Fintype.card (HalfEdge V L)) (Sum.inl (v, i + 2)) := by
  conv_lhs => rw [card_halfEdge_eq_succ x, nodes_succ_of_inl D _ h]
  rw [nodes_eq_card hD (reads_card_pred hD (step_add_one h)),
    nodes_eq_card hD (reads_card_pred hD (step_add_two h))]

/-- In a graph without cycles, the trivalent vertices met through the two halves of an edge at
a trivalent vertex are that vertex and those met through its three slots. -/
theorem edgeNodes_inl {D : Diagram V L} (hD : ¬ D.HasCycle) (v : V) (i : Fin 3) :
    D.edgeNodes (Sum.inl (v, i)) =
      {v} + D.nodes (Fintype.card (HalfEdge V L)) (Sum.inl (v, 0)) +
        D.nodes (Fintype.card (HalfEdge V L)) (Sum.inl (v, 1)) +
          D.nodes (Fintype.card (HalfEdge V L)) (Sum.inl (v, 2)) := by
  have h : D.pair (D.pair (Sum.inl (v, i))) = Sum.inl (v, i) := D.pair_pair _
  rw [edgeNodes, nodes_card_of_pair_eq_inl hD h]
  obtain rfl | rfl | rfl := slot_cases i
  · change D.nodes _ (Sum.inl (v, 0)) +
      ({v} + D.nodes _ (Sum.inl (v, 1)) + D.nodes _ (Sum.inl (v, 2))) = _
    ac_rfl
  · change D.nodes _ (Sum.inl (v, 1)) +
      ({v} + D.nodes _ (Sum.inl (v, 2)) + D.nodes _ (Sum.inl (v, 0))) = _
    ac_rfl
  · change D.nodes _ (Sum.inl (v, 2)) +
      ({v} + D.nodes _ (Sum.inl (v, 0)) + D.nodes _ (Sum.inl (v, 1))) = _
    ac_rfl

/-- In a graph without cycles, two half-edges at the same vertex have the same trivalent
vertices on the two sides of their edges taken together. -/
theorem edgeNodes_eq_of_vertexOf_eq {D : Diagram V L} (hD : ¬ D.HasCycle)
    {x y : HalfEdge V L} (h : vertexOf x = vertexOf y) : D.edgeNodes x = D.edgeNodes y := by
  rcases x with ⟨v, i⟩ | l <;> rcases y with ⟨w, j⟩ | m <;>
    simp only [vertexOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · subst h
    rw [edgeNodes_inl hD, edgeNodes_inl hD]
  · subst h
    rfl

/-- In a connected graph without cycles, the trivalent vertices met through the two halves of
an edge, taken together, are the same for all edges. -/
theorem edgeNodes_eq {D : Diagram V L} (hc : D.Connected) (hD : ¬ D.HasCycle)
    (x y : HalfEdge V L) : D.edgeNodes x = D.edgeNodes y := by
  have key : ∀ a b : V ⊕ L, D.Linked a b → ∀ x y : HalfEdge V L, vertexOf x = a →
      vertexOf y = b → D.edgeNodes x = D.edgeNodes y := by
    intro a b hab
    induction hab with
    | refl => exact fun x y hx hy => edgeNodes_eq_of_vertexOf_eq hD (hx.trans hy.symm)
    | tail _ hbc ih =>
      intro x y hx hy
      obtain ⟨z, hz, hz'⟩ := hbc
      rw [ih x z hx hz, ← edgeNodes_pair D z]
      exact edgeNodes_eq_of_vertexOf_eq hD (hz'.trans hy.symm)
  exact key _ _ (hc.2 _ _) x y rfl rfl

/-- In a connected graph without cycles, every trivalent vertex is met exactly once by the
readings through the two halves of any edge. -/
theorem edgeNodes_eq_univ {D : Diagram V L} (hc : D.Connected) (hD : ¬ D.HasCycle)
    (x : HalfEdge V L) : D.edgeNodes x = (Finset.univ : Finset V).val := by
  classical
  refine Multiset.ext.mpr fun v => ?_
  rw [edgeNodes_eq hc hD x (Sum.inl (v, 0)), edgeNodes_inl hD, Multiset.count_add,
    Multiset.count_add, Multiset.count_add,
    Multiset.count_eq_zero_of_notMem (notMem_nodes_inl hD _ v 0),
    Multiset.count_eq_zero_of_notMem (notMem_nodes_inl hD _ v 1),
    Multiset.count_eq_zero_of_notMem (notMem_nodes_inl hD _ v 2),
    Multiset.count_singleton_self,
    Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ v)]

/-- A connected graph without cycles has two more legs than trivalent vertices. -/
theorem card_add_two_eq_card {D : Diagram V L} (hc : D.Connected) (hD : ¬ D.HasCycle) :
    Fintype.card V + 2 = Fintype.card L := by
  obtain ⟨a⟩ := hc.1
  obtain ⟨x, -⟩ := exists_vertexOf_eq a
  have hL := congrArg Multiset.card (edgeLeaves_eq_univ hc hD x)
  have hV := congrArg Multiset.card (edgeNodes_eq_univ hc hD x)
  rw [edgeLeaves, Multiset.card_add,
    card_leaves_eq_card_nodes_add_one D _ x (reads_card hD x),
    card_leaves_eq_card_nodes_add_one D _ (D.pair x) (reads_card hD (D.pair x))] at hL
  rw [edgeNodes, Multiset.card_add] at hV
  have h1 : Multiset.card (Finset.univ : Finset L).val = Fintype.card L := rfl
  have h2 : Multiset.card (Finset.univ : Finset V).val = Fintype.card V := rfl
  omega

end Finite

end Diagram

namespace TangleDiagram

variable {S : Type}

/-- A tree has two more legs than trivalent vertices. -/
theorem IsTree.card_add_two_eq_card {D : TangleDiagram S} (hD : D.IsTree) :
    Fintype.card D.V + 2 = Fintype.card D.L :=
  Diagram.card_add_two_eq_card hD.1 hD.2

/-- A tree of degree `n` has `n + 1` legs. -/
theorem IsTree.card_eq_degree_add_one {D : TangleDiagram S} (hD : D.IsTree) :
    Fintype.card D.L = D.degree + 1 := by
  have h := hD.card_add_two_eq_card
  rw [degree]
  omega

end TangleDiagram

end Jacobi
