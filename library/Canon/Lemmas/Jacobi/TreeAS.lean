import Canon.Lemmas.Jacobi.TreeWord
import Canon.Lemmas.Jacobi.Connected

/-!
# Antisymmetry of the tree tensor

Exchanging two slots of a trivalent vertex `v` of a Jacobi diagram reverses the cyclic order at
`v`. The transposition `g` of the two half-edges carries the walks of the graph to the walks of
the new graph, so the two graphs are trees together. For a tree, both tree tensors are computed
by cutting at an edge at `v`: the words seen through the three slots of `v` correspond under `g`,
and the word seen from the other end of the edge is the bracket of two of them, in opposite
orders in the two graphs, because a transposition of `Fin 3` reverses the cyclic order. So the
tree tensor changes its sign.
-/

noncomputable section

open TensorProduct

/-- The root tensor changes its sign with its first argument. -/
theorem FreeLieAlgebra.rootTensor_neg_left {R : Type*} [CommRing R] {X : Type*}
    (J K : FreeLieAlgebra R X) :
    FreeLieAlgebra.rootTensor R X (-J) K = - FreeLieAlgebra.rootTensor R X J K :=
  map_neg ((FreeLieAlgebra.rootTensor R X).flip K) J

namespace Jacobi

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-! ### The transposition of two half-edges at a vertex -/

/-- The transposition of two half-edges at a vertex `v` acts on the half-edges at `v` through
the transposition of their slots. -/
theorem swap_slots_apply_inl (v : V) (i j s : Fin 3) :
    Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (v, j)) (Sum.inl (v, s)) =
      Sum.inl (v, Equiv.swap i j s) := by
  by_cases hi : s = i
  · subst hi
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hj : s = j
    · subst hj
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj, Equiv.swap_apply_of_ne_of_ne]
      · exact fun e => hi (congrArg Prod.snd (Sum.inl.inj e))
      · exact fun e => hj (congrArg Prod.snd (Sum.inl.inj e))

/-- The transposition of two half-edges at a vertex keeps the vertex of every half-edge. -/
theorem vertexOf_swap_slots (v : V) (i j : Fin 3) (x : HalfEdge V L) :
    vertexOf (Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (v, j)) x) = vertexOf x := by
  by_cases hi : x = Sum.inl (v, i)
  · subst hi
    rw [Equiv.swap_apply_left]
    rfl
  · by_cases hj : x = Sum.inl (v, j)
    · subst hj
      rw [Equiv.swap_apply_right]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- The transposition of two half-edges at a vertex `v` fixes the half-edges that are not at
`v`. -/
theorem swap_slots_apply_of_vertexOf_ne (v : V) (i j : Fin 3) {x : HalfEdge V L}
    (hx : vertexOf x ≠ Sum.inl v) :
    Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (v, j)) x = x := by
  apply Equiv.swap_apply_of_ne_of_ne
  · rintro rfl
    exact hx rfl
  · rintro rfl
    exact hx rfl

/-- The edges of the graph in which two half-edges have exchanged their partners. -/
theorem conj_swap_pair_apply (D : Diagram V L) (a b x : HalfEdge V L) :
    (D.conj (Equiv.swap a b)).pair x = Equiv.swap a b (D.pair (Equiv.swap a b x)) := by
  rw [conj, map_pair, Equiv.symm_swap]

/-- The transposition of two half-edges at a vertex carries the steps of the graph to the steps
of the graph in which these half-edges have exchanged their partners. -/
theorem step_conj_swap_slots_iff (D : Diagram V L) (v : V) (i j : Fin 3) (x y : HalfEdge V L) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).Step
        (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)
        (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) y) ↔ D.Step x y := by
  unfold Step
  rw [conj_swap_pair_apply, Equiv.swap_apply_self, vertexOf_swap_slots, vertexOf_swap_slots,
    (Equiv.swap _ _).injective.ne_iff]

/-- Exchanging two slots of a trivalent vertex neither creates nor removes cycles. -/
theorem hasCycle_conj_swap_slots_iff (D : Diagram V L) (v : V) (i j : Fin 3) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).HasCycle ↔ D.HasCycle := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x, ?_⟩
    refine Relation.TransGen.lift _ (fun a b h => ?_) _ _ hx
    change D.Step _ _
    rw [← step_conj_swap_slots_iff D v i j, Equiv.swap_apply_self, Equiv.swap_apply_self]
    exact h
  · rintro ⟨x, hx⟩
    exact ⟨Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x,
      Relation.TransGen.lift _ (fun a b h => (step_conj_swap_slots_iff D v i j a b).mpr h) _ _
        hx⟩

/-! ### Graphs without cycles -/

omit [DecidableEq V] [DecidableEq L] in
/-- In a graph without cycles no edge joins two half-edges at the same vertex. -/
theorem vertexOf_pair_ne {D : Diagram V L} (hD : ¬ D.HasCycle) (x : HalfEdge V L) :
    vertexOf (D.pair x) ≠ vertexOf x := fun h =>
  hD ⟨x, Relation.TransGen.single ⟨h.symm, (D.pair_ne x).symm⟩⟩

/-- In a graph without cycles a walk that leaves a vertex does not reach an edge that ends at
this vertex. -/
theorem vertexOf_pair_ne_of_transGen_step {D : Diagram V L} (hD : ¬ D.HasCycle)
    {x y : HalfEdge V L} (h : Relation.TransGen D.Step x y) :
    vertexOf (D.pair y) ≠ vertexOf x := by
  intro e
  by_cases hy : D.pair y = x
  · exact hD (HasCycle.of_reflTransGen_of_pair_eq D h.to_reflTransGen hy)
  · exact hD ⟨x, Relation.TransGen.tail h ⟨e.symm, fun e' => hy e'.symm⟩⟩

/-- In a graph without cycles, the edges met by a walk that leaves the vertex `v` are not
changed when two half-edges at `v` exchange their partners. -/
theorem conj_swap_slots_pair_of_transGen {D : Diagram V L} (hD : ¬ D.HasCycle) (v : V)
    (i j s : Fin 3) {y : HalfEdge V L} (h : Relation.TransGen D.Step (Sum.inl (v, s)) y) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).pair y = D.pair y := by
  rw [conj_swap_pair_apply,
    swap_slots_apply_of_vertexOf_ne v i j (vertexOf_ne_of_transGen_step hD h),
    swap_slots_apply_of_vertexOf_ne v i j (vertexOf_pair_ne_of_transGen_step hD h)]

/-- The transposition of `Fin 3` that exchanges `i` and `j` reverses the cyclic order. -/
theorem swap_add_one {i j : Fin 3} (hij : i ≠ j) (s : Fin 3) :
    Equiv.swap i j s + 1 = Equiv.swap i j (s + 2) := by
  revert i j s
  decide

/-- The transposition of `Fin 3` that exchanges `i` and `j` reverses the cyclic order. -/
theorem swap_add_two {i j : Fin 3} (hij : i ≠ j) (s : Fin 3) :
    Equiv.swap i j s + 2 = Equiv.swap i j (s + 1) := by
  revert i j s
  decide

section Finite

variable [Fintype V] [Fintype L] {R : Type*} [CommRing R] {X : Type*}

/-- In a graph without cycles, the word seen through a slot of the vertex `v` is the word seen,
after two half-edges at `v` have exchanged their partners, through the slot that has taken its
place. -/
theorem word_conj_swap_slots {D : Diagram V L} (hD : ¬ D.HasCycle) (c : L → X) (v : V)
    (i j s : Fin 3) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).word R c
        (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (v, s))) =
      D.word R c (Sum.inl (v, s)) := by
  have hD' : ¬ (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).HasCycle := fun h =>
    hD ((hasCycle_conj_swap_slots_iff D v i j).mp h)
  have hp : (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).pair
      (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (v, s))) =
        D.pair (Sum.inl (v, s)) := by
    rw [conj_swap_pair_apply, Equiv.swap_apply_self,
      swap_slots_apply_of_vertexOf_ne v i j (vertexOf_pair_ne hD (Sum.inl (v, s)))]
  rcases hx : D.pair (Sum.inl (v, s)) with ⟨w, m⟩ | l
  · rw [word_of_pair_eq_inl hD' c (hp.trans hx), word_of_pair_eq_inl hD c hx,
      word_congr c fun y hy => conj_swap_slots_pair_of_transGen hD v i j s
        (Relation.TransGen.head' (step_add_one hx) hy),
      word_congr c fun y hy => conj_swap_slots_pair_of_transGen hD v i j s
        (Relation.TransGen.head' (step_add_two hx) hy)]
  · rw [word_of_pair_eq_inr _ c (hp.trans hx), word_of_pair_eq_inr _ c hx]

/-- In a connected graph without cycles, the sum over the legs `l` of `a_{c(l)} ⊗ T_l` changes
its sign when two distinct half-edges at a trivalent vertex exchange their partners. -/
theorem sum_single_tmul_word_conj_swap_slots {D : Diagram V L} (hc : D.Connected)
    (hD : ¬ D.HasCycle) (c : L → X) (v : V) {i j : Fin 3} (hij : i ≠ j) :
    ∑ l : L, Finsupp.single (c l) (1 : R) ⊗ₜ[R]
        (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).word R c (Sum.inr l) =
      - ∑ l : L, Finsupp.single (c l) (1 : R) ⊗ₜ[R] D.word R c (Sum.inr l) := by
  have hc' := (connected_conj_swap_slots_iff (D := D) v i j).mpr hc
  have hD' : ¬ (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).HasCycle := fun h =>
    hD ((hasCycle_conj_swap_slots_iff D v i j).mp h)
  have h3 : (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).word R c
      ((D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).pair
        (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (v, 0)))) =
      - D.word R c (D.pair (Sum.inl (v, 0))) := by
    rw [swap_slots_apply_inl, word_of_pair_eq_inl hD' c (Diagram.pair_pair _ _),
      word_of_pair_eq_inl hD c (Diagram.pair_pair _ _), swap_add_one hij, swap_add_two hij,
      ← swap_slots_apply_inl (L := L) v i j (0 + 2),
      ← swap_slots_apply_inl (L := L) v i j (0 + 1), word_conj_swap_slots hD,
      word_conj_swap_slots hD, lie_skew]
  rw [sum_single_tmul_word hc' hD' c
      (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (v, 0))),
    sum_single_tmul_word hc hD c (Sum.inl (v, 0)), h3, word_conj_swap_slots hD, map_neg,
    FreeLieAlgebra.rootTensor_neg_left]
  exact (neg_add _ _).symm

end Finite

end Diagram

namespace TangleDiagram

variable {S : Type}

/-- Exchanging two slots of a trivalent vertex keeps trees. -/
theorem isTree_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) :
    (D.swapSlots v i j).IsTree ↔ D.IsTree :=
  and_congr (Diagram.connected_conj_swap_slots_iff (D := D.graph) v i j)
    (not_congr (Diagram.hasCycle_conj_swap_slots_iff D.graph v i j))

/-- AS: reversing the cyclic order at a trivalent vertex of a tree changes the sign of its tree
tensor. -/
theorem treeTensor_swapSlots (R : Type*) [CommRing R] {D : TangleDiagram S} (hD : D.IsTree)
    (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    (D.swapSlots v i j).treeTensor R = - D.treeTensor R :=
  Diagram.sum_single_tmul_word_conj_swap_slots hD.1 hD.2 D.site v hij

end TangleDiagram

end Jacobi

end
