import Canon.Lemmas.Jacobi.Forest.Reading
import Canon.Lemmas.Jacobi.TreeAS
import Canon.Lemmas.Jacobi.TreeIHX

/-!
# The Lie word read from a leg and the relations AS and IHX

In a graph without cycles, not necessarily connected, let `T_l` be the Lie word read from the
leg `l`. Reversing the cyclic order at a trivalent vertex of the connected component of `l`
changes the sign of `T_l`, and the three graphs of an IHX relation at an edge of that component
have `T_l = T_l' + T_l''`. A vertex or an edge of another component does not change `T_l`.

The proofs cut the graph at an edge of the vertex, or at the edge, of the relation: `T_l` is the
coefficient of `l` in `Ψ(J, K) + Ψ(K, J)` for the words `J`, `K` seen through the two halves of
the edge (`Jacobi.Diagram.word_inr_eq_legCoeff`), and the relations hold for these tensors.
-/

noncomputable section

open TensorProduct

namespace Jacobi

namespace Diagram

variable {V L : Type*} [Fintype V] [Fintype L] {R : Type*} [CommRing R] {X : Type*}

/-- The word read with the letters `c` is the image, under the map of Lie algebras that sends
each leg to its letter, of the word read with the legs as their own letters. -/
theorem word_eq_lift_word (D : Diagram V L) (c : L → X) (x : HalfEdge V L) :
    D.word R c x =
      FreeLieAlgebra.lift R (fun l => FreeLieAlgebra.of R (c l)) (D.word R id x) :=
  lieWord_eq_lieHom_lieWord D id c _ (fun l => FreeLieAlgebra.lift_of_apply _ l) _ x

variable [DecidableEq V] [DecidableEq L]

/-- Exchanging the partners of two half-edges that do not lie in the connected component of a
leg does not change the word read from that leg. -/
theorem word_conj_swap_of_not_linked (D : Diagram V L) (c : L → X) (a b : HalfEdge V L) {l : L}
    (ha : ¬ D.Linked (vertexOf a) (Sum.inr l)) (hb : ¬ D.Linked (vertexOf b) (Sum.inr l)) :
    (D.conj (Equiv.swap a b)).word R c (Sum.inr l) = D.word R c (Sum.inr l) := by
  refine word_congr c fun y hy => ?_
  have key : ∀ z : HalfEdge V L, D.Linked (Sum.inr l) (vertexOf z) → Equiv.swap a b z = z := by
    intro z hz
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
    · rintro rfl
      exact ha hz.symm
    · rintro rfl
      exact hb hz.symm
  rw [conj_swap_pair_apply, key y (linked_of_reflTransGen_step hy),
    key _ (linked_pair_of_reflTransGen_step hy)]

/-- In a graph without cycles whose legs are their own letters, exchanging two slots of a
trivalent vertex changes the sign of the word read from a leg of its connected component. -/
private theorem word_id_conj_swap_slots_of_linked {D : Diagram V L} (hD : ¬ D.HasCycle) (v : V)
    {i j : Fin 3} (hij : i ≠ j) {l : L} (h : D.Linked (Sum.inl v) (Sum.inr l)) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).word R id (Sum.inr l) =
      - D.word R id (Sum.inr l) := by
  have hD' : ¬ (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).HasCycle := fun h =>
    hD ((hasCycle_conj_swap_slots_iff D v i j).mp h)
  have h' : (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).Linked
      (vertexOf (Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (v, j)) (Sum.inl (v, 0))))
      (Sum.inr l) := by
    rw [vertexOf_swap_slots]
    exact h.conj_swap_slots v i j
  have h3 : (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).word R id
      ((D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).pair
        (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (v, 0)))) =
      - D.word R id (D.pair (Sum.inl (v, 0))) := by
    rw [swap_slots_apply_inl, word_of_pair_eq_inl hD' id (Diagram.pair_pair _ _),
      word_of_pair_eq_inl hD id (Diagram.pair_pair _ _), swap_add_one hij, swap_add_two hij,
      ← swap_slots_apply_inl (L := L) v i j (0 + 2),
      ← swap_slots_apply_inl (L := L) v i j (0 + 1), word_conj_swap_slots hD,
      word_conj_swap_slots hD, lie_skew]
  rw [word_inr_eq_legCoeff hD' h', word_inr_eq_legCoeff hD (x := Sum.inl (v, 0)) h, h3,
    word_conj_swap_slots hD, map_neg, FreeLieAlgebra.rootTensor_neg_left, ← neg_add, map_neg]

/-- **AS for the word read from a leg.** In a graph without cycles, exchanging two slots of a
trivalent vertex changes the sign of the word read from a leg of its connected component. -/
theorem word_conj_swap_slots_of_linked {D : Diagram V L} (hD : ¬ D.HasCycle) (c : L → X) (v : V)
    {i j : Fin 3} (hij : i ≠ j) {l : L} (h : D.Linked (Sum.inl v) (Sum.inr l)) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).word R c (Sum.inr l) =
      - D.word R c (Sum.inr l) := by
  rw [word_eq_lift_word (D.conj _), word_id_conj_swap_slots_of_linked hD v hij h, map_neg,
    ← word_eq_lift_word]

/-- Exchanging two slots of a trivalent vertex that does not lie in the connected component of
a leg does not change the word read from that leg. -/
theorem word_conj_swap_slots_of_not_linked (D : Diagram V L) (c : L → X) (v : V) (i j : Fin 3)
    {l : L} (h : ¬ D.Linked (Sum.inl v) (Sum.inr l)) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).word R c (Sum.inr l) =
      D.word R c (Sum.inr l) :=
  word_conj_swap_of_not_linked D c _ _ h h

omit [Fintype V] [Fintype L] in
/-- An IHX exchange at an edge between two distinct trivalent vertices neither creates nor
removes cycles. -/
theorem hasCycle_conj_swap_ihx_iff (D : Diagram V L) {v w : V} (hvw : v ≠ w)
    (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {j : Fin 3} (hj : j ≠ 0) :
    (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).HasCycle ↔ D.HasCycle := by
  refine ⟨HasCycle.of_conj_swap_ihx D hvw hD hj, fun h => ?_⟩
  refine HasCycle.of_conj_swap_ihx _ hvw (conj_swap_pair_zero hD (by decide) hj) hj ?_
  rwa [conj_swap_conj_swap]

omit [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L] in
/-- The two ends of an edge are linked. -/
theorem linked_of_pair_eq {D : Diagram V L} {v w : V} {i j : Fin 3}
    (hD : D.pair (Sum.inl (v, i)) = Sum.inl (w, j)) : D.Linked (Sum.inl v) (Sum.inl w) := by
  have := D.linked_pair (Sum.inl (v, i))
  rwa [hD] at this

/-- In a graph without cycles whose legs are their own letters, the words read from a leg of
the connected component of the edge of an IHX relation satisfy the relation. -/
private theorem word_id_conj_swap_ihx_of_linked {D : Diagram V L} (hD : ¬ D.HasCycle) {v w : V}
    (hvw : v ≠ w) (hp : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {l : L}
    (h : D.Linked (Sum.inl v) (Sum.inr l)) :
    D.word R id (Sum.inr l) =
      (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).word R id (Sum.inr l) +
        (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).word R id (Sum.inr l) := by
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  have hpw : D.pair (Sum.inl (w, 0)) = Sum.inl (v, 0) := by rw [← hp, D.pair_pair]
  have hpj : ∀ j : Fin 3, j ≠ 0 →
      (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).pair (Sum.inl (v, 0)) =
        Sum.inl (w, 0) := fun j hj => conj_swap_pair_zero hp h2 hj
  have hpwj : ∀ j : Fin 3, j ≠ 0 →
      (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).pair (Sum.inl (w, 0)) =
        Sum.inl (v, 0) := by
    intro j hj
    rw [← hpj j hj, Diagram.pair_pair]
  have hn : ∀ j : Fin 3, j ≠ 0 →
      ¬ (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).HasCycle :=
    fun j hj hc => hD ((hasCycle_conj_swap_ihx_iff D hvw hp hj).mp hc)
  have hl : ∀ j : Fin 3, j ≠ 0 →
      (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).Linked
        (vertexOf (Sum.inl (v, 0) : HalfEdge V L)) (Sum.inr l) :=
    fun j hj => h.conj_swap_ihx hp h2 hj
  have hv1 : ∀ j : Fin 3, Equiv.swap (Sum.inl (v, 2) : HalfEdge V L)
      (Sum.inl (w, j)) (Sum.inl (v, 1)) = Sum.inl (v, 1) := by
    intro j
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [hvw]
  have h12 : Equiv.swap (Sum.inl (v, 2) : HalfEdge V L) (Sum.inl (w, 1)) (Sum.inl (w, 2)) =
      Sum.inl (w, 2) := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [hvw.symm]
  have h21 : Equiv.swap (Sum.inl (v, 2) : HalfEdge V L) (Sum.inl (w, 2)) (Sum.inl (w, 1)) =
      Sum.inl (w, 1) := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [hvw.symm]
  rw [word_inr_eq_legCoeff hD (x := Sum.inl (v, 0)) h,
    word_inr_eq_legCoeff (hn 1 h1) (hl 1 h1), word_inr_eq_legCoeff (hn 2 h2) (hl 2 h2),
    ← map_add, hp, hpj 1 h1, hpj 2 h2,
    word_of_pair_eq_inl hD id hp, word_of_pair_eq_inl hD id hpw,
    word_of_pair_eq_inl (hn 1 h1) id (hpj 1 h1), word_of_pair_eq_inl (hn 1 h1) id (hpwj 1 h1),
    word_of_pair_eq_inl (hn 2 h2) id (hpj 2 h2), word_of_pair_eq_inl (hn 2 h2) id (hpwj 2 h2)]
  simp only [zero_add]
  rw [word_conj_swap_ihx hD id hp h1 (Or.inl rfl) h1,
    word_conj_swap_ihx hD id hp h1 (Or.inl rfl) h2,
    word_conj_swap_ihx hD id hp h1 (Or.inr rfl) h1,
    word_conj_swap_ihx hD id hp h1 (Or.inr rfl) h2,
    word_conj_swap_ihx hD id hp h2 (Or.inl rfl) h1,
    word_conj_swap_ihx hD id hp h2 (Or.inl rfl) h2,
    word_conj_swap_ihx hD id hp h2 (Or.inr rfl) h1,
    word_conj_swap_ihx hD id hp h2 (Or.inr rfl) h2,
    hv1 1, hv1 2, h12, h21, Equiv.swap_apply_left, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_right]
  exact congrArg _ (FreeLieAlgebra.rootTensor_ihx_of (D.word R id (Sum.inl (v, 1)))
    (D.word R id (Sum.inl (v, 2))) (D.word R id (Sum.inl (w, 1)))
    (D.word R id (Sum.inl (w, 2))) (by simp))

/-- **IHX for the word read from a leg.** In a graph without cycles with an edge joining slot
`0` of `v` to slot `0` of another vertex `w`, the word read from a leg of the connected
component of `v` is the sum of the words read from it in the two graphs in which slot `2` of
`v` has exchanged partners with slot `1`, respectively slot `2`, of `w`. -/
theorem word_conj_swap_ihx_of_linked {D : Diagram V L} (hD : ¬ D.HasCycle) (c : L → X)
    {v w : V} (hvw : v ≠ w) (hp : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {l : L}
    (h : D.Linked (Sum.inl v) (Sum.inr l)) :
    D.word R c (Sum.inr l) =
      (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).word R c (Sum.inr l) +
        (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).word R c (Sum.inr l) := by
  rw [word_eq_lift_word D, word_id_conj_swap_ihx_of_linked hD hvw hp h, map_add,
    ← word_eq_lift_word, ← word_eq_lift_word]

/-- The exchanges of an IHX relation at an edge that does not lie in the connected component
of a leg do not change the word read from that leg. -/
theorem word_conj_swap_ihx_of_not_linked (D : Diagram V L) (c : L → X) {v w : V}
    (hp : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (j : Fin 3) {l : L}
    (h : ¬ D.Linked (Sum.inl v) (Sum.inr l)) :
    (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).word R c (Sum.inr l) =
      D.word R c (Sum.inr l) :=
  word_conj_swap_of_not_linked D c _ _ h fun hw => h ((linked_of_pair_eq hp).trans hw)

end Diagram

end Jacobi

end
