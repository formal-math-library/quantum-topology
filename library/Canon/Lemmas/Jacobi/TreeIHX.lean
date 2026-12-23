import Canon.Lemmas.Jacobi.TreeWord
import Canon.Lemmas.Jacobi.TreeIHXCycle
import Canon.Lemmas.Jacobi.Connected

/-!
# The IHX relation for the tree tensor

For a tree `D` with an edge `(v,0) — (w,0)`, let `A, B, C, E` be the words seen in `D` through
`(v,1), (v,2), (w,1), (w,2)`. Cutting `D` and the two exchanged trees at that edge
(`sum_single_tmul_word`), the words seen through the two halves of the edge are the brackets of
`C, E` and of `A, B` in `D`, of `B, E` and of `A, C` after the exchange with slot `1`, of `C, B`
and of `A, E` after the exchange with slot `2`: a walk that leaves `v` or `w` through a slot
other than `0` never returns to `v` or `w` (`vertexOf_pair_ne_of_reflTransGen_step`), so the word
seen through such a slot is carried along by the exchange (`word_conj_of_fix`,
`word_conj_swap_ihx`). With `Φ(J, K) = Ψ(J, K) + Ψ(K, J)`, which is symmetric and satisfies
`Φ(⁅X, Y⁆, Z) = Φ(X, ⁅Y, Z⁆)` by `rootTensor_lie`, the claim is the Jacobi identity
`⁅B, ⁅C, E⁆⁆ = ⁅C, ⁅B, E⁆⁆ + ⁅E, ⁅C, B⁆⁆` (`rootTensor_ihx`; `rootTensor_ihx'` is the same
identity with every bracket in the opposite order, and `rootTensor_ihx_of` covers both, so that
the proof does not depend on the order in which a trivalent vertex brackets its two branches).
-/

noncomputable section

open TensorProduct

namespace FreeLieAlgebra

variable {R : Type*} [CommRing R] {X : Type*}

/-- The symmetrised root tensor `Φ(J, K) = Ψ(J, K) + Ψ(K, J)` is invariant:
`Φ(⁅J₁, J₂⁆, K) = Φ(J₁, ⁅J₂, K⁆)`. -/
theorem rootTensor_add_rootTensor_lie (J₁ J₂ K : FreeLieAlgebra R X) :
    rootTensor R X ⁅J₁, J₂⁆ K + rootTensor R X K ⁅J₁, J₂⁆ =
      rootTensor R X J₁ ⁅J₂, K⁆ + rootTensor R X ⁅J₂, K⁆ J₁ := by
  rw [rootTensor_lie J₁ J₂ K, rootTensor_lie J₂ K J₁, ← lie_skew K J₁, ← lie_skew J₂ J₁,
    map_neg, map_neg]
  abel

/-- The IHX relation for the symmetrised root tensor: with the words `A, B` at one end of an
edge and `C, E` at the other,
`Φ(⁅C, E⁆, ⁅A, B⁆) = Φ(⁅B, E⁆, ⁅A, C⁆) + Φ(⁅C, B⁆, ⁅A, E⁆)`. -/
theorem rootTensor_ihx (A B C E : FreeLieAlgebra R X) :
    rootTensor R X ⁅C, E⁆ ⁅A, B⁆ + rootTensor R X ⁅A, B⁆ ⁅C, E⁆ =
      (rootTensor R X ⁅B, E⁆ ⁅A, C⁆ + rootTensor R X ⁅A, C⁆ ⁅B, E⁆) +
        (rootTensor R X ⁅C, B⁆ ⁅A, E⁆ + rootTensor R X ⁅A, E⁆ ⁅C, B⁆) := by
  have hJ : ⁅B, ⁅C, E⁆⁆ = ⁅C, ⁅B, E⁆⁆ + ⁅E, ⁅C, B⁆⁆ := by
    rw [leibniz_lie B C E, add_comm, ← lie_skew C B, lie_neg, lie_skew]
  rw [add_comm (rootTensor R X ⁅C, E⁆ ⁅A, B⁆), add_comm (rootTensor R X ⁅B, E⁆ ⁅A, C⁆),
    add_comm (rootTensor R X ⁅C, B⁆ ⁅A, E⁆), rootTensor_add_rootTensor_lie,
    rootTensor_add_rootTensor_lie, rootTensor_add_rootTensor_lie, hJ, map_add, map_add,
    LinearMap.add_apply]
  abel

/-- The IHX relation for the symmetrised root tensor, with every bracket in the opposite order:
`Φ(⁅E, C⁆, ⁅B, A⁆) = Φ(⁅E, B⁆, ⁅C, A⁆) + Φ(⁅B, C⁆, ⁅E, A⁆)`. It is `rootTensor_ihx` for the
words `E, C, B, A`. -/
theorem rootTensor_ihx' (A B C E : FreeLieAlgebra R X) :
    rootTensor R X ⁅E, C⁆ ⁅B, A⁆ + rootTensor R X ⁅B, A⁆ ⁅E, C⁆ =
      (rootTensor R X ⁅E, B⁆ ⁅C, A⁆ + rootTensor R X ⁅C, A⁆ ⁅E, B⁆) +
        (rootTensor R X ⁅B, C⁆ ⁅E, A⁆ + rootTensor R X ⁅E, A⁆ ⁅B, C⁆) := by
  rw [add_comm (rootTensor R X ⁅E, C⁆ ⁅B, A⁆), add_comm (rootTensor R X ⁅E, B⁆ ⁅C, A⁆)]
  exact rootTensor_ihx E C B A

/-- The IHX relation for the symmetrised root tensor, for either order of the brackets: if
`J, K`, `J₁, K₁` and `J₂, K₂` are the brackets of `C, E` and `A, B`, of `B, E` and `A, C`, and
of `C, B` and `A, E`, all six in this order or all six in the opposite order, then
`Φ(J, K) = Φ(J₁, K₁) + Φ(J₂, K₂)`. -/
theorem rootTensor_ihx_of {J K J₁ K₁ J₂ K₂ : FreeLieAlgebra R X} (A B C E : FreeLieAlgebra R X)
    (h : (J = ⁅C, E⁆ ∧ K = ⁅A, B⁆ ∧ J₁ = ⁅B, E⁆ ∧ K₁ = ⁅A, C⁆ ∧ J₂ = ⁅C, B⁆ ∧ K₂ = ⁅A, E⁆) ∨
      (J = ⁅E, C⁆ ∧ K = ⁅B, A⁆ ∧ J₁ = ⁅E, B⁆ ∧ K₁ = ⁅C, A⁆ ∧ J₂ = ⁅B, C⁆ ∧ K₂ = ⁅E, A⁆)) :
    rootTensor R X J K + rootTensor R X K J =
      (rootTensor R X J₁ K₁ + rootTensor R X K₁ J₁) +
        (rootTensor R X J₂ K₂ + rootTensor R X K₂ J₂) := by
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact rootTensor_ihx A B C E
  · exact rootTensor_ihx' A B C E

end FreeLieAlgebra

namespace Jacobi

namespace Diagram

variable {V L : Type*}

/-- In a graph without cycles in which slot `0` of `u` is joined to slot `0` of `u'`, the edges
met by a walk that leaves `u` through a slot other than `0` end neither at `u` nor at `u'`. -/
theorem vertexOf_pair_ne_of_reflTransGen_step {D : Diagram V L} (hD : ¬ D.HasCycle) {u u' : V}
    (hp : D.pair (Sum.inl (u, 0)) = Sum.inl (u', 0)) {i : Fin 3} (hi : i ≠ 0)
    {y : HalfEdge V L} (h : Relation.ReflTransGen D.Step (Sum.inl (u, i)) y) :
    vertexOf (D.pair y) ≠ Sum.inl u ∧ vertexOf (D.pair y) ≠ Sum.inl u' := by
  constructor
  · intro hy
    by_cases hs : D.pair y = Sum.inl (u, i)
    · exact hD (HasCycle.of_reflTransGen_of_pair_eq D h hs)
    · exact hD ⟨Sum.inl (u, i), Relation.TransGen.tail' h ⟨hy.symm, fun e => hs e.symm⟩⟩
  · intro hy
    rcases hpy : D.pair y with ⟨u'', k⟩ | l
    · rw [hpy] at hy
      obtain rfl : u'' = u' := by simpa [vertexOf] using hy
      by_cases hk : k = 0
      · subst hk
        have hy0 : y = Sum.inl (u, 0) := by rw [← D.pair_pair y, hpy, ← hp, D.pair_pair]
        subst hy0
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
        · exact hi (by simpa using h.symm)
        · exact vertexOf_ne_of_transGen_step hD h rfl
      · have h1 : D.Step y (Sum.inl (u'', 0)) :=
          ⟨by rw [hpy]; rfl, by rw [hpy]; simpa using Ne.symm hk⟩
        have hp' : D.pair (Sum.inl (u'', 0)) = Sum.inl (u, 0) := by rw [← hp, D.pair_pair]
        have h2 : D.Step (Sum.inl (u'', 0)) (Sum.inl (u, i)) :=
          ⟨by rw [hp']; rfl, by rw [hp']; simpa using hi⟩
        exact hD ⟨Sum.inl (u, i), Relation.TransGen.tail (Relation.TransGen.tail' h h1) h2⟩
    · rw [hpy] at hy
      simp [vertexOf] at hy

section Finite

variable [Fintype V] [Fintype L] {R : Type*} [CommRing R] {X : Type*}

/-- In a graph without cycles in which slot `0` of `v` is joined to slot `0` of `w`, let a
permutation `g` of the half-edges fix the half-edges that are not at `v` or `w`. Then the word
seen through a slot `i ≠ 0` of `v` or `w` is the word seen through its image in the graph in
which `g` has acted. -/
theorem word_conj_of_fix {D : Diagram V L} (hD : ¬ D.HasCycle) (c : L → X) {v w : V}
    (hp : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (g : Equiv.Perm (HalfEdge V L))
    (hg : ∀ x, vertexOf x ≠ Sum.inl v → vertexOf x ≠ Sum.inl w → g x = x)
    {u : V} (hu : u = v ∨ u = w) {i : Fin 3} (hi : i ≠ 0) :
    (D.conj g).word R c (g (Sum.inl (u, i))) = D.word R c (Sum.inl (u, i)) := by
  have hp' : D.pair (Sum.inl (w, 0)) = Sum.inl (v, 0) := by rw [← hp, D.pair_pair]
  have hne : ∀ y, Relation.ReflTransGen D.Step (Sum.inl (u, i)) y →
      vertexOf (D.pair y) ≠ Sum.inl v ∧ vertexOf (D.pair y) ≠ Sum.inl w := by
    intro y hy
    rcases hu with rfl | rfl
    · exact vertexOf_pair_ne_of_reflTransGen_step hD hp hi hy
    · exact (vertexOf_pair_ne_of_reflTransGen_step hD hp' hi hy).symm
  have key : ∀ y, Relation.ReflTransGen D.Step (Sum.inl (u, i)) y → g (D.pair y) = D.pair y :=
    fun y hy => hg _ (hne y hy).1 (hne y hy).2
  have key2 : ∀ y, Relation.TransGen D.Step (Sum.inl (u, i)) y →
      (D.conj g).pair y = D.pair y := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := Relation.TransGen.tail'_iff.mp hy
    have hgy : g y = y := hg y (hzy.1 ▸ (hne z hz).1) (hzy.1 ▸ (hne z hz).2)
    have hgy' : g.symm y = y := by rw [Equiv.symm_apply_eq, hgy]
    rw [map_pair, hgy']
    exact key y hy.to_reflTransGen
  have h0 : (D.conj g).pair (g (Sum.inl (u, i))) = D.pair (Sum.inl (u, i)) := by
    rw [map_pair_apply]
    exact key _ Relation.ReflTransGen.refl
  rw [word, word, card_halfEdge_eq_succ (Sum.inl (u, i) : HalfEdge V L)]
  rcases hx : D.pair (Sum.inl (u, i)) with ⟨u', k⟩ | l
  · rw [lieWord_succ_of_inl _ c _ (h0.trans hx), lieWord_succ_of_inl D c _ hx,
      lieWord_congr c _ fun y hy => key2 y (Relation.TransGen.head' (step_add_one hx) hy),
      lieWord_congr c _ fun y hy => key2 y (Relation.TransGen.head' (step_add_two hx) hy)]
  · rw [lieWord_succ_of_inr _ c _ (h0.trans hx), lieWord_succ_of_inr D c _ hx]

/-- In a graph without cycles in which slot `0` of `v` is joined to slot `0` of `w`, the word
seen, after the exchange of the partners of `(v, 2)` and `(w, j)`, through a slot `i ≠ 0` of `v`
or `w` is the word seen before the exchange through the half-edge with which it is exchanged. -/
theorem word_conj_swap_ihx [DecidableEq V] [DecidableEq L] {D : Diagram V L}
    (hD : ¬ D.HasCycle) (c : L → X) {v w : V} (hp : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    {j : Fin 3} (hj : j ≠ 0) {u : V} (hu : u = v ∨ u = w) {i : Fin 3} (hi : i ≠ 0) :
    (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).word R c (Sum.inl (u, i)) =
      D.word R c (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)) (Sum.inl (u, i))) := by
  have hg : ∀ x : HalfEdge V L, vertexOf x ≠ Sum.inl v → vertexOf x ≠ Sum.inl w →
      Equiv.swap (Sum.inl (v, 2) : HalfEdge V L) (Sum.inl (w, j)) x = x := by
    intro x hxv hxw
    apply Equiv.swap_apply_of_ne_of_ne
    · rintro rfl
      exact hxv rfl
    · rintro rfl
      exact hxw rfl
  obtain ⟨u', i', hu', hi', he⟩ : ∃ (u' : V) (i' : Fin 3), (u' = v ∨ u' = w) ∧ i' ≠ 0 ∧
      Equiv.swap (Sum.inl (v, 2) : HalfEdge V L) (Sum.inl (w, j)) (Sum.inl (u, i)) =
        Sum.inl (u', i') := by
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact ⟨w, j, Or.inr rfl, hj, rfl⟩
    · exact ⟨v, 2, Or.inl rfl, by decide, rfl⟩
    · exact ⟨u, i, hu, hi, rfl⟩
  have := word_conj_of_fix (R := R) hD c hp _ hg hu' hi'
  rwa [← he, Equiv.swap_apply_self] at this

end Finite

end Diagram

namespace TangleDiagram

variable {S : Type}

/-- An IHX exchange keeps trees. -/
theorem isTree_ihxSwap (D : TangleDiagram S) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) {j : Fin 3}
    (hj : j ≠ 0) : (D.ihxSwap v w j hD hj).IsTree ↔ D.IsTree := by
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  have hcyc : (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).HasCycle ↔
      D.graph.HasCycle := by
    refine ⟨Diagram.HasCycle.of_conj_swap_ihx D.graph hvw hD hj, fun h => ?_⟩
    refine Diagram.HasCycle.of_conj_swap_ihx _ hvw (Diagram.conj_swap_pair_zero hD h2 hj) hj ?_
    rwa [Diagram.conj_swap_conj_swap]
  change (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).Connected ∧
    ¬ (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).HasCycle ↔
      D.graph.Connected ∧ ¬ D.graph.HasCycle
  rw [Diagram.connected_conj_swap_ihx_iff hD h2 hj, hcyc]

/-- The tree tensor of the tree obtained by an IHX exchange, cut at the edge of the exchange:
it is `Φ(J, K) = Ψ(J, K) + Ψ(K, J)` for the words `J`, `K` seen in the exchanged graph through
the two halves `(v, 0)` and `(w, 0)` of the edge. -/
theorem treeTensor_ihxSwap (R : Type*) [CommRing R] {D : TangleDiagram S} (hT : D.IsTree)
    {v w : D.V} (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w)
    {j : Fin 3} (hj : j ≠ 0) :
    (D.ihxSwap v w j hD hj).treeTensor R =
      FreeLieAlgebra.rootTensor R S
          ((D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).word R D.site
            (Sum.inl (v, 0)))
          ((D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).word R D.site
            (Sum.inl (w, 0))) +
        FreeLieAlgebra.rootTensor R S
          ((D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).word R D.site
            (Sum.inl (w, 0)))
          ((D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).word R D.site
            (Sum.inl (v, 0))) := by
  have hT' : (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).Connected ∧
      ¬ (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).HasCycle :=
    (D.isTree_ihxSwap hD hvw hj).mpr hT
  have e1 : (D.ihxSwap v w j hD hj).treeTensor R = ∑ l : D.L, Finsupp.single (D.site l) (1 : R)
      ⊗ₜ[R] (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).word R D.site
        (Sum.inr l) := rfl
  rw [e1, Diagram.sum_single_tmul_word hT'.1 hT'.2 D.site (Sum.inl (v, 0)),
    Diagram.conj_swap_pair_zero hD (by decide) hj]

/-- IHX for the tree tensor of a tree. -/
theorem treeTensor_ihx (R : Type*) [CommRing R] {D : TangleDiagram S} (hT : D.IsTree)
    {v w : D.V} (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    D.treeTensor R = (D.ihxSwap v w 1 hD (by decide)).treeTensor R +
      (D.ihxSwap v w 2 hD (by decide)).treeTensor R := by
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  have hDw : D.graph.pair (Sum.inl (w, 0)) = Sum.inl (v, 0) := by rw [← hD, D.graph.pair_pair]
  have hpw : ∀ j : Fin 3, j ≠ 0 →
      (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).pair (Sum.inl (w, 0)) =
        Sum.inl (v, 0) := by
    intro j hj
    rw [← Diagram.conj_swap_pair_zero hD h2 hj, Diagram.pair_pair]
  have hn : ∀ j : Fin 3, j ≠ 0 →
      ¬ (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).HasCycle :=
    fun j hj => ((D.isTree_ihxSwap hD hvw hj).mpr hT).2
  have e0 : D.treeTensor R = ∑ l : D.L, Finsupp.single (D.site l) (1 : R) ⊗ₜ[R]
      D.graph.word R D.site (Sum.inr l) := rfl
  have hv1 : ∀ j : Fin 3, Equiv.swap (Sum.inl (v, 2) : HalfEdge D.V D.L)
      (Sum.inl (w, j)) (Sum.inl (v, 1)) = Sum.inl (v, 1) := by
    intro j
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [hvw]
  have h12 : Equiv.swap (Sum.inl (v, 2) : HalfEdge D.V D.L) (Sum.inl (w, 1)) (Sum.inl (w, 2)) =
      Sum.inl (w, 2) := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [hvw.symm]
  have h21 : Equiv.swap (Sum.inl (v, 2) : HalfEdge D.V D.L) (Sum.inl (w, 2)) (Sum.inl (w, 1)) =
      Sum.inl (w, 1) := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [hvw.symm]
  rw [treeTensor_ihxSwap R hT hD hvw h1, treeTensor_ihxSwap R hT hD hvw h2, e0,
    Diagram.sum_single_tmul_word hT.1 hT.2 D.site (Sum.inl (v, 0)), hD,
    Diagram.word_of_pair_eq_inl hT.2 D.site hD, Diagram.word_of_pair_eq_inl hT.2 D.site hDw,
    Diagram.word_of_pair_eq_inl (hn 1 h1) D.site (Diagram.conj_swap_pair_zero hD h2 h1),
    Diagram.word_of_pair_eq_inl (hn 1 h1) D.site (hpw 1 h1),
    Diagram.word_of_pair_eq_inl (hn 2 h2) D.site (Diagram.conj_swap_pair_zero hD h2 h2),
    Diagram.word_of_pair_eq_inl (hn 2 h2) D.site (hpw 2 h2)]
  simp only [zero_add]
  rw [Diagram.word_conj_swap_ihx hT.2 D.site hD h1 (Or.inl rfl) h1,
    Diagram.word_conj_swap_ihx hT.2 D.site hD h1 (Or.inl rfl) h2,
    Diagram.word_conj_swap_ihx hT.2 D.site hD h1 (Or.inr rfl) h1,
    Diagram.word_conj_swap_ihx hT.2 D.site hD h1 (Or.inr rfl) h2,
    Diagram.word_conj_swap_ihx hT.2 D.site hD h2 (Or.inl rfl) h1,
    Diagram.word_conj_swap_ihx hT.2 D.site hD h2 (Or.inl rfl) h2,
    Diagram.word_conj_swap_ihx hT.2 D.site hD h2 (Or.inr rfl) h1,
    Diagram.word_conj_swap_ihx hT.2 D.site hD h2 (Or.inr rfl) h2,
    hv1 1, hv1 2, h12, h21, Equiv.swap_apply_left, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_right]
  exact FreeLieAlgebra.rootTensor_ihx_of (D.graph.word R D.site (Sum.inl (v, 1)))
    (D.graph.word R D.site (Sum.inl (v, 2))) (D.graph.word R D.site (Sum.inl (w, 1)))
    (D.graph.word R D.site (Sum.inl (w, 2))) (by simp)

end TangleDiagram

end Jacobi

end
