import Canon.Lemmas.Jacobi.TreeWord
import Canon.Lemmas.Jacobi.TreeValues

/-!
# Readings of a uni-trivalent graph from a half-edge

The reading of a graph from a half-edge follows all the walks that start with it and do not turn
back; it is complete when every branch has ended at a leg. This file collects what the readings
say about the graph itself, without assuming that it is connected:

* the walks that start with a half-edge stay in its connected component, and the walks that
  start at a leg reach every other vertex of its component (`linked_of_reflTransGen_step`,
  `exists_walk_of_linked_leg`);
* a graph all of whose readings are complete has no cycle (`not_hasCycle_of_reads`);
* a map of half-edges that respects the edges at the trivalent vertices and the legs met by a
  reading carries the reading, and the Lie word that it gives, to the other graph
  (`reads_and_lieWord_of_hom`, `reads_add_of_hom`);
* a Lie word vanishes under a map of Lie algebras that kills the letter of one of its legs
  (`lieHom_lieWord_eq_zero_of_mem_leaves`);
* in a graph without cycles, the legs met through the two halves of an edge are those of the
  component of the edge, each met once (`count_edgeLeaves`), and the word read from a leg is a
  coefficient of the symmetrised root tensor of the words seen through the two halves of any
  edge of its component (`word_inr_eq_legCoeff`).
-/

noncomputable section

open TensorProduct

namespace Jacobi

namespace Diagram

variable {V L W M : Type*}

/-! ### Walks and components -/

/-- A step of a walk stays in the connected component. -/
theorem Step.linked {D : Diagram V L} {x y : HalfEdge V L} (h : D.Step x y) :
    D.Linked (vertexOf x) (vertexOf y) := by
  rw [h.1]
  exact D.linked_pair x

/-- A walk stays in the connected component of the vertex at which it starts. -/
theorem linked_of_reflTransGen_step {D : Diagram V L} {x y : HalfEdge V L}
    (h : Relation.ReflTransGen D.Step x y) : D.Linked (vertexOf x) (vertexOf y) := by
  induction h with
  | refl => exact Linked.refl D _
  | tail _ hyz ih => exact ih.trans hyz.linked

/-- The edges met by a walk end in the connected component of the vertex at which it starts. -/
theorem linked_pair_of_reflTransGen_step {D : Diagram V L} {x y : HalfEdge V L}
    (h : Relation.ReflTransGen D.Step x y) : D.Linked (vertexOf x) (vertexOf (D.pair y)) :=
  (linked_of_reflTransGen_step h).trans (D.linked_pair y)

/-- A leg carries one half-edge only. -/
theorem eq_inr_of_vertexOf_eq {x : HalfEdge V L} {l : L} (h : vertexOf x = Sum.inr l) :
    x = Sum.inr l := by
  rcases x with ⟨v, i⟩ | l'
  · exact absurd h (by simp [vertexOf])
  · exact congrArg Sum.inr (Sum.inr_injective h)

/-- A walk cannot go on through an edge that ends at a leg. -/
theorem not_step_of_pair_eq_inr {D : Diagram V L} {x y : HalfEdge V L} {l : L}
    (hx : D.pair x = Sum.inr l) : ¬ D.Step x y := by
  rintro ⟨h1, h2⟩
  rw [hx] at h1 h2
  exact h2 (eq_inr_of_vertexOf_eq h1)

/-- A slot other than `i` is the next or the next-but-one in the cyclic order. -/
theorem slot_eq_add_one_or_add_two {i j : Fin 3} (h : j ≠ i) : j = i + 1 ∨ j = i + 2 := by
  revert i j
  decide

/-- A walk that arrives at slot `i` of a trivalent vertex goes on through slot `i + 1` or through
slot `i + 2`. -/
theorem Step.eq_or_eq {D : Diagram V L} {x y : HalfEdge V L} {v : V} {i : Fin 3}
    (hx : D.pair x = Sum.inl (v, i)) (h : D.Step x y) :
    y = Sum.inl (v, i + 1) ∨ y = Sum.inl (v, i + 2) := by
  obtain ⟨h1, h2⟩ := h
  rw [hx] at h1 h2
  rcases y with ⟨w, j⟩ | l
  · obtain rfl : w = v := Sum.inl_injective h1
    have hj : j ≠ i := fun e => h2 (by rw [e])
    rcases slot_eq_add_one_or_add_two hj with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact absurd h1 (by simp [vertexOf])

/-- The walks that start at a leg reach every other vertex of its connected component: each
such vertex is the far end of an edge met by one of these walks. -/
theorem exists_walk_of_linked_leg {D : Diagram V L} {l : L} {a : V ⊕ L}
    (h : D.Linked (Sum.inr l) a) :
    a = Sum.inr l ∨
      ∃ y, Relation.ReflTransGen D.Step (Sum.inr l) y ∧ vertexOf (D.pair y) = a := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    obtain ⟨x, hx, rfl⟩ := hbc
    rcases ih with rfl | ⟨y, hy, hyb⟩
    · obtain rfl := eq_inr_of_vertexOf_eq hx
      exact Or.inr ⟨_, Relation.ReflTransGen.refl, rfl⟩
    · by_cases hxy : x = D.pair y
      · subst hxy
        rw [D.pair_pair]
        rcases Relation.ReflTransGen.cases_tail hy with rfl | ⟨y', hy', hstep⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨y', hy', hstep.1.symm⟩
      · exact Or.inr ⟨x, hy.tail ⟨hx.trans hyb.symm, hxy⟩, rfl⟩

/-! ### Complete readings -/

/-- A complete reading is still complete, one level earlier, after a step. -/
theorem Reads.of_step {D : Diagram V L} {n : ℕ} {x y : HalfEdge V L} (h : D.Reads (n + 1) x)
    (hxy : D.Step x y) : D.Reads n y := by
  rcases hx : D.pair x with ⟨v, i⟩ | l
  · rw [reads_succ_iff_of_inl _ hx] at h
    rcases hxy.eq_or_eq hx with rfl | rfl
    · exact h.1
    · exact h.2
  · exact absurd hxy (not_step_of_pair_eq_inr hx)

/-- No reading is complete at depth zero. -/
theorem not_reads_zero (D : Diagram V L) (x : HalfEdge V L) : ¬ D.Reads 0 x := by
  unfold Reads
  exact not_false

open Classical in
/-- A graph all of whose readings are complete has no cycle. -/
theorem not_hasCycle_of_reads {D : Diagram V L} (h : ∀ x, ∃ n, D.Reads n x) : ¬ D.HasCycle := by
  refine not_hasCycle_of_rank (fun x => Nat.find (h x)) fun x y hxy => ?_
  have hx := Nat.find_spec (h x)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find (h x) = n + 1 := by
    rcases hm : Nat.find (h x) with _ | n
    · rw [hm] at hx
      exact absurd hx (D.not_reads_zero x)
    · exact ⟨n, rfl⟩
  rw [hn] at hx
  change Nat.find (h y) < Nat.find (h x)
  rw [hn]
  exact Nat.lt_succ_of_le (Nat.find_min' (h y) (hx.of_step hxy))

/-- The leg at the end of a walk that starts with `x` is met by a complete reading through
`x`. -/
theorem mem_leaves_of_walk {D : Diagram V L} {n : ℕ} {x y : HalfEdge V L} {l : L}
    (hr : D.Reads n x) (hw : Relation.ReflTransGen D.Step x y) (hy : D.pair y = Sum.inr l) :
    l ∈ D.leaves n x := by
  induction n generalizing x with
  | zero => exact absurd hr (D.not_reads_zero x)
  | succ n ih =>
    rcases Relation.ReflTransGen.cases_head hw with rfl | ⟨x₁, hstep, hw'⟩
    · rw [leaves_succ_of_inr D n hy]
      exact Multiset.mem_singleton_self l
    · rcases hx : D.pair x with ⟨v, i⟩ | l'
      · rw [leaves_succ_of_inl D n hx, Multiset.mem_add]
        rcases hstep.eq_or_eq hx with rfl | rfl
        · exact Or.inl (ih (hr.of_step hstep) hw')
        · exact Or.inr (ih (hr.of_step hstep) hw')
      · exact absurd hstep (not_step_of_pair_eq_inr hx)

/-- The legs met by a reading lie in the connected component of the edge through which it
starts. -/
theorem linked_of_mem_leaves {D : Diagram V L} {n : ℕ} {x : HalfEdge V L} {l : L}
    (h : l ∈ D.leaves n x) : D.Linked (vertexOf x) (Sum.inr l) := by
  obtain ⟨z, hz, hz'⟩ := exists_walk_of_mem_leaves D h
  have := linked_pair_of_reflTransGen_step hz
  rwa [hz'] at this

/-! ### Maps of half-edges and readings -/

section hom

variable {R : Type*} [CommRing R] {X X' : Type*}

/-- Changing the letters of the legs along a map of Lie algebras changes the Lie words
accordingly. -/
theorem lieWord_eq_lieHom_lieWord (D : Diagram V L) (c : L → X) (c' : L → X')
    (ψ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X')
    (hψ : ∀ l, ψ (FreeLieAlgebra.of R (c l)) = FreeLieAlgebra.of R (c' l)) (n : ℕ)
    (x : HalfEdge V L) : D.lieWord R c' n x = ψ (D.lieWord R c n x) := by
  induction n generalizing x with
  | zero => exact (map_zero ψ).symm
  | succ n ih =>
    rcases hx : D.pair x with ⟨v, i⟩ | l
    · rw [lieWord_succ_of_inl D c' n hx, lieWord_succ_of_inl D c n hx, LieHom.map_lie, ih, ih]
    · rw [lieWord_succ_of_inr D c' n hx, lieWord_succ_of_inr D c n hx, hψ]

/-- Let a map `φ` of the half-edges of a graph `D` to those of a graph `E` respect the edges that
end at a trivalent vertex, together with the two other slots of that vertex, and the edges that
end at a leg with the property `G`, the letter of the leg being carried along by a map `ψ` of
Lie algebras. Then a complete reading of `D` that meets only legs with the property `G` is
carried to a complete reading of `E`, and `ψ` carries its word to the word of that reading. -/
theorem reads_and_lieWord_of_hom {D : Diagram V L} {E : Diagram W M}
    (φ : HalfEdge V L → HalfEdge W M) (c : L → X) (c' : M → X')
    (ψ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X') (G : L → Prop)
    (hv : ∀ x v i, D.pair x = Sum.inl (v, i) → ∃ w, E.pair (φ x) = Sum.inl (w, i) ∧
      φ (Sum.inl (v, i + 1)) = Sum.inl (w, i + 1) ∧ φ (Sum.inl (v, i + 2)) = Sum.inl (w, i + 2))
    (hl : ∀ x l, D.pair x = Sum.inr l → G l → ∃ l', E.pair (φ x) = Sum.inr l' ∧
      FreeLieAlgebra.of R (c' l') = ψ (FreeLieAlgebra.of R (c l)))
    {n : ℕ} {x : HalfEdge V L} (hr : D.Reads n x) (hG : ∀ l ∈ D.leaves n x, G l) :
    E.Reads n (φ x) ∧ E.lieWord R c' n (φ x) = ψ (D.lieWord R c n x) := by
  induction n generalizing x with
  | zero => exact absurd hr (D.not_reads_zero x)
  | succ n ih =>
    rcases hx : D.pair x with ⟨v, i⟩ | l
    · obtain ⟨w, hw, h1, h2⟩ := hv x v i hx
      rw [reads_succ_iff_of_inl _ hx] at hr
      rw [leaves_succ_of_inl D n hx] at hG
      have i1 := ih hr.1 fun l hl => hG l (Multiset.mem_add.mpr (Or.inl hl))
      have i2 := ih hr.2 fun l hl => hG l (Multiset.mem_add.mpr (Or.inr hl))
      rw [h1] at i1
      rw [h2] at i2
      refine ⟨(reads_succ_iff_of_inl _ hw).mpr ⟨i1.1, i2.1⟩, ?_⟩
      rw [lieWord_succ_of_inl E c' n hw, lieWord_succ_of_inl D c n hx, LieHom.map_lie, i1.2, i2.2]
    · rw [leaves_succ_of_inr D n hx] at hG
      obtain ⟨l', hl', hc⟩ := hl x l hx (hG l (Multiset.mem_singleton_self l))
      refine ⟨reads_succ_of_inr _ hl', ?_⟩
      rw [lieWord_succ_of_inr E c' n hl', lieWord_succ_of_inr D c n hx, hc]

/-- Let a map `φ` of the half-edges of a graph `D` to those of a graph `E` respect the edges that
end at a trivalent vertex, together with the two other slots of that vertex, and let the reading
of `E` through the image of every half-edge whose edge ends at a leg be complete at depth `K`.
Then a complete reading of `D` is carried to a complete reading of `E`, `K` levels deeper. -/
theorem reads_add_of_hom {D : Diagram V L} {E : Diagram W M} (φ : HalfEdge V L → HalfEdge W M)
    (K : ℕ)
    (hv : ∀ x v i, D.pair x = Sum.inl (v, i) → ∃ w, E.pair (φ x) = Sum.inl (w, i) ∧
      φ (Sum.inl (v, i + 1)) = Sum.inl (w, i + 1) ∧ φ (Sum.inl (v, i + 2)) = Sum.inl (w, i + 2))
    (hl : ∀ x l, D.pair x = Sum.inr l → E.Reads K (φ x))
    {n : ℕ} {x : HalfEdge V L} (hr : D.Reads n x) : E.Reads (n + K) (φ x) := by
  induction n generalizing x with
  | zero => exact absurd hr (D.not_reads_zero x)
  | succ n ih =>
    rcases hx : D.pair x with ⟨v, i⟩ | l
    · obtain ⟨w, hw, h1, h2⟩ := hv x v i hx
      rw [reads_succ_iff_of_inl _ hx] at hr
      have i1 := ih hr.1
      have i2 := ih hr.2
      rw [h1] at i1
      rw [h2] at i2
      rw [Nat.add_right_comm]
      exact (reads_succ_iff_of_inl _ hw).mpr ⟨i1, i2⟩
    · exact (hl x l hx).mono (by omega)

/-- A Lie word is killed by a map of Lie algebras that kills the letter of one of the legs met
by its reading. -/
theorem lieHom_lieWord_eq_zero_of_mem_leaves {N : Type*} [LieRing N] [LieAlgebra R N]
    (D : Diagram V L) (c : L → X) (ψ : FreeLieAlgebra R X →ₗ⁅R⁆ N) {n : ℕ} {x : HalfEdge V L}
    {l : L} (hl : l ∈ D.leaves n x) (h0 : ψ (FreeLieAlgebra.of R (c l)) = 0) :
    ψ (D.lieWord R c n x) = 0 := by
  induction n generalizing x with
  | zero => exact absurd hl (by unfold leaves; exact Multiset.notMem_zero l)
  | succ n ih =>
    rcases hx : D.pair x with ⟨v, i⟩ | l'
    · rw [leaves_succ_of_inl D n hx, Multiset.mem_add] at hl
      rw [lieWord_succ_of_inl D c n hx, LieHom.map_lie]
      rcases hl with hl | hl
      · rw [ih hl, lie_zero]
      · rw [ih hl, zero_lie]
    · rw [leaves_succ_of_inr D n hx, Multiset.mem_singleton] at hl
      rw [lieWord_succ_of_inr D c n hx, ← hl, h0]

end hom

/-! ### The coefficient of a leg -/

section legCoeff

variable (R : Type*) [CommRing R]

/-- The coefficient of the leg `l` in a tensor of `H ⊗ L(H)`, for the free module `H` and the
free Lie algebra `L(H)` on a set of legs. -/
def legCoeff (l : L) : (L →₀ R) ⊗[R] FreeLieAlgebra R L →ₗ[R] FreeLieAlgebra R L :=
  (TensorProduct.lid R (FreeLieAlgebra R L)).toLinearMap ∘ₗ
    LinearMap.rTensor (FreeLieAlgebra R L) (Finsupp.lapply l)

variable {R}

/-- The coefficient of the leg `l` in the tensor of the basis vector of a leg `l'` with a Lie
polynomial `K`: it is `K` when the two legs are equal, and zero otherwise. -/
theorem legCoeff_single_tmul [DecidableEq L] (l l' : L) (K : FreeLieAlgebra R L) :
    legCoeff R l (Finsupp.single l' (1 : R) ⊗ₜ[R] K) = if l' = l then K else 0 := by
  rw [legCoeff, LinearMap.comp_apply, LinearMap.rTensor_tmul, Finsupp.lapply_apply,
    Finsupp.single_apply]
  split_ifs
  · exact (TensorProduct.lid_tmul _ _).trans (one_smul R K)
  · exact (TensorProduct.lid_tmul _ _).trans (zero_smul R K)

end legCoeff

/-! ### Graphs without cycles -/

section Finite

variable [Fintype V] [Fintype L]

/-- In a graph without cycles, the legs met through the two halves of an edge, taken together,
are the same for two edges of one connected component. -/
theorem edgeLeaves_eq_of_linked {D : Diagram V L} (hD : ¬ D.HasCycle) {x y : HalfEdge V L}
    (h : D.Linked (vertexOf x) (vertexOf y)) : D.edgeLeaves x = D.edgeLeaves y := by
  have key : ∀ a b : V ⊕ L, D.Linked a b → ∀ x y : HalfEdge V L, vertexOf x = a →
      vertexOf y = b → D.edgeLeaves x = D.edgeLeaves y := by
    intro a b hab
    induction hab with
    | refl => exact fun x y hx hy => edgeLeaves_eq_of_vertexOf_eq hD (hx.trans hy.symm)
    | tail _ hbc ih =>
      intro x y hx hy
      obtain ⟨z, hz, hz'⟩ := hbc
      rw [ih x z hx hz, ← edgeLeaves_pair D z]
      exact edgeLeaves_eq_of_vertexOf_eq hD (hz'.trans hy.symm)
  exact key _ _ h x y rfl rfl

/-- In a graph without cycles, every leg of the connected component of an edge is met exactly
once by the readings through the two halves of the edge. -/
theorem count_edgeLeaves [DecidableEq L] {D : Diagram V L} (hD : ¬ D.HasCycle)
    {x : HalfEdge V L} {l : L} (h : D.Linked (vertexOf x) (Sum.inr l)) :
    (D.edgeLeaves x).count l = 1 := by
  rw [edgeLeaves_eq_of_linked hD (y := Sum.inr l) h, edgeLeaves, Multiset.count_add,
    Multiset.count_eq_zero_of_notMem (notMem_leaves_inr hD _ l),
    card_halfEdge_eq_succ x, leaves_succ_of_inr D _ (D.pair_pair (Sum.inr l)), zero_add,
    Multiset.count_singleton_self]

/-- In a graph without cycles, the reading from a leg meets every other leg of its connected
component. -/
theorem mem_leaves_inr_of_linked {D : Diagram V L} (hD : ¬ D.HasCycle) {l l' : L}
    (h : D.Linked (Sum.inr l) (Sum.inr l')) (hne : l' ≠ l) :
    l' ∈ D.leaves (Fintype.card (HalfEdge V L)) (Sum.inr l) := by
  rcases exists_walk_of_linked_leg h with e | ⟨y, hy, hy'⟩
  · exact absurd (Sum.inr_injective e) hne
  · exact mem_leaves_of_walk (reads_card hD _) hy (eq_inr_of_vertexOf_eq hy')

variable {R : Type*} [CommRing R]

/-- In a graph without cycles whose legs are their own letters, the word read from a leg is the
coefficient of that leg in `Ψ(J, K) + Ψ(K, J)`, for the words `J` and `K` seen through the two
halves of any edge of its connected component. -/
theorem word_inr_eq_legCoeff {D : Diagram V L} (hD : ¬ D.HasCycle)
    {x : HalfEdge V L} {l : L} (h : D.Linked (vertexOf x) (Sum.inr l)) :
    D.word R id (Sum.inr l) =
      legCoeff R l
        (FreeLieAlgebra.rootTensor R L (D.word R id x) (D.word R id (D.pair x)) +
          FreeLieAlgebra.rootTensor R L (D.word R id (D.pair x)) (D.word R id x)) := by
  classical
  have h1 := sum_leaves_tmul_word (R := R) hD id _ x (reads_card hD x)
  have h2 := sum_leaves_tmul_word (R := R) hD id _ (D.pair x) (reads_card hD (D.pair x))
  rw [D.pair_pair] at h2
  have h3 : FreeLieAlgebra.rootTensor R L (D.word R id x) (D.word R id (D.pair x)) +
      FreeLieAlgebra.rootTensor R L (D.word R id (D.pair x)) (D.word R id x) =
      ((D.edgeLeaves x).map fun l' =>
        Finsupp.single l' (1 : R) ⊗ₜ[R] D.word R id (Sum.inr l')).sum := by
    rw [edgeLeaves, Multiset.map_add, Multiset.sum_add]
    exact (congrArg₂ (· + ·) h1 h2).symm
  rw [h3, map_multiset_sum, Multiset.map_map,
    Multiset.sum_map_eq_nsmul_single l, count_edgeLeaves hD h, one_smul, Function.comp_apply,
    legCoeff_single_tmul, if_pos rfl]
  intro l' hl' _
  rw [Function.comp_apply, legCoeff_single_tmul, if_neg hl']

end Finite

end Diagram

end Jacobi

end
