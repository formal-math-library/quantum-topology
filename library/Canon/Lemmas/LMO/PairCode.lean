import Canon.Lemmas.LMO.TreeClosure

/-!
# The formula for `ι_2` on the codes of two chords on one circle

For `n = 2` a circle with four feet is replaced by `T_4^2`, the sum of the three ways of joining
the four feet in pairs by two edges, and the four legs are glued along the two chords. Each of
the three terms closes up to circles without vertices: two circles when the edges join the feet
of each chord, one circle otherwise. So the formula sends both codes of two chords on one circle
to `δ² + 2δ` times the empty graph, where `δ` is the value of a circle without vertices.

More generally the formula for `ι_n` vanishes on the codes with fewer than `2n` feet for each
circle.
-/

noncomputable section

namespace LMO

open Jacobi ChordDiagram

open tree forest

variable (R : Type*) [CommRing R]

/-- A graph without trivalent vertices is determined by the legs that its edges join. -/
theorem eq_chords {n : ℕ} (D : Diagram (Fin 0) (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ i, f (f i) = i) (hf' : ∀ i, f i ≠ i)
    (h : ∀ i, D.pair (Sum.inr i) = Sum.inr (f i)) : D = chords f hf hf' := by
  apply Diagram.ext
  rintro (⟨v, _⟩ | i)
  · exact v.elim0
  · rw [h]
    rfl

/-- In the disjoint union of a graph without trivalent vertices on the legs of a set `B` and of
another on the other legs, every edge joins two legs of `B` or two legs outside `B`. -/
theorem sum_pair_mem {α : Type} [DecidableEq α] (B : Finset α)
    (E₁ : Diagram (Fin 0) {a // a ∈ B}) (E₂ : Diagram (Fin 0) {a // a ∉ B}) (i : α) :
    ∃ j, (((E₁.sum E₂).relabelLegs (Equiv.sumCompl (· ∈ B))).relabel
        (Equiv.sumEmpty (Fin 0) (Fin 0))).pair (Sum.inr i) = Sum.inr j ∧ j ≠ i ∧
      (j ∈ B ↔ i ∈ B) := by
  by_cases hi : i ∈ B
  · rcases h : E₁.pair (Sum.inr ⟨i, hi⟩) with ⟨v, _⟩ | b
    · exact v.elim0
    · have hne : b.1 ≠ i := by
        intro hb
        have hb' : b = ⟨i, hi⟩ := Subtype.ext hb
        rw [hb'] at h
        exact E₁.pair_ne _ h
      refine ⟨b.1, ?_, hne, iff_of_true b.2 hi⟩
      rw [Diagram.relabel, Diagram.map_pair, Diagram.relabelLegs, Diagram.map_pair]
      have h1 : (Diagram.legEquiv (Fin 0 ⊕ Fin 0) (Equiv.sumCompl (· ∈ B))).symm
          ((Diagram.vertexEquiv α (Equiv.sumEmpty (Fin 0) (Fin 0))).symm (Sum.inr i)) =
          Diagram.sumEquiv (Fin 0) (Fin 0) _ _ (Sum.inl (Sum.inr ⟨i, hi⟩)) := by
        rw [Equiv.symm_apply_eq]
        change _ = Sum.inr ((Equiv.sumCompl (· ∈ B)) (Sum.inl ⟨i, hi⟩))
        rfl
      rw [h1, Diagram.sum_pair_inl, h]
      rfl
  · rcases h : E₂.pair (Sum.inr ⟨i, hi⟩) with ⟨v, _⟩ | b
    · exact v.elim0
    · have hne : b.1 ≠ i := by
        intro hb
        have hb' : b = ⟨i, hi⟩ := Subtype.ext hb
        rw [hb'] at h
        exact E₂.pair_ne _ h
      refine ⟨b.1, ?_, hne, iff_of_false b.2 hi⟩
      rw [Diagram.relabel, Diagram.map_pair, Diagram.relabelLegs, Diagram.map_pair]
      have h1 : (Diagram.legEquiv (Fin 0 ⊕ Fin 0) (Equiv.sumCompl (· ∈ B))).symm
          ((Diagram.vertexEquiv α (Equiv.sumEmpty (Fin 0) (Fin 0))).symm (Sum.inr i)) =
          Diagram.sumEquiv (Fin 0) (Fin 0) _ _ (Sum.inr (Sum.inr ⟨i, hi⟩)) := by
        rw [Equiv.symm_apply_eq]
        change _ = Sum.inr ((Equiv.sumCompl (· ∈ B)) (Sum.inr ⟨i, hi⟩))
        rfl
      rw [h1, Diagram.sum_pair_inr, h]
      rfl

variable [Algebra ℚ R]

/-- The element `T` on a set of two legs is the class of a graph without trivalent vertices. -/
theorem treeOn_two (β : Type) [Fintype β] [LinearOrder β] [DecidableEq β]
    (h : Fintype.card β = 2) : ∃ E : Diagram (Fin 0) β, treeOn R β = E.cls R := by
  refine ⟨(comb (1 : Equiv.Perm (Fin 0))).relabelLegs
    (Fintype.orderIsoFinOfCardEq β h).toEquiv, ?_⟩
  rw [treeOn_eq R β 0 h, tree_zero, Space.relabelLegs_cls]

/-- The term of `T_4^2` for a group `B` of two of the four legs: the two edges that join the two
legs of `B` and the two other legs. -/
theorem forest_two_term (B : Finset (Fin 4)) (hB : B.card = 2) (f : Fin 4 → Fin 4)
    (hf : ∀ i, f (f i) = i) (hf' : ∀ i, f i ≠ i)
    (hfB : ∀ i j : Fin 4, j ≠ i → (j ∈ B ↔ i ∈ B) → j = f i) :
    Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (treeOn R {a // a ∈ B}) (forest R 1 {a // a ∉ B})) =
      (chords f hf hf').cls R := by
  have h1 : Fintype.card {a // a ∈ B} = 2 := by rw [Fintype.card_coe, hB]
  have h2 : Fintype.card {a // a ∉ B} = 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hB, Fintype.card_fin]
  obtain ⟨E₁, hE₁⟩ := treeOn_two R {a // a ∈ B} h1
  obtain ⟨E₂, hE₂⟩ := treeOn_two R {a // a ∉ B} h2
  rw [forest_one, hE₁, hE₂, Space.union_cls_cls, Space.relabelLegs_cls,
    ← Diagram.cls_relabel _ (Equiv.sumEmpty (Fin 0) (Fin 0))]
  congr 1
  refine eq_chords _ f hf hf' fun i => ?_
  obtain ⟨j, hj, hji, hjB⟩ := sum_pair_mem B E₁ E₂ i
  rw [hj, hfB i j hji hjB]

/-- The term of `T_4^2` for a group of more than two of the four legs vanishes. -/
theorem forest_two_term_eq_zero (B : Finset (Fin 4)) (hB : 2 < B.card) :
    Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (treeOn R {a // a ∈ B}) (forest R 1 {a // a ∉ B})) = 0 := by
  have h2 : Fintype.card {a // a ∉ B} < 2 * 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    omega
  rw [forest_eq_zero R 1 _ h2, map_zero, map_zero]

/-- `T_4^2` is the sum of the three ways of joining four legs in pairs by two edges. -/
theorem forest_two_four :
    forest R 2 (Fin 4) =
      (chords ![1, 0, 3, 2] (by decide) (by decide)).cls R +
        (chords ![2, 3, 0, 1] (by decide) (by decide)).cls R +
        (chords ![3, 2, 1, 0] (by decide) (by decide)).cls R := by
  rw [forest]
  refine (Finset.sum_congr (s₂ := {{0, 1}, {0, 2}, {0, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3},
    {0, 1, 2, 3}}) (by decide) fun _ _ => rfl).trans ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    forest_two_term R {0, 1} (by decide) ![1, 0, 3, 2] (by decide) (by decide) (by decide),
    forest_two_term R {0, 2} (by decide) ![2, 3, 0, 1] (by decide) (by decide) (by decide),
    forest_two_term R {0, 3} (by decide) ![3, 2, 1, 0] (by decide) (by decide) (by decide),
    forest_two_term_eq_zero R {0, 1, 2} (by decide),
    forest_two_term_eq_zero R {0, 1, 3} (by decide),
    forest_two_term_eq_zero R {0, 2, 3} (by decide),
    forest_two_term_eq_zero R {0, 1, 2, 3} (by decide), add_zero, add_zero, add_zero, add_zero,
    add_assoc]

omit [Algebra ℚ R] in
/-- The closure of a graph without trivalent vertices on four legs along a matching of its legs
is the empty graph, times `δ` for every circle that closes up. -/
theorem contract_chords (δ : R) (f : Fin 4 → Fin 4) (hf : ∀ i, f (f i) = i)
    (hf' : ∀ i, f i ≠ i) (m : Fin 4 → Fin 4) (hm : ∀ l, m (m l) = l) (hne : ∀ l, m l ≠ l) :
    Space.relabelLegs R (noLegs m hne)
        (Space.contract R δ m hm ((chords f hf hf').cls R)) =
      δ ^ (chords f hf hf').glueLoops m • 1 := by
  rw [Space.contract_cls, map_smul, Space.relabelLegs_cls, Space.one_def]
  congr 2
  exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim]

/-- The closure of `T_4^2` along a matching of its four legs: the empty graph, counted with a
power of `δ` for each of the three ways of joining the legs in pairs. -/
theorem contract_forest_two_four (δ : R) (m₀ : Fin 4 → Fin 4) (hm₀ : ∀ l, m₀ (m₀ l) = l)
    (hne : ∀ l, m₀ l ≠ l) (m : Fin 4 → Fin 4) (hm : ∀ l, m (m l) = l)
    (e : {l // m l = l} ≃ Empty) (x : Space R (Fin 4)) (hmm : m = m₀)
    (hx : x = forest R 2 (Fin 4)) :
    Space.relabelLegs R e (Space.contract R δ m hm x) =
      (δ ^ (chords ![1, 0, 3, 2] (by decide) (by decide)).glueLoops m₀ +
        δ ^ (chords ![2, 3, 0, 1] (by decide) (by decide)).glueLoops m₀ +
        δ ^ (chords ![3, 2, 1, 0] (by decide) (by decide)).glueLoops m₀) • 1 := by
  subst hmm hx
  have he : e = noLegs m hne := Subsingleton.elim _ _
  subst he
  rw [forest_two_four, map_add, map_add, map_add, map_add, contract_chords, contract_chords,
    contract_chords, add_smul, add_smul]

/-- For `n = 2` the formula sends the word `0 0 1 1` of two chords side by side to `δ² + 2δ`
times the empty graph: the two edges that join the feet of each chord close two circles, the
two other pairs of edges close one. -/
theorem iota.code_two_side (δ : R) :
    iota.code R δ 2 ![[0, 0, 1, 1]] = (δ ^ 2 + 2 * δ) • 1 := by
  rw [iota.code_eq R δ 2 _ [[0, 0, 1, 1]] rfl, dif_pos (by decide)]
  refine (contract_forest_two_four R δ ![1, 0, 3, 2] (by decide) (by decide) _ _ _ _
    (funext (show ∀ x : Fin 4, (partner (letters [[0, 0, 1, 1]]) x : Fin 4) =
      (![1, 0, 3, 2] : Fin 4 → Fin 4) x by decide)) (iota.forestCircles_single R 2 4)).trans ?_
  rw [show (chords ![1, 0, 3, 2] (by decide) (by decide)).glueLoops ![1, 0, 3, 2] = 2 by decide,
    show (chords ![2, 3, 0, 1] (by decide) (by decide)).glueLoops ![1, 0, 3, 2] = 1 by decide,
    show (chords ![3, 2, 1, 0] (by decide) (by decide)).glueLoops ![1, 0, 3, 2] = 1 by decide]
  congr 1
  ring

/-- For `n = 2` the formula sends the word `0 1 0 1` of two crossing chords to `δ² + 2δ` times
the empty graph. -/
theorem iota.code_two_cross (δ : R) :
    iota.code R δ 2 ![[0, 1, 0, 1]] = (δ ^ 2 + 2 * δ) • 1 := by
  rw [iota.code_eq R δ 2 _ [[0, 1, 0, 1]] rfl, dif_pos (by decide)]
  refine (contract_forest_two_four R δ ![2, 3, 0, 1] (by decide) (by decide) _ _ _ _
    (funext (show ∀ x : Fin 4, (partner (letters [[0, 1, 0, 1]]) x : Fin 4) =
      (![2, 3, 0, 1] : Fin 4 → Fin 4) x by decide)) (iota.forestCircles_single R 2 4)).trans ?_
  rw [show (chords ![1, 0, 3, 2] (by decide) (by decide)).glueLoops ![2, 3, 0, 1] = 1 by decide,
    show (chords ![2, 3, 0, 1] (by decide) (by decide)).glueLoops ![2, 3, 0, 1] = 2 by decide,
    show (chords ![3, 2, 1, 0] (by decide) (by decide)).glueLoops ![2, 3, 0, 1] = 1 by decide]
  congr 1
  ring

/-- The formula for `ι_n` vanishes on a family of `k` words with fewer than `2nk` letters in
all: one of the circles has fewer than `2n` feet. -/
theorem iota.code_eq_zero_of_lt (δ : R) (n : ℕ) {k : ℕ} (w : Fin k → List ℕ)
    (h : ∑ c, (w c).length < 2 * n * k) : iota.code R δ n w = 0 := by
  unfold iota.code
  split_ifs with hp
  · have hs : ((List.ofFn w).map List.length).sum = ∑ c, (w c).length := by
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    have hl : ((List.ofFn w).map List.length).length = k := by
      rw [List.length_map, List.length_ofFn]
    rw [iota.forestCircles_eq_zero R n _ (by rw [hs, hl]; exact h), map_zero, map_zero]
  · rfl

end LMO

end
