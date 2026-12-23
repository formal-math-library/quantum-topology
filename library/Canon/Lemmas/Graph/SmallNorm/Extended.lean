import Canon.Lemmas.Graph.SmallNorm.Rigid
import Mathlib.Tactic.Linarith

/-!
# The positive vectors of the extended graphs

Each extended graph has a positive vector `x` with `2 x ≤ B x`, so a connected graph of norm at
most two that contains one is equal to it, and no graph of norm below two is one of them or one
of the three infinite graphs.

* `SmallNormGraph.Extended.not_normLE`, `SmallNormGraph.Infinite.not_normLE`: the norms of the
  extended and the infinite graphs are at least two.
* `SmallNormGraph.extended_of_le_forkTwo` and its companions: the recognition.
-/

namespace SmallNormGraph

variable {V : Type*} {A : V → V → ℕ}

/-- The adjacency numbers `B` have a positive vector `x` with `2 x ≤ B x`. -/
def Superharmonic {W : Type*} [Fintype W] (B : W → W → ℕ) : Prop :=
  ∃ x : W → ℕ, (∀ a, 0 < x a) ∧ ∀ a, 2 * x a ≤ ∑ b, B a b * x b

/-- Rigidity for a graph with a positive superharmonic vector of natural numbers. -/
theorem Superharmonic.iso {W : Type*} [Fintype W] [Nonempty W] {B : W → W → ℕ}
    (hB : Superharmonic B) (symm : ∀ v w, A v w = A w v) (conn : (support A).Connected)
    (hN : NormLE A 2) (f : W ↪ V) (hle : ∀ a b, B a b ≤ A (f a) (f b)) : Iso A B := by
  obtain ⟨x, hx, hBx⟩ := hB
  exact iso_of_superharmonic symm conn hN B (fun a => x a) (fun a => Nat.cast_pos.2 (hx a))
    (fun a => by have := hBx a; exact_mod_cast this) f hle

/-- A graph that is one with a superharmonic vector has no bound below `2`. -/
theorem Superharmonic.not_normLE {W : Type*} [Fintype W] [Nonempty W] {B : W → W → ℕ}
    (hB : Superharmonic B) (h : Iso A B) {c : ℝ} (hc : 0 ≤ c) (hc2 : c < 2) : ¬ NormLE A c := by
  obtain ⟨x, hx, hBx⟩ := hB
  obtain ⟨e, he⟩ := h
  exact not_normLE_of_superharmonic B (fun a => x a) (fun a => Nat.cast_pos.2 (hx a))
    (fun a => by have := hBx a; exact_mod_cast this) e.toEmbedding (fun a b => (he a b).ge) hc hc2

/-- The constant vector of a cycle. -/
theorem superharmonic_cycle (n : ℕ) : Superharmonic (onFin (cycleAdj n) (n + 1)) := by
  refine ⟨fun _ => 1, fun _ => one_pos, fun a => le_of_eq ?_⟩
  simp only [onFin, cycleAdj, mul_one, Finset.sum_add_distrib]
  have h1 : ∀ b : Fin (n + 1), (((a : ℕ) + 1) % (n + 1) = b) ↔ b = a + 1 := fun b => by
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    exact eq_comm
  have h2 : ∀ b : Fin (n + 1), (((b : ℕ) + 1) % (n + 1) = a) ↔ b = a - 1 := fun b => by
    rw [eq_sub_iff_add_eq, Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  simp [h1, h2]

/-- The vector `(1, 1, 2, …, 2, 1, 1)` of a path forked at both ends. -/
theorem superharmonic_forkTwo {n : ℕ} (hn : 4 ≤ n) :
    Superharmonic (onFin (forkTwoAdj n) (n + 1)) := by
  let x : ℕ → ℕ := fun i => if i < 2 ∨ n ≤ i + 1 then 1 else 2
  refine ⟨fun i => x i, fun i => by simp only [x]; split_ifs <;> omega, fun a => ?_⟩
  have ha := a.isLt
  simp only [onFin]
  rw [Fin.sum_univ_eq_sum_range (fun b => forkTwoAdj n a b * x b) (n + 1)]
  have key : ∀ s : Finset ℕ, (∀ b ∈ s, b ≤ n ∧ forkTwoAdj n a b = 1) →
      2 * x a ≤ ∑ b ∈ s, x b →
      2 * x a ≤ ∑ b ∈ Finset.range (n + 1), forkTwoAdj n a b * x b := by
    intro s hs h
    refine (h.trans (le_of_eq (Finset.sum_congr rfl fun b hb => ?_))).trans
      (Finset.sum_le_sum_of_subset fun b hb => Finset.mem_range.2 (Nat.lt_succ_of_le (hs b hb).1))
    rw [(hs b hb).2, one_mul]
  have adj : ∀ i j : ℕ,
      (i < n ∧ j < n ∧ ((i + 1 = j ∧ 1 ≤ i) ∨ (j + 1 = i ∧ 1 ≤ j) ∨ (i = 0 ∧ j = 2) ∨
        (i = 2 ∧ j = 0))) ∨ (i + 2 = n ∧ j = n) ∨ (j + 2 = n ∧ i = n) →
      forkTwoAdj n i j = 1 := by
    intro i j hij
    unfold forkTwoAdj forkAdj
    by_cases hij' : i < n ∧ j < n
    · rw [if_pos hij', if_pos]
      omega
    · rw [if_neg hij', if_pos]
      omega
  have xone : ∀ i, (i < 2 ∨ n ≤ i + 1) → x i = 1 := fun i h => if_pos h
  have xtwo : ∀ i, 2 ≤ i → i + 1 < n → x i = 2 := fun i h h' => if_neg (by omega)
  rcases (by omega : (a : ℕ) < 2 ∨ n ≤ a + 1 ∨ ((a : ℕ) = 2 ∧ n = 4) ∨ ((a : ℕ) = 2 ∧ 4 < n) ∨
      (2 < (a : ℕ) ∧ a + 2 = n) ∨ (2 < (a : ℕ) ∧ a + 2 < n)) with h | h | h | h | h | h
  · refine key {2} ?_ ?_
    · intro b hb
      rw [Finset.mem_singleton.1 hb]
      exact ⟨by omega, adj _ _ (by omega)⟩
    · rw [Finset.sum_singleton, xone _ (.inl h), xtwo 2 le_rfl (by omega)]
  · refine key {n - 2} ?_ ?_
    · intro b hb
      rw [Finset.mem_singleton.1 hb]
      exact ⟨by omega, adj _ _ (by omega)⟩
    · rw [Finset.sum_singleton, xone _ (.inr h), xtwo (n - 2) (by omega) (by omega)]
  · refine key {0, 1, 3, 4} ?_ ?_
    · intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      exact ⟨by omega, adj _ _ (by omega)⟩
    · obtain ⟨h1, rfl⟩ := h
      simp [x, h1]
  · refine key {0, 1, 3} ?_ ?_
    · intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      exact ⟨by omega, adj _ _ (by omega)⟩
    · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
        xone 0 (.inl (by omega)), xone 1 (.inl (by omega)), xtwo 3 (by omega) (by omega),
        xtwo a (by omega) (by omega)]
      all_goals omega
  · refine key {n - 3, n - 1, n} ?_ ?_
    · intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      exact ⟨by omega, adj _ _ (by omega)⟩
    · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton, xone (n - 1) (.inr (by omega)), xone n (.inr (by omega)),
        xtwo (n - 3) (by omega) (by omega), xtwo a (by omega) (by omega)]
      all_goals omega
  · refine key {(a : ℕ) - 1, (a : ℕ) + 1} ?_ ?_
    · intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      exact ⟨by omega, adj _ _ (by omega)⟩
    · rw [Finset.sum_pair (by omega), xtwo ((a : ℕ) - 1) (by omega) (by omega),
        xtwo ((a : ℕ) + 1) (by omega) (by omega), xtwo a (by omega) (by omega)]

/-- The vector `(1, 2, 3, 2, 1; 2, 1)` of the tripod. -/
theorem superharmonic_tripod : Superharmonic (onFin tripodAdj 7) :=
  ⟨![1, 2, 3, 2, 1, 2, 1], by decide, by decide⟩

/-- The vector `(1, 2, 3, 4, 3, 2, 1; 2)`. -/
theorem superharmonic_twig_three : Superharmonic (onFin (twigAdj 3 7) 8) :=
  ⟨![1, 2, 3, 4, 3, 2, 1, 2], by decide, by decide⟩

/-- The vector `(2, 4, 6, 5, 4, 3, 2, 1; 3)`. -/
theorem superharmonic_twig_two : Superharmonic (onFin (twigAdj 2 8) 9) :=
  ⟨![2, 4, 6, 5, 4, 3, 2, 1, 3], by decide, by decide⟩

/-- An extended graph has no bound below `2`. -/
theorem Extended.not_normLE (h : Extended A) {c : ℝ} (hc : 0 ≤ c) (hc2 : c < 2) :
    ¬ NormLE A c := by
  rcases h with ⟨n, -, h⟩ | ⟨n, hn, h⟩ | h | h | h
  · exact (superharmonic_cycle n).not_normLE h hc hc2
  · exact (superharmonic_forkTwo hn).not_normLE h hc hc2
  · exact superharmonic_tripod.not_normLE h hc hc2
  · exact superharmonic_twig_three.not_normLE h hc hc2
  · exact superharmonic_twig_two.not_normLE h hc hc2

/-- An infinite model graph has no bound below `2`. -/
theorem Infinite.not_normLE (h : Infinite A) {c : ℝ} (hc : 0 ≤ c) (hc2 : c < 2) :
    ¬ NormLE A c := by
  rcases h with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact not_normLE_of_ray e.toEmbedding (fun i => by simp [he, pathAdj]) hc hc2
  · exact not_normLE_of_ray (Nat.castEmbedding.trans e.toEmbedding)
      (fun i => by simp [he, intPathAdj]) hc hc2
  · exact not_normLE_of_ray ((addRightEmbedding 1).trans e.toEmbedding)
      (fun i => by simp [he, forkAdj]) hc hc2

/-- The graph is the cycle as soon as it contains one. -/
theorem extended_of_le_cycle (symm : ∀ v w, A v w = A w v) (conn : (support A).Connected)
    (hN : NormLE A 2) {n : ℕ} (hn : 1 ≤ n) (f : Fin (n + 1) ↪ V)
    (hle : ∀ a b, onFin (cycleAdj n) (n + 1) a b ≤ A (f a) (f b)) : Extended A :=
  .inl ⟨n, hn, (superharmonic_cycle n).iso symm conn hN f hle⟩

/-- The graph is the doubly forked path as soon as it contains one. -/
theorem extended_of_le_forkTwo (symm : ∀ v w, A v w = A w v) (conn : (support A).Connected)
    (hN : NormLE A 2) {n : ℕ} (hn : 4 ≤ n) (f : Fin (n + 1) ↪ V)
    (hle : ∀ a b, onFin (forkTwoAdj n) (n + 1) a b ≤ A (f a) (f b)) : Extended A :=
  .inr (.inl ⟨n, hn, (superharmonic_forkTwo hn).iso symm conn hN f hle⟩)

end SmallNormGraph
