import Canon.Lemmas.JonesRep.Cable.FaceTower
import Canon.Lemmas.JonesRep.Cable.Coarse

/-!
# The numbers of coarse walks of the three cable models

The coarse walks of `n` cables of `m` strands are the walks on the graph `JonesRep.Cable.Adm r m`.
This file counts them for `(r, m) = (7, 2)`, `(9, 2)` and `(9, 3)`, the three models of the
anyons of the integer-weight subcategories of `(A₁, 5)` and `(A₁, 7)`:

* `card_cpath_succ`: the recursion for the numbers of walks;
* `last_seven_two`, `last_nine_two`, `last_nine_three`: the vertices at which the walks end;
* `card_seven_two_succ`, `card_nine_two_succ`, `card_nine_three_succ`: the recursions of the
  three models, and the numbers of walks of the first few cables;
* `card_seven_two_lt`, `card_nine_two_lt`, `card_nine_three_lt`: the order of the numbers of
  walks to the different vertices, from three cables on (from six cables on for `(9, 2)`);
* `three_le_card_seven_two`, `three_le_card_nine_two`, `three_le_card_nine_three`: from four
  cables on there are at least three walks to every vertex that is reached;
* `card_seven_two_eq_one`, `card_nine_three_eq_one`: in the models `(7, 2)` and `(9, 3)` the
  sectors with exactly one walk, from three cables on, occur at three cables only;
* `card_nine_two_pos`: from three cables on, every sector of the model `(9, 2)` has a walk;
* `card_seven_two_ne`, `card_nine_two_ne`, `card_nine_three_ne`: two different sectors with at
  least two walks have different numbers of walks, except for the pairs `{1, 7}` at four cables
  and `{3, 5}` at four and five cables of the model `(9, 2)`.
-/

namespace JonesRep.Cable

open Face
open Fintype (card)

section General

variable {r m n ℓ : ℕ}

/-- There is one walk without steps to the vertex `1`, and none to the other vertices. -/
theorem card_cpath_zero (hℓ : ℓ < r) : card (CPath r m 0 ℓ) = if ℓ = 1 then 1 else 0 :=
  card_walk_zero (r := r) (adm := Adm r m) ⟨ℓ, hℓ⟩

/-- The number of walks of `n + 1` cables to `ℓ` is the sum of the numbers of walks of `n`
cables to the vertices with an admissible step to `ℓ`. -/
theorem card_cpath_succ (hℓ : ℓ < r) :
    card (CPath r m (n + 1) ℓ) =
      ∑ a ∈ Finset.range r, if Adm r m a ℓ then card (CPath r m n a) else 0 := by
  have h := card_walk_succ (r := r) (adm := Adm r m) (n := n) ⟨ℓ, hℓ⟩
  rw [← Fin.sum_univ_eq_sum_range (fun a => if Adm r m a ℓ then card (CPath r m n a) else 0) r]
  exact h

end General

/-! ### Cables of two strands at `r = 7` -/

/-- The coarse walks of cables of two strands at `r = 7` end at `1`, `3` or `5`. -/
theorem last_seven_two : ∀ {n ℓ : ℕ}, Walk 7 (Adm 7 2) n ℓ → ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5
  | 0, ℓ, c => Or.inl (by rw [← c.vertex_last, c.vertex_zero])
  | n + 1, ℓ, c => by
    have h := last_seven_two (c.init _ rfl)
    obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := c.adm_last
    omega

/-- There is no coarse walk in `CPath 7 2 n ℓ` unless `ℓ` is `1`, `3` or `5`. -/
theorem card_seven_two_eq_zero {n ℓ : ℕ} (hℓ : ¬ (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5)) :
    card (CPath 7 2 n ℓ) = 0 :=
  Fintype.card_eq_zero_iff.2 ⟨fun c => hℓ (last_seven_two c)⟩

/-- The recursion for the numbers of coarse walks of cables of two strands at `r = 7`: the
graph has the edges `1 - 3`, `3 - 3`, `3 - 5` and `5 - 5`. -/
theorem card_seven_two_succ {n k : ℕ} (hk : k = n + 1) :
    card (CPath 7 2 k 1) = card (CPath 7 2 n 3) ∧
      card (CPath 7 2 k 3) = card (CPath 7 2 n 1) + card (CPath 7 2 n 3) + card (CPath 7 2 n 5) ∧
      card (CPath 7 2 k 5) = card (CPath 7 2 n 3) + card (CPath 7 2 n 5) := by
  subst hk
  refine ⟨?_, ?_, ?_⟩
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]

/-- The numbers of coarse walks in `CPath 7 2 2 ℓ` for `ℓ = 1, 3, 5` are `1, 1, 1`. -/
theorem card_seven_two_two :
    card (CPath 7 2 2 1) = 1 ∧ card (CPath 7 2 2 3) = 1 ∧ card (CPath 7 2 2 5) = 1 := by
  have h0 : card (CPath 7 2 0 1) = 1 ∧ card (CPath 7 2 0 3) = 0 ∧ card (CPath 7 2 0 5) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [card_cpath_zero (by norm_num)] <;> simp
  have h1 := card_seven_two_succ (n := 0) (k := 1) rfl
  have h2 := card_seven_two_succ (n := 1) (k := 2) rfl
  omega

/-- The numbers of coarse walks in `CPath 7 2 3 ℓ` for `ℓ = 1, 3, 5` are `1, 3, 2`. -/
theorem card_seven_two_three :
    card (CPath 7 2 3 1) = 1 ∧ card (CPath 7 2 3 3) = 3 ∧ card (CPath 7 2 3 5) = 2 := by
  have h2 := card_seven_two_two
  have h3 := card_seven_two_succ (n := 2) (k := 3) rfl
  omega

/-- From three cables on, the sectors `1`, `5`, `3` have increasing numbers of walks. -/
theorem card_seven_two_lt {n : ℕ} (hn : 3 ≤ n) :
    0 < card (CPath 7 2 n 1) ∧ card (CPath 7 2 n 1) < card (CPath 7 2 n 5) ∧
      card (CPath 7 2 n 5) < card (CPath 7 2 n 3) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := card_seven_two_three
    omega
  | succ n hn ih =>
    have h := card_seven_two_succ (n := n) rfl
    omega

/-- From four cables on, every sector has at least three walks. -/
theorem three_le_card_seven_two {n : ℕ} (hn : 4 ≤ n) {ℓ : ℕ} (hℓ : ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5) :
    3 ≤ card (CPath 7 2 n ℓ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := card_seven_two_succ (n := k) rfl
  have h' := card_seven_two_lt (n := k) (by omega)
  have h'' := card_seven_two_lt (n := k + 1) (by omega)
  rcases hℓ with rfl | rfl | rfl <;> omega

/-- From three cables on, the only sector with exactly one walk is the sector `1` of three
cables. -/
theorem card_seven_two_eq_one {n ℓ : ℕ} (hn : 3 ≤ n) (h : card (CPath 7 2 n ℓ) = 1) :
    n = 3 ∧ ℓ = 1 := by
  obtain ⟨c⟩ : Nonempty (Walk 7 (Adm 7 2) n ℓ) :=
    Fintype.card_pos_iff.1 (lt_of_lt_of_eq Nat.one_pos h.symm)
  have hℓ := last_seven_two c
  by_cases h4 : 4 ≤ n
  · have t := three_le_card_seven_two h4 hℓ
    omega
  · obtain rfl : n = 3 := by omega
    obtain ⟨t1, t3, t5⟩ := card_seven_two_three
    rcases hℓ with rfl | rfl | rfl <;> omega

/-- From three cables on, two different sectors with at least two walks have different numbers
of walks. -/
theorem card_seven_two_ne {n : ℕ} (hn : 3 ≤ n) (i j : Fin 7) (hij : i ≠ j) :
    card (CPath 7 2 n i) ≠ card (CPath 7 2 n j) ∨ card (CPath 7 2 n i) ≤ 1 ∨
      card (CPath 7 2 n j) ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := card_seven_two_lt hn
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  by_cases hi : (i : ℕ) = 1 ∨ (i : ℕ) = 3 ∨ (i : ℕ) = 5
  · by_cases hj : (j : ℕ) = 1 ∨ (j : ℕ) = 3 ∨ (j : ℕ) = 5
    · left
      rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;> rw [hi, hj] <;> omega
    · right
      right
      rw [card_seven_two_eq_zero hj]
      exact Nat.zero_le 1
  · right
    left
    rw [card_seven_two_eq_zero hi]
    exact Nat.zero_le 1

/-! ### Cables of two strands at `r = 9` -/

/-- The coarse walks of cables of two strands at `r = 9` end at `1`, `3`, `5` or `7`. -/
theorem last_nine_two : ∀ {n ℓ : ℕ}, Walk 9 (Adm 9 2) n ℓ → ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7
  | 0, ℓ, c => Or.inl (by rw [← c.vertex_last, c.vertex_zero])
  | n + 1, ℓ, c => by
    have h := last_nine_two (c.init _ rfl)
    obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := c.adm_last
    omega

/-- There is no coarse walk in `CPath 9 2 n ℓ` unless `ℓ` is `1`, `3`, `5` or `7`. -/
theorem card_nine_two_eq_zero {n ℓ : ℕ} (hℓ : ¬ (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7)) :
    card (CPath 9 2 n ℓ) = 0 :=
  Fintype.card_eq_zero_iff.2 ⟨fun c => hℓ (last_nine_two c)⟩

/-- The recursion for the numbers of coarse walks of cables of two strands at `r = 9`: the
graph has the edges `1 - 3`, `3 - 3`, `3 - 5`, `5 - 5`, `5 - 7` and `7 - 7`. -/
theorem card_nine_two_succ {n k : ℕ} (hk : k = n + 1) :
    card (CPath 9 2 k 1) = card (CPath 9 2 n 3) ∧
      card (CPath 9 2 k 3) = card (CPath 9 2 n 1) + card (CPath 9 2 n 3) + card (CPath 9 2 n 5) ∧
      card (CPath 9 2 k 5) = card (CPath 9 2 n 3) + card (CPath 9 2 n 5) + card (CPath 9 2 n 7) ∧
      card (CPath 9 2 k 7) = card (CPath 9 2 n 5) + card (CPath 9 2 n 7) := by
  subst hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]

/-- The numbers of coarse walks in `CPath 9 2 2 ℓ` for `ℓ = 1, 3, 5, 7` are `1, 1, 1, 0`. -/
theorem card_nine_two_two :
    card (CPath 9 2 2 1) = 1 ∧ card (CPath 9 2 2 3) = 1 ∧ card (CPath 9 2 2 5) = 1 ∧
      card (CPath 9 2 2 7) = 0 := by
  have h0 : card (CPath 9 2 0 1) = 1 ∧ card (CPath 9 2 0 3) = 0 ∧ card (CPath 9 2 0 5) = 0 ∧
      card (CPath 9 2 0 7) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [card_cpath_zero (by norm_num)] <;> simp
  have h1 := card_nine_two_succ (n := 0) (k := 1) rfl
  have h2 := card_nine_two_succ (n := 1) (k := 2) rfl
  omega

/-- The numbers of coarse walks in `CPath 9 2 3 ℓ` for `ℓ = 1, 3, 5, 7` are `1, 3, 2, 1`. -/
theorem card_nine_two_three :
    card (CPath 9 2 3 1) = 1 ∧ card (CPath 9 2 3 3) = 3 ∧ card (CPath 9 2 3 5) = 2 ∧
      card (CPath 9 2 3 7) = 1 := by
  have h2 := card_nine_two_two
  have h3 := card_nine_two_succ (n := 2) (k := 3) rfl
  omega

/-- The numbers of coarse walks in `CPath 9 2 4 ℓ` for `ℓ = 1, 3, 5, 7` are `3, 6, 6, 3`. -/
theorem card_nine_two_four :
    card (CPath 9 2 4 1) = 3 ∧ card (CPath 9 2 4 3) = 6 ∧ card (CPath 9 2 4 5) = 6 ∧
      card (CPath 9 2 4 7) = 3 := by
  have h3 := card_nine_two_three
  have h4 := card_nine_two_succ (n := 3) (k := 4) rfl
  omega

/-- The numbers of coarse walks in `CPath 9 2 5 ℓ` for `ℓ = 1, 3, 5, 7` are `6, 15, 15, 9`. -/
theorem card_nine_two_five :
    card (CPath 9 2 5 1) = 6 ∧ card (CPath 9 2 5 3) = 15 ∧ card (CPath 9 2 5 5) = 15 ∧
      card (CPath 9 2 5 7) = 9 := by
  have h4 := card_nine_two_four
  have h5 := card_nine_two_succ (n := 4) (k := 5) rfl
  omega

/-- The numbers of coarse walks in `CPath 9 2 6 ℓ` for `ℓ = 1, 3, 5, 7` are `15, 36, 39, 24`. -/
theorem card_nine_two_six :
    card (CPath 9 2 6 1) = 15 ∧ card (CPath 9 2 6 3) = 36 ∧ card (CPath 9 2 6 5) = 39 ∧
      card (CPath 9 2 6 7) = 24 := by
  have h5 := card_nine_two_five
  have h6 := card_nine_two_succ (n := 5) (k := 6) rfl
  omega

/-- From six cables on, the sectors `1`, `7`, `3`, `5` have increasing numbers of walks. -/
theorem card_nine_two_lt {n : ℕ} (hn : 6 ≤ n) :
    0 < card (CPath 9 2 n 1) ∧ card (CPath 9 2 n 1) < card (CPath 9 2 n 7) ∧
      card (CPath 9 2 n 7) < card (CPath 9 2 n 3) ∧
      card (CPath 9 2 n 3) < card (CPath 9 2 n 5) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := card_nine_two_six
    omega
  | succ n hn ih =>
    have h := card_nine_two_succ (n := n) rfl
    omega

/-- From three cables on, every sector has a walk. -/
theorem card_nine_two_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < card (CPath 9 2 n 1) ∧ 0 < card (CPath 9 2 n 3) ∧ 0 < card (CPath 9 2 n 5) ∧
      0 < card (CPath 9 2 n 7) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := card_nine_two_three
    omega
  | succ n hn ih =>
    have h := card_nine_two_succ (n := n) rfl
    omega

/-- From four cables on, every sector has at least three walks. -/
theorem three_le_card_nine_two {n : ℕ} (hn : 4 ≤ n) {ℓ : ℕ}
    (hℓ : ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) : 3 ≤ card (CPath 9 2 n ℓ) := by
  have hall : 3 ≤ card (CPath 9 2 n 1) ∧ 3 ≤ card (CPath 9 2 n 3) ∧
      3 ≤ card (CPath 9 2 n 5) ∧ 3 ≤ card (CPath 9 2 n 7) := by
    induction n, hn using Nat.le_induction with
    | base =>
      have h := card_nine_two_four
      omega
    | succ n hn ih =>
      have h := card_nine_two_succ (n := n) rfl
      omega
  rcases hℓ with rfl | rfl | rfl | rfl <;> omega

/-- From three cables on, two different sectors with at least two walks have different numbers
of walks, except for the sectors `1` and `7` at four cables and the sectors `3` and `5` at four
and at five cables. -/
theorem card_nine_two_ne {n : ℕ} (hn : 3 ≤ n) (i j : Fin 9) (hij : i ≠ j)
    (h17 : n = 4 → ¬ ((i : ℕ) = 1 ∧ (j : ℕ) = 7) ∧ ¬ ((i : ℕ) = 7 ∧ (j : ℕ) = 1))
    (h35 : n = 4 ∨ n = 5 → ¬ ((i : ℕ) = 3 ∧ (j : ℕ) = 5) ∧ ¬ ((i : ℕ) = 5 ∧ (j : ℕ) = 3)) :
    card (CPath 9 2 n i) ≠ card (CPath 9 2 n j) ∨ card (CPath 9 2 n i) ≤ 1 ∨
      card (CPath 9 2 n j) ≤ 1 := by
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  by_cases hi : (i : ℕ) = 1 ∨ (i : ℕ) = 3 ∨ (i : ℕ) = 5 ∨ (i : ℕ) = 7
  · by_cases hj : (j : ℕ) = 1 ∨ (j : ℕ) = 3 ∨ (j : ℕ) = 5 ∨ (j : ℕ) = 7
    · have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n := by omega
      rcases hcases with rfl | rfl | rfl | h6
      · obtain ⟨t1, t3, t5, t7⟩ := card_nine_two_three
        rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
          rw [hi, hj] <;> omega
      · obtain ⟨t1, t3, t5, t7⟩ := card_nine_two_four
        have h17' := h17 rfl
        have h35' := h35 (Or.inl rfl)
        rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
          rw [hi, hj] <;> omega
      · obtain ⟨t1, t3, t5, t7⟩ := card_nine_two_five
        have h35' := h35 (Or.inr rfl)
        rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
          rw [hi, hj] <;> omega
      · obtain ⟨t1, t3, t5, t7⟩ := card_nine_two_lt h6
        left
        rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
          rw [hi, hj] <;> omega
    · right
      right
      rw [card_nine_two_eq_zero hj]
      exact Nat.zero_le 1
  · right
    left
    rw [card_nine_two_eq_zero hi]
    exact Nat.zero_le 1

/-! ### Cables of three strands at `r = 9` -/

/-- The coarse walks of `n` cables of three strands at `r = 9` end at a vertex among
`1, …, 8` of the parity of `n + 1`. -/
theorem last_nine_three : ∀ {n ℓ : ℕ}, Walk 9 (Adm 9 3) n ℓ → 0 < ℓ ∧ ℓ < 9 ∧ (ℓ + n) % 2 = 1
  | 0, ℓ, c => by
    have h : ℓ = 1 := by rw [← c.vertex_last, c.vertex_zero]
    omega
  | n + 1, ℓ, c => by
    have h := last_nine_three (c.init _ rfl)
    have hlt := c.vertex_lt (le_refl (n + 1))
    rw [c.vertex_last] at hlt
    obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := c.adm_last
    omega

/-- There are no coarse walks in `CPath 9 3 n ℓ` when `ℓ = 0`, when `9 ≤ ℓ`, or when `ℓ + n` is
even. -/
theorem card_nine_three_eq_zero {n ℓ : ℕ} (h : ℓ = 0 ∨ 9 ≤ ℓ ∨ (ℓ + n) % 2 = 0) :
    card (CPath 9 3 n ℓ) = 0 :=
  Fintype.card_eq_zero_iff.2 ⟨fun c => by
    have h' := last_nine_three c
    omega⟩

/-- The recursion for the numbers of coarse walks of cables of three strands at `r = 9`: the
vertex `1` is joined to `4`, the vertex `3` to `2, 4, 6`, the vertex `5` to `2, 4, 6, 8` and
the vertex `7` to `4, 6`. -/
theorem card_nine_three_succ {n k : ℕ} (hk : k = n + 1) :
    card (CPath 9 3 k 1) = card (CPath 9 3 n 4) ∧
      card (CPath 9 3 k 2) = card (CPath 9 3 n 3) + card (CPath 9 3 n 5) ∧
      card (CPath 9 3 k 3) = card (CPath 9 3 n 2) + card (CPath 9 3 n 4) + card (CPath 9 3 n 6) ∧
      card (CPath 9 3 k 4) =
        card (CPath 9 3 n 1) + card (CPath 9 3 n 3) + card (CPath 9 3 n 5) + card (CPath 9 3 n 7) ∧
      card (CPath 9 3 k 5) =
        card (CPath 9 3 n 2) + card (CPath 9 3 n 4) + card (CPath 9 3 n 6) + card (CPath 9 3 n 8) ∧
      card (CPath 9 3 k 6) = card (CPath 9 3 n 3) + card (CPath 9 3 n 5) + card (CPath 9 3 n 7) ∧
      card (CPath 9 3 k 7) = card (CPath 9 3 n 4) + card (CPath 9 3 n 6) ∧
      card (CPath 9 3 k 8) = card (CPath 9 3 n 5) := by
  subst hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]
  · rw [card_cpath_succ (by norm_num)]
    simp [Finset.sum_range_succ, Adm]

/-- The numbers of coarse walks in `CPath 9 3 2 ℓ` for `ℓ = 1, 3, 5, 7` are `1, 1, 1, 1`. -/
theorem card_nine_three_two :
    card (CPath 9 3 2 1) = 1 ∧ card (CPath 9 3 2 3) = 1 ∧ card (CPath 9 3 2 5) = 1 ∧
      card (CPath 9 3 2 7) = 1 := by
  have h0 : card (CPath 9 3 0 1) = 1 ∧ card (CPath 9 3 0 3) = 0 ∧ card (CPath 9 3 0 5) = 0 ∧
      card (CPath 9 3 0 7) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [card_cpath_zero (by norm_num)] <;> simp
  obtain ⟨-, a2, -, a4, -, a6, -, a8⟩ := card_nine_three_succ (n := 0) (k := 1) rfl
  obtain ⟨b1, -, b3, -, b5, -, b7, -⟩ := card_nine_three_succ (n := 1) (k := 2) rfl
  omega

/-- The numbers of coarse walks in `CPath 9 3 3 ℓ` for `ℓ = 2, 4, 6, 8` are `2, 4, 3, 1`. -/
theorem card_nine_three_three :
    card (CPath 9 3 3 2) = 2 ∧ card (CPath 9 3 3 4) = 4 ∧ card (CPath 9 3 3 6) = 3 ∧
      card (CPath 9 3 3 8) = 1 := by
  have h2 := card_nine_three_two
  obtain ⟨-, a2, -, a4, -, a6, -, a8⟩ := card_nine_three_succ (n := 2) (k := 3) rfl
  omega

/-- From three cables on, the sectors have increasing numbers of walks in the order
`8, 2, 6, 4` for an odd number of cables, and in the order `1, 7, 3, 5` for an even number. -/
theorem card_nine_three_lt {n : ℕ} (hn : 3 ≤ n) :
    (n % 2 = 1 → 0 < card (CPath 9 3 n 8) ∧ card (CPath 9 3 n 8) < card (CPath 9 3 n 2) ∧
      card (CPath 9 3 n 2) < card (CPath 9 3 n 6) ∧
      card (CPath 9 3 n 6) < card (CPath 9 3 n 4)) ∧
    (n % 2 = 0 → 0 < card (CPath 9 3 n 1) ∧ card (CPath 9 3 n 1) < card (CPath 9 3 n 7) ∧
      card (CPath 9 3 n 7) < card (CPath 9 3 n 3) ∧
      card (CPath 9 3 n 3) < card (CPath 9 3 n 5)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩
    have h := card_nine_three_three
    omega
  | succ n hn ih =>
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := card_nine_three_succ (n := n) rfl
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨e1, e2, e3, e4⟩ := ih.2 (by omega)
      omega
    · obtain ⟨e1, e2, e3, e4⟩ := ih.1 (by omega)
      omega

/-- From four cables on, every vertex that is reached is reached by at least three walks. -/
theorem three_le_card_nine_three {n ℓ : ℕ} (hn : 4 ≤ n) (h0 : 0 < ℓ) (h9 : ℓ < 9)
    (hpar : (ℓ + n) % 2 = 1) : 3 ≤ card (CPath 9 3 n ℓ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := card_nine_three_succ (n := k) rfl
  obtain ⟨o, e⟩ := card_nine_three_lt (n := k) (by omega)
  obtain ⟨o', e'⟩ := card_nine_three_lt (n := k + 1) (by omega)
  by_cases hk : k % 2 = 1
  · obtain ⟨e1, e2, e3, e4⟩ := o hk
    obtain ⟨f1, f2, f3, f4⟩ := e' (by omega)
    have hℓ : ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7 := by omega
    rcases hℓ with rfl | rfl | rfl | rfl <;> omega
  · obtain ⟨e1, e2, e3, e4⟩ := e (by omega)
    obtain ⟨f1, f2, f3, f4⟩ := o' (by omega)
    have hℓ : ℓ = 2 ∨ ℓ = 4 ∨ ℓ = 6 ∨ ℓ = 8 := by omega
    rcases hℓ with rfl | rfl | rfl | rfl <;> omega

/-- From three cables on, the only sector with exactly one walk is the sector `8` of three
cables. -/
theorem card_nine_three_eq_one {n ℓ : ℕ} (hn : 3 ≤ n) (h : card (CPath 9 3 n ℓ) = 1) :
    n = 3 ∧ ℓ = 8 := by
  obtain ⟨c⟩ : Nonempty (Walk 9 (Adm 9 3) n ℓ) :=
    Fintype.card_pos_iff.1 (lt_of_lt_of_eq Nat.one_pos h.symm)
  obtain ⟨h0, h9, hpar⟩ := last_nine_three c
  by_cases h4 : 4 ≤ n
  · have h3 := three_le_card_nine_three h4 h0 h9 hpar
    omega
  · obtain rfl : n = 3 := by omega
    obtain ⟨t2, t4, t6, t8⟩ := card_nine_three_three
    have hℓ : ℓ = 2 ∨ ℓ = 4 ∨ ℓ = 6 ∨ ℓ = 8 := by omega
    rcases hℓ with rfl | rfl | rfl | rfl <;> omega

/-- From three cables on, two different sectors with at least two walks have different numbers
of walks. -/
theorem card_nine_three_ne {n : ℕ} (hn : 3 ≤ n) (i j : Fin 9) (hij : i ≠ j) :
    card (CPath 9 3 n i) ≠ card (CPath 9 3 n j) ∨ card (CPath 9 3 n i) ≤ 1 ∨
      card (CPath 9 3 n j) ≤ 1 := by
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  by_cases hi : (i : ℕ) = 0 ∨ 9 ≤ (i : ℕ) ∨ ((i : ℕ) + n) % 2 = 0
  · right
    left
    rw [card_nine_three_eq_zero hi]
    exact Nat.zero_le 1
  by_cases hj : (j : ℕ) = 0 ∨ 9 ≤ (j : ℕ) ∨ ((j : ℕ) + n) % 2 = 0
  · right
    right
    rw [card_nine_three_eq_zero hj]
    exact Nat.zero_le 1
  left
  obtain ⟨o, e⟩ := card_nine_three_lt hn
  by_cases hk : n % 2 = 1
  · obtain ⟨e1, e2, e3, e4⟩ := o hk
    have hi' : (i : ℕ) = 2 ∨ (i : ℕ) = 4 ∨ (i : ℕ) = 6 ∨ (i : ℕ) = 8 := by omega
    have hj' : (j : ℕ) = 2 ∨ (j : ℕ) = 4 ∨ (j : ℕ) = 6 ∨ (j : ℕ) = 8 := by omega
    rcases hi' with hi' | hi' | hi' | hi' <;> rcases hj' with hj' | hj' | hj' | hj' <;>
      rw [hi', hj'] <;> omega
  · obtain ⟨e1, e2, e3, e4⟩ := e (by omega)
    have hi' : (i : ℕ) = 1 ∨ (i : ℕ) = 3 ∨ (i : ℕ) = 5 ∨ (i : ℕ) = 7 := by omega
    have hj' : (j : ℕ) = 1 ∨ (j : ℕ) = 3 ∨ (j : ℕ) = 5 ∨ (j : ℕ) = 7 := by omega
    rcases hi' with hi' | hi' | hi' | hi' <;> rcases hj' with hj' | hj' | hj' | hj' <;>
      rw [hi', hj'] <;> omega

end JonesRep.Cable
