/-
The weights of the odd orthogonal groups in terms of Young diagrams.
-/
import Canon.Lemmas.BoxRule.Rows

/-!
# Young diagrams and the weights of `SO(2n+1)`

The irreducible representations of `O(2n+1)` have the Young diagrams with at most `2n+1` boxes in
the first two columns as labels.  Such a representation stays irreducible over `SO(2n+1)`, and it is
determined by the weight of its restriction and by the parity of the number of boxes.

* `TubaWenzl.oddWeight`: the weight of the restriction.
* `TubaWenzl.eq_of_oddWeight_eq`, `TubaWenzl.exists_oddWeight_eq`: weight and parity determine the
  diagram, and all dominant weights occur with both parities.
* `TubaWenzl.adjacent_iff_oddWeight`: one box more or less changes the parity and adds a weight of
  the vector representation, the weight `0` only if no entry of the weight is zero.
-/

open Finset

namespace TubaWenzl

open BWMAlgebra YoungDiagram

variable {n : ℕ} {μ ν : YoungDiagram}

/-- The highest weight of the restriction to `SO(2n+1)` of the irreducible representation of
`O(2n+1)` with the diagram `μ`: a box in the row `i` counts for `ε i`, and one in the row opposite
to it against it. -/
def oddWeight (n : ℕ) (μ : YoungDiagram) (i : Fin n) : ℤ :=
  μ.rowLen i - μ.rowLen (2 * n - i)

/-- A vector of the standard basis, in terms of the values of the indices. -/
theorem single_apply_val {m : ℕ} (k l : Fin m) (a : ℤ) :
    (Pi.single k a : Fin m → ℤ) l = if (l : ℕ) = k then a else 0 := by
  simp only [Pi.single_apply, Fin.ext_iff]

/-- Of two opposite rows with more than two boxes together one is empty. -/
theorem rowLen_opposite (h : μ.colLen 0 + μ.colLen 1 ≤ 2 * n + 1) {i : ℕ} (hi : 2 ≤ μ.rowLen i) :
    μ.rowLen (2 * n - i) = 0 := by
  have h1 : i < μ.colLen 1 := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 hi)
  have h2 := μ.colLen_anti 0 1 zero_le_one
  by_contra h0
  have h3 := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0))
  omega

/-- The middle row has at most one box. -/
theorem rowLen_middle_le (h : μ.colLen 0 + μ.colLen 1 ≤ 2 * n + 1) : μ.rowLen n ≤ 1 := by
  by_contra h2
  have := rowLen_opposite h (not_le.1 h2)
  rw [two_mul, Nat.add_sub_cancel] at this
  omega

/-- The rows in terms of the weight and of the middle row. -/
theorem rowLen_eq (h : μ.colLen 0 + μ.colLen 1 ≤ 2 * n + 1) (i : Fin n) :
    (μ.rowLen i : ℤ) = max (oddWeight n μ i) (μ.rowLen n) ∧
      μ.rowLen (2 * n - i) = if oddWeight n μ i = 0 then μ.rowLen n else 0 := by
  have h1 := rowLen_middle_le h
  have h2 := μ.rowLen_anti i n i.2.le
  have h3 := μ.rowLen_anti n (2 * n - i) (by omega)
  have h4 := @rowLen_opposite _ _ h i
  rw [oddWeight]
  split_ifs <;> omega

/-- The entries of the weight are not negative. -/
theorem oddWeight_nonneg (i : Fin n) : 0 ≤ oddWeight n μ i := by
  have := μ.rowLen_anti i (2 * n - i) (by omega)
  rw [oddWeight]
  omega

/-- The entries of the weight decrease. -/
theorem oddWeight_anti {i j : Fin n} (hij : i ≤ j) : oddWeight n μ j ≤ oddWeight n μ i := by
  have := μ.rowLen_anti i j hij
  have := μ.rowLen_anti (2 * n - j) (2 * n - i) (by have : (i : ℕ) ≤ j := hij; omega)
  rw [oddWeight, oddWeight]
  omega

/-- The number of boxes, in pairs of opposite rows. -/
theorem card_eq_sum (h : μ.colLen 0 ≤ 2 * n + 1) :
    μ.card = ∑ i : Fin n, (μ.rowLen i + μ.rowLen (2 * n - i)) + μ.rowLen n := by
  have hf : Antitone fun i : Fin (2 * n + 1) => μ.rowLen i := fun i j hij => μ.rowLen_anti i j hij
  have hr : ∑ i ∈ range n, μ.rowLen (n + (i + 1)) = ∑ i ∈ range n, μ.rowLen (2 * n - i) := by
    rw [← sum_range_reflect]
    exact sum_congr rfl fun i hi => congrArg μ.rowLen (by have := mem_range.1 hi; omega)
  conv_lhs => rw [YoungDiagram.card, ← rowsDiagram_rowLen μ h, card_rowsDiagram hf, BMW.size]
  rw [Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i), show 2 * n + 1 = n + (n + 1) by omega,
    sum_range_add, sum_range_succ', hr, sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i),
    Fin.sum_univ_eq_sum_range (fun i => μ.rowLen (2 * n - i)), add_zero, add_assoc]

/-- The parity of the number of boxes. -/
theorem card_emod_two (h : μ.colLen 0 ≤ 2 * n + 1) :
    (μ.card : ℤ) % 2 = (∑ i, oddWeight n μ i + μ.rowLen n) % 2 := by
  have e : (μ.card : ℤ) = ∑ i, oddWeight n μ i + μ.rowLen n +
      2 * ∑ i : Fin n, (μ.rowLen (2 * n - i) : ℤ) := by
    rw [card_eq_sum h, mul_sum]
    push_cast
    rw [add_right_comm, ← sum_add_distrib]
    exact congrArg (· + _) (sum_congr rfl fun i _ => by rw [oddWeight]; ring)
  omega

/-- A statement holds for all rows if it holds for the middle one and for the pairs of opposite
rows. -/
theorem forall_row {P : ℕ → Prop} (h : ∀ i : Fin n, P i ∧ P (2 * n - i)) (hn : P n) {l : ℕ}
    (hl : l < 2 * n + 1) : P l := by
  rcases lt_trichotomy l n with h1 | rfl | h1
  · exact (h ⟨l, h1⟩).1
  · exact hn
  · have := (h ⟨2 * n - l, by omega⟩).2
    rwa [show 2 * n - (2 * n - l) = l by omega] at this

/-- Weight and parity determine the diagram. -/
theorem eq_of_oddWeight_eq (hμ : μ.colLen 0 + μ.colLen 1 ≤ 2 * n + 1)
    (hν : ν.colLen 0 + ν.colLen 1 ≤ 2 * n + 1) (h : oddWeight n μ = oddWeight n ν)
    (hc : Even (μ.card + ν.card)) : μ = ν := by
  have hs : μ.rowLen n = ν.rowLen n := by
    have h1 := card_emod_two (μ := μ) (n := n) (by omega)
    have h2 := card_emod_two (μ := ν) (n := n) (by omega)
    have := rowLen_middle_le hμ
    have := rowLen_middle_le hν
    have := Nat.even_iff.1 hc
    rw [h] at h1
    omega
  have hrow : ∀ l : Fin (2 * n + 1), μ.rowLen l = ν.rowLen l := fun l =>
    forall_row (P := fun l => μ.rowLen l = ν.rowLen l) (fun i => by
      have h1 := rowLen_eq hμ i
      have h2 := rowLen_eq hν i
      rw [h, hs] at h1
      exact ⟨Nat.cast_injective (h1.1.trans h2.1.symm), h1.2.trans h2.2.symm⟩) hs l.2
  rw [← rowsDiagram_rowLen μ (N := 2 * n + 1) (by omega),
    ← rowsDiagram_rowLen ν (N := 2 * n + 1) (by omega)]
  congr 1
  exact funext hrow

/-- A box more in one row of the weight. -/
theorem adjacent_of_oddWeight_eq_add_single (hμ : μ.colLen 0 + μ.colLen 1 ≤ 2 * n + 1)
    (hν : ν.colLen 0 + ν.colLen 1 ≤ 2 * n + 1) {i : Fin n}
    (h : oddWeight n ν = oddWeight n μ + Pi.single i 1) (hc : Odd (μ.card + ν.card)) :
    Adjacent μ ν := by
  have hs : μ.rowLen n = ν.rowLen n := by
    have h1 := card_emod_two (μ := μ) (n := n) (by omega)
    have h2 := card_emod_two (μ := ν) (n := n) (by omega)
    have := rowLen_middle_le hμ
    have := rowLen_middle_le hν
    have := Nat.odd_iff.1 hc
    simp only [h, Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, if_true] at h2
    omega
  have hi : oddWeight n ν i = oddWeight n μ i + 1 := by
    rw [h, Pi.add_apply, Pi.single_eq_same]
  -- the rows other than `i` and the opposite one
  have hne : ∀ j : Fin n, j ≠ i → ν.rowLen j = μ.rowLen j ∧
      ν.rowLen (2 * n - j) = μ.rowLen (2 * n - j) := fun j hj => by
    have h1 := rowLen_eq hμ j
    have h2 := rowLen_eq hν j
    rw [h, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, ← hs] at h2
    exact ⟨Nat.cast_injective (h2.1.trans h1.1.symm), h2.2.trans h1.2.symm⟩
  have h1 := rowLen_eq hμ i
  have h2 := rowLen_eq hν i
  have hx := oddWeight_nonneg (μ := μ) i
  have hm := rowLen_middle_le hμ
  rw [hi, if_neg (by omega)] at h2
  rw [adjacent_iff_exists_dotProduct (N := 2 * n + 1) (by omega) (by omega)]
  by_cases h0 : μ.rowLen n = 0 ∨ oddWeight n μ i ≠ 0
  · refine ⟨Pi.single ⟨i, by omega⟩ 1, dotProduct_self_eq_one_iff.2 ⟨_, 1, rfl⟩,
      funext fun l => ?_⟩
    rw [Pi.add_apply, single_apply_val]
    refine forall_row (P := fun l => (ν.rowLen l : ℤ) = μ.rowLen l + if l = i then 1 else 0)
      (fun j => ?_) ?_ l.2
    · rw [if_neg (by omega : ¬2 * n - j = i), add_zero, Nat.cast_inj]
      rcases eq_or_ne j i with rfl | hj
      · rw [if_pos rfl]
        split_ifs at h1 <;> omega
      · rw [if_neg (Fin.val_ne_of_ne hj), add_zero, Nat.cast_inj]
        exact hne j hj
    · rw [if_neg (by omega), add_zero, hs]
  · refine ⟨Pi.single ⟨2 * n - i, by omega⟩ (-1), dotProduct_self_eq_one_iff.2 ⟨_, -1, rfl⟩,
      funext fun l => ?_⟩
    rw [Pi.add_apply, single_apply_val]
    refine forall_row
      (P := fun l => (ν.rowLen l : ℤ) = μ.rowLen l + if l = 2 * n - i then -1 else 0)
      (fun j => ?_) ?_ l.2
    · rw [if_neg (by omega : ¬(j : ℕ) = 2 * n - i), add_zero, Nat.cast_inj]
      rcases eq_or_ne j i with rfl | hj
      · rw [if_pos rfl]
        split_ifs at h1 <;> omega
      · rw [if_neg (by have := Fin.val_ne_of_ne hj; omega), add_zero, Nat.cast_inj]
        exact hne j hj
    · rw [if_neg (by omega), add_zero, hs]

/-- **One box more or less** changes the parity and adds a weight of the vector representation; the
weight `0` is added only if no entry of the weight is zero. -/
theorem adjacent_iff_oddWeight (hμ : μ.colLen 0 + μ.colLen 1 ≤ 2 * n + 1)
    (hν : ν.colLen 0 + ν.colLen 1 ≤ 2 * n + 1) :
    Adjacent μ ν ↔ Odd (μ.card + ν.card) ∧
      (oddWeight n ν = oddWeight n μ ∧ (∀ i, oddWeight n μ i ≠ 0) ∨
        ∃ i, oddWeight n ν = oddWeight n μ + Pi.single i 1 ∨
          oddWeight n ν = oddWeight n μ - Pi.single i 1) := by
  constructor
  · intro h
    refine ⟨Nat.odd_iff.2 (by rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega), ?_⟩
    obtain ⟨v, hv, hl⟩ := (adjacent_iff_exists_dotProduct (N := 2 * n + 1) (by omega)
      (by omega)).1 h
    obtain ⟨k, u, rfl⟩ := dotProduct_self_eq_one_iff.1 hv
    have hk : ∀ l, l < 2 * n + 1 → (ν.rowLen l : ℤ) = μ.rowLen l + if l = k then (u : ℤ) else 0 :=
      fun l hl' => by
        have := congrFun hl ⟨l, hl'⟩
        rwa [Pi.add_apply, single_apply_val] at this
    have hw : ∀ i : Fin n, oddWeight n ν i = oddWeight n μ i +
        ((if (i : ℕ) = k then (u : ℤ) else 0) - if 2 * n - i = k then (u : ℤ) else 0) := fun i => by
      rw [oddWeight, oddWeight, hk i (by omega), hk (2 * n - i) (by omega)]
      ring
    have hu : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases lt_trichotomy (k : ℕ) n with hkn | hkn | hkn
    · refine Or.inr ⟨⟨k, hkn⟩, hu.imp (fun hu => funext fun i => ?_) fun hu => funext fun i => ?_⟩
      · rw [hw, Pi.add_apply, single_apply_val, hu, if_neg (by omega : ¬2 * n - i = k),
          sub_zero]
      · rw [hw, Pi.sub_apply, single_apply_val, hu, if_neg (by omega : ¬2 * n - i = k),
          sub_zero]
        split_ifs <;> ring
    · refine Or.inl ⟨funext fun i => ?_, fun i => ?_⟩
      · rw [hw, if_neg (by omega), if_neg (by omega), sub_zero, add_zero]
      · have h1 := hk n (by omega)
        have h2 := hk i (by omega)
        have h3 := hk (2 * n - i) (by omega)
        rw [if_pos hkn.symm] at h1
        rw [if_neg (by omega)] at h2 h3
        have := μ.rowLen_anti i n i.2.le
        have := ν.rowLen_anti i n i.2.le
        have := μ.rowLen_anti n (2 * n - i) (by omega)
        have := ν.rowLen_anti n (2 * n - i) (by omega)
        have := rowLen_middle_le hμ
        have := rowLen_middle_le hν
        rw [oddWeight]
        omega
    · refine Or.inr ⟨⟨2 * n - k, by omega⟩, hu.symm.imp (fun hu => funext fun i => ?_)
        fun hu => funext fun i => ?_⟩
      · rw [hw, Pi.add_apply, single_apply_val, hu, if_neg (by omega : ¬(i : ℕ) = k)]
        simp only []
        split_ifs <;> omega
      · rw [hw, Pi.sub_apply, single_apply_val, hu, if_neg (by omega : ¬(i : ℕ) = k)]
        simp only []
        split_ifs <;> omega
  · rintro ⟨hc, ⟨h, h0⟩ | ⟨i, h | h⟩⟩
    · have hs : μ.rowLen n + ν.rowLen n = 1 := by
        have h1 := card_emod_two (μ := μ) (n := n) (by omega)
        have h2 := card_emod_two (μ := ν) (n := n) (by omega)
        have := rowLen_middle_le hμ
        have := rowLen_middle_le hν
        have := Nat.odd_iff.1 hc
        rw [h] at h2
        omega
      obtain ⟨u, hu⟩ : ∃ u : ℤˣ, (u : ℤ) = ν.rowLen n - μ.rowLen n := by
        rcases Nat.eq_zero_or_pos (μ.rowLen n) with h1 | h1
        · exact ⟨1, by rw [Units.val_one]; omega⟩
        · exact ⟨-1, by rw [Units.val_neg, Units.val_one]; omega⟩
      rw [adjacent_iff_exists_dotProduct (N := 2 * n + 1) (by omega) (by omega)]
      refine ⟨Pi.single ⟨n, by omega⟩ u, dotProduct_self_eq_one_iff.2 ⟨_, u, rfl⟩,
        funext fun l => ?_⟩
      rw [Pi.add_apply, single_apply_val]
      refine forall_row (P := fun l => (ν.rowLen l : ℤ) = μ.rowLen l + if l = n then (u : ℤ) else 0)
        (fun i => ?_) ?_ l.2
      · have h1 := rowLen_eq hμ i
        have h2 := rowLen_eq hν i
        have := oddWeight_nonneg (μ := μ) i
        have := h0 i
        rw [h, if_neg (h0 i)] at h2
        rw [if_neg (h0 i)] at h1
        rw [if_neg (by omega), if_neg (by omega)]
        omega
      · rw [if_pos rfl, hu]
        ring
    · exact adjacent_of_oddWeight_eq_add_single hμ hν h hc
    · exact Or.symm (adjacent_of_oddWeight_eq_add_single hν hμ (i := i) (by rw [h, sub_add_cancel])
        (by rwa [add_comm]))

/-- Every dominant weight occurs, with both parities. -/
theorem exists_oddWeight_eq {x : Fin n → ℤ} (hx : Antitone x) (h0 : ∀ i, 0 ≤ x i) (p : ℕ) :
    ∃ μ : YoungDiagram, μ.colLen 0 + μ.colLen 1 ≤ 2 * n + 1 ∧ oddWeight n μ = x ∧
      Even (μ.card + p) := by
  obtain ⟨s, hs, hs1⟩ : ∃ s : ℕ, (s : ℤ) = (∑ i, x i + p) % 2 ∧ s ≤ 1 :=
    ⟨((∑ i, x i + p) % 2).toNat, by omega, by omega⟩
  have hg : Antitone fun i => (x i).toNat := fun i j hij => Int.toNat_le_toNat (hx hij)
  set lam := rowsDiagram (fun i => (x i).toNat) hg with hlam
  have hc : lam.colLen 0 ≤ n := colLen_rowsDiagram_le hg 0
  have hr : ∀ i : Fin n, lam.rowLen i = (x i).toNat := fun i => rowLen_rowsDiagram hg i.2
  have hr0 : ∀ l, n ≤ l → lam.rowLen l = 0 := fun l hl => by
    by_contra h
    have := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
    omega
  have hi : ∀ i : Fin n, (i : ℕ) < lam.colLen 0 ↔ x i ≠ 0 := fun i => by
    have := h0 i
    rw [hlam, lt_colLen_rowsDiagram hg]
    exact ⟨fun ⟨_, h⟩ => by simp only [Fin.eta] at h; omega, fun h => ⟨i.2, by
      simp only [Fin.eta]; omega⟩⟩
  -- the rows with a column added or not
  have hf : Antitone fun l : Fin (2 * n + 1) =>
      max (lam.rowLen l) (if (l : ℕ) < 2 * n + 1 - lam.colLen 0 then s else 0) :=
    fun k l hkl => max_le_max (lam.rowLen_anti k l hkl) (by
      have : (k : ℕ) ≤ l := hkl
      split_ifs <;> omega)
  set μ := rowsDiagram _ hf with hμ
  have hl : ∀ l, l < 2 * n + 1 → μ.rowLen l =
      max (lam.rowLen l) (if l < 2 * n + 1 - lam.colLen 0 then s else 0) :=
    fun l h => rowLen_rowsDiagram hf h
  have hrow : ∀ i : Fin n, (μ.rowLen i : ℤ) = max (x i) s ∧
      μ.rowLen (2 * n - i) = if x i = 0 then s else 0 := fun i => by
    have := hi i
    have := h0 i
    rw [hl _ (by omega), hl _ (by omega), hr, hr0 (2 * n - i) (by omega), if_pos (by omega)]
    split_ifs <;> omega
  have hn : μ.rowLen n = s := by
    rw [hl n (by omega), hr0 n le_rfl, if_pos (by omega), Nat.zero_max]
  have hcol : μ.colLen 0 + μ.colLen 1 ≤ 2 * n + 1 := by
    by_contra h
    have hc0 : μ.colLen 0 ≤ 2 * n + 1 := colLen_rowsDiagram_le hf 0
    have h1 := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 (show μ.colLen 1 - 1 < μ.colLen 1 by omega))
    have h2 := μ.colLen_anti 0 1 zero_le_one
    have h3 := mem_iff_lt_rowLen.1
      (mem_iff_lt_colLen.2 (show 2 * n - (μ.colLen 1 - 1) < μ.colLen 0 by omega))
    have h4 : μ.colLen 1 - 1 < n := by
      by_contra h5
      rw [hl _ (by omega), hr0 _ (by omega)] at h1
      split_ifs at h1 <;> omega
    have h5 := hrow ⟨_, h4⟩
    simp only [] at h5
    rw [h5.2] at h3
    split_ifs at h3 <;> omega
  have hw : oddWeight n μ = x := funext fun i => by
    have := hrow i
    have := h0 i
    rw [oddWeight]
    split_ifs at * <;> omega
  refine ⟨μ, hcol, hw, ?_⟩
  have := card_emod_two (μ := μ) (n := n) (by omega)
  rw [hw, hn] at this
  rw [Nat.even_iff]
  omega

end TubaWenzl
