/-
The grid of a companion with every line but one of each kind replaced by parallel lines.
-/
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Grid.Weight.OpenBundle

/-!
# Blown grids

A companion grid of size `L + 1` is given by the orders `cp` of its columns and `rp` of its rows,
in the labelling along the knot: the `O` of the column `i` is in the row `i - 1` and the `X` in
the row `i`.  In the blown grid the column `0` and the row `L` stay single and every other line is
replaced by `n` parallel ones, both columns and rows increasing with the strand.
At the row `0` the strands are joined by a permutation `π`, of which one strand takes the single
row and column instead: this is the grid of a cable of the companion.

## Main definitions

* `Grid.blowPos`, `Grid.colAt`, `Grid.rowAt`: the positions of the lines.

## Main results

* `Grid.exists_blownBundle`: the placements of the open bundle of the companion.
* `Grid.exists_blownGrid`: the blown grid, with one component if `π` is one cycle.

This file contains lemmas and auxiliary definitions for them only.
-/

open Finset

namespace Grid

variable {n L : ℕ}

/-- The position of the strand `k` of the line `i`, if the lines are ordered by `e`, the line `z`
is single and every other one stands for `n` parallel lines. -/
def blowPos (e : Equiv.Perm (Fin (L + 1))) (z : Fin (L + 1)) (k : Fin n) (i : Fin (L + 1)) :
    Fin (n * L + 1) :=
  ⟨n * (e i : ℕ) - (if e z < e i then n - 1 else 0) + (if i = z then 0 else (k : ℕ)), by
    have hk := k.isLt
    have hi : (e i : ℕ) ≤ L := Nat.lt_succ_iff.1 (e i).isLt
    have hm : n * (e i : ℕ) ≤ n * L := Nat.mul_le_mul_left n hi
    by_cases hiz : i = z
    · rw [if_pos hiz, if_neg (by rw [hiz]; exact lt_irrefl _)]
      omega
    rw [if_neg hiz]
    by_cases hz : e z < e i
    · have h2 : n * 1 ≤ n * (e i : ℕ) :=
        Nat.mul_le_mul_left n (by rw [Fin.lt_def] at hz; omega)
      rw [if_pos hz]
      omega
    · have hne := Fin.val_ne_iff.2 (e.injective.ne hiz)
      have h2 : n * ((e i : ℕ) + 1) ≤ n * L := Nat.mul_le_mul_left n (by
        have := (e z).isLt
        rw [Fin.lt_def] at hz
        omega)
      rw [Nat.mul_add, Nat.mul_one] at h2
      rw [if_neg hz]
      omega⟩

/-- The column of the strand `k` of the companion column `i`. -/
def colAt (cp : Equiv.Perm (Fin (L + 1))) (k : Fin n) (i : Fin (L + 1)) : Fin (n * L + 1) :=
  blowPos cp 0 k i

/-- The row of the strand `k` of the companion row `i`. -/
def rowAt (rp : Equiv.Perm (Fin (L + 1))) (k : Fin n) (i : Fin (L + 1)) : Fin (n * L + 1) :=
  blowPos rp (Fin.last L) k i

/-- The value of a position. -/
theorem val_blowPos (e : Equiv.Perm (Fin (L + 1))) (z : Fin (L + 1)) (k : Fin n)
    (i : Fin (L + 1)) : (blowPos e z k i : ℕ) =
      n * (e i : ℕ) - (if e z < e i then n - 1 else 0) + (if i = z then 0 else (k : ℕ)) := rfl

/-- The lines of an earlier block come first. -/
private theorem blowPos_lt_of_lt (e : Equiv.Perm (Fin (L + 1))) (z : Fin (L + 1)) (k k' : Fin n)
    {i i' : Fin (L + 1)} (h : e i < e i') : blowPos e z k i < blowPos e z k' i' := by
  rw [Fin.lt_def] at h
  have hk := k.isLt
  have hk' := k'.isLt
  have h1 : n * ((e i : ℕ) + 1) ≤ n * (e i' : ℕ) := Nat.mul_le_mul_left n h
  rw [Nat.mul_add, Nat.mul_one] at h1
  rw [Fin.lt_def, val_blowPos, val_blowPos]
  by_cases hi : i = z
  · subst hi
    rw [if_pos rfl, if_neg (lt_irrefl (e i)), if_pos (Fin.lt_def.2 h)]
    split_ifs <;> omega
  rw [if_neg hi]
  by_cases hi' : i' = z
  · subst hi'
    rw [if_pos rfl, if_neg (fun hh => absurd (Fin.lt_def.1 hh) (by omega)),
      if_neg (lt_irrefl (e i'))]
    omega
  rw [if_neg hi']
  have hne := Fin.val_ne_iff.2 (e.injective.ne hi)
  by_cases hz : e z < e i
  · have h2 : n * 1 ≤ n * (e i : ℕ) := Nat.mul_le_mul_left n (by rw [Fin.lt_def] at hz; omega)
    rw [if_pos hz, if_pos (hz.trans (Fin.lt_def.2 h))]
    omega
  · rw [if_neg hz]
    split_ifs with hz'
    · rw [Fin.lt_def] at hz hz'
      have h2 : n * ((e i : ℕ) + 2) ≤ n * (e i' : ℕ) := Nat.mul_le_mul_left n (by omega)
      rw [Nat.mul_add] at h2
      omega
    · omega

/-- **The order of the positions.** -/
theorem blowPos_lt_iff (e : Equiv.Perm (Fin (L + 1))) (z : Fin (L + 1)) (k k' : Fin n)
    (i i' : Fin (L + 1)) :
    blowPos e z k i < blowPos e z k' i' ↔ e i < e i' ∨ (i = i' ∧ i ≠ z ∧ k < k') := by
  rcases lt_trichotomy (e i) (e i') with h | h | h
  · exact iff_of_true (blowPos_lt_of_lt e z k k' h) (Or.inl h)
  · obtain rfl := e.injective h
    rw [Fin.lt_def, val_blowPos, val_blowPos]
    by_cases hi : i = z
    · simp [hi]
    · simp [hi]
  · refine iff_of_false (blowPos_lt_of_lt e z k' k h).asymm ?_
    rintro (h' | ⟨rfl, -, -⟩)
    exacts [lt_asymm h h', lt_irrefl _ h]

/-- Two positions agree only for one line. -/
theorem blowPos_eq_iff (e : Equiv.Perm (Fin (L + 1))) (z : Fin (L + 1)) (k k' : Fin n)
    (i i' : Fin (L + 1)) :
    blowPos e z k i = blowPos e z k' i' ↔ i = i' ∧ (i = z ∨ k = k') := by
  constructor
  · intro h
    have h1 := (blowPos_lt_iff e z k k' i i').not.1 h.not_lt
    have h2 := (blowPos_lt_iff e z k' k i' i).not.1 h.symm.not_lt
    push Not at h1 h2
    obtain rfl := e.injective (le_antisymm h2.1 h1.1)
    refine ⟨rfl, ?_⟩
    by_cases hi : i = z
    · exact Or.inl hi
    · exact Or.inr (le_antisymm (h2.2 rfl hi) (h1.2 rfl hi))
  · rintro ⟨rfl, rfl | rfl⟩
    · exact Fin.ext (by simp [val_blowPos])
    · rfl

/-- Every position is that of some strand of some line. -/
theorem exists_blowPos_eq (hn : 0 < n) (e : Equiv.Perm (Fin (L + 1))) (z : Fin (L + 1))
    (c : Fin (n * L + 1)) : ∃ k i, blowPos (n := n) e z k i = c := by
  classical
  set g : Option {i : Fin (L + 1) // i ≠ z} → Fin n → Fin (n * L + 1) := fun o k =>
    o.elim (blowPos e z ⟨0, hn⟩ z) fun i => blowPos e z k i.1
  set f : Option ({i : Fin (L + 1) // i ≠ z} × Fin n) → Fin (n * L + 1) := fun o =>
    o.elim (blowPos e z ⟨0, hn⟩ z) fun p => blowPos e z p.2 p.1.1
  have hf : Function.Injective f := by
    rintro (_ | ⟨⟨i, hi⟩, k⟩) (_ | ⟨⟨i', hi'⟩, k'⟩) h
    · rfl
    · exact absurd ((blowPos_eq_iff e z _ _ _ _).1 h).1.symm hi'
    · exact absurd ((blowPos_eq_iff e z _ _ _ _).1 h).1 hi
    · obtain ⟨h1, h2⟩ := (blowPos_eq_iff e z _ _ _ _).1 h
      exact congrArg some (Prod.ext (Subtype.ext h1) (h2.resolve_left hi))
  have hcard : Fintype.card (Option ({i : Fin (L + 1) // i ≠ z} × Fin n)) =
      Fintype.card (Fin (n * L + 1)) := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Nat.add_sub_cancel, Nat.mul_comm]
  obtain ⟨o, rfl⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩).2 c
  rcases o with _ | ⟨i, k⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- Marks given strand by strand make a permutation. -/
theorem exists_perm_blown (hn : 0 < n) (cp : Equiv.Perm (Fin (L + 1)))
    (g : Fin n → Fin (L + 1) → Fin (n * L + 1)) (hzero : ∀ k k', g k 0 = g k' 0)
    (hinj : ∀ k k' i i', g k i = g k' i' → i = i' ∧ (i = 0 ∨ k = k')) :
    ∃ σ : Equiv.Perm (Fin (n * L + 1)), ∀ k i, σ (colAt cp k i) = g k i := by
  choose rk ri hr using exists_blowPos_eq (L := L) hn cp 0
  have hval : ∀ k i, g (rk (colAt cp k i)) (ri (colAt cp k i)) = g k i := fun k i => by
    obtain ⟨h1, h2⟩ := (blowPos_eq_iff cp 0 _ _ _ _).1 (hr (colAt cp k i))
    rcases h2 with h2 | h2
    · rw [h2, ← h1, h2, hzero]
    · rw [h1, h2]
  have hf : Function.Injective fun c => g (rk c) (ri c) := fun c c' h => by
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ h
    rw [← hr c, ← hr c']
    exact (blowPos_eq_iff cp 0 _ _ _ _).2 ⟨h1, h2⟩
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hf), hval⟩

/-- Two rows agree only for one line. -/
theorem rowAt_eq_iff (rp : Equiv.Perm (Fin (L + 1))) (k k' : Fin n) (i i' : Fin (L + 1)) :
    rowAt rp k i = rowAt rp k' i' ↔ i = i' ∧ (i = Fin.last L ∨ k = k') := by
  rw [rowAt, rowAt, blowPos_eq_iff]

/-- The line before the first is the last. -/
private theorem zero_sub_one (L : ℕ) : (0 : Fin (L + 1)) - 1 = Fin.last L := by
  ext
  simp

/-- The line before a line is the last only for the first. -/
private theorem sub_one_eq_last_iff (i : Fin (L + 1)) : i - 1 = Fin.last L ↔ i = 0 := by
  rw [← zero_sub_one L, sub_left_inj]

/-- **The placements of the bundle of a companion.** -/
theorem exists_blownBundle (hn : 0 < n) (hL : 1 ≤ L) (cp rp : Equiv.Perm (Fin (L + 1))) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n * L + 1)),
      (∀ k l i, σ k (colAt cp l i) =
        if i = 0 ∨ l = k then rowAt rp k i else rowAt rp l (i - 1)) ∧
      HasSumClass σ (-((n * L : ℕ) : ℤ) - n) := by
  have h0L : (0 : Fin (L + 1)) ≠ Fin.last L := fun e => by
    have := congrArg Fin.val e
    simp at this
    omega
  have hex : ∀ k, ∃ σ : Equiv.Perm (Fin (n * L + 1)), ∀ l i, σ (colAt cp l i) =
      if i = 0 ∨ l = k then rowAt rp k i else rowAt rp l (i - 1) := by
    intro k
    refine exists_perm_blown hn cp _ (fun l l' => by simp) fun l l' i i' h => ?_
    by_cases hi : i = 0 ∨ l = k <;> by_cases hi' : i' = 0 ∨ l' = k
    · rw [if_pos hi, if_pos hi'] at h
      obtain ⟨rfl, -⟩ := (rowAt_eq_iff rp _ _ _ _).1 h
      refine ⟨rfl, ?_⟩
      rcases hi with hi | hi
      · exact Or.inl hi
      · exact hi'.imp_right fun e => hi.trans e.symm
    · rw [if_pos hi, if_neg hi'] at h
      obtain ⟨h1, h2⟩ := (rowAt_eq_iff rp _ _ _ _).1 h
      push Not at hi'
      rcases h2 with h2 | h2
      · exact absurd ((sub_one_eq_last_iff i').1 (h1.symm.trans h2)) hi'.1
      · exact absurd h2.symm hi'.2
    · rw [if_neg hi, if_pos hi'] at h
      obtain ⟨h1, h2⟩ := (rowAt_eq_iff rp _ _ _ _).1 h
      push Not at hi
      rcases h2 with h2 | h2
      · exact absurd ((sub_one_eq_last_iff i).1 h2) hi.1
      · exact absurd h2 hi.2
    · rw [if_neg hi, if_neg hi'] at h
      obtain ⟨h1, h2⟩ := (rowAt_eq_iff rp _ _ _ _).1 h
      exact ⟨sub_left_inj.1 h1, h2.imp_left (sub_one_eq_last_iff i).1⟩
  choose σ hσ using hex
  refine ⟨σ, hσ, ?_⟩
  set k₀ : Fin n := ⟨0, hn⟩
  set up : ℕ → Fin (L + 1) := fun m => ⟨min (m + 1) L, by omega⟩
  set dn : ℕ → Fin (L + 1) := fun m => ⟨min m L, by omega⟩
  have hup : ∀ {m}, m < L → (up m : ℕ) = m + 1 := fun {m} hm => by simp only [up]; omega
  have hdn : ∀ {m}, m ≤ L → (dn m : ℕ) = m := fun {m} hm => by simp only [dn]; omega
  have hup0 : ∀ {m}, m < L → up m ≠ 0 := fun {m} hm e => by
    have := congrArg Fin.val e
    rw [hup hm] at this
    simp at this
  have hdnL : ∀ {m}, m < L → dn m ≠ Fin.last L := fun {m} hm e => by
    have := congrArg Fin.val e
    rw [hdn hm.le] at this
    simp at this
    omega
  have hupd : ∀ {m}, m < L → up m - 1 = dn m := fun {m} hm => Fin.ext (by
    rw [Fin.coe_sub_one, if_neg (hup0 hm), hup hm, hdn hm.le]
    omega)
  have hrlast : ∀ k k' : Fin n, rowAt rp k (Fin.last L) = rowAt rp k' (Fin.last L) := fun k k' =>
    (rowAt_eq_iff rp _ _ _ _).2 ⟨rfl, Or.inl rfl⟩
  have hb : IsOpenBundle (fun _ => L) (colAt cp k₀ 0) (rowAt rp k₀ (Fin.last L))
      (fun k m => colAt cp k (up m)) (fun k m => rowAt rp k (dn m)) σ := by
    refine ⟨fun k => ?_, fun k k' m hm => ?_, fun hm e => ?_, fun hm hm' e => ?_, fun hm e => ?_,
      fun hm hm' e => ?_, fun c => ?_, fun c => ?_⟩
    · rw [hσ, if_pos (Or.inl rfl), if_pos (by omega)]
      congr 1
    · rw [hσ]
      by_cases hk : k = k'
      · subst hk
        rw [if_pos (Or.inr rfl), if_pos rfl]
        by_cases hm1 : m + 1 < L
        · rw [if_pos hm1]
        · rw [if_neg hm1, hrlast k₀ k]
          congr 1
          exact Fin.ext (by rw [hup hm, Fin.val_last]; omega)
      · rw [if_neg hk, if_neg (not_or.2 ⟨hup0 hm, Ne.symm hk⟩), hupd hm]
    · exact hup0 hm ((blowPos_eq_iff cp 0 _ _ _ _).1 e).1
    · obtain ⟨h1, h2⟩ := (blowPos_eq_iff cp 0 _ _ _ _).1 e
      have h3 := congrArg Fin.val h1
      rw [hup hm, hup hm'] at h3
      exact ⟨h2.resolve_left (hup0 hm), by omega⟩
    · exact hdnL hm ((rowAt_eq_iff rp _ _ _ _).1 e).1
    · obtain ⟨h1, h2⟩ := (rowAt_eq_iff rp _ _ _ _).1 e
      have h3 := congrArg Fin.val h1
      rw [hdn hm.le, hdn hm'.le] at h3
      exact ⟨h2.resolve_left (hdnL hm), h3⟩
    · obtain ⟨k, i, rfl⟩ := exists_blowPos_eq hn cp 0 c
      by_cases hi : i = 0
      · exact Or.inl ((blowPos_eq_iff cp 0 _ _ _ _).2 ⟨hi, Or.inl hi⟩)
      · have h1 := Fin.val_ne_iff.2 hi
        have h2 := i.isLt
        simp only [Fin.val_zero] at h1
        refine Or.inr ⟨k, (i : ℕ) - 1, by omega, ?_⟩
        rw [colAt]
        congr 1
        exact Fin.ext (by rw [hup (by omega)]; omega)
    · obtain ⟨k, i, rfl⟩ := exists_blowPos_eq hn rp (Fin.last L) c
      by_cases hi : i = Fin.last L
      · exact Or.inl ((blowPos_eq_iff rp _ _ _ _ _).2 ⟨hi, Or.inl hi⟩)
      · have h1 := Fin.val_ne_iff.2 hi
        have h2 := i.isLt
        simp only [Fin.val_last] at h1
        refine Or.inr ⟨k, i, by omega, ?_⟩
        rw [rowAt]
        congr 1
        exact Fin.ext (hdn (by omega))
  have h := hasSumClass_openBundle hn hb (fun m hm k k' => ?_) (fun m hm k k' => ?_)
  · exact h.mono (by push_cast; omega)
  · simp only [colAt, val_blowPos, if_neg (hup0 hm)]
    omega
  · simp only [rowAt, val_blowPos, if_neg (hdnL hm)]
    omega

/-- **The blown grid.**  It has one component if the strands are joined by one cycle. -/
theorem exists_blownGrid (hn : 0 < n) (hL : 2 ≤ L) (cp rp : Equiv.Perm (Fin (L + 1)))
    (π : Equiv.Perm (Fin n)) (b : Fin n) :
    ∃ G : Diagram (n * L + 1),
      (∀ k i, G.O (colAt cp k i) = rowAt rp k (i - 1)) ∧
      (∀ k i, G.X (colAt cp k i) = if i = 0 then rowAt rp (π b) 0
        else if i = Fin.last L ∧ k ≠ b then rowAt rp (π k) 0 else rowAt rp k i) ∧
      ((∀ k k', π.SameCycle k k') → ∀ c c', G.comp c = G.comp c') := by
  have h0L : (0 : Fin (L + 1)) ≠ Fin.last L := fun e => by
    have := congrArg Fin.val e
    simp at this
    omega
  obtain ⟨O, hO⟩ := exists_perm_blown hn cp (fun k i => rowAt rp k (i - 1))
    (fun k k' => (rowAt_eq_iff rp _ _ _ _).2 ⟨rfl, Or.inl (zero_sub_one L)⟩)
    fun k k' i i' h => by
      obtain ⟨h1, h2⟩ := (rowAt_eq_iff rp _ _ _ _).1 h
      exact ⟨sub_left_inj.1 h1, h2.imp_left (sub_one_eq_last_iff i).1⟩
  obtain ⟨X, hX⟩ := exists_perm_blown hn cp (fun k i => if i = 0 then rowAt rp (π b) 0
      else if i = Fin.last L ∧ k ≠ b then rowAt rp (π k) 0 else rowAt rp k i)
    (fun k k' => by simp) fun k k' i i' h => by
      have hne : ∀ {i₁ : Fin (L + 1)}, i₁ ≠ 0 → ∀ k₁ k₂ : Fin n, rowAt rp k₁ i₁ ≠ rowAt rp k₂ 0 :=
        fun {i₁} h1 k₁ k₂ e => h1 ((rowAt_eq_iff rp _ _ _ _).1 e).1
      have hz : ∀ k₁ k₂ : Fin n, rowAt rp k₁ (0 : Fin (L + 1)) = rowAt rp k₂ 0 → k₁ = k₂ :=
        fun k₁ k₂ e => ((rowAt_eq_iff rp _ _ _ _).1 e).2.resolve_left h0L
      by_cases hi : i = 0
      · subst hi
        by_cases hi' : i' = 0
        · exact ⟨hi'.symm, Or.inl rfl⟩
        rw [if_pos rfl, if_neg hi'] at h
        by_cases hc : i' = Fin.last L ∧ k' ≠ b
        · rw [if_pos hc] at h
          exact absurd (π.injective (hz _ _ h)).symm hc.2
        · rw [if_neg hc] at h
          exact absurd h.symm (hne hi' _ _)
      rw [if_neg hi] at h
      by_cases hi' : i' = 0
      · subst hi'
        rw [if_pos rfl] at h
        by_cases hc : i = Fin.last L ∧ k ≠ b
        · rw [if_pos hc] at h
          exact absurd (π.injective (hz _ _ h)) hc.2
        · rw [if_neg hc] at h
          exact absurd h (hne hi _ _)
      rw [if_neg hi'] at h
      by_cases hc : i = Fin.last L ∧ k ≠ b <;> by_cases hc' : i' = Fin.last L ∧ k' ≠ b
      · rw [if_pos hc, if_pos hc'] at h
        exact ⟨hc.1.trans hc'.1.symm, Or.inr (π.injective (hz _ _ h))⟩
      · rw [if_pos hc, if_neg hc'] at h
        exact absurd h.symm (hne hi' _ _)
      · rw [if_neg hc, if_pos hc'] at h
        exact absurd h (hne hi _ _)
      · rw [if_neg hc, if_neg hc'] at h
        obtain ⟨rfl, h2⟩ := (rowAt_eq_iff rp _ _ _ _).1 h
        refine ⟨rfl, h2.elim (fun hl => Or.inr ?_) Or.inr⟩
        rw [not_and] at hc hc'
        exact (not_not.1 (hc hl)).trans (not_not.1 (hc' hl)).symm
  have hsub : ∀ i : Fin (L + 1), i - 1 ≠ i := fun i e => by
    have := congrArg Fin.val e
    rw [Fin.coe_sub_one] at this
    by_cases hi : i = 0
    · rw [if_pos hi] at this
      subst hi
      rw [Fin.val_zero] at this
      omega
    · rw [if_neg hi] at this
      have h := Fin.val_ne_iff.2 hi
      rw [Fin.val_zero] at h
      omega
  have hne : ∀ c, O c ≠ X c := by
    intro c
    obtain ⟨k, i, hc⟩ := exists_blowPos_eq hn cp 0 c
    rw [← hc, ← colAt, hO, hX]
    intro e
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl, zero_sub_one] at e
      exact h0L ((rowAt_eq_iff rp _ _ _ _).1 e).1.symm
    rw [if_neg hi] at e
    by_cases hc : i = Fin.last L ∧ k ≠ b
    · rw [if_pos hc] at e
      have h1 := congrArg Fin.val ((rowAt_eq_iff rp _ _ _ _).1 e).1
      rw [Fin.coe_sub_one, if_neg hi, hc.1, Fin.val_last, Fin.val_zero] at h1
      omega
    · rw [if_neg hc] at e
      exact hsub i ((rowAt_eq_iff rp _ _ _ _).1 e).1
  refine ⟨⟨O, X, hne⟩, hO, hX, fun hcyc => ?_⟩
  set G : Diagram (n * L + 1) := ⟨O, X, hne⟩
  have hnext : ∀ c c', X c' = O c → G.comp c' = G.comp c := fun c c' e => by
    rw [← G.comp_next c]
    congr 1
    show c' = X⁻¹ (O c)
    rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, e]
  have hcl : ∀ k, G.comp (colAt cp k (Fin.last L)) = G.comp (colAt cp k 1) := by
    intro k
    have h : ∀ m (hm : m < L),
        G.comp (colAt cp k ⟨m + 1, by omega⟩) = G.comp (colAt cp k 1) := by
      intro m
      induction m with
      | zero =>
        intro _
        congr 2
        ext
        simp [Nat.mod_eq_of_lt (show 1 < L + 1 by omega)]
      | succ m ih =>
        intro hm
        rw [← ih (by omega)]
        refine (hnext _ _ ?_).symm
        have hi : (⟨m + 1, by omega⟩ : Fin (L + 1)) ≠ 0 := by simp [Fin.ext_iff]
        have hl : (⟨m + 1, by omega⟩ : Fin (L + 1)) ≠ Fin.last L := by simp [Fin.ext_iff]; omega
        rw [hX, hO, if_neg hi, if_neg (fun e => hl e.1)]
        congr 1
        ext
        simp [Fin.coe_sub_one, Fin.ext_iff]
    refine Eq.trans ?_ (h (L - 1) (by omega))
    congr 2
    ext
    simp
    omega
  have h10 : (1 : Fin (L + 1)) - 1 = 0 := sub_self 1
  have hV : G.comp (colAt cp b 0) = G.comp (colAt cp b 1) := by
    rw [← hcl b]
    refine (hnext _ _ ?_).symm
    rw [hX, hO, zero_sub_one, if_neg h0L.symm, if_neg (fun e => e.2 rfl)]
  have hπ : ∀ k, G.comp (colAt cp (π k) 1) = G.comp (colAt cp k 1) := by
    intro k
    by_cases hk : k = b
    · rw [hk, ← hV]
      refine (hnext _ _ ?_).symm
      rw [hX, hO, h10, if_pos rfl]
    · rw [← hcl k]
      refine (hnext _ _ ?_).symm
      rw [hX, hO, h10, if_neg h0L.symm, if_pos ⟨rfl, hk⟩]
  have hall : ∀ k, G.comp (colAt cp k 1) = G.comp (colAt cp b 1) := by
    intro k
    obtain ⟨p, hp⟩ := (hcyc b k).exists_nat_pow_eq
    rw [← hp]
    clear hp
    induction p with
    | zero => rfl
    | succ p ih => rw [pow_succ', Equiv.Perm.mul_apply, hπ, ih]
  have hc : ∀ c, G.comp c = G.comp (colAt cp b 1) := by
    intro c
    obtain ⟨k, i, hc⟩ := exists_blowPos_eq hn cp 0 c
    rw [← hc, ← colAt]
    have h : ∀ m (hm : m ≤ L), G.comp (colAt cp k ⟨m, by omega⟩) = G.comp (colAt cp b 1) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [← hV]
        exact congrArg G.comp ((blowPos_eq_iff cp 0 _ _ _ _).2 ⟨rfl, Or.inl rfl⟩)
      | succ m ih =>
        intro hm
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [← hall k]
          congr 2
          ext
          simp [Nat.mod_eq_of_lt (show 1 < L + 1 by omega)]
        rw [← ih (by omega)]
        refine (hnext _ _ ?_).symm
        have hi : (⟨m, by omega⟩ : Fin (L + 1)) ≠ 0 := by simp [Fin.ext_iff]; omega
        have hl : (⟨m, by omega⟩ : Fin (L + 1)) ≠ Fin.last L := by simp [Fin.ext_iff]; omega
        rw [hX, hO, if_neg hi, if_neg (fun e => hl e.1)]
        congr 1
        ext
        simp [Fin.coe_sub_one, Fin.ext_iff]
    exact h i (Nat.lt_succ_iff.1 i.isLt)
  exact fun c c' => (hc c).trans (hc c').symm

end Grid
