import Canon.Lemmas.KLR.PermWord

/-!
# Words of the permutations of two blocks

Split `m = p + r` positions into the block of the first `p` positions and the block of the last
`r`. A word in the crossings of the `r` strands of an interval of positions, with its letters
shifted to the interval, has the permutation of the word on the interval and fixes the other
positions (`KLRAlgebra.wordPerm_map_add_apply`, `KLRAlgebra.wordPerm_map_add_apply_of_notMem`).

A permutation `u` of the `m` positions that takes each block to itself induces permutations
`KLRAlgebra.blockLeft p u` and `KLRAlgebra.blockRight p r u` of the blocks. The word
`KLRAlgebra.blockWord p r u`, a word of the first followed by the shifted word of the second, is
a reduced word of `u` (`KLRAlgebra.wordPerm_blockWord`, `KLRAlgebra.length_blockWord`), and the
inversions of `u` are those of the two induced permutations
(`KLRAlgebra.invCount_eq_blockLeft_add_blockRight`). Conversely a word of the first block
followed by a shifted word of the second has a permutation of the blocks that induces the
permutations of the two words (`KLRAlgebra.blockLeft_wordPerm_append_map_add`,
`KLRAlgebra.blockRight_wordPerm_append_map_add`), so that reduced words of the blocks give a
reduced word (`KLRAlgebra.invCount_wordPerm_append_map_add`).
-/

open Garside.Perm (invCount inversions mem_inversions invCount_one)

namespace KLRAlgebra

variable {m : ℕ}

/-- The values of the transposition `s_a` of the positions `a`, `a + 1`. -/
theorem adjSwap_apply_val (m a : ℕ) (x : Fin m) :
    (adjSwap m a x).1 =
      if x.1 = a ∧ a + 1 < m then a + 1 else if x.1 = a + 1 then a else x.1 := by
  unfold adjSwap
  split_ifs with h h1 h2 h3 h4
  · rw [show x = ⟨a, by omega⟩ from Fin.ext h1.1, Equiv.swap_apply_left]
  · rw [show x = ⟨a + 1, h⟩ from Fin.ext h2, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h5 => h1 ⟨congrArg Fin.val h5, h⟩)
      fun h5 => h2 (congrArg Fin.val h5)]
  · exact absurd h3.2 h
  · exact absurd (h4 ▸ x.2) h
  · rfl

section Shift

variable {d r : ℕ}

/-- A word in the crossings of `r` strands, with its letters shifted by `d`, acts on the
positions `d, …, d + r - 1` by the permutation of the word. -/
theorem wordPerm_map_add_apply {l : List ℕ} (hl : ∀ b ∈ l, b + 1 < r) (hd : d + r ≤ m)
    (x : Fin m) (c : Fin r) (hx : x.1 = d + c.1) :
    (wordPerm m (l.map (d + ·)) x).1 = d + (wordPerm r l c).1 := by
  induction l generalizing x c with
  | nil => exact hx
  | cons b l ih =>
    have hb := hl b List.mem_cons_self
    rw [List.map_cons, wordPerm_cons, wordPerm_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      adjSwap_apply_val, adjSwap_apply_val,
      ih (fun b' hb' => hl b' (List.mem_cons_of_mem b hb')) x c hx]
    split_ifs <;> omega

/-- A word in the crossings of `r` strands, with its letters shifted by `d`, fixes the
positions outside `d, …, d + r - 1`. -/
theorem wordPerm_map_add_apply_of_notMem {l : List ℕ} (hl : ∀ b ∈ l, b + 1 < r) (x : Fin m)
    (hx : x.1 < d ∨ d + r ≤ x.1) : wordPerm m (l.map (d + ·)) x = x := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb := hl b List.mem_cons_self
    rw [List.map_cons, wordPerm_cons, Equiv.Perm.mul_apply,
      ih fun b' hb' => hl b' (List.mem_cons_of_mem b hb')]
    refine Fin.ext ?_
    rw [adjSwap_apply_val]
    split_ifs <;> omega

end Shift

section Block

variable {p r : ℕ}

/-- The permutation of the first `p` positions induced by a permutation `u` of `m ≥ p` positions
that takes the first `p` positions to themselves; the identity for the other `u`. -/
def blockLeft (p : ℕ) (u : Equiv.Perm (Fin m)) : Equiv.Perm (Fin p) :=
  if h : p ≤ m ∧ ∀ a : Fin m, (u a).1 < p ↔ a.1 < p then
    { toFun := fun a => ⟨(u (Fin.castLE h.1 a)).1, (h.2 _).2 a.2⟩
      invFun := fun a => ⟨(u.symm (Fin.castLE h.1 a)).1, by
        have h1 := h.2 (u.symm (Fin.castLE h.1 a))
        rw [Equiv.apply_symm_apply] at h1
        exact h1.1 a.2⟩
      left_inv := fun a => Fin.ext (by
        change (u.symm (Fin.castLE h.1 ⟨(u (Fin.castLE h.1 a)).1, _⟩)).1 = a.1
        rw [show Fin.castLE h.1 ⟨(u (Fin.castLE h.1 a)).1, (h.2 _).2 a.2⟩ = u (Fin.castLE h.1 a)
          from Fin.ext rfl, Equiv.symm_apply_apply]
        rfl)
      right_inv := fun a => Fin.ext (by
        change (u (Fin.castLE h.1 ⟨(u.symm (Fin.castLE h.1 a)).1, _⟩)).1 = a.1
        rw [show Fin.castLE h.1 ⟨(u.symm (Fin.castLE h.1 a)).1, _⟩ = u.symm (Fin.castLE h.1 a)
          from Fin.ext rfl, Equiv.apply_symm_apply]
        rfl) }
  else 1

/-- For a permutation `u` that takes the first `p` positions to themselves, the induced permutation
of the first `p` positions has the values of `u`. -/
theorem blockLeft_apply {u : Equiv.Perm (Fin m)} (hp : p ≤ m)
    (hu : ∀ a : Fin m, (u a).1 < p ↔ a.1 < p) (a : Fin p) :
    (blockLeft p u a).1 = (u (Fin.castLE hp a)).1 := by
  rw [blockLeft, dif_pos ⟨hp, hu⟩]
  rfl

/-- The permutation of the last `r` positions induced by a permutation `u` of `m = p + r`
positions that takes the first `p` positions to themselves; the identity for the other `u`. -/
def blockRight (p r : ℕ) (u : Equiv.Perm (Fin m)) : Equiv.Perm (Fin r) :=
  if h : p + r = m ∧ ∀ a : Fin m, (u a).1 < p ↔ a.1 < p then
    { toFun := fun b => ⟨(u ⟨p + b.1, by omega⟩).1 - p, by
        have h1 := h.2 ⟨p + b.1, by omega⟩
        have h2 := (u ⟨p + b.1, by omega⟩).2
        simp only at h1
        omega⟩
      invFun := fun b => ⟨(u.symm ⟨p + b.1, by omega⟩).1 - p, by
        have h1 := h.2 (u.symm ⟨p + b.1, by omega⟩)
        have h2 := (u.symm ⟨p + b.1, by omega⟩).2
        rw [Equiv.apply_symm_apply] at h1
        simp only at h1
        omega⟩
      left_inv := fun b => Fin.ext (by
        have h1 := h.2 ⟨p + b.1, by omega⟩
        simp only at h1
        change (u.symm ⟨p + ((u ⟨p + b.1, _⟩).1 - p), _⟩).1 - p = b.1
        rw [show (⟨p + ((u ⟨p + b.1, by omega⟩).1 - p), by omega⟩ : Fin m) = u ⟨p + b.1, by omega⟩
          from Fin.ext (by simp only; omega), Equiv.symm_apply_apply]
        simp)
      right_inv := fun b => Fin.ext (by
        have h1 := h.2 (u.symm ⟨p + b.1, by omega⟩)
        rw [Equiv.apply_symm_apply] at h1
        simp only at h1
        change (u ⟨p + ((u.symm ⟨p + b.1, _⟩).1 - p), _⟩).1 - p = b.1
        rw [show (⟨p + ((u.symm ⟨p + b.1, by omega⟩).1 - p), by omega⟩ : Fin m) =
          u.symm ⟨p + b.1, by omega⟩ from Fin.ext (by simp only; omega), Equiv.apply_symm_apply]
        simp) }
  else 1

/-- For a permutation `u` of `p + r` positions that takes the first `p` positions to themselves, the
induced permutation of the last `r` positions has the values of `u`, shifted by `p`. -/
theorem add_blockRight_apply {u : Equiv.Perm (Fin m)} (hm : p + r = m)
    (hu : ∀ a : Fin m, (u a).1 < p ↔ a.1 < p) (b : Fin r) :
    p + (blockRight p r u b).1 = (u ⟨p + b.1, by omega⟩).1 := by
  rw [blockRight, dif_pos ⟨hm, hu⟩]
  have h1 := hu ⟨p + b.1, by omega⟩
  simp only at h1
  change p + ((u ⟨p + b.1, _⟩).1 - p) = _
  omega

/-- A word in the crossings of the first `p` strands acts on the first `p` of `m` positions by
its permutation of `p` positions. -/
theorem wordPerm_apply_val_of_lt {l : List ℕ} (hl : ∀ a ∈ l, a + 1 < p) (hp : p ≤ m) (x : Fin m)
    (hx : x.1 < p) : (wordPerm m l x).1 = (wordPerm p l ⟨x.1, hx⟩).1 := by
  have h1 := wordPerm_map_add_apply (d := 0) hl (by omega) x ⟨x.1, hx⟩ (zero_add _).symm
  simpa using h1

/-- A word of the first block followed by a shifted word of the second block acts on the first
block by the permutation of the first word. -/
theorem wordPerm_append_map_add_apply_of_lt {l l' : List ℕ} (hl : ∀ a ∈ l, a + 1 < p)
    (hl' : ∀ b ∈ l', b + 1 < r) (hp : p ≤ m) (x : Fin m) (hx : x.1 < p) :
    (wordPerm m (l ++ l'.map (p + ·)) x).1 = (wordPerm p l ⟨x.1, hx⟩).1 := by
  rw [wordPerm_append, Equiv.Perm.mul_apply,
    wordPerm_map_add_apply_of_notMem hl' x (Or.inl hx), wordPerm_apply_val_of_lt hl hp x hx]

/-- A word of the first block followed by a shifted word of the second block acts on the second
block by the permutation of the second word. -/
theorem wordPerm_append_map_add_apply {l l' : List ℕ} (hl : ∀ a ∈ l, a + 1 < p)
    (hl' : ∀ b ∈ l', b + 1 < r) (hm : p + r = m) (x : Fin m) (c : Fin r) (hx : x.1 = p + c.1) :
    (wordPerm m (l ++ l'.map (p + ·)) x).1 = p + (wordPerm r l' c).1 := by
  have h1 := wordPerm_map_add_apply hl' hm.le x c hx
  rw [wordPerm_append, Equiv.Perm.mul_apply, wordPerm_apply_of_le hl _ (by omega), h1]

/-- The permutation of a word of the first block followed by a shifted word of the second block
takes the first block to itself. -/
theorem wordPerm_append_map_add_lt_iff {l l' : List ℕ} (hl : ∀ a ∈ l, a + 1 < p)
    (hl' : ∀ b ∈ l', b + 1 < r) (hm : p + r = m) (a : Fin m) :
    (wordPerm m (l ++ l'.map (p + ·)) a).1 < p ↔ a.1 < p := by
  by_cases ha : a.1 < p
  · rw [wordPerm_append_map_add_apply_of_lt hl hl' (by omega) a ha]
    exact iff_of_true (Fin.is_lt _) ha
  · rw [wordPerm_append_map_add_apply hl hl' hm a ⟨a.1 - p, by omega⟩ (by simp only; omega)]
    exact iff_of_false (by omega) ha

/-- The permutation of a word of the first block followed by a shifted word of the second block
induces the permutation of the first word on the first block. -/
theorem blockLeft_wordPerm_append_map_add {l l' : List ℕ} (hl : ∀ a ∈ l, a + 1 < p)
    (hl' : ∀ b ∈ l', b + 1 < r) (hm : p + r = m) :
    blockLeft p (wordPerm m (l ++ l'.map (p + ·))) = wordPerm p l := by
  have hp : p ≤ m := by omega
  refine Equiv.ext fun a => Fin.ext ?_
  rw [blockLeft_apply hp (wordPerm_append_map_add_lt_iff hl hl' hm),
    wordPerm_append_map_add_apply_of_lt hl hl' hp _ a.2]
  rfl

/-- The permutation of a word of the first block followed by a shifted word of the second block
induces the permutation of the second word on the second block. -/
theorem blockRight_wordPerm_append_map_add {l l' : List ℕ} (hl : ∀ a ∈ l, a + 1 < p)
    (hl' : ∀ b ∈ l', b + 1 < r) (hm : p + r = m) :
    blockRight p r (wordPerm m (l ++ l'.map (p + ·))) = wordPerm r l' := by
  refine Equiv.ext fun b => Fin.ext ?_
  have h1 := add_blockRight_apply hm (wordPerm_append_map_add_lt_iff hl hl' hm) b
  rw [wordPerm_append_map_add_apply hl hl' hm _ b rfl] at h1
  omega

/-- The word of a permutation `u` of the two blocks: the word of the permutation of the first
block followed by the shifted word of the permutation of the second block. -/
noncomputable def blockWord (p r : ℕ) (u : Equiv.Perm (Fin m)) : List ℕ :=
  permWord (blockLeft p u) ++ (permWord (blockRight p r u)).map (p + ·)

/-- The letters of the word of a permutation of the two blocks are crossings of two strands of
the same block. -/
theorem lt_of_mem_blockWord (hm : p + r = m) (u : Equiv.Perm (Fin m)) :
    ∀ a ∈ blockWord p r u, a + 1 ≠ p ∧ a + 1 < m := by
  intro a ha
  rw [blockWord, List.mem_append, List.mem_map] at ha
  rcases ha with ha | ⟨b, hb, rfl⟩
  · have h1 := lt_of_mem_permWord _ a ha
    omega
  · have h1 := lt_of_mem_permWord _ b hb
    omega

/-- The word of a permutation of the two blocks is a word of this permutation. -/
theorem wordPerm_blockWord {u : Equiv.Perm (Fin m)} (hm : p + r = m)
    (hu : ∀ a : Fin m, (u a).1 < p ↔ a.1 < p) : wordPerm m (blockWord p r u) = u := by
  have hp : p ≤ m := by omega
  refine Equiv.ext fun x => Fin.ext ?_
  by_cases hx : x.1 < p
  · rw [blockWord, wordPerm_append_map_add_apply_of_lt (lt_of_mem_permWord _)
      (lt_of_mem_permWord _) hp x hx, wordPerm_permWord, blockLeft_apply hp hu]
    rfl
  · rw [blockWord, wordPerm_append_map_add_apply (lt_of_mem_permWord _) (lt_of_mem_permWord _)
      hm x ⟨x.1 - p, by omega⟩ (by simp only; omega), wordPerm_permWord,
      add_blockRight_apply hm hu]
    exact congrArg (fun y : Fin m => (u y).1) (Fin.ext (by simp only; omega))

/-- The inversions of the permutations that a permutation of the two blocks induces on the
blocks are inversions of the permutation. -/
theorem invCount_blockLeft_add_blockRight_le {u : Equiv.Perm (Fin m)} (hm : p + r = m)
    (hu : ∀ a : Fin m, (u a).1 < p ↔ a.1 < p) :
    invCount (blockLeft p u) + invCount (blockRight p r u) ≤ invCount u := by
  have hp : p ≤ m := by omega
  rw [invCount, invCount, ← Finset.card_disjSum]
  refine Finset.card_le_card_of_injOn
    (Sum.elim (fun q => (Fin.castLE hp q.1, Fin.castLE hp q.2))
      (fun q => (⟨p + q.1.1, by omega⟩, ⟨p + q.2.1, by omega⟩))) ?_ ?_
  · rintro (⟨a, b⟩ | ⟨a, b⟩) hq
    · rw [Finset.mem_coe, Finset.inl_mem_disjSum, mem_inversions] at hq
      rw [Sum.elim_inl, Finset.mem_coe, mem_inversions]
      have h1 := blockLeft_apply hp hu a
      have h2 := blockLeft_apply hp hu b
      refine ⟨hq.1, ?_⟩
      have h3 : (blockLeft p u b).1 < (blockLeft p u a).1 := hq.2
      rw [h1, h2] at h3
      exact h3
    · rw [Finset.mem_coe, Finset.inr_mem_disjSum, mem_inversions] at hq
      rw [Sum.elim_inr, Finset.mem_coe, mem_inversions]
      have h1 := add_blockRight_apply hm hu a
      have h2 := add_blockRight_apply hm hu b
      have h3 : (blockRight p r u b).1 < (blockRight p r u a).1 := hq.2
      have h4 : a.1 < b.1 := hq.1
      refine ⟨Nat.add_lt_add_left h4 p, ?_⟩
      change (u ⟨p + b.1, _⟩).1 < (u ⟨p + a.1, _⟩).1
      omega
  · rintro (⟨a, b⟩ | ⟨a, b⟩) - (⟨a', b'⟩ | ⟨a', b'⟩) - h
    · simp only [Sum.elim_inl, Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at h
      rw [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
      exact h
    · simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at h
      have := a.2
      omega
    · simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at h
      have := a'.2
      omega
    · simp only [Sum.elim_inr, Prod.mk.injEq, Fin.ext_iff] at h
      rw [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
      omega

/-- The word of a permutation of the two blocks is reduced. -/
theorem length_blockWord {u : Equiv.Perm (Fin m)} (hm : p + r = m)
    (hu : ∀ a : Fin m, (u a).1 < p ↔ a.1 < p) : (blockWord p r u).length = invCount u := by
  have h1 := invCount_wordPerm_le m (blockWord p r u)
  have h2 := invCount_blockLeft_add_blockRight_le hm hu
  have h3 : (blockWord p r u).length =
      invCount (blockLeft p u) + invCount (blockRight p r u) := by
    rw [blockWord, List.length_append, List.length_map, length_permWord, length_permWord]
  rw [wordPerm_blockWord hm hu] at h1
  omega

/-- The inversions of a permutation of the two blocks are those of the permutations that it
induces on the blocks. -/
theorem invCount_eq_blockLeft_add_blockRight {u : Equiv.Perm (Fin m)} (hm : p + r = m)
    (hu : ∀ a : Fin m, (u a).1 < p ↔ a.1 < p) :
    invCount u = invCount (blockLeft p u) + invCount (blockRight p r u) := by
  rw [← length_blockWord hm hu, blockWord, List.length_append, List.length_map, length_permWord,
    length_permWord]

/-- The inversions of the permutation of a word of the first block followed by a shifted word
of the second block are those of the permutations of the two words; so reduced words of the
blocks give a reduced word. -/
theorem invCount_wordPerm_append_map_add {l l' : List ℕ} (hl : ∀ a ∈ l, a + 1 < p)
    (hl' : ∀ b ∈ l', b + 1 < r) (hm : p + r = m) :
    invCount (wordPerm m (l ++ l'.map (p + ·))) =
      invCount (wordPerm p l) + invCount (wordPerm r l') := by
  rw [invCount_eq_blockLeft_add_blockRight hm (wordPerm_append_map_add_lt_iff hl hl' hm),
    blockLeft_wordPerm_append_map_add hl hl' hm, blockRight_wordPerm_append_map_add hl hl' hm]

end Block

end KLRAlgebra
