/-
Cabled words with the bundles split into smaller ones.
-/
import Canon.Lemmas.LMOV.Cable.Moves

/-!
# Splitting the bundles of a cabled word

When every position of a word is split into some positions, possibly none, whose sizes add up to
its size, the expanded word has the same braid, and its permutation moves the parts of a position
as a block.

* `LMOV.Cable.wordBraid_expandWord`: the braid of the expanded word.
* `LMOV.Cable.wordPerm_expandWord`: its permutation.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Cable

open Braid ArtinFamily
open Braid.BraidGroup (σNat σNat_rel)

/-! ### The opposite word and its permutation -/

/-- The opposite of the opposite word is the word. -/
theorem invLetters_invLetters (w : List (ℕ × Bool)) : invLetters (invLetters w) = w := by
  simp [invLetters, List.map_reverse, Function.comp_def]

/-- The permutation of a concatenation. -/
theorem wordPerm_append (u w : List (ℕ × Bool)) :
    wordPerm (u ++ w) = wordPerm u * wordPerm w := by
  simp [wordPerm, List.prod_append]

/-- The opposite word has the inverse permutation. -/
theorem wordPerm_invLetters : ∀ w : List (ℕ × Bool), wordPerm (invLetters w) = (wordPerm w)⁻¹
  | [] => inv_one.symm
  | l :: w => by
    rw [invLetters_cons, wordPerm_append, wordPerm_invLetters w, wordPerm_cons l w,
      mul_inv_rev]
    exact congrArg ((wordPerm w)⁻¹ * ·) ((mul_one _).trans (Equiv.swap_inv _ _).symm)

/-! ### The crossing of two groups of positions -/

/-- One position more in the first group. -/
theorem gridWord_succ (o a b : ℕ) :
    gridWord o (a + 1) b = gridWord o a b ++ gridWord (o + a) 1 b := by
  simp [gridWord, List.range_succ]

/-- One position more passed by a single position. -/
theorem gridWord_one_succ (o b : ℕ) : gridWord o 1 (b + 1) = (o + b) :: gridWord o 1 b := by
  simp [gridWord, List.range_succ]

/-- The letters stay between the first and the last position of the two groups. -/
theorem mem_gridWord {o a b x : ℕ} (h : x ∈ gridWord o a b) : o ≤ x ∧ x + 2 ≤ o + a + b := by
  simp only [gridWord, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_reverse] at h
  obtain ⟨j, hj, d, hd, rfl⟩ := h
  omega

/-- A single position passes a group. -/
theorem wordPerm_gridWord_one (o : ℕ) : ∀ b q : ℕ,
    wordPerm ((gridWord o 1 b).map fun i => (i, true)) q =
      if q < o then q else if q = o then o + b else if q ≤ o + b then q - 1 else q
  | 0, q => by
    simp only [gridWord, List.range_zero, List.reverse_nil, List.map_nil, List.flatMap_cons,
      List.range_one, List.flatMap_nil, List.append_nil, wordPerm, List.prod_nil,
      Equiv.Perm.one_apply]
    split_ifs <;> omega
  | b + 1, q => by
    rw [gridWord_one_succ, List.map_cons, wordPerm_cons, Equiv.Perm.mul_apply,
      wordPerm_gridWord_one o b, swapPos_apply]
    split_ifs <;> omega

/-- **The crossing of two groups of positions exchanges them.** -/
theorem wordPerm_gridWord (o : ℕ) : ∀ a b q : ℕ,
    wordPerm ((gridWord o a b).map fun i => (i, true)) q =
      if q < o then q else if q < o + a then q + b else if q < o + a + b then q - a else q
  | 0, b, q => by
    simp only [gridWord, List.range_zero, List.flatMap_nil, List.map_nil, wordPerm,
      List.prod_nil, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | a + 1, b, q => by
    rw [gridWord_succ, List.map_append, wordPerm_append, Equiv.Perm.mul_apply,
      wordPerm_gridWord o a b, wordPerm_gridWord_one]
    split_ifs <;> omega

/-- The offsets outside two crossing groups are kept. -/
theorem offset_sizesAfter_gridWord {o a b q : ℕ} (sz : ℕ → ℕ) (hq : q ≤ o ∨ o + a + b ≤ q) :
    offset (sizesAfter ((gridWord o a b).map fun i => (i, true)) sz) q = offset sz q :=
  offset_sizesAfter_of_forall (fun l hl => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    obtain ⟨h1, h2⟩ := mem_gridWord hx
    show x + 1 ≠ q
    omega) sz

/-- The offset between two groups that have crossed. -/
theorem offset_sizesAfter_gridWord_mid (o a b : ℕ) (sz : ℕ → ℕ) :
    offset (sizesAfter ((gridWord o a b).map fun i => (i, true)) sz) (o + a) + offset sz (o + b) =
      offset sz o + offset sz (o + b + a) := by
  set f := sizesAfter ((gridWord o a b).map fun i => (i, true)) sz with hf
  have h1 : offset (fun j => f (o + j)) a = offset (fun j => sz (o + b + j)) a :=
    offset_congr fun j hj => by
      rw [hf, sizesAfter_eq, Function.comp_apply, wordPerm_gridWord, if_neg (by omega),
        if_pos (by omega), Nat.add_right_comm]
  rw [offset_add f, offset_sizesAfter_gridWord sz (Or.inl le_rfl), offset_add sz (o + b), h1]
  omega

variable {N : ℕ}

/-- The braid of a single position passing a group. -/
theorem wordBraid_gridWord_one {o : ℕ} : ∀ {b : ℕ} {sz : ℕ → ℕ} {A : ℕ},
    offset sz (o + b + 1) ≤ N → offset sz o + A = offset sz (o + b) →
      wordBraid N ((gridWord o 1 b).map fun i => (i, true)) sz =
        blockProd (shift (offset sz o) (σNat N)) (sz (o + b)) A
  | 0, sz, A, _, hA => by
    obtain rfl : A = 0 := by simpa using hA
    simp [gridWord, wordBraid]
  | b + 1, sz, A, hN, hA => by
    set sz' := sz ∘ swapPos (o + b) with hsz'
    have ho : offset sz' o = offset sz o := offset_comp_swapPos sz _ o (by omega)
    have hb : offset sz' (o + b) = offset sz (o + b) := offset_comp_swapPos sz _ _ (by omega)
    have hb1 : offset sz' (o + b + 1) = offset sz (o + b) + sz (o + b + 1) :=
      offset_comp_swapPos_succ sz _
    have hm : sz' (o + b) = sz (o + b + 1) := by simp [hsz', swapPos_apply]
    simp only [← Nat.add_assoc, offset_succ] at hN hA
    have hle := offset_mono sz (Nat.le_add_right o b)
    obtain ⟨A', hA'⟩ : ∃ A', offset sz o + A' = offset sz (o + b) :=
      ⟨offset sz (o + b) - offset sz o, by omega⟩
    obtain rfl : A = A' + sz (o + b) := by omega
    rw [gridWord_one_succ, List.map_cons, wordBraid, letterBraid_true, ← hsz',
      wordBraid_gridWord_one (sz := sz') (A := A') (by omega) (by omega), ho, hm,
      ← Nat.add_assoc o b 1, ← hA', ← shift_shift A' (offset sz o) (s := σNat N)]
    exact (((σNat_rel N).shifted (offset sz o)).blockProd_add_right (sz (o + b)) (by omega)).symm

/-- **The braid of two crossing groups of bundles is the crossing of their unions.** -/
theorem wordBraid_gridWord {o b : ℕ} : ∀ {a : ℕ} {sz : ℕ → ℕ} {L R : ℕ},
    offset sz (o + b + a) ≤ N → offset sz o + L = offset sz (o + b) →
      offset sz (o + b) + R = offset sz (o + b + a) →
      wordBraid N ((gridWord o a b).map fun i => (i, true)) sz =
        blockProd (shift (offset sz o) (σNat N)) R L
  | 0, sz, L, R, _, _, hR => by
    obtain rfl : R = 0 := by simpa using hR
    simp [gridWord, wordBraid]
  | a + 1, sz, L, R, hN, hL, hR => by
    set g := (gridWord o a b).map fun i => (i, true) with hg
    set f := sizesAfter g sz with hf
    have hmid : offset f (o + a) + offset sz (o + b) = offset sz o + offset sz (o + b + a) :=
      offset_sizesAfter_gridWord_mid o a b sz
    have hend : offset f (o + a + b) = offset sz (o + a + b) :=
      offset_sizesAfter_gridWord sz (Or.inr le_rfl)
    have hend' : offset f (o + a + b + 1) = offset sz (o + a + b + 1) :=
      offset_sizesAfter_gridWord sz (Or.inr (by omega))
    rw [offset_succ, offset_succ, hend] at hend'
    rw [show o + b + a = o + a + b by omega] at hmid
    rw [show o + b + (a + 1) = o + a + b + 1 by omega, offset_succ] at hN hR
    have hle := offset_mono sz (show o + b ≤ o + a + b by omega)
    obtain ⟨R', hR'⟩ : ∃ R', offset sz (o + b) + R' = offset sz (o + a + b) :=
      ⟨offset sz (o + a + b) - offset sz (o + b), by omega⟩
    obtain rfl : R = R' + sz (o + a + b) := by omega
    rw [gridWord_succ, List.map_append, wordBraid_append,
      wordBraid_gridWord (L := L) (R := R') (by rw [Nat.add_right_comm]; omega) hL
        (by rw [Nat.add_right_comm o b a]; exact hR'),
      wordBraid_gridWord_one (o := o + a) (sz := f) (A := L) (by rw [offset_succ]; omega)
        (by omega),
      show offset f (o + a) = offset sz o + R' by omega, blockProd_add_left, shift_shift,
      show f (o + a + b) = sz (o + a + b) by omega]

/-! ### Expanded words -/

/-- **The permutation of an expanded letter.** -/
theorem wordPerm_expandLetter (parts : ℕ → ℕ) (i : ℕ) (c : Bool) (q : ℕ) :
    wordPerm (expandLetter parts (i, c)) q =
      if q < offset parts i then q
      else if q < offset parts i + parts (i + 1) then q + parts i
      else if q < offset parts i + parts (i + 1) + parts i then q - parts (i + 1) else q := by
  cases c
  · have h : expandLetter parts (i, false) =
        invLetters ((gridWord (offset parts i) (parts i) (parts (i + 1))).map
          fun j => (j, true)) := by
      simp [expandLetter, invLetters, List.map_reverse, Function.comp_def]
    rw [h, wordPerm_invLetters, Equiv.Perm.inv_eq_iff_eq, wordPerm_gridWord]
    split_ifs <;> omega
  · exact wordPerm_gridWord _ _ _ q

/-- The letters of an expanded letter. -/
theorem mem_expandLetter {parts : ℕ → ℕ} {i : ℕ} {c : Bool} {x : ℕ × Bool}
    (h : x ∈ expandLetter parts (i, c)) :
    offset parts i ≤ x.1 ∧ x.1 + 2 ≤ offset parts i + parts i + parts (i + 1) := by
  cases c <;> simp only [expandLetter, cond_false, cond_true, List.mem_map, List.mem_reverse] at h
  all_goals
    obtain ⟨y, hy, rfl⟩ := h
    have := mem_gridWord hy
    constructor <;> dsimp only <;> omega

/-- The expanded word lives on the parts. -/
theorem IsWordOn.expandWord {k : ℕ} : ∀ {w : List (ℕ × Bool)}, IsWordOn k w →
    ∀ parts : ℕ → ℕ, IsWordOn (offset parts k) (Cable.expandWord w parts)
  | [], _, _ => isWordOn_nil _
  | (i, c) :: w, h, parts => by
    obtain ⟨hi, hw⟩ := isWordOn_cons.1 h
    dsimp only at hi
    refine isWordOn_append.2 ⟨fun x hx => ?_, ?_⟩
    · have h1 := mem_expandLetter hx
      have h2 := offset_add_le parts hi
      rw [offset_succ] at h2
      omega
    · rw [← offset_comp_swapPos parts i k hi.ne']
      exact IsWordOn.expandWord hw _

/-- **The permutation of an expanded word moves the parts of a position as a block.** -/
theorem wordPerm_expandWord {k : ℕ} : ∀ {w : List (ℕ × Bool)}, IsWordOn k w →
    ∀ {parts : ℕ → ℕ} {q j : ℕ}, q < k → j < sizesAfter w parts q →
      wordPerm (expandWord w parts) (offset (sizesAfter w parts) q + j) =
        offset parts (wordPerm w q) + j
  | [], _, _, _, _, _, _ => rfl
  | (i, c) :: w, h, parts, q, j, hq, hj => by
    obtain ⟨hi, hw⟩ := isWordOn_cons.1 h
    dsimp only [sizesAfter] at hj ⊢
    have ih := wordPerm_expandWord hw hq hj
    rw [sizesAfter_eq, Function.comp_apply] at hj
    rw [expandWord, wordPerm_append, Equiv.Perm.mul_apply, ih, wordPerm_cons,
      Equiv.Perm.mul_apply, wordPerm_expandLetter]
    dsimp only
    generalize wordPerm w q = r at hj ⊢
    have hsucc := offset_succ parts i
    rcases eq_or_ne r i with rfl | h1
    · have e1 : swapPos r r = r + 1 := by simp [swapPos_apply]
      rw [Function.comp_apply, e1] at hj
      rw [offset_comp_swapPos parts r r (by omega), e1]
      split_ifs <;> omega
    rcases eq_or_ne r (i + 1) with rfl | h2
    · have e1 : swapPos i (i + 1) = i := by simp [swapPos_apply]
      rw [Function.comp_apply, e1] at hj
      rw [offset_comp_swapPos_succ, e1]
      split_ifs <;> omega
    have e1 : swapPos i r = r := by simp [swapPos_apply, h1, h2]
    rw [Function.comp_apply, e1] at hj
    rw [offset_comp_swapPos parts i r h2, e1]
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · have := offset_add_le parts h3
      split_ifs <;> omega
    · have := offset_add_le parts (show i + 1 < r by omega)
      split_ifs <;> omega

/-- The parts of an expanded letter after it. -/
theorem sizesAfter_expandLetter {α : Type*} (parts : ℕ → ℕ) (i : ℕ) (c : Bool) (f : ℕ → α) :
    sizesAfter (expandLetter parts (i, c)) f =
      sizesAfter
        ((gridWord (offset parts i) (parts (i + 1)) (parts i)).map fun j => (j, true)) f := by
  rw [sizesAfter_eq, sizesAfter_eq]
  refine funext fun q => congrArg f ?_
  rw [wordPerm_expandLetter, wordPerm_gridWord]

/-- **Splitting the bundles keeps the braid.** -/
theorem wordBraid_expandWord {k : ℕ} : ∀ {w : List (ℕ × Bool)}, IsWordOn k w →
    ∀ {sz parts fine : ℕ → ℕ}, offset sz k ≤ N →
      (∀ p ≤ k, offset sz p = offset fine (offset parts p)) →
      wordBraid N (expandWord w parts) fine = wordBraid N w sz
  | [], _, _, _, _, _, _ => rfl
  | (i, c) :: w, h, sz, parts, fine, hN, hp => by
    obtain ⟨hi, hw⟩ := isWordOn_cons.1 h
    dsimp only at hi
    set o := offset parts i with ho
    set g := (gridWord o (parts (i + 1)) (parts i)).map fun j => (j, true) with hg
    set fine' := sizesAfter g fine with hfine'
    have hmid : offset fine' (o + parts (i + 1)) + offset fine (o + parts i) =
        offset fine o + offset fine (o + parts i + parts (i + 1)) :=
      offset_sizesAfter_gridWord_mid _ _ _ _
    have hout : ∀ x, x ≤ o ∨ o + parts (i + 1) + parts i ≤ x →
        offset fine' x = offset fine x := fun x hx => offset_sizesAfter_gridWord fine hx
    have p0 : offset fine o = offset sz i := (hp i (by omega)).symm
    have p1 : offset fine (o + parts i) = offset sz i + sz i := by
      rw [ho, ← offset_succ, ← hp (i + 1) (by omega), offset_succ]
    have p2 : offset fine (o + parts i + parts (i + 1)) = offset sz i + sz i + sz (i + 1) := by
      rw [ho, ← offset_succ, ← offset_succ, ← hp (i + 1 + 1) (by omega), offset_succ, offset_succ]
    have hk2 := offset_add_le sz (show i + 1 < k from hi)
    rw [offset_succ] at hk2
    have hp' : ∀ p ≤ k, offset (sz ∘ swapPos i) p =
        offset fine' (offset (parts ∘ swapPos i) p) := by
      intro p hpk
      rcases eq_or_ne p (i + 1) with rfl | hne
      · rw [offset_comp_swapPos_succ, offset_comp_swapPos_succ, ← ho]
        omega
      · rw [offset_comp_swapPos sz i p hne, offset_comp_swapPos parts i p hne, hp p hpk]
        refine (hout _ ?_).symm
        rcases Nat.lt_or_gt_of_ne hne with h1 | h1
        · exact Or.inl (offset_mono parts (by omega))
        · have := offset_add_le parts h1
          rw [offset_succ, ← ho] at this
          omega
    rw [expandWord, wordBraid_append, wordBraid, sizesAfter_expandLetter, ← ho, ← hg, ← hfine',
      wordBraid_expandWord hw ((offset_comp_swapPos sz i k hi.ne').trans_le hN) hp']
    congr 1
    cases c
    · set g' := (gridWord o (parts i) (parts (i + 1))).map fun j => (j, true) with hg'
      have hexp : expandLetter parts (i, false) = invLetters g' := by
        simp [hg', ho, expandLetter, invLetters, List.map_reverse, Function.comp_def]
      have hback : sizesAfter g' fine' = fine := by
        have h1 : fine' = sizesAfter (invLetters g') fine := by
          rw [← hexp, sizesAfter_expandLetter]
        have h2 := sizesAfter_invLetters (invLetters g') fine
        rwa [invLetters_invLetters, ← h1] at h2
      rw [hexp]
      conv_lhs => rw [← hback]
      rw [wordBraid_invLetters, letterBraid_false,
        wordBraid_gridWord (sz := fine') (L := sz (i + 1)) (R := sz i) ?_ ?_ ?_,
        hout o (Or.inl le_rfl), p0]
      · rw [hout _ (Or.inr le_rfl), Nat.add_right_comm, p2]
        omega
      · rw [hout o (Or.inl le_rfl)]
        omega
      · rw [hout (o + parts (i + 1) + parts i) (Or.inr le_rfl),
          Nat.add_right_comm o (parts (i + 1)) (parts i)]
        omega
    · rw [letterBraid_true, ← p0]
      dsimp only [expandLetter, cond_true]
      rw [← ho]
      exact wordBraid_gridWord (L := sz i) (R := sz (i + 1)) (by omega) (by omega) (by omega)

/-- The bundles of the groups of positions. -/
theorem offset_sum_parts (parts fine : ℕ → ℕ) : ∀ p,
    offset (fun q => ∑ j ∈ Finset.range (parts q), fine (offset parts q + j)) p =
      offset fine (offset parts p)
  | 0 => rfl
  | p + 1 => by
    rw [offset_succ, offset_succ parts, offset_add fine, offset_sum_parts parts fine p]
    rfl

/-- The braid of an expanded word is that of the word on the sums of the groups. -/
theorem wordBraid_expandWord_sum {k : ℕ} {w : List (ℕ × Bool)} (hw : IsWordOn k w)
    {parts fine : ℕ → ℕ} (hN : offset fine (offset parts k) ≤ N) :
    wordBraid N (expandWord w parts) fine =
      wordBraid N w fun q => ∑ j ∈ Finset.range (parts q), fine (offset parts q + j) :=
  wordBraid_expandWord hw ((offset_sum_parts parts fine k).trans_le hN)
    fun p _ => offset_sum_parts parts fine p

end LMOV.Cable
