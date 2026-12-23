/-
Relations between cabled braid words.
-/
import Canon.Lemmas.LMOV.Cable.Basic
import Canon.Lemmas.LMOV.Congruence.Basic
import Canon.Lemmas.Braid.CableGen
import Canon.Lemmas.QuantumInvariant.TypeACabling.BundleBraid

/-!
# Relations between cabled braid words

The braids of words on bundles respect the moves of words, and braids and elements inside one
bundle slide through the braid of a word to the place of that bundle at the other end.

* `LMOV.Cable.WordMove.wordBraid_eq`: a move of words keeps the braid.
* `LMOV.Cable.σNat_mul_wordBraid`, `LMOV.Cable.crossHom_wordBraid_mul_slot`: sliding.
* `LMOV.Cable.wordBraid_invLetters`: the opposite word gives the inverse braid.
* `LMOV.Cable.cableBraid_eq_wordBraid`: agreement with the cables of strands.
-/

noncomputable section

namespace ArtinFamily

variable {G : Type*} [Group G] {s : ℕ → G} {M : ℕ}

/-- The product of the blocks of length `a + b` splits the second cable into two. -/
lemma Rel.blockProd_add_right (h : Rel s M) {m a : ℕ} :
    ∀ b, m + a + b ≤ M + 1 →
      blockProd s m (a + b) = blockProd (shift a s) m b * blockProd s m a
  | 0, _ => by simp
  | b + 1, hb => by
    rw [← Nat.add_assoc, h.blockProd_succ_right (by omega),
      (h.shifted a).blockProd_succ_right (by omega), shift_shift,
      h.blockProd_add_right b (by omega), mul_assoc]

/-- The braid relation of three cables of any sizes. -/
lemma Rel.blockProd_braid (h : Rel s M) {a b c : ℕ} (habc : a + b + c ≤ M + 1) :
    blockProd s b a * blockProd (shift b s) c a * blockProd s c b =
      blockProd (shift a s) c b * blockProd s c a * blockProd (shift c s) b a := by
  have hs : blockProd (shift a s) c b * blockProd s (b + c) a =
      blockProd s (b + c) a * blockProd s c b :=
    blockProd_mul_of_forall (K := b + c - 1)
      (fun i hi => h.mul_blockProd (m := b + c) (n := a) (by omega) (by omega)) (by omega)
  rw [← blockProd_add_left, ← hs, mul_assoc (blockProd (shift a s) c b), ← blockProd_add_left,
    Nat.add_comm b c]

/-- Crossings of cables without common strands commute. -/
lemma Rel.commute_blockProd_shift (h : Rel s M) {o o' a b a' b' : ℕ}
    (hd : o + a + b ≤ o') (hM : o' + a' + b' ≤ M + 1) :
    Commute (blockProd (shift o s) a b) (blockProd (shift o' s) a' b') := by
  refine commute_blockProd_of_forall fun j hj => ?_
  refine (commute_blockProd_of_forall fun i hi => ?_).symm
  rw [shift_apply, shift_apply]
  exact h.commute (by omega) (by omega) (Or.inr (by omega))

end ArtinFamily

namespace LMOV.Cable

open Braid ArtinFamily
open Braid.BraidGroup (σNat σNat_rel)

/-! ### Positions and offsets -/

/-- The exchanged positions and the fixed ones. -/
theorem swapPos_apply (i p : ℕ) :
    swapPos i p = if p = i then i + 1 else if p = i + 1 then i else p :=
  Equiv.swap_apply_def i (i + 1) p

/-- The exchange of two positions is an involution. -/
@[simp]
theorem swapPos_swapPos (i p : ℕ) : swapPos i (swapPos i p) = p :=
  Equiv.swap_apply_self i (i + 1) p

/-- Exchanges of distant positions commute. -/
theorem swapPos_comm {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) (p : ℕ) :
    swapPos i (swapPos j p) = swapPos j (swapPos i p) :=
  Equiv.Perm.congr_fun (Equiv.Perm.disjoint_swap_swap (by simp; omega)).commute.eq p

/-- The braid relation of exchanges. -/
theorem swapPos_braid (i p : ℕ) :
    swapPos i (swapPos (i + 1) (swapPos i p)) =
      swapPos (i + 1) (swapPos i (swapPos (i + 1) p)) := by
  have a1 : i + 1 ≠ i := by omega
  have a2 : i + 1 + 1 ≠ i := by omega
  have a3 : i + 1 + 1 ≠ i + 1 := by omega
  rcases eq_or_ne p i with rfl | h1
  · simp only [swapPos_apply, if_true, if_false, a2, a3, a1.symm, a2.symm, a3.symm]
  rcases eq_or_ne p (i + 1) with rfl | h2
  · simp only [swapPos_apply, if_true, if_false, a1, a2, a3, a1.symm, a2.symm, a3.symm]
  rcases eq_or_ne p (i + 1 + 1) with rfl | h3
  · simp only [swapPos_apply, if_true, if_false, a1, a2, a3, a1.symm, a2.symm]
  simp only [swapPos_apply, if_false, h1, h2, h3]

/-- The first bundle begins with the first strand. -/
@[simp]
theorem offset_zero (sz : ℕ → ℕ) : offset sz 0 = 0 := rfl

/-- The next bundle begins where the last one ends. -/
theorem offset_succ (sz : ℕ → ℕ) (i : ℕ) : offset sz (i + 1) = offset sz i + sz i :=
  Finset.sum_range_succ sz i

/-- The offsets of a run of positions. -/
theorem offset_add (sz : ℕ → ℕ) (i x : ℕ) :
    offset sz (i + x) = offset sz i + offset (fun j => sz (i + j)) x :=
  Finset.sum_range_add sz i x

/-- The offsets increase. -/
theorem offset_mono (sz : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : offset sz i ≤ offset sz j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

/-- A bundle ends before the following ones begin. -/
theorem offset_add_le (sz : ℕ → ℕ) {i j : ℕ} (h : i < j) : offset sz i + sz i ≤ offset sz j :=
  (offset_succ sz i).symm.trans_le (offset_mono sz h)

/-- The offset of a position depends on the earlier sizes only. -/
theorem offset_congr {sz sz' : ℕ → ℕ} {k : ℕ} (h : ∀ p < k, sz p = sz' p) :
    offset sz k = offset sz' k :=
  Finset.sum_congr rfl fun p hp => h p (Finset.mem_range.1 hp)

/-- An exchange keeps the offsets of the positions other than the second exchanged one. -/
theorem offset_comp_swapPos (sz : ℕ → ℕ) (i : ℕ) :
    ∀ p, p ≠ i + 1 → offset (sz ∘ swapPos i) p = offset sz p
  | 0, _ => rfl
  | p + 1, hp => by
    rcases eq_or_ne p (i + 1) with rfl | hp'
    · rw [offset_succ, offset_succ, offset_succ, offset_succ,
        offset_comp_swapPos sz i i (by omega)]
      simp only [Function.comp_apply, swapPos_apply]
      rw [if_pos trivial, if_neg (by omega), if_pos trivial]
      omega
    · rw [offset_succ, offset_succ, offset_comp_swapPos sz i p hp', Function.comp_apply,
        swapPos_apply, if_neg (by omega), if_neg hp']

/-- The offset of the second exchanged position. -/
theorem offset_comp_swapPos_succ (sz : ℕ → ℕ) (i : ℕ) :
    offset (sz ∘ swapPos i) (i + 1) = offset sz i + sz (i + 1) := by
  rw [offset_succ, offset_comp_swapPos sz i i (by omega), Function.comp_apply, swapPos_apply,
    if_pos rfl]

/-! ### Sizes below a word -/

/-- The permutation of a longer word. -/
theorem wordPerm_cons (l : ℕ × Bool) (w : List (ℕ × Bool)) :
    wordPerm (l :: w) = swapPos l.1 * wordPerm w := rfl

/-- The sizes below a concatenation. -/
theorem sizesAfter_append {α : Type*} : ∀ (u w : List (ℕ × Bool)) (f : ℕ → α),
    sizesAfter (u ++ w) f = sizesAfter w (sizesAfter u f)
  | [], _, _ => rfl
  | l :: u, w, f => sizesAfter_append u w (f ∘ swapPos l.1)

/-- The empty word is a word on every number of positions. -/
theorem isWordOn_nil (k : ℕ) : IsWordOn k [] := fun _ h => absurd h List.not_mem_nil

/-- The letters and the rest of a word. -/
theorem isWordOn_cons {k : ℕ} {l : ℕ × Bool} {w : List (ℕ × Bool)} :
    IsWordOn k (l :: w) ↔ l.1 + 1 < k ∧ IsWordOn k w :=
  List.forall_mem_cons

/-- The two parts of a word. -/
theorem isWordOn_append {k : ℕ} {u w : List (ℕ × Bool)} :
    IsWordOn k (u ++ w) ↔ IsWordOn k u ∧ IsWordOn k w :=
  List.forall_mem_append

/-- A word permutes the positions below `k`. -/
theorem wordPerm_lt {k : ℕ} : ∀ {w : List (ℕ × Bool)}, IsWordOn k w →
    ∀ {q : ℕ}, q < k → wordPerm w q < k
  | [], _, _, hq => hq
  | l :: w, h, q, hq => by
    have h' := wordPerm_lt (isWordOn_cons.1 h).2 hq
    have := (isWordOn_cons.1 h).1
    rw [wordPerm_cons, Equiv.Perm.mul_apply, swapPos_apply]
    split_ifs <;> omega

/-- A word fixes the other positions. -/
theorem sizesAfter_apply_of_le {α : Type*} {k : ℕ} : ∀ {w : List (ℕ × Bool)}, IsWordOn k w →
    ∀ (f : ℕ → α) {q : ℕ}, k ≤ q → sizesAfter w f q = f q
  | [], _, _, _, _ => rfl
  | l :: w, h, f, q, hq => by
    have := (isWordOn_cons.1 h).1
    rw [sizesAfter, sizesAfter_apply_of_le (isWordOn_cons.1 h).2 _ hq, Function.comp_apply,
      swapPos_apply, if_neg (by omega), if_neg (by omega)]

/-- An offset that no letter moves. -/
theorem offset_sizesAfter_of_forall {q : ℕ} : ∀ {w : List (ℕ × Bool)},
    (∀ l ∈ w, l.1 + 1 ≠ q) → ∀ sz : ℕ → ℕ, offset (sizesAfter w sz) q = offset sz q
  | [], _, _ => rfl
  | l :: w, h, sz => by
    rw [sizesAfter, offset_sizesAfter_of_forall fun x hx => h x (List.mem_cons_of_mem _ hx),
      offset_comp_swapPos sz l.1 q (h l List.mem_cons_self).symm]

/-- A word keeps the number of strands. -/
theorem offset_sizesAfter {k : ℕ} {w : List (ℕ × Bool)} (hw : IsWordOn k w) (sz : ℕ → ℕ) :
    offset (sizesAfter w sz) k = offset sz k :=
  offset_sizesAfter_of_forall (fun l hl => (hw l hl).ne) sz

/-! ### One letter -/

variable {N : ℕ}

/-- The positive letter. -/
theorem letterBraid_true (N : ℕ) (sz : ℕ → ℕ) (i : ℕ) :
    letterBraid N sz (i, true) =
      blockProd (shift (offset sz i) (σNat N)) (sz (i + 1)) (sz i) := rfl

/-- The negative letter. -/
theorem letterBraid_false (N : ℕ) (sz : ℕ → ℕ) (i : ℕ) :
    letterBraid N sz (i, false) =
      (blockProd (shift (offset sz i) (σNat N)) (sz i) (sz (i + 1)))⁻¹ := rfl

/-- The letter of the other sign on the exchanged bundles is the inverse. -/
theorem letterBraid_not (N : ℕ) (sz : ℕ → ℕ) (i : ℕ) (b : Bool) :
    letterBraid N (sz ∘ swapPos i) (i, !b) = (letterBraid N sz (i, b))⁻¹ := by
  have h1 : (sz ∘ swapPos i) i = sz (i + 1) := by simp [swapPos_apply]
  have h2 : (sz ∘ swapPos i) (i + 1) = sz i := by simp [swapPos_apply]
  cases b
  · rw [Bool.not_false, letterBraid_true, letterBraid_false, h1, h2,
      offset_comp_swapPos sz i i (by omega), inv_inv]
  · rw [Bool.not_true, letterBraid_false, letterBraid_true, h1, h2,
      offset_comp_swapPos sz i i (by omega)]

/-- A letter at an empty bundle is trivial. -/
theorem letterBraid_eq_one (N : ℕ) {sz : ℕ → ℕ} {l : ℕ × Bool}
    (h : sz l.1 = 0 ∨ sz (l.1 + 1) = 0) : letterBraid N sz l = 1 := by
  obtain ⟨i, b⟩ := l
  rcases h with h | h <;> cases b <;> simp only [letterBraid_true, letterBraid_false] <;>
    rw [show sz _ = 0 from h] <;> simp

/-- A letter depends on the sizes of its bundles and of the earlier ones only. -/
theorem letterBraid_congr (N : ℕ) {sz sz' : ℕ → ℕ} {l : ℕ × Bool}
    (h : ∀ p ≤ l.1 + 1, sz p = sz' p) : letterBraid N sz l = letterBraid N sz' l := by
  rw [letterBraid, letterBraid, h l.1 (by omega), h (l.1 + 1) le_rfl,
    offset_congr fun p hp => h p (by omega)]

/-- The braid of a word on `k` positions depends on the sizes below `k` only. -/
theorem wordBraid_congr (N : ℕ) {k : ℕ} : ∀ {w : List (ℕ × Bool)}, IsWordOn k w →
    ∀ {sz sz' : ℕ → ℕ}, (∀ p < k, sz p = sz' p) → wordBraid N w sz = wordBraid N w sz'
  | [], _, _, _, _ => rfl
  | l :: w, hw, sz, sz', h => by
    have := (isWordOn_cons.1 hw).1
    rw [wordBraid, wordBraid, letterBraid_congr N fun p hp => h p (by omega),
      wordBraid_congr N (isWordOn_cons.1 hw).2 fun p hp => ?_]
    refine h _ ?_
    rw [swapPos_apply]
    split_ifs <;> omega

/-- A crossing of the strands of one bundle passes through a positive letter. -/
private theorem σNat_mul_letterBraid_true {sz : ℕ → ℕ} {k i p j : ℕ} (hN : offset sz k ≤ N)
    (hi : i + 1 < k) (hp : p < k) (hj : j + 1 < sz p) :
    σNat N (offset sz p + j) * letterBraid N sz (i, true) =
      letterBraid N sz (i, true) * σNat N (offset (sz ∘ swapPos i) (swapPos i p) + j) := by
  rw [letterBraid_true]
  have hrel := σNat_rel N
  have hu := hrel.shifted (offset sz i)
  have hk := offset_add_le sz hi
  have hpk := offset_add_le sz hp
  rw [offset_succ] at hk
  rcases eq_or_ne p i with rfl | hpi
  · have h := hu.mul_blockProd' (m := sz (p + 1)) (n := sz p) hj (by omega)
    rw [shift_apply, shift_apply] at h
    rw [show swapPos p p = p + 1 by simp [swapPos_apply], offset_comp_swapPos_succ,
      Nat.add_assoc (offset sz p)]
    exact h
  rcases eq_or_ne p (i + 1) with rfl | hpi'
  · have h := hu.mul_blockProd (m := sz (i + 1)) (n := sz i) hj (by omega)
    rw [shift_apply, shift_apply] at h
    rw [show swapPos i (i + 1) = i by simp [swapPos_apply], offset_succ,
      offset_comp_swapPos sz i i (by omega), Nat.add_assoc (offset sz i)]
    exact h
  rw [show swapPos i p = p by simp [swapPos_apply, hpi, hpi'],
    offset_comp_swapPos sz i p hpi']
  refine Commute.eq (commute_blockProd_of_forall fun l hl => ?_)
  rw [shift_apply]
  rcases lt_or_gt_of_ne hpi with h | h
  · have h1 := offset_add_le sz h
    exact hrel.commute (by omega) (by omega) (Or.inl (by omega))
  · have h1 := offset_add_le sz (show i + 1 < p by omega)
    rw [offset_succ] at h1
    exact hrel.commute (by omega) (by omega) (Or.inr (by omega))

/-- A crossing of the strands of one bundle passes through a letter. -/
theorem σNat_mul_letterBraid {sz : ℕ → ℕ} {k p j : ℕ} {l : ℕ × Bool} (hN : offset sz k ≤ N)
    (hl : l.1 + 1 < k) (hp : p < k) (hj : j + 1 < sz p) :
    σNat N (offset sz p + j) * letterBraid N sz l =
      letterBraid N sz l * σNat N (offset (sz ∘ swapPos l.1) (swapPos l.1 p) + j) := by
  obtain ⟨i, b⟩ := l
  cases b
  · have h := σNat_mul_letterBraid_true (N := N) (sz := sz ∘ swapPos i) (k := k)
      (p := swapPos i p) (j := j) ((offset_comp_swapPos sz i k hl.ne').trans_le hN) hl
      (by rw [swapPos_apply]; split_ifs <;> omega) (by simpa using hj)
    rw [show (sz ∘ swapPos i) ∘ swapPos i = sz from funext fun x => by simp,
      swapPos_swapPos, show letterBraid N (sz ∘ swapPos i) (i, true) =
        (letterBraid N sz (i, false))⁻¹ from letterBraid_not N sz i false] at h
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc] at h
    exact (mul_inv_eq_iff_eq_mul.1 h).symm
  · exact σNat_mul_letterBraid_true hN hl hp hj

/-- **A crossing of the strands of one bundle slides through the braid of a word.** -/
theorem σNat_mul_wordBraid {k : ℕ} : ∀ {w : List (ℕ × Bool)}, IsWordOn k w →
    ∀ {sz : ℕ → ℕ}, offset sz k ≤ N → ∀ {q j : ℕ}, q < k → j + 1 < sizesAfter w sz q →
      σNat N (offset sz (wordPerm w q) + j) * wordBraid N w sz =
        wordBraid N w sz * σNat N (offset (sizesAfter w sz) q + j)
  | [], _, _, _, _, _, _, _ => by simp [wordBraid, sizesAfter, wordPerm]
  | l :: w, hw, sz, hN, q, j, hq, hj => by
    obtain ⟨hl, hw⟩ := isWordOn_cons.1 hw
    set r := wordPerm w q with hr
    have hr' : wordPerm (l :: w) q = swapPos l.1 r := rfl
    have hrk : r < k := wordPerm_lt hw hq
    have hj' : j + 1 < sz (swapPos l.1 r) := by
      rw [sizesAfter, sizesAfter_eq] at hj
      exact hj
    rw [hr', wordBraid, ← mul_assoc, σNat_mul_letterBraid hN hl
        (by rw [swapPos_apply]; split_ifs <;> omega) hj',
      swapPos_swapPos, mul_assoc, mul_assoc]
    congr 1
    exact σNat_mul_wordBraid hw ((offset_comp_swapPos sz l.1 k hl.ne').trans_le hN) hq hj

/-! ### The Hecke algebra -/

section Hecke

open LMOV.Congruence HeckeAlgebraB

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- If the crossings of `l` strands pass through a braid, every element on them does. -/
theorem crossHom_mul_slot {l o o' : ℕ} (g : BraidGroup N) (ho : o + l ≤ N) (ho' : o' + l ≤ N)
    (h : ∀ j, j + 1 < l → σNat N (o + j) * g = g * σNat N (o' + j)) (x : Hk s l) :
    (crossHom s N g : Hk s N) * slot _ _ N o' x = slot _ _ N o x * crossHom s N g := by
  rw [slot_of_le _ _ ho, slot_of_le _ _ ho']
  induction x using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    exact (Algebra.commutes r _).symm
  | gen i =>
    have hi := i.isLt
    rw [← slot_of_le _ _ ho, ← slot_of_le _ _ ho', slot_T _ _ ho, slot_T _ _ ho']
    have hσ : ∀ j : Fin (N - 1), (crossHom s N (σNat N j.val) : Hk s N) =
        ((s⁻¹ : Rˣ) : R) • T _ _ j := fun j => by
      rw [BraidGroup.σNat_val, crossHom, BraidGroup.lift_σ]
      rfl
    have h' := congrArg (fun y => ((s : R) • (crossHom s N y : Hk s N))) (h i.val (by omega))
    simp only [map_mul, Units.val_mul,
      hσ ⟨o + i.val, by omega⟩, hσ ⟨o' + i.val, by omega⟩, smul_mul_assoc, mul_smul_comm,
      smul_smul, Units.mul_inv, one_smul] at h'
    exact h'.symm
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | mul x y hx hy =>
    simp only [map_mul]
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

/-- **An element on one bundle slides through the braid of a word.** -/
theorem crossHom_wordBraid_mul_slot {k : ℕ} {w : List (ℕ × Bool)} (hw : IsWordOn k w)
    {sz : ℕ → ℕ} (hN : offset sz k ≤ N) {q : ℕ} (hq : q < k) {l : ℕ}
    (hl : sizesAfter w sz q = l) (x : Hk s l) :
    (crossHom s N (wordBraid N w sz) : Hk s N) * slot _ _ N (offset (sizesAfter w sz) q) x =
      slot _ _ N (offset sz (wordPerm w q)) x * crossHom s N (wordBraid N w sz) := by
  have h1 := offset_add_le (sizesAfter w sz) hq
  have h2 := offset_add_le sz (wordPerm_lt hw hq)
  have h3 : sz (wordPerm w q) = l := by rw [← hl, sizesAfter_eq w sz]; rfl
  rw [offset_sizesAfter hw] at h1
  refine crossHom_mul_slot s _ (by omega) (by omega) (fun j hj => ?_) x
  exact σNat_mul_wordBraid hw hN hq (by omega)

end Hecke

/-! ### The moves of words -/

/-- The opposite word. -/
def invLetters (w : List (ℕ × Bool)) : List (ℕ × Bool) := (w.map fun l => (l.1, !l.2)).reverse

/-- The opposite word lives on the same positions. -/
theorem IsWordOn.invLetters {k : ℕ} {w : List (ℕ × Bool)} (h : IsWordOn k w) :
    IsWordOn k (Cable.invLetters w) := fun l hl => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hl)
  exact h x hx

/-- The opposite word of a longer word. -/
theorem invLetters_cons (l : ℕ × Bool) (w : List (ℕ × Bool)) :
    invLetters (l :: w) = invLetters w ++ [(l.1, !l.2)] := by
  simp [invLetters]

/-- The opposite word brings the positions back. -/
theorem sizesAfter_invLetters {α : Type*} : ∀ (w : List (ℕ × Bool)) (f : ℕ → α),
    sizesAfter (invLetters w) (sizesAfter w f) = f
  | [], _ => rfl
  | l :: w, f => by
    rw [invLetters_cons, sizesAfter_append]
    simp only [sizesAfter]
    rw [sizesAfter_invLetters w (f ∘ swapPos l.1)]
    exact funext fun p => congrArg f (swapPos_swapPos _ _)

/-- **The opposite word gives the inverse braid.** -/
theorem wordBraid_invLetters (N : ℕ) : ∀ (w : List (ℕ × Bool)) (sz : ℕ → ℕ),
    wordBraid N (invLetters w) (sizesAfter w sz) = (wordBraid N w sz)⁻¹
  | [], _ => by simp [invLetters, wordBraid]
  | l :: w, sz => by
    rw [invLetters_cons, wordBraid_append, sizesAfter, wordBraid_invLetters N w (sz ∘ swapPos l.1),
      sizesAfter_invLetters, wordBraid, wordBraid, wordBraid, mul_one,
      letterBraid_not N sz l.1 l.2, mul_inv_rev]

/-- Letters without common bundles commute. -/
theorem letterBraid_mul_comm_of_le {sz : ℕ → ℕ} {k : ℕ} {l l' : ℕ × Bool}
    (hN : offset sz k ≤ N) (h : l.1 + 2 ≤ l'.1) (hl : l'.1 + 1 < k) :
    letterBraid N sz l * letterBraid N (sz ∘ swapPos l.1) l' =
      letterBraid N sz l' * letterBraid N (sz ∘ swapPos l'.1) l := by
  obtain ⟨i, b⟩ := l
  obtain ⟨j, c⟩ := l'
  have hj : letterBraid N (sz ∘ swapPos i) (j, c) = letterBraid N sz (j, c) := by
    simp only [letterBraid, offset_comp_swapPos sz i j (by omega), Function.comp_apply,
      swapPos_apply i j, swapPos_apply i (j + 1)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [hj, letterBraid_congr N (sz := sz ∘ swapPos j) (sz' := sz) (l := (i, b)) fun p hp => by
    rw [Function.comp_apply, swapPos_apply, if_neg (by omega), if_neg (by omega)]]
  have h1 := offset_mono sz h
  have h2 : offset sz (i + 2) = offset sz i + sz i + sz (i + 1) := by
    rw [← offset_succ, ← offset_succ]
  have h3 := offset_add_le sz hl
  rw [offset_succ] at h3
  dsimp only at h hl h1 h3
  have hc := fun a c a' c' => (σNat_rel N).commute_blockProd_shift (o := offset sz i)
    (o' := offset sz j) (a := a) (b := c) (a' := a') (b' := c')
  replace hc := fun a c a' c' (he : a + c = sz i + sz (i + 1))
      (he' : a' + c' = sz j + sz (j + 1)) => hc a c a' c' (by omega) (by omega)
  cases b <;> cases c <;> simp only [letterBraid_true, letterBraid_false]
  · exact (hc _ _ _ _ rfl rfl).inv_inv.eq
  · exact (hc _ _ _ _ rfl (Nat.add_comm _ _)).inv_left.eq
  · exact (hc _ _ _ _ (Nat.add_comm _ _) rfl).inv_right.eq
  · exact (hc _ _ _ _ (Nat.add_comm _ _) (Nat.add_comm _ _)).eq

/-- The braid relation of letters. -/
theorem wordBraid_braid {sz : ℕ → ℕ} {k i : ℕ} (hN : offset sz k ≤ N) (hi : i + 2 < k)
    (b : Bool) :
    wordBraid N [(i, b), (i + 1, b), (i, b)] sz =
      wordBraid N [(i + 1, b), (i, b), (i + 1, b)] sz := by
  simp only [wordBraid, mul_one]
  have hk := offset_add_le sz (show i + 1 + 1 < k from hi)
  rw [offset_succ, offset_succ] at hk
  have ho : ∀ (a c : ℕ) (f : ℕ → ℕ), shift a (shift c f) = shift (c + a) f := fun a c f =>
    funext fun x => congrArg f (Nat.add_assoc c a x).symm
  have key := fun a c d (h : a + c + d ≤ N - offset sz i) =>
    ((σNat_rel N).shifted (offset sz i)).blockProd_braid (a := a) (b := c) (c := d)
      (show a + c + d ≤ N - 1 - offset sz i + 1 by omega)
  simp only [letterBraid, offset_comp_swapPos _ i i (by omega),
    offset_comp_swapPos _ (i + 1) i (by omega), offset_succ, Function.comp_apply]
  simp only [swapPos_apply, if_true, if_false,
    show i + 1 + 1 ≠ i by omega, show i + 1 + 1 ≠ i + 1 by omega, show i ≠ i + 1 by omega,
    show i ≠ i + 1 + 1 by omega, show i + 1 ≠ i by omega, show i + 1 ≠ i + 1 + 1 by omega]
  cases b
  · have h := key (sz (i + 1 + 1)) (sz (i + 1)) (sz i) (by omega)
    simp only [shift_shift] at h
    simp only [cond_false, ← mul_inv_rev, inv_inj]
    exact h
  · have h := key (sz i) (sz (i + 1)) (sz (i + 1 + 1)) (by omega)
    simp only [shift_shift] at h
    simp only [cond_true, ← mul_assoc]
    exact h

/-- A letter and its inverse cancel. -/
theorem wordBraid_cancel (N : ℕ) (sz : ℕ → ℕ) (i : ℕ) (b : Bool) (v : List (ℕ × Bool)) :
    wordBraid N ((i, b) :: (i, !b) :: v) sz = wordBraid N v sz := by
  rw [wordBraid, wordBraid, letterBraid_not, mul_inv_cancel_left,
    show (sz ∘ swapPos i) ∘ swapPos i = sz from funext fun x => by simp]

/-- A move of words keeps the positions. -/
theorem WordMove.isWordOn {k : ℕ} {u v : List (ℕ × Bool)} (h : WordMove k u v)
    (hu : IsWordOn k u) : IsWordOn k v := by
  cases h <;> simp only [isWordOn_append, isWordOn_cons] at hu ⊢ <;> tauto

/-- A move of words keeps the sizes below. -/
theorem WordMove.sizesAfter_eq {α : Type*} {k : ℕ} {u v : List (ℕ × Bool)} (h : WordMove k u v)
    (f : ℕ → α) : sizesAfter u f = sizesAfter v f := by
  cases h with
  | comm u v l l' h =>
    simp only [sizesAfter_append, sizesAfter]
    exact congrArg (sizesAfter v)
      (funext fun p => congrArg (sizesAfter u f) (swapPos_comm h p))
  | braid u v i b =>
    simp only [sizesAfter_append, sizesAfter]
    exact congrArg (sizesAfter v)
      (funext fun p => congrArg (sizesAfter u f) (swapPos_braid i p))
  | braid_symm u v i b =>
    simp only [sizesAfter_append, sizesAfter]
    exact congrArg (sizesAfter v)
      (funext fun p => congrArg (sizesAfter u f) (swapPos_braid i p).symm)
  | cancel u v i b =>
    simp only [sizesAfter_append, sizesAfter]
    congr 1
    exact funext fun p => congrArg (sizesAfter u f) (swapPos_swapPos i p)

/-- **A move of words keeps the braid.** -/
theorem WordMove.wordBraid_eq {k : ℕ} {u v : List (ℕ × Bool)} (h : WordMove k u v)
    (hu : IsWordOn k u) {sz : ℕ → ℕ} (hN : offset sz k ≤ N) :
    wordBraid N u sz = wordBraid N v sz := by
  cases h with
  | comm a b l l' h =>
    simp only [isWordOn_append, isWordOn_cons] at hu
    rw [wordBraid_append, wordBraid_append]
    congr 1
    have hN' : offset (sizesAfter a sz) k ≤ N := (offset_sizesAfter hu.1 sz).trans_le hN
    generalize sizesAfter a sz = f at hN' ⊢
    simp only [wordBraid, ← mul_assoc]
    congr 1
    · rcases h with h | h
      · exact letterBraid_mul_comm_of_le hN' h hu.2.2.1
      · exact (letterBraid_mul_comm_of_le hN' h hu.2.1).symm
    · exact congrArg (wordBraid N b) (funext fun p => congrArg f (swapPos_comm h p))
  | braid a v i b | braid_symm a v i b =>
    simp only [isWordOn_append, isWordOn_cons] at hu
    rw [wordBraid_append, wordBraid_append]
    congr 1
    have hN' : offset (sizesAfter a sz) k ≤ N := (offset_sizesAfter hu.1 sz).trans_le hN
    generalize sizesAfter a sz = f at hN' ⊢
    have h := wordBraid_braid (N := N) (b := b) (i := i) hN' (by omega)
    simp only [wordBraid, mul_one, ← mul_assoc] at h ⊢
    rw [h]
    congr 1
    first
      | exact congrArg (wordBraid N v) (funext fun p => congrArg f (swapPos_braid i p))
      | exact congrArg (wordBraid N v) (funext fun p => congrArg f (swapPos_braid i p).symm)
  | cancel a b i c => rw [wordBraid_append, wordBraid_append, wordBraid_cancel]

/-! ### Cables of strands -/

open QuantumInvariant in
/-- **The cable of a word on strands is the braid of the word on the bundles in the slots.** -/
theorem cableBraid_eq_wordBraid {n : ℕ} (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N) :
    ∀ (w : List (Fin (n - 1) × Bool)) (e : Fin n ≃ Fin n) (sz : ℕ → ℕ),
      (∀ p : Fin n, sz p = s (e.symm p)) →
      cableBraid s hN w e = wordBraid N (w.map fun l => (l.1.val, l.2)) sz
  | [], _, _, _ => rfl
  | l :: w, e, sz, hsz => by
    obtain ⟨i, b⟩ := l
    have hswap : ∀ p : Fin n, ((slotSwap i p : Fin n) : ℕ) = swapPos i p := fun p => by
      simp only [slotSwap, Equiv.swap_apply_def, swapPos_apply, Fin.ext_iff]
      split_ifs <;> simp_all
    have hnext : ∀ p : Fin n, (sz ∘ swapPos i.val) p = s ((e.trans (slotSwap i)).symm p) :=
      fun p => by
        rw [Function.comp_apply, ← hswap, hsz]
        simp [slotSwap]
    have hoff : ∀ (κ : Fin n → ℕ) (f : ℕ → ℕ), (∀ p : Fin n, f p = κ p) → ∀ j, j ≤ n →
        bundleOffset id κ j = offset f j := by
      intro κ f hf j hj
      rw [bundleOffset, offset, ← Finset.sum_filter]
      exact Finset.sum_bij (fun p _ => p.val)
        (fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2)
        (fun p _ q _ h => Fin.ext h)
        (fun q hq => ⟨⟨q, (Finset.mem_range.1 hq).trans_le hj⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hq⟩, rfl⟩)
        fun p _ => (hf p).symm
    have hi := i.isLt
    rw [cableBraid, List.map_cons, wordBraid,
      cableBraid_eq_wordBraid s hN w (e.trans (slotSwap i)) (sz ∘ swapPos i.val) hnext]
    congr 1
    have e1 : ∀ (κ : Fin n → ℕ) (f : ℕ → ℕ), (∀ p : Fin n, f p = κ p) →
        bundleBraid id κ N i = letterBraid N f (i.val, true) := fun κ f hf => by
      rw [bundleBraid, letterBraid_true, hoff κ f hf i.val (by omega)]
      congr 1 <;> exact (hf _).symm
    cases b
    · refine (cableStep_false id s hN e i).trans ?_
      rw [e1 _ (sz ∘ swapPos i.val) fun p => by rw [hnext]; simp [slotSwap],
        show letterBraid N (sz ∘ swapPos i.val) (i.val, true) =
          (letterBraid N sz (i.val, false))⁻¹ from letterBraid_not N sz i.val false, inv_inv]
    · exact (cableStep_true id s hN e i).trans (e1 _ sz fun p => hsz p)

end LMOV.Cable
