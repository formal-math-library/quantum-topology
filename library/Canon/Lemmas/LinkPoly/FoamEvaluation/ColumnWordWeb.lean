/-
From the relations of brick webs to all closed column words.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebWindow
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsHeight

/-!
# Brick webs of column words

A property of heights that survives lifts, slides, digon merges and switches, and holds of the
height zero, holds of the residues modulo `N` of every closed column word of non-zero changes.
Changes of different columns in opposite directions trade places by two slides, so a change that
does nothing moves to the end of its word, where it is invisible.

* `GlFoam.ColumnWord.brickState`: the state that a brick sees.
* `GlFoam.ColumnWord.BrickMoves`: the rules that a property has to obey.
* `GlFoam.ColumnWord.BrickMoves.of_isClosedWord`: the property of all closed words.
-/

namespace GlFoam.ColumnWord

open Brick

variable {N : ℕ} {h : ℤ → ℤ} {u v w : List (ℤ × ℤ)}

/-- The height of the column of a brick after the changes below the brick. -/
def brickState (h : ℤ → ℤ) (w : List (ℤ × ℤ)) (p : ℤ × ℤ) : ℤ :=
  endState h (w.take (slot p)) p.1

/-- All states of a word are states. -/
theorem IsWord.isState_take (hw : IsWord N h w) (hh : IsState N h) (k : ℕ) :
    IsState N (endState h (w.take k)) := by
  rw [← List.take_append_drop k w, isWord_append] at hw
  exact hw.1.isState_endState hh

/-- Successive states differ in one column at most. -/
theorem exists_endState_take_succ (h : ℤ → ℤ) (w : List (ℤ × ℤ)) (k : ℕ) :
    ∃ c, ∀ x, x ≠ c → endState h (w.take (k + 1)) x = endState h (w.take k) x := by
  by_cases hk : k < w.length
  · refine ⟨(w[k]).1, fun x hx => ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, endState_append]
    simp [endState, step, hx]
  · refine ⟨0, fun x _ => ?_⟩
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- What the bricks see of a word through states changes by at most `N` across each segment. -/
theorem natAbs_brickState_sub_le (hh : IsState N h) (hw : IsWord N h w) (s : Segment) :
    (brickState h w (leftBrick s) - brickState h w (rightBrick s)).natAbs ≤ N := by
  have key : ∀ k, ∀ x : ℤ,
      (endState h (w.take k) (x - 1) - endState h (w.take k) x).natAbs ≤ N ∧
      (endState h (w.take k) (x - 1) - endState h (w.take (k + 1)) x).natAbs ≤ N ∧
      (endState h (w.take (k + 1)) (x - 1) - endState h (w.take k) x).natAbs ≤ N ∧
      (endState h (w.take (k + 1)) x - endState h (w.take k) x).natAbs ≤ N := fun k x => by
    obtain ⟨c, hc⟩ := exists_endState_take_succ h w k
    have a₁ := hw.isState_take hh k (x - 1)
    have b₁ := hw.isState_take hh (k + 1) (x - 1)
    have a₂ := hw.isState_take hh k x
    have b₂ := hw.isState_take hh (k + 1) x
    rw [sub_add_cancel] at a₁ b₁
    by_cases hx : x = c
    · have := hc (x - 1) (by omega)
      have := hc (x + 1) (by omega)
      omega
    · have := hc x hx
      omega
  obtain ⟨⟨i, j⟩, k⟩ := s
  obtain ⟨a, ha⟩ : ∃ a, slot (i, j) = a := ⟨_, rfl⟩
  have hlow : slot (i, j - 1) + 1 = a ∨ slot (i, j - 1) = a := by simp only [slot] at ha ⊢; omega
  have hl : slot (i - 1, j) + 1 = a ∨ slot (i - 1, j) = a := by simp only [slot] at ha ⊢; omega
  have hl' : slot (i - 1, j + 1) = a + 1 ∨ slot (i - 1, j + 1) = a := by
    simp only [slot] at ha ⊢; omega
  fin_cases k <;> simp [brickState, leftBrick, rightBrick, ha]
  · rcases hlow with e | e
    · have := key (slot (i, j - 1)) i
      rw [e] at this
      omega
    · rw [e]; simp
  · rcases hl with e | e
    · have := key (slot (i - 1, j)) i
      rw [e] at this
      omega
    · rw [e]
      exact (key a i).1
  · rcases hl' with e | e <;> rw [e]
    · exact (key a i).2.2.1
    · exact (key a i).1

/-- The state after the first changes of a word with two given changes in it. -/
theorem endState_take_pair (h : ℤ → ℤ) (u v : List (ℤ × ℤ)) (a b : ℤ × ℤ) (k : ℕ) :
    endState h ((u ++ a :: b :: v).take k) =
      if k ≤ u.length then endState h (u.take k)
      else if k = u.length + 1 then step (endState h u) a
      else endState (step (step (endState h u) a) b) (v.take (k - (u.length + 2))) := by
  rw [List.take_append, endState_append]
  split_ifs with h₁ h₂
  · simp [Nat.sub_eq_zero_of_le h₁, endState]
  · subst h₂
    simp [List.take_of_length_le, endState]
  · obtain ⟨t, rfl⟩ : ∃ t, k = u.length + (t + 2) := ⟨k - (u.length + 2), by omega⟩
    simp [List.take_of_length_le, endState_cons,
      show u.length + (t + 2) - (u.length + 2) = t by omega]

/-- The slots of the bricks of a window: the bricks of the column see three states in a row, the
two on each side two in a row. -/
theorem slot_window (n : ℕ) (c : ℤ) :
    ∃ j : ℤ, slot (c, j) = n ∧ slot (c, j + 1) = n + 1 ∧ slot (c, j + 2) = n + 2 ∧
      (∀ q : ℤ × ℤ, q.1 = c → slot q = n + 1 → q = (c, j + 1)) ∧
      ∃ e, (e = n ∨ e = n + 1) ∧ slot (c - 1, j + 1) = e ∧ slot (c - 1, j + 2) = e + 1 ∧
        slot (c + 1, j) = e ∧ slot (c + 1, j + 1) = e + 1 := by
  refine ⟨(n : ℤ) - (c + 1) / 2, ?_, ?_, ?_, ?_, slot (c - 1, (n : ℤ) - (c + 1) / 2 + 1), ?_, rfl,
    ?_, ?_, ?_⟩
  all_goals simp only [slot]
  case refine_4 =>
    rintro ⟨q₁, q₂⟩ rfl hq
    simp only [Prod.mk.injEq, true_and] at hq ⊢
    omega
  all_goals omega

/-- The rules that a property of heights obeys when it is invariant under lifts and slides and
passes through digon merges and switches. -/
structure BrickMoves (N : ℕ) (Q : (ℤ × ℤ →₀ ℤ) → Prop) : Prop where
  /-- The empty web has the property. -/
  zero : Q 0
  /-- Lifting a low brick by `N` keeps the property. -/
  lift : ∀ H p, IsBounded N H → IsLow H p → (Q H ↔ Q (H + Finsupp.single p (N : ℤ)))
  /-- A slide keeps the property. -/
  slide : ∀ H i j, IsBounded N H → CanSlide H i j → (Q H ↔ Q (slid H i j))
  /-- The property passes from a digon to its merge. -/
  merge : ∀ H i j δ m, IsBounded N H → CanMerge H i j δ m → Q H → Q (merged H i j)
  /-- The property passes to the raised square of a switch from the height and, where that one is
  a square of upward strands, from the lowered square. -/
  switch : ∀ H p, IsBounded N H → IsSwitchWindow N H p →
    (H (lowerRight p) < H p → H (lowerLeft p) - H p < N → Q (H + Finsupp.single p (-1))) →
      Q H → Q (H + Finsupp.single p 1)

/-- The residue at a brick of a closed word. -/
theorem wordHeight_mod_apply (hdiv : ∀ k, (N : ℤ) ∣ h k) (hw : endState h w = h) (q : ℤ × ℤ) :
    wordHeight (· % (N : ℤ)) h w q = brickState h w q % N :=
  wordHeight_apply (f := (· % (N : ℤ))) (fun k => Int.emod_eq_zero_of_dvd (hdiv k)) hw q

/-- The residues of a closed word are a bounded height. -/
theorem isBounded_wordHeight (hN : 0 < N) (hdiv : ∀ k, (N : ℤ) ∣ h k)
    (hw : endState h w = h) : IsBounded N (wordHeight (· % (N : ℤ)) h w) := fun s => by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  rw [jump, wordHeight_mod_apply hdiv hw, wordHeight_mod_apply hdiv hw, brickState, brickState]
  have := Int.emod_nonneg (endState h (w.take (slot (leftBrick s))) (leftBrick s).1) hN'.ne'
  have := Int.emod_nonneg (endState h (w.take (slot (rightBrick s))) (rightBrick s).1) hN'.ne'
  have := Int.emod_lt_of_pos (endState h (w.take (slot (leftBrick s))) (leftBrick s).1) hN'
  have := Int.emod_lt_of_pos (endState h (w.take (slot (rightBrick s))) (rightBrick s).1) hN'
  omega

namespace BrickMoves

variable {Q : (ℤ × ℤ →₀ ℤ) → Prop}

/-- A bounded height that is congruent to what the bricks see stands for the word. -/
theorem congr_word (hQ : BrickMoves N Q) (hN : 0 < N) (hdiv : ∀ k, (N : ℤ) ∣ h k)
    (hw : endState h w = h) {H : ℤ × ℤ →₀ ℤ} (hb : IsBounded N H)
    (hd : ∀ q, (N : ℤ) ∣ H q - brickState h w q) :
    Q (wordHeight (· % (N : ℤ)) h w) ↔ Q H :=
  iff_of_modEq Q hQ.lift (isBounded_wordHeight hN hdiv hw) hb fun q => by
    rw [wordHeight_mod_apply hdiv hw]
    have := dvd_add (hd q) (Int.dvd_self_sub_emod (x := brickState h w q) (m := N))
    rwa [sub_add_sub_cancel] at this

/-- A closed word has representatives with its true values on any finite set of bricks. -/
theorem exists_representative (hQ : BrickMoves N Q) (hN : 0 < N) (hh : IsState N h)
    (hdiv : ∀ k, (N : ℤ) ∣ h k) (hw : IsClosedWord N h w) (S : Finset (ℤ × ℤ)) :
    ∃ H, IsBounded N H ∧ (∀ q, (N : ℤ) ∣ H q - brickState h w q) ∧
      (∀ q ∈ S, H q = brickState h w q) ∧ (Q (wordHeight (· % (N : ℤ)) h w) ↔ Q H) := by
  obtain ⟨H, hb, hd, hS⟩ := exists_isBounded_eq_on hN (natAbs_brickState_sub_le hh hw.1)
    (wordHeight (· % (N : ℤ)) h w)
    (wordHeight_mod_apply hdiv hw.2) S
  exact ⟨H, hb, hd, hS, hQ.congr_word hN hdiv hw.2 hb hd⟩

/-- The first of two changes of different columns in opposite directions slides up to the second,
and both are then at one place. -/
theorem exists_both (hQ : BrickMoves N Q) (hN : 0 < N) (hh : IsState N h)
    (hdiv : ∀ k, (N : ℤ) ∣ h k) {c d m m' : ℤ} (hcd : c ≠ d) (hmm : m * m' ≤ 0)
    (hw : IsClosedWord N h (u ++ (c, m) :: (d, m') :: v))
    (hB : IsState N (step (endState h u) (d, m'))) :
    ∃ X, IsBounded N X ∧
      (Q (wordHeight (· % (N : ℤ)) h (u ++ (c, m) :: (d, m') :: v)) ↔ Q X) ∧
      ∀ q, (N : ℤ) ∣ X q - if slot q = u.length + 1 then endState h u q.1
        else brickState h (u ++ (c, m) :: (d, m') :: v) q := by
  obtain ⟨j, hj₀, hj₁, hj₂, hmid, e, he, hl₁, hl₂, hr₁, hr₂⟩ := slot_window u.length c
  obtain ⟨H, hb, hd, hS, hQH⟩ := hQ.exists_representative hN hh hdiv hw
    {(c, j), (c, j + 1), (c, j + 2), (c - 1, j + 1), (c - 1, j + 2), (c + 1, j), (c + 1, j + 1)}
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hS
  obtain ⟨hw, -⟩ := hw
  rw [isWord_append] at hw
  obtain ⟨hu, hA, hC, -⟩ := hw
  have hs := hu.isState_endState hh
  have key : ∀ q : ℤ × ℤ, brickState h (u ++ (c, m) :: (d, m') :: v) q = _ :=
    fun q => congrFun (endState_take_pair h u v (c, m) (d, m') (slot q)) q.1
  have hn₁ : u.take u.length = u := List.take_length
  have hn₂ : ∀ g, endState g (v.take 0) = g := fun _ => rfl
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hS
  simp only [key, hj₀, hj₁, hj₂, le_refl, if_true, if_false, hn₁, hn₂, Nat.sub_self,
    show ¬ u.length + 1 ≤ u.length by omega, show ¬ u.length + 2 ≤ u.length by omega,
    show ¬ u.length + 2 = u.length + 1 by omega] at h₀ h₁ h₂
  have side : CanSlide H c j := by
    have s₁ := hs (c - 1)
    have s₂ := hs c
    have a₁ := hA (c - 1)
    have a₂ := hA c
    have b₁ := hB (c - 1)
    have b₂ := hB c
    have c₁ := hC (c - 1)
    have c₂ := hC c
    simp only [sub_add_cancel, step, Pi.add_apply, Pi.single_apply, if_true, hcd,
      if_false] at s₁ s₂ a₁ a₂ b₁ b₂ c₁ c₂ h₀ h₁ h₂
    simp only [key, hl₁, hl₂, hr₁, hr₂] at h₃ h₄ h₅ h₆
    have hM : H (c, j + 1) - H (c, j) = m := by linarith
    refine ⟨by linarith, ?_, ?_⟩ <;> rcases he with rfl | rfl <;>
      simp only [le_refl, if_true, if_false, hn₁, hn₂, Nat.sub_self,
        show ¬ u.length + 1 ≤ u.length by omega, show ¬ u.length + 1 + 1 ≤ u.length by omega,
        show ¬ u.length + 1 + 1 = u.length + 1 by omega, show c - 1 ≠ c by omega,
        show c + 1 ≠ c by omega, step, Pi.add_apply, Pi.single_apply, add_zero] at h₃ h₄ h₅ h₆ ⊢
    · exact Or.inl (by linarith)
    · refine Or.inr ⟨?_, ?_⟩
      · split_ifs at * <;> omega
      · rw [hM, h₄, h₃]
        split_ifs <;> simp [hmm]
    · exact Or.inl (by linarith)
    · refine Or.inr ⟨?_, ?_⟩
      · split_ifs at * <;> omega
      · rw [hM, h₆, h₅]
        split_ifs <;> simp [hmm]
  refine ⟨slid H c j, side.isBounded_slid hb, hQH.trans (hQ.slide H c j hb side), fun q => ?_⟩
  rw [slid, copyValue_apply]
  split_ifs with hq hq' hq'
  · simp [hq, h₀]
  · exact absurd (hq ▸ hj₁) hq'
  · have := hd q
    rwa [key, if_neg (by omega), if_pos hq', step, Pi.add_apply,
      Pi.single_eq_of_ne (fun e => hq (hmid q e hq')), add_zero] at this
  · exact hd q

/-- Changes of different columns in opposite directions may trade places. -/
theorem swap (hQ : BrickMoves N Q) (hN : 0 < N) (hh : IsState N h) (hdiv : ∀ k, (N : ℤ) ∣ h k)
    {c d m m' : ℤ} (hcd : c ≠ d) (hmm : m * m' ≤ 0)
    (hw : IsClosedWord N h (u ++ (c, m) :: (d, m') :: v))
    (hw' : IsClosedWord N h (u ++ (d, m') :: (c, m) :: v)) :
    Q (wordHeight (· % (N : ℤ)) h (u ++ (c, m) :: (d, m') :: v)) ↔
      Q (wordHeight (· % (N : ℤ)) h (u ++ (d, m') :: (c, m) :: v)) := by
  obtain ⟨X, hX, hQX, hXd⟩ :=
    hQ.exists_both hN hh hdiv hcd hmm hw (isWord_append.1 hw'.1).2.1
  obtain ⟨Y, hY, hQY, hYd⟩ :=
    hQ.exists_both hN hh hdiv hcd.symm (mul_comm m m' ▸ hmm) hw' (isWord_append.1 hw.1).2.1
  refine hQX.trans ((iff_of_modEq Q hQ.lift hX hY fun q => ?_).trans hQY.symm)
  have heq : ∀ q, slot q ≠ u.length + 1 →
      brickState h (u ++ (c, m) :: (d, m') :: v) q =
        brickState h (u ++ (d, m') :: (c, m) :: v) q := fun q hq => by
    simp only [brickState, endState_take_pair, if_neg hq, step_comm (c, m) (d, m')]
  have h₁ := hXd q
  have h₂ := hYd q
  by_cases hq : slot q = u.length + 1
  · rw [if_pos hq] at h₁ h₂
    simpa using dvd_sub h₂ h₁
  · rw [if_neg hq, heq q hq] at h₁
    rw [if_neg hq] at h₂
    simpa using dvd_sub h₂ h₁

end BrickMoves

/-- A change that does nothing may be inserted into a closed word. -/
theorem IsClosedWord.insert_zero (hh : IsState N h) (hw : IsClosedWord N h (u ++ v)) (c : ℤ) :
    IsClosedWord N h (u ++ (c, 0) :: v) := by
  obtain ⟨hw, hend⟩ := hw
  rw [isWord_append] at hw
  refine ⟨isWord_append.2 ⟨hw.1, ?_⟩, ?_⟩
  · show IsState N _ ∧ IsWord N _ v
    rw [step_zero]
    exact ⟨hw.1.isState_endState hh, hw.2⟩
  · rwa [endState_append, endState_cons, step_zero, ← endState_append]

/-- Where a change that does nothing is in a word, its column does not matter. -/
theorem endState_take_zero (h : ℤ → ℤ) (u v : List (ℤ × ℤ)) (c c' : ℤ) (k : ℕ) :
    endState h ((u ++ (c, 0) :: v).take k) = endState h ((u ++ (c', 0) :: v).take k) := by
  rw [List.take_append, List.take_append, endState_append, endState_append]
  rcases k - u.length with _ | t
  · rfl
  · simp [List.take_succ_cons, endState_cons, step_zero]

/-- Two residue heights agree when the states of the closed words agree. -/
theorem wordHeight_congr {f : ℤ → ℤ} (hf : ∀ k, f (h k) = 0) {w' : List (ℤ × ℤ)}
    (hw : endState h w = h) (hw' : endState h w' = h)
    (he : ∀ k, endState h (w.take k) = endState h (w'.take k)) :
    wordHeight f h w = wordHeight f h w' :=
  Finsupp.ext fun p => by rw [wordHeight_apply hf hw, wordHeight_apply hf hw', he]

namespace BrickMoves

variable {Q : (ℤ × ℤ →₀ ℤ) → Prop}

/-- A change that does nothing may be left out. -/
theorem erase_zero (hQ : BrickMoves N Q) (hN : 0 < N) (hh : IsState N h)
    (hdiv : ∀ k, (N : ℤ) ∣ h k) (hw : IsClosedWord N h (u ++ v)) (c : ℤ) :
    Q (wordHeight (· % (N : ℤ)) h (u ++ (c, 0) :: v)) ↔
      Q (wordHeight (· % (N : ℤ)) h (u ++ v)) := by
  have hf : ∀ k, h k % (N : ℤ) = 0 := fun k => Int.emod_eq_zero_of_dvd (hdiv k)
  induction v generalizing u c with
  | nil =>
    rw [List.append_nil] at hw ⊢
    refine iff_of_eq (congrArg Q (wordHeight_congr hf ?_ hw.2 fun k => ?_))
    · rw [endState_append, hw.2]
      exact step_zero c
    · rw [List.take_append]
      rcases Nat.eq_zero_or_pos (k - u.length) with hk | hk
      · simp [hk]
      · rw [List.take_of_length_le (by simp; omega : [(c, (0 : ℤ))].length ≤ _), endState_append,
          List.take_of_length_le (by omega)]
        exact step_zero c
  | cons op v ih =>
    obtain ⟨d, m⟩ := op
    have h₁ := hw.insert_zero hh c
    have h₂ := hw.insert_zero hh (d + 1)
    rw [wordHeight_congr hf h₁.2 h₂.2 (endState_take_zero h u _ c (d + 1))]
    have hw' : IsClosedWord N h ((u ++ [(d, m)]) ++ v) := by simpa using hw
    have h₃ : IsClosedWord N h (u ++ (d, m) :: (d + 1, 0) :: v) := by
      simpa using hw'.insert_zero hh (d + 1)
    rw [hQ.swap hN hh hdiv (by omega) (by simp) h₂ h₃]
    simpa using ih hw' (d + 1)

/-- Two changes in one direction merge. -/
theorem merge_word (hQ : BrickMoves N Q) (hN : 0 < N) (hh : IsState N h)
    (hdiv : ∀ k, (N : ℤ) ∣ h k) {c m s : ℤ} (hms : 0 < m ∧ s = 1 ∨ m < 0 ∧ s = -1)
    (hw : IsClosedWord N h (u ++ (c, m + s) :: v))
    (hw₂ : IsClosedWord N h (u ++ (c, m) :: (c, s) :: v))
    (hP : Q (wordHeight (· % (N : ℤ)) h (u ++ (c, m) :: (c, s) :: v))) :
    Q (wordHeight (· % (N : ℤ)) h (u ++ (c, m + s) :: v)) := by
  have hw' : IsClosedWord N h ((u ++ [(c, m + s)]) ++ v) := by simpa using hw
  have hw₀ : IsClosedWord N h (u ++ (c, m + s) :: (c, 0) :: v) := by
    simpa using hw'.insert_zero hh c
  have herase : Q (wordHeight (· % (N : ℤ)) h (u ++ (c, m + s) :: (c, 0) :: v)) ↔
      Q (wordHeight (· % (N : ℤ)) h (u ++ (c, m + s) :: v)) := by
    simpa using hQ.erase_zero hN hh hdiv hw' c
  refine herase.1 ?_
  obtain ⟨j, hj₀, hj₁, hj₂, hmid, e, he, hl₁, hl₂, hr₁, hr₂⟩ := slot_window u.length c
  obtain ⟨H, hb, hd, hS, hQH⟩ := hQ.exists_representative hN hh hdiv hw₂
    {(c, j), (c, j + 1), (c, j + 2), (c - 1, j + 1), (c - 1, j + 2), (c + 1, j), (c + 1, j + 1)}
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hS
  obtain ⟨hwd, -⟩ := hw₂
  rw [isWord_append] at hwd
  obtain ⟨hu, hA, hC, -⟩ := hwd
  have hs := hu.isState_endState hh
  have key : ∀ q : ℤ × ℤ, brickState h (u ++ (c, m) :: (c, s) :: v) q = _ :=
    fun q => congrFun (endState_take_pair h u v (c, m) (c, s) (slot q)) q.1
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hS
  simp only [key, hj₀, hj₁, hj₂, hl₁, hl₂, hr₁, hr₂, List.take_length] at h₀ h₁ h₂ h₃ h₄ h₅ h₆
  have hside : CanMerge H c j s m.natAbs := by
    have s₁ := hs (c - 1)
    have s₂ := hs c
    have a₁ := hA (c - 1)
    have a₂ := hA c
    have c₁ := hC (c - 1)
    have c₂ := hC c
    simp only [sub_add_cancel] at s₁ a₁ c₁
    rcases he with rfl | rfl <;>
      simp [endState, step] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ s₁ s₂ a₁ a₂ c₁ c₂ <;>
      rcases hms with ⟨hm, rfl⟩ | ⟨hm, rfl⟩ <;>
      constructor <;> omega
  refine (hQ.congr_word hN hdiv hw₀.2 (hside.isBounded_merged hb) fun q => ?_).2
    (hQ.merge H c j s m.natAbs hb hside (hQH.1 hP))
  rw [merged, copyValue_apply]
  simp only [brickState, endState_take_pair, step_zero]
  by_cases hq : q = (c, j + 1)
  · subst hq
    simp [h₂, endState, step, hj₁, add_assoc]
  · have := hd q
    rw [key] at this
    rw [if_neg hq]
    split_ifs at this ⊢ with g₁ g₂
    · exact this
    · have hc : q.1 ≠ c := fun e => hq (hmid q e g₂)
      simpa [step, hc] using this
    · rwa [step_step_same] at this

/-- A raising followed by a lowering of one column is reduced to the opposite order and to
leaving both out. -/
theorem switch_word (hQ : BrickMoves N Q) (hN : 0 < N) (hh : IsState N h)
    (hdiv : ∀ k, (N : ℤ) ∣ h k) {c : ℤ}
    (hw : IsClosedWord N h (u ++ (c, 1) :: (c, -1) :: v))
    (hP : IsClosedWord N h (u ++ (c, -1) :: (c, 1) :: v) →
      Q (wordHeight (· % (N : ℤ)) h (u ++ (c, -1) :: (c, 1) :: v)))
    (h0 : Q (wordHeight (· % (N : ℤ)) h (u ++ v))) :
    Q (wordHeight (· % (N : ℤ)) h (u ++ (c, 1) :: (c, -1) :: v)) := by
  have hw₀ := hw.erase
  have hw₁ := hw₀.insert_zero hh c
  have hw₂ := hw₁.insert_zero hh c
  have h0' := (hQ.erase_zero hN hh hdiv hw₁ c).2 ((hQ.erase_zero hN hh hdiv hw₀ c).2 h0)
  obtain ⟨j, hj₀, hj₁, hj₂, hmid, e, he, hl₁, hl₂, hr₁, hr₂⟩ := slot_window u.length c
  obtain ⟨H, hb, hd, hS, hQH⟩ := hQ.exists_representative hN hh hdiv hw₂
    {(c, j), (c, j + 1), (c, j + 2), (c - 1, j + 1), (c - 1, j + 2), (c + 1, j), (c + 1, j + 1)}
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hS
  obtain ⟨hwd, hend⟩ := id hw
  rw [isWord_append] at hwd
  obtain ⟨hu, hA, -, hv⟩ := hwd
  rw [step_step_same, add_neg_cancel, step_zero] at hv
  have hs := hu.isState_endState hh
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hS
  simp only [brickState, endState_take_pair, step_zero, hj₀, hj₁, hj₂, hl₁, hl₂, hr₁, hr₂,
    List.take_length] at h₀ h₁ h₂ h₃ h₄ h₅ h₆
  have e₁ : lowerLeft (c, j + 1) = (c - 1, j + 1) := rfl
  have e₂ : upperLeft (c, j + 1) = (c - 1, j + 2) := by simp [upperLeft, add_assoc]
  have e₃ : lowerRight (c, j + 1) = (c + 1, j) := by simp [lowerRight]
  have e₄ : upperRight (c, j + 1) = (c + 1, j + 1) := rfl
  have e₅ : below (c, j + 1) = (c, j) := by simp [below]
  have e₆ : above (c, j + 1) = (c, j + 2) := by simp [above, add_assoc]
  have hwin : IsSwitchWindow N H (c, j + 1) := by
    have s₁ := hs (c - 1)
    have s₂ := hs c
    have a₁ := hA (c - 1)
    have a₂ := hA c
    simp only [sub_add_cancel] at s₁ a₁
    rcases he with rfl | rfl <;>
      simp [endState, step] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ s₁ s₂ a₁ a₂ <;>
      constructor <;> simp only [e₁, e₂, e₃, e₄, e₅, e₆] <;> omega
  have heq : ∀ m m' : ℤ, m + m' = 0 → ∀ q : ℤ × ℤ,
      (N : ℤ) ∣ (H + Finsupp.single (c, j + 1) m) q -
        brickState h (u ++ (c, m) :: (c, m') :: v) q := fun m m' hm q => by
    have := hd q
    simp only [brickState, endState_take_pair, step_zero] at this ⊢
    rw [Finsupp.add_apply]
    by_cases hq : q = (c, j + 1)
    · subst hq
      simp [hj₁, h₁, step]
    · rw [Finsupp.single_eq_of_ne hq, add_zero]
      split_ifs at this ⊢ with g₁ g₂
      · exact this
      · have hc : q.1 ≠ c := fun e => hq (hmid q e g₂)
        simpa [step, hc] using this
      · rwa [step_step_same, hm, step_zero]
  refine (hQ.congr_word hN hdiv hw.2 (hwin.isBounded_add_single hb (Or.inl rfl))
    (heq 1 (-1) rfl)).2 (hQ.switch H _ hb hwin (fun g₁ g₂ => ?_) (hQH.1 h0'))
  have hval : H (c, j + 1) = endState h u c ∧ H (c - 1, j + 1) = endState h u (c - 1) ∧
      H (c + 1, j) = endState h u (c + 1) := by
    rcases he with rfl | rfl <;>
      simp at h₁ h₃ h₅ <;>
      exact ⟨h₁, h₃, h₅⟩
  have hB : IsState N (step (endState h u) (c, -1)) := by
    intro k
    have := hs k
    rw [e₃, hval.1, hval.2.2] at g₁
    rw [e₁, hval.1, hval.2.1] at g₂
    simp only [step, Pi.add_apply, Pi.single_apply]
    by_cases hk : k = c
    · subst hk
      rw [if_pos rfl, if_neg (by omega)]
      omega
    · by_cases hk' : k + 1 = c
      · obtain rfl : k = c - 1 := by omega
        rw [if_neg hk, if_pos hk']
        rw [sub_add_cancel] at this ⊢
        omega
      · rw [if_neg hk, if_neg hk']
        omega
  have hwm : IsClosedWord N h (u ++ (c, -1) :: (c, 1) :: v) := by
    refine ⟨isWord_append.2 ⟨hu, hB, ?_, ?_⟩, ?_⟩
    · rw [step_step_same, neg_add_cancel, step_zero]; exact hs
    · rw [step_step_same, neg_add_cancel, step_zero]; exact hv
    · rw [endState_append, endState_cons, endState_cons, step_step_same] at hend ⊢
      exact hend
  exact (hQ.congr_word hN hdiv hwm.2
    (hwin.isBounded_add_single hb (Or.inr ⟨rfl, g₁, g₂⟩)) (heq (-1) 1 rfl)).1 (hP hwm)

/-- A property that obeys the rules of brick moves holds of the residues of every closed word of
non-zero changes, from a state of multiples of `N` at which no column can be lowered. -/
theorem of_isClosedWord (hQ : BrickMoves N Q) (hh : IsState N h) (hdiv : ∀ k, (N : ℤ) ∣ h k)
    (hlow : ∀ c, ¬ IsState N (step h (c, -1))) (hw : IsClosedWord N h w)
    (hne : ∀ op ∈ w, op.2 ≠ (0 : ℤ)) : Q (wordHeight (· % (N : ℤ)) h w) := by
  have hnil : Q (wordHeight (· % (N : ℤ)) h []) := by
    convert hQ.zero
    ext p
    simp [wordHeight, wordSupport]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · match w with
    | [] => exact hnil
    | (c, m) :: w =>
      refine absurd ?_ (hne _ List.mem_cons_self)
      have := hh c
      have := hw.1.1 c
      simp [step] at this ⊢
      omega
  refine ColumnWord.induction (P := fun w => Q (wordHeight (· % (N : ℤ)) h w)) hh hlow
    hnil ?_ ?_ ?_ hw hne
  · exact fun u c d v hcd h₁ h₂ hP => (hQ.swap hN hh hdiv hcd (by norm_num) h₁ h₂).2 hP
  · exact fun u c v h₁ hP h0 => hQ.switch_word hN hh hdiv h₁ hP h0
  · exact fun u c m s v hms h₁ h₂ hP => hQ.merge_word hN hh hdiv hms h₁ h₂ hP

end BrickMoves

end GlFoam.ColumnWord
