/-
The signed crossings between the classes of an expanded word.
-/
import Canon.Lemmas.LMOV.Cable.Refinement
import Canon.Lemmas.LMOV.Cable.WritheParity

/-!
# Crossings in expanded words

When every position of a labelled word is split into as many places as its class has copies, each
crossing becomes a crossing of every copy over every copy.  So two copies cross as their classes
do, and twice as the class crosses itself when they are two copies of one class.

* `LMOV.Cable.classWrithe_expandWord`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Cable

variable (a b : ℕ)

/-- Whether two classes are `a` and `b` in some order, as a number. -/
def crossInd (x y : ℕ) : ℤ :=
  if x = a ∧ y = b ∨ x = b ∧ y = a then 1 else 0

/-- The order of the two classes does not matter. -/
theorem crossInd_comm (x y : ℕ) : crossInd a b x y = crossInd a b y x :=
  if_congr (by tauto) rfl rfl

/-- The first letter. -/
theorem classWrithe_cons (l : ℕ × Bool) (w : List (ℕ × Bool)) (f : ℕ → ℕ) :
    classWrithe a b (l :: w) f = cond l.2 1 (-1) * crossInd a b (f l.1) (f (l.1 + 1)) +
      classWrithe a b w (f ∘ swapPos l.1) := by
  simp only [classWrithe, crossInd]
  split_ifs <;> simp

/-- The crossings of a concatenation. -/
theorem classWrithe_append : ∀ (u w : List (ℕ × Bool)) (f : ℕ → ℕ),
    classWrithe a b (u ++ w) f = classWrithe a b u f + classWrithe a b w (sizesAfter u f)
  | [], w, f => (zero_add _).symm
  | l :: u, w, f => by
    rw [List.cons_append, classWrithe_cons, classWrithe_cons, classWrithe_append u w, sizesAfter,
      add_assoc]

/-- The opposite word has the opposite crossings. -/
theorem classWrithe_invLetters : ∀ (w : List (ℕ × Bool)) (f : ℕ → ℕ),
    classWrithe a b (invLetters w) (sizesAfter w f) = -classWrithe a b w f
  | [], _ => rfl
  | l :: w, f => by
    rw [invLetters_cons, classWrithe_append, sizesAfter, classWrithe_invLetters w,
      sizesAfter_invLetters, classWrithe_cons, classWrithe_cons]
    simp only [classWrithe, Function.comp_apply, swapPos, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    rw [crossInd_comm a b (f (l.1 + 1))]
    cases l.2 <;> simp

/-- A single position passing a group crosses each of its positions once. -/
theorem classWrithe_gridWord_one (o : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ),
    classWrithe a b ((gridWord o 1 n).map fun i => (i, true)) f =
      ∑ j ∈ Finset.range n, crossInd a b (f (o + j)) (f (o + n))
  | 0, _ => rfl
  | n + 1, f => by
    rw [gridWord_one_succ, List.map_cons, classWrithe_cons, classWrithe_gridWord_one o n,
      Finset.sum_range_succ, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp only [Function.comp_apply, swapPos, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (show o + j ≠ o + n by omega)
          (show o + j ≠ o + n + 1 by omega)]
      rw [Nat.add_assoc]
    · simp [Nat.add_assoc]

/-- Two groups that pass cross each position of one with each of the other once. -/
theorem classWrithe_gridWord (o : ℕ) : ∀ (m n : ℕ) (f : ℕ → ℕ),
    classWrithe a b ((gridWord o m n).map fun i => (i, true)) f =
      ∑ x ∈ Finset.range m, ∑ j ∈ Finset.range n, crossInd a b (f (o + j)) (f (o + n + x))
  | 0, _, _ => rfl
  | m + 1, n, f => by
    rw [gridWord_succ, List.map_append, classWrithe_append, classWrithe_gridWord o m n,
      classWrithe_gridWord_one, Finset.sum_range_succ]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j hj => ?_)
    rw [Finset.mem_range] at hj
    simp only [sizesAfter_eq, Function.comp_apply, wordPerm_gridWord]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), show o + m + j - m = o + j by omega,
      show o + m + n = o + n + m by omega]

/-- The crossings of an expanded letter. -/
theorem classWrithe_expandLetter (parts : ℕ → ℕ) (i : ℕ) (c : Bool) (f : ℕ → ℕ) :
    classWrithe a b (expandLetter parts (i, c)) f =
      cond c 1 (-1) * ∑ x ∈ Finset.range (parts (i + 1)), ∑ j ∈ Finset.range (parts i),
        crossInd a b (f (offset parts i + j)) (f (offset parts i + parts i + x)) := by
  cases c
  · set g := (gridWord (offset parts i) (parts i) (parts (i + 1))).map fun j => (j, true) with hg
    have hexp : expandLetter parts (i, false) = invLetters g := by
      simp [hg, expandLetter, invLetters, List.map_reverse, Function.comp_def]
    have hback : f = sizesAfter g (sizesAfter (invLetters g) f) := by
      have h := sizesAfter_invLetters (invLetters g) f
      rwa [invLetters_invLetters, eq_comm] at h
    conv_lhs => rw [hexp, hback]
    rw [classWrithe_invLetters, hg, classWrithe_gridWord, cond_false, neg_one_mul,
      Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j hj => ?_)
    rw [Finset.mem_range] at hx hj
    rw [crossInd_comm, ← hg, ← hexp]
    simp only [sizesAfter_eq, Function.comp_apply, wordPerm_expandLetter]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
      if_pos (by omega), show offset parts i + parts (i + 1) + j - parts (i + 1) =
        offset parts i + j by omega, show offset parts i + x + parts i =
        offset parts i + parts i + x by omega]
  · rw [cond_true, one_mul]
    exact classWrithe_gridWord a b _ _ _ f

variable {k : ℕ} (m : ℕ → ℕ) (e : ℕ → ℕ → ℕ)

/-- The crossings between the copies of the two classes at a letter. -/
theorem sum_crossInd (he : Function.Injective2 e) {c c' i i' : ℕ} (hi : i < m c) (hi' : i' < m c')
    (α β : ℕ) :
    ∑ x ∈ Finset.range (m β), ∑ j ∈ Finset.range (m α),
        crossInd (e c i) (e c' i') (e α j) (e β x) =
      (if c = c' ∧ i ≠ i' then 2 else 1) * crossInd c c' α β := by
  have h : ∀ x j, crossInd (e c i) (e c' i') (e α j) (e β x) =
      (if α = c ∧ β = c' then if x = i' then if j = i then 1 else 0 else 0 else 0) +
      (if α = c' ∧ β = c then if x = i then if j = i' then 1 else 0 else 0 else 0) -
      (if α = c ∧ β = c' ∧ c = c' ∧ i = i' then if x = i' then if j = i then 1 else 0 else 0
        else (0 : ℤ)) := fun x j => by
    simp only [crossInd, he.eq_iff]
    split_ifs <;> omega
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_range,
    crossInd]
  by_cases hcc : c = c'
  · subst hcc
    by_cases hc : α = c ∧ β = c
    · obtain ⟨rfl, rfl⟩ := hc
      rcases eq_or_ne i i' with rfl | hii
      · simp [hi]
      · simp [hii, hi, hi']
    · simp [hc, show ¬(α = c ∧ β = c ∧ i = i') from fun h => hc ⟨h.1, h.2.1⟩]
  · by_cases h1 : α = c ∧ β = c'
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hi, hi', hcc, Ne.symm hcc]
    · by_cases h2 : α = c' ∧ β = c
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hi, hi', hcc, Ne.symm hcc]
      · simp [h1, h2, hcc]

/-- **Two copies cross as their classes do**, twice as often as the class crosses itself when
they are different copies of one class. -/
theorem classWrithe_expandWord (he : Function.Injective2 e) {c c' i i' : ℕ} (hi : i < m c)
    (hi' : i' < m c') : ∀ {w : List (ℕ × Bool)}, IsWordOn k w → ∀ {parts lab f : ℕ → ℕ},
      (∀ p, parts p = m (lab p)) →
      (∀ p < k, ∀ j < parts p, f (offset parts p + j) = e (lab p) j) →
      classWrithe (e c i) (e c' i') (expandWord w parts) f =
        (if c = c' ∧ i ≠ i' then 2 else 1) * classWrithe c c' w lab
  | [], _, _, _, _, _, _ => (mul_zero _).symm
  | (l, σ) :: w, hw, parts, lab, f, hparts, hf => by
    obtain ⟨hl, hw⟩ := isWordOn_cons.1 hw
    dsimp only at hl
    rw [expandWord, classWrithe_append, classWrithe_expandLetter, classWrithe_cons, mul_add]
    dsimp only
    congr 1
    · rw [mul_left_comm, ← sum_crossInd m e he hi hi', ← hparts, ← hparts]
      refine congrArg _ (Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j hj => ?_)
      rw [Finset.mem_range] at hx hj
      rw [hf l (by omega) j hj, ← offset_succ, hf (l + 1) hl x hx]
    · refine classWrithe_expandWord he hi hi' hw (fun p => hparts _) fun p hp j hj => ?_
      have hlk : IsWordOn k [(l, σ)] := fun x hx => by
        rw [List.mem_singleton.1 hx]
        exact hl
      have h := wordPerm_expandWord hlk (parts := parts) (q := p) (j := j) hp
        (by simpa [sizesAfter] using hj)
      simp only [expandWord, List.append_nil, sizesAfter] at h
      have hq : wordPerm [(l, σ)] p = swapPos l p := by simp [wordPerm]
      rw [hq] at h
      rw [sizesAfter_eq, Function.comp_apply, h]
      exact hf _ (hq ▸ wordPerm_lt hlk hp) j hj

end LMOV.Cable
