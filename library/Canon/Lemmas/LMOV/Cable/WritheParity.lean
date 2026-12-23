/-
Parity of the writhe of a class of a labelled word.
-/
import Canon.Lemmas.LMOV.Cable.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Parity of writhes

A word whose positions carry classes is read letter by letter; a letter is a crossing of the two
classes at its positions.  The self-writhe of a class that is one cycle on `m` positions has the
parity of `m + 1`, as the cycle is the product of its self-crossings; so `m` is odd when the
self-writhe is zero.  Two different classes cross an even number of times.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Cable

/-- The signed number of crossings of the classes `a` and `b`, the classes being `lab` above. -/
def classWrithe (a b : ℕ) : List (ℕ × Bool) → (ℕ → ℕ) → ℤ
  | [], _ => 0
  | l :: w, lab =>
    (if lab l.1 = a ∧ lab (l.1 + 1) = b ∨ lab l.1 = b ∧ lab (l.1 + 1) = a then
      cond l.2 1 (-1) else 0) + classWrithe a b w (lab ∘ swapPos l.1)

/-- The number of positions below `q` of the class `a`. -/
def classRank (a : ℕ) (lab : ℕ → ℕ) (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun p => lab p = a).card

theorem classRank_succ (a : ℕ) (lab : ℕ → ℕ) (q : ℕ) :
    classRank a lab (q + 1) = classRank a lab q + if lab q = a then 1 else 0 := by
  rw [classRank, Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
    rfl
  · rfl

theorem classRank_mono (a : ℕ) (lab : ℕ → ℕ) {p q : ℕ} (h : p ≤ q) :
    classRank a lab p ≤ classRank a lab q :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

theorem swapPos_apply_of_ne {i q : ℕ} (h₁ : q ≠ i) (h₂ : q ≠ i + 1) : swapPos i q = q :=
  Equiv.swap_apply_of_ne_of_ne h₁ h₂

/-- Exchanging `i` and `i + 1` changes only the rank of `i + 1`. -/
theorem classRank_comp_swapPos (a : ℕ) (lab : ℕ → ℕ) {i q : ℕ} (h : q ≠ i + 1) :
    classRank a (lab ∘ swapPos i) q = classRank a lab q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    match q with
    | 0 => rfl
    | q + 1 =>
      by_cases hq : q = i + 1
      · subst hq
        rw [classRank_succ, classRank_succ, classRank_succ, classRank_succ,
          ih i (by omega) (by omega)]
        simp only [Function.comp_apply, swapPos, Equiv.swap_apply_left, Equiv.swap_apply_right]
        omega
      · rw [classRank_succ, classRank_succ, ih q (by omega) hq]
        have hqi : q ≠ i := fun e => h (by rw [e])
        rw [Function.comp_apply, swapPos_apply_of_ne hqi hq]

/-- The letters of the crossings of a class with itself, at the ranks of their positions. -/
def classWord (c : ℕ) : List (ℕ × Bool) → (ℕ → ℕ) → List (ℕ × Bool)
  | [], _ => []
  | l :: w, lab =>
    if lab l.1 = c ∧ lab (l.1 + 1) = c then
      (classRank c lab l.1, l.2) :: classWord c w (lab ∘ swapPos l.1)
    else classWord c w (lab ∘ swapPos l.1)

/-- The self-writhe is the exponent sum of the word of the self-crossings. -/
theorem classWrithe_self (c : ℕ) : ∀ (w : List (ℕ × Bool)) (lab : ℕ → ℕ),
    classWrithe c c w lab = ((classWord c w lab).map fun l => cond l.2 1 (-1)).sum
  | [], _ => rfl
  | l :: w, lab => by
    rw [classWrithe, classWord, classWrithe_self c w]
    simp only [or_self]
    split <;> simp

/-- The word of the self-crossings stays on as many positions as the class has. -/
theorem isWordOn_classWord (c : ℕ) {k : ℕ} : ∀ {w : List (ℕ × Bool)}, IsWordOn k w →
    ∀ lab : ℕ → ℕ, IsWordOn (classRank c lab k) (classWord c w lab)
  | [], _, _ => fun l hl => absurd hl (by simp [classWord])
  | x :: w, hw, lab => fun l hl => by
    have hx := hw x (by simp)
    have ih := isWordOn_classWord c (w := w) (fun m hm => hw m (by simp [hm])) (lab ∘ swapPos x.1)
    rw [classRank_comp_swapPos c lab (by omega)] at ih
    rw [classWord] at hl
    split at hl
    · next hc =>
      rcases List.mem_cons.1 hl with rfl | hl
      · have h := classRank_mono c lab (show x.1 + 1 + 1 ≤ k by omega)
        rw [classRank_succ, classRank_succ, if_pos hc.1, if_pos hc.2] at h
        exact h
      · exact ih l hl
    · exact ih l hl

/-- A position is permuted by a letter as its rank in the class is permuted by that letter of the
self-crossings. -/
theorem classRank_swapPos (c : ℕ) (lab : ℕ → ℕ) (i : ℕ) {q : ℕ}
    (hq : lab (swapPos i q) = c) :
    classRank c lab (swapPos i q) =
      if lab i = c ∧ lab (i + 1) = c then swapPos (classRank c lab i)
        (classRank c (lab ∘ swapPos i) q)
      else classRank c (lab ∘ swapPos i) q := by
  by_cases h₁ : q = i
  · subst h₁
    rw [classRank_comp_swapPos c lab (by omega : q ≠ q + 1), swapPos, Equiv.swap_apply_left,
      classRank_succ]
    rw [swapPos, Equiv.swap_apply_left] at hq
    by_cases h : lab q = c <;> simp [h, hq, swapPos]
  by_cases h₂ : q = i + 1
  · subst h₂
    rw [classRank_succ c (lab ∘ swapPos i) i,
      classRank_comp_swapPos c lab (by omega : i ≠ i + 1), Function.comp_apply, swapPos,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [swapPos, Equiv.swap_apply_right] at hq
    by_cases h : lab (i + 1) = c <;> simp [h, hq, swapPos]
  rw [classRank_comp_swapPos c lab h₂, swapPos_apply_of_ne h₁ h₂]
  rw [swapPos_apply_of_ne h₁ h₂] at hq
  split
  · next h =>
    rw [swapPos_apply_of_ne]
    · intro e
      rcases lt_or_gt_of_ne h₁ with hlt | hgt
      · have := classRank_mono c lab (show q + 1 ≤ i by omega)
        rw [classRank_succ, if_pos hq] at this
        omega
      · have := classRank_mono c lab (show i + 1 + 1 ≤ q by omega)
        rw [classRank_succ, classRank_succ, if_pos h.1, if_pos h.2] at this
        omega
    · intro e
      rcases lt_or_gt_of_ne h₁ with hlt | hgt
      · have := classRank_mono c lab hlt.le
        omega
      · have := classRank_mono c lab (show i + 1 + 1 ≤ q by omega)
        rw [classRank_succ, classRank_succ, if_pos h.1, if_pos h.2] at this
        omega
  · rfl

/-- The permutation of a word, read through the ranks in a class. -/
theorem classRank_wordPerm (c : ℕ) : ∀ (w : List (ℕ × Bool)) (lab : ℕ → ℕ) (q : ℕ),
    lab (wordPerm w q) = c →
      classRank c lab (wordPerm w q) =
        wordPerm (classWord c w lab) (classRank c (lab ∘ wordPerm w) q)
  | [], _, _, _ => rfl
  | l :: w, lab, q, hq => by
    have hcons : ∀ r, wordPerm (l :: w) r = swapPos l.1 (wordPerm w r) := fun r => by
      simp [wordPerm, List.prod_cons]
    have hcomp : lab ∘ wordPerm (l :: w) = (lab ∘ swapPos l.1) ∘ wordPerm w :=
      funext fun r => congrArg lab (hcons r)
    rw [hcons] at hq ⊢
    rw [hcomp, classRank_swapPos c lab l.1 hq,
      classRank_wordPerm c w (lab ∘ swapPos l.1) q hq, classWord]
    split <;> simp [wordPerm, List.prod_cons]

theorem wordPerm_apply_of_le {k : ℕ} {w : List (ℕ × Bool)} (hw : IsWordOn k w) {q : ℕ}
    (hq : k ≤ q) : wordPerm w q = q := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    have hl := hw l (by simp)
    rw [wordPerm, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ← wordPerm,
      ih fun m hm => hw m (by simp [hm]), swapPos_apply_of_ne (by omega) (by omega)]

/-- A word on `m` positions that is one cycle has a number of letters of the parity of `m + 1`. -/
theorem even_length_add {m : ℕ} (hm : 0 < m) {L : List (ℕ × Bool)} (hL : IsWordOn m L)
    (hcyc : ∀ i < m, (wordPerm L).SameCycle 0 i) : Even (L.length + m + 1) := by
  set π : List {l : ℕ × Bool // l.1 + 1 < m} → Equiv.Perm (Fin m) := fun M =>
    (M.map fun l => Equiv.swap (⟨l.1.1, by omega⟩ : Fin m) ⟨l.1.1 + 1, l.2⟩).prod
  have hval : ∀ (M : List {l : ℕ × Bool // l.1 + 1 < m}) (x : Fin m),
      ((π M x : Fin m) : ℕ) = wordPerm (M.map Subtype.val) x := by
    intro M
    induction M with
    | nil => exact fun x => rfl
    | cons l M ih =>
      intro x
      simp only [π, wordPerm, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply] at ih ⊢
      rw [← ih, swapPos]
      simp only [Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl
  have hsign : ∀ M, Equiv.Perm.sign (π M) = (-1) ^ M.length := by
    intro M
    induction M with
    | nil => simp [π]
    | cons l M ih =>
      simp only [π, List.map_cons, List.prod_cons, map_mul] at ih ⊢
      rw [ih, Equiv.Perm.sign_swap (by simp [Fin.ext_iff]), List.length_cons, pow_succ']
  obtain ⟨M, rfl⟩ : ∃ M : List {l : ℕ × Bool // l.1 + 1 < m}, M.map Subtype.val = L :=
    ⟨L.pmap Subtype.mk fun l hl => hL l hl, by simp [List.map_pmap]⟩
  rw [List.length_map]
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · obtain rfl : m = 1 := by omega
    rcases M with _ | ⟨l, M⟩
    · simp
    · exact absurd l.2 (by omega)
  have hne : ∀ i : Fin m, π M i ≠ i := by
    intro i e
    have hfix : Function.IsFixedPt (wordPerm (M.map Subtype.val)) i := by
      show wordPerm _ _ = _
      rw [← hval, e]
    have hall : ∀ j < m, j = (i : ℕ) := fun j hj => by
      obtain ⟨z, hz⟩ := (hcyc i i.2).symm.trans (hcyc j hj)
      rw [← hz]
      exact hfix.perm_zpow z
    have := hall 0 hm
    have := hall 1 h2
    omega
  have hcyc' : (π M).IsCycle := by
    refine ⟨⟨0, hm⟩, hne _, fun y _ => ?_⟩
    obtain ⟨z, hz⟩ := hcyc y y.2
    have hpow : ∀ (n : ℕ) (x : Fin m),
        (((π M) ^ n) x : ℕ) = (wordPerm (M.map Subtype.val) ^ n) x := fun n x => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hval, ih]
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · exact ⟨n, Fin.ext (by rw [zpow_natCast, hpow, ← hz, zpow_natCast])⟩
    · refine Equiv.Perm.SameCycle.symm ⟨n, Fin.ext ?_⟩
      rw [zpow_natCast, hpow, ← hz, zpow_neg, zpow_natCast, Equiv.Perm.inv_def,
        Equiv.apply_symm_apply]
  have hsupp : (π M).support = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun i => Equiv.Perm.mem_support.2 (hne i)
  have h := hcyc'.sign
  rw [hsign, hsupp, Finset.card_univ, Fintype.card_fin] at h
  have h' : (-1 : ℤˣ) ^ (M.length + m + 1) = 1 := by
    rw [add_assoc, pow_add, pow_succ, h, mul_neg_one, neg_mul_neg, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow]
  exact (neg_one_pow_eq_one_iff_even (by decide)).1 h'

/-- The exponent sum of a word has the parity of its length. -/
theorem even_sum_add_length : ∀ L : List (ℕ × Bool),
    Even ((L.map fun l => cond l.2 (1 : ℤ) (-1)).sum + (L.length : ℤ))
  | [] => by simp
  | l :: L => by
    obtain ⟨r, hr⟩ := even_sum_add_length L
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases l.2
    · exact ⟨r, by push_cast [cond_false]; linarith⟩
    · exact ⟨r + 1, by push_cast [cond_true]; linarith⟩

variable {k : ℕ} {w : List (ℕ × Bool)} {lab : ℕ → ℕ}

theorem comp_wordPerm (hw : IsWordOn k w) (hlab : ∀ p < k, lab (wordPerm w p) = lab p) :
    lab ∘ wordPerm w = lab :=
  funext fun p => (lt_or_ge p k).elim (hlab p) fun h => congrArg lab (wordPerm_apply_of_le hw h)

/-- **The self-writhe of a class that is one cycle on `m` positions has the parity of `m + 1`.** -/
theorem even_classWrithe_add (hw : IsWordOn k w) (hlab : ∀ p < k, lab (wordPerm w p) = lab p)
    {c : ℕ} (hcyc : ∀ p < k, ∀ q < k, lab p = c → lab q = c → (wordPerm w).SameCycle p q)
    (hne : ∃ p < k, lab p = c) :
    Even (classWrithe c c w lab + ((classRank c lab k : ℕ) : ℤ) + 1) := by
  set L := classWord c w lab with hLdef
  have hcomp := comp_wordPerm hw hlab
  have hlab' : ∀ p, lab p = c → ∀ n : ℕ, lab ((wordPerm w ^ n) p) = c := fun p hp n => by
    induction n with
    | zero => exact hp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (congrFun hcomp _).trans ih
  have hiter : ∀ p, lab p = c → ∀ n : ℕ,
      classRank c lab ((wordPerm w ^ n) p) = (wordPerm L ^ n) (classRank c lab p) := by
    intro p hp n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := classRank_wordPerm c w lab ((wordPerm w ^ n) p)
        ((congrFun hcomp _).trans (hlab' p hp n))
      rw [hcomp, ih] at h
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h]
  have hsurj : ∀ i < classRank c lab k, ∃ p < k, lab p = c ∧ classRank c lab p = i := by
    intro i
    clear hw hlab hcyc hne hLdef hcomp hlab' hiter
    induction k with
    | zero => exact fun hi => absurd hi (by simp [classRank])
    | succ k ih =>
      intro hi
      rw [classRank_succ] at hi
      by_cases hi' : i < classRank c lab k
      · obtain ⟨p, hp, h⟩ := ih hi'
        exact ⟨p, by omega, h⟩
      · by_cases hk : lab k = c
        · exact ⟨k, by omega, hk, by rw [if_pos hk] at hi; omega⟩
        · rw [if_neg hk] at hi
          omega
  obtain ⟨p₀, hp₀, hc₀⟩ := hne
  have hm : 0 < classRank c lab k :=
    Finset.card_pos.2 ⟨p₀, Finset.mem_filter.2 ⟨Finset.mem_range.2 hp₀, hc₀⟩⟩
  have hfin : ∀ p < k, ∀ q < k, lab p = c → lab q = c →
      (wordPerm L).SameCycle (classRank c lab p) (classRank c lab q) := by
    intro p hp q hq hcp hcq
    obtain ⟨z, hz⟩ := hcyc p hp q hq hcp hcq
    -- a power with exponent in `ℕ`
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · exact ⟨n, by rw [zpow_natCast, ← hiter p hcp, ← hz, zpow_natCast]⟩
    · refine Equiv.Perm.SameCycle.symm ⟨n, ?_⟩
      rw [zpow_natCast, ← hiter q hcq, ← hz, zpow_neg, zpow_natCast, Equiv.Perm.inv_def,
        Equiv.apply_symm_apply]
  obtain ⟨p, hp, hcp, hp0⟩ := hsurj 0 hm
  have hlen := even_length_add hm (isWordOn_classWord c hw lab) fun i hi => by
    obtain ⟨q, hq, hcq, rfl⟩ := hsurj i hi
    exact hp0 ▸ hfin p hp q hq hcp hcq
  rw [classWrithe_self, ← hLdef]
  obtain ⟨r, hr⟩ := even_sum_add_length L
  obtain ⟨t, ht⟩ := hlen
  exact ⟨r + t - (L.length : ℤ), by rw [← hLdef] at ht; omega⟩

/-- **A class that is one cycle and has self-writhe zero has an odd number of positions.** -/
theorem odd_card_of_classWrithe_eq_zero (hw : IsWordOn k w)
    (hlab : ∀ p < k, lab (wordPerm w p) = lab p) {c : ℕ}
    (hcyc : ∀ p < k, ∀ q < k, lab p = c → lab q = c → (wordPerm w).SameCycle p q)
    (hne : ∃ p < k, lab p = c) (h0 : classWrithe c c w lab = 0) :
    Odd ((Finset.range k).filter fun p => lab p = c).card := by
  have h := even_classWrithe_add hw hlab hcyc hne
  rw [h0, zero_add, Int.even_add_one, Int.not_even_iff_odd, Int.odd_coe_nat] at h
  exact h

/-- The number of pairs of positions below `K`, the first of class `a` and the second of
class `b`. -/
def pairCount (a b : ℕ) (lab : ℕ → ℕ) (K : ℕ) : ℤ :=
  ∑ q ∈ Finset.range K, if lab q = b then (classRank a lab q : ℤ) else 0

/-- A letter changes the number of ordered pairs of two classes by one or keeps it. -/
theorem pairCount_comp_swapPos {a b : ℕ} (hab : a ≠ b) (lab : ℕ → ℕ) {i : ℕ} :
    ∀ {K : ℕ}, i + 1 < K → pairCount a b (lab ∘ swapPos i) K = pairCount a b lab K +
      ((if lab i = b ∧ lab (i + 1) = a then 1 else 0) -
        if lab (i + 1) = b ∧ lab i = a then 1 else 0)
  | K + 1, h => by
    rw [pairCount, pairCount, Finset.sum_range_succ, Finset.sum_range_succ]
    rcases Nat.lt_or_ge (i + 1) K with hK | hK
    · rw [← pairCount, ← pairCount, pairCount_comp_swapPos hab lab hK, Function.comp_apply,
        swapPos_apply_of_ne (by omega) (by omega), classRank_comp_swapPos a lab (by omega)]
      ring
    · obtain rfl : K = i + 1 := by omega
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hpre : ∀ q ∈ Finset.range i,
          (if (lab ∘ swapPos i) q = b then (classRank a (lab ∘ swapPos i) q : ℤ) else 0) =
            if lab q = b then (classRank a lab q : ℤ) else 0 := fun q hq => by
        have := Finset.mem_range.1 hq
        rw [Function.comp_apply, swapPos_apply_of_ne (by omega) (by omega),
          classRank_comp_swapPos a lab (by omega)]
      rw [Finset.sum_congr rfl hpre, classRank_succ, classRank_succ,
        classRank_comp_swapPos a lab (by omega : i ≠ i + 1)]
      simp only [Function.comp_apply, swapPos, Equiv.swap_apply_left, Equiv.swap_apply_right]
      by_cases h1 : lab i = b <;> by_cases h2 : lab (i + 1) = b <;>
        by_cases h3 : lab i = a <;> by_cases h4 : lab (i + 1) = a <;>
        simp_all [hab.symm] <;> ring

/-- The crossings of two classes change the number of their ordered pairs. -/
theorem even_classWrithe_add_pairCount {a b : ℕ} (hab : a ≠ b) {k : ℕ} :
    ∀ {w : List (ℕ × Bool)}, IsWordOn k w → ∀ lab : ℕ → ℕ,
      Even (classWrithe a b w lab + pairCount a b lab k + pairCount a b (lab ∘ wordPerm w) k)
  | [], _, lab => by simp [classWrithe, wordPerm]
  | l :: w, hw, lab => by
    have hl := hw l (by simp)
    obtain ⟨r, hr⟩ := even_classWrithe_add_pairCount hab (w := w)
      (fun m hm => hw m (by simp [hm])) (lab ∘ swapPos l.1)
    rw [pairCount_comp_swapPos hab lab hl] at hr
    have hcomp : lab ∘ wordPerm (l :: w) = (lab ∘ swapPos l.1) ∘ wordPerm w := by
      ext x
      simp [wordPerm, List.prod_cons]
    rw [classWrithe, hcomp, Int.even_iff]
    by_cases h1 : lab l.1 = a <;> by_cases h2 : lab (l.1 + 1) = b <;>
      by_cases h3 : lab l.1 = b <;> by_cases h4 : lab (l.1 + 1) = a <;>
      rcases l.2 <;> simp [h1, h2, h3, h4, hab, hab.symm] at hr ⊢ <;> omega

/-- **Two different classes cross an even number of times.** -/
theorem even_classWrithe (hw : IsWordOn k w) (hlab : ∀ p < k, lab (wordPerm w p) = lab p)
    {a b : ℕ} (hab : a ≠ b) : Even (classWrithe a b w lab) := by
  obtain ⟨r, hr⟩ := even_classWrithe_add_pairCount hab hw lab
  rw [comp_wordPerm hw hlab] at hr
  exact ⟨r - pairCount a b lab k, by linarith⟩

end LMOV.Cable
