/-
Re-bracketing a word with a word substituted at one of its places.
-/
import Canon.Lemmas.StrandChord.MonomialCoherence
import Canon.Lemmas.Tangle.Parenthesized

/-!
# Coherence and substitution

Let the non-associative word `w` be obtained from a monomial `t` by putting the word `v` at the
place of the leaf `i`.  The element that re-brackets `w` into the left-normed monomial is the
element of `t`, cabled with the strands of `v` over the strand of the leaf, times the element
that re-brackets the product of a left-normed monomial of degree `i` with `v`.

* `StrandChord.MonomialCoherence.combWord`: the re-bracketing element of a word.
* `StrandChord.MonomialCoherence.blow`: `r` strands over one strand.
* `StrandChord.MonomialCoherence.combWord_substAt`: the element of a word with a word
  substituted.
* `StrandChord.MonomialCoherence.combWord_substAt_move`: a move of one pair of brackets inside a
  word is one cabled associator.
* `StrandChord.MonomialCoherence.commute_pullU_blow`: what is cabled over one strand commutes
  with what lives on these strands.
-/

namespace NonAssocWord

variable {α : Type*}

/-- The number of letters of a word with a word substituted at a leaf. -/
theorem length_substAt (v : NonAssocWord α) (t : FreeMagma α) (i : ℕ) (hi : i < t.length) :
    (substAt v t i).length + 1 = t.length + v.length := by
  induction t generalizing i with
  | ih1 a =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    show v.length + 1 = 1 + v.length
    omega
  | ih2 a b iha ihb =>
    have hl : (a * b).length = a.length + b.length := rfl
    show (if i < a.length then substAt v a i * (b : NonAssocWord α)
      else (a : NonAssocWord α) * substAt v b (i - a.length)).length + 1 = _
    split_ifs with h
    · have := iha i h
      rw [length_mul, length_coe, hl]
      omega
    · have := ihb (i - a.length) (by omega)
      rw [length_mul, length_coe, hl]
      omega

end NonAssocWord

namespace StrandChord

namespace MonomialCoherence

open CompletedChordAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h : IsAssociator R Φ) (N : ℕ)

/-- The element that re-brackets the product of the left-normed monomial of degree `k` with a
word into the left-normed monomial; `1` for the empty word. -/
noncomputable def combWord (s : ℕ) (w : NonAssocWord Unit) (k : ℕ) :
    (CompletedChordAlgebra R (Fin N))ˣ :=
  WithOne.recOneCoe 1 (fun u => comb h N s u k) w

/-- The `r` strands from the place `q` on lie over the strand `q`, the strands below over
themselves, the strands above over the following strands. -/
def blow (N q r : ℕ) : Fin N → Option (Fin N) := fun c =>
  if hc : c.val < q then some c
  else if c.val < q + r then some ⟨q, lt_of_le_of_lt (not_lt.mp hc) c.isLt⟩
  else if hr : c.val + 1 - r < N then some ⟨c.val + 1 - r, hr⟩
  else none

variable {N}

/-- The re-bracketing element of the empty word. -/
theorem combWord_one (s k : ℕ) : combWord h N s 1 k = 1 := rfl

/-- The re-bracketing element of a monomial. -/
theorem combWord_coe (s k : ℕ) (u : FreeMagma Unit) :
    combWord h N s (u : NonAssocWord Unit) k = comb h N s u k := rfl

/-- An associator whose middle place gets no strand is `1`. -/
theorem assocAt_zero_middle (s k q : ℕ) : assocAt h N s k 0 q = 1 := by
  refine Units.ext (h.pull_eq_one _ 1 fun c hc => ?_)
  unfold cable at hc
  split_ifs at hc <;> first | omega | exact absurd hc (by decide)

/-- An associator whose last place gets no strand is `1`. -/
theorem assocAt_zero_last (s k p : ℕ) : assocAt h N s k p 0 = 1 := by
  refine Units.ext (h.pull_eq_one _ 2 fun c hc => ?_)
  unfold cable at hc
  split_ifs at hc <;> first | omega | exact absurd hc (by decide)

/-- An associator on consecutive groups, one strand of which is replaced by `r` strands. -/
theorem pullU_blow_assocAt (q r s k p p' k₁ p₁ p₁' : ℕ) (hs : s ≤ q)
    (hN : s + k + p + p' ≤ N)
    (h1 : s + k₁ = if s + k ≤ q then s + k else s + k + r - 1)
    (h2 : s + k₁ + p₁ = if s + k + p ≤ q then s + k + p else s + k + p + r - 1)
    (h3 : s + k₁ + p₁ + p₁' =
      if s + k + p + p' ≤ q then s + k + p + p' else s + k + p + p' + r - 1) :
    pullU R (blow N q r) (assocAt h N s k p p') = assocAt h N s k₁ p₁ p₁' := by
  unfold assocAt
  rw [pullU_pullU]
  refine congrArg (fun f => pullU R f h.unit) (funext fun c => ?_)
  have key : ∀ (b : ℕ) (c' : Fin N), blow N q r c = some c' →
      (c'.val < b ↔ c.val < if b ≤ q then b else b + r - 1) := by
    intro b c' hb
    unfold blow at hb
    by_cases hc : c.val < q
    · rw [dif_pos hc, Option.some_inj] at hb
      rw [← hb]
      split_ifs <;> omega
    · rw [dif_neg hc] at hb
      by_cases hc' : c.val < q + r
      · rw [if_pos hc', Option.some_inj] at hb
        rw [← hb]
        dsimp only
        split_ifs <;> omega
      · rw [if_neg hc'] at hb
        by_cases hr : c.val + 1 - r < N
        · rw [dif_pos hr, Option.some_inj] at hb
          rw [← hb]
          dsimp only
          split_ifs <;> omega
        · rw [dif_neg hr] at hb
          exact absurd hb (by simp)
  rcases hb : blow N q r c with _ | c'
  · show none = _
    unfold blow at hb
    split_ifs at hb with hc hc' hr
    have : s + k₁ + p₁ + p₁' ≤ c.val ∧ s + k₁ + p₁ ≤ c.val ∧ s + k₁ ≤ c.val := by
      clear key
      split_ifs at h3 <;> omega
    unfold cable
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · show cable N s (s + k) (s + k + p) (s + k + p + p') c' = _
    unfold cable
    simp only [key _ c' hb, if_pos hs, ← h1, ← h2, ← h3]

/-- The re-bracketing element when `r` strands lie over a strand of the left-normed factor. -/
theorem pullU_blow_comb_below (q r s : ℕ) (w : FreeMagma Unit) (k : ℕ) (hs : s ≤ q)
    (hq : q < s + k) (hN : s + k + w.length ≤ N) :
    pullU R (blow N q r) (comb h N s w k) = comb h N s w (k + r - 1) := by
  induction w generalizing k with
  | ih1 x => rw [comb_of, comb_of, map_one]
  | ih2 a b iha ihb =>
    have hl : (a * b).length = a.length + b.length := rfl
    rw [hl] at hN
    rw [comb_mul, comb_mul, map_mul, map_mul, iha k hq (by omega),
      ihb (k + a.length) (by omega) (by omega),
      pullU_blow_assocAt h q r s k a.length b.length (k + r - 1) a.length b.length hs (by omega)
        (by rw [if_neg (by omega)]; omega) (by rw [if_neg (by omega)]; omega)
        (by rw [if_neg (by omega)]; omega),
      show k + a.length + r - 1 = k + r - 1 + a.length by omega]

/-- The re-bracketing element when the blown strand lies above all its strands. -/
theorem pullU_blow_comb_above (q r s : ℕ) (w : FreeMagma Unit) (k : ℕ)
    (hq : s + k + w.length ≤ q) (hN : s + k + w.length ≤ N) :
    pullU R (blow N q r) (comb h N s w k) = comb h N s w k := by
  induction w generalizing k with
  | ih1 x => rw [comb_of, map_one]
  | ih2 a b iha ihb =>
    have hl : (a * b).length = a.length + b.length := rfl
    rw [hl] at hN hq
    rw [comb_mul, map_mul, map_mul, iha k (by omega) (by omega),
      ihb (k + a.length) (by omega) (by omega),
      pullU_blow_assocAt h q r s k a.length b.length k a.length b.length (by omega) (by omega)
        (by rw [if_pos (by omega)]) (by rw [if_pos (by omega)]) (by rw [if_pos (by omega)])]

/-- The re-bracketing element of `L_k · w` commutes with what lives on the strands of `L_k`. -/
theorem commute_comb_of_mem {s K : ℕ} {g : (CompletedChordAlgebra R (Fin N))ˣ}
    (hg : g ∈ localSubgroup h N (strands N s (s + K))) (w : FreeMagma Unit) (k : ℕ) (hk : K ≤ k) :
    Commute g (comb h N s w k) := by
  induction w generalizing k with
  | ih1 x =>
    rw [comb_of]
    exact Commute.one_right g
  | ih2 a b iha ihb =>
    rw [comb_mul]
    refine ((?_ : Commute g _).mul_right (iha k hk)).mul_right (ihb (k + a.length) (by omega))
    exact (commute_assocAt h hg s k a.length b.length
      (Or.inl ⟨le_rfl, by omega⟩)).symm

/-- The re-bracketing element of a word lives on the strands of the word. -/
theorem combWord_mem (s : ℕ) (w : NonAssocWord Unit) (k : ℕ) :
    combWord h N s w k ∈ localSubgroup h N (strands N s (s + k + w.length)) := by
  induction w using WithOne.recOneCoe with
  | one => exact Subgroup.one_mem _
  | coe u => exact comb_mem h s u k

/-- **The re-bracketing element of a word with a word substituted.** -/
theorem combWord_substAt (s : ℕ) (v : NonAssocWord Unit) (t : FreeMagma Unit) (i k : ℕ)
    (hi : i < t.length) (hN : s + k + t.length ≤ N)
    (hN' : s + k + t.length + v.length ≤ N + 1) :
    combWord h N s (NonAssocWord.substAt v t i) k =
      pullU R (blow N (s + k + i) v.length) (comb h N s t k) * combWord h N s v (k + i) := by
  induction t generalizing i k with
  | ih1 x =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rw [comb_of, map_one, one_mul]
    rfl
  | ih2 a b iha ihb =>
    have hl : (a * b).length = a.length + b.length := rfl
    have ha := FreeMagma.length_pos a
    have hb := FreeMagma.length_pos b
    rw [hl] at hN hN' hi
    rw [comb_mul, map_mul, map_mul]
    show combWord h N s (if i < a.length then NonAssocWord.substAt v a i * (b : NonAssocWord Unit)
      else (a : NonAssocWord Unit) * NonAssocWord.substAt v b (i - a.length)) k = _
    split_ifs with hia
    · have hB := pullU_blow_comb_below h (N := N) (s + k + i) v.length s b (k + a.length) (by omega)
        (by omega) (by omega)
      have hlen := NonAssocWord.length_substAt v a i hia
      have ih := iha i k hia (by omega) (by omega)
      revert hlen ih
      induction NonAssocWord.substAt v a i using WithOne.recOneCoe with
      | one =>
        intro hlen ih
        rw [NonAssocWord.length_one] at hlen
        have hv : v = 1 := NonAssocWord.length_eq_zero_iff.mp (by omega)
        subst hv
        rw [NonAssocWord.length_one] at hlen hB ⊢
        rw [one_mul, combWord_coe, combWord_one, mul_one,
          pullU_blow_assocAt h (s + k + i) 0 s k a.length b.length k 0 b.length (by omega)
            (by omega) (by rw [if_pos (by omega)]) (by rw [if_neg (by omega)]; omega)
            (by rw [if_neg (by omega)]; omega),
          assocAt_zero_middle, one_mul, hB]
        rw [combWord_one, combWord_one, mul_one, NonAssocWord.length_one] at ih
        rw [← ih, one_mul, show k + a.length + 0 - 1 = k by omega]
      | coe a' =>
        intro hlen ih
        rw [NonAssocWord.length_coe] at hlen
        rw [combWord_coe] at ih
        show comb h N s (a' * b) k = _
        rw [comb_mul, ih,
          pullU_blow_assocAt h (s + k + i) v.length s k a.length b.length k a'.length b.length
            (by omega) (by omega) (by rw [if_pos (by omega)]) (by rw [if_neg (by omega)]; omega)
            (by rw [if_neg (by omega)]; omega),
          hB, show k + a.length + v.length - 1 = k + a'.length by omega]
        have hc : Commute (combWord h N s v (k + i)) (comb h N s b (k + a'.length)) :=
          commute_comb_of_mem h (K := k + i + v.length)
            (by rw [← add_assoc s (k + i) v.length]; exact combWord_mem h s v (k + i)) b _ (by omega)
        simp only [mul_assoc]
        rw [hc.eq]
    · have hA := pullU_blow_comb_above h (N := N) (s + k + i) v.length s a k (by omega) (by omega)
      have hlen := NonAssocWord.length_substAt v b (i - a.length) (by omega)
      have ih := ihb (i - a.length) (k + a.length) (by omega) (by omega) (by omega)
      rw [show s + (k + a.length) + (i - a.length) = s + k + i by omega,
        show k + a.length + (i - a.length) = k + i by omega] at ih
      revert hlen ih
      induction NonAssocWord.substAt v b (i - a.length) using WithOne.recOneCoe with
      | one =>
        intro hlen ih
        rw [NonAssocWord.length_one] at hlen
        have hv : v = 1 := NonAssocWord.length_eq_zero_iff.mp (by omega)
        subst hv
        rw [NonAssocWord.length_one] at hlen hA ⊢
        rw [combWord_one, combWord_one, mul_one, NonAssocWord.length_one] at ih
        rw [mul_one, combWord_coe, combWord_one, mul_one,
          pullU_blow_assocAt h (s + k + i) 0 s k a.length b.length k a.length 0 (by omega)
            (by omega) (by rw [if_pos (by omega)]) (by rw [if_pos (by omega)])
            (by rw [if_neg (by omega)]; omega),
          assocAt_zero_last, one_mul, hA, ← ih, mul_one]
      | coe b' =>
        intro hlen ih
        rw [NonAssocWord.length_coe] at hlen
        rw [combWord_coe] at ih
        show comb h N s (a * b') k = _
        rw [comb_mul, ih,
          pullU_blow_assocAt h (s + k + i) v.length s k a.length b.length k a.length b'.length
            (by omega) (by omega) (by rw [if_pos (by omega)]) (by rw [if_pos (by omega)])
            (by rw [if_neg (by omega)]; omega),
          hA]
        simp only [mul_assoc]

/-- What is cabled over the strand `q` commutes with what lives on the strands that are blown
up. -/
theorem commute_pullU_blow {q r : ℕ} {g : (CompletedChordAlgebra R (Fin N))ˣ}
    (hg : g ∈ localSubgroup h N (strands N q (q + r))) (y : (CompletedChordAlgebra R (Fin N))ˣ) :
    Commute (pullU R (blow N q r) y) g := by
  refine Subgroup.closure_induction (p := fun g _ => Commute (pullU R (blow N q r) y) g) ?_ ?_ ?_ ?_
    hg
  · rintro _ ⟨e, he, rfl⟩
    by_cases hr : ∃ c, e c ≠ none
    · obtain ⟨c, hc⟩ := hr
      have hcq := he c hc
      refine commute_pullU_pullU_of_fibre R _ _ ⟨q, lt_of_le_of_lt hcq.1 c.isLt⟩ (fun a ha => ?_) y _
      obtain ⟨h1, h2⟩ := he a ha
      unfold blow
      rw [dif_neg (by omega), if_pos h2]
    · push Not at hr
      have : pullU R e h.unit = 1 :=
        Units.ext (h.pull_eq_one e 0 fun c hc => by rw [hr c] at hc; exact absurd hc (by decide))
      rw [this]
      exact Commute.one_right _
  · exact Commute.one_right _
  · exact fun _ _ _ _ hx hy => hx.mul_right hy
  · exact fun _ _ hx => hx.inv_right

/-- **A move of one pair of brackets inside a word is one cabled associator.** -/
theorem combWord_substAt_move (s : ℕ) (t : FreeMagma Unit) (i : ℕ) (A B C : FreeMagma Unit)
    (hi : i < t.length) (hN : s + t.length + (A.length + B.length + C.length) ≤ N + 1) :
    combWord h N s (NonAssocWord.substAt
        ((A * (B * C) : FreeMagma Unit) : NonAssocWord Unit) t i) 0 =
      assocAt h N (s + i) A.length B.length C.length *
        combWord h N s (NonAssocWord.substAt
          ((A * B * C : FreeMagma Unit) : NonAssocWord Unit) t i) 0 := by
  have ha := FreeMagma.length_pos A
  have hb := FreeMagma.length_pos B
  have hc := FreeMagma.length_pos C
  have hlu : NonAssocWord.length ((A * (B * C) : FreeMagma Unit) : NonAssocWord Unit) =
      A.length + B.length + C.length := by
    show A.length + (B.length + C.length) = _
    omega
  have hlv : NonAssocWord.length ((A * B * C : FreeMagma Unit) : NonAssocWord Unit) =
      A.length + B.length + C.length := rfl
  rw [combWord_substAt h s _ t i 0 hi (by omega) (by rw [hlu]; omega),
    combWord_substAt h s _ t i 0 hi (by omega) (by rw [hlv]; omega),
    combWord_coe, combWord_coe, zero_add, hlu, hlv, comb_eq h s (A * (B * C)) i,
    comb_eq h s (A * B * C) i, comb_mul_mul, add_zero,
    show (A * (B * C)).length = (A * B * C).length from
      (add_assoc A.length B.length C.length).symm]
  have hmem := assocAt_mem h (N := N) (s + i) A.length B.length C.length
  rw [show s + i + A.length + B.length + C.length =
    s + i + (A.length + B.length + C.length) by omega] at hmem
  have c := commute_pullU_blow h hmem (comb h N s t 0)
  simp only [← mul_assoc]
  rw [c.eq]

end MonomialCoherence

end StrandChord
