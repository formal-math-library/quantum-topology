/-
The side on which the ascending strands of the path of a plat word pass the descending ones.
-/
import Canon.Lemmas.Kontsevich.Plat.WordPath
import Canon.Lemmas.Kontsevich.Plat.PlatWord

/-!
# Words that pass below

In the path of a word (`Kontsevich.Plat.wordStrand`) two strands exchange their places at a
letter by half a turn, one of them at the negative and one at the positive imaginary part.  Let
the places at the top be coloured, the colours travelling with the strands.  The word *passes
below* when at every letter whose two strands have different colours the strand of colour `true`
passes at the negative imaginary part.  Then, wherever a strand of colour `true` and a strand of
colour `false` have the same real part, the first has the smaller imaginary part.

The plat word of a braid word (`Kontsevich.Plat.platWord`) passes below for the colouring of the
places by their parity: its strands from the even places, the ascending strands of the plat,
pass the strands from the odd places always on the same side.  Hence the ascending strands can
be pushed to the negative and the descending strands to the positive imaginary side without
meeting.

## Main definitions

* `Kontsevich.Plat.PassesBelow c W`: at every letter of `W` whose two strands have different
  colours the strand of colour `true` passes at the negative imaginary part.

## Main results

* `Kontsevich.Plat.IsAdmissible.wordStrand_im_lt`: in the path of a word that passes below, a
  strand of colour `true` and a strand of colour `false` with equal real parts have imaginary
  parts in this order.
* `Kontsevich.Plat.passesBelow_platWord`: the plat word passes below for the colouring of the
  places by their parity.
* `Kontsevich.Plat.IsAdmissible.wordPath_platWord_im_lt`: in the path of a plat word the strand
  from an even place at the bottom is below the strand from an odd place wherever their real
  parts agree.
-/

namespace Kontsevich.Plat

open Braid

/-! ### One letter -/

section Letter

variable {N : ℕ} {x : Fin N → ℝ} {δ : Fin (N - 1) → ℝ}

/-- Two points of which at most one moves during a letter have different real parts at every
time of the letter. -/
theorem IsAdmissible.letterMove_re_ne (h : IsAdmissible x δ) (a : Fin (N - 1) × Bool)
    {k k' : Fin N} (hkk' : k ≠ k')
    (hnot : ¬((k.val = a.1.val ∧ k'.val = a.1.val + 1) ∨
      (k'.val = a.1.val ∧ k.val = a.1.val + 1))) (s : ℝ) :
    (letterMove x δ a k s).re ≠ (letterMove x δ a k' s).re := by
  have hl : a.1.val < N := Nat.lt_of_lt_pred a.1.isLt
  have hr : a.1.val + 1 < N := Nat.add_lt_of_lt_sub a.1.isLt
  have hval : k.val ≠ k'.val := fun hv => hkk' (Fin.ext hv)
  -- the real part of a moving point lies between the two places, that of a resting point is
  -- its base point
  have moving : ∀ {j : Fin N}, j.val = a.1.val ∨ j.val = a.1.val + 1 →
      x ⟨a.1.val, hl⟩ ≤ (letterMove x δ a j s).re ∧
        (letterMove x δ a j s).re ≤ x ⟨a.1.val + 1, hr⟩ := fun hj =>
    h.letterMove_re_mem a hj s
  have resting : ∀ {j : Fin N}, j.val ≠ a.1.val → j.val ≠ a.1.val + 1 →
      (letterMove x δ a j s).re = x j ∧ (x j < x ⟨a.1.val, hl⟩ ∨ x ⟨a.1.val + 1, hr⟩ < x j) := by
    intro j hj hj'
    refine ⟨by rw [letterMove_other x δ a hj hj', Complex.ofReal_re], ?_⟩
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact Or.inl (h.strictMono (by rw [Fin.lt_def]; exact hlt))
    · exact Or.inr (h.strictMono (by rw [Fin.lt_def]; simp only; omega))
  by_cases hk : k.val = a.1.val ∨ k.val = a.1.val + 1
  · by_cases hk' : k'.val = a.1.val ∨ k'.val = a.1.val + 1
    · exfalso
      rcases hk with hk | hk <;> rcases hk' with hk' | hk'
      · exact hval (hk.trans hk'.symm)
      · exact hnot (Or.inl ⟨hk, hk'⟩)
      · exact hnot (Or.inr ⟨hk', hk⟩)
      · exact hval (hk.trans hk'.symm)
    · rw [not_or] at hk'
      obtain ⟨h1, h2⟩ := resting hk'.1 hk'.2
      have hm := moving hk
      rw [h1]
      rcases h2 with h2 | h2
      · exact (lt_of_lt_of_le h2 hm.1).ne'
      · exact (lt_of_le_of_lt hm.2 h2).ne
  · rw [not_or] at hk
    obtain ⟨h1, h2⟩ := resting hk.1 hk.2
    rw [h1]
    by_cases hk' : k'.val = a.1.val ∨ k'.val = a.1.val + 1
    · have hm := moving hk'
      rcases h2 with h2 | h2
      · exact (lt_of_lt_of_le h2 hm.1).ne
      · exact (lt_of_le_of_lt hm.2 h2).ne'
    · rw [not_or] at hk'
      obtain ⟨h1', -⟩ := resting hk'.1 hk'.2
      rw [h1']
      exact fun he => hkk' (h.strictMono.injective he)

/-- The exponential of the turning angle of a letter, in terms of the cosine and the sine of
the positive angle `π * Real.smoothTransition s`: the sine enters with the sign of the letter. -/
theorem exp_turnAngle_eq (b : Bool) (s : ℝ) :
    Complex.exp (turnAngle b s * Complex.I) =
      (Real.cos (Real.pi * Real.smoothTransition s) : ℂ) -
        ((bif b then 1 else -1 : ℝ) * Real.sin (Real.pi * Real.smoothTransition s) : ℝ) *
          Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  cases b
  · simp [turnAngle]
  · simp only [turnAngle, cond_true, neg_mul, Real.cos_neg, Real.sin_neg, one_mul]
    push_cast
    ring

/-- The difference of the real parts of the two moving points of a letter. -/
theorem letterMove_re_sub (x : Fin N → ℝ) (δ : Fin (N - 1) → ℝ) (a : Fin (N - 1) × Bool)
    {k k' : Fin N} (hk : k.val = a.1.val) (hk' : k'.val = a.1.val + 1) (s : ℝ) :
    (letterMove x δ a k s).re - (letterMove x δ a k' s).re =
      -((1 - Real.smoothTransition (3 * s) - Real.smoothTransition (3 * s - 2)) *
          slideLength x δ a.1) -
        2 * δ a.1 * Real.cos (Real.pi * Real.smoothTransition (3 * s - 1)) := by
  have hsub := congrArg Complex.re (letterMove_left_sub_right x δ a hk hk' s)
  rw [exp_turnAngle_eq] at hsub
  simp only [Complex.sub_re, Complex.neg_re, Complex.mul_im, Complex.mul_re, Complex.one_re,
    Complex.ofReal_re, Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.I_re, Complex.I_im, sub_zero, mul_zero, zero_mul, add_zero,
    mul_one, sub_self] at hsub
  rw [hsub]

/-- The difference of the imaginary parts of the two moving points of a letter. -/
theorem letterMove_im_sub (x : Fin N → ℝ) (δ : Fin (N - 1) → ℝ) (a : Fin (N - 1) × Bool)
    {k k' : Fin N} (hk : k.val = a.1.val) (hk' : k'.val = a.1.val + 1) (s : ℝ) :
    (letterMove x δ a k s).im - (letterMove x δ a k' s).im =
      (bif a.2 then 1 else -1) * (2 * δ a.1 *
        Real.sin (Real.pi * Real.smoothTransition (3 * s - 1))) := by
  have hsub := congrArg Complex.im (letterMove_left_sub_right x δ a hk hk' s)
  rw [exp_turnAngle_eq] at hsub
  simp only [Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.one_re,
    Complex.ofReal_re, Complex.sub_re, Complex.one_im, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.I_re, Complex.I_im, sub_zero, mul_zero, zero_mul, add_zero,
    mul_one, sub_self, neg_zero] at hsub
  rw [hsub]
  ring

/-- Where the two moving points of a letter have the same real part they are in the middle of
their half turn: the sine of the turning angle, taken positively, is positive. -/
theorem IsAdmissible.sin_pos_of_letterMove_re_eq (h : IsAdmissible x δ) (a : Fin (N - 1) × Bool)
    {k k' : Fin N} (hk : k.val = a.1.val) (hk' : k'.val = a.1.val + 1) {s : ℝ}
    (hre : (letterMove x δ a k s).re = (letterMove x δ a k' s).re) :
    0 < Real.sin (Real.pi * Real.smoothTransition (3 * s - 1)) := by
  have hδ := h.pos a.1
  have hg := h.slide_pos a.1
  have hsub := letterMove_re_sub x δ a hk hk' s
  rw [hre, sub_self] at hsub
  set T := Real.smoothTransition (3 * s - 1) with hT
  have hT0 : 0 ≤ T := Real.smoothTransition.nonneg _
  have hT1 : T ≤ 1 := Real.smoothTransition.le_one _
  have hA0 := Real.smoothTransition.nonneg (3 * s)
  have hA1 := Real.smoothTransition.le_one (3 * s)
  have hB0 := Real.smoothTransition.nonneg (3 * s - 2)
  have hB1 := Real.smoothTransition.le_one (3 * s - 2)
  rcases eq_or_lt_of_le hT0 with h0 | h0
  · -- the half turn has not begun: the left point is on the left
    exfalso
    have hs : 3 * s - 1 ≤ 0 := by
      by_contra hc
      exact (Real.smoothTransition.pos_of_pos (not_le.1 hc)).ne' h0.symm
    have hB : Real.smoothTransition (3 * s - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [← h0, hB] at hsub
    simp only [mul_zero, Real.cos_zero] at hsub
    nlinarith
  · rcases eq_or_lt_of_le hT1 with h1 | h1
    · -- the half turn is over: the left point is on the right
      exfalso
      have hs : 1 ≤ 3 * s - 1 := by
        by_contra hc
        exact (Real.smoothTransition.lt_one_of_lt_one (not_le.1 hc)).ne h1
      have hA : Real.smoothTransition (3 * s) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      rw [h1, hA] at hsub
      simp only [mul_one, Real.cos_pi] at hsub
      nlinarith
    · exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
        (by nlinarith [Real.pi_pos])

end Letter

/-! ### Words that pass below -/

section PassesBelow

variable {N : ℕ} {x : Fin N → ℝ} {δ : Fin (N - 1) → ℝ}

/-- The word `W` *passes below* with respect to the colouring `c` of the places at its top: at
every letter whose two strands have different colours the strand of colour `true` passes at the
negative imaginary part, that is, it comes from the right at a generator and from the left at
the inverse of a generator.  The colours travel with the strands. -/
def PassesBelow : (Fin N → Bool) → List (Fin (N - 1) × Bool) → Prop
  | _, [] => True
  | c, a :: W =>
    (c ⟨a.1.val, Nat.lt_of_lt_pred a.1.isLt⟩ = c ⟨a.1.val + 1, Nat.add_lt_of_lt_sub a.1.isLt⟩ ∨
      (c ⟨a.1.val + 1, Nat.add_lt_of_lt_sub a.1.isLt⟩ = a.2 ∧
        c ⟨a.1.val, Nat.lt_of_lt_pred a.1.isLt⟩ = !a.2)) ∧
    PassesBelow (fun k => c (BraidGroup.adjSwap N a.1 k)) W

/-- **Strands of the first colour pass below.** In the path of a word that passes below with
respect to a colouring, a strand of colour `true` and a strand of colour `false` that have the
same real part at some depth have imaginary parts in this order. -/
theorem IsAdmissible.wordStrand_im_lt (h : IsAdmissible x δ) {c : Fin N → Bool}
    {W : List (Fin (N - 1) × Bool)} (hW : PassesBelow c W) {k k' : Fin N} (hk : c k = true)
    (hk' : c k' = false) (d : ℝ)
    (hre : (wordStrand x δ W k d).re = (wordStrand x δ W k' d).re) :
    (wordStrand x δ W k d).im < (wordStrand x δ W k' d).im := by
  have hkk' : k ≠ k' := fun he => by rw [he, hk'] at hk; exact Bool.false_ne_true hk
  induction W generalizing c k k' d with
  | nil =>
    exfalso
    simp only [wordStrand_nil, Complex.ofReal_re] at hre
    exact hkk' (h.strictMono.injective hre)
  | cons a W ih =>
    obtain ⟨hletter, hrest⟩ := hW
    rcases le_or_gt d 1 with hd | hd
    · rw [wordStrand_cons_of_le x δ a W k hd, wordStrand_cons_of_le x δ a W k' hd] at hre ⊢
      have hδ := h.pos a.1
      by_cases hmove : (k.val = a.1.val ∧ k'.val = a.1.val + 1) ∨
          (k'.val = a.1.val ∧ k.val = a.1.val + 1)
      · rcases hmove with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · -- the strand of colour `true` is on the left
          have hsin := h.sin_pos_of_letterMove_re_eq a h1 h2 hre
          have him := letterMove_im_sub x δ a h1 h2 d
          have hck : c ⟨a.1.val, Nat.lt_of_lt_pred a.1.isLt⟩ = true := by
            rw [← hk]; exact congrArg c (Fin.ext h1.symm)
          have hck' : c ⟨a.1.val + 1, Nat.add_lt_of_lt_sub a.1.isLt⟩ = false := by
            rw [← hk']; exact congrArg c (Fin.ext h2.symm)
          have ha : a.2 = false := by
            rcases hletter with he | ⟨he, -⟩
            · rw [hck, hck'] at he; exact absurd he (by simp)
            · rw [hck'] at he; exact he.symm
          rw [ha] at him
          simp only [cond_false] at him
          nlinarith [mul_pos hδ hsin]
        · -- the strand of colour `true` is on the right
          have hsin := h.sin_pos_of_letterMove_re_eq a h1 h2 hre.symm
          have him := letterMove_im_sub x δ a h1 h2 d
          have hck : c ⟨a.1.val + 1, Nat.add_lt_of_lt_sub a.1.isLt⟩ = true := by
            rw [← hk]; exact congrArg c (Fin.ext h2.symm)
          have hck' : c ⟨a.1.val, Nat.lt_of_lt_pred a.1.isLt⟩ = false := by
            rw [← hk']; exact congrArg c (Fin.ext h1.symm)
          have ha : a.2 = true := by
            rcases hletter with he | ⟨he, -⟩
            · rw [hck, hck'] at he; exact absurd he (by simp)
            · rw [hck] at he; exact he.symm
          rw [ha] at him
          simp only [cond_true, one_mul] at him
          nlinarith [mul_pos hδ hsin]
      · exact absurd hre (h.letterMove_re_ne a hkk' hmove d)
    · rw [wordStrand_cons_of_one_le x δ a W k hd.le,
        wordStrand_cons_of_one_le x δ a W k' hd.le] at hre ⊢
      refine ih hrest ?_ ?_ (d - 1) hre fun he => hkk' ((BraidGroup.adjSwap N a.1).injective he)
      · simpa only [adjSwap_adjSwap] using hk
      · simpa only [adjSwap_adjSwap] using hk'

end PassesBelow

/-! ### The plat word -/

section PlatWord

variable {n : ℕ}

/-- The plat word passes below for the colouring of the places by their parity: its strands
from the even places pass its strands from the odd places at the negative imaginary part. -/
theorem passesBelow_platWord (w : List (Fin (n - 1) × Bool)) :
    PassesBelow (fun k : Fin (2 * n) => decide (k.val % 2 = 0)) (platWord w) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    have hlt := a.1.isLt
    rw [platWord_cons]
    simp only [platLetter, List.cons_append, List.nil_append, PassesBelow]
    refine ⟨Or.inr ⟨?_, ?_⟩, Or.inl ?_, Or.inr ⟨?_, ?_⟩, ?_⟩
    · simp only [decide_eq_true_eq]; omega
    · simp only [Bool.not_true, decide_eq_false_iff_not]; omega
    · rw [decide_eq_decide]
      simp only [adjSwap_val]
      split_ifs <;> omega
    · rw [decide_eq_false_iff_not]
      simp only [adjSwap_val]
      split_ifs <;> omega
    · rw [Bool.not_false, decide_eq_true_eq]
      simp only [adjSwap_val]
      split_ifs <;> omega
    · have hc : (fun k : Fin (2 * n) => decide
          ((BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩
            (BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val, by omega⟩
              (BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩ k))).val % 2 = 0)) =
          fun k : Fin (2 * n) => decide (k.val % 2 = 0) := by
        funext k
        rw [decide_eq_decide]
        simp only [adjSwap_val]
        split_ifs <;> omega
      rw [hc]
      exact ih

/-- **In the path of a plat word the ascending strands pass below the descending ones.** Where
the strand from an even place at the bottom and the strand from an odd place at the bottom have
the same real part at some height, the first has the smaller imaginary part. -/
theorem IsAdmissible.wordPath_platWord_im_lt {x : Fin (2 * n) → ℝ} {δ : Fin (2 * n - 1) → ℝ}
    (h : IsAdmissible x δ) (w : List (Fin (n - 1) × Bool)) {j j' : Fin (2 * n)}
    (hj : j.val % 2 = 0) (hj' : j'.val % 2 = 1) (t : ℝ)
    (hre : (wordPath x δ (platWord w) j t).re = (wordPath x δ (platWord w) j' t).re) :
    (wordPath x δ (platWord w) j t).im < (wordPath x δ (platWord w) j' t).im := by
  refine h.wordStrand_im_lt (passesBelow_platWord w) ?_ ?_ _ hre
  · rw [decide_eq_true_eq, toPerm_platWord_mod_two, hj]
  · rw [decide_eq_false_iff_not, toPerm_platWord_mod_two, hj']
    omega

end PlatWord

end Kontsevich.Plat
