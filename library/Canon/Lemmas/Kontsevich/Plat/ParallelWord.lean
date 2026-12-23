import Canon.Lemmas.Kontsevich.Plat.PlatWord
import Canon.Lemmas.Kontsevich.Plat.WordPath
import Canon.Lemmas.Kontsevich.Plat.Segment

/-!
# The strands of a braid word against the path of its plat word

The geometric braid of a word `w` on `N` strands and the path with slides of its plat word on
`2 * N` places are compared at equal depths, a letter of `w` taking the time of its three
letters. The strand of `w` from the place `k` and the strand of the plat word from the even
place `2 * k` are never opposite: at every depth and for any two of them the difference of the
two strands of `w` and the difference of the two strands of the plat word have no vanishing
convex combination. This is what makes the straight line between the two paths a path of
configurations.

## Main statements

* `Kontsevich.Plat.IsAdmissible.strand_sub_wordStrand_platWord_ne`: the strands of `w` and the
  strands of its plat word from the even places are never opposite.
* `Kontsevich.Plat.IsAdmissible.wordStrand_platWord_odd_re_mem`: a strand of the plat word from
  an odd place stays, in the real part, between its place and the next place.
-/

namespace Kontsevich.Plat

open Braid LinkInvariance

/-! ### The turning angle -/

/-- In the first half of a half turn the cosine of the turning angle is positive. -/
theorem cos_turnAngle_pos (b : Bool) {v : ℝ} (hv : v < 1 / 2) : 0 < Real.cos (turnAngle b v) := by
  have h0 := Real.smoothTransition.nonneg v
  have h1 := Real.smoothTransition_lt_half hv
  have hpi := Real.pi_pos
  have key : 0 < Real.cos (Real.pi * Real.smoothTransition v) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  cases b
  · simpa [turnAngle] using key
  · simpa [turnAngle, Real.cos_neg] using key

/-- In the second half of a half turn the cosine of the turning angle is negative. -/
theorem cos_turnAngle_neg (b : Bool) {v : ℝ} (hv : 1 / 2 < v) : Real.cos (turnAngle b v) < 0 := by
  have h0 := Real.smoothTransition.le_one v
  have h1 := Real.half_lt_smoothTransition hv
  have hpi := Real.pi_pos
  have key : Real.cos (Real.pi * Real.smoothTransition v) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
  cases b
  · simpa [turnAngle] using key
  · simpa [turnAngle, Real.cos_neg] using key

/-- The sines of the turning angles of one letter at two times have the same sign. -/
theorem sin_turnAngle_mul_sin_turnAngle_nonneg (b : Bool) (v v' : ℝ) :
    0 ≤ Real.sin (turnAngle b v) * Real.sin (turnAngle b v') := by
  have hpi := Real.pi_pos
  have key : ∀ u : ℝ, 0 ≤ Real.sin (Real.pi * Real.smoothTransition u) := fun u =>
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg hpi.le (Real.smoothTransition.nonneg u))
      (by nlinarith [Real.smoothTransition.le_one u])
  cases b
  · simpa [turnAngle] using mul_nonneg (key v) (key v')
  · simpa [turnAngle, Real.sin_neg] using mul_nonneg (key v) (key v')

/-- Strictly inside a half turn the sine of the turning angle does not vanish. -/
theorem sin_turnAngle_ne_zero (b : Bool) {v : ℝ} (h0 : 0 < v) (h1 : v < 1) :
    Real.sin (turnAngle b v) ≠ 0 := by
  have hpi := Real.pi_pos
  have key : 0 < Real.sin (Real.pi * Real.smoothTransition v) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi (Real.smoothTransition.pos_of_pos h0))
      (by nlinarith [Real.smoothTransition.lt_one_of_lt_one h1])
  cases b
  · simpa [turnAngle] using key.ne'
  · simpa [turnAngle, Real.sin_neg] using key.ne'

/-- Two complex numbers, the first with nonzero imaginary part, the second nonzero with an
imaginary part of the same sign or zero, are not opposite: no convex combination of them
vanishes. -/
theorem convex_ne_zero_of_im_of_ne {d₀ d₁ : ℂ} (h0 : d₀.im ≠ 0) (h : 0 ≤ d₀.im * d₁.im)
    (h1 : d₁ ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • d₀ + b • d₁ ≠ 0 := by
  intro hz
  have him := congrArg Complex.im hz
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
  have h2 : a * d₀.im ^ 2 = 0 := by
    have h3 : 0 ≤ a * d₀.im ^ 2 := mul_nonneg ha (sq_nonneg _)
    have h4 : 0 ≤ b * (d₀.im * d₁.im) := mul_nonneg hb h
    have h5 : a * d₀.im ^ 2 + b * (d₀.im * d₁.im) = 0 := by linear_combination d₀.im * him
    linarith
  have ha0 : a = 0 := by
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h3) h0
  have hb1 : b = 1 := by linarith
  rw [ha0, hb1, zero_smul, zero_add, one_smul] at hz
  exact h1 hz

/-! ### General facts on paths with slides -/

section General

variable {n : ℕ} {x : Fin n → ℝ} {δ : Fin (n - 1) → ℝ}

/-- Down to the depth `w.length` a strand of the path of `w ++ w'` is a strand of the path of
`w`. -/
theorem wordStrand_append_of_le (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (w w' : List (Fin (n - 1) × Bool)) (k : Fin n) {t : ℝ} (ht : t ≤ w.length) :
    wordStrand x δ (w ++ w') k t = wordStrand x δ w k t := by
  induction w generalizing k t with
  | nil =>
    rw [List.nil_append, wordStrand_nil]
    exact wordStrand_of_nonpos x δ w' k (by simpa using ht)
  | cons a w ih =>
    rw [List.cons_append]
    rcases le_or_gt t 1 with h1 | h1
    · rw [wordStrand_cons_of_le x δ a _ k h1, wordStrand_cons_of_le x δ a _ k h1]
    · rw [wordStrand_cons_of_one_le x δ a _ k h1.le, wordStrand_cons_of_one_le x δ a _ k h1.le]
      apply ih
      rw [List.length_cons] at ht
      push_cast at ht
      linarith

/-- From the depth `w.length` on a strand of the path of `w ++ w'` is a strand of the path of
`w'`, moved down by `w.length`, that starts where the strand of `w` ends. -/
theorem wordStrand_append_of_ge (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (w w' : List (Fin (n - 1) × Bool)) (k : Fin n) {t : ℝ} (ht : (w.length : ℝ) ≤ t) :
    wordStrand x δ (w ++ w') k t = wordStrand x δ w' (strandPerm w k) (t - w.length) := by
  induction w generalizing k t with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons] at ht
    push_cast at ht
    have h1 : (1 : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) w.length]
    rw [List.cons_append, wordStrand_cons_of_one_le x δ a _ k h1, ih _ (by linarith),
      strandPerm_cons, Equiv.Perm.mul_apply, List.length_cons]
    congr 1
    push_cast
    ring

/-- A lower bound for the real part of a point during a letter: the base point of a place that
is not to the right of the point and, if the point starts at the right place of the letter, not
to the right of the left place of the letter. -/
theorem IsAdmissible.le_letterMove_re (h : IsAdmissible x δ) (a : Fin (n - 1) × Bool)
    {K J : Fin n} (hJK : J.val ≤ K.val) (hJ : K.val = a.1.val + 1 → J.val ≤ a.1.val) (s : ℝ) :
    x J ≤ (letterMove x δ a K s).re := by
  by_cases h1 : K.val = a.1.val
  · exact (h.strictMono.monotone (Fin.le_def.2 (by simp only; omega))).trans
      (h.letterMove_re_mem a (Or.inl h1) s).1
  · by_cases h2 : K.val = a.1.val + 1
    · exact (h.strictMono.monotone (Fin.le_def.2 (by simp only; omega))).trans
        (h.letterMove_re_mem a (Or.inr h2) s).1
    · rw [letterMove_other x δ a h1 h2, Complex.ofReal_re]
      exact h.strictMono.monotone (Fin.le_def.2 hJK)

/-- An upper bound for the real part of a point during a letter: the base point of a place that
is not to the left of the point and, if the point starts at the left place of the letter, not
to the left of the right place of the letter. -/
theorem IsAdmissible.letterMove_re_le (h : IsAdmissible x δ) (a : Fin (n - 1) × Bool)
    {K J : Fin n} (hKJ : K.val ≤ J.val) (hJ : K.val = a.1.val → a.1.val + 1 ≤ J.val) (s : ℝ) :
    (letterMove x δ a K s).re ≤ x J := by
  by_cases h1 : K.val = a.1.val
  · exact (h.letterMove_re_mem a (Or.inl h1) s).2.trans
      (h.strictMono.monotone (Fin.le_def.2 (by simp only; omega)))
  · by_cases h2 : K.val = a.1.val + 1
    · exact (h.letterMove_re_mem a (Or.inr h2) s).2.trans
        (h.strictMono.monotone (Fin.le_def.2 (by simp only; omega)))
    · rw [letterMove_other x δ a h1 h2, Complex.ofReal_re]
      exact h.strictMono.monotone (Fin.le_def.2 hKJ)

/-- A strand that starts at a place where no letter of the word acts does not move. -/
theorem wordStrand_of_forall_ne (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (u : List (Fin (n - 1) × Bool)) {K : Fin n}
    (hu : ∀ a ∈ u, K.val ≠ a.1.val ∧ K.val ≠ a.1.val + 1) (t : ℝ) :
    wordStrand x δ u K t = (x K : ℂ) := by
  induction u generalizing t with
  | nil => rfl
  | cons a u ih =>
    have ha := hu a List.mem_cons_self
    have hK : BraidGroup.adjSwap n a.1 K = K := Fin.ext (adjSwap_val_other a.1 ha.1 ha.2)
    rcases le_or_gt t 1 with ht | ht
    · rw [wordStrand_cons_of_le x δ a u K ht, letterMove_other x δ a ha.1 ha.2]
    · rw [wordStrand_cons_of_one_le x δ a u K ht.le, hK]
      exact ih (fun a' ha' => hu a' (List.mem_cons_of_mem a ha')) _

/-- If every letter of a word is at one of the places `p`, `p + 1`, then the strands that start
at the places `p`, `p + 1`, `p + 2` stay, in the real part, between the base points of `p` and
of `p + 2`. -/
theorem IsAdmissible.wordStrand_re_mem_of_forall (h : IsAdmissible x δ) {p : ℕ}
    (u : List (Fin (n - 1) × Bool)) (hu : ∀ a ∈ u, p ≤ a.1.val ∧ a.1.val ≤ p + 1) {K : Fin n}
    (hK1 : p ≤ K.val) (hK2 : K.val ≤ p + 2) (t : ℝ) (J : Fin n) :
    (J.val ≤ p → x J ≤ (wordStrand x δ u K t).re) ∧
      (p + 2 ≤ J.val → (wordStrand x δ u K t).re ≤ x J) := by
  induction u generalizing K t with
  | nil =>
    rw [wordStrand_nil, Complex.ofReal_re]
    exact ⟨fun hJ => h.strictMono.monotone (Fin.le_def.2 (hJ.trans hK1)),
      fun hJ => h.strictMono.monotone (Fin.le_def.2 (hK2.trans hJ))⟩
  | cons a u ih =>
    have ha := hu a List.mem_cons_self
    rcases le_or_gt t 1 with ht | ht
    · rw [wordStrand_cons_of_le x δ a u K ht]
      exact ⟨fun hJ => h.le_letterMove_re a (by omega) (by omega) t,
        fun hJ => h.letterMove_re_le a (by omega) (by omega) t⟩
    · rw [wordStrand_cons_of_one_le x δ a u K ht.le]
      have hv := adjSwap_val a.1 K
      exact ih (fun a' ha' => hu a' (List.mem_cons_of_mem a ha'))
        (by rw [hv]; split_ifs <;> omega) (by rw [hv]; split_ifs <;> omega) _

end General

/-! ### A letter between two opposite letters at the next place -/

section Triple

variable {n : ℕ} {x : Fin n → ℝ} {δ : Fin (n - 1) → ℝ}

/-- The path of a word of three letters: the move of the first letter down to the depth `1`,
of the second down to the depth `2`, and of the third from there on. -/
theorem wordStrand_three (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (p₁ p₂ p₃ : Fin (n - 1))
    (b₁ b₂ b₃ : Bool) (k : Fin n) (t : ℝ) :
    wordStrand x δ [(p₁, b₁), (p₂, b₂), (p₃, b₃)] k t =
      if t ≤ 1 then letterMove x δ (p₁, b₁) k t
      else if t ≤ 2 then letterMove x δ (p₂, b₂) (BraidGroup.adjSwap n p₁ k) (t - 1)
      else letterMove x δ (p₃, b₃)
        (BraidGroup.adjSwap n p₂ (BraidGroup.adjSwap n p₁ k)) (t - 2) := by
  split_ifs with h1 h2
  · exact wordStrand_cons_of_le x δ (p₁, b₁) _ k h1
  · rw [wordStrand_cons_of_one_le x δ (p₁, b₁) _ k (not_le.1 h1).le,
      wordStrand_cons_of_le x δ (p₂, b₂) _ _ (by linarith)]
  · rw [wordStrand_cons_of_one_le x δ (p₁, b₁) _ k (not_le.1 h1).le,
      wordStrand_cons_of_one_le x δ (p₂, b₂) _ _ (by linarith [not_le.1 h2]),
      wordStrand_cons_eq_add, wordStrand_nil, sub_self, add_zero]
    congr 1
    ring

variable {p q : Fin (n - 1)}

/-- In the path of the letters `(p + 1, true)`, `(p, b)`, `(p + 1, false)` the strand from the
place `p + 1` stays, in the real part, to the right of the base point of its place. -/
theorem IsAdmissible.le_wordStrand_triple_re (h : IsAdmissible x δ) (hq : q.val = p.val + 1)
    (b : Bool) {K J : Fin n} (hK : K.val = p.val + 1) (hJ : J.val ≤ p.val + 1) (t : ℝ) :
    x J ≤ (wordStrand x δ [(q, true), (p, b), (q, false)] K t).re := by
  have h1 : (BraidGroup.adjSwap n q K).val = p.val + 2 := by
    rw [adjSwap_val_left q (by omega)]
    omega
  have h2 : (BraidGroup.adjSwap n p (BraidGroup.adjSwap n q K)).val = p.val + 2 := by
    rw [adjSwap_val_other p (by omega) (by omega), h1]
  rw [wordStrand_three]
  split_ifs
  · exact h.le_letterMove_re _ (by omega) (by simp only; omega) _
  · exact h.le_letterMove_re _ (by omega) (by simp only; omega) _
  · exact h.le_letterMove_re _ (by omega) (by simp only; omega) _

/-- In the path of the letters `(p + 1, true)`, `(p, b)`, `(p + 1, false)`, up to the end of the
slide of the middle letter the strand from the place `p + 2` is to the right of the strand from
the place `p`. -/
theorem IsAdmissible.wordStrand_triple_sub_re_pos (h : IsAdmissible x δ)
    (hq : q.val = p.val + 1) (b : Bool) {K K' : Fin n} (hK : K.val = p.val)
    (hK' : K'.val = p.val + 2) {t : ℝ} (ht : t ≤ 4 / 3) :
    0 < (wordStrand x δ [(q, true), (p, b), (q, false)] K' t -
      wordStrand x δ [(q, true), (p, b), (q, false)] K t).re := by
  have h1 : (BraidGroup.adjSwap n q K).val = p.val := by
    rw [adjSwap_val_other q (by omega) (by omega), hK]
  have h1' : (BraidGroup.adjSwap n q K').val = p.val + 1 := by
    rw [adjSwap_val_right q (by omega)]
    omega
  rw [wordStrand_three, wordStrand_three, Complex.sub_re]
  split_ifs with ht1 ht2
  · rw [letterMove_other x δ (q, true) (k := K) (by simp only; omega) (by simp only; omega),
      Complex.ofReal_re]
    have h3 := (h.letterMove_re_mem (q, true) (k := K') (Or.inr (by simp only; omega)) t).1
    have h4 : x K < x ⟨q.val, Nat.lt_of_lt_pred q.isLt⟩ :=
      h.strictMono (Fin.lt_def.2 (by simp only; omega))
    linarith
  · have h3 := letterMove_left_sub_right x δ (p, b) (k := BraidGroup.adjSwap n q K)
      (k' := BraidGroup.adjSwap n q K') h1 h1' (t - 1)
    have h4 : (letterMove x δ (p, b) (BraidGroup.adjSwap n q K') (t - 1)).re -
        (letterMove x δ (p, b) (BraidGroup.adjSwap n q K) (t - 1)).re =
          (1 - Real.smoothTransition (3 * (t - 1))) * slideLength x δ p + 2 * δ p := by
      have h5 := congrArg Complex.re h3
      rw [Real.smoothTransition.zero_of_nonpos (by linarith : 3 * (t - 1) - 2 ≤ 0),
        exp_turnAngle_of_nonpos _ (by linarith : 3 * (t - 1) - 1 ≤ 0)] at h5
      simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.ofReal_zero, sub_zero,
        mul_zero, mul_one, Complex.re_ofNat, Complex.im_ofNat] at h5
      linarith
    rw [h4]
    have h6 := Real.smoothTransition.le_one (3 * (t - 1))
    nlinarith [h.slide_pos p, h.pos p]
  · linarith

/-- In the path of the letters `(p + 1, true)`, `(p, b)`, `(p + 1, false)`, during the half
turn of the middle letter the difference of the strands from the places `p + 2` and `p` is
`2 * δ p` times the exponential of the turning angle. -/
theorem wordStrand_triple_sub_of_mem (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (hq : q.val = p.val + 1) (b : Bool) {K K' : Fin n} (hK : K.val = p.val)
    (hK' : K'.val = p.val + 2) {t : ℝ} (ht1 : 4 / 3 ≤ t) (ht2 : t ≤ 5 / 3) :
    wordStrand x δ [(q, true), (p, b), (q, false)] K' t -
      wordStrand x δ [(q, true), (p, b), (q, false)] K t =
        2 * (δ p : ℂ) * Complex.exp (turnAngle b (3 * t - 4) * Complex.I) := by
  have h1 : (BraidGroup.adjSwap n q K).val = p.val := by
    rw [adjSwap_val_other q (by omega) (by omega), hK]
  have h1' : (BraidGroup.adjSwap n q K').val = p.val + 1 := by
    rw [adjSwap_val_right q (by omega)]
    omega
  rw [wordStrand_three, wordStrand_three, if_neg (by linarith), if_pos (by linarith),
    if_neg (by linarith), if_pos (by linarith)]
  have h3 := letterMove_left_sub_right_of_mem x δ (p, b) (k := BraidGroup.adjSwap n q K)
    (k' := BraidGroup.adjSwap n q K') h1 h1' (s := t - 1) (by linarith) (by linarith)
  have h4 : 3 * (t - 1) - 1 = 3 * t - 4 := by ring
  rw [h4] at h3
  linear_combination -h3

/-- In the path of the letters `(p + 1, true)`, `(p, b)`, `(p + 1, false)`, from the end of the
half turn of the middle letter on the strand from the place `p + 2` is to the left of the strand
from the place `p`. -/
theorem IsAdmissible.wordStrand_triple_sub_re_neg (h : IsAdmissible x δ)
    (hq : q.val = p.val + 1) (b : Bool) {K K' : Fin n} (hK : K.val = p.val)
    (hK' : K'.val = p.val + 2) {t : ℝ} (ht : 5 / 3 ≤ t) :
    (wordStrand x δ [(q, true), (p, b), (q, false)] K' t -
      wordStrand x δ [(q, true), (p, b), (q, false)] K t).re < 0 := by
  have h1 : (BraidGroup.adjSwap n q K).val = p.val := by
    rw [adjSwap_val_other q (by omega) (by omega), hK]
  have h1' : (BraidGroup.adjSwap n q K').val = p.val + 1 := by
    rw [adjSwap_val_right q (by omega)]
    omega
  have h2 : (BraidGroup.adjSwap n p (BraidGroup.adjSwap n q K)).val = p.val + 1 :=
    adjSwap_val_left p h1
  have h2' : (BraidGroup.adjSwap n p (BraidGroup.adjSwap n q K')).val = p.val :=
    adjSwap_val_right p h1'
  rw [wordStrand_three, wordStrand_three, Complex.sub_re]
  split_ifs with ht1 ht2
  · linarith
  · have h3 := letterMove_left_sub_right x δ (p, b) (k := BraidGroup.adjSwap n q K)
      (k' := BraidGroup.adjSwap n q K') h1 h1' (t - 1)
    have h4 : (letterMove x δ (p, b) (BraidGroup.adjSwap n q K') (t - 1)).re -
        (letterMove x δ (p, b) (BraidGroup.adjSwap n q K) (t - 1)).re =
          -(Real.smoothTransition (3 * (t - 1) - 2) * slideLength x δ p) - 2 * δ p := by
      have h5 := congrArg Complex.re h3
      rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * (t - 1)),
        exp_turnAngle_of_one_le _ (by linarith : 1 ≤ 3 * (t - 1) - 1)] at h5
      simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.ofReal_one, sub_zero, Complex.neg_im,
        Complex.one_im, neg_zero, mul_zero, Complex.re_ofNat, Complex.im_ofNat] at h5
      linarith
    rw [h4]
    have h6 := Real.smoothTransition.nonneg (3 * (t - 1) - 2)
    nlinarith [h.slide_pos p, h.pos p]
  · rw [letterMove_other x δ (q, false)
      (k := BraidGroup.adjSwap n p (BraidGroup.adjSwap n q K')) (by simp only; omega)
      (by simp only; omega), Complex.ofReal_re]
    have h3 := (h.letterMove_re_mem (q, false)
      (k := BraidGroup.adjSwap n p (BraidGroup.adjSwap n q K))
      (Or.inl (by simp only; omega)) (t - 2)).1
    have h4 : x (BraidGroup.adjSwap n p (BraidGroup.adjSwap n q K')) <
        x ⟨q.val, Nat.lt_of_lt_pred q.isLt⟩ :=
      h.strictMono (Fin.lt_def.2 (by simp only; omega))
    linarith

end Triple

/-! ### The strands of a word against the path of its plat word -/

section Plat

variable {N : ℕ} {x : Fin (2 * N) → ℝ} {δ : Fin (2 * N - 1) → ℝ}

/-- The difference of the two turning points of a letter is the exponential of the turning
angle. -/
theorem halfTurn_right_sub_left (a : Fin (N - 1) × Bool) {k k' : Fin N} (hk : k.val = a.1.val)
    (hk' : k'.val = a.1.val + 1) (v : ℝ) :
    halfTurn a k' v - halfTurn a k v = Complex.exp (turnAngle a.2 v * Complex.I) := by
  rw [halfTurn_left a hk, halfTurn_right a hk']
  ring

/-- During a half turn two points that are not the two turning points keep the order of their
real parts. -/
theorem halfTurn_re_lt (a : Fin (N - 1) × Bool) {k k' : Fin N} (hlt : k.val < k'.val)
    (hne : ¬(k.val = a.1.val ∧ k'.val = a.1.val + 1)) (v : ℝ) :
    (halfTurn a k v).re < (halfTurn a k' v).re := by
  by_cases hk : k.val = a.1.val ∨ k.val = a.1.val + 1
  · have h1 : (halfTurn a k v).re ≤ a.1.val + 1 := by
      rcases hk with hk | hk
      · exact (halfTurn_left_re a hk v).2
      · exact (halfTurn_right_re a hk v).2
    rw [halfTurn_other a (k := k') (by omega) (by omega), Complex.natCast_re]
    have h2 : (a.1.val : ℝ) + 1 < k'.val := by exact_mod_cast (by omega : a.1.val + 1 < k'.val)
    linarith
  · rw [halfTurn_other a (k := k) (by omega) (by omega), Complex.natCast_re]
    by_cases hk' : k'.val = a.1.val ∨ k'.val = a.1.val + 1
    · have h1 : (a.1.val : ℝ) ≤ (halfTurn a k' v).re := by
        rcases hk' with hk' | hk'
        · exact (halfTurn_left_re a hk' v).1
        · exact (halfTurn_right_re a hk' v).1
      have h2 : (k.val : ℝ) < a.1.val := by exact_mod_cast (by omega : k.val < a.1.val)
      linarith
    · rw [halfTurn_other a (k := k') (by omega) (by omega), Complex.natCast_re]
      exact_mod_cast hlt

/-- The letters of the plat word of a letter `(m, b)` are at the places `2 * m` and
`2 * m + 1`. -/
theorem val_of_mem_platLetter {a : Fin (N - 1) × Bool} {l : Fin (2 * N - 1) × Bool}
    (hl : l ∈ platLetter a) : l.1.val = 2 * a.1.val ∨ l.1.val = 2 * a.1.val + 1 := by
  simp only [platLetter, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> simp

/-- During the three letters of a letter two strands from even places that are not the two
turning strands keep the order of their real parts. -/
theorem IsAdmissible.wordStrand_platLetter_re_lt (h : IsAdmissible x δ) (a : Fin (N - 1) × Bool)
    {k k' : Fin N} (hlt : k.val < k'.val) (hne : ¬(k.val = a.1.val ∧ k'.val = a.1.val + 1))
    {K K' : Fin (2 * N)} (hK : K.val = 2 * k.val) (hK' : K'.val = 2 * k'.val) (t : ℝ) :
    (wordStrand x δ (platLetter a) K t).re < (wordStrand x δ (platLetter a) K' t).re := by
  have hm := a.1.isLt
  have htrap : ∀ l ∈ platLetter a, 2 * a.1.val ≤ l.1.val ∧ l.1.val ≤ 2 * a.1.val + 1 :=
    fun l hl => by have := val_of_mem_platLetter hl; omega
  have hfix : ∀ J : Fin (2 * N), J.val < 2 * a.1.val ∨ 2 * a.1.val + 2 < J.val → ∀ l ∈ platLetter a,
      J.val ≠ l.1.val ∧ J.val ≠ l.1.val + 1 :=
    fun J hJ l hl => by have := val_of_mem_platLetter hl; omega
  by_cases hk : k.val = a.1.val ∨ k.val = a.1.val + 1
  · have h1 := (h.wordStrand_re_mem_of_forall (platLetter a) htrap (K := K) (by omega)
      (by omega) t ⟨2 * a.1.val + 2, by omega⟩).2 le_rfl
    rw [wordStrand_of_forall_ne x δ (platLetter a) (hfix K' (by omega)), Complex.ofReal_re]
    exact h1.trans_lt (h.strictMono (Fin.lt_def.2 (by simp only; omega)))
  · rw [wordStrand_of_forall_ne x δ (platLetter a) (hfix K (by omega)), Complex.ofReal_re]
    by_cases hk' : k'.val = a.1.val ∨ k'.val = a.1.val + 1
    · have h1 := (h.wordStrand_re_mem_of_forall (platLetter a) htrap (K := K') (by omega)
        (by omega) t ⟨2 * a.1.val, by omega⟩).1 le_rfl
      exact (h.strictMono (Fin.lt_def.2 (by simp only; omega))).trans_le h1
    · rw [wordStrand_of_forall_ne x δ (platLetter a) (hfix K' (by omega)), Complex.ofReal_re]
      exact h.strictMono (Fin.lt_def.2 (by omega))

/-- **A letter against its three letters.** At every time the difference of two points of a
half turn and the difference of the corresponding strands from the even places in the path of
the three letters of the plat word, run three times as fast, are not opposite. -/
theorem IsAdmissible.halfTurn_sub_wordStrand_platLetter_ne (h : IsAdmissible x δ)
    (a : Fin (N - 1) × Bool) {k k' : Fin N} (hkk : k ≠ k') {K K' : Fin (2 * N)}
    (hK : K.val = 2 * k.val) (hK' : K'.val = 2 * k'.val) (v : ℝ) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    α • (halfTurn a k v - halfTurn a k' v) +
      β • (wordStrand x δ (platLetter a) K (3 * v) -
        wordStrand x δ (platLetter a) K' (3 * v)) ≠ 0 := by
  wlog hlt : k.val < k'.val generalizing k k' K K'
  · have hlt' : k'.val < k.val := by have := Fin.val_ne_of_ne hkk; omega
    have key := this hkk.symm hK' hK hlt'
    intro h0
    apply key
    rw [← neg_sub (halfTurn a k v), ← neg_sub (wordStrand x δ (platLetter a) K (3 * v)),
      smul_neg, smul_neg, ← neg_add, h0, neg_zero]
  by_cases hpair : k.val = a.1.val ∧ k'.val = a.1.val + 1
  · obtain ⟨hk, hk'⟩ := hpair
    have hm := a.1.isLt
    have hL := halfTurn_right_sub_left a hk hk' v
    have hq : (⟨2 * a.1.val + 1, by omega⟩ : Fin (2 * N - 1)).val =
        (⟨2 * a.1.val, by omega⟩ : Fin (2 * N - 1)).val + 1 := rfl
    have hKp : K.val = (⟨2 * a.1.val, by omega⟩ : Fin (2 * N - 1)).val := by
      simp only
      omega
    have hKp' : K'.val = (⟨2 * a.1.val, by omega⟩ : Fin (2 * N - 1)).val + 2 := by
      simp only
      omega
    have e1 : halfTurn a k v - halfTurn a k' v =
        -Complex.exp (turnAngle a.2 v * Complex.I) := by rw [← hL, neg_sub]
    rcases le_total (3 * v) (4 / 3) with hv | hv
    · have hD : 0 < (wordStrand x δ (platLetter a) K' (3 * v) -
          wordStrand x δ (platLetter a) K (3 * v)).re :=
        h.wordStrand_triple_sub_re_pos hq a.2 hKp hKp' hv
      refine convex_ne_zero_of_re ?_ hα hβ hαβ
      rw [e1, ← neg_sub (wordStrand x δ (platLetter a) K' (3 * v)), Complex.neg_re,
        Complex.neg_re, neg_mul_neg, Complex.exp_ofReal_mul_I_re]
      exact mul_pos (cos_turnAngle_pos a.2 (by linarith)) hD
    · rcases le_total (3 * v) (5 / 3) with hv' | hv'
      · have hD : wordStrand x δ (platLetter a) K' (3 * v) -
            wordStrand x δ (platLetter a) K (3 * v) =
              2 * (δ ⟨2 * a.1.val, by omega⟩ : ℂ) *
                Complex.exp (turnAngle a.2 (3 * (3 * v) - 4) * Complex.I) :=
          wordStrand_triple_sub_of_mem x δ hq a.2 hKp hKp' hv hv'
        have hδ := h.pos ⟨2 * a.1.val, by omega⟩
        have e2 : wordStrand x δ (platLetter a) K (3 * v) -
            wordStrand x δ (platLetter a) K' (3 * v) =
              -(((2 * δ ⟨2 * a.1.val, by omega⟩ : ℝ) : ℂ) *
                Complex.exp (turnAngle a.2 (3 * (3 * v) - 4) * Complex.I)) := by
          rw [← neg_sub, hD]
          push_cast
          ring
        refine convex_ne_zero_of_im_of_ne ?_ ?_ ?_ hα hβ hαβ
        · rw [e1, Complex.neg_im, Complex.exp_ofReal_mul_I_im, neg_ne_zero]
          exact sin_turnAngle_ne_zero a.2 (by linarith) (by linarith)
        · rw [e1, e2, Complex.neg_im, Complex.neg_im, neg_mul_neg, Complex.im_ofReal_mul,
            Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
          have h1 := sin_turnAngle_mul_sin_turnAngle_nonneg a.2 v (3 * (3 * v) - 4)
          nlinarith
        · rw [e2, neg_ne_zero]
          exact mul_ne_zero (by exact_mod_cast (mul_pos two_pos hδ).ne')
            (Complex.exp_ne_zero _)
      · have hD : (wordStrand x δ (platLetter a) K' (3 * v) -
            wordStrand x δ (platLetter a) K (3 * v)).re < 0 :=
          h.wordStrand_triple_sub_re_neg hq a.2 hKp hKp' hv'
        refine convex_ne_zero_of_re ?_ hα hβ hαβ
        rw [e1, ← neg_sub (wordStrand x δ (platLetter a) K' (3 * v)), Complex.neg_re,
          Complex.neg_re, neg_mul_neg, Complex.exp_ofReal_mul_I_re]
        exact mul_pos_of_neg_of_neg (cos_turnAngle_neg a.2 (by linarith)) hD
  · have h1 := halfTurn_re_lt a hlt hpair v
    have h2 := h.wordStrand_platLetter_re_lt a hlt hpair hK hK' (3 * v)
    refine convex_ne_zero_of_re ?_ hα hβ hαβ
    rw [Complex.sub_re, Complex.sub_re]
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- **A word against its plat word.** At every depth the difference of two strands of the
geometric braid of a word and the difference of the corresponding strands from the even places
in the path of its plat word, run three times as fast, are not opposite: no convex combination
of the two differences vanishes. -/
theorem IsAdmissible.strand_sub_wordStrand_platWord_ne (h : IsAdmissible x δ)
    (w : List (Fin (N - 1) × Bool)) {k k' : Fin N} (hkk : k ≠ k') {K K' : Fin (2 * N)}
    (hK : K.val = 2 * k.val) (hK' : K'.val = 2 * k'.val) (d : ℝ) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    α • (strand w k d - strand w k' d) +
      β • (wordStrand x δ (platWord w) K (3 * d) -
        wordStrand x δ (platWord w) K' (3 * d)) ≠ 0 := by
  induction w generalizing k k' K K' d with
  | nil =>
    rw [strand_nil, strand_nil, platWord_nil, wordStrand_nil, wordStrand_nil]
    refine convex_ne_zero_of_re ?_ hα hβ hαβ
    simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hkk) with hlt | hlt
    · have h1 : (k.val : ℝ) < k'.val := by exact_mod_cast hlt
      have h2 : x K < x K' := h.strictMono (Fin.lt_def.2 (by omega))
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have h1 : (k'.val : ℝ) < k.val := by exact_mod_cast hlt
      have h2 : x K' < x K := h.strictMono (Fin.lt_def.2 (by omega))
      exact mul_pos (by linarith) (by linarith)
  | cons a w ih =>
    have hlen : ((platLetter a).length : ℝ) = 3 := by simp [platLetter]
    rw [platWord_cons]
    rcases le_or_gt d 1 with hd | hd
    · rw [strand_cons_of_le a w k hd, strand_cons_of_le a w k' hd,
        wordStrand_append_of_le x δ _ _ K (by rw [hlen]; linarith),
        wordStrand_append_of_le x δ _ _ K' (by rw [hlen]; linarith)]
      exact h.halfTurn_sub_wordStrand_platLetter_ne a hkk hK hK' d hα hβ hαβ
    · rw [strand_cons_of_one_le a w k hd.le, strand_cons_of_one_le a w k' hd.le,
        wordStrand_append_of_ge x δ _ _ K (by rw [hlen]; linarith),
        wordStrand_append_of_ge x δ _ _ K' (by rw [hlen]; linarith), hlen,
        show 3 * d - 3 = 3 * (d - 1) by ring]
      exact ih ((BraidGroup.adjSwap N a.1).injective.ne hkk) (strandPerm_platLetter_even a k hK)
        (strandPerm_platLetter_even a k' hK') (d - 1)

/-- During the three letters of a letter a strand from an odd place stays, in the real part,
between the base point of its place and the base point of the next place. -/
theorem IsAdmissible.wordStrand_platLetter_odd_re_mem (h : IsAdmissible x δ)
    (a : Fin (N - 1) × Bool) {K : Fin (2 * N)} (hK : K.val % 2 = 1) (t : ℝ) (J : Fin (2 * N)) :
    (J.val ≤ K.val → x J ≤ (wordStrand x δ (platLetter a) K t).re) ∧
      (K.val < J.val → (wordStrand x δ (platLetter a) K t).re ≤ x J) := by
  have hm := a.1.isLt
  by_cases hKm : K.val = 2 * a.1.val + 1
  · constructor
    · intro hJ
      exact h.le_wordStrand_triple_re (p := ⟨2 * a.1.val, by omega⟩)
        (q := ⟨2 * a.1.val + 1, by omega⟩) rfl a.2 hKm (by simp only; omega) t
    · intro hJ
      exact (h.wordStrand_re_mem_of_forall (p := 2 * a.1.val) (platLetter a)
        (fun l hl => by have := val_of_mem_platLetter hl; omega) (K := K) (by omega) (by omega)
        t J).2 (by omega)
  · rw [wordStrand_of_forall_ne x δ (platLetter a)
      (fun l hl => by have := val_of_mem_platLetter hl; omega), Complex.ofReal_re]
    exact ⟨fun hJ => h.strictMono.monotone (Fin.le_def.2 hJ),
      fun hJ => h.strictMono.monotone (Fin.le_def.2 hJ.le)⟩

/-- In the path of a plat word a strand from an odd place stays, in the real part, between the
base point of its place and the base point of the next place. -/
theorem IsAdmissible.wordStrand_platWord_odd_re_mem (h : IsAdmissible x δ)
    (w : List (Fin (N - 1) × Bool)) {K : Fin (2 * N)} (hK : K.val % 2 = 1) (t : ℝ)
    (J : Fin (2 * N)) :
    (J.val ≤ K.val → x J ≤ (wordStrand x δ (platWord w) K t).re) ∧
      (K.val < J.val → (wordStrand x δ (platWord w) K t).re ≤ x J) := by
  induction w generalizing t with
  | nil =>
    rw [platWord_nil, wordStrand_nil, Complex.ofReal_re]
    exact ⟨fun hJ => h.strictMono.monotone (Fin.le_def.2 hJ),
      fun hJ => h.strictMono.monotone (Fin.le_def.2 hJ.le)⟩
  | cons a w ih =>
    have hlen : ((platLetter a).length : ℝ) = 3 := by simp [platLetter]
    rw [platWord_cons]
    rcases le_total t 3 with ht | ht
    · rw [wordStrand_append_of_le x δ _ _ K (by rw [hlen]; exact ht)]
      exact h.wordStrand_platLetter_odd_re_mem a hK t J
    · rw [wordStrand_append_of_ge x δ _ _ K (by rw [hlen]; exact ht),
        strandPerm_platLetter_odd a hK]
      exact ih _

end Plat

end Kontsevich.Plat
