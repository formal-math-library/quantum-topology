import Canon.Lemmas.JonesApproximation.PlatFormula.Main
import Canon.Lemmas.JonesApproximation.ShortAnswer
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Codes of braid words and short answers

Two facts about the strings of the approximation problem for the Jones polynomial of a plat
closure: the code of a braid word determines the word, and every instance has an answer whose
length is bounded by a polynomial in the length of the code of the instance.

## Main statements

* `JonesApproximation.wordCode_eq_wordCode`: two braid words with the same code have the same
  number of strands and are equal.
* `JonesApproximation.norm_eval₂_jones_platClosure_le`: the value of the Jones polynomial of
  the plat closure of a word on `2n` strands has absolute value at most `d ^ (n - 1)`,
  `d = 2 cos(π/k)`.
* `JonesApproximation.exists_polynomial_short_answer`: for every positive constant `c₀` there is
  a polynomial `B₀` such that every braid word has a string of length at most `B₀` of the length
  of its code that writes a number inside the window `(1 / c₀) |d| ^ (3n) / N` around the value
  of the Jones polynomial of its plat closure.
-/

namespace JonesApproximation

open JonesRep

/-- A run of bits `true` closed by a bit `false` at the head of a string determines its length
and the rest of the string. -/
theorem wordCode.replicate_append_false_cons_inj {a b : ℕ} {x y : List Bool}
    (h : List.replicate a true ++ false :: x = List.replicate b true ++ false :: y) :
    a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨rfl, List.tail_eq_of_cons_eq h⟩
    | succ b => exact absurd (List.head_eq_of_cons_eq h) (by decide)
  | succ a ih =>
    cases b with
    | zero => exact absurd (List.head_eq_of_cons_eq h) (by decide)
    | succ b =>
      obtain ⟨h1, h2⟩ := ih (List.tail_eq_of_cons_eq h)
      exact ⟨congrArg Nat.succ h1, h2⟩

/-- The unary code of a list of numbers that begins with `k`. -/
theorem wordCode.unaryCode_cons_eq (k : ℕ) (l : List ℕ) :
    wordCode.unaryCode (k :: l) = List.replicate k true ++ false :: wordCode.unaryCode l := by
  simp [wordCode.unaryCode]

/-- Two lists of numbers with the same unary code are equal. -/
theorem wordCode.unaryCode_inj {l l' : List ℕ} :
    wordCode.unaryCode l = wordCode.unaryCode l' ↔ l = l' := by
  refine ⟨fun h => ?_, fun h => congrArg _ h⟩
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons k l' =>
      rw [wordCode.unaryCode_cons_eq] at h
      have h1 := congrArg List.length h
      simp [wordCode.unaryCode] at h1
  | cons k l ih =>
    cases l' with
    | nil =>
      rw [wordCode.unaryCode_cons_eq] at h
      have h1 := congrArg List.length h
      simp [wordCode.unaryCode] at h1
    | cons k' l' =>
      rw [wordCode.unaryCode_cons_eq, wordCode.unaryCode_cons_eq] at h
      obtain ⟨h1, h2⟩ := wordCode.replicate_append_false_cons_inj h
      rw [h1, ih h2]

/-- Two braid words on the same number of strands whose letters are written by the same numbers
are equal. -/
theorem wordCode.wordNumbers_inj {n : ℕ} {w w' : List (Fin (2 * n - 1) × Bool)} :
    wordCode.wordNumbers w = wordCode.wordNumbers w' ↔ w = w' := by
  refine ⟨fun h => ?_, fun h => congrArg _ h⟩
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => rfl
    | cons x w' => simp [wordCode.wordNumbers] at h
  | cons x w ih =>
    cases w' with
    | nil => simp [wordCode.wordNumbers] at h
    | cons x' w' =>
      have e : ∀ (y : Fin (2 * n - 1) × Bool) (v : List (Fin (2 * n - 1) × Bool)),
          wordCode.wordNumbers (y :: v) = y.1.val :: y.2.toNat :: wordCode.wordNumbers v :=
        fun y v => by simp [wordCode.wordNumbers]
      rw [e, e] at h
      have h1 : x.1.val = x'.1.val := List.head_eq_of_cons_eq h
      have h2 : x.2.toNat = x'.2.toNat := List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq h)
      have h3 := List.tail_eq_of_cons_eq (List.tail_eq_of_cons_eq h)
      have hx : x = x' := by
        refine Prod.ext (Fin.ext h1) ?_
        revert h2
        cases x.2 <;> cases x'.2 <;> simp
      rw [hx, ih h3]

/-- **The code of a braid word determines the word.** Two braid words with the same code have
the same number of strands and the same letters. -/
theorem wordCode_eq_wordCode {n n' : ℕ} {w : List (Fin (2 * n - 1) × Bool)}
    {w' : List (Fin (2 * n' - 1) × Bool)} (h : wordCode n w = wordCode n' w') :
    ∃ hn : n = n', w = hn ▸ w' := by
  unfold wordCode at h
  have h' := wordCode.unaryCode_inj.1 h
  have hn : n = n' := List.head_eq_of_cons_eq h'
  subst hn
  refine ⟨rfl, wordCode.wordNumbers_inj.1 ?_⟩
  exact List.tail_eq_of_cons_eq (List.tail_eq_of_cons_eq h')

/-- The code of a braid word on `2n` strands has at least `n + 2` bits. -/
theorem add_two_le_length_wordCode (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) :
    n + 2 ≤ (wordCode n w).length := by
  unfold wordCode
  rw [List.cons_append, List.cons_append, List.nil_append, wordCode.unaryCode_cons_eq,
    wordCode.unaryCode_cons_eq]
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

/-- The Jones polynomial of the plat closure of a braid word on `2n` strands, evaluated with
`A⁻²` as the square root of the variable, has absolute value at most `d ^ (n - 1)`, where
`d = 2 cos(π/k)`: it is a number of absolute value one times `d ^ (n - 1)` times an entry of a
unitary matrix. -/
theorem norm_eval₂_jones_platClosure_le {k : ℕ} (hk : 3 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        ((Units.mk0 (kauffmanA k) (kauffmanA_ne_zero k))⁻¹ ^ 2)
        (LinkPoly.jones (Braid.platClosure n w) o)‖ ≤ (2 * Real.cos (Real.pi / k)) ^ (n - 1) := by
  obtain ⟨ω, hω, -, hV⟩ := exists_eval₂_jones_platClosure_eq k n hk hn w o
  rw [hV, norm_mul, norm_mul, hω, one_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (two_mul_cos_pos hk).le, norm_star]
  exact mul_le_of_le_one_right (pow_nonneg (two_mul_cos_pos hk).le _)
    (entry_norm_bound_of_unitary (wordMatrix_mem_unitaryGroup w) _ _)

/-- **Short answers.** Let `k ≥ 3` and let `c₀` be a positive natural number. There is a
polynomial `B₀` such that, for every braid word `w` on `2n` strands, `n ≥ 1`, and every
orientation of its plat closure, some string of at most `B₀` of the length of the code of `w`
bits writes a complex number at distance less than `(1 / c₀) |d| ^ (3n) / N` from the Jones
polynomial of the plat closure of `w`, evaluated with `A⁻²` as the square root of the variable,
where `A = i e^{-πi/(2k)}`, `d = -A² - A⁻²` and `N` is the renormalisation of the path model on
`2n` strands. -/
theorem exists_polynomial_short_answer {k : ℕ} (hk : 3 ≤ k) {c₀ : ℕ} (hc₀ : 0 < c₀) :
    ∃ B₀ : Polynomial ℕ, ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
      (o : (Braid.platClosure n w).Orientation), 1 ≤ n →
      ∃ y : List Bool, y.length ≤ B₀.eval (wordCode n w).length ∧
        ‖dyadicOfBits y - LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            ((Units.mk0 (JonesRep.kauffmanA k)
              (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)))⁻¹ ^ 2)
            (LinkPoly.jones (Braid.platClosure n w) o)‖ <
          1 / (c₀ : ℝ) * ‖-JonesRep.kauffmanA k ^ 2 - (JonesRep.kauffmanA k)⁻¹ ^ 2‖ ^ (3 * n) /
            JonesRep.normFactor k (2 * n) := by
  refine ⟨2 * Polynomial.X + Polynomial.C (3 * c₀ + 7), fun n w o hn => ?_⟩
  have hd := two_mul_cos_pos hk
  have hs := sin_pi_div_pos hk
  have hc : (0 : ℝ) < c₀ := Nat.cast_pos.2 hc₀
  have hd1 : 1 ≤ 2 * Real.cos (Real.pi / k) := by
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 0 ≤ Real.pi / k := (div_pos Real.pi_pos (by linarith)).le
    have h2 : Real.pi / k ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hk'
    have h3 := Real.cos_le_cos_of_nonneg_of_le_pi h1 (by linarith [Real.pi_pos]) h2
    rw [Real.cos_pi_div_three] at h3
    linarith
  have hd2 : 2 * Real.cos (Real.pi / k) ≤ 2 := by linarith [Real.cos_le_one (Real.pi / k)]
  have hV : ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      ((Units.mk0 (kauffmanA k) (kauffmanA_ne_zero k))⁻¹ ^ 2)
      (LinkPoly.jones (Braid.platClosure n w) o)‖ ≤ 2 ^ n :=
    (norm_eval₂_jones_platClosure_le hk hn w o).trans
      ((pow_le_pow_left₀ hd.le hd2 _).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)))
  have he : ((2 : ℝ) ^ c₀)⁻¹ ≤ 1 / (c₀ : ℝ) / 2 := by
    have h2 : (c₀ : ℝ) * 2 ≤ 2 ^ c₀ := by
      have h3 : c₀ * 2 ≤ 2 ^ c₀ := by
        have h5 : 2 ^ c₀ = 2 * 2 ^ (c₀ - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hc₀]
        have h6 := Nat.lt_two_pow_self (n := c₀ - 1)
        omega
      exact_mod_cast h3
    rw [div_div, one_div]
    exact inv_anti₀ (by positivity) h2
  obtain ⟨y, hy, hyV⟩ := exists_dyadicOfBits_near_of_norm_le _ c₀ n hV he
  refine ⟨y, ?_, ?_⟩
  · have hlen := add_two_le_length_wordCode n w
    rw [hy]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_C]
    omega
  · refine lt_of_lt_of_le hyV ?_
    rw [norm_neg_kauffmanA_sq_sub_inv_sq hk, mul_div_assoc, two_mul_cos_pow_div_normFactor hk]
    have h1 : 1 ≤ (2 * Real.cos (Real.pi / k)) ^ n / Real.sin (Real.pi / k) := by
      rw [le_div_iff₀ hs, one_mul]
      exact (Real.sin_le_one _).trans (one_le_pow₀ hd1)
    exact le_mul_of_one_le_right (by positivity) h1

end JonesApproximation
