import Canon.JonesApproximation
import Canon.Lemmas.Complexity.PolyTime.Bisection
import Canon.Lemmas.Complexity.PolyTime.NatSub
import Canon.Lemmas.Complexity.PolyTime.Raw

/-!
# The table of the scaled answers

The quantum algorithm for the Jones polynomial of a plat closure on `2 n` strands estimates the
real and the imaginary part of `V / d ^ (n - 1)`, `d = 2 cos(π / r)`, by the frequencies
`c₁ / T` and `c₂ / T` of an outcome among `T = 2 ^ e - 1` runs of two Hadamard tests: the
estimates are `2 c₁ / T - 1` and `2 c₂ / T - 1`. An answer for `V` itself writes these estimates
multiplied by `d ^ (n - 1)`. This file provides the strings that do so, as a table computed in
polynomial time, so that a circuit only has to look them up.

* `JonesApproximation.dyadicOfBits_replicate_append`: the number written by a string made of
  bits `true`, a bit `false` and two strings of the same length.
* `JonesApproximation.scaledEntry`: the entry of the table, a sign bit and the binary digits of
  `a ^ (n - 1) |2 c - T|` times a power of two, where `a / 2 ^ Q ≤ d` is a dyadic approximation
  of `d` found by bisection.
* `JonesApproximation.exists_scaledTable_of_isAlgebraic`: for a real algebraic scale
  `1 ≤ x ≤ 2` the table is computed in polynomial time, its entries have a length that depends
  on the bound `L` of the instance only, and the answer made of the entries of the two counts is
  within `(2 / 2 ^ e) x ^ (n - 1)` of the estimates multiplied by `x ^ (n - 1)`. The scale
  `x = d` (`isAlgebraic_two_mul_cos`, `one_le_two_mul_cos`, `two_mul_cos_le_two`) gives the
  answers for `V`, the scale `x = 1` those for `V / d ^ (n - 1)`.
-/

namespace JonesApproximation

open Complexity Complexity.TM2

/-- The number written in binary by the mirror image of a list of digits, the most significant
digit first, is the number whose digits, lowest first, are the list. -/
theorem natOfBits_reverse (l : List Bool) : dyadicOfBits.natOfBits l.reverse = bitsVal l := by
  rw [dyadicOfBits.natOfBits, List.reverse_reverse]
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, Nat.ofDigits_cons, ih, bitsVal]

/-- The `k` lowest binary digits of a natural number `a`, the most significant digit first. -/
def binDigits (k a : ℕ) : List Bool :=
  ((Nat.bits a ++ List.replicate k false).take k).reverse

/-- There are `k` digits. -/
theorem length_binDigits (k a : ℕ) : (binDigits k a).length = k := by
  rw [binDigits, List.length_reverse, List.length_take, List.length_append, List.length_replicate]
  omega

/-- The `k` lowest binary digits of a number below `2 ^ k` write the number. -/
theorem natOfBits_binDigits {k a : ℕ} (h : a < 2 ^ k) :
    dyadicOfBits.natOfBits (binDigits k a) = a := by
  have hlen : (Nat.bits a).length ≤ k := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.2 h
  rw [binDigits, natOfBits_reverse, List.take_append, List.take_of_length_le hlen,
    List.take_replicate, bitsVal_append_replicate, bitsVal_bits]

/-- The number written by a string made of `E` bits `true`, a bit `false` and two strings of
the same length: the integers written by the two strings are the numerators of its real and
imaginary parts over the denominator `2 ^ E`. -/
theorem dyadicOfBits_replicate_append (E : ℕ) {t₁ t₂ : List Bool} (h : t₁.length = t₂.length) :
    dyadicOfBits (List.replicate E true ++ false :: (t₁ ++ t₂)) =
      ((dyadicOfBits.intOfBits t₁ : ℂ) + (dyadicOfBits.intOfBits t₂ : ℂ) * Complex.I) / 2 ^ E := by
  have hexp : dyadicOfBits.exponent (List.replicate E true ++ false :: (t₁ ++ t₂)) = E := by
    simp [dyadicOfBits.exponent]
  have hdrop : (List.replicate E true ++ false :: (t₁ ++ t₂)).drop (E + 1) = t₁ ++ t₂ := by
    rw [List.drop_append]
    simp
  have hhalf : (t₁ ++ t₂).length / 2 = t₁.length := by
    rw [List.length_append, ← h]
    omega
  simp only [dyadicOfBits, dyadicOfBits.numRe, dyadicOfBits.numIm, hexp, hdrop, hhalf,
    List.take_left', List.drop_left']


/-- The exponent of the denominator of the entries of the table for instances of length at most
`L`, when the approximations of `d` have the denominators `2 ^ (q₀ + N)`. -/
def scaledExp (q₀ L : ℕ) : ℕ :=
  (q₀ + 5 * L + 9) * L + 2 * L + 8

/-- The magnitude of the numerator of an entry of the table: for the numerator `a` of the
approximation `a / 2 ^ Q` of `d`, with `Q = q₀ + 5 L + 9`, the number
`a ^ (n - 1) (2 ^ Q) ^ (L - (n - 1)) |2 c + 1 - 2 ^ e| 2 ^ (2 L + 8 - e)`, which over
`2 ^ scaledExp q₀ L` is `(a / 2 ^ Q) ^ (n - 1) |2 c - T| / 2 ^ e` for `T = 2 ^ e - 1`. -/
def scaledMag (num : ℕ → ℕ) (q₀ L e n c : ℕ) : ℕ :=
  num (5 * L + 9) ^ (n - 1) * (2 ^ (q₀ + 5 * L + 9)) ^ (L - (n - 1)) *
    ((2 * c + 1 - 2 ^ e) + (2 ^ e - (2 * c + 1))) * 2 ^ (2 * L + 8 - e)

/-- An entry of the table: the sign bit, `true` when `2 c < 2 ^ e - 1`, followed by the
`scaledExp q₀ L + L + 1` lowest binary digits of the magnitude, the most significant first. -/
def scaledEntry (num : ℕ → ℕ) (q₀ L e n c : ℕ) : List Bool :=
  decide (2 * c + 1 < 2 ^ e) :: binDigits (scaledExp q₀ L + L + 1) (scaledMag num q₀ L e n c)

/-- The entries of the table are computed in polynomial time from the four numbers in unary. -/
theorem polyTime_scaledEntry {num : ℕ → ℕ} (hnum : PolyTime fun l : List Unit => num l.length)
    (q₀ : ℕ) :
    PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
      scaledEntry num q₀ p.1.length p.2.1.length p.2.2.1.length p.2.2.2.length := by
  have hu : ∀ P : Polynomial ℕ,
      PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
        List.replicate (P.eval p.1.length) () := fun P =>
    (polyTime_unary_eval P).comp PolyTime.fst'
  -- the numbers in unary
  have hN : PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
      List.replicate (5 * p.1.length + 9) () :=
    (hu (5 * Polynomial.X + 9)).congr fun p => by simp
  have hQ : PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
      List.replicate (q₀ + 5 * p.1.length + 9) () :=
    (hu (Polynomial.C q₀ + 5 * Polynomial.X + 9)).congr fun p => by simp
  have hW : PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
      List.replicate (scaledExp q₀ p.1.length + p.1.length + 1) () :=
    (hu ((Polynomial.C q₀ + 5 * Polynomial.X + 9) * Polynomial.X + 2 * Polynomial.X + 8 +
      Polynomial.X + 1)).congr fun p => by simp [scaledExp]
  have hn : PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
      List.replicate (p.2.2.1.length - 1) () :=
    (by fun_prop : PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
      p.2.2.1.tail).congr fun p => by
        rw [eq_replicate_length_unit p.2.2.1.tail, List.length_tail]
  have hLn : PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
      List.replicate (p.1.length - (p.2.2.1.length - 1)) () :=
    (PolyTime.drop hn (by fun_prop : PolyTime fun p :
      List Unit × List Unit × List Unit × List Unit => p.1)).congr fun p => by
        rw [eq_replicate_length_unit (p.1.drop _), List.length_drop]
  have he : PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
      List.replicate p.2.1.length () := by fun_prop
  have hLe : PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
      List.replicate (2 * p.1.length + 8 - p.2.1.length) () :=
    (PolyTime.drop he (hu (2 * Polynomial.X + 8))).congr fun p => by
      rw [List.drop_replicate]
      simp
  -- the numbers in binary
  have hnum' : PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
      num (5 * p.1.length + 9) :=
    (hnum.comp hN).congr fun p => by simp
  have hpow := PolyTime.natPow hnum' hn
  have hQpow := PolyTime.natPow (PolyTime.two_pow hQ) hLn
  have h2e := PolyTime.two_pow he
  have hc : PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
      p.2.2.2.length := by fun_prop
  have hmag : PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
      scaledMag num q₀ p.1.length p.2.1.length p.2.2.1.length p.2.2.2.length := by
    unfold scaledMag
    exact ((hpow.mul hQpow).mul (by fun_prop)).mul (PolyTime.two_pow hLe)
  unfold scaledEntry binDigits
  exact PolyTime.cons (by fun_prop)
    (PolyTime.reverse (PolyTime.take hW (PolyTime.append (PolyTime.natBits hmag)
      (PolyTime.replicate hW (polyTime_const false)))))



/-- The difference of the `k`-th powers of two real numbers `0 ≤ y ≤ x` is at most
`k x ^ (k - 1) (x - y)`. -/
theorem pow_sub_pow_le_mul {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (k : ℕ) :
    x ^ k - y ^ k ≤ k * x ^ (k - 1) * (x - y) := by
  have hx : 0 ≤ x := hy.trans hyx
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | j
    · simp
    · have h1 : y ^ (j + 1) ≤ x ^ (j + 1) := pow_le_pow_left₀ hy hyx _
      have h2 := mul_le_mul_of_nonneg_left ih hx
      have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hyx)
      have e1 : x ^ (j + 1 + 1) - y ^ (j + 1 + 1) =
          x * (x ^ (j + 1) - y ^ (j + 1)) + y ^ (j + 1) * (x - y) := by ring
      have e2 : ((j + 1 + 1 : ℕ) : ℝ) * x ^ (j + 1 + 1 - 1) * (x - y) =
          x * (((j + 1 : ℕ) : ℝ) * x ^ (j + 1 - 1) * (x - y)) + x ^ (j + 1) * (x - y) := by
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
      rw [e1, e2]
      exact add_le_add h2 h3

/-- The error of the entries of the table. Let `1 ≤ x`, let `y ≤ x` be an approximation of `x`
within `2 / 2 ^ Q`, and let `2 k 2 ^ e ≤ 2 ^ Q`. For a count `c ≤ 2 ^ e - 1` the number
`y ^ k (2 c + 1 - 2 ^ e) / 2 ^ e` is within `(2 / 2 ^ e) x ^ k` of
`x ^ k (2 c / (2 ^ e - 1) - 1)`. -/
theorem abs_pow_mul_sub_pow_mul_le {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x) {Q e k c : ℕ}
    (hxy : x - y ≤ 2 / 2 ^ Q) (hQ : 2 * k * 2 ^ e ≤ 2 ^ Q) (hc : c ≤ 2 ^ e - 1) :
    |y ^ k * ((2 * c + 1 - 2 ^ e) / 2 ^ e) - x ^ k * (2 * c / (2 ^ e - 1) - 1)| ≤
      2 / 2 ^ e * x ^ k := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxk : 0 < x ^ k := pow_pos (by linarith) k
  have hyk : 0 ≤ y ^ k := pow_nonneg hy k
  have hyxk : y ^ k ≤ x ^ k := pow_le_pow_left₀ hy hyx k
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have hone : (1 : ℕ) ≤ 2 ^ e := Nat.one_le_two_pow
  have hcR : (c : ℝ) ≤ 2 ^ e - 1 := by
    have : ((c : ℕ) : ℝ) ≤ ((2 ^ e - 1 : ℕ) : ℝ) := Nat.cast_le.2 hc
    rwa [Nat.cast_sub hone, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  -- the error of the power
  have hpow : x ^ k - y ^ k ≤ x ^ k / 2 ^ e := by
    refine (pow_sub_pow_le_mul hy hyx k).trans ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h1 : x ^ (k - 1) ≤ x ^ k := pow_le_pow_right₀ hx (Nat.sub_le k 1)
      have h2 : (k : ℝ) * (x - y) ≤ 1 / 2 ^ e := by
        have hQ' : (2 : ℝ) * k * 2 ^ e ≤ 2 ^ Q := by exact_mod_cast hQ
        have h3 : (k : ℝ) * (x - y) ≤ k * (2 / 2 ^ Q) :=
          mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg k)
        refine h3.trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ h2Q h2e]
        linarith
      calc (k : ℝ) * x ^ (k - 1) * (x - y) = x ^ (k - 1) * ((k : ℝ) * (x - y)) := by ring
        _ ≤ x ^ k * (1 / 2 ^ e) :=
          mul_le_mul h1 h2 (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.2 hyx)) hxk.le
        _ = x ^ k / 2 ^ e := by ring
  rcases Nat.eq_zero_or_pos e with rfl | he
  · -- no samples
    have hc' : c = 0 := by simpa using hc
    subst hc'
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, sub_self, zero_div, zero_sub,
      mul_neg, mul_one, neg_neg, div_one]
    rw [abs_of_pos hxk]
    linarith
  · have h2e1 : (2 : ℝ) ≤ 2 ^ e := by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) he
      simpa using this
    have hT : (0 : ℝ) < 2 ^ e - 1 := by linarith
    -- the number `2 c - T`
    set u : ℝ := 2 * c + 1 - 2 ^ e with hu
    have hu1 : |u| ≤ 2 ^ e - 1 := by
      rw [abs_le]
      constructor <;> linarith
    have e1 : x ^ k * (2 * c / (2 ^ e - 1) - 1) = x ^ k * (u / (2 ^ e - 1)) := by
      rw [hu]
      field_simp
      ring
    have e2 : y ^ k * (u / 2 ^ e) - x ^ k * (u / (2 ^ e - 1)) =
        -((x ^ k - y ^ k) * (u / 2 ^ e)) - x ^ k * (u / ((2 ^ e - 1) * 2 ^ e)) := by
      field_simp
      ring
    rw [e1, e2]
    have h3 : |u / 2 ^ e| ≤ 1 := by
      rw [abs_div, abs_of_pos h2e, div_le_one h2e]
      linarith
    have h4 : |u / ((2 ^ e - 1) * 2 ^ e)| ≤ 1 / 2 ^ e := by
      rw [abs_div, abs_of_pos (mul_pos hT h2e), div_le_div_iff₀ (mul_pos hT h2e) h2e]
      nlinarith [abs_nonneg u]
    calc |-((x ^ k - y ^ k) * (u / 2 ^ e)) - x ^ k * (u / ((2 ^ e - 1) * 2 ^ e))|
        ≤ |(x ^ k - y ^ k) * (u / 2 ^ e)| + |x ^ k * (u / ((2 ^ e - 1) * 2 ^ e))| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_neg]
      _ ≤ x ^ k / 2 ^ e * 1 + x ^ k * (1 / 2 ^ e) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hyxk), abs_of_pos hxk]
          exact add_le_add (mul_le_mul hpow h3 (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left h4 hxk.le)
      _ = 2 / 2 ^ e * x ^ k := by ring


/-- The value of an entry of the table. Let `1 ≤ n ≤ L`, `e ≤ 2 L + 8` and `c ≤ 2 ^ e - 1`, and
let the approximation `y = num (5 L + 9) / 2 ^ (q₀ + 5 L + 9)` be at most `2`. Then the integer
written by the entry, over `2 ^ scaledExp q₀ L`, is `y ^ (n - 1) (2 c + 1 - 2 ^ e) / 2 ^ e`. -/
theorem intOfBits_scaledEntry_div {num : ℕ → ℕ} {q₀ L e n c : ℕ} (hn1 : 1 ≤ n) (hnL : n ≤ L)
    (he : e ≤ 2 * L + 8) (hc : c ≤ 2 ^ e - 1)
    (hnum : (num (5 * L + 9) : ℝ) / 2 ^ (q₀ + 5 * L + 9) ≤ 2) :
    ((dyadicOfBits.intOfBits (scaledEntry num q₀ L e n c) : ℤ) : ℝ) / 2 ^ scaledExp q₀ L =
      ((num (5 * L + 9) : ℝ) / 2 ^ (q₀ + 5 * L + 9)) ^ (n - 1) *
        ((2 * c + 1 - 2 ^ e) / 2 ^ e) := by
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hone : (1 : ℕ) ≤ 2 ^ e := Nat.one_le_two_pow
  have hcR : (c : ℝ) ≤ 2 ^ e - 1 := by
    have : ((c : ℕ) : ℝ) ≤ ((2 ^ e - 1 : ℕ) : ℝ) := Nat.cast_le.2 hc
    rwa [Nat.cast_sub hone, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set y : ℝ := (num (5 * L + 9) : ℝ) / 2 ^ (q₀ + 5 * L + 9) with hy
  have hy0 : 0 ≤ y := by positivity
  -- the absolute value of `2 c + 1 - 2 ^ e`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (2 * c + 1 - 2 ^ e) + (2 ^ e - (2 * c + 1)) := ⟨_, rfl⟩
  have hmR : (m : ℝ) = if 2 * c + 1 < 2 ^ e then -((2 * c + 1 : ℝ) - 2 ^ e)
      else (2 * c + 1 : ℝ) - 2 ^ e := by
    split_ifs with h
    · rw [hm, Nat.sub_eq_zero_of_le h.le, zero_add, Nat.cast_sub h.le]
      push_cast
      ring
    · rw [hm, Nat.sub_eq_zero_of_le (not_lt.1 h), add_zero, Nat.cast_sub (not_lt.1 h)]
      push_cast
      ring
  have hm2 : (m : ℝ) ≤ 2 ^ e := by
    rw [hmR]
    split_ifs <;> linarith
  -- the magnitude
  have hmag : (scaledMag num q₀ L e n c : ℝ) = y ^ (n - 1) * (m / 2 ^ e) * 2 ^ scaledExp q₀ L := by
    have h1 : ((2 : ℝ) ^ (q₀ + 5 * L + 9)) ^ (L - (n - 1)) =
        (2 ^ (q₀ + 5 * L + 9)) ^ L / (2 ^ (q₀ + 5 * L + 9)) ^ (n - 1) :=
      pow_sub₀ _ (by positivity) (by omega)
    have h2 : (2 : ℝ) ^ (2 * L + 8 - e) = 2 ^ (2 * L + 8) / 2 ^ e :=
      pow_sub₀ _ (by norm_num) he
    have h3 : (2 : ℝ) ^ scaledExp q₀ L = (2 ^ (q₀ + 5 * L + 9)) ^ L * 2 ^ (2 * L + 8) := by
      rw [scaledExp, add_assoc, pow_add, pow_mul]
    rw [scaledMag, ← hm, h3, hy, div_pow]
    push_cast
    rw [h1, h2]
    field_simp
  have hlt : scaledMag num q₀ L e n c < 2 ^ (scaledExp q₀ L + L + 1) := by
    have h1 : y ^ (n - 1) ≤ 2 ^ (n - 1) := pow_le_pow_left₀ hy0 hnum _
    have h2 : (2 : ℝ) ^ (n - 1) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (m : ℝ) / 2 ^ e ≤ 1 := (div_le_one h2e).2 hm2
    have h4 : (scaledMag num q₀ L e n c : ℝ) < 2 ^ (scaledExp q₀ L + L + 1) := by
      rw [hmag, pow_succ, pow_add]
      have h5 : y ^ (n - 1) * (m / 2 ^ e) ≤ 2 ^ L * 1 :=
        mul_le_mul (h1.trans h2) h3 (by positivity) (by positivity)
      have h6 : (0 : ℝ) < 2 ^ scaledExp q₀ L := by positivity
      have h7 : (0 : ℝ) < 2 ^ L := by positivity
      nlinarith
    exact_mod_cast h4
  rw [scaledEntry, dyadicOfBits.intOfBits, natOfBits_binDigits hlt]
  have h2E : (0 : ℝ) < 2 ^ scaledExp q₀ L := by positivity
  by_cases h : 2 * c + 1 < 2 ^ e
  · rw [if_pos (decide_eq_true h)]
    rw [if_pos h] at hmR
    push_cast
    rw [hmag, hmR]
    field_simp
  · rw [if_neg (by simpa using h)]
    rw [if_neg h] at hmR
    push_cast
    rw [hmag, hmR]
    field_simp

/-- The real part of a complex number with integer numerators over a power of two. -/
theorem re_intCast_add_mul_I_div (A B : ℤ) (E : ℕ) :
    (((A : ℂ) + (B : ℂ) * Complex.I) / 2 ^ E).re = (A : ℝ) / 2 ^ E := by
  have h : (2 : ℂ) ^ E = ((2 ^ E : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.div_ofReal_re]
  simp

/-- The imaginary part of a complex number with integer numerators over a power of two. -/
theorem im_intCast_add_mul_I_div (A B : ℤ) (E : ℕ) :
    (((A : ℂ) + (B : ℂ) * Complex.I) / 2 ^ E).im = (B : ℝ) / 2 ^ E := by
  have h : (2 : ℂ) ^ E = ((2 ^ E : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.div_ofReal_im]
  simp

/-- The number `2 cos(π / r)` is algebraic. -/
theorem isAlgebraic_two_mul_cos (r : ℕ) : IsAlgebraic ℤ (2 * Real.cos (Real.pi / r)) := by
  have h : IsAlgebraic ℤ (Real.cos ((((1 : ℚ) / (r : ℚ) : ℚ) : ℝ) * Real.pi)) :=
    Real.isAlgebraic_cos_rat_mul_pi _
  have e : (((1 : ℚ) / (r : ℚ) : ℚ) : ℝ) * Real.pi = Real.pi / r := by
    push_cast
    ring
  rw [e] at h
  rw [two_mul]
  exact h.add h

/-- For `r ≥ 3` the number `2 cos(π / r)` is at least `1`. -/
theorem one_le_two_mul_cos {r : ℕ} (hr : 3 ≤ r) : 1 ≤ 2 * Real.cos (Real.pi / r) := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 0 ≤ Real.pi / r := (div_pos Real.pi_pos (by linarith)).le
  have h2 : Real.pi / r ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hr'
  have h3 := Real.cos_le_cos_of_nonneg_of_le_pi h1 (by linarith [Real.pi_pos]) h2
  rw [Real.cos_pi_div_three] at h3
  linarith

/-- The number `2 cos(π / r)` is at most `2`. -/
theorem two_mul_cos_le_two (r : ℕ) : 2 * Real.cos (Real.pi / r) ≤ 2 := by
  linarith [Real.cos_le_one (Real.pi / r)]

/-- **The table of the scaled answers for an algebraic scale.** Let `x` be a real algebraic
number with `1 ≤ x ≤ 2`. There are polynomials `E` and `W` and strings `tab L e n c` of `W(L)`
bits, computed in polynomial time from the four numbers in unary, such that for `1 ≤ n ≤ L`,
`e ≤ 2 L + 8` and counts `c₁, c₂ ≤ T = 2 ^ e - 1` the string made of `E(L)` bits `true`, a bit
`false` and the strings `tab L e n c₁` and `tab L e n c₂` writes a complex number whose real
part is within `(2 / 2 ^ e) x ^ (n - 1)` of `x ^ (n - 1) (2 c₁ / T - 1)` and whose imaginary
part is within `(2 / 2 ^ e) x ^ (n - 1)` of `x ^ (n - 1) (2 c₂ / T - 1)`. -/
theorem exists_scaledTable_of_isAlgebraic {x : ℝ} (hx : IsAlgebraic ℤ x) (hd1 : 1 ≤ x)
    (hd2 : x ≤ 2) :
    ∃ (E W : Polynomial ℕ) (tab : ℕ → ℕ → ℕ → ℕ → List Bool),
      PolyTime (fun p : List Unit × List Unit × List Unit × List Unit =>
        tab p.1.length p.2.1.length p.2.2.1.length p.2.2.2.length) ∧
      (∀ L e n c, (tab L e n c).length = W.eval L) ∧
      ∀ L e n c₁ c₂, 1 ≤ n → n ≤ L → e ≤ 2 * L + 8 → c₁ ≤ 2 ^ e - 1 → c₂ ≤ 2 ^ e - 1 →
        |(dyadicOfBits (List.replicate (E.eval L) true ++
              false :: (tab L e n c₁ ++ tab L e n c₂))).re -
            x ^ (n - 1) * (2 * c₁ / (2 ^ e - 1) - 1)| ≤ 2 / 2 ^ e * x ^ (n - 1) ∧
        |(dyadicOfBits (List.replicate (E.eval L) true ++
              false :: (tab L e n c₁ ++ tab L e n c₂))).im -
            x ^ (n - 1) * (2 * c₂ / (2 ^ e - 1) - 1)| ≤ 2 / 2 ^ e * x ^ (n - 1) := by
  obtain ⟨cp, cn, dg, e₀, H⟩ :=
    UnitaryApprox.exists_bisect_of_isAlgebraic_of_pos hx (by linarith)
  obtain ⟨α, hα⟩ := H e₀ le_rfl
  obtain ⟨num, hnum⟩ : ∃ num : ℕ → ℕ, num = fun N => (UnitaryApprox.bisect cp cn dg α e₀ N).1 :=
    ⟨_, rfl⟩
  have hnumP : PolyTime fun l : List Unit => num l.length := by
    rw [hnum]
    exact polyTime_bisect cp cn dg α e₀
  have hE : ∀ L : ℕ, ((Polynomial.C e₀ + 5 * Polynomial.X + 9) * Polynomial.X +
      2 * Polynomial.X + 8 : Polynomial ℕ).eval L = scaledExp e₀ L := fun L => by
    simp [scaledExp]
  refine ⟨(Polynomial.C e₀ + 5 * Polynomial.X + 9) * Polynomial.X + 2 * Polynomial.X + 8,
    (Polynomial.C e₀ + 5 * Polynomial.X + 9) * Polynomial.X + 2 * Polynomial.X + 8 +
      Polynomial.X + 2,
    scaledEntry num e₀, polyTime_scaledEntry hnumP e₀, fun L e n c => ?_,
    fun L e n c₁ c₂ hn1 hnL he hc₁ hc₂ => ?_⟩
  · rw [scaledEntry, List.length_cons, length_binDigits, Polynomial.eval_add, Polynomial.eval_add,
      hE]
    simp
  · have hlen : (scaledEntry num e₀ L e n c₁).length = (scaledEntry num e₀ L e n c₂).length := by
      rw [scaledEntry, scaledEntry, List.length_cons, List.length_cons, length_binDigits,
        length_binDigits]
    rw [hE, dyadicOfBits_replicate_append _ hlen, re_intCast_add_mul_I_div,
      im_intCast_add_mul_I_div]
    -- the approximation of `x`
    obtain ⟨hlo, hhi⟩ := hα (5 * L + 9)
    have hnumL : ((UnitaryApprox.bisect cp cn dg α e₀ (5 * L + 9)).1 : ℝ) = num (5 * L + 9) := by
      rw [hnum]
    rw [hnumL, ← add_assoc] at hlo hhi
    have h2Q : (0 : ℝ) < 2 ^ (e₀ + 5 * L + 9) := by positivity
    have hy0 : (0 : ℝ) ≤ (num (5 * L + 9) : ℝ) / 2 ^ (e₀ + 5 * L + 9) := by positivity
    have hdy : x - (num (5 * L + 9) : ℝ) / 2 ^ (e₀ + 5 * L + 9) ≤
        2 / 2 ^ (e₀ + 5 * L + 9) := by
      rw [add_div] at hhi
      linarith
    have hQ : 2 * (n - 1) * 2 ^ e ≤ 2 ^ (e₀ + 5 * L + 9) := by
      have h1 : n - 1 ≤ 2 ^ L := (Nat.sub_le n 1).trans (hnL.trans Nat.lt_two_pow_self.le)
      have h2 : 2 ^ e ≤ 2 ^ (2 * L + 8) := Nat.pow_le_pow_right (by norm_num) he
      calc 2 * (n - 1) * 2 ^ e ≤ 2 * 2 ^ L * 2 ^ (2 * L + 8) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
        _ = 2 ^ (3 * L + 9) := by ring
        _ ≤ 2 ^ (e₀ + 5 * L + 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [intOfBits_scaledEntry_div hn1 hnL he hc₁ (hlo.trans hd2),
      intOfBits_scaledEntry_div hn1 hnL he hc₂ (hlo.trans hd2)]
    exact ⟨abs_pow_mul_sub_pow_mul_le hd1 hy0 hlo hdy hQ hc₁,
      abs_pow_mul_sub_pow_mul_le hd1 hy0 hlo hdy hQ hc₂⟩

end JonesApproximation
