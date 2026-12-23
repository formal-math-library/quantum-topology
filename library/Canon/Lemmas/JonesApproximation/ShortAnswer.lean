import Canon.JonesApproximation
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Norm

/-!
# Short strings near a given complex number

The answers of the Jones approximation problems are strings of bits read by
`JonesApproximation.dyadicOfBits`.  A reduction to such a problem may only ask for answers of
bounded length, so it has to know that every window holds a number written by a short string.

## Main results

* `JonesApproximation.range_dyadicOfBits`: the numbers that strings write.
* `JonesApproximation.exists_dyadicOfBits_near_of_norm_le`: a complex number of norm at most
  `2 ^ s` lies at distance less than `w` from the number written by some string of
  `3 * e + 2 * s + 7` bits, as soon as `2 ^ (-e) ≤ w / 2`.
-/

namespace JonesApproximation

/-- The floor of a real number of absolute value at most `2 ^ L` has absolute value below
`2 ^ (L + 2)`. -/
theorem natAbs_floor_lt_two_pow {x : ℝ} {L : ℕ} (hx : |x| ≤ 2 ^ L) :
    (⌊x⌋ : ℤ).natAbs < 2 ^ (L + 2) := by
  have h1 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
  have h2 : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
  obtain ⟨h3, h4⟩ := abs_le.mp hx
  have h5 : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have h6 : |((⌊x⌋ : ℤ) : ℝ)| < 2 ^ (L + 2) := by
    rw [abs_lt, pow_add]
    constructor <;> nlinarith
  have h7 : ((⌊x⌋ : ℤ).natAbs : ℝ) = |((⌊x⌋ : ℤ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h8 : ((⌊x⌋ : ℤ).natAbs : ℝ) < ((2 ^ (L + 2) : ℕ) : ℝ) := by
    rw [h7]
    exact_mod_cast h6
  exact_mod_cast h8

/-- The floor of `x * 2 ^ e` over `2 ^ e` lies within `2 ^ (-e)` below `x`. -/
theorem abs_floor_mul_two_pow_div_sub_lt (x : ℝ) (e : ℕ) :
    |((⌊x * 2 ^ e⌋ : ℤ) : ℝ) / 2 ^ e - x| < ((2 : ℝ) ^ e)⁻¹ := by
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  have h1 := Int.floor_le (x * 2 ^ e)
  have h3 := Int.lt_floor_add_one (x * 2 ^ e)
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ h2]
    have : (-(2 ^ e : ℝ)⁻¹ + x) * 2 ^ e = x * 2 ^ e - 1 := by field_simp; ring
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ h2]
    have : ((2 ^ e : ℝ)⁻¹ + x) * 2 ^ e = x * 2 ^ e + 1 := by field_simp; ring
    linarith

/-- Every natural number below `2 ^ L` is written in binary by a string of exactly `L` bits, the
most significant bit first and with zeros in front where needed. -/
theorem exists_length_eq_and_natOfBits_eq (L n : ℕ) (h : n < 2 ^ L) :
    ∃ l : List Bool, l.length = L ∧ dyadicOfBits.natOfBits l = n := by
  induction L generalizing n with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    have hn : n = 0 := by simpa using h
    rw [hn]
    rfl
  | succ L ih =>
    obtain ⟨l, hl, hn⟩ := ih (n / 2) (by rw [pow_succ] at h; omega)
    refine ⟨l ++ [n.bodd], by simp [hl], ?_⟩
    have hstep : dyadicOfBits.natOfBits (l ++ [n.bodd]) =
        n.bodd.toNat + 2 * dyadicOfBits.natOfBits l := by
      simp [dyadicOfBits.natOfBits, Nat.ofDigits_cons]
    rw [hstep, hn, ← Nat.div2_val]
    exact Nat.bodd_add_div2 n

/-- Every integer of absolute value below `2 ^ L` is written by a string of exactly `L + 1` bits:
a sign bit and `L` binary digits. -/
theorem exists_length_eq_and_intOfBits_eq (L : ℕ) (a : ℤ) (h : a.natAbs < 2 ^ L) :
    ∃ l : List Bool, l.length = L + 1 ∧ dyadicOfBits.intOfBits l = a := by
  obtain ⟨l, hl, hn⟩ := exists_length_eq_and_natOfBits_eq L a.natAbs h
  rcases lt_or_ge a 0 with ha | ha
  · refine ⟨true :: l, by simp [hl], ?_⟩
    simp only [dyadicOfBits.intOfBits, if_true, hn]
    omega
  · refine ⟨false :: l, by simp [hl], ?_⟩
    simp only [dyadicOfBits.intOfBits, Bool.false_eq_true, if_false, hn]
    omega

/-- A complex number whose real and imaginary parts have numerators of absolute value below
`2 ^ L` over the denominator `2 ^ e` is written by a string of exactly `e + 2 * L + 3` bits. -/
theorem exists_length_eq_and_dyadicOfBits_eq (a b : ℤ) (e L : ℕ) (ha : a.natAbs < 2 ^ L)
    (hb : b.natAbs < 2 ^ L) :
    ∃ y : List Bool, y.length = e + 2 * L + 3 ∧
      dyadicOfBits y = ((a : ℂ) + (b : ℂ) * Complex.I) / 2 ^ e := by
  obtain ⟨la, hla, ha⟩ := exists_length_eq_and_intOfBits_eq L a ha
  obtain ⟨lb, hlb, hb⟩ := exists_length_eq_and_intOfBits_eq L b hb
  have hexp : dyadicOfBits.exponent (List.replicate e true ++ false :: (la ++ lb)) = e := by
    simp [dyadicOfBits.exponent]
  have hdrop : (List.replicate e true ++ false :: (la ++ lb)).drop (e + 1) = la ++ lb := by
    rw [List.drop_append]
    simp
  have hhalf : (la ++ lb).length / 2 = la.length := by
    rw [List.length_append, hla, hlb]
    omega
  refine ⟨List.replicate e true ++ false :: (la ++ lb), ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, List.length_cons, hla, hlb]
    omega
  · simp only [dyadicOfBits, dyadicOfBits.numRe, dyadicOfBits.numIm, hexp, hdrop, hhalf,
      List.take_left', List.drop_left', ha, hb]

/-- **The numbers that strings write** are the complex numbers whose real and imaginary parts are
dyadic rationals. -/
theorem range_dyadicOfBits :
    Set.range dyadicOfBits =
      {z | ∃ (a b : ℤ) (e : ℕ), z = ((a : ℂ) + (b : ℂ) * Complex.I) / 2 ^ e} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun y => ⟨_, _, _, rfl⟩) ?_
  rintro - ⟨a, b, e, rfl⟩
  obtain ⟨y, -, hy⟩ := exists_length_eq_and_dyadicOfBits_eq a b e (a.natAbs + b.natAbs)
    ((Nat.le_add_right _ _).trans_lt Nat.lt_two_pow_self)
    ((Nat.le_add_left _ _).trans_lt Nat.lt_two_pow_self)
  exact ⟨y, hy⟩

/-- Short answers exist: a complex number `V` of norm at most `2 ^ s` lies at distance less than
`w` from the number written by a string of `3 * e + 2 * s + 7` bits, where `e` is any exponent
with `2 ^ (-e) ≤ w / 2`.  The string writes the floors of the real and imaginary parts of
`2 ^ e * V` over the denominator `2 ^ e`. -/
theorem exists_dyadicOfBits_near_of_norm_le (V : ℂ) {w : ℝ} (e s : ℕ) (hV : ‖V‖ ≤ 2 ^ s)
    (hw : ((2 : ℝ) ^ e)⁻¹ ≤ w / 2) :
    ∃ y : List Bool, y.length = 3 * e + 2 * s + 7 ∧ ‖dyadicOfBits y - V‖ < w := by
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  have hbound : ∀ x : ℝ, |x| ≤ ‖V‖ → (⌊x * 2 ^ e⌋ : ℤ).natAbs < 2 ^ (s + e + 2) := by
    intro x hx
    refine natAbs_floor_lt_two_pow ?_
    rw [abs_mul, abs_of_pos h2, pow_add]
    exact mul_le_mul_of_nonneg_right (hx.trans hV) h2.le
  obtain ⟨y, hlen, hy⟩ := exists_length_eq_and_dyadicOfBits_eq ⌊V.re * 2 ^ e⌋ ⌊V.im * 2 ^ e⌋ e
    (s + e + 2) (hbound _ (Complex.abs_re_le_norm V)) (hbound _ (Complex.abs_im_le_norm V))
  refine ⟨y, by omega, ?_⟩
  have hval : ((⌊V.re * 2 ^ e⌋ : ℂ) + (⌊V.im * 2 ^ e⌋ : ℂ) * Complex.I) / 2 ^ e =
      (((⌊V.re * 2 ^ e⌋ : ℝ) / 2 ^ e : ℝ) : ℂ) +
        (((⌊V.im * 2 ^ e⌋ : ℝ) / 2 ^ e : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hy, hval]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  have hre := abs_floor_mul_two_pow_div_sub_lt V.re e
  have him := abs_floor_mul_two_pow_div_sub_lt V.im e
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add]
  linarith

end JonesApproximation
