import Canon.Lemmas.FurtherProofs.FigureEightGrowth.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# The alternating sum of the coloured Jones values of the figure-eight knot

Habiro's sum for the colour `l` may be continued beyond its last term, since its products contain
a factor that vanishes.  So the value for the colour `r - l` is the one for `l`.  For an even level
`2 R` the alternating sum of the values over all colours, with the squares of the sines as weights,
is `-R`.  For a colour up to a sixth of the level the sum alternates and its terms decrease, so that
the value lies between `0` and `1`.

## Main results

* `FurtherProofs.FigureEight.jonesValue_sub`: the symmetry.
* `FurtherProofs.FigureEight.sum_neg_one_pow_mul_jonesValue`: the alternating sum.
* `FurtherProofs.FigureEight.jonesValue_mem_Icc`: the small colours.
-/

open Finset Real

namespace FurtherProofs.FigureEight

/-- Habiro's sum may be continued beyond a vanishing factor. -/
theorem jonesValue_eq_sum (r : ℕ) {l K : ℕ} (hl : 0 < l) (h : l ≤ K) :
    jonesValue r l = ∑ k ∈ range K, ∏ j ∈ range k,
      (2 * cos (2 * π * l / r) - 2 * cos (2 * π * (j + 1 : ℕ) / r)) := by
  refine sum_subset (range_mono h) fun k _ hk => prod_eq_zero (i := l - 1) ?_ ?_
  · rw [mem_range] at hk ⊢
    omega
  · rw [Nat.sub_add_cancel hl, sub_self]

/-- The cosines of the colours `l` and `r - l` agree. -/
theorem cos_colour_sub {r l : ℕ} (h : l < r) :
    cos (2 * π * (r - l : ℕ) / r) = cos (2 * π * l / r) := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← cos_two_pi_sub]
  congr 1
  rw [Nat.cast_sub h.le]
  field_simp
  ring

/-- The coloured Jones values of the colours `l` and `r - l` agree. -/
theorem jonesValue_sub {r l : ℕ} (h0 : 0 < l) (h : l < r) :
    jonesValue r (r - l) = jonesValue r l := by
  rw [jonesValue_eq_sum r (Nat.sub_pos_of_lt h) (Nat.sub_le r l), jonesValue_eq_sum r h0 h.le,
    cos_colour_sub h]

/-- For a colour up to a sixth of the level the coloured Jones value is between `0` and `1`. -/
theorem jonesValue_mem_Icc {r l : ℕ} (h : 6 * l ≤ r) : jonesValue r l ∈ Set.Icc 0 1 := by
  -- the partial sums of such an alternating sum, from the end
  have key : ∀ (n : ℕ) (f : ℕ → ℝ), (∀ j < n, f j ∈ Set.Icc 0 1) →
      ∑ k ∈ range (n + 1), ∏ j ∈ range k, -f j ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero => intro f _; simp
    | succ n ih =>
      intro f hf
      have h1 := ih (fun j => f (j + 1)) fun j hj => hf _ (by omega)
      have h0 := hf 0 n.succ_pos
      rw [sum_range_succ']
      simp only [prod_range_succ', prod_range_zero, ← sum_mul]
      constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [jonesValue]
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have h2 := key n (fun j => 2 * cos (2 * π * (j + 1 : ℕ) / r) - 2 * cos (2 * π * (n + 1 : ℕ) / r))
    fun j hj => by
      have h6 : (6 : ℝ) * (n + 1 : ℕ) ≤ r := by exact_mod_cast h
      have h3 : 2 * π * (n + 1 : ℕ) / r ≤ π / 3 := by
        rw [div_le_div_iff₀ hr three_pos]
        nlinarith [pi_pos]
      have h4 : cos (2 * π * (n + 1 : ℕ) / r) ≤ cos (2 * π * (j + 1 : ℕ) / r) :=
        cos_le_cos_of_nonneg_of_le_pi (by positivity) (h3.trans (by linarith [pi_pos])) (by gcongr)
      have h5 : cos (π / 3) ≤ cos (2 * π * (n + 1 : ℕ) / r) :=
        cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) h3
      rw [cos_pi_div_three] at h5
      exact ⟨by linarith, by linarith [cos_le_one (2 * π * (j + 1 : ℕ) / r)]⟩
  simp only [neg_sub] at h2
  exact h2

/-- The alternating sum of the values at all colours of a cosine and of the products of Habiro's
sum. -/
noncomputable def alternatingSum (R k : ℕ) (i : ℤ) : ℝ :=
  ∑ l ∈ range (2 * R), (-1) ^ l * (∏ j ∈ range k,
    (2 * cos (2 * π * l / (2 * R : ℕ)) - 2 * cos (2 * π * (j + 1 : ℕ) / (2 * R : ℕ)))) *
      (2 * cos (2 * π * i * l / (2 * R : ℕ)))

/-- One more factor moves the frequency of the cosine by one. -/
theorem alternatingSum_succ (R k : ℕ) (i : ℤ) :
    alternatingSum R (k + 1) i = alternatingSum R k (i + 1) + alternatingSum R k (i - 1) -
      2 * cos (2 * π * (k + 1 : ℕ) / (2 * R : ℕ)) * alternatingSum R k i := by
  rw [alternatingSum, alternatingSum, alternatingSum, alternatingSum, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  have h1 : 2 * cos (2 * π * l / (2 * R : ℕ)) * cos (2 * π * i * l / (2 * R : ℕ)) =
      cos (2 * π * (i + 1 : ℤ) * l / (2 * R : ℕ)) +
        cos (2 * π * (i - 1 : ℤ) * l / (2 * R : ℕ)) := by
    rw [mul_right_comm, two_mul_cos_mul_cos, add_comm]
    congr 2 <;> push_cast <;> ring
  rw [prod_range_succ]
  linear_combination (2 * (-1) ^ l * ∏ j ∈ range k,
    (2 * cos (2 * π * l / (2 * R : ℕ)) - 2 * cos (2 * π * (j + 1 : ℕ) / (2 * R : ℕ)))) * h1

/-- The alternating sums of the cosines of a low frequency vanish. -/
theorem alternatingSum_zero {R : ℕ} {i : ℤ} (hi : |i| < R) : alternatingSum R 0 i = 0 := by
  have hR0 : (0 : ℤ) < R := (abs_nonneg i).trans_lt hi
  have hR : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set z : ℂ := -Complex.exp (π * i / R * Complex.I) with hz
  have hz1 : z ≠ 1 := by
    intro h
    rw [hz, neg_eq_iff_eq_neg, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨n, hn⟩ := h
    have h1 : (i : ℂ) = ((R * (1 + 2 * n) : ℤ) : ℂ) := by
      have hπ : (π : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 pi_ne_zero) Complex.I_ne_zero
      refine mul_right_cancel₀ hπ ?_
      field_simp at hn
      push_cast
      linear_combination π * Complex.I * hn
    have h2 : i = R * (1 + 2 * n) := by exact_mod_cast h1
    rw [h2, abs_mul, abs_of_pos hR0] at hi
    have h3 : 1 ≤ |1 + 2 * n| := Int.one_le_abs (by omega)
    nlinarith
  have hzR : z ^ (2 * R) = 1 := by
    rw [hz, neg_pow, pow_mul, neg_one_sq, one_pow, one_mul, ← Complex.exp_nat_mul,
      Complex.exp_eq_one_iff]
    exact ⟨i, by push_cast; field_simp⟩
  have h := geom_sum_mul z (2 * R)
  rw [hzR, sub_self] at h
  have h2 := congrArg (fun w : ℂ => 2 * w.re) ((mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hz1))
  simp only [Complex.re_sum, Complex.zero_re, mul_zero] at h2
  rw [alternatingSum, ← h2, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have h3 : z ^ l = (((-1) ^ l : ℝ) : ℂ) *
      Complex.exp ((2 * π * i * l / (2 * R : ℕ) : ℝ) * Complex.I) := by
    rw [hz, neg_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2
    field_simp
  rw [h3, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, prod_range_zero]
  ring

/-- The alternating sum of the cosines of the highest frequency. -/
theorem alternatingSum_zero_self {R : ℕ} (hR : 0 < R) : alternatingSum R 0 R = 4 * R := by
  have hR' : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have h : ∀ l : ℕ, cos (2 * π * (R : ℤ) * l / (2 * R : ℕ)) = (-1) ^ l := by
    intro l
    rw [← cos_nat_mul_pi]
    congr 1
    push_cast
    field_simp
  rw [alternatingSum]
  simp only [h, prod_range_zero, mul_one]
  rw [sum_congr rfl fun l _ => show (-1 : ℝ) ^ l * (2 * (-1) ^ l) = 2 by
    rw [mul_left_comm, ← mul_pow]; norm_num]
  simp
  ring

/-- The alternating sums vanish as long as the frequency and the number of the factors add up to
less than `R`, and are `4 R` when they add up to `R`. -/
theorem alternatingSum_eq {R : ℕ} (hR : 0 < R) (k : ℕ) :
    (∀ i : ℤ, |i| + k < R → alternatingSum R k i = 0) ∧
      (k < R → alternatingSum R k ((R : ℤ) - k) = 4 * R) := by
  induction k with
  | zero =>
    exact ⟨fun i hi => alternatingSum_zero (by simpa using hi), fun _ => by
      simpa using alternatingSum_zero_self hR⟩
  | succ k ih =>
    refine ⟨fun i hi => ?_, fun hk => ?_⟩
    · rw [alternatingSum_succ, ih.1 i (by push_cast at hi; omega), ih.1 (i + 1) ?_, ih.1 (i - 1) ?_]
      · ring
      · push_cast at hi
        have := abs_sub i 1
        rw [abs_one] at this
        omega
      · push_cast at hi
        have := abs_add_le i 1
        rw [abs_one] at this
        omega
    · rw [alternatingSum_succ, ih.1 ((R : ℤ) - (k + 1 : ℕ)) ?_, ih.1 ((R : ℤ) - (k + 1 : ℕ) - 1) ?_]
      · have h := ih.2 (by omega)
        rw [show (R : ℤ) - (k + 1 : ℕ) + 1 = R - k by push_cast; ring, h]
        ring
      · rw [abs_of_nonneg (by omega)]
        omega
      · rw [abs_of_nonneg (by omega)]
        omega

/-- **The alternating sum of the coloured Jones values** over all colours, for an even level. -/
theorem sum_neg_one_pow_mul_jonesValue {R : ℕ} (hR : 0 < R) :
    ∑ l ∈ range (2 * R), (-1 : ℝ) ^ l *
      (sin (π * l / (2 * R : ℕ)) ^ 2 * jonesValue (2 * R) l) = -(R : ℝ) := by
  have hR' : ((2 * R : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set c : ℕ → ℕ → ℝ := fun k l => ∏ j ∈ range k,
    (2 * cos (2 * π * l / (2 * R : ℕ)) - 2 * cos (2 * π * (j + 1 : ℕ) / (2 * R : ℕ))) with hc
  have h1 : ∀ l ∈ range (2 * R), sin (π * l / (2 * R : ℕ)) ^ 2 * jonesValue (2 * R) l =
      sin (π * l / (2 * R : ℕ)) ^ 2 * ∑ k ∈ range R, c k l := by
    intro l hl
    rw [mem_range] at hl
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp
    congr 1
    rcases le_or_gt l R with h | h
    · exact jonesValue_eq_sum _ hl0 h
    · rw [← jonesValue_sub hl0 hl, jonesValue_eq_sum _ (by omega) (show 2 * R - l ≤ R by omega),
        cos_colour_sub hl]
  have h2 : ∀ l, sin (π * l / (2 * R : ℕ)) ^ 2 = (2 - 2 * cos (2 * π * l / (2 * R : ℕ))) / 4 := by
    intro l
    have h := cos_two_mul (π * l / (2 * R : ℕ))
    rw [show 2 * (π * l / (2 * R : ℕ)) = 2 * π * l / (2 * R : ℕ) by ring] at h
    rw [sin_sq, h]
    ring
  have h3 : ∀ k, ∑ l ∈ range (2 * R), (-1 : ℝ) ^ l * (sin (π * l / (2 * R : ℕ)) ^ 2 * c k l) =
      (alternatingSum R k 0 - alternatingSum R k 1) / 4 := by
    intro k
    rw [alternatingSum, alternatingSum, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [h2]
    simp only [Int.cast_zero, Int.cast_one, mul_zero, zero_mul, zero_div, cos_zero, mul_one, hc]
    ring
  rw [sum_congr rfl fun l hl => by rw [h1 l hl, mul_sum, mul_sum], sum_comm,
    sum_congr rfl fun k _ => h3 k]
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  rw [sum_range_succ, sum_eq_zero fun k hk => ?_]
  · have h := (alternatingSum_eq hR n).2 (by omega)
    rw [(alternatingSum_eq hR n).1 0 (by simp), show (1 : ℤ) = ((n + 1 : ℕ) : ℤ) - n by simp, h]
    ring
  · rw [mem_range] at hk
    rw [(alternatingSum_eq hR k).1 0 (by simp; omega),
      (alternatingSum_eq hR k).1 1 (by simp; omega)]
    simp

end FurtherProofs.FigureEight
