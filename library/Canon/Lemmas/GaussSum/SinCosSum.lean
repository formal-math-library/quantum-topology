import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A trigonometric sum over the residues modulo `p q`

For coprime `p, q ≥ 2` the alternating sum
`∑_{0 < m < p q} (-1)^m sin (π m / p) sin (π m / q) / cos² (π m / (2 p q))` equals `2 p q`.  It is
the constant in the leading term of the quadratic exponential sum of a torus knot.

The proof evaluates the auxiliary sum
`U_L(s) = ∑_{0 < k < 2L} (-1)^k cos (π k s / L) / sin² (π k / (2 L))`: it is even in `s` and its
second difference is the constant `4` on `0 ≤ s < L`, because an alternating sum of cosines over a
full period vanishes; hence `U_L(t) = U_L(0) + 2 t²` for integers `|t| ≤ L`.  The product of sines
is a difference of two cosines, so the sum over `0 < k < 2 p q` of the analogous terms is
`(U(q - p) - U(q + p)) / 2 = -4 p q`; its two halves are both the negative of the sum in question.

## Main results

* `GaussSum.two_sin_mul_sum_cos`: the telescoped Dirichlet kernel.
* `GaussSum.altCosSum_natCast`: `U_L(t) = U_L(0) + 2 t²` for `t ≤ L`.
* `GaussSum.sum_sin_mul_sin_div_cos_sq`: the value `2 p q` of the alternating sum.
-/

open Finset

noncomputable section

namespace GaussSum

/-- Telescoping form of the Dirichlet kernel:
`2 sin (x / 2) ∑_{k < n} cos (k x) = sin ((n - 1/2) x) + sin (x / 2)`. -/
theorem two_sin_mul_sum_cos (x : ℝ) (n : ℕ) :
    2 * Real.sin (x / 2) * ∑ k ∈ Finset.range n, Real.cos (k * x) =
      Real.sin ((n - 1 / 2) * x) + Real.sin (x / 2) := by
  induction n with
  | zero =>
    have : (((0 : ℕ) : ℝ) - 1 / 2) * x = -(x / 2) := by push_cast; ring
    rw [Finset.sum_range_zero, mul_zero, this, Real.sin_neg, neg_add_cancel]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : (((n + 1 : ℕ) : ℝ) - 1 / 2) * x = n * x + x / 2 := by push_cast; ring
    have h2 : ((n : ℝ) - 1 / 2) * x = n * x - x / 2 := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring

/-- The alternating cosine sum `∑_{k < 2L} (-1)^k cos (π k t / L)` over a full period vanishes
for `0 ≤ t < L`. -/
theorem sum_neg_one_pow_mul_cos {L t : ℕ} (ht : t < L) :
    ∑ k ∈ Finset.range (2 * L), (-1 : ℝ) ^ k * Real.cos (Real.pi * k * t / L) = 0 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set x : ℝ := Real.pi + Real.pi * t / L with hx
  have hterm : ∀ k : ℕ, (-1 : ℝ) ^ k * Real.cos (Real.pi * k * t / L) = Real.cos (k * x) := by
    intro k
    rw [← Real.cos_add_nat_mul_pi]
    congr 1
    rw [hx]
    ring
  simp_rw [hterm]
  have hx0 : 0 < x / 2 := by rw [hx]; positivity
  have hxpi : x / 2 < Real.pi := by
    have h1 : Real.pi * t / L < Real.pi := by
      rw [div_lt_iff₀ hL]
      have : (t : ℝ) < L := by exact_mod_cast ht
      nlinarith [Real.pi_pos]
    rw [hx]; linarith
  have hsin : Real.sin (x / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi).ne'
  have h := two_sin_mul_sum_cos x (2 * L)
  have h3 : Real.sin ((((2 * L : ℕ) : ℝ) - 1 / 2) * x) = -Real.sin (x / 2) := by
    have : (((2 * L : ℕ) : ℝ) - 1 / 2) * x = -(x / 2) + ((L + t : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hx]
      push_cast
      field_simp
      ring
    rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  rw [h3, neg_add_cancel] at h
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero two_ne_zero hsin)

/-- The auxiliary sum `U_L(s) = ∑_{0 < k < 2L} (-1)^k cos (π k s / L) / sin² (π k / (2 L))`. -/
def altCosSum (L : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 (2 * L),
    (-1 : ℝ) ^ k * Real.cos (Real.pi * k * s / L) / Real.sin (Real.pi * k / (2 * L)) ^ 2

/-- The auxiliary sum is even in its argument. -/
theorem altCosSum_neg (L : ℕ) (s : ℝ) : altCosSum L (-s) = altCosSum L s := by
  unfold altCosSum
  refine Finset.sum_congr rfl fun k _ => ?_
  have : Real.pi * k * (-s) / L = -(Real.pi * k * s / L) := by ring
  rw [this, Real.cos_neg]

/-- For `0 < k < 2L` the sine of `π k / (2 L)` does not vanish. -/
theorem sin_pi_mul_div_two_mul_ne_zero {L k : ℕ} (hk : k ∈ Finset.Ico 1 (2 * L)) :
    Real.sin (Real.pi * k / (2 * L)) ≠ 0 := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (k : ℝ) < 2 * L := by exact_mod_cast h2
  refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- The second difference of the auxiliary sum is `4` on `0 ≤ t < L`. -/
theorem altCosSum_add_one_add_sub_one {L t : ℕ} (ht : t < L) :
    altCosSum L (t + 1) + altCosSum L (t - 1) = 2 * altCosSum L t + 4 := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hterm : ∀ k ∈ Finset.Ico 1 (2 * L),
      (-1 : ℝ) ^ k * Real.cos (Real.pi * k * (t + 1) / L) /
          Real.sin (Real.pi * k / (2 * L)) ^ 2 +
        (-1 : ℝ) ^ k * Real.cos (Real.pi * k * (t - 1) / L) /
          Real.sin (Real.pi * k / (2 * L)) ^ 2 =
      2 * ((-1 : ℝ) ^ k * Real.cos (Real.pi * k * t / L) /
          Real.sin (Real.pi * k / (2 * L)) ^ 2) -
        4 * ((-1 : ℝ) ^ k * Real.cos (Real.pi * k * t / L)) := by
    intro k hk
    have hs := sin_pi_mul_div_two_mul_ne_zero hk
    have e1 : Real.pi * k * (t + 1) / L =
        Real.pi * k * t / L + 2 * (Real.pi * k / (2 * L)) := by
      field_simp
    have e2 : Real.pi * k * (t - 1) / L =
        Real.pi * k * t / L - 2 * (Real.pi * k / (2 * L)) := by
      field_simp
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * k / (2 * L))
    rw [e1, e2, Real.cos_add, Real.cos_sub, Real.cos_two_mul']
    generalize Real.sin (2 * (Real.pi * k / (2 * L))) = d
    generalize Real.sin (Real.pi * k / (2 * L)) = s at hs h1 ⊢
    generalize Real.cos (Real.pi * k / (2 * L)) = c at h1 ⊢
    generalize Real.cos (Real.pi * k * t / L) = a
    generalize Real.sin (Real.pi * k * t / L) = b
    generalize (-1 : ℝ) ^ k = ε
    field_simp
    linear_combination (2 * ε * a) * h1
  have hsum : ∑ k ∈ Finset.Ico 1 (2 * L), (-1 : ℝ) ^ k * Real.cos (Real.pi * k * t / L) = -1 := by
    have h := sum_neg_one_pow_mul_cos ht
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one,
      zero_add] at h
    linarith
  unfold altCosSum
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  ring

/-- The auxiliary sum is a quadratic polynomial on `0 ≤ t ≤ L`. -/
theorem altCosSum_natCast {L : ℕ} :
    ∀ t : ℕ, t ≤ L → altCosSum L t = altCosSum L 0 + 2 * (t : ℝ) ^ 2
  | 0, _ => by simp
  | 1, h => by
    have h2 := altCosSum_add_one_add_sub_one (L := L) (t := 0) (by omega)
    simp only [Nat.cast_zero, zero_add, zero_sub] at h2
    rw [altCosSum_neg] at h2
    push_cast
    linarith
  | t + 2, h => by
    have h1 := altCosSum_natCast (L := L) (t + 1) (by omega)
    have h0 := altCosSum_natCast (L := L) t (by omega)
    have h2 := altCosSum_add_one_add_sub_one (L := L) (t := t + 1) (by omega)
    have e1 : (((t + 1 : ℕ) : ℝ) + 1) = ((t + 2 : ℕ) : ℝ) := by push_cast; ring
    have e2 : (((t + 1 : ℕ) : ℝ) - 1) = (t : ℝ) := by push_cast; ring
    rw [e1, e2] at h2
    push_cast at h0 h1 h2 ⊢
    linear_combination h2 + 2 * h1 - h0

/-- The auxiliary sum at a difference of two natural numbers at most `L`. -/
theorem altCosSum_sub {L a b : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    altCosSum L ((a : ℝ) - b) = altCosSum L 0 + 2 * ((a : ℝ) - b) ^ 2 := by
  rcases le_total b a with h | h
  · have := altCosSum_natCast (L := L) (a - b) (by omega)
    rwa [Nat.cast_sub h] at this
  · have := altCosSum_natCast (L := L) (b - a) (by omega)
    rw [Nat.cast_sub h] at this
    rw [← altCosSum_neg, neg_sub, this]
    ring

/-- For coprime `p`, `q` the number `p q + p + q` is odd. -/
theorem neg_one_pow_mul_mul_neg_one_pow {p q : ℕ} (hpq : Nat.Coprime p q) :
    (-1 : ℝ) ^ (p * q) * (-1) ^ p * (-1) ^ q = -1 := by
  rcases Nat.even_or_odd p with hp | hp
  · rcases Nat.even_or_odd q with hq | hq
    · exact absurd hpq (Nat.not_coprime_of_dvd_of_dvd one_lt_two hp.two_dvd hq.two_dvd)
    · rw [pow_mul, hp.neg_one_pow, one_pow, hq.neg_one_pow]
      norm_num
  · rw [pow_mul, hp.neg_one_pow]
    rcases neg_one_pow_eq_or ℝ q with h | h <;> rw [h] <;> norm_num

/-- For coprime `p, q ≥ 2`,
`∑_{0 < m < pq} (-1)^m sin (π m / p) sin (π m / q) / cos² (π m / (2 p q)) = 2 p q`. -/
theorem sum_sin_mul_sin_div_cos_sq (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) :
    ∑ m ∈ Finset.Ico 1 (p * q),
      (-1 : ℝ) ^ m * Real.sin (Real.pi * m / p) * Real.sin (Real.pi * m / q) /
        Real.cos (Real.pi * m / (2 * p * q)) ^ 2 = 2 * p * q := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hpL : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
  have hqL : q ≤ p * q := Nat.le_mul_of_pos_left q (by omega)
  have hsumL : q + p ≤ p * q := by nlinarith
  have hL1 : 1 ≤ p * q := by nlinarith
  have h1 := altCosSum_sub hqL hpL
  have h2 := altCosSum_natCast (L := p * q) (q + p) hsumL
  have hpar := neg_one_pow_mul_mul_neg_one_pow hpq
  let g : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ k * Real.sin (Real.pi * k / p) * Real.sin (Real.pi * k / q) /
      Real.sin (Real.pi * k / (2 * (p * q : ℕ))) ^ 2
  let f : ℕ → ℝ := fun m =>
    (-1 : ℝ) ^ m * Real.sin (Real.pi * m / p) * Real.sin (Real.pi * m / q) /
      Real.cos (Real.pi * m / (2 * p * q)) ^ 2
  have h3 : altCosSum (p * q) ((q : ℝ) - p) - altCosSum (p * q) ((q + p : ℕ) : ℝ) =
      2 * ∑ k ∈ Finset.Ico 1 (2 * (p * q)), g k := by
    unfold altCosSum
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : Real.pi * k * ((q : ℝ) - p) / (p * q : ℕ) =
        Real.pi * k / p - Real.pi * k / q := by
      push_cast; field_simp
    have e2 : Real.pi * k * ((q + p : ℕ) : ℝ) / (p * q : ℕ) =
        Real.pi * k / p + Real.pi * k / q := by
      push_cast; field_simp
    rw [e1, e2, Real.cos_sub, Real.cos_add]
    simp only [g]
    ring
  have hgL : g (p * q) = 0 := by
    have h : Real.sin (Real.pi * ((p * q : ℕ) : ℝ) / p) = 0 := by
      have : Real.pi * ((p * q : ℕ) : ℝ) / p = q * Real.pi := by push_cast; field_simp
      rw [this, Real.sin_nat_mul_pi]
    simp only [g, h, mul_zero, zero_mul, zero_div]
  have hadd : ∀ m : ℕ, g (m + p * q) = -f m := by
    intro m
    have e1 : Real.pi * ((m + p * q : ℕ) : ℝ) / p = Real.pi * m / p + q * Real.pi := by
      push_cast; field_simp
    have e2 : Real.pi * ((m + p * q : ℕ) : ℝ) / q = Real.pi * m / q + p * Real.pi := by
      push_cast; field_simp
    have e3 : Real.pi * ((m + p * q : ℕ) : ℝ) / (2 * (p * q : ℕ)) =
        Real.pi * m / (2 * p * q) + Real.pi / 2 := by
      push_cast; field_simp
    simp only [g, f]
    rw [e1, e2, e3, Real.sin_add_nat_mul_pi, Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two,
      pow_add]
    linear_combination ((-1 : ℝ) ^ m * Real.sin (Real.pi * m / p) * Real.sin (Real.pi * m / q) /
      Real.cos (Real.pi * m / (2 * p * q)) ^ 2) * hpar
  have hsub : ∀ m ∈ Finset.Ico 1 (p * q), g (p * q - m) = -f m := by
    intro m hm
    have hm2 : m ≤ p * q := (Finset.mem_Ico.1 hm).2.le
    have e1 : Real.pi * ((p * q - m : ℕ) : ℝ) / p = q * Real.pi - Real.pi * m / p := by
      rw [Nat.cast_sub hm2]; push_cast; field_simp
    have e2 : Real.pi * ((p * q - m : ℕ) : ℝ) / q = p * Real.pi - Real.pi * m / q := by
      rw [Nat.cast_sub hm2]; push_cast; field_simp
    have e3 : Real.pi * ((p * q - m : ℕ) : ℝ) / (2 * (p * q : ℕ)) =
        Real.pi / 2 - Real.pi * m / (2 * p * q) := by
      rw [Nat.cast_sub hm2]; push_cast; field_simp
    have e4 : (-1 : ℝ) ^ (p * q - m) = (-1) ^ (p * q) * (-1) ^ m := by
      have h := pow_sub_mul_pow (-1 : ℝ) hm2
      have h2 : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
      calc (-1 : ℝ) ^ (p * q - m) = (-1) ^ (p * q - m) * ((-1) ^ m * (-1) ^ m) := by
            rw [h2, mul_one]
        _ = (-1) ^ (p * q) * (-1) ^ m := by rw [← mul_assoc, h]
    simp only [g, f]
    rw [e1, e2, e3, e4, Real.sin_nat_mul_pi_sub, Real.sin_nat_mul_pi_sub,
      Real.sin_pi_div_two_sub]
    linear_combination ((-1 : ℝ) ^ m * Real.sin (Real.pi * m / p) * Real.sin (Real.pi * m / q) /
      Real.cos (Real.pi * m / (2 * p * q)) ^ 2) * hpar
  have hfold : ∑ k ∈ Finset.Ico 1 (2 * (p * q)), g k =
      -2 * ∑ m ∈ Finset.Ico 1 (p * q), f m := by
    rw [← Finset.sum_Ico_consecutive g hL1 (by omega : p * q ≤ 2 * (p * q)),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : p * q < 2 * (p * q)), hgL, zero_add]
    have hA : ∑ k ∈ Finset.Ico 1 (p * q), g k = ∑ m ∈ Finset.Ico 1 (p * q), -f m := by
      have h := Finset.sum_Ico_reflect g 1 (Nat.le_succ (p * q))
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at h
      rw [← h]
      exact Finset.sum_congr rfl hsub
    have hB : ∑ k ∈ Finset.Ico (p * q + 1) (2 * (p * q)), g k =
        ∑ m ∈ Finset.Ico 1 (p * q), -f m := by
      have h := Finset.sum_Ico_add' g 1 (p * q) (p * q)
      rw [show p * q + 1 = 1 + p * q by ring, show 2 * (p * q) = p * q + p * q by ring, ← h]
      exact Finset.sum_congr rfl fun m _ => hadd m
    rw [hA, hB, Finset.sum_neg_distrib]
    ring
  show ∑ m ∈ Finset.Ico 1 (p * q), f m = 2 * p * q
  push_cast at h2 h3
  linear_combination (1 / 2) * hfold + (1 / 4) * h3 - (1 / 4) * h1 + (1 / 4) * h2

end GaussSum
