import Canon.Lemmas.GaussSum.Product

namespace GaussBinomial

open Finset

/-- A sum over a full period of a periodic function on `ℕ` does not change under a shift. -/
theorem sum_range_add_of_periodic {M : Type*} [AddCommGroup M] (f : ℕ → M) (r : ℕ)
    (hf : ∀ m, f (m + r) = f m) (c : ℕ) :
    ∑ m ∈ range r, f (m + c) = ∑ m ∈ range r, f m := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 := sum_range_succ' (fun m => f (m + c)) r
    have h2 := sum_range_succ (fun m => f (m + c)) r
    have h3 : f (r + c) = f (0 + c) := by rw [add_comm r c, hf, zero_add]
    have h4 : ∑ m ∈ range r, f (m + (c + 1)) = ∑ m ∈ range r, f (m + 1 + c) :=
      sum_congr rfl fun m _ => by rw [add_assoc, add_comm 1 c]
    rw [h4, ← ih]
    have h5 : ∑ k ∈ range r, f (k + 1 + c) + f (0 + c) = ∑ x ∈ range r, f (x + c) + f (r + c) := by
      rw [← h1, ← h2]
    rw [h3] at h5
    exact add_right_cancel h5

variable {K : Type*} [Field K]

/-- Completing the square: for `w^(2N+1) = 1`, the sum of `w^(k(k+1))` over a period equals
the quadratic sum of `w^(m²)` up to the factor `w^((N+1)²)`. -/
theorem sum_pow_mul_succ_mul {w : K} {N : ℕ} (hw : w ^ (2 * N + 1) = 1) :
    (∑ k ∈ range (2 * N + 1), w ^ (k * (k + 1))) * w ^ ((N + 1) ^ 2)
      = ∑ m ∈ range (2 * N + 1), w ^ (m ^ 2) := by
  have hper : ∀ m, w ^ ((m + (2 * N + 1)) ^ 2) = w ^ (m ^ 2) := by
    intro m
    have : (m + (2 * N + 1)) ^ 2 = m ^ 2 + (2 * N + 1) * (2 * m + (2 * N + 1)) := by ring
    rw [this, pow_add, pow_mul, hw, one_pow, mul_one]
  rw [← sum_range_add_of_periodic (fun m => w ^ (m ^ 2)) (2 * N + 1) hper (N + 1), sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have : (k + (N + 1)) ^ 2 = k * (k + 1) + (N + 1) ^ 2 + (2 * N + 1) * k := by ring
  rw [this, pow_add, pow_add, pow_mul w (2 * N + 1) k, hw, one_pow, mul_one]

/-- Shift by two: `w⁴ · ∑ w^(4m) w^(m²) = ∑ w^(m²)` over a period, for `w^(2N+1) = 1`. -/
theorem sum_pow_four_mul_pow_sq {w : K} {N : ℕ} (hw : w ^ (2 * N + 1) = 1) :
    (∑ m ∈ range (2 * N + 1), w ^ (4 * m) * w ^ (m ^ 2)) * w ^ 4
      = ∑ m ∈ range (2 * N + 1), w ^ (m ^ 2) := by
  have hper : ∀ m, w ^ ((m + (2 * N + 1)) ^ 2) = w ^ (m ^ 2) := by
    intro m
    have : (m + (2 * N + 1)) ^ 2 = m ^ 2 + (2 * N + 1) * (2 * m + (2 * N + 1)) := by ring
    rw [this, pow_add, pow_mul, hw, one_pow, mul_one]
  rw [← sum_range_add_of_periodic (fun m => w ^ (m ^ 2)) (2 * N + 1) hper 2, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [← pow_add, ← pow_add]
  congr 1
  ring

/-- Shift by two in the other direction: `∑ w^(-4m) w^(m²) = w^(-4) ∑ w^(m²)` over a period. -/
theorem sum_inv_pow_four_mul_pow_sq {w : K} {N : ℕ} (hw : w ^ (2 * N + 1) = 1) :
    ∑ m ∈ range (2 * N + 1), (w⁻¹) ^ (4 * m) * w ^ (m ^ 2)
      = (w⁻¹) ^ 4 * ∑ m ∈ range (2 * N + 1), w ^ (m ^ 2) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hwi : (w⁻¹) ^ (2 * N + 1) = 1 := by rw [inv_pow, hw, inv_one]
  have hper : ∀ m, (w⁻¹) ^ (4 * (m + (2 * N + 1))) * w ^ ((m + (2 * N + 1)) ^ 2)
      = (w⁻¹) ^ (4 * m) * w ^ (m ^ 2) := by
    intro m
    have e1 : (m + (2 * N + 1)) ^ 2 = m ^ 2 + (2 * N + 1) * (2 * m + (2 * N + 1)) := by ring
    have e2 : 4 * (m + (2 * N + 1)) = 4 * m + (2 * N + 1) * 4 := by ring
    rw [e1, e2, pow_add, pow_add, pow_mul w (2 * N + 1), pow_mul w⁻¹ (2 * N + 1), hw, hwi,
      one_pow, one_pow, mul_one, mul_one]
  rw [← sum_range_add_of_periodic (fun m => (w⁻¹) ^ (4 * m) * w ^ (m ^ 2)) (2 * N + 1) hper 2,
    mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have e1 : (m + 2) ^ 2 = m ^ 2 + (4 * m + 4) := by ring
  have e2 : 4 * (m + 2) = (4 * m + 4) + 4 := by ring
  have e3 : (w⁻¹) ^ (4 * m + 4) * w ^ (4 * m + 4) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hw0, one_pow]
  rw [e1, e2, pow_add w, pow_add w⁻¹]
  linear_combination ((w⁻¹) ^ 4 * w ^ (m ^ 2)) * e3

/-- The twisted sum of squared quantum-integer numerators over a period, reduced to the
quadratic sum: for `w^(2N+1) = 1`,
`∑_{n < 2N} (w^(2(n+1)) - w^(-2(n+1)))² w^(n(n+2)) = 2 (w⁻⁵ - w⁻¹) ∑_{m < 2N+1} w^(m²)`. -/
theorem sum_sq_sub_mul_pow {w : K} {N : ℕ} (hw : w ^ (2 * N + 1) = 1) :
    ∑ n ∈ range (2 * N), (w ^ (2 * (n + 1)) - (w⁻¹) ^ (2 * (n + 1))) ^ 2 * w ^ (n * (n + 2))
      = 2 * ((w⁻¹) ^ 5 - w⁻¹) * ∑ m ∈ range (2 * N + 1), w ^ (m ^ 2) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  set Q := ∑ m ∈ range (2 * N + 1), w ^ (m ^ 2) with hQ
  have h1 := sum_pow_four_mul_pow_sq hw
  have h2 := sum_inv_pow_four_mul_pow_sq hw
  rw [← hQ] at h1 h2
  -- the summand as a function of `m = n + 1`
  have hF : ∀ n : ℕ, (w ^ (2 * (n + 1)) - (w⁻¹) ^ (2 * (n + 1))) ^ 2 * w ^ (n * (n + 2))
      = (w ^ (4 * (n + 1)) * w ^ ((n + 1) ^ 2) + (w⁻¹) ^ (4 * (n + 1)) * w ^ ((n + 1) ^ 2)
          - 2 * w ^ ((n + 1) ^ 2)) * w⁻¹ := by
    intro n
    have e1 : (n + 1) ^ 2 = n * (n + 2) + 1 := by ring
    have e2 : w ^ (2 * (n + 1)) * (w⁻¹) ^ (2 * (n + 1)) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
    have e3 : w ^ (4 * (n + 1)) = w ^ (2 * (n + 1)) * w ^ (2 * (n + 1)) := by
      rw [← pow_add]; congr 1; ring
    have e4 : (w⁻¹) ^ (4 * (n + 1)) = (w⁻¹) ^ (2 * (n + 1)) * (w⁻¹) ^ (2 * (n + 1)) := by
      rw [← pow_add]; congr 1; ring
    have e5 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
    rw [e1, pow_succ, e3, e4]
    linear_combination (-2 * w ^ (n * (n + 2))) * e2
      - ((w ^ (2 * (n + 1)) * w ^ (2 * (n + 1)) + (w⁻¹) ^ (2 * (n + 1)) * (w⁻¹) ^ (2 * (n + 1))
          - 2) * w ^ (n * (n + 2))) * e5
  rw [sum_congr rfl fun n _ => hF n, ← sum_mul]
  have h3 := sum_range_succ' (fun m => w ^ (4 * m) * w ^ (m ^ 2) + (w⁻¹) ^ (4 * m) * w ^ (m ^ 2)
      - 2 * w ^ (m ^ 2)) (2 * N)
  simp only [mul_zero, pow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_one] at h3
  have h4 : ∑ m ∈ range (2 * N + 1), (w ^ (4 * m) * w ^ (m ^ 2) + (w⁻¹) ^ (4 * m) * w ^ (m ^ 2)
      - 2 * w ^ (m ^ 2))
      = (∑ m ∈ range (2 * N + 1), w ^ (4 * m) * w ^ (m ^ 2))
        + (w⁻¹) ^ 4 * Q - 2 * Q := by
    rw [sum_sub_distrib, sum_add_distrib, h2, ← mul_sum]
  have e6 : w ^ 4 * (w⁻¹) ^ 4 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  have h5 : ∑ m ∈ range (2 * N + 1), w ^ (4 * m) * w ^ (m ^ 2) = (w⁻¹) ^ 4 * Q := by
    linear_combination (w⁻¹) ^ 4 * h1 - (∑ m ∈ range (2 * N + 1), w ^ (4 * m) * w ^ (m ^ 2)) * e6
  rw [h4, h5] at h3
  have h6 : ∑ k ∈ range (2 * N), (w ^ (4 * (k + 1)) * w ^ ((k + 1) ^ 2)
      + (w⁻¹) ^ (4 * (k + 1)) * w ^ ((k + 1) ^ 2) - 2 * w ^ ((k + 1) ^ 2))
      = (w⁻¹) ^ 4 * Q + (w⁻¹) ^ 4 * Q - 2 * Q := by
    linear_combination -h3
  rw [h6]
  ring


/-- `(-1)^(n(n+2)) = (-1)^n`. -/
theorem neg_one_pow_mul_add_two (n : ℕ) : (-1 : K) ^ (n * (n + 2)) = (-1) ^ n := by
  have h : n * (n + 2) = n + n * (n + 1) := by ring
  rw [h, pow_add, (Nat.even_mul_succ_self n).neg_one_pow, mul_one]

/-- `(-1)^(n²) = (-1)^n`. -/
theorem neg_one_pow_sq (n : ℕ) : (-1 : K) ^ (n ^ 2) = (-1) ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    have h : (m + 1) ^ 2 = (m + 1) + m * (m + 1) := by ring
    rw [h, pow_add, (Nat.even_mul_succ_self m).neg_one_pow, mul_one]

/-- The twisted Kirby-colour sum in a field, for the inverse twist: if `A^(2N+1) = -1` and `A²`
is a primitive `(2N+1)`-th root of unity, then
`∑_{n<2N} (A^(2(n+1)) - A^(-2(n+1)))² ((-1)^n A^(n(n+2)))⁻¹
  = 2 (-1)^N A (1 - A⁴) A^(-N²) ∏_{j<N} (1 - A^(2(2j+1)))`. -/
theorem sum_sq_sub_mul_inv_twist {A : K} {N : ℕ} (hA : A ^ (2 * N + 1) = -1)
    (hζ : IsPrimitiveRoot (A ^ 2) (2 * N + 1)) :
    ∑ n ∈ range (2 * N), (A ^ (2 * (n + 1)) - (A⁻¹) ^ (2 * (n + 1))) ^ 2
        * ((-1) ^ n * A ^ (n * (n + 2)))⁻¹
      = 2 * (-1) ^ N * A * (1 - A ^ 4) * (A⁻¹) ^ (N ^ 2)
        * ∏ j ∈ range N, (1 - (A ^ 2) ^ (2 * j + 1)) := by
  have hA0 : A ≠ 0 := by
    rintro rfl
    have h0 : (0 : K) ^ (2 * N + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
    rw [h0] at hA
    exact one_ne_zero (neg_eq_zero.mp hA.symm)
  have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  set w : K := -A⁻¹ with hwdef
  have hwinv : w⁻¹ = -A := by rw [hwdef, inv_neg, inv_inv]
  have hw : w ^ (2 * N + 1) = 1 := by
    rw [hwdef, neg_pow, inv_pow, hA, Odd.neg_one_pow ⟨N, rfl⟩]
    norm_num
  -- termwise rewriting in terms of `w`
  have hterm : ∀ n : ℕ, (A ^ (2 * (n + 1)) - (A⁻¹) ^ (2 * (n + 1))) ^ 2
        * ((-1) ^ n * A ^ (n * (n + 2)))⁻¹
      = (w ^ (2 * (n + 1)) - (w⁻¹) ^ (2 * (n + 1))) ^ 2 * w ^ (n * (n + 2)) := by
    intro n
    have e1 : w ^ (2 * (n + 1)) = (A⁻¹) ^ (2 * (n + 1)) := by
      rw [hwdef, neg_pow, (even_two_mul (n + 1)).neg_one_pow, one_mul]
    have e2 : (w⁻¹) ^ (2 * (n + 1)) = A ^ (2 * (n + 1)) := by
      rw [hwinv, neg_pow, (even_two_mul (n + 1)).neg_one_pow, one_mul]
    have e3 : w ^ (n * (n + 2)) = ((-1) ^ n * A ^ (n * (n + 2)))⁻¹ := by
      rw [hwdef, neg_pow, neg_one_pow_mul_add_two, mul_inv, inv_pow]
      congr 1
      rcases Nat.even_or_odd n with h | h
      · rw [h.neg_one_pow, inv_one]
      · rw [h.neg_one_pow]; norm_num
    rw [e1, e2, e3]
    ring
  rw [sum_congr rfl fun n _ => hterm n, sum_sq_sub_mul_pow hw, ← sum_pow_mul_succ_mul hw]
  -- the triangular sum
  have htri : ∑ k ∈ range (2 * N + 1), w ^ (k * (k + 1))
      = ∑ k ∈ range (2 * N + 1), ((A ^ 2) ^ tri k)⁻¹ := by
    refine sum_congr rfl fun k _ => ?_
    rw [← two_mul_tri k, pow_mul, ← inv_pow]
    congr 1
    rw [hwdef, neg_sq, inv_pow]
  rw [htri, sum_inv_pow_tri hζ, hwinv]
  have e5 : w ^ ((N + 1) ^ 2) = (-1) ^ N * (A⁻¹) ^ (N ^ 2) := by
    have h1 : (A⁻¹) ^ ((N + 1) ^ 2) = (A⁻¹) ^ (N ^ 2) * (A⁻¹) ^ (2 * N + 1) := by
      rw [← pow_add]; congr 1; ring
    have h2 : (A⁻¹) ^ (2 * N + 1) = -1 := by
      rw [inv_pow, hA]; norm_num
    have h3 : (-1 : K) ^ ((N + 1) ^ 2) = -(-1) ^ N := by
      rw [neg_one_pow_sq, pow_succ]; ring
    rw [hwdef, neg_pow, h1, h2, h3]
    ring
  have e6 : (-A) ^ 5 - -A = A * (1 - A ^ 4) := by ring
  rw [e5, e6]
  ring

/-- The untwisted Kirby-colour sum in a field: if `A²` is a primitive root of unity of odd order
`2N+1`, then `∑_{n<2N} (A^(2(n+1)) - A^(-2(n+1)))² = -2 (2N+1)`. -/
theorem sum_sq_sub {A : K} {N : ℕ} (hζ : IsPrimitiveRoot (A ^ 2) (2 * N + 1)) (hN : 0 < N) :
    ∑ n ∈ range (2 * N), (A ^ (2 * (n + 1)) - (A⁻¹) ^ (2 * (n + 1))) ^ 2
      = -2 * (2 * N + 1) := by
  have hA0 : A ≠ 0 := by
    rintro rfl
    have := hζ.ne_zero (Nat.succ_ne_zero _)
    simp at this
  have hcop : Nat.Coprime 2 (2 * N + 1) := Nat.coprime_two_left.mpr ⟨N, rfl⟩
  have h4 : IsPrimitiveRoot (A ^ 4) (2 * N + 1) := by
    have := hζ.pow_of_coprime 2 hcop
    rwa [← pow_mul] at this
  have h4i : IsPrimitiveRoot ((A⁻¹) ^ 4) (2 * N + 1) := by
    rw [inv_pow]; exact h4.inv
  have hlt : 1 < 2 * N + 1 := by omega
  have g1 := h4.geom_sum_eq_zero hlt
  have g2 := h4i.geom_sum_eq_zero hlt
  rw [sum_range_succ'] at g1 g2
  simp only [pow_zero] at g1 g2
  have hterm : ∀ n : ℕ, (A ^ (2 * (n + 1)) - (A⁻¹) ^ (2 * (n + 1))) ^ 2
      = (A ^ 4) ^ (n + 1) + ((A⁻¹) ^ 4) ^ (n + 1) - 2 := by
    intro n
    have e2 : A ^ (2 * (n + 1)) * (A⁻¹) ^ (2 * (n + 1)) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hA0, one_pow]
    have e3 : (A ^ 4) ^ (n + 1) = A ^ (2 * (n + 1)) * A ^ (2 * (n + 1)) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have e4 : ((A⁻¹) ^ 4) ^ (n + 1) = (A⁻¹) ^ (2 * (n + 1)) * (A⁻¹) ^ (2 * (n + 1)) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e3, e4]
    linear_combination (-2 : K) * e2
  rw [sum_congr rfl fun n _ => hterm n, sum_sub_distrib, sum_add_distrib, sum_const, card_range]
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination g1 + g2

end GaussBinomial
