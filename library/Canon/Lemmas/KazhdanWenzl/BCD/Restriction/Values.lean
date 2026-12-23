/-
The values of the quadratic polynomials of the first column.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Series

/-!
# The values of the polynomials of the first column

The values of `TubaWenzl.Param.colPoly n` at the eigenvalues of the steps from `[1 ^ n]` up and
aside, and the differences of the eigenvalues of the three steps, as products of (shifted)
quantum integers. They give the residues of the generating function: the ratios of the
`q`-dimensions of the neighbours to that of `[1 ^ n]`.
-/

namespace TubaWenzl

namespace Param

variable {k : Type*} [Field k] (P : Param k)

/-- At the eigenvalue of the step down the column the column polynomial is its first product. -/
theorem colPoly_up (n : ℕ) :
    P.colPoly n (P.up n) = -((P.r : k)⁻¹ * ((P.q : k) ^ (n : ℤ))⁻¹ *
      ((P.shifted (-2 * n) + 1) * P.shifted (1 - n))) := by
  rw [colPoly, sub_self, zero_mul, add_zero]

/-- The rational identity behind the value of the column polynomial at the step aside. -/
private theorem side_identity {q r z n e η : k} (hq : q ≠ 0) (hr : r ≠ 0) (hz : z ≠ 0)
    (hη : η = q - q⁻¹) (hn : z - z⁻¹ = η * n) (he : r - r⁻¹ = η * e) :
    -(r⁻¹ * z⁻¹ * ((z⁻¹ ^ 2 * e - r⁻¹ * (n * (z + z⁻¹)) + 1) *
          (q * z⁻¹ * e + r⁻¹ * (z - q * n)))) +
        (q - -(z⁻¹ * n)) * ((1 + e) * (q + -(z⁻¹ * n)) +
            (e * (q - q / z ^ 2 - z ^ 2 / (q * r ^ 2)) +
              (q * n / z + z / q * r⁻¹ * (e / z - n / r)) / r -
              (1 + e) * (-(z⁻¹ * n) + (-(r⁻¹ * e) - r⁻¹ ^ 2 * (z / q) * (z - q * n)) + q))) =
      q * r⁻¹ * (q ^ 2 * e + r⁻¹ * (q + q⁻¹) + 1) * n *
        (q * z⁻¹ * e + r⁻¹ * (z - q * n)) := by
  by_cases h0 : η = 0
  · subst h0
    have hq2 : q = 1 ∨ q = -1 := by
      rw [← mul_self_eq_one_iff]
      field_simp at hη
      linear_combination -hη
    have hz2 : z = 1 ∨ z = -1 := by
      rw [← mul_self_eq_one_iff]
      rw [zero_mul] at hn
      field_simp at hn
      linear_combination hn
    have hr2 : r = 1 ∨ r = -1 := by
      rw [← mul_self_eq_one_iff]
      rw [zero_mul] at he
      field_simp at he
      linear_combination he
    rcases hq2 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> rcases hr2 with rfl | rfl <;>
      · simp only [inv_one, inv_neg, div_one, div_neg, one_pow, neg_sq]
        ring
  · have hn' : n = (z - z⁻¹) / η := by rw [hn, mul_div_cancel_left₀ _ h0]
    have he' : e = (r - r⁻¹) / η := by rw [he, mul_div_cancel_left₀ _ h0]
    subst hn' he'
    field_simp
    subst hη
    field_simp
    ring

/-- The shifted quantum integer of argument `-2n` in terms of `q ^ n` and the quantum integer
`[n]`. -/
theorem shifted_neg_two_mul (n : ℤ) :
    P.shifted (-2 * n) = ((P.q : k) ^ n)⁻¹ ^ 2 * (P.d - 1) -
      (P.r : k)⁻¹ * (P.qz n * ((P.q : k) ^ n + ((P.q : k) ^ n)⁻¹)) := by
  have hq := P.q.ne_zero
  have hz := zpow_ne_zero n hq
  rw [shifted, show -2 * n = -(n + n) by ring, qz_neg, qz_add, zpow_neg, zpow_neg,
    zpow_add₀ hq]
  field_simp
  ring

/-- The shifted quantum integer of argument `1 - n` in terms of `q ^ n` and the quantum integer
`[n]`. -/
theorem shifted_one_sub (n : ℤ) :
    P.shifted (1 - n) = P.q * ((P.q : k) ^ n)⁻¹ * (P.d - 1) +
      (P.r : k)⁻¹ * ((P.q : k) ^ n - P.q * P.qz n) := by
  rw [shifted, zpow_sub₀ P.q.ne_zero, zpow_one, sub_eq_add_neg (1 : ℤ), qz_add, qz_neg, qz_one,
    neg_neg, zpow_one]
  ring

/-- The column polynomial at the eigenvalue `q` of the step aside is a product of quantum
integers. -/
theorem colPoly_side (n : ℕ) :
    P.colPoly n P.q = P.q * (P.r : k)⁻¹ * (P.shifted 2 + 1) * P.qz n * P.shifted (1 - n) := by
  have hq := P.q.ne_zero
  have hz := zpow_ne_zero (n : ℤ) hq
  have h1 := P.eta_mul_qz (n : ℤ)
  rw [zpow_neg] at h1
  have hs := P.skein
  rw [show (P.q : k) - (P.q : k)⁻¹ = P.eta from rfl] at hs
  have key := side_identity hq P.r.ne_zero hz rfl h1.symm hs
  rw [show 1 + (P.d - 1) = P.d by ring] at key
  have e2 : P.shifted 2 = (P.q : k) ^ 2 * (P.d - 1) + (P.r : k)⁻¹ * ((P.q : k) + (P.q : k)⁻¹) := by
    rw [shifted, qz_two, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [colPoly, shifted_neg_two_mul, shifted_one_sub, e2, up_eq, down_eq]
  exact key

/-- The leading coefficient of the polynomial is the loop value. -/
theorem colPoly_second_difference (n : ℕ) :
    P.colPoly n 1 + P.colPoly n (-1) - 2 * P.colPoly n 0 = 2 * P.d := by
  simp only [colPoly]
  ring

/-- The eigenvalues of the steps down and aside differ by a multiple of `[n + 1]`. -/
theorem up_sub_side (n : ℕ) :
    P.up n - P.q = -((P.q : k) / (P.q : k) ^ (n : ℤ) * P.qz (n + 1)) := by
  have hq := P.q.ne_zero
  have hz := zpow_ne_zero (n : ℤ) hq
  have h1 := P.eta_mul_qz (n : ℤ)
  rw [zpow_neg, eta] at h1
  rw [up_eq, add_comm (n : ℤ) 1, qz_add, qz_one, zpow_neg, zpow_one]
  field_simp at h1 ⊢
  grobner

/-- The eigenvalues of the steps aside and back differ by a multiple of a shifted quantum integer.
-/
theorem side_sub_down (n : ℕ) :
    (P.q : k) - P.down n = (P.q : k) ^ (n : ℤ) * (P.r : k)⁻¹ * P.shifted (2 - n) := by
  have hq := P.q.ne_zero
  have hr := P.r.ne_zero
  have hz := zpow_ne_zero (n : ℤ) hq
  have hs := P.skein
  have h1 := P.eta_mul_qz (n : ℤ)
  rw [zpow_neg] at h1
  rw [eta] at h1
  rw [down_eq, shifted, show (2 : ℤ) - n = 2 + -(n : ℤ) by ring, qz_add, qz_neg, qz_two, neg_neg,
    zpow_add₀ hq, zpow_neg, zpow_two]
  field_simp at h1 hs ⊢
  grobner

/-- The eigenvalues of the steps down and back differ by a multiple of a shifted quantum integer.
-/
theorem up_sub_down (n : ℕ) :
    P.up n - P.down n = (P.r : k)⁻¹ * (P.q : k)⁻¹ * P.shifted (1 - 2 * n) := by
  have hq := P.q.ne_zero
  have hr := P.r.ne_zero
  have hz := zpow_ne_zero (n : ℤ) hq
  have hs := P.skein
  have h1 := P.eta_mul_qz (n : ℤ)
  rw [zpow_neg] at h1
  rw [eta] at h1
  rw [up_eq, down_eq, shifted, show (1 : ℤ) - 2 * n = 1 + -(n + n : ℤ) by ring, qz_add, qz_neg,
    qz_add, qz_one, neg_neg, zpow_add₀ hq, zpow_neg, zpow_neg, zpow_add₀ hq, zpow_one]
  field_simp at h1 hs ⊢
  grobner

/-- The quantum integers satisfy the identity of Cassini. -/
theorem qz_cassini (j : ℤ) : P.qz j ^ 2 - P.qz (j - 1) * P.qz (j + 1) = 1 := by
  have hq := P.q.ne_zero
  have hj := zpow_ne_zero j hq
  have h := P.eta_mul_qz j
  rw [eta, zpow_neg] at h
  rw [show j - 1 = -1 + j by ring, add_comm j 1, qz_add, qz_add, qz_neg, qz_one, zpow_neg,
    zpow_neg, zpow_one]
  field_simp at h ⊢
  grobner

/-- The shifted quantum integers satisfy the identity of Cassini. -/
theorem shifted_cassini (j : ℤ) :
    P.shifted j ^ 2 - 1 = P.shifted (j - 1) * P.shifted (j + 1) := by
  have hq := P.q.ne_zero
  have hr := P.r.ne_zero
  have hj := zpow_ne_zero j hq
  have h := P.eta_mul_shifted j
  rw [eta, zpow_neg] at h
  rw [sub_eq_add_neg j, shifted_add, shifted_add, qz_neg, qz_one, zpow_neg, zpow_neg, zpow_one]
  field_simp at h ⊢
  grobner

/-- An identity between the squares of neighbouring quantum integers and those of about twice the
length. -/
theorem double_length_identity (N : ℤ) :
    (1 + P.qz (2 * N - 1)) * P.qz (N + 1) ^ 2 - (P.qz (2 * N + 1) + 1) * P.qz N ^ 2 =
      P.qz 2 * P.qz N * P.qz (N + 1) := by
  have hq := P.q.ne_zero
  have hN := zpow_ne_zero N hq
  have h := P.eta_mul_qz N
  rw [eta, zpow_neg] at h
  rw [show 2 * N - 1 = -1 + (N + N) by ring, show 2 * N + 1 = 1 + (N + N) by ring, add_comm N 1,
    qz_two, qz_add, P.qz_add 1 (N + N), P.qz_add 1 N, qz_add, qz_neg, qz_one]
  simp only [zpow_neg, zpow_one, zpow_add₀ hq]
  field_simp at h ⊢
  grobner

end Param

end TubaWenzl
