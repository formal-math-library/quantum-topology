import Canon.Lemmas.JonesRep.Cable.LamPhase
import Canon.Lemmas.JonesRep.Cable.SpectrumRec

/-!
# The scalar of the top channel is not a scalar of another channel

The crossing of two cables of `m` strands acts on the channel `2 m + 1 - 2 j` as the scalar
`JonesRep.Cable.lam r m j`, and `lam r m j / lam r m 0 = (-1) ^ j A ^ (2 j (2 m + 1 - j))`. A
number `(-1) ^ j A ^ (2 K)` is `1` only if `r` divides `K`
(`JonesRep.neg_one_pow_mul_kauffmanA_pow_ne_one`). Hence the scalar `lam r m 0` of the top
channel differs from `lam r m j` unless `r` divides `j (2 m + 1 - j)`
(`JonesRep.Cable.lam_ne_lam_zero`); this holds for all channels `0 < j ≤ m` of the models
`(r, m) = (7, 2), (9, 2), (9, 3)`.
-/

namespace JonesRep

open Complex

/-- A number `(-1) ^ j A ^ (2 K)`, with `A` the number of the path model at `r`, is `1` only if
`r` divides `K`. -/
theorem neg_one_pow_mul_kauffmanA_pow_ne_one {r : ℕ} (hr : 0 < r) {j K : ℕ} (h : ¬ r ∣ K) :
    (-1 : ℂ) ^ j * kauffmanA r ^ (2 * K) ≠ 1 := by
  intro h1
  have h2 := neg_one_pow_mul_kauffmanA_pow_mul_inv_pow hr j (2 * K) 0
  rw [pow_zero, mul_one, h1] at h2
  have hζ := isPrimitiveRoot_exp (4 * r) (by omega)
  obtain ⟨c, hc⟩ := (hζ.pow_eq_one_iff_dvd _).1 h2.symm
  apply h
  have e1 : r * j + (r - 1) * K = r * (2 * c) := by
    have e : 2 * (r * j + (r - 1) * K) = 2 * (r * (2 * c)) := by
      calc 2 * (r * j + (r - 1) * K)
          = 2 * r * j + (r - 1) * (2 * K) + (3 * r + 1) * 0 := by ring
        _ = 4 * r * c := hc
        _ = 2 * (r * (2 * c)) := by ring
    omega
  have e2 : r * j + r * K = r * (2 * c) + K := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel] at e1
    rw [← e1]
    ring
  have e3 : r ∣ r * (2 * c) + K := ⟨j + K, by rw [← e2]; ring⟩
  exact (Nat.dvd_add_right (Dvd.intro _ rfl)).1 e3

namespace Cable

/-- The scalar of the crossing of two cables on the top channel differs from its scalar on the
channel `2 m + 1 - 2 j` unless `r` divides `j (2 m + 1 - j)`. -/
theorem lam_ne_lam_zero {r m j : ℕ} (hr : 0 < r) (h : ¬ r ∣ j * (2 * m + 1 - j)) :
    lam r m j ≠ lam r m 0 := by
  intro e
  rw [lam_zero, lam, mul_assoc 2 j] at e
  have hA : (kauffmanA r)⁻¹ ^ (m * m) ≠ 0 := pow_ne_zero _ (inv_ne_zero (kauffmanA_ne_zero r))
  exact neg_one_pow_mul_kauffmanA_pow_ne_one hr h (mul_right_cancel₀ hA (e.trans (one_mul _).symm))

/-- At `r = 7` the scalar of the top channel of two cables of two strands differs from the
scalars of the other channels. -/
theorem lam_seven_two_ne_lam_zero {j : ℕ} (h0 : 0 < j) (hj : j ≤ 2) : lam 7 2 j ≠ lam 7 2 0 := by
  refine lam_ne_lam_zero (by norm_num) ?_
  interval_cases j <;> decide

/-- At `r = 9` the scalar of the top channel of two cables of two strands differs from the
scalars of the other channels. -/
theorem lam_nine_two_ne_lam_zero {j : ℕ} (h0 : 0 < j) (hj : j ≤ 2) : lam 9 2 j ≠ lam 9 2 0 := by
  refine lam_ne_lam_zero (by norm_num) ?_
  interval_cases j <;> decide

/-- At `r = 9` the scalar of the top channel of two cables of three strands differs from the
scalars of the other channels. -/
theorem lam_nine_three_ne_lam_zero {j : ℕ} (h0 : 0 < j) (hj : j ≤ 3) : lam 9 3 j ≠ lam 9 3 0 := by
  refine lam_ne_lam_zero (by norm_num) ?_
  interval_cases j <;> decide

end Cable

end JonesRep
