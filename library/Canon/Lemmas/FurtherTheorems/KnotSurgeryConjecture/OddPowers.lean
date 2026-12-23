import Canon.Lemmas.FurtherNotions.GukovManolescu.HalfPowers

/-!
# Comparison of integer powers of `s` as `s → 0`

A power of `s` is no combination of other integer powers of `s`, up to higher order.

## Main results

* `FurtherTheorems.KnotSurgeryConjecture.eq_zero_of_isBigO_zpow`
-/

open Asymptotics Filter
open scoped Topology

namespace FurtherTheorems.KnotSurgeryConjecture

/-- If `c s^p` agrees with a combination of other powers of `s` up to a higher order, then
`c = 0`. -/
theorem eq_zero_of_isBigO_zpow {c : ℝ} {p r : ℤ} (hp : p < r) {m : ℕ} {b : ℕ → ℝ} {e : ℕ → ℤ}
    (he : ∀ j < m, e j ≠ p)
    (h : (fun s : ℝ => c * s ^ p - ∑ j ∈ Finset.range m, b j * s ^ e j) =O[𝓝[>] 0]
      fun s => s ^ r) : c = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 0 ≤ p + M ∧ ∀ j < m, 0 ≤ e j + M := by
    refine ⟨p.natAbs + ∑ j ∈ Finset.range m, (e j).natAbs, by omega, fun j hj => ?_⟩
    have := Finset.single_le_sum (f := fun j => (e j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hj)
    omega
  let P : Polynomial ℝ := Polynomial.C c * Polynomial.X ^ (p + M).toNat -
    ∑ j ∈ Finset.range m, Polynomial.C (b j) * Polynomial.X ^ (e j + M).toNat
  have hs : ∀ {s : ℝ} {i : ℤ}, 0 < s → 0 ≤ i + M → s ^ i * s ^ M = s ^ (i + M).toNat :=
    fun {s i} hs hi => by
      rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hi, zpow_add₀ hs.ne']
  have hP : (fun s : ℝ => P.eval s) =O[𝓝[>] 0] fun s => s ^ (r + M).toNat := by
    refine (h.mul (isBigO_refl (fun s : ℝ => s ^ M) (𝓝[>] 0))).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (h0 : 0 < s)
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum, sub_mul, Finset.sum_mul,
        mul_assoc]
      rw [hs h0 hM.1]
      exact congrArg _ (Finset.sum_congr rfl fun j hj => by
          rw [hs h0 (hM.2 j (Finset.mem_range.1 hj))])
    · filter_upwards [self_mem_nhdsWithin] with s (h0 : 0 < s)
      exact hs h0 (by omega)
  have h0 := FurtherNotions.GukovManolescu.coeff_eq_zero_of_isBigO hP (i := (p + M).toNat) (by omega)
  simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, if_true, mul_one] at h0
  rwa [Finset.sum_eq_zero fun j hj => ?_, sub_zero] at h0
  have := he j (Finset.mem_range.1 hj)
  have := hM.2 j (Finset.mem_range.1 hj)
  rw [if_neg (by omega), mul_zero]

end FurtherTheorems.KnotSurgeryConjecture
