import Canon.Lemmas.StateIntegral.AlgebraicTerms
import Canon.Published.StateIntegral.CoefficientField

/-!
# The coefficients of the evaluation of a state integral

The coefficients in the evaluation of a state integral at a rational point lie in
`StateIntegral.coefficientField`, the field with which the proof of the evaluation works.

## Main results

* `Published.Links.CoefficientField.exp_pow_eq`: the roots at which the coefficients are computed.
* `Published.Links.CoefficientField.coefficient_mem`: the coefficients lie in the field.
-/

namespace Published.Links.CoefficientField

open Complex Finset _root_.StateIntegral

variable {A B M N : ℕ}

/-- The cyclic dilogarithms of the evaluation lie in the field with which the proof works. -/
theorem cyclicDilogFull_mem (hB : 0 < B) (hM : 0 < M) (hN : 0 < N) {n L : ℕ} (hn : n = N ∨ n = M)
    (hn0 : 0 < n) (hnL : n * L = M * N) (hco : L.Coprime n) {x : ℂ} (hx0 : x ≠ 0)
    (hx : gluingFunction A B (x ^ n) = 1) :
    cyclicDilogFull n x (rootOfUnity L n) ∈ _root_.StateIntegral.coefficientField A B M N := by
  have hx1 := ne_one_of_gluingFunction_eq_one hB hx
  have hq : rootOfUnity L n ^ n = 1 := by
    rw [rootOfUnity_eq_pow, pow_right_comm, rootOfUnity_one_pow hn0, one_pow]
  have h := exp_rootSum_mem hM hN hB hn hn0 hnL hco hx (pow_ne_zero n hx0) (Or.inl rfl)
  rw [exp_sum] at h
  rw [cyclicDilogFull, ← prod_Ico_mul_eq_prod_Icc hn0, hq, mul_one,
    div_self (Nat.cast_ne_zero.2 hn0.ne'), cpow_one]
  refine mul_mem ?_ (sub_mem (one_mem _) (self_mem_coefficientField hn hx))
  convert h using 2 with k hk
  rw [mul_comm x, cpow_def_of_ne_zero]
  rw [rootOfUnity_eq_pow, ← pow_mul]
  exact one_sub_pow_mul_ne_zero hn0 hx1 _

/-- The numbers `exp (2πbw)` and `exp (2πw/b)` of the evaluation are an `N`-th and an `M`-th root of
`exp (2πsw)`. -/
theorem exp_pow_eq (hM : 0 < M) (hN : 0 < N) (w : ℂ) :
    exp (2 * Real.pi * √((M : ℝ) / N) * w) ^ N = exp (2 * Real.pi * √((M : ℝ) * N) * w) ∧
      exp (2 * Real.pi * w / √((M : ℝ) / N)) ^ M = exp (2 * Real.pi * √((M : ℝ) * N) * w) := by
  have hb : (ratB M N : ℂ) ≠ 0 := ofReal_ne_zero.2 (ratB_pos hM hN).ne'
  have h1 : (ratS M N : ℂ) * ratB M N = M := by exact_mod_cast ratS_mul_ratB hN
  have h2 : (N : ℂ) * ratB M N = ratS M N := by
    have hs : (ratS M N : ℂ) ≠ 0 := ofReal_ne_zero.2 (ratS_pos hM hN).ne'
    refine mul_left_cancel₀ hs ?_
    rw [mul_left_comm, h1, mul_comm]
    exact_mod_cast (ratS_mul_self M N).symm
  rw [← exp_nat_mul, ← exp_nat_mul, ← ratB, ← ratS, ← h2, ← h1, ← h2]
  refine ⟨congrArg exp (by ring), congrArg exp ?_⟩
  field_simp

/-- **The coefficients** in the evaluation of a state integral lie in the field with which the proof
works. -/
theorem coefficient_mem (hB : 0 < B) (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (P Q : ℤ) {w : ℂ} (hw : gluingFunction A B (exp (2 * Real.pi * √((M : ℝ) * N) * w)) = 1) :
    Published.StateIntegral.coefficient A B M N P Q w ∈
      _root_.StateIntegral.coefficientField A B M N := by
  obtain ⟨hx, hy⟩ := exp_pow_eq hM hN w
  have hz0 := exp_ne_zero (2 * Real.pi * √((M : ℝ) * N) * w)
  have hz1 := ne_one_of_gluingFunction_eq_one hB hw
  have hz := hx ▸ pow_mem (self_mem_coefficientField (M := M) (Or.inl rfl) (hx.symm ▸ hw)) N
  refine mul_mem (mul_mem (mul_mem ?_ (inv_mem ?_)) (mul_mem (div_mem ?_ (mul_mem (mul_mem ?_
    (pow_mem ?_ B)) (pow_mem ?_ B))) (stateSum_mem (hx.symm ▸ hw) (hy.symm ▸ hw)))) ?_
  · refine exp_mem_of_eq (exp_rat_pi_I_mem
      ((B + 3 * A * (M + N + 1) ^ 2 - 6 * M * N) / (12 * M * N))) ?_
    push_cast
    ring
  · exact mem_coefficientField_of_sq_eq_intCast (k := (M : ℤ) * N) (by
      rw [sq, ← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl)
  · have hz1' := sub_ne_zero.2 hz1.symm
    rw [cpow_def_of_ne_zero hz1']
    refine exp_mem_of_eq ((hasCoefficientRoot_of_gluing hM hN hw).2.exp_mem hz1' hM hN
      (exp_log hz1') ((2 * N + 1) * (2 * M + 1) * B)) ?_
    push_cast
    ring
  · rw [(hasDerivAt_gluingFunction hz0 hz1).deriv, hw, one_mul]
    exact mul_mem hz (add_mem (div_mem (natCast_mem _ A) hz)
      (div_mem (natCast_mem _ B) (sub_mem (one_mem _) hz)))
  · exact cyclicDilogFull_mem hB hM hN (Or.inl rfl) hN (mul_comm N M) hMN (exp_ne_zero _)
      (hx.symm ▸ hw)
  · exact cyclicDilogFull_mem hB hM hN (Or.inr rfl) hM rfl hMN.symm (exp_ne_zero _)
      (hy.symm ▸ hw)
  · have hz1' := sub_ne_zero.2 hz1.symm
    have hL : exp (A * (2 * Real.pi * √((M : ℝ) * N) * w - Real.pi * I) -
        B * log (1 - exp (2 * Real.pi * √((M : ℝ) * N) * w))) = 1 := by
      rw [exp_sub, exp_nat_mul _ A, exp_nat_mul _ B, exp_log hz1', exp_sub, exp_pi_mul_I, div_neg,
        div_one]
      refine Eq.trans ?_ hw
      simp [gluingFunction, div_eq_mul_inv]
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 hL
    have he : k * (2 * Real.pi * I) * (1 + 2 * (M + N) - 2 * I * √((M : ℝ) * N) * w) /
        (4 * M * N) = k * (1 + 2 * (M + N)) * Real.pi * I / (2 * M * N) +
          k * (Real.pi * √((M : ℝ) * N) * w / (M * N)) := by
      linear_combination (-(k * Real.pi * √((M : ℝ) * N) * w / (M * N))) * I_sq
    rw [hk, he, exp_add, exp_int_mul _ k]
    refine mul_mem ?_ (zpow_mem ?_ k)
    · refine exp_mem_of_eq (exp_rat_pi_I_mem (k * (1 + 2 * (M + N)) / (2 * M * N))) ?_
      push_cast
      ring
    · refine exp_mem_of_eq ((hasCoefficientRoot_of_gluing hM hN hw).1.exp_mem hz0 hM hN rfl 2) ?_
      push_cast
      ring

end Published.Links.CoefficientField
