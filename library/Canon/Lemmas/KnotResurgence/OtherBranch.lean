/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KnotResurgence.RegularPairCriticalPoints

/-!
# The branches of the dilogarithm at the critical points

The state integral of the figure-eight knot has two critical points, with the shapes
`e^(± π i / 3)`.  The equation for the stationary points contains a branch of the logarithm of
`1 - e^(-Z)`.  With the principal branch for `0 ≤ Im Z ≤ 2 π` alone, the second of these points
would be lost.

## Main results

* `NeumannZagierDatum.exists_mem_criticalPoints_other_branch`
-/

open Complex

open scoped Real

namespace NeumannZagierDatum

open RegularPairCriticalPoints

/-- **All branches are needed**: the figure-eight knot has a critical point with the conjugate
shapes `e^(-π i / 3)`, and no logarithms of these shapes in the strip `0 ≤ Im Z ≤ 2 π` are
stationary for the principal branch of the logarithm of `1 - e^(-Z)`. -/
theorem exists_mem_criticalPoints_other_branch :
    ∃ Z ∈ regularPair.criticalPoints, (∀ j, exp (Z j) = exp (-π * I / 3)) ∧
      ∀ Y : Fin 2 → ℂ, (∀ j, exp (Y j) = exp (-π * I / 3) ∧ 0 ≤ (Y j).im ∧ (Y j).im ≤ 2 * π) →
        ¬ ∀ i, ∑ j, ((regularPair.A i j : ℂ) * Y j +
          (regularPair.B i j : ℂ) * log (1 - exp (-Y j))) = π * I * regularPair.ν i := by
  obtain ⟨Z, hZ, h⟩ := mem_criticalShapes_regularPair.2
  refine ⟨Z, hZ, fun j => (h j).trans conj_regularShape, fun Y hY heq => ?_⟩
  have key (j : Fin 2) : (Y j).im = 5 * π / 3 ∧ (log (1 - exp (-Y j))).im = -π / 3 := by
    obtain ⟨h1, h2, h3⟩ := hY j
    constructor
    · obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h1
      have hk' := congrArg im hk
      simp at hk'
      have hπ := Real.pi_pos
      have h4 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith : (0 : ℝ) < k)
      have h5 : k < 2 := by exact_mod_cast (by nlinarith : (k : ℝ) < 2)
      obtain rfl : k = 1 := by omega
      simp at hk'
      linarith
    · have h4 := one_sub_one_div_conj_regularShape
      rw [conj_regularShape, one_div, ← exp_neg] at h4
      rw [exp_neg, h1, ← exp_neg, h4, log_exp]
      · simp
      · simp
        linarith [Real.pi_pos]
      · simp
        linarith [Real.pi_pos]
  have h := congrArg im (heq 0)
  simp [regularPair, Fin.sum_univ_two, (key 0).1, (key 0).2, (key 1).1, (key 1).2] at h
  nlinarith [Real.pi_pos]

end NeumannZagierDatum
