/-
A series of chord diagrams on which the removal of a chord acts as a scalar is an exponential times
its unframed part.
-/
import Canon.Lemmas.Kontsevich.FramedSplitting
import Canon.Lemmas.Kontsevich.Pushoff.LeaveOut

/-!
# Series on which the removal of a chord acts as a scalar

Let `Z` be a series of chord diagrams on a circle such that leaving out one chord, in all ways, from
its term of degree `m + 1` gives `κ` times the term of degree `m`.  Then the deframing operator
takes `Z` to `exp (-κ Θ) Z`, so that `Z` is `exp (κ Θ)` times the lift of its unframed part.

## Main results

* `Kontsevich.Pushoff.eq_expTheta_mul_toFramed`
-/

open ChordDiagram Finset

noncomputable section

namespace Kontsevich

namespace Pushoff

/-- Leaving out `i` chords from a series on which leaving out one chord acts as the scalar `κ`. -/
theorem leaveOut_apply {Z : Space.Completed ℂ 1} {κ : ℂ}
    (h : ∀ m, leaveOut 1 (Z (m + 1) : Space ℂ 1) = κ • (Z m : Space ℂ 1)) (i m : ℕ) :
    leaveOut i (Z (m + i) : Space ℂ 1) = (κ ^ i / (i.factorial : ℂ)) • (Z m : Space ℂ 1) := by
  induction i generalizing m with
  | zero => rw [leaveOut_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]; rfl
  | succ i ih =>
    have h1 := leaveOut_one_leaveOut i (Z (m + 1 + i) : Space ℂ 1)
    rw [ih, map_smul, h, smul_smul] at h1
    have h2 : (i : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero i
    rw [show m + (i + 1) = m + 1 + i by ring, ← inv_smul_smul₀ h2 (leaveOut (i + 1) _), ← h1,
      smul_smul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    congr 1
    have h3 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    field_simp
    ring

/-- **A series on which the removal of a chord acts as the scalar `κ`** is the product of the series
`exp (κ Θ)` and of its unframed part, regarded as a series of chord diagrams. -/
theorem eq_expTheta_mul_toFramed {Z : Space.Completed ℂ 1} {κ : ℂ}
    (h : ∀ m, leaveOut 1 (Z (m + 1) : Space ℂ 1) = κ • (Z m : Space ℂ 1)) :
    Z = framedIntegral.expTheta κ *
      framedIntegral.toFramed (Space.Completed.toReduced ℂ 1 Z) := by
  have hlift : framedIntegral.toFramed (Space.Completed.toReduced ℂ 1 Z) =
      framedIntegral.expTheta (-κ) * Z := by
    funext n
    refine Subtype.ext ((unframedSection_toReduced ℂ (Z n : Space ℂ 1)).trans ?_)
    rw [deframe_eq_sum_leaveOut (Z n).2, Space.Completed.mul_apply,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 (mem_range.1 hi))
    rw [leaveOut_apply h, Nat.add_sub_cancel]
    change _ = ((-κ) ^ i / (i.factorial : ℂ)) •
      Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ i * (Z m : Space ℂ 1)
    rw [mul_smul_comm, smul_smul, smul_mul_assoc, neg_pow κ, mul_div_assoc]
  have hone : framedIntegral.expTheta 0 = 1 := by
    funext d
    refine Subtype.ext ?_
    rw [Space.Completed.one_apply]
    change ((0 : ℂ) ^ d / (d.factorial : ℂ)) •
      Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d = _
    cases d with
    | zero =>
      rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, if_pos rfl]
    | succ d => rw [zero_pow d.succ_ne_zero, zero_div, zero_smul, if_neg d.succ_ne_zero]
  rw [hlift, ← mul_assoc, ← framedIntegral.expTheta_add, add_neg_cancel, hone, one_mul]

end Pushoff

end Kontsevich

end
