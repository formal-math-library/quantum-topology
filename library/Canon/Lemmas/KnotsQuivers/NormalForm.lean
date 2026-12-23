/-
The normal form of the motivic series of a symmetric quiver.
-/
import Canon.Algebra.BigOperators.QPochhammer
import Canon.KnotsQuivers.MotivicSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The normal form of the motivic series

As `∏_{k ≤ n} 1 / (1 - q ^ (-2 k)) = (-1) ^ n q ^ (n (n + 1)) / (q²; q²)_n`, the motivic series
has the coefficient `(-q) ^ (d · C · d) q ^ |d| / ∏ (q²; q²)_{d i}` at `d`.
-/

noncomputable section

namespace KnotsQuivers

/-- No positive power of the indeterminate of `ℚ(q)` is one. -/
theorem ratFuncX_pow_ne_one {n : ℕ} (hn : n ≠ 0) : (RatFunc.X : RatFunc ℚ) ^ n ≠ 1 := fun h => by
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h
  simpa [hn] using congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h)

/-- The coefficients of the motivic series over `q`-Pochhammer symbols. -/
theorem coeff_motivicSeries {σ : Type*} [Fintype σ] (C : Matrix σ σ ℤ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (motivicSeries C) =
      (-RatFunc.X : RatFunc ℚ) ^ quadraticForm C d /
          (∏ i, qPochhammerSelf ((RatFunc.X : RatFunc ℚ) ^ 2) (d i)) *
        RatFunc.X ^ (∑ i, d i) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hsq : ∀ n : ℕ, (-RatFunc.X : RatFunc ℚ) ^ (-((n : ℤ) ^ 2)) *
      ∏ k ∈ Finset.Icc 1 n, (1 - (RatFunc.X : RatFunc ℚ) ^ (-2 * (k : ℤ)))⁻¹ =
      RatFunc.X ^ n / qPochhammerSelf (RatFunc.X ^ 2) n := by
    intro n
    induction n with
    | zero => simp [qPochhammerSelf]
    | succ n ih =>
      rw [qPochhammerSelf] at ih ⊢
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1),
        Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1),
        show (-((↑(n + 1) : ℤ) ^ 2)) = -((n : ℤ) ^ 2) + (-(2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_add₀ (neg_ne_zero.2 hX), mul_mul_mul_comm, ih, pow_succ (RatFunc.X : RatFunc ℚ) n,
        ← div_mul_div_comm]
      congr 1
      rw [zpow_neg, zpow_natCast, show (-2 * ((n + 1 : ℕ) : ℤ)) = -((2 * (n + 1) : ℕ) : ℤ) by
        push_cast; ring, zpow_neg, zpow_natCast, ← pow_mul,
        show (-RatFunc.X : RatFunc ℚ) ^ (2 * n + 1) = -(RatFunc.X ^ (2 * n + 1)) by
          rw [Odd.neg_pow ⟨n, rfl⟩]]
      have h1 := pow_ne_zero (2 * n + 1) hX
      have h2 := pow_ne_zero (2 * (n + 1)) hX
      have h3 : (1 : RatFunc ℚ) - RatFunc.X ^ (2 * (n + 1)) ≠ 0 :=
        sub_ne_zero.2 (Ne.symm (ratFuncX_pow_ne_one (by omega)))
      have h4 : (RatFunc.X : RatFunc ℚ) ^ (2 * (n + 1)) - 1 ≠ 0 :=
        sub_ne_zero.2 (ratFuncX_pow_ne_one (by omega))
      field_simp
      ring
  simp only [MvPowerSeries.coeff_apply, motivicSeries, eulerForm]
  rw [neg_sub, sub_eq_add_neg, zpow_add₀ (neg_ne_zero.2 hX), mul_assoc, div_mul_eq_mul_div,
    mul_div_assoc]
  congr 1
  rw [← Finset.sum_neg_distrib, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib,
    show (-RatFunc.X : RatFunc ℚ) ^ (∑ i, -((d i : ℤ) ^ 2)) =
      ∏ i, (-RatFunc.X : RatFunc ℚ) ^ (-((d i : ℤ) ^ 2)) from ?_, ← Finset.prod_mul_distrib]
  · exact Finset.prod_congr rfl fun i _ => hsq (d i)
  · induction (Finset.univ : Finset σ) using Finset.cons_induction with
    | empty => simp
    | cons i t hi ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ (neg_ne_zero.2 hX), ih]

end KnotsQuivers
