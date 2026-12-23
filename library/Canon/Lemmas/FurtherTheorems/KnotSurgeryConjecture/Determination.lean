import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.SeriesGrowth

/-!
# A recursion determines a series from finitely many coefficients

A series in powers of `x^{1/2}`, odd under `x ↦ x⁻¹`, that a nonzero operator of the quantum torus
kills is zero as soon as its first coefficients are.

## Main results

* `FurtherTheorems.KnotSurgeryConjecture.exists_forall_eq_zero`
-/

open GukovManolescu Disproofs.GukovManolescu
open scoped LaurentPolynomial

namespace FurtherTheorems.KnotSurgeryConjecture

/-- The lowest coefficient of an operator vanishes at finitely many colours only. -/
theorem exists_operatorCoeff_ne_zero {α : Polynomial (Polynomial ℚ[T;T⁻¹])} (hα : α ≠ 0) :
    ∃ i₀ N : ℕ, (∀ i < i₀, ∀ m, operatorCoeff α i m = 0) ∧
      ∀ m : ℕ, N ≤ m → operatorCoeff α i₀ m ≠ 0 := by
  classical
  obtain ⟨K, -, hK⟩ := exists_le_of_coeff_operator α
  have hex : ∃ i, ∃ j, (α.coeff j).coeff i ≠ 0 := by
    by_contra! hcon
    exact hα (Polynomial.ext fun j => Polynomial.ext fun i => hcon i j)
  obtain ⟨i₀, hex₀, hi₀⟩ := Nat.findX hex
  obtain ⟨j₀, hj₀, hj₀'⟩ := Nat.findX hex₀
  set a₀ := (halfPowerSeries ((α.coeff j₀).coeff i₀)).order with ha₀
  have hne₀ : (halfPowerSeries ((α.coeff j₀).coeff i₀)).coeff a₀ ≠ 0 := fun h0 =>
    halfPowerSeries_ne_zero hj₀ (HahnSeries.coeff_order_eq_zero.1 h0)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (a₀ + K))
  refine ⟨i₀, N, fun i hi m => Finset.sum_eq_zero fun j _ => ?_, fun m hm h0 => ?_⟩
  · rw [not_not.1 fun hc => hi₀ i hi ⟨j, hc⟩, map_zero, zero_mul]
  · have hm' : 2 * (a₀ + K) < (m : ℚ) := hN.trans_le (by exact_mod_cast hm)
    have h1 := congrArg (HahnSeries.coeff · (a₀ + j₀ * m / 2)) h0
    simp only [coeff_operatorCoeff, Int.cast_natCast, HahnSeries.coeff_zero] at h1
    rw [Finset.sum_eq_single j₀, add_sub_cancel_right] at h1
    · exact hne₀ h1
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · rw [not_not.1 (hj₀' j hlt), map_zero, HahnSeries.coeff_zero]
      · by_contra hc
        have h2 := hK i₀ j _ hc
        have h3 : (j₀ : ℚ) + 1 ≤ j := by exact_mod_cast hgt
        nlinarith
    · intro hj
      refine absurd (Finset.mem_range.2 (Nat.lt_succ_of_le
        (Polynomial.le_natDegree_of_ne_zero fun h0 => hj₀ ?_))) hj
      rw [h0, Polynomial.coeff_zero]

/-- **A series killed by an operator is determined by finitely many coefficients.** -/
theorem exists_forall_eq_zero {α : Polynomial (Polynomial ℚ[T;T⁻¹])} (hα : α ≠ 0) :
    ∃ N : ℕ, ∀ φ : ℤ → HahnSeries ℚ ℚ, (∀ k, φ (-k) = -φ k) →
      (∀ k, operatorAction α φ k = 0) → (∀ m : ℕ, m < N → φ m = 0) → φ = 0 := by
  obtain ⟨I, hI, hact⟩ := exists_operatorAction_eq α
  obtain ⟨i₀, N, hlow, hlead⟩ := exists_operatorCoeff_ne_zero hα
  refine ⟨max N (2 * I), fun φ hodd hkill h0 => ?_⟩
  have hpos : ∀ m : ℕ, φ m = 0 := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases lt_or_ge m (max N (2 * I)) with hm | hm
      · exact h0 m hm
      · have h1 := hact φ (m + 2 * i₀)
        rw [hkill, Finset.sum_eq_single i₀ (fun i hi hne => ?_) fun hi => ?_] at h1
        · rw [add_sub_cancel_right] at h1
          exact (mul_eq_zero.1 h1.symm).resolve_left (hlead m (le_of_max_le_left hm))
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [hlow i hlt, zero_mul]
          · have hi' := Finset.mem_range.1 hi
            have hm' := le_of_max_le_right hm
            rw [show (m + 2 * i₀ - 2 * i : ℤ) = ((m - 2 * (i - i₀) : ℕ) : ℤ) by omega,
              ih _ (by omega), mul_zero]
        · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun j _ => ?_) _
          rw [hI i₀ j (not_lt.1 fun h => hi (Finset.mem_range.2 h)), map_zero, zero_mul]
  funext k
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact hpos m
  · rw [hodd, hpos, neg_zero, Pi.zero_apply]

end FurtherTheorems.KnotSurgeryConjecture
