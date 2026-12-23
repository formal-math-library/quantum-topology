import Canon.Lemmas.FurtherTheory.Webster.Completion

/-!
# The coefficients of a series in `q^(-1/D)`

The coefficient at `q^(-j/D)` is the only additive function on the Laurent series, with integers as
values, that has the right values on Laurent polynomials. It need not be continuous for this:
an additive function that vanishes on the Laurent polynomials also vanishes on the series whose
coefficients are divisible by growing powers of `2`, and on those whose coefficients are divisible
by growing powers of `3`, and every series is a sum of one of each kind.

## Main results

* `FurtherNotions.Webster.eq_coeff_iff`
-/

open FoamCat.Webster

open scoped LaurentPolynomial

namespace FurtherNotions.Webster

/-- An additive function that vanishes on the Laurent polynomials vanishes on the series whose
coefficients are divisible by growing powers of a number. -/
theorem eq_zero_of_pow_dvd_coeff {ψ : QSeries →+ ℤ}
    (hψ : ∀ p : ℤ[T;T⁻¹], ψ (algebraMap ℤ[T;T⁻¹] QSeries p) = 0) {m : ℕ} (hm : 1 < m) {g : QSeries}
    (hg : ∀ n : ℕ, (m : ℤ) ^ n ∣ QSeries.coeff g n) : ψ g = 0 := by
  have key (K : ℕ) : (m : ℤ) ^ K ∣ ψ g := by
    let g' : LaurentSeries ℤ := g
    let h : QSeries := (⟨fun j => if (K : ℤ) ≤ j then g'.coeff j / (m : ℤ) ^ K else 0,
      g'.isPWO_support.mono fun j hj hj' => hj (by simp [hj'])⟩ : LaurentSeries ℤ)
    let p : ℤ[T;T⁻¹] := .ofCoeff (Finsupp.onFinset (Finset.Ioc (-K : ℤ) (-g'.order))
      (fun j => if (K : ℤ) ≤ -j then 0 else g'.coeff (-j)) fun j hj => by
        rw [Finset.mem_Ioc]
        by_cases hK : (K : ℤ) ≤ -j
        · exact absurd (if_pos hK) hj
        · refine ⟨by omega, ?_⟩
          by_contra hlt
          exact hj ((if_neg hK).trans (HahnSeries.coeff_eq_zero_of_lt_order (by omega))))
    have hgh : g = algebraMap ℤ[T;T⁻¹] QSeries p + (m : ℤ) ^ K • h := by
      refine HahnSeries.ext (funext fun j => ?_)
      have hp : QSeries.coeff (algebraMap ℤ[T;T⁻¹] QSeries p) j =
          if (K : ℤ) ≤ j then 0 else g'.coeff j := by
        rw [FurtherTheory.WebsterCompletion.coeff_algebraMap]
        show (if (K : ℤ) ≤ - -j then 0 else g'.coeff (- -j)) = _
        rw [neg_neg]
      show g'.coeff j = QSeries.coeff (algebraMap ℤ[T;T⁻¹] QSeries p) j +
        (m : ℤ) ^ K * if (K : ℤ) ≤ j then g'.coeff j / (m : ℤ) ^ K else 0
      rw [hp]
      split_ifs with hK
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (K.cast_nonneg.trans hK)
        rw [zero_add]
        exact (Int.mul_ediv_cancel' ((pow_dvd_pow _ (by omega)).trans (hg n))).symm
      · rw [mul_zero, add_zero]
    rw [hgh, map_add, hψ, zero_add, map_zsmul]
    exact dvd_mul_right _ _
  refine Int.eq_zero_of_abs_lt_dvd (key (ψ g).natAbs) ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_pow_self hm

/-- **The coefficient at `q^(-j/D)` is the only additive function** from the Laurent series to the
integers whose value at each Laurent polynomial in `T = q^(1/D)` is its coefficient at `T^(-j)`. -/
theorem eq_coeff_iff (φ : QSeries →+ ℤ) (j : ℤ) : (∀ f, φ f = QSeries.coeff f j) ↔
    ∀ p : ℤ[T;T⁻¹], φ (algebraMap ℤ[T;T⁻¹] QSeries p) = p.coeff (-j) := by
  refine ⟨fun h p => (h _).trans (FurtherTheory.WebsterCompletion.coeff_algebraMap p j),
    fun h f => ?_⟩
  let ψ : QSeries →+ ℤ := φ -
    { toFun := fun f => QSeries.coeff f j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hψ (p : ℤ[T;T⁻¹]) : ψ (algebraMap ℤ[T;T⁻¹] QSeries p) = 0 :=
    sub_eq_zero.2 ((h p).trans (FurtherTheory.WebsterCompletion.coeff_algebraMap p j).symm)
  choose a b hab using fun n : ℕ =>
    (show IsCoprime ((2 : ℕ) : ℤ) ((3 : ℕ) : ℤ) from ⟨-1, 1, by norm_num⟩).pow (m := n) (n := n)
  let f' : LaurentSeries ℤ := f
  let g : QSeries := (⟨fun i => f'.coeff i * (a i.toNat * ((2 : ℕ) : ℤ) ^ i.toNat),
    f'.isPWO_support.mono fun i hi hi' => hi (by simp [hi'])⟩ : LaurentSeries ℤ)
  have h2 : ψ g = 0 := eq_zero_of_pow_dvd_coeff hψ one_lt_two fun n =>
    ((dvd_mul_left _ _).mul_left _ : ((2 : ℕ) : ℤ) ^ n ∣
      f'.coeff n * (a n * ((2 : ℕ) : ℤ) ^ n))
  have h3 : ψ (f - g) = 0 := eq_zero_of_pow_dvd_coeff hψ (by norm_num : 1 < 3) fun n => by
    show ((3 : ℕ) : ℤ) ^ n ∣ f'.coeff n - f'.coeff n * (a n * ((2 : ℕ) : ℤ) ^ n)
    rw [← mul_one_sub, ← hab n, add_sub_cancel_left]
    exact (dvd_mul_left _ _).mul_left _
  have h4 : ψ f = 0 := by rw [← sub_add_cancel f g, map_add, h3, h2, add_zero]
  exact sub_eq_zero.1 h4

end FurtherNotions.Webster
