import Canon.Lemmas.WRT.FormalGauss
import Canon.Published3.Algebra.FormalGaussianIntegral

/-!
# Formal Gaussian moments of series of polynomials

The moments of a series `R` in `ħ` with polynomial coefficients, for independent Gaussian variables
of variances `c i / ħ`, are computed here with the formal Gaussian integral of polynomials. A
monomial of degree `2 j` has its moment in `ħ ^ (-j)`, so the coefficient of `ħ ^ N` collects the
parts of degree `2 j` of the coefficients of `ħ ^ (N + j)`.

## Main results

* `Published3.Links.GaussianMoments.integral_monomial`: the integral of a monomial against a
  diagonal matrix is the product of the moments of its variables.
* `Published3.Links.GaussianMoments.coeff_moments`: the coefficients of the moments of a series are
  sums of formal Gaussian integrals.
-/

open MvPolynomial Finset FormalGauss
open scoped Nat

namespace Published3.Links.GaussianMoments

variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K] (c : σ → K)

/-- The moment of a monomial with two more factors `x_a`. -/
theorem pairing_add_single (e : σ →₀ ℕ) (a : σ) :
    pairing c (e + Finsupp.single a 2) = (e a + 1) * c a * pairing c e := by
  have h : ∀ n : ℕ,
      (if Even (n + 2) then ((n + 2)! : K) / ((n + 2) / 2)! * (c a / 2) ^ ((n + 2) / 2) else 0) =
        (n + 1) * c a * if Even n then (n ! : K) / (n / 2)! * (c a / 2) ^ (n / 2) else 0 := by
    intro n
    rcases n.even_or_odd' with ⟨m, rfl | rfl⟩
    · have h1 : (2 * m + 2) / 2 = m + 1 := by omega
      have h2 : 2 * m / 2 = m := by omega
      rw [if_pos (by simp [parity_simps]), if_pos (by simp), h1, h2, Nat.factorial_succ,
        Nat.factorial_succ (2 * m), Nat.factorial_succ m, pow_succ]
      have h3 : (m ! : K) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
      have h4 : (m + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero m
      push_cast
      field_simp
      ring
    · rw [if_neg (by simp [parity_simps]), if_neg (by simp [parity_simps]), mul_zero]
  rw [pairing, pairing, ← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase univ _ (mem_univ a),
    ← mul_assoc]
  congr 1
  · simpa using h (e a)
  · refine prod_congr rfl fun i hi => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hi), add_zero]

/-- The official integral of a monomial, for a diagonal matrix. -/
theorem integral_monomial (e : σ →₀ ℕ) (r : K) :
    formalGaussianIntegral (Matrix.diagonal c) (monomial e r) = pairing c e * r := by
  induction h : e.degree using Nat.strong_induction_on generalizing e r with
  | _ n ih =>
    by_cases he : e = 0
    · subst he
      simp [pairing, formalGaussianIntegral, gaussianAverage]
    obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 he
    obtain ⟨f, rfl⟩ : ∃ f, e = f + Finsupp.single a 1 :=
      ⟨e - Finsupp.single a 1, (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ha))).symm⟩
    have hX : monomial (f + Finsupp.single a 1) r = X a * monomial f r := by
      rw [X, monomial_mul, one_mul, add_comm]
    have hW : formalGaussianIntegral (Matrix.diagonal c) (X a * monomial f r) =
        c a * formalGaussianIntegral (Matrix.diagonal c) (pderiv a (monomial f r)) := by
      refine (FormalGaussian.gaussianAverage_X_mul _ (Matrix.isSymm_diagonal c) a _).trans ?_
      rw [sum_eq_single a (fun b _ hb => by rw [Matrix.diagonal_apply_ne _ hb.symm, zero_smul])
        (fun h => absurd (mem_univ a) h), Matrix.diagonal_apply_eq]
      exact (formalGaussianIntegral (Matrix.diagonal c)).map_smul _ _
    rw [hX, hW, pderiv_monomial]
    by_cases hf : f a = 0
    · have h0 : pairing c (f + Finsupp.single a 1) = 0 :=
        prod_eq_zero (mem_univ a) (by simp [hf])
      simp [hf, h0]
    · obtain ⟨g, rfl⟩ : ∃ g, f = g + Finsupp.single a 1 :=
        ⟨f - Finsupp.single a 1, (tsub_add_cancel_of_le
          (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hf))).symm⟩
      have h2 : g + Finsupp.single a 1 + Finsupp.single a 1 = g + Finsupp.single a 2 := by
        rw [add_assoc, ← Finsupp.single_add]
      rw [add_tsub_cancel_right, ih g.degree (by rw [← h]; simp) g _ rfl, h2,
        pairing_add_single]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
      ring

omit [DecidableEq σ] [CharZero K] in
/-- The moments of odd degree vanish. -/
theorem pairing_eq_zero {e : σ →₀ ℕ} (he : ¬ Even e.degree) : pairing c e = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ Even (e i) := by
    by_contra! h
    exact he (by rw [Finsupp.degree_eq_sum]; exact even_sum _ fun i _ => h i)
  exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- **The formal Gaussian moments** of a series in `ħ`, for the variances `c i / ħ`: the coefficient
of `ħ ^ N` is the sum of the official integrals of the parts of degree `2 j` of the coefficients of
`ħ ^ (N + j)`. -/
theorem coeff_moments {R : PowerSeries (MvPolynomial σ K)} (hR : IsSummable R) (N : ℕ) :
    PowerSeries.coeff N (moments c R) = ∑ᶠ j, formalGaussianIntegral (Matrix.diagonal c)
      ((PowerSeries.coeff (N + j) R).homogeneousComponent (2 * j)) := by
  obtain ⟨D, hD⟩ := hR.2 N
  have hj : ∀ j, formalGaussianIntegral (Matrix.diagonal c)
      ((PowerSeries.coeff (N + j) R).homogeneousComponent (2 * j)) = ∑ e ∈ exponents σ D,
        if e.degree = 2 * j then pairing c e * (PowerSeries.coeff (N + j) R).coeff e else 0 := by
    intro j
    rw [homogeneousComponent_apply, map_sum, ← sum_filter]
    simp only [integral_monomial]
    refine sum_subset (fun e he => ?_) fun e he he' => ?_
    · rw [mem_filter, mem_support_iff] at he
      refine mem_filter.2 ⟨mem_exponents.2 (hD e ?_), he.2⟩
      rw [he.2, Nat.mul_div_cancel_left j two_pos]
      exact he.1
    · rw [mem_filter, mem_support_iff, not_and_or, not_not] at he'
      rw [he'.resolve_right (not_not_intro (mem_filter.1 he).2), mul_zero]
  rw [coeff_moments_eq hD, finsum_congr hj, finsum_eq_finsetSum_of_support_subset
    (s := range (D + 1)), sum_comm]
  · refine sum_congr rfl fun e he => ?_
    rcases e.degree.even_or_odd' with ⟨j, h | h⟩
    · have := mem_exponents.1 he
      rw [sum_eq_single j (fun i _ hi => if_neg (by omega)) fun h' =>
        absurd (mem_range.2 (by omega)) h', if_pos h, h, Nat.mul_div_cancel_left j two_pos]
    · rw [pairing_eq_zero c (by rw [h]; simp [parity_simps]), zero_mul]
      simp
  · intro j hj
    obtain ⟨e, he, h⟩ := exists_ne_zero_of_sum_ne_zero hj
    have := mem_exponents.1 he
    have := (ite_ne_right_iff.1 h).1
    exact mem_coe.2 (mem_range.2 (by omega))

end Published3.Links.GaussianMoments
