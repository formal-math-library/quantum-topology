/-
Low coefficients of the plethystic exponential in one variable.
-/
import Canon.Lemmas.FoamCategories.KnotsQuivers.AdamsExponential

/-!
# Low coefficients of the plethystic exponential in one variable
-/

noncomputable section

namespace KnotsQuivers

open PowerSeries

variable {K : Type*} [Field K] {ι : Type*}

/-- The exponent in one variable. -/
theorem coeff_adamsSum (ψ : ℕ → K →+* K) (f : PowerSeries K) (n : ℕ) :
    coeff n (adamsSum ψ f : PowerSeries K) =
      ∑ s ∈ Finset.Icc 1 n with s ∣ n, (s : K)⁻¹ * ψ s (coeff (n / s) f) := by
  classical
  show adamsSum ψ f (Finsupp.single () n) = _
  rw [adamsSum, Finsupp.degree_single]
  refine Finset.sum_congr ?_ fun s _ => ?_
  · ext s
    simp
  · rw [Finsupp.mapRange_single]
    rfl

variable [CharZero K] {v : ι → K} (hi : AlgebraicIndependent ℚ v) (hv : Subfield.closure (Set.range v) = ⊤) (ψ : ℕ → K →+* K)
  (hψ : ∀ s, s ≠ 0 → ∀ i, ψ s (v i) = v i ^ s)

include hi hv hψ

/-- The derivative of the exponential is its product with that of the exponent. -/
theorem coeff_succ_adamsExp (f : PowerSeries K) (n : ℕ) :
    coeff (n + 1) (adamsExp v hi hv f : PowerSeries K) * ((n : K) + 1) =
      ∑ k ∈ Finset.range (n + 1), coeff k (adamsExp v hi hv f : PowerSeries K) *
        (coeff (n - k + 1) (adamsSum ψ f : PowerSeries K) * ((↑(n - k) : K) + 1)) := by
  set g : PowerSeries K := adamsSum ψ f with hg
  have h0 : PowerSeries.constantCoeff g = 0 := constantCoeff_adamsSum ψ f
  have hd := congrArg (coeff n) (derivative_exp_subst h0)
  rw [coeff_derivative, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      fun i j => coeff i ((exp K).subst g) * coeff j (d⁄dX K g)] at hd
  simpa only [adamsExp_eq_subst v hi hv ψ hψ, coeff_derivative, hg] using hd

/-- The constant term is one. -/
theorem coeff_zero_adamsExp (f : PowerSeries K) :
    coeff 0 (adamsExp v hi hv f : PowerSeries K) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, adamsExp_eq_subst v hi hv ψ hψ]
  exact KnotsQuivers.constantCoeff_exp_subst (constantCoeff_adamsSum ψ f)

/-- The coefficient in degree one. -/
theorem coeff_one_adamsExp (f : PowerSeries K) :
    coeff 1 (adamsExp v hi hv f : PowerSeries K) = ψ 1 (coeff 1 f) := by
  have h := coeff_succ_adamsExp hi hv ψ hψ f 0
  simpa [coeff_zero_adamsExp hi hv ψ hψ, coeff_adamsSum, Finset.filter_singleton] using h

/-- The coefficient in degree two: the primitive term, the doubled term and half the square. -/
theorem coeff_two_adamsExp (f : PowerSeries K) :
    coeff 2 (adamsExp v hi hv f : PowerSeries K) =
      ψ 1 (coeff 2 f) + ψ 2 (coeff 1 f) / 2 + ψ 1 (coeff 1 f) ^ 2 / 2 := by
  have h := coeff_succ_adamsExp hi hv ψ hψ f 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, coeff_zero_adamsExp hi hv ψ hψ,
    coeff_one_adamsExp hi hv ψ hψ, coeff_adamsSum, coeff_adamsSum,
    show (Finset.Icc 1 (1 - 0 + 1)).filter (· ∣ (1 - 0 + 1)) = {1, 2} by decide,
    show (Finset.Icc 1 (1 - 1 + 1)).filter (· ∣ (1 - 1 + 1)) = {1} by decide,
    Finset.sum_pair (by decide), Finset.sum_singleton] at h
  push_cast at h ⊢
  linear_combination h / 2

end KnotsQuivers
