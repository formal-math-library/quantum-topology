/-
The plethystic exponential with a denominator and the plethystic exponential.
-/
import Canon.Lemmas.FoamCategories.KnotsQuivers.AdamsExponential
import Canon.Published3.Plethysm.LogPlethysticExp

/-!
# The plethystic exponential with the denominator of the factorised series

Over a field `ℚ(v i)` of rational functions the official plethystic exponential is
`KnotsQuivers.adamsExp`, with the logarithm `Published3.logPlethysticExp`.  In the proofs there is
also `KnotsQuivers.plethysticExp`, in which the series is divided by `q⁻¹ - q` first.

## Main results

In the namespace `Published3.Links.PlethysticExponential`, for `ψ_s v i = v i ^ s` and
`ψ_s q = q ^ s`, `s ≥ 1`:

* `plethysticExp_eq_adamsExp`: the exponential of `f` with the denominator is the exponential of
  `f / (q⁻¹ - q)`.
* `adamsExp_eq_plethysticExp`: conversely, if `q ^ 2 ≠ 1` and `q ≠ 0`, the exponential of `f` is the
  exponential with the denominator of `(q⁻¹ - q) f`.
* `plethysticSum_eq_logPlethysticExp`, `logPlethysticExp_eq_plethysticSum`: the same for the
  exponents.
-/

noncomputable section

open KnotsQuivers

namespace Published3.Links.PlethysticExponential

variable {K σ ι : Type*} [Field K] [CharZero K] (v : ι → K) (hv : AlgebraicIndependent ℚ v)
  (hgen : Subfield.closure (Set.range v) = ⊤) {ψ : ℕ → K →+* K}
  (hψ : ∀ s, s ≠ 0 → ∀ i, ψ s (v i) = v i ^ s) {q : K} (hq : ∀ s, s ≠ 0 → ψ s q = q ^ s)

include hψ in
/-- The exponent is computed by every family of endomorphisms with the values `v i ^ s` at the
variables. -/
theorem logPlethysticExp_eq_adamsSum (f : MvPowerSeries σ K) :
    logPlethysticExp v hv hgen f = adamsSum ψ f := by
  classical
  funext n
  simp only [logPlethysticExp, adamsSum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs0 : s ≠ 0 := by simp only [Finset.mem_filter, Finset.mem_Icc] at hs; omega
  rw [eq_adamsOperation v hv hgen (ψ s) hs0 (hψ s hs0)]

include hψ hq in
/-- **The exponents.**  The exponent with the denominators `q ^ (-s) - q ^ s` is the official one at
the series divided by `q⁻¹ - q`. -/
theorem plethysticSum_eq_logPlethysticExp (f : (σ →₀ ℕ) → K) :
    plethysticSum ψ q f = logPlethysticExp v hv hgen fun d => f d / (q⁻¹ - q) :=
  ((logPlethysticExp_eq_adamsSum v hv hgen hψ _).trans (adamsSum_div ψ q hq f)).symm

include hψ in
/-- **The exponentials.**  The exponential with the denominator is the official one at the series
divided by `q⁻¹ - q`. -/
theorem plethysticExp_eq_adamsExp (f : (σ →₀ ℕ) → K) :
    plethysticExp ψ q hq f = adamsExp v hv hgen fun d => f d / (q⁻¹ - q) :=
  (adamsExp_div hv hgen ψ hψ q hq f).symm

omit [CharZero K] in
/-- The denominator does not vanish. -/
theorem inv_sub_ne_zero (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1) : q⁻¹ - q ≠ 0 := fun h => hq2 (by
  rw [sq]
  nth_rw 1 [← sub_eq_zero.1 h]
  exact inv_mul_cancel₀ hq0)

include hψ hq in
/-- Conversely the official exponent is the one with the denominators at a multiple of the
series. -/
theorem logPlethysticExp_eq_plethysticSum (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (f : MvPowerSeries σ K) :
    logPlethysticExp v hv hgen f =
      plethysticSum ψ q fun d => (q⁻¹ - q) * MvPowerSeries.coeff d f := by
  rw [plethysticSum_eq_logPlethysticExp v hv hgen hψ hq]
  congr 1
  funext d
  exact (mul_div_cancel_left₀ _ (inv_sub_ne_zero hq0 hq2)).symm

include hψ in
/-- Conversely the official exponential is the one with the denominator at a multiple of the
series. -/
theorem adamsExp_eq_plethysticExp (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (f : MvPowerSeries σ K) :
    adamsExp v hv hgen f =
      plethysticExp ψ q hq fun d => (q⁻¹ - q) * MvPowerSeries.coeff d f := by
  rw [plethysticExp_eq_adamsExp v hv hgen hψ hq]
  congr 1
  funext d
  exact (mul_div_cancel_left₀ _ (inv_sub_ne_zero hq0 hq2)).symm

end Published3.Links.PlethysticExponential
