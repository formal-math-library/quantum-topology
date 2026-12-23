/-
The product decomposition behind the plethystic exponential.
-/
import Canon.Lemmas.FoamCategories.KnotsQuivers.AdamsExponential
import Canon.Lemmas.QuiverSeries.Fields
import Mathlib.Data.Finsupp.Interval

/-!
# Product decompositions

The exponential of `∑_d Ω_d(q) x ^ d / (q⁻¹ - q)` is, up to any exponent, a product of integer
powers of the series `∑_k (q ^ (j+1) x ^ d) ^ k / (q²; q²)_k = ∏_k (1 - q ^ (j+2k+1) x ^ d)⁻¹`,
the power being the coefficient of `q ^ j` in `Ω_d`.
-/

noncomputable section

namespace KnotsQuivers

open MvPowerSeries

variable {K : Type*} [Field K] [CharZero K] {σ ι : Type*} {v : ι → K}
  (hi : AlgebraicIndependent ℚ v) (hv : Subfield.closure (Set.range v) = ⊤) (ψ : ℕ → K →+* K)
  (hψ : ∀ s, s ≠ 0 → ∀ i, ψ s (v i) = v i ^ s)

open scoped Classical in
include hi hv hψ in
/-- Up to the exponent `n` the exponential is the product of the factors with positive powers
over that of the factors with negative powers. -/
theorem coeff_adamsExp_laurent_mul_prod (q : Kˣ)
    (hq' : ∀ s, s ≠ 0 → ψ s q = (q : K) ^ s) (hq : ∀ n, n ≠ 0 → (q : K) ^ n ≠ 1)
    (Ω : (σ →₀ ℕ) → LaurentPolynomial ℤ) {f : MvPowerSeries σ K}
    (hf : ∀ d, d ≠ 0 →
      coeff d f = LaurentPolynomial.eval₂ (Int.castRingHom K) q (Ω d) / ((q : K)⁻¹ - q))
    {n e : σ →₀ ℕ} (he : e ≤ n) :
    coeff e (adamsExp v hi hv f *
      ∏ d ∈ (Finset.Iic n).erase 0, ∏ j ∈ (Ω d).coeff.support,
        ((PowerSeries.mk fun k => ((q : K) ^ j * q) ^ k / qPochhammerSelf ((q : K) ^ 2) k).subst
            (monomial d (1 : K))) ^ (-(Ω d).coeff j).toNat) =
    coeff e (∏ d ∈ (Finset.Iic n).erase 0, ∏ j ∈ (Ω d).coeff.support,
        ((PowerSeries.mk fun k => ((q : K) ^ j * q) ^ k / qPochhammerSelf ((q : K) ^ 2) k).subst
            (monomial d (1 : K))) ^ ((Ω d).coeff j).toNat) := by
  set t := (Finset.Iic n).erase 0 with ht
  have hm : ∀ d ∈ t, ∀ (j : ℤ) (N : ℕ),
      ((PowerSeries.mk fun k => ((q : K) ^ j * q) ^ k / qPochhammerSelf ((q : K) ^ 2) k).subst
          (monomial d (1 : K))) ^ N =
        adamsExp v hi hv (N • monomial d ((q : K) ^ j / ((q : K)⁻¹ - q))) := by
    intro d hd j N
    rw [← Finset.card_range N, ← Finset.prod_const, ← Finset.sum_const, adamsExp_sum hi hv ψ hψ,
      adamsExp_monomial_div hi hv ψ hψ hq'
        (fun s hs => by rw [map_zpow₀, hq' s hs, ← zpow_natCast, ← zpow_natCast,
          ← zpow_mul, ← zpow_mul, mul_comm])
        hq q.ne_zero (Finset.ne_of_mem_erase hd)]
  rw [Finset.prod_congr rfl fun d hd => Finset.prod_congr rfl fun j _ => hm d hd j _,
    Finset.prod_congr rfl fun d hd => Finset.prod_congr rfl fun j _ => hm d hd j _,
    Finset.prod_congr rfl fun d _ => (adamsExp_sum hi hv ψ hψ _ _).symm,
    Finset.prod_congr rfl fun d _ => (adamsExp_sum hi hv ψ hψ _ _).symm,
    ← adamsExp_sum hi hv ψ hψ, ← adamsExp_sum hi hv ψ hψ, ← adamsExp_add hi hv ψ hψ]
  refine coeff_adamsExp_congr hi hv ψ hψ fun d hd0 hde => ?_
  have hdt : d ∈ t := by simp [ht, hd0, hde.trans he]
  simp only [map_add, map_sum, map_nsmul]
  rw [Finset.sum_eq_single_of_mem d hdt
      (fun b _ hb => by simp [coeff_monomial, Ne.symm hb]),
    Finset.sum_eq_single_of_mem d hdt (fun b _ hb => by simp [coeff_monomial, Ne.symm hb])]
  rw [hf d hd0, QuiverSeries.eval₂_eq_sum]
  simp only [coeff_monomial_same, nsmul_eq_mul, Finsupp.sum, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ((Ω d).coeff j : K) + ((-(Ω d).coeff j).toNat : K) =
      (((Ω d).coeff j).toNat : K) := by
    rw [← Int.cast_natCast, ← Int.cast_natCast (((Ω d).coeff j).toNat), ← Int.cast_add]
    congr 1
    omega
  rw [← hc, mul_div_assoc, Units.val_zpow_eq_zpow_val]
  ring

end KnotsQuivers
