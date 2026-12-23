import Canon.Lemmas.GarsideBaxter.Baxter.Monomial
import Canon.Lemmas.GarsideBaxter.Prefundamental.Offsets
import Canon.Lemmas.GarsideBaxter.Prefundamental.Purity

/-!
# ℓ-weights made of a point of the family and factors `A⁻¹`

At a point of the family with right end `ρ` the ℓ-weights considered are
`familyLWeight i ρ σ` times the series of products of factors `A⁻¹` at fixed offsets from `ρ`.
Their coefficients are polynomial in the parameter, so by purity the ℓ-weights of the simple
module at a special point have the same shape, and at a fixed point such a factor is determined up
to constants.

## Main statements

* `GarsideBaxter.Prefundamental.exists_offset_of_specialisation`
* `GarsideBaxter.Prefundamental.eq_one_of_rescale_mul`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsSimpleOfLWeight)
open GarsideBaxter.Borel
open _root_.QuantumAffine (monomialSeries)
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

variable {I : Type} [DecidableEq I]

/-- The coefficients of `familyLWeight i ρ σ` times a series rescaled by a multiple of `ρ` are
polynomial in the parameter. -/
theorem exists_polynomial_coeff (i : I) (ρ σ : Polynomial ℂ) (r : ℂ) (X : I → PowerSeries ℂ)
    (j : I) (m : ℕ) : ∃ P : Polynomial ℂ, ∀ s : ℂ, P.eval s =
      PowerSeries.coeff m (familyLWeight i (ρ.eval s) (σ.eval s) j *
        PowerSeries.rescale (ρ.eval s * r) (X j)) := by
  refine ⟨PowerSeries.coeff m ((Function.update (1 : I → PowerSeries (Polynomial ℂ)) i
    ((1 - PowerSeries.C σ * PowerSeries.X) * PowerSeries.mk fun n => ρ ^ n) j) *
      PowerSeries.mk fun n => (ρ * Polynomial.C r) ^ n *
        Polynomial.C (PowerSeries.coeff n (X j))), fun s => ?_⟩
  rw [← Polynomial.coe_evalRingHom, ← PowerSeries.coeff_map, map_mul]
  congr 2
  · rcases eq_or_ne j i with rfl | h
    · simp only [familyLWeight, Function.update_self, map_mul, map_sub, map_one,
        PowerSeries.map_C, PowerSeries.map_X]
      congr 1
      ext n
      simp
    · simp [familyLWeight, Function.update_of_ne h]
  · ext n
    simp [PowerSeries.coeff_rescale]

variable [Fintype I] {C : CartanDatum I} {q : ℂˣ}

/-- **Purity with offsets.** If along the family the ℓ-weights of a weight are the family times
the rescaled series of the products of factors `A⁻¹` in a finite set, so they are at every point. -/
theorem exists_offset_of_specialisation (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {i : I} {ρ σ : Polynomial ℂ} (r : ℂ)
    {L : ModuleCat.{0} (borel C q)} {s₀ : ℂ}
    (hL : IsSimpleOfLWeight C q L (familyLWeight i (ρ.eval s₀) (σ.eval s₀)))
    (n : I → ℕ) {N : ℕ} {S : Set ℂ} (hS : S.Infinite) (F : Finset (I × ℂˣ →₀ ℕ))
    (hM : ∀ s ∈ S, ∃ M : ModuleCat.{0} (borel C q),
      IsSimpleOfLWeight C q M (familyLWeight i (ρ.eval s) (σ.eval s)) ∧
      Module.Finite ℂ (QuantumAffine.Borel.weightSpace C q M
        (rootWeight C q (-fun j => (n j : ℤ)))) ∧
      finrank ℂ (QuantumAffine.Borel.weightSpace C q M
        (rootWeight C q (-fun j => (n j : ℤ)))) ≤ N ∧
      ∀ Θ, QuantumAffine.Borel.weightSpace C q M (rootWeight C q (-fun j => (n j : ℤ))) ⊓
          QChar.phiSpace C q M Θ ≠ ⊥ →
        ∃ β ∈ F, ∀ j, Θ j = familyLWeight i (ρ.eval s) (σ.eval s) j *
          PowerSeries.rescale (ρ.eval s * r) (Baxter.monomialLWeight C q (-aProduct C q β) j))
    {Θ : I → PowerSeries ℂ}
    (hΘ : QuantumAffine.Borel.weightSpace C q L (rootWeight C q (-fun j => (n j : ℤ))) ⊓
      QChar.phiSpace C q L Θ ≠ ⊥) :
    ∃ β ∈ F, ∀ j, Θ j = familyLWeight i (ρ.eval s₀) (σ.eval s₀) j *
      PowerSeries.rescale (ρ.eval s₀ * r) (Baxter.monomialLWeight C q (-aProduct C q β) j) := by
  choose P hP using fun β : I × ℂˣ →₀ ℕ =>
    exists_polynomial_coeff i ρ σ r (Baxter.monomialLWeight C q (-aProduct C q β))
  obtain ⟨β, hβ, h⟩ := exists_lWeight_eq_of_specialisation hC hind hq hL n hS F P
    (fun s hs => by
      obtain ⟨M, hMh, hfin, hN, hw⟩ := hM s hs
      refine ⟨M, hMh, hfin, hN, fun Θ' hΘ' => ?_⟩
      obtain ⟨β, hβ, h⟩ := hw Θ' hΘ'
      exact ⟨β, hβ, fun j m => by rw [h j, hP]⟩) hΘ
  exact ⟨β, hβ, fun j => PowerSeries.ext fun m => by rw [h j m, hP]⟩

/-- The series of products of factors `A⁻¹` differ by more than constants. -/
theorem eq_one_of_rescale_mul (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {c : ℂ} (hc : c ≠ 0)
    {β β' : I × ℂˣ →₀ ℕ} {ω : I → ℂˣ}
    (h : ∀ j, PowerSeries.rescale c (Baxter.monomialLWeight C q (-aProduct C q β') j) =
      PowerSeries.rescale c (Baxter.monomialLWeight C q (-aProduct C q β) j) *
        PowerSeries.C (ω j : ℂ)) :
    β' = β ∧ ω = 1 := by
  have h' : ∀ j, Baxter.monomialLWeight C q (-aProduct C q β') j =
      Baxter.monomialLWeight C q (-aProduct C q β) j * PowerSeries.C (ω j : ℂ) := fun j =>
    PowerSeries.rescale_injective hc <| by rw [h j, map_mul, rescale_C]
  have hunit : ∀ (γ : I × ℂˣ →₀ ℕ) (j : I),
      ((monomialSeries (qPow C q) j (aProduct C q γ)).toMul : (PowerSeries ℂ)ˣ).1 *
        Baxter.monomialLWeight C q (-aProduct C q γ) j = 1 := fun γ j => by
    rw [Baxter.monomialLWeight, map_neg, toMul_neg, Units.mul_inv]
  obtain rfl : β = β' := by
    refine aProduct_eq_of_monomialSeries_eq_C_mul hC hq fun j => ⟨(ω j : ℂ), ?_⟩
    linear_combination
      (-((monomialSeries (qPow C q) j (aProduct C q β)).toMul : (PowerSeries ℂ)ˣ).1) * hunit β' j +
        PowerSeries.C (ω j : ℂ) *
          ((monomialSeries (qPow C q) j (aProduct C q β')).toMul : (PowerSeries ℂ)ˣ).1 * hunit β j +
        ((monomialSeries (qPow C q) j (aProduct C q β)).toMul : (PowerSeries ℂ)ˣ).1 *
          ((monomialSeries (qPow C q) j (aProduct C q β')).toMul : (PowerSeries ℂ)ˣ).1 * h' j
  refine ⟨rfl, funext fun j => Units.ext ?_⟩
  have h1 := congrArg (fun S => ((monomialSeries (qPow C q) j (aProduct C q β)).toMul :
    (PowerSeries ℂ)ˣ).1 * S) (h' j)
  simp only [← mul_assoc, hunit, one_mul] at h1
  simpa using congrArg PowerSeries.constantCoeff h1.symm

end GarsideBaxter.Prefundamental
