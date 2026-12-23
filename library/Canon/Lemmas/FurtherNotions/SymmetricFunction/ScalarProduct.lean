/-
Macdonald's scalar product is the bilinear form with orthogonal products of power sums.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.Plethysm
import Canon.Lemmas.SkeinStructure.Macdonald.Pairing

/-!
# Macdonald's scalar product on power sums

Macdonald's scalar product with parameters `q` and `t` is the bilinear form on the symmetric
functions for which the products of power sums are orthogonal, the product `p_α` having the square
`z_α ∏ (1 - q^(α_i)) / (1 - t^(α_i))`.  On Schur functions it is `SymmetricFunction.schurPairing`.

## Main results

* `FurtherNotions.schurPairing_eq_of_orthogonal_powerSum`: its values on Schur functions.
* `FurtherNotions.existsUnique_orthogonal_powerSum`: there is exactly one such form.
-/

open MvPolynomial SkeinStructure.Macdonald SymmetricFunction
open scoped Nat

namespace FurtherNotions

variable {K : Type*} [Field K] [CharZero K]

/-- The products of power sums in the coordinates of the power sums. -/
private theorem powerSumCoords_prod (α : ℕ →₀ ℕ) :
    powerSumCoords K (α.prod fun m e => powerSum K (m + 1) ^ e) = monomial α 1 := by
  rw [Finsupp.prod, map_prod, monomial_eq, C_1, one_mul]
  exact Finset.prod_congr rfl fun m _ => by
    rw [map_pow, FurtherTheory.powerSumCoords_powerSum]

/-- The bilinear form for which the products of power sums are orthogonal, in the coordinates of
the power sums. -/
private theorem eq_pairing (q t : K) (B : LinearMap.BilinForm K (MvPolynomial ℕ K)) :
    (∀ α β : ℕ →₀ ℕ,
      B (α.prod fun m e => powerSum K (m + 1) ^ e) (β.prod fun m e => powerSum K (m + 1) ^ e) =
        if α = β then α.prod fun m e =>
          (m + 1) ^ e * e ! * ((1 - q ^ (m + 1)) / (1 - t ^ (m + 1))) ^ e else 0) ↔
      B = (pairing q t).compl₁₂ (powerSumCoords K).toLinearMap (powerSumCoords K).toLinearMap := by
  have hb (α : ℕ →₀ ℕ) : (basisMonomials ℕ K).map (powerSumCoords K).symm.toLinearEquiv α =
      α.prod fun m e => powerSum K (m + 1) ^ e :=
    (powerSumCoords K).symm_apply_eq.2 (powerSumCoords_prod α).symm
  have hv (α β : ℕ →₀ ℕ) : pairing q t (monomial α 1) (monomial β 1) =
      if α = β then α.prod fun m e =>
        (m + 1) ^ e * e ! * ((1 - q ^ (m + 1)) / (1 - t ^ (m + 1))) ^ e else 0 := by
    rw [pairing_monomial, coeff_monomial, one_mul, pairingWeight, cycleTypeCentralizer]
    split_ifs with h1 h2 h2
    · simp [partRatio, Finsupp.prod, Finset.prod_mul_distrib]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact mul_zero _
  constructor
  · intro h
    refine LinearMap.BilinForm.ext_basis ((basisMonomials ℕ K).map
      (powerSumCoords K).symm.toLinearEquiv) fun α β => ?_
    rw [hb, hb, h, ← hv, ← powerSumCoords_prod, ← powerSumCoords_prod]
    rfl
  · rintro rfl α β
    rw [← hv, ← powerSumCoords_prod, ← powerSumCoords_prod]
    rfl

/-- Macdonald's scalar product is the bilinear form for which the products of power sums are
orthogonal, with `⟨p_α, p_α⟩ = z_α ∏ (1 - q^(α_i)) / (1 - t^(α_i))`. -/
theorem schurPairing_eq_of_orthogonal_powerSum (q t : K)
    (B : LinearMap.BilinForm K (MvPolynomial ℕ K))
    (hB : ∀ α β : ℕ →₀ ℕ,
      B (α.prod fun m e => powerSum K (m + 1) ^ e) (β.prod fun m e => powerSum K (m + 1) ^ e) =
        if α = β then α.prod fun m e =>
          (m + 1) ^ e * e ! * ((1 - q ^ (m + 1)) / (1 - t ^ (m + 1))) ^ e else 0)
    (R S : YoungDiagram) : B (schur K R) (schur K S) = schurPairing q t R S := by
  rw [(eq_pairing q t B).1 hB]
  exact pairing_schur q t R S

/-- There is exactly one bilinear form for which the products of power sums are orthogonal with the
squares of Macdonald. -/
theorem existsUnique_orthogonal_powerSum (q t : K) :
    ∃! B : LinearMap.BilinForm K (MvPolynomial ℕ K), ∀ α β : ℕ →₀ ℕ,
      B (α.prod fun m e => powerSum K (m + 1) ^ e) (β.prod fun m e => powerSum K (m + 1) ^ e) =
        if α = β then α.prod fun m e =>
          (m + 1) ^ e * e ! * ((1 - q ^ (m + 1)) / (1 - t ^ (m + 1))) ^ e else 0 :=
  ⟨_, (eq_pairing q t _).2 rfl, fun B => (eq_pairing q t B).1⟩

end FurtherNotions
