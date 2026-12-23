/-
The basis of modified Macdonald functions and the sum over the fixed points.
-/
import Canon.AlgebraicGeometry.HilbertScheme.FixedPoints
import Canon.Lemmas.EllipticHall.FixedPoint.Modified
import Canon.Lemmas.FurtherTheory.EllipticHall.Plethysm
import Canon.Lemmas.FurtherTheory.EllipticHall.PrincipalValue

/-!
# Modified Macdonald functions and localisation

For algebraically independent `q`, `t` the modified Macdonald functions are a basis of the symmetric
functions.  The homomorphism `p_k ↦ 1 - a^k` sends each of them to the contribution of its fixed
point, whatever `q` and `t` are.

## Main results

* `FurtherTheory.exists_modifiedBasis`: the modified Macdonald functions are a basis.
* `FurtherTheory.exists_localisation`: the sum over the fixed points is one homomorphism.
-/

noncomputable section

namespace FurtherTheory

open EllipticHall MvPolynomial SkeinStructure SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-- The modified functions for `q`, `t` are multiples of the Macdonald functions for `q`, `t⁻¹`
under a scaling that is invertible, so they are a basis. -/
theorem exists_modifiedBasis (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃ B : Module.Basis YoungDiagram K (MvPolynomial ℕ K),
      ∀ μ F, IsModifiedMacdonald q t μ F ↔ F = B μ := by
  have hinv := algebraicIndependent_inv_right hqt
  obtain ⟨P, hP⟩ := exists_macdonaldBasis hinv
  set E := LinearEquiv.ofBijective (powerSumScaling fun k => (1 - t⁻¹ ^ k)⁻¹).toLinearMap
    (powerSumScaling_bijective hqt)
  have ha : ∀ μ : YoungDiagram,
      IsUnit (t ^ (∑ b ∈ μ.cells, b.1) * integralFormFactor q t⁻¹ μ) := fun μ =>
    isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (hqt.ne_zero 1))
      (integralFormFactor_ne_zero hinv μ))
  have hB : ∀ μ, (P.map E).isUnitSMul ha μ =
      (t ^ (∑ b ∈ μ.cells, b.1) * integralFormFactor q t⁻¹ μ) •
        powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) (P μ) := fun μ => by
    rw [Module.Basis.isUnitSMul_apply, Module.Basis.map_apply]
    rfl
  refine ⟨(P.map E).isUnitSMul ha, fun μ F => ?_⟩
  rw [hB]
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hF, rfl⟩
    rw [(hP μ F).1 hF]
  · rintro rfl
    exact ⟨P μ, (hP μ _).2 rfl, rfl⟩

variable (K) in
/-- **Localisation**: the homomorphism `p_k ↦ 1 - a^k` sends the modified Macdonald function of `μ`
to `∏ (1 - q^j t^i a)` over the boxes `(i, j)`, for all `q` and `t`; after the plethysm it is a
principal specialisation. -/
theorem exists_localisation : ∃ σ : MvPolynomial ℕ K →ₐ[K] Polynomial K,
    ∀ q t : K, AlgebraicIndependent ℚ ![q, t] →
      (∀ f, σ (powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) f) =
        principalSpecialization t⁻¹ Polynomial.X f) ∧
      ∀ (c : YoungDiagram →₀ K) (H : YoungDiagram → MvPolynomial ℕ K),
        (∀ μ ∈ c.support, IsModifiedMacdonald q t μ (H μ)) →
          σ (c.sum fun μ a => a • H μ) = HilbertScheme.exteriorEulerSeries q t c := by
  obtain ⟨σ, hσ⟩ := exists_algHom_powerSum (K := K) fun k => 1 - (Polynomial.X : Polynomial K) ^ k
  refine ⟨σ, fun q t hqt => ?_⟩
  have ht0 : t ≠ 0 := hqt.ne_zero 1
  have h1 : ∀ f, σ (powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) f) =
      principalSpecialization t⁻¹ Polynomial.X f := fun f => by
    rw [← FixedPoint.comp_eq_principalSpecialization
      (fun k => (sub_ne_zero.1 (one_sub_inv_pow_ne_zero hqt _ k.succ_pos)).symm) _ σ hσ
      (powerSumScaling fun k => (1 - t⁻¹ ^ k)⁻¹) fun k hk => ?_, AlgHom.comp_apply]
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact powerSumScaling_powerSum _ k
  refine ⟨h1, fun c H hH => ?_⟩
  rw [HilbertScheme.exteriorEulerSeries, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨P, hP, e⟩ := hH μ hμ
  rw [e, map_smul, map_smul, h1, mul_smul, Polynomial.smul_eq_C_mul (integralFormFactor q t⁻¹ μ),
    principalSpecialization_macdonald (algebraicIndependent_inv_right hqt) hP]
  congr 1
  rw [Polynomial.smul_eq_C_mul, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [mul_sub, ← map_mul, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, map_one, ← mul_assoc, ← map_mul,
    mul_comm (t ^ b.1)]

end FurtherTheory

end
