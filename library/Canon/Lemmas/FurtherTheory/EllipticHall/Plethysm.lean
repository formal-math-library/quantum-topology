/-
The plethystic substitution of the modified Macdonald functions.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.GenericParameters
import Canon.Lemmas.SkeinStructure.EllipticHall.RayMap
import Canon.Lemmas.SkeinStructure.Macdonald.Pairing
import Canon.SymmetricFunction.ModifiedMacdonald

/-!
# Rescaling the power sums

In the coordinates of the power sums the homomorphism `p_k ↦ c_k p_k` rescales the variables, so it
is bijective if no `c_k` vanishes.

## Main results

* `FurtherTheory.powerSumCoords_powerSumScaling`: the rescaling in the coordinates.
* `FurtherTheory.powerSumScaling_inverse`: rescalings by inverse factors are inverse to each other.
* `FurtherTheory.powerSumScaling_bijective`: the plethysm of the modified Macdonald functions.
-/

noncomputable section

namespace FurtherTheory

open MvPolynomial SkeinStructure SkeinStructure.Macdonald SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-- The coordinates of a power sum. -/
theorem powerSumCoords_powerSum (k : ℕ) : powerSumCoords K (powerSum K (k + 1)) = X k := by
  rw [← map_powerSum_ringHom (algebraMap ℚ K), powerSumCoords_rationalMap]
  have h : powerSumEquiv (powerSum ℚ (k + 1)) = X k :=
    specializePowerSum_apply_powerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) k
  rw [h, rationalMap, map_X]

/-- The rescaling in the coordinates of the power sums. -/
theorem powerSumCoords_powerSumScaling (c : ℕ → K) (f : MvPolynomial ℕ K) :
    powerSumCoords K (powerSumScaling c f) =
      aeval (fun m => C (c (m + 1)) * (X m : MvPolynomial ℕ K)) (powerSumCoords K f) := by
  have h : (powerSumCoords K : MvPolynomial ℕ K →ₐ[K] _).comp (powerSumScaling c) =
      (aeval fun m => C (c (m + 1)) * (X m : MvPolynomial ℕ K)).comp
        (powerSumCoords K : MvPolynomial ℕ K →ₐ[K] _) := by
    refine MvPolynomial.algHom_ext fun m => ?_
    have h1 : powerSumCoords K (X m) = rationalMap (powerSumEquiv (X m)) := by
      simp [powerSumCoords]
    have h2 : powerSumEquiv (X m) =
        completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) (m + 1) := aeval_X _ _
    set S : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K :=
      aeval fun m => C (c (m + 1)) * (X m : MvPolynomial ℕ K)
    have h3 : powerSumScaling c (X m) =
        completeOfPowerSum (fun k => c k • powerSum K k) (m + 1) := aeval_X _ _
    show powerSumCoords K (powerSumScaling c (X m)) = S (powerSumCoords K (X m))
    rw [h1, h2, h3, ringHom_completeOfPowerSum]
    refine (ringHom_completeOfPowerSum (powerSumCoords K : MvPolynomial ℕ K →+* MvPolynomial ℕ K)
      _ _).trans (Eq.trans (completeOfPowerSum_congr (fun j hj => ?_) _)
        (ringHom_completeOfPowerSum (S : MvPolynomial ℕ K →+* MvPolynomial ℕ K) _ _).symm)
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [RingHom.coe_coe, RingHom.coe_coe, map_smul, powerSumCoords_powerSum, Nat.add_sub_cancel,
      rationalMap, map_X, aeval_X, smul_eq_C_mul]
  exact AlgHom.congr_fun h f

/-- The rescaling multiplies the power sums. -/
theorem powerSumScaling_powerSum (c : ℕ → K) (k : ℕ) :
    powerSumScaling c (powerSum K (k + 1)) = c (k + 1) • powerSum K (k + 1) :=
  (powerSumCoords K).injective <| by
    rw [powerSumCoords_powerSumScaling, map_smul, powerSumCoords_powerSum, aeval_X, smul_eq_C_mul]

/-- Rescalings by inverse factors are inverse to each other. -/
theorem powerSumScaling_inverse {c d : ℕ → K} (h : ∀ k, 0 < k → c k * d k = 1)
    (f : MvPolynomial ℕ K) : powerSumScaling c (powerSumScaling d f) = f := by
  have : (powerSumScaling c).comp (powerSumScaling d) = AlgHom.id K _ :=
    algHom_ext_powerSum fun k hk => by
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [AlgHom.comp_apply, powerSumScaling_powerSum, map_smul, powerSumScaling_powerSum,
        smul_smul, mul_comm, h _ hk, one_smul, AlgHom.id_apply]
  exact AlgHom.congr_fun this f

/-- For algebraically independent parameters the factors of the plethysm are not zero. -/
theorem one_sub_inv_pow_ne_zero (hqt : AlgebraicIndependent ℚ ![q, t]) (k : ℕ) (hk : 0 < k) :
    1 - t⁻¹ ^ k ≠ 0 := fun e => by
  have := (eq_zero_of_zpow_mul_zpow_eq_one (algebraicIndependent_inv_right hqt) (a := 0) (b := k)
    (by rw [zpow_zero, one_mul, zpow_natCast]; exact (sub_eq_zero.1 e).symm)).2
  omega

/-- For algebraically independent parameters the plethysm is bijective. -/
theorem powerSumScaling_bijective (hqt : AlgebraicIndependent ℚ ![q, t]) :
    Function.Bijective (powerSumScaling fun k => (1 - t⁻¹ ^ k)⁻¹) :=
  Function.bijective_iff_has_inverse.2 ⟨powerSumScaling fun k => 1 - t⁻¹ ^ k,
    powerSumScaling_inverse fun k hk => mul_inv_cancel₀ (one_sub_inv_pow_ne_zero hqt k hk),
    powerSumScaling_inverse fun k hk => inv_mul_cancel₀ (one_sub_inv_pow_ne_zero hqt k hk)⟩

end FurtherTheory

end
