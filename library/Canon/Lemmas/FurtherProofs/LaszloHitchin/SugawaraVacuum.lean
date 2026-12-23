/-
Vector fields on the vacuum vector.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Properties
import Canon.QuantumRep.SUn.Vacua

/-!
# The operator of a vector field on the vacuum vector

On the vacuum vector of level `K` the operator of a vector field with a pole of order `M` is, up to
the factor `K + N`, a finite sum of products of two loops with poles, with coefficients that do not
depend on the level.

## Main results

* `LaszloHitchin.smul_vectorFieldOperator_slHighestVector`.
-/

noncomputable section

open CFT CFT.Propagation FarTopology.ConformalBlocks LieAlgebra LieAlgebra.AffineLaurent
  LieAlgebra.SpecialLinear Module QuantumRep.SUn
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloHitchin

variable {N : ℕ}

/-- **The operator of a vector field on the vacuum vector.** -/
theorem smul_vectorFieldOperator_slHighestVector [NeZero N] (hN : 2 ≤ N) (K M : ℕ)
    {ℓ : LaurentSeries ℂ} (hℓ : ∀ k < -(M : ℤ), ℓ.coeff k = 0) :
    ((K : ℂ) + N) • vectorFieldOperator hN K ℓ (slHighestVector hN (vacuumWeight hN K)) =
      -(2 : ℂ)⁻¹ • ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ℓ.coeff (-1 - i - j) • ∑ a,
        (vacuumRep hN K).toLieHom (AffineLaurent.loop _ _
          (HahnSeries.single (-(i + 1) : ℤ) (1 : ℂ) ⊗ₜ slBasis N a))
          ((vacuumRep hN K).toLieHom (AffineLaurent.loop _ _
            (HahnSeries.single (-(j + 1) : ℤ) (1 : ℂ) ⊗ₜ
              (slTraceForm N).dualBasis SpecialLinear.traceForm_nondegenerate (slBasis N) a))
            (slHighestVector hN (vacuumWeight hN K))) := by
  set v := slHighestVector hN (vacuumWeight hN K)
  let J := AffineLaurent.currents (vacuumRep hN K) (isSmoothModule_slRep hN _)
  let F : ℤ → ℤ → vacuumModule hN K := fun n p =>
    J.orderedPair SpecialLinear.traceForm_nondegenerate (slBasis N) n p v
  have hJ : ∀ m, 0 ≤ m → ∀ x, J.mode m x v = 0 := fun m hm x =>
    slRep_apply_eq_zero_of_weight_zero hN _ rfl _ (fun k hk => by
      rw [HahnSeries.coeff_single, if_neg (by omega)]) x
  have hF : ∀ n p, p ≤ n ∨ 0 ≤ p → F n p = 0 := fun n p h =>
    J.orderedPair_apply_eq_zero _ _ (slTraceForm_isSymm N) le_rfl hJ (by rwa [sub_zero])
  have hL : ∀ n a, a ≤ n → vacuumSugawara hN K n v =
      (2 * ((K : ℂ) + N))⁻¹ • ∑ p ∈ Finset.Icc a 0, F n p := fun n a ha =>
    congrArg _ (J.sugawaraSum_apply_eq_sum _ _ (slTraceForm_isSymm N) n le_rfl hJ (by omega) le_rfl)
  have hc : ∀ n, (HahnSeries.single (-1) 1 * ℓ).coeff n = ℓ.coeff (n + 1) := fun n => by
    conv_lhs => rw [show n = n + 1 + -1 by ring, mul_comm, HahnSeries.coeff_mul_single_add, mul_one]
  have hK : (K : ℂ) + N ≠ 0 := by exact_mod_cast (show K + N ≠ 0 by omega)
  rw [vectorFieldOperator, LinearMap.neg_apply, LaurentSeries.seriesOperator_apply_eq_sum _
    (lo := -2 * M - 1) (hi := -2) (fun k hk => by rw [hc, hℓ _ (by omega)]) fun n hn => by
      rw [hL n n le_rfl, Finset.sum_eq_zero fun p hp => hF n p (by omega), smul_zero]]
  have h1 : ∀ n ∈ Finset.Icc (-2 * (M : ℤ) - 1) (-2),
      (HahnSeries.single (-1) 1 * ℓ).coeff n • vacuumSugawara hN K n v = (2 * ((K : ℂ) + N))⁻¹ •
        ∑ p ∈ Finset.Icc (-2 * (M : ℤ) - 1) 0, ℓ.coeff (n + 1) • F n p := fun n hn => by
    rw [hc, hL n _ (Finset.mem_Icc.1 hn).1, smul_comm, Finset.smul_sum]
  rw [Finset.sum_congr rfl h1, ← Finset.smul_sum, smul_neg, smul_smul, mul_inv, mul_left_comm,
    mul_inv_cancel₀ hK, mul_one, neg_smul, ← Finset.sum_product', ← Finset.sum_product']
  refine congrArg (fun w => -((2 : ℂ)⁻¹ • w)) (Finset.sum_of_injOn
    (fun x : ℕ × ℕ => ((-2 - x.1 - x.2 : ℤ), (-(x.1 + 1) : ℤ))) ?_ ?_ ?_ ?_).symm
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨i, j⟩ h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
      Finset.mem_Icc] at h ⊢
    omega
  · rintro ⟨n, p⟩ - h
    by_cases hp : p ≤ n ∨ 0 ≤ p
    · rw [hF n p hp, smul_zero]
    · rw [hℓ _ ?_, zero_smul]
      by_contra hn
      refine h ⟨((-p - 1).toNat, (p - n - 1).toNat), ?_, ?_⟩
      · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
        omega
      · simp only [Prod.mk.injEq]
        omega
  · rintro ⟨i, j⟩ -
    refine congrArg₂ (fun k w => ℓ.coeff k • w) (by ring) ?_
    have h0 : Currents.orderConstant (Fin (finrank ℂ (sl (Fin N) ℂ))) (K : ℂ) (-2 - i - j)
        (-(i + 1)) = 0 := if_neg (by omega)
    have h2 := LinearMap.congr_fun (J.pairMode_eq_orderedPair
      SpecialLinear.traceForm_nondegenerate (slBasis N) (-2 - i - j) (-(i + 1))) v
    rw [h0, zero_smul, add_zero, show (-2 - i - j : ℤ) - -(i + 1) = -(j + 1) by ring] at h2
    exact (LinearMap.sum_apply _ _ _).symm.trans h2

end LaszloHitchin

end
