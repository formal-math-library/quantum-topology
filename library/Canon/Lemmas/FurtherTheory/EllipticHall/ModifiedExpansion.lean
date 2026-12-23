/-
Expansions of homogeneous functions in modified Macdonald functions.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.PrincipalValue
import Canon.Lemmas.SkeinStructure.EllipticHall.Grading
import Canon.SymmetricFunction.ModifiedMacdonald

/-!
# Homogeneous functions as classes of fixed points

For algebraically independent parameters the plethysm of a function of degree `D` is a combination
of the modified Macdonald functions with `D` boxes.  The vector `(n, m)` of the elliptic Hall
algebra gives such a class with `n` boxes.

## Main results

* `FurtherTheory.exists_sum_isModifiedMacdonald`: the expansion of a homogeneous function.
* `FurtherTheory.exists_sum_isModifiedMacdonald_apply`: that of `u_(n,m) · 1`.
-/

noncomputable section

namespace FurtherTheory

open EllipticHall EllipticHall.HallAlgebra MvPolynomial SkeinStructure SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-- The plethysm of a function of degree `D` is a combination of the modified Macdonald functions
with `D` boxes. -/
theorem exists_sum_isModifiedMacdonald (hqt : AlgebraicIndependent ℚ ![q, t])
    {f : MvPolynomial ℕ K} {D : ℕ} (hf : IsWeightedHomogeneous partWeight f D) :
    ∃ c : YoungDiagram →₀ K, (∀ μ ∈ c.support, μ.cells.card = D) ∧
      ∃ H : YoungDiagram → MvPolynomial ℕ K, (∀ μ ∈ c.support, IsModifiedMacdonald q t μ (H μ)) ∧
        powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) f = c.sum fun μ a => a • H μ := by
  classical
  have hinv := algebraicIndependent_inv_right hqt
  obtain ⟨B, hB⟩ := exists_macdonaldBasis hinv
  have hhom : ∀ μ, IsWeightedHomogeneous partWeight (B μ) μ.cells.card := fun μ =>
    isWeightedHomogeneous_of_isMacdonaldFunction ((hB μ _).2 rfl)
  have hf' : f = ∑ μ ∈ (B.repr f).support with μ.cells.card = D, B.repr f μ • B μ := by
    conv_lhs => rw [← hf.weightedHomogeneousComponent_same, ← B.linearCombination_repr f,
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul]
    split_ifs with h
    · rw [← h, (hhom μ).weightedHomogeneousComponent_same]
    · rw [(hhom μ).weightedHomogeneousComponent_ne _ (Ne.symm h), smul_zero]
  have hs : ∀ μ : YoungDiagram, t ^ (∑ b ∈ μ.cells, b.1) * integralFormFactor q t⁻¹ μ ≠ 0 :=
    fun μ => mul_ne_zero (pow_ne_zero _ (hqt.ne_zero 1)) (integralFormFactor_ne_zero hinv μ)
  refine ⟨Finsupp.indicator ((B.repr f).support.filter fun μ => μ.cells.card = D) fun μ _ =>
    B.repr f μ * (t ^ (∑ b ∈ μ.cells, b.1) * integralFormFactor q t⁻¹ μ)⁻¹, fun μ hμ => ?_,
    fun μ => (t ^ (∑ b ∈ μ.cells, b.1) * integralFormFactor q t⁻¹ μ) •
      powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) (B μ),
    fun μ _ => ⟨B μ, (hB μ _).2 rfl, rfl⟩, ?_⟩
  · exact (Finset.mem_filter.1 (Finsupp.support_indicator_subset _ _ hμ)).2
  · rw [Finsupp.sum_indicator_index _ (by simp)]
    conv_lhs => rw [hf', map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (hs μ), mul_one]

/-- The plethysm of `(q - 1) u_(n,m) · 1` is a combination of the modified Macdonald functions with
`n` boxes. -/
theorem exists_sum_isModifiedMacdonald_apply (hqt : AlgebraicIndependent ℚ ![q, t])
    {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) {n : ℕ}
    (hxn : (x : ℤ × ℤ).1 = n) :
    ∃ c : YoungDiagram →₀ K, (∀ μ ∈ c.support, μ.cells.card = n) ∧
      ∃ H : YoungDiagram → MvPolynomial ℕ K, (∀ μ ∈ c.support, IsModifiedMacdonald q t μ (H μ)) ∧
        powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) ((q - 1) • ρ (nonnegativeU q⁻¹ t x hx) 1) =
          c.sum fun μ a => a • H μ := by
  have hqt' := algebraicIndependent_inv_left hqt
  have hq1 : (q⁻¹)⁻¹ - 1 ≠ 0 := fun e => h.not_root 1 one_pos (by
    rw [pow_one]
    exact inv_eq_one.1 (sub_eq_zero.1 e))
  have hhom := raisesDegree_u (alpha_ne_zero hqt') hq1 (span_isMacdonaldFunction hqt') h x hx 1 0
    (isWeightedHomogeneous_one K partWeight)
  rw [hxn, Int.toNat_natCast, zero_add] at hhom
  exact exists_sum_isModifiedMacdonald hqt
    ((weightedHomogeneousSubmodule K partWeight n).smul_mem _ hhom)

end FurtherTheory

end
