/-
The Macdonald functions for algebraically independent parameters are a basis.
-/
import Canon.Lemmas.SkeinStructure.Macdonald.Triangular
import Canon.Lemmas.SymmetricFunction.MacdonaldPairing

/-!
# The basis of Macdonald functions

For algebraically independent `q`, `t` in a field of characteristic zero every diagram has one
Macdonald function, and these are a basis of the symmetric functions.

## Main results

* `FurtherTheory.linearIndependent_of_isUnitriangular`: unitriangular families are independent.
* `FurtherTheory.exists_macdonaldBasis`: the Macdonald functions are a basis.
* `FurtherTheory.span_isMacdonaldFunction`: the Macdonald functions span.
-/

noncomputable section

namespace FurtherTheory

open MvPolynomial SkeinStructure SkeinStructure.Macdonald SymmetricFunction

variable {K : Type*} [Field K]

/-- A unitriangular family is linearly independent. -/
theorem linearIndependent_of_isUnitriangular {P : YoungDiagram → MvPolynomial ℕ K}
    (hP : IsUnitriangular P) : LinearIndependent K P := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  by_contra! h
  obtain ⟨μ₀, hμ₀, hne₀⟩ := h
  obtain ⟨μ, hμ, hmax⟩ := (s.filter fun μ => g μ ≠ 0).exists_max_image rowPotential
    ⟨μ₀, Finset.mem_filter.2 ⟨hμ₀, hne₀⟩⟩
  rw [Finset.mem_filter] at hμ
  have hc := congrArg (fun F => (schurBasis K).repr F μ) hg
  simp only [map_sum, map_smul, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul] at hc
  rw [Finset.sum_eq_single μ (fun ν hν hne => ?_) (fun hn => absurd hμ.1 hn), (hP μ).1,
    mul_one] at hc
  · exact hμ.2 hc
  · by_cases hg0 : g ν = 0
    · rw [hg0, zero_mul]
    · rw [mul_eq_zero]
      refine Or.inr (by_contra fun hr => hne ?_)
      have hle := (hP ν).2 μ hr
      exact ((rowPotential_le hle).2 (hmax ν (Finset.mem_filter.2 ⟨hν, hg0⟩))).symm

/-- For algebraically independent parameters the Macdonald functions are a basis. -/
theorem exists_macdonaldBasis [CharZero K] {q t : K} (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃ B : Module.Basis YoungDiagram K (MvPolynomial ℕ K),
      ∀ μ F, IsMacdonaldFunction q t μ F ↔ F = B μ := by
  choose P hP huniq using existsUnique_isMacdonaldFunction hqt
  have hU : IsUnitriangular P := fun μ => by
    obtain ⟨c, h1, h2, h3, -⟩ := exists_coeff_of_isMacdonaldFunction (hP μ)
    have hc : (schurBasis K).repr (P μ) = c := by
      conv_rhs => rw [← (schurBasis K).repr_linearCombination c, Finsupp.linearCombination_apply]
      simp only [schurBasis_apply, ← h3]
    rw [hc]
    exact ⟨h1, fun a ha => h2 a (Finsupp.mem_support_iff.2 ha)⟩
  refine ⟨Module.Basis.mk (linearIndependent_of_isUnitriangular hU)
    (span_range_of_isUnitriangular hU).ge, fun μ F => ?_⟩
  rw [Module.Basis.mk_apply]
  exact ⟨fun h => huniq μ F h, fun h => h ▸ hP μ⟩

/-- For algebraically independent parameters the Macdonald functions span. -/
theorem span_isMacdonaldFunction [CharZero K] {q t : K} (hqt : AlgebraicIndependent ℚ ![q, t]) :
    Submodule.span K {P | ∃ μ, IsMacdonaldFunction q t μ P} = ⊤ := by
  obtain ⟨B, hB⟩ := exists_macdonaldBasis hqt
  rw [← B.span_eq]
  congr 1
  ext P
  simp only [hB, Set.mem_ofPred_eq, Set.mem_range, eq_comm]

end FurtherTheory

end
