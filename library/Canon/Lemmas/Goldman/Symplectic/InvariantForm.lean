/-
An invariant inner product on the Lie algebra of a compact Lie group.
-/
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.Lie.RepresentationDifferential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# An invariant inner product

The differential at the identity of a faithful unitary representation pulls the real part of the
trace form `(A, B) ↦ tr (Aᴴ B)` back to an inner product on the Lie algebra of a compact Lie group
that the adjoint action preserves.

## Main results

* `LieGroup.exists_invariant_posDef`: the inner product.
-/

open Function LieGroup.ChartCalculus Matrix
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace LieGroup

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (G : Type*) [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

/-- A compact Lie group has an inner product on its Lie algebra invariant under `Ad`. -/
theorem exists_invariant_posDef :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ,
      (∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b) ∧
      (∀ a b, B a b = B b a) ∧ ∀ a, B a a = 0 → a = 0 := by
  obtain ⟨n, ι, hι, hinj, hu⟩ := exists_injective_unitary_representation E G
  have : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℂ) := Module.Finite.trans ℂ _
  set L := repDeriv (E := E) ι with hL
  let β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => ((L a)ᴴ * L b).trace.re)
    (fun a a' b => by simp [Matrix.add_mul])
    (fun r a b => by simp [Matrix.conjTranspose_smul])
    (fun a b b' => by simp [Matrix.mul_add])
    (fun r a b => by simp)
  refine ⟨(LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ β).toContinuousLinearMap,
    fun k a b => ?_, fun a b => ?_, fun a ha => repDeriv_injective hι hinj ?_⟩
  · show ((L (chartAd 𝓘(ℝ, E) k a))ᴴ * L (chartAd 𝓘(ℝ, E) k b)).trace.re =
      ((L a)ᴴ * L b).trace.re
    have h1 : (ι k)ᴴ * ι k = 1 := (Unitary.mem_iff.1 (hu k)).1
    have h2 : ι k⁻¹ = (ι k)ᴴ := (left_inv_eq_right_inv h1
      (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    rw [hL, repDeriv_chartAd hι, repDeriv_chartAd hι, h2, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ι k)ᴴ (ι k), h1, Matrix.one_mul, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_one]
  · show ((L a)ᴴ * L b).trace.re = ((L b)ᴴ * L a).trace.re
    rw [← conjTranspose_conjTranspose ((L a)ᴴ * L b), trace_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose]
    exact Complex.conj_re _
  · have ha' : ((L a)ᴴ * L a).trace.re = 0 := ha
    have him : ((L a)ᴴ * L a).trace.im = 0 := by
      have := (Matrix.posSemidef_conjTranspose_mul_self (L a)).trace_nonneg
      exact (Complex.nonneg_iff.1 this).2.symm
    rw [map_zero]
    exact trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext ha' him)

end LieGroup

end
