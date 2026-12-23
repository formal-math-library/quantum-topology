/-
Operators with compact resolvent are self-adjoint Fredholm operators.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.Fredholm
import Canon.Lemmas.FurtherNotions.OrientationTransport.Symmetric
import Canon.Lemmas.SpectralFlow.CompactResolvent.Range

/-!
# Operators with compact resolvent

A symmetric operator with a bijective real shift is self-adjoint.  So an operator with compact
resolvent is a self-adjoint Fredholm operator.

## Main result

* `SpectralFlow.CompactResolvent.isSelfAdjointFredholm`: operators with compact resolvent.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

namespace SpectralFlow.CompactResolvent

open FurtherNotions.OrientationTransport

variable [CompleteSpace X]

/-- An operator with compact resolvent is a self-adjoint Fredholm operator. -/
theorem isSelfAdjointFredholm (h : CompactResolvent j T) : IsSelfAdjointFredholm j T := by
  obtain ⟨c, hc⟩ := h.exists_bijective
  refine ⟨h.injective, isSelfAdjoint_of_bijective h.injective h.symm hc, ?_, ?_, ?_⟩
  · set e := equivOfBijective hc
    refine ⟨‖(e.symm : 𝓗 →L[ℝ] X)‖ * (1 + |c|), fun x => ?_⟩
    have h1 : ‖x‖ ≤ ‖(e.symm : 𝓗 →L[ℝ] X)‖ * ‖T x - c • j x‖ := by
      conv_lhs => rw [← e.symm_apply_apply x]
      exact (e.symm : 𝓗 →L[ℝ] X).le_opNorm _
    rw [mul_assoc]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h2 := norm_sub_le (T x) (c • j x)
    rw [norm_smul, Real.norm_eq_abs] at h2
    nlinarith [norm_nonneg (j x), norm_nonneg (T x), abs_nonneg c]
  · have := h.finiteDimensional_map_ker
    exact (Submodule.equivMapOfInjective (j : X →ₗ[ℝ] 𝓗) h.injective _).symm.finiteDimensional
  · have h1 : LinearMap.range (T : X →ₗ[ℝ] 𝓗) =
        ((LinearMap.ker (T : X →ₗ[ℝ] 𝓗)).map (j : X →ₗ[ℝ] 𝓗))ᗮ := by
      ext y
      rw [Submodule.mem_orthogonal]
      constructor
      · rintro ⟨a, rfl⟩ _ ⟨b, hb, rfl⟩
        change ⟪j b, T a⟫ = 0
        rw [← h.symm, show T b = 0 from hb, inner_zero_left]
      · exact fun hy => (h.exists_apply_eq fun v hv => hy _ ⟨v, hv, rfl⟩).imp fun a ha => ha.1
    rw [h1]
    exact Submodule.isClosed_orthogonal _

end SpectralFlow.CompactResolvent
