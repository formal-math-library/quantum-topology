import Canon.Lemmas.Skein.TangleSkeinHom
import Canon.QuantumTrace.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A family of traces that sends every tangle to one

For some `w` the skein relations allow this. The family is not a quantum trace.
-/

open scoped Manifold ContDiff

namespace Published2.QuantumTraceExamples

open Skein MulOpposite

theorem exists_constantFamily :
    ∃ (w : ℂˣ) (Tr : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type) (E : Type) [Fintype F]
      (lam : Surface.IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ] ↥(ChekhovFock.balanced w lam.side))),
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
        (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type) (E : Type) [Fintype F]
        (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
        (K : StatedSurfaceTangle (𝓡∂ 2) S), Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K)) = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, 1 * (a * a) + (-1) * a + 1 = 0 :=
    exists_quadratic_eq_zero one_ne_zero (IsAlgClosed.exists_eq_mul_self _)
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_eq_mul_self a
  have hz : z ≠ 0 := by
    rintro rfl
    norm_num at ha
  have hw : ((((Units.mk0 z hz)⁻¹)⁻¹ ^ 2 : ℂˣ) : ℂ) + (((((Units.mk0 z hz)⁻¹)⁻¹ ^ 2)⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [inv_inv, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0]
    field_simp
    linear_combination ha
  have hex := fun (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) =>
    TangleSkein.exists_algHom_mk_eq_one o ((𝓡∂ 2).boundary S) ℤˣ _ hw
  refine ⟨(Units.mk0 z hz)⁻¹, fun S _ _ _ o F E _ lam _ =>
    (Algebra.ofId ℂ ↥(ChekhovFock.balanced _ lam.side)).comp
      (AlgHom.fromOpposite (Classical.choose (hex S o)) fun _ _ => Commute.all _ _),
    fun S _ _ _ o F E _ lam _ K => ?_⟩
  have h₁ := Classical.choose_spec (hex S o) K
  simp [h₁]

end Published2.QuantumTraceExamples
