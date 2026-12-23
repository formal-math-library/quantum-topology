/-
Compact linear groups are orthogonal.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.Lemmas.WittenVolume.MatrixAverage
import Mathlib.Analysis.Matrix.Order

/-!
# Compact linear groups are orthogonal

* `FurtherNotions.exists_orthogonal_faithful`: a compact group with a faithful complex representation
  has a faithful orthogonal representation.
-/

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace FurtherNotions

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {N : ℕ}

/-- A compact group of invertible complex matrices is conjugate to a group of unitary matrices. -/
theorem exists_conj_mem_unitaryGroup {f : G →* GL (Fin N) ℂ} (hf : Continuous f) :
    ∃ S : GL (Fin N) ℂ, ∀ g, (S * f g * S⁻¹ : GL (Fin N) ℂ).val ∈ unitaryGroup (Fin N) ℂ := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := (Measure.haarMeasure ⊤).inv
  have : IsProbabilityMeasure (Measure.haarMeasure (G := G) ⊤) := ⟨Measure.haarMeasure_self⟩
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨P, hP, hfP⟩ := WittenVolume.exists_invariant_form μ
    (π := (Units.coeHom _).comp f) (Units.continuous_val.comp hf)
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hP.posSemidef.nonneg
  obtain ⟨S, rfl⟩ : IsUnit A :=
    (isUnit_iff_isUnit_det A).2 (isUnit_of_mul_isUnit_right
      (det_mul (star A) A ▸ (isUnit_iff_isUnit_det _).1 hP.isUnit))
  refine ⟨S, fun g => mem_unitaryGroup_iff'.2 ?_⟩
  have h : star (f g) * (star S * S) * f g = star S * S := Units.ext (hfP g)
  have e : star (S * f g * S⁻¹) * (S * f g * S⁻¹) = 1 := by
    calc _ = (star S)⁻¹ * (star (f g) * (star S * S) * f g) * S⁻¹ := by
          simp only [star_mul, star_inv, mul_assoc]
      _ = 1 := by rw [h]; group
  exact congrArg Units.val e

/-- A compact group with a faithful complex representation has a faithful orthogonal one. -/
theorem exists_orthogonal_faithful {f : G →* GL (Fin N) ℂ} (hf : Continuous f)
    (hfi : Function.Injective f) :
    ∃ (M : ℕ) (φ : G →* orthogonalGroup (Fin M) ℝ), Continuous φ ∧ Function.Injective φ := by
  obtain ⟨S, hS⟩ := exists_conj_mem_unitaryGroup hf
  let u : G →* unitaryGroup (Fin N) ℂ :=
    ((Units.coeHom _).comp ((MulAut.conj S).toMonoidHom.comp f)).codRestrict _ hS
  have hu : Continuous u :=
    (Units.continuous_val.comp ((continuous_const.mul hf).mul continuous_const)).subtype_mk _
  have hr : Function.Injective (OrthogonalSpectrum.realifyMatrix N) :=
    (reindexAlgEquiv ℝ ℝ finProdFinEquiv).injective.comp
      ((compAlgEquiv (Fin N) (Fin 2) ℝ ℝ).injective.comp
        (map_injective (Algebra.leftMulMatrix_injective Complex.basisOneI)))
  refine ⟨N * 2, (OrthogonalSpectrum.realifyHom N).comp u, ?_, fun g h e => hfi ?_⟩
  · exact ((OrthogonalSpectrum.realifyMatrix N).toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_subtype_val.comp hu)).subtype_mk _
  · exact (MulAut.conj S).injective (Units.ext (hr (congrArg Subtype.val e)))

end FurtherNotions
