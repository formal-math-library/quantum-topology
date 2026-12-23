/-
Complex linear limits on forms and on spinors exist.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.DiracEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceParts

/-!
# Limits on forms and on spinors exist

The symmetric operators of first order on the forms and on the spinors of a slice become complex
linear after terms of order zero, and a multiple of the identity makes the operators over the
cylinder invertible.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.nonempty_formTerm`: limits on forms.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace WithLp
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

section General

variable {n : ℕ} {T : MetricFrame I Y n} {V W S : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {ρ : V ≃ₗᵢ[ℝ] S}
  {σ : W ≃ₗᵢ[ℝ] S} {γ : Fin (n + 1) → V →L[ℝ] W} {β : Fin n → S →L[ℝ] S} {F : MetricBundle T S}
  {G : MetricBundle T.cylinder V} {y : Y → S →L[ℝ] S}

/-- Complex linear terms exist for which the operator over the cylinder is invertible. -/
theorem exists_isInvertible_pathOperator (hI : IsComplexField F β y)
    (hγ : IsDiracSymbol γ) (hσ : ∀ p, σ (γ 0 p) = ρ p) (hβ : IsParallelSymbol F F β)
    (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p))
    (hρ : IsParallel G F.cylinder ρ.toLinearEquiv.toLinearMap) :
    ∃ b, hI.IsLinearTerm hβ b ∧ (F.pathOperator G γ ρ σ.symm (.const ℝ b)).IsInvertible := by
  borelize Y
  obtain ⟨b, hb, c, hc, h⟩ := hI.exists_isLinearTerm hβ (inner_sliceSymbol hγ hσ hσβ)
    (sliceSymbol_sliceSymbol hγ hσ hσβ)
  exact ⟨b, hb, isInvertible_lineOperator (Ψ := T.cylinderEnd 1 (one_mul 1)) hγ hσ hβ hσβ hρ hc h⟩

end General

/-- **Limits on forms exist.** -/
theorem MetricFrame.nonempty_formTerm {T : MetricFrame I Y 3} (hI : IsComplexField T.sliceForms
    (hessianSymbol ℝ) fun _ => (formI ℝ).toContinuousLinearMap) : Nonempty T.FormTerm :=
  have ⟨b, hb, h⟩ := exists_isInvertible_pathOperator (σ := (consForm 3 ℝ).symm) hI
    isDiracSymbol_valueSymbol (fun p => by rw [valueSymbol_zero]; rfl) T.isParallelSymbol_sliceForms
    consForm_symm_valueSymbol T.isParallel_lineForms
  ⟨b, ⟨hI, hb⟩, h⟩

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- **Limits on spinors exist.** -/
instance (N : SliceDatum) : Nonempty N.SpinorTerm :=
  have ⟨b, hb, h⟩ := exists_isInvertible_pathOperator (σ := .refl ℝ ℍ[ℝ]) N.isComplexField_spinors
    isDiracSymbol_cliffordSymbol (fun p => by simp [cliffordSymbol_apply, clifford_single_zero])
    N.isParallelSymbol_spinors (fun _ _ => rfl) N.isParallel_plus
  ⟨b, hb, h⟩

end FurtherProofs.MonopoleKnot.SliceDatum
