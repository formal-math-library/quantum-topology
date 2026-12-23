/-
The operators of the strip without punctures given by a lead field and a field of order zero.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceStrip
import Canon.Published2.CauchyRiemannType

/-!
# Operators with a lead field on the strip

The proofs state the formula of a Cauchy-Riemann operator for the strip without finitely many
punctures, where lengths are those of a metric that is cylindrical at the punctures.  Without
punctures this metric is the flat one, and the operators are the official real linear
Cauchy-Riemann operators on the strip with real boundary values.

## Main results

* `Published2.Links.StripSobolev.isLeadMap_iff`
-/

open FloerAnalysis FloerAnalysis.Punctured MeasureTheory Published2.CauchyRiemannType
open FarFloer.Signs (IsLeadMap coeFn_stripTargetEquiv stripTargetEquiv)
open HeegaardFloer (strip)
open scoped ENNReal

namespace Published2.Links.StripSobolev

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **The operators with a lead field are the Cauchy-Riemann operators.**  Let `J` be a field of
linear complex structures on the strip and `A` any field.  A bounded operator `L` from the sections
of the strip with no puncture to `L^p` has the formula `FarFloer.Signs.IsLeadMap` with the lead
field `J` and the field `A` of order zero exactly when it is the official real linear
Cauchy-Riemann operator with these coefficients, on the maps of class `W^{1,p}` of the strip with
real values on both edges. -/
theorem isLeadMap_iff (hJ : ∀ x ∈ strip, ∀ v, J x (J x v) = -v)
    (L : PuncturedSections d isSpaced_empty p →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))) :
    IsLeadMap J A L ↔
      IsRealCauchyRiemann J A
        (stripTargetEquiv.symm.toContinuousLinearMap.comp
          (L.comp stripEquiv.symm.toContinuousLinearMap)) := by
  have hT (f : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))) :
      ∀ᵐ x ∂volume.restrict strip, stripTargetEquiv.symm f x = f x := by
    filter_upwards [ae_empty_iff.1 (coeFn_stripTargetEquiv (stripTargetEquiv.symm f))] with x hx
    rw [← hx, ContinuousLinearEquiv.apply_symm_apply]
  constructor
  · refine fun h => ⟨fun ξ hξ => hξ.1, hJ, fun ξ => ?_⟩
    obtain ⟨η, rfl⟩ := stripEquiv.surjective ξ
    filter_upwards [hT (L η), ae_empty_iff.1 (h η), coeFn_mainPart_empty η] with x h₁ h₂ h₃
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [h₁, h₂, scale_empty, one_smul, ← h₃]
    rfl
  · rintro ⟨-, -, h⟩ η
    have h' := h (stripEquiv η)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] at h'
    refine ae_empty_iff.2 ?_
    filter_upwards [hT (L η), h', coeFn_mainPart_empty η] with x h₁ h₂ h₃
    rw [scale_empty, one_smul, ← h₁, ← h₃]
    exact h₂

end Published2.Links.StripSobolev
