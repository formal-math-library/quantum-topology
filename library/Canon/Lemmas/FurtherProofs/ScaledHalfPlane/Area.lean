/-
The measure of the half plane with marked points.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Scale
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The measure of the half plane with marked points

## Main results

* `ScaledHalfPlane.ae_area_iff`: the measure has the null sets of Lebesgue measure.
-/

open MeasureTheory Set
open scoped ENNReal
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

variable {X : Finset ℂ} {C : ℝ} {w : ℂ → ℝ}

theorem measurableSet_upperHalf : MeasurableSet upperHalf :=
  (isClosed_le continuous_const Complex.continuous_im).measurableSet

theorem restrict_upperHalf_diff (X : Finset ℂ) :
    volume.restrict (upperHalf \ X) = volume.restrict upperHalf :=
  Measure.restrict_congr_set (sdiff_null_ae_eq_self (X.finite_toSet.measure_zero _))

/-- Almost every point of the half plane is not a marked one. -/
theorem ae_restrict_mem_diff (X : Finset ℂ) :
    ∀ᵐ z ∂volume.restrict upperHalf, z ∈ upperHalf \ X := by
  rw [← restrict_upperHalf_diff X]
  exact ae_restrict_mem (measurableSet_upperHalf.diff X.finite_toSet.measurableSet)

theorem IsWeight.aemeasurable (hw : IsWeight X C w) :
    AEMeasurable (fun z => ENNReal.ofReal (w z ^ 4 * density X z)) (volume.restrict upperHalf) := by
  have h : AEMeasurable w (volume.restrict upperHalf) := by
    rw [← restrict_upperHalf_diff X]
    exact hw.contDiffOn.continuousOn.aemeasurable
      (measurableSet_upperHalf.diff X.finite_toSet.measurableSet)
  have h' : Measurable (density X) := by
    unfold density
    fun_prop
  exact ((h.pow_const 4).mul h'.aemeasurable).ennreal_ofReal

/-- The measures have the null sets of Lebesgue measure. -/
theorem ae_area_iff (hX : IsMarking X) (hw : IsWeight X C w) {P : ℂ → Prop} :
    (∀ᵐ z ∂area X w, P z) ↔ ∀ᵐ z ∂volume.restrict upperHalf, P z := by
  rw [area, ae_withDensity_iff' hw.aemeasurable, ← restrict_upperHalf_diff X]
  refine Filter.eventually_congr ?_
  filter_upwards [ae_restrict_mem
    (measurableSet_upperHalf.diff X.finite_toSet.measurableSet)] with z hz
  have := mul_pos (pow_pos (hw.pos z hz) 4) (density_pos hX.1 (z := z) hz.2)
  simp [this]

end ScaledHalfPlane

end
