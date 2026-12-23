/-
Complex signs of operators on spinors over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceComplex

/-!
# Complex signs on spinors over a cylinder

Operators on spinors over a cylinder have complex linear limits.  Their complex signs multiply when
the cylinder is cut, and they are one at invertible complex linear operators.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.multiplies_spinorLines`: signs multiply.
* `FurtherProofs.MonopoleKnot.SliceDatum.complexSigns_spinorLine`: the sign is one.
-/

open scoped BoundedContinuousFunction Quaternion
open Set Filter MeasureTheory UniformSpace
open FurtherProofs.PropertyP (IsAlmostComplex)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle

variable {D : SliceDatum} {ε : ℝ} (hε : ε * ε = 1)

/-- Operators on spinors over the cylinder are glued. -/
theorem isGlueing_spinorLines (a : ℝ) (r s t : D.SpinorTerm) :
    IsGlueing atTop (D.spinorCuts ε hε a) (D.spinorLines ε r t) (D.spinorLines ε r s)
      (D.spinorLines ε s t) := by
  have h := MetricBundle.isGlueing_lineOperators
    (Ψ := D.metric.cylinderEnd ε hε) (F := D.spinors) (F' := D.spinc.plus)
    (γ := cliffordSymbol) (L := .id ℝ ℍ[ℝ]) (L' := .id ℝ ℍ[ℝ])
    (fun c => D.spinors.isIdentification_translate c)
    (β := fun s : D.SpinorTerm => s.1) (fun s => s.2.2) a r s t
  exact h

/-- **Complex signs multiply** when the cylinder is cut. -/
theorem multiplies_spinorLines (a : ℝ) (r s t : D.SpinorTerm) :
    Multiplies atTop (D.spinorCuts ε hε a) 1
      (D.spinorLines ε r t) (complexSigns D.spinc.jetsI (spinorI D.metric.cylinder.volume))
      (D.spinorLines ε r s) (complexSigns D.spinc.jetsI (spinorI D.metric.cylinder.volume))
      (D.spinorLines ε s t) (complexSigns D.spinc.jetsI (spinorI D.metric.cylinder.volume)) := by
  have hJ := D.spinc.jetsI_comp_jetsI
  have hJ' := spinorI_comp_spinorI D.metric.cylinder.volume
  have h1 (b : Ioi (0 : ℝ)) := ((D.metric.cylinderEnd ε hε).laterNeck a b.2).isComplex_pieces
    (F := D.spinc.plus) (F'' := D.spinc.plus) (Y := (phase Complex.I).toContinuousLinearMap)
    (phase Complex.I).toContinuousLinearMap (J := D.spinc.jetsI) (J₁ := D.spinc.jetsI)
    (J₂ := D.spinc.jetsI) (D.spinc.plus.isIdentification_ofSet _)
    ((D.spinors.isIdentification_translate _).restrOpen (isOpen_lt (by fun_prop) continuous_const))
    D.spinc.jetValue_jetsI D.spinc.jetValue_jetsI D.spinc.jetValue_jetsI
  exact (isGlueing_spinorLines hε a r s t).isExhausting.exists_complexSigns_eq (.of_forall h1)
    (fun _ => hJ) (fun _ => hJ') hJ hJ' hJ hJ'
    (fun _ _ hK => isAlmostComplex_of_mem_spinorLines hε hK)
    (fun _ hK => isAlmostComplex_of_mem_spinorLines hε hK)
    fun _ hK => isAlmostComplex_of_mem_spinorLines hε hK

/-- **Invertible complex linear operators** on spinors have the complex sign one. -/
theorem complexSigns_spinorLine {d : ℝ →ᵇ Completion (SmoothSection D.spinors) →L[ℝ]
      Completion (SmoothSection D.spinors)}
    (hd : ∀ r, D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors (d r))
    (hi : (withForms (D.spinorLine d) (0 : D.spinc.plus.jets →L[ℝ] Fin 0 → ℝ)).IsInvertible) :
    complexSigns D.spinc.jetsI (spinorI D.metric.cylinder.volume)
      (withForms (D.spinorLine d) (0 : D.spinc.plus.jets →L[ℝ] Fin 0 → ℝ)) = 1 := by
  have h1 := spinorLine_comp_jetsI_of_forall hd
  refine complexOrientation_sign_eq_one D.spinc.jetsI_comp_jetsI (spinorI_comp_spinorI _)
    (D := fun _ : Unit => D.spinorLine d) (fun _ => ?_) .zero .zero hi
    (ContinuousLinearMap.ext fun x => Prod.ext (DFunLike.congr_fun h1 x.1)
      (Subsingleton.elim _ _)) ()
  rw [IsAlmostComplex, h1, sub_self]
  exact zero_mem _

end FurtherProofs.MonopoleKnot.SliceDatum
