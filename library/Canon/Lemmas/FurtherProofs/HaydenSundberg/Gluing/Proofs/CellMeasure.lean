/-
Ideal tetrahedra have finite volume.
-/
import Canon.Manifold3.GromovNorm.Proofs.SimplexBound

/-!
# The volume of an ideal tetrahedron is finite

Four null vectors whose forms are independent span an ideal tetrahedron of hyperbolic space, and it
has finite measure.

## Main results

* `FurtherProofs.HaydenSundberg.hyperbolicMeasure_cell_ne_top`
-/

noncomputable section

open Matrix MeasureTheory Canon Canon.UpperHalfSpace3 Canon.IdealTetrahedron

namespace FurtherProofs.HaydenSundberg

/-- The cell of four independent null forms has finite hyperbolic measure. -/
theorem hyperbolicMeasure_cell_ne_top {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v) :
    hyperbolicMeasure (cell v) ≠ ⊤ := by
  have hsum (c : Fin 4 → ℝ) :
      formCoords (nullSum v c) = ∑ k, c k • formCoords (nullForm (v k)) := funext fun q => by
    fin_cases q <;>
      simp [formCoords, nullSum_apply, nullForm_apply, Finset.sum_apply, Complex.re_sum,
        Complex.im_sum]
  have hdet : (Matrix.of fun k => formCoords (nullForm (v k))).det ≠ 0 := by
    refine ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero
    refine Fintype.linearIndependent_iff.2 fun c hc k => ?_
    have h0 : formCoords (nullSum v c) = formCoords 0 := (hsum c).trans (hc.trans (funext fun q => by
      fin_cases q <;> simp [formCoords]))
    have h := congrArg coordForm h0
    rw [coordForm_formCoords (isHermitian_nullSum _ _), coordForm_formCoords isHermitian_zero] at h
    simpa [coord_nullSum hv] using congrFun (congrArg (coord v) h) k
  rw [← counted_nullForms_eq_cell (Equiv.refl _)
    (sub_ne_zero.1 (vecDet_ne_zero hv (k := 0) (l := 1) (by decide))) hdet]
  exact measure_coneSign_ne_zero fun k => isConeForm_idealForm fun e : v k = 0 =>
    hv.ne_zero k (by simp [e, nullForm])

end FurtherProofs.HaydenSundberg

end
