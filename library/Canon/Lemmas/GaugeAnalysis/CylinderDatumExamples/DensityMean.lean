/-
The density and the invariance of the data of cylinder functions.
-/
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples

/-!
# The density and the invariance of cylinder data

The density is that of a probability measure, so a cylinder function is bounded by the values it
averages.  The function is invariant under conjugation of the rotations too, so no entry of a
rotation is the function of a cylinder datum.

## Main results

* `GaugeAnalysis.CylinderExamples.setIntegral_density_mem_Icc`: every set has mass in `[0, 1]`.
* `GaugeAnalysis.CylinderExamples.abs_eval_le`: the bound by the values.
* `GaugeAnalysis.CylinderExamples.h_ne_entry`: the non-example.
-/

noncomputable section

namespace GaugeAnalysis.CylinderExamples

open scoped Manifold ContDiff Quaternion
open Set Filter MeasureTheory
open InstantonWeb InstantonWeb.FlatModel

section General

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}

/-- The density is integrable, having an integral that is not zero. -/
theorem integrable_density (D : CylinderDatum A U w) : Integrable D.μ :=
  of_not_not fun h => one_ne_zero (D.integral_μ.symm.trans (integral_undef h))

/-- Every set of the plane has mass between `0` and `1` for the density. -/
theorem setIntegral_density_mem_Icc (D : CylinderDatum A U w) (s : Set Disc) :
    ∫ y in s, D.μ y ∈ Icc 0 1 :=
  ⟨integral_nonneg D.nonneg_μ, (setIntegral_le_integral (integrable_density D)
    (Eventually.of_forall D.nonneg_μ)).trans D.integral_μ.le⟩

/-- A cylinder function is bounded by the values over the disc that it averages. -/
theorem abs_eval_le (D : CylinderDatum A U w) {P : BifoldBundle A}
    (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A) (v : ℝ)
    (h : ∀ y, ‖y‖ ≤ 1 → |D.value L B y| ≤ v) : |D.eval L B| ≤ v := by
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  have hle : ∀ y, ‖D.value L B y * D.μ y‖ ≤ v * D.μ y := fun y => by
    by_cases hy : ‖y‖ ≤ 1
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.nonneg_μ y)]
      exact mul_le_mul_of_nonneg_right (h y hy) (D.nonneg_μ y)
    · rw [hμ y (hr.le.trans (not_le.1 hy).le), mul_zero, mul_zero, norm_zero]
  refine (norm_integral_le_of_norm_le ((integrable_density D).const_mul v)
    (Eventually.of_forall hle)).trans_eq ?_
  rw [integral_const_mul, D.integral_μ, mul_one]

end General

/-- An entry of a rotation, which conjugation changes, is no function of a cylinder datum. -/
theorem h_ne_entry {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w) (k : Fin D.l) :
    D.h ≠ fun p => p.2 k (EuclideanSpace.single 1 1) 0 := by
  intro e
  have := D.invariant_h _ _ liftsRotation_unitJ (fun _ => 1)
    (fun _ => ofMatrix (Matrix.single 0 1 1))
  rw [e] at this
  simp only [ofMatrix, ← map_star, ← map_mul] at this
  rw [← ofMatrix, ← ofMatrix] at this
  simp [ofMatrix_apply, Matrix.diagonal_apply, Matrix.single_apply, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose] at this
  linarith

end GaugeAnalysis.CylinderExamples

end
