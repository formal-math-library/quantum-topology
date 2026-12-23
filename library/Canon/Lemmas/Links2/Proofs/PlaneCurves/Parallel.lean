/-
Double points and parallels of closed plane curves, in the proofs and in the library.
-/
import Canon.Lemmas.Diagram.Parallel
import Canon.Published2.PlaneCurve.DoublePair
import Canon.Published2.PlaneCurve.Parallel

/-!
# Double points and parallels of plane curves

The proofs about framed knots use the two parameters of a double point of a curve with period `2π`;
they are the official ones. They move each point of a curve along its left normal by `s` times its
speed, whereas the official parallel moves it by `s`. Hence the two parallels agree at regular
points exactly for unit speed, and each is the other one with a changed distance.

## Main statements

* `Published2.Links.PlaneCurves.isDoublePair_iff`: the double points.
* `Published2.Links.PlaneCurves.parallel_eq`, `Published2.Links.PlaneCurves.parallel_eq_iff`: the
  parallels.
-/

open Module

noncomputable section

namespace Published2.Links.PlaneCurves

variable (γ : ℝ → EuclideanSpace ℝ (Fin 2))

/-- For curves of period `2π` the pairs of parameters of the double points are those of the
proofs. -/
theorem isDoublePair_iff (a b : ℝ) :
    PlaneCurve.IsDoublePair (2 * Real.pi) γ a b ↔ Diagram.IsDoubleParam γ a b := by
  rw [PlaneCurve.IsDoublePair, Diagram.IsDoubleParam, and_comm, ne_eq,
    ← sub_eq_zero (a := (a : AddCircle (2 * Real.pi))), ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, eq_comm]

/-- The plane has dimension two. -/
theorem finrank_plane : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] finrank_plane

/-- The quarter turn of the proofs is the one to the left, in the standard orientation of the
plane. -/
theorem rightAngleRotation_eq_quarter (v : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation v =
      Diagram.quarter v := by
  refine ext_inner_right ℝ fun y => ?_
  rw [Orientation.inner_rightAngleRotation_left, Orientation.areaForm_to_volumeForm,
    Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, Diagram.quarter, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The parallel of the proofs at the level `s` is the official parallel at the distance `s` times
the speed. -/
theorem parallel_eq (s t : ℝ) :
    Diagram.parallel γ s t = PlaneCurve.parallel
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation γ (s * ‖deriv γ t‖) t := by
  rw [Diagram.parallel, PlaneCurve.parallel, ← rightAngleRotation_eq_quarter]
  by_cases h : deriv γ t = 0
  · simp [h]
  · rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h)]

/-- The two parallels have the same point at a parameter exactly when the level is `0`, the curve is
not regular there or has unit speed. -/
theorem parallel_eq_iff (s t : ℝ) :
    Diagram.parallel γ s t = PlaneCurve.parallel
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation γ s t ↔
      s = 0 ∨ deriv γ t = 0 ∨ ‖deriv γ t‖ = 1 := by
  rw [Diagram.parallel, PlaneCurve.parallel, ← rightAngleRotation_eq_quarter, add_right_inj,
    ← sub_eq_zero, ← sub_smul, smul_eq_zero, LinearIsometryEquiv.map_eq_zero_iff]
  by_cases h : deriv γ t = 0
  · simp [h]
  · have := norm_ne_zero_iff.2 h
    rw [or_iff_left h, or_iff_right h, sub_eq_zero, eq_div_iff this]
    exact mul_right_eq_self₀.trans or_comm

end Published2.Links.PlaneCurves
