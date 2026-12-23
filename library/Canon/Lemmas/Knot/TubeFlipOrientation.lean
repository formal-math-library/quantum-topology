/-
The tube of the reversed link preserves orientation.
-/
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Manifold3.OrientedSurgery

/-!
# The orientation of the reversed tube

The half turn `(t, w) ↦ (-t, conj w)` has determinant one, so `Knot.Tube.rev` of an orientation
preserving tube preserves orientation.

## Main results

* `Knot.Tube.PreservesOrientation.rev`
-/

open scoped Manifold ContDiff

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The half turn keeps the standard orientation of `ℝ × ℂ`. -/
theorem preservesAt_halfTurn (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      halfTurn p := by
  refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ p _ _).2 (Or.inl ⟨?_, rfl⟩)
  rw [halfTurn.fderiv, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]

/-- The tube of the reversed link preserves the orientation that the tube preserves. -/
theorem PreservesOrientation.rev {T : Tube L} {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) : T.rev.PreservesOrientation o := fun i p =>
  (hT i (halfTurn p)).comp (preservesAt_halfTurn p)
    ((T.contMDiff_self i _).mdifferentiableAt (by simp))
    halfTurn.differentiableAt.mdifferentiableAt

end Knot.Tube
