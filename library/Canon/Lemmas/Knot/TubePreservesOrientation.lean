/-
Criteria for a tube of a link to preserve orientation.
-/
import Canon.Lemmas.Knot.TubeOrientation
import Canon.Lemmas.Knot.TubePreserves
import Canon.Manifold3.OrientedSurgery

/-!
# Criteria for a tube to preserve orientation

A tube of a link in an oriented 3-manifold preserves orientation as soon as each of its
parametrizations does so at one point.  In the 3-sphere, oriented as the boundary of the unit ball
of `ℝ⁴`, this is decided by the sign of a determinant: the point of the tube followed by the
derivatives of the parametrization in the directions `(1, 0)`, `(0, 1)` and `(0, i)`.

## Main results

* `Knot.Tube.preservesOrientation_iff_forall_exists`: one point for each component is enough.
* `Knot.Tube.preservesOrientation_sphere_iff`: the determinant criterion in the 3-sphere.
* `Knot.Tube.preservesOrientation_sphere_iff_forall_exists`: the determinant criterion at one
  point for each component.
-/

open scoped Manifold ContDiff
open Module Metric

noncomputable section

namespace Knot

namespace Tube

section General

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Link (𝓡 3) Y n}

/-- A tube preserves orientation as soon as each of its parametrizations preserves orientation at
one point: the solid torus `ℝ × ℂ` is connected and the differential is invertible everywhere. -/
theorem preservesOrientation_iff_forall_exists [IsManifold (𝓡 3) ∞ Y] (T : Tube L)
    (oY : Manifold.Orientation (𝓡 3) Y) :
    T.PreservesOrientation oY ↔
      ∀ i, ∃ x, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt oY (T i) x := by
  constructor
  · intro h i
    exact ⟨0, h i 0⟩
  · intro h i
    obtain ⟨x₀, hx₀⟩ := h i
    exact T.preserves_of_preservesAt i hx₀

end General

section Sphere

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A tube of a link in the 3-sphere preserves orientation exactly when at every point the four
vectors of `ℝ⁴` formed by the point of the tube and the derivatives of the parametrization in the
directions `(1, 0)`, `(0, 1)` and `(0, i)` have positive determinant. -/
theorem preservesOrientation_sphere_iff (T : Tube L) :
    T.PreservesOrientation (Manifold.sphereOrientation 3) ↔
      ∀ (i : Fin n) (x : ℝ × ℂ),
        0 < (Matrix.of fun (a : Fin 4) (b : Fin 4) =>
          (![(T i x : EuclideanSpace ℝ (Fin 4)),
            fderiv ℝ (fun y => (T i y : EuclideanSpace ℝ (Fin 4))) x (1, 0),
            fderiv ℝ (fun y => (T i y : EuclideanSpace ℝ (Fin 4))) x (0, 1),
            fderiv ℝ (fun y => (T i y : EuclideanSpace ℝ (Fin 4))) x (0, Complex.I)] a) b).det := by
  refine forall_congr' fun i => forall_congr' fun x => ?_
  exact Manifold.preservesAt_stdOrientationRealComplex_sphereOrientation_iff
    (((T.contMDiff_self i) x).mdifferentiableAt (by simp))

/-- A tube of a link in the 3-sphere preserves orientation as soon as, for each component, the
determinant of the point of the tube and the three derivatives of the parametrization is positive
at one point. -/
theorem preservesOrientation_sphere_iff_forall_exists (T : Tube L) :
    T.PreservesOrientation (Manifold.sphereOrientation 3) ↔
      ∀ i : Fin n, ∃ x : ℝ × ℂ,
        0 < (Matrix.of fun (a : Fin 4) (b : Fin 4) =>
          (![(T i x : EuclideanSpace ℝ (Fin 4)),
            fderiv ℝ (fun y => (T i y : EuclideanSpace ℝ (Fin 4))) x (1, 0),
            fderiv ℝ (fun y => (T i y : EuclideanSpace ℝ (Fin 4))) x (0, 1),
            fderiv ℝ (fun y => (T i y : EuclideanSpace ℝ (Fin 4))) x (0, Complex.I)] a) b).det := by
  rw [preservesOrientation_iff_forall_exists]
  refine forall_congr' fun i => exists_congr fun x => ?_
  exact Manifold.preservesAt_stdOrientationRealComplex_sphereOrientation_iff
    (((T.contMDiff_self i) x).mdifferentiableAt (by simp))

end Sphere

end Tube

end Knot
