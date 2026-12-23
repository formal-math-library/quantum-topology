/-
The open book of the great circle, read on the unknot of the three-sphere.
-/
import Canon.Lemmas.Knot.OpenBook
import Canon.Knot.Standard
import Canon.Knot.Sphere
import Canon.Knot.SphereUnknot
import Canon.Lemmas.Surface.DiscType

/-!
# The unknot of the three-sphere and its open book

The unknot of `ℝ³`, carried to the three-sphere by the inverse stereographic projection, is the
great circle `t ↦ (cos t, sin t, 0, 0)`, the axis of the open book of
`Canon/Lemmas/Knot/OpenBook.lean`.  This file contains lemmas only:

* `Knot.OpenBook.unknot_toSphere_apply`, `Knot.OpenBook.carrier_unknot_toSphere`: the unknot of
  the three-sphere in coordinates, and its image is the axis;
* `Knot.OpenBook.axis_eq_sphereUnknot`, `Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot`:
  the axis is the unknot of the three-sphere as a subset, so the parametrized unknot and the
  subset unknot agree;
* `Knot.OpenBook.isOfType_page`: every page is a surface of genus zero with one boundary circle.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.OpenBook

/-- The unknot of the three-sphere is the great circle `t ↦ (cos t, sin t, 0, 0)`. -/
theorem unknot_toSphere_apply (i : Fin 1) (t : ℝ) :
    (Knot.unknot.toSphere i t : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos t, Real.sin t, 0, 0] := by
  have h1 : ‖unknotCurve t‖ = 1 := by
    have h2 : ‖unknotCurve t‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_three]
      simp [unknotCurve]
    nlinarith [norm_nonneg (unknotCurve t)]
  change (stereoInv (unknotCurve t) : EuclideanSpace ℝ (Fin 4)) = _
  rw [stereoInv_of_norm_eq_one h1]
  simp [unknotCurve]

/-- The image of the unknot of the three-sphere is the axis of the open book. -/
theorem carrier_unknot_toSphere : Knot.unknot.toSphere.carrier = axis := by
  ext x
  rw [mem_axis_iff_exists]
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨t, unknot_toSphere_apply i t⟩
  · rintro ⟨t, ht⟩
    exact ⟨0, t, Subtype.ext ((unknot_toSphere_apply 0 t).trans ht.symm)⟩

/-- The axis of the open book is the unknot of the three-sphere, as a subset. -/
theorem axis_eq_sphereUnknot : axis = Knot.sphereUnknot := by
  ext x
  exact mem_axis_iff

/-- The image of the parametrized unknot of the three-sphere is the unknot of the three-sphere as
a subset. -/
theorem carrier_unknot_toSphere_eq_sphereUnknot :
    Knot.unknot.toSphere.carrier = Knot.sphereUnknot := by
  rw [carrier_unknot_toSphere, axis_eq_sphereUnknot]

/-- Every page of the open book is a surface of genus zero with one boundary circle and no
punctures: a closed disc. -/
theorem isOfType_page (θ : Circle) : Surface.IsOfType ↥(page θ) 0 1 0 :=
  Surface.isOfType_closedBall_complex.of_homeomorph (pageHomeomorph θ).symm

end Knot.OpenBook
