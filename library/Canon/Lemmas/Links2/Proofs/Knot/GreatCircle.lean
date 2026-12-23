import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.EquatorialSurfaces
import Canon.Lemmas.Knot.OpenBookUnknot

/-!
# The great circle of the 3-sphere

`SeifertSurface.Hemisphere.knot` is the map `z ↦ (re z, im z, 0, 0)` of the unit circle to the
3-sphere.  The official standard unknot `Knot.sphereUnknot` of the 3-sphere is a set of points, and
the official standard unknot `Knot.unknot` of space is a curve of period `2π`.
-/

open Set Metric

namespace Published2.Links.GreatCircle

/-- The map `SeifertSurface.Hemisphere.knot` runs round the great circle as the official standard
unknot of space does, seen in the 3-sphere. -/
theorem hemisphereKnot_exp (t : ℝ) :
    SeifertSurface.Hemisphere.knot (Circle.exp t) = Knot.unknot.toSphere 0 t := by
  refine Subtype.ext ?_
  rw [SeifertSurface.Hemisphere.knot_apply, Knot.OpenBook.unknot_toSphere_apply, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The points of `SeifertSurface.Hemisphere.knot` are those of the official standard unknot of the
3-sphere. -/
theorem range_hemisphereKnot : range SeifertSurface.Hemisphere.knot = Knot.sphereUnknot := by
  rw [← Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot, Knot.Link.carrier_eq_range,
    ← Circle.exp_surjective.range_comp]
  exact congrArg range (funext hemisphereKnot_exp)

/-- **Great circles agree**: the map `SeifertSurface.Hemisphere.knot` is a homeomorphism of the unit
circle onto the official standard unknot of the 3-sphere. -/
theorem exists_homeomorph_sphereUnknot : ∃ e : Circle ≃ₜ Knot.sphereUnknot,
    ∀ z, (e z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = SeifertSurface.Hemisphere.knot z :=
  ⟨SeifertSurface.Hemisphere.isSmoothEmbedding_knot.isEmbedding.toHomeomorph.trans
    (.setCongr range_hemisphereKnot), fun _ => rfl⟩

end Published2.Links.GreatCircle
