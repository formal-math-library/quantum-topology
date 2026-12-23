/-
The complement of a great circle in the 3-sphere.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Links3.Manifold3.PuncturedTube
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Orientation.Sphere
import Canon.Published3.Manifold3.TorusEnds

/-!
# The complement of a great circle

The complement of a great circle in the 3-sphere is an open solid torus, a manifold with one torus
end.

## Main definition

* `Published3.greatCircleComplement`: this manifold with its end.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3

/-- The coordinates on the solid torus around the great circle, less this circle. -/
def greatCirclePuncture (p : (Circle × Circle) × ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.SphereTube.tube 0 0 (Complex.arg (p.1.1 : ℂ), Real.exp (-p.2) • (p.1.2 : ℂ))

theorem greatCirclePuncture_exp (i : Fin 1) (a : ℝ) (z : Circle) (t : ℝ) :
    greatCirclePuncture ((Circle.exp a, z), t) =
      Knot.SphereTube.tube 0 i (a, Real.exp (-t) • (z : ℂ)) := by
  rw [Subsingleton.elim i 0]
  exact (Knot.SphereTube.tube 0).apply_arg_exp 0 a _

/-- The complement of a great circle in the 3-sphere, as a manifold with one torus end. -/
def greatCircleComplement : TorusEndedManifold.{0} Unit where
  carrier := Knot.SphereTube.greatCircle.complement
  secondCountableTopology :=
    inferInstanceAs (SecondCountableTopology ↥Knot.SphereTube.greatCircle.complement.carrier)
  orientation := (Manifold.sphereOrientation 3).restrictOpens Knot.SphereTube.greatCircle.complement
  finite_ends := inferInstance
  torusEnd _ p := ⟨greatCirclePuncture p,
    Knot.Tube.puncture_mem (greatCirclePuncture_exp 0) p⟩
  injective_torusEnd _ _ _ _ h := ⟨rfl, (Knot.Tube.puncture_injective (greatCirclePuncture_exp 0)
    (greatCirclePuncture_exp 0) (congrArg Subtype.val h)).2⟩
  isLocalDiffeomorph_torusEnd _ p := Manifold.isLocalDiffeomorphAt_of_comp_left
    Subtype.val_injective (Manifold.isLocalDiffeomorph_subtype_val _ _)
    (Knot.Tube.isLocalDiffeomorph_puncture (greatCirclePuncture_exp 0) p)
  isClosed_image_torusEnd _ := by
    rw [← preimage_image_eq (_ '' _) Subtype.val_injective, ← image_comp]
    exact Knot.Tube.isClosed_preimage_image_puncture (greatCirclePuncture_exp 0)
  isCompact_compl := by
    convert Knot.Tube.isCompact_preimage_diff_puncture (P := fun _ => greatCirclePuncture)
      greatCirclePuncture_exp isCompact_univ using 1
    ext y
    simp [Subtype.ext_iff]

end Published3
