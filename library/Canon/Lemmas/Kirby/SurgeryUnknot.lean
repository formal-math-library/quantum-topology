/-
Surgery on the great circle of the 3-sphere: framing `±1` gives the 3-sphere, framing `0` gives
`S¹ × S²`.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Lemmas.Knot.SphereLinkingNumber

/-!
# Surgery on an unknot with framing `±1` or `0`

The great circle of the 3-sphere, framed by `1` or by `-1`, is a surgery presentation of the
3-sphere with its standard orientation, in the sense of `Kirby.IsSurgery`: the tube is the
correspondingly twisted tube of the circle, and the complement of its solid torus is put back by
a full twist about the circle, left-handed for the framing `1` and right-handed for the framing
`-1` (`Kirby.Trace.exists_homeomorph_sphere_boundary_tube`).

Framed by `0`, the great circle is a surgery presentation of `S¹ × S²`, with any orientation:
the tube is the untwisted tube of the circle
(`Kirby.Trace.exists_homeomorph_circle_prod_sphere_boundary_tube`).

The great circle is the image `(Knot.unlink 1).toSphere` of the round circle of `ℝ³`
(`Kirby.greatCircle_eq_unlink_one_toSphere`), and the three statements are repeated for it.
-/

open scoped Manifold
open Metric

namespace Kirby

open Knot.SphereTube

/-- Surgery on the great circle of the 3-sphere with framing `ε = ±1` gives the 3-sphere with
its standard orientation. -/
theorem isSurgery_greatCircle {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsSurgery
      (⟨greatCircle, fun _ => ε⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  ⟨inferInstance, tube ε, fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact sphereLinkingNumber_corePair_tube ε,
    Trace.exists_homeomorph_sphere_boundary_tube hε⟩

/-- Surgery on the great circle of the 3-sphere with framing `1` gives the 3-sphere. -/
theorem isSurgery_greatCircle_one :
    IsSurgery
      (⟨greatCircle, fun _ => 1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  isSurgery_greatCircle (Or.inl rfl)

/-- Surgery on the great circle of the 3-sphere with framing `-1` gives the 3-sphere. -/
theorem isSurgery_greatCircle_neg_one :
    IsSurgery
      (⟨greatCircle, fun _ => -1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  isSurgery_greatCircle (Or.inr rfl)

/-- Surgery on the great circle of the 3-sphere with framing `0` gives `S¹ × S²`, with any
orientation. -/
theorem isSurgery_greatCircle_zero
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsSurgery
      (⟨greatCircle, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o :=
  ⟨inferInstance, tube 0, fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact sphereLinkingNumber_corePair_tube 0,
    Trace.exists_homeomorph_circle_prod_sphere_boundary_tube o⟩

/-- The great circle of the 3-sphere is the trivial link with one component of `ℝ³`, carried to
the 3-sphere by the inverse stereographic projection, with the same parametrization. -/
theorem greatCircle_eq_unlink_one_toSphere : greatCircle = (Knot.unlink 1).toSphere := by
  rw [Surgery.Unknot.greatCircle_eq_unknot_toSphere]
  congr 1
  refine Knot.Link.ext fun i t => ?_
  rw [Fin.fin_one_eq_zero i]
  exact (congrFun Knot.unlinkCurve_zero t).symm

/-- Surgery on the standard unknot of the 3-sphere, the image of the round circle of `ℝ³`, with
framing `ε = ±1` gives the 3-sphere with its standard orientation. -/
theorem isSurgery_unlink_one_toSphere {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsSurgery
      (⟨(Knot.unlink 1).toSphere, fun _ => ε⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) := by
  rw [← greatCircle_eq_unlink_one_toSphere]
  exact isSurgery_greatCircle hε

/-- Surgery on the standard unknot of the 3-sphere, the image of the round circle of `ℝ³`, with
framing `0` gives `S¹ × S²`, with any orientation. -/
theorem isSurgery_unlink_one_toSphere_zero
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsSurgery
      (⟨(Knot.unlink 1).toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o := by
  rw [← greatCircle_eq_unlink_one_toSphere]
  exact isSurgery_greatCircle_zero o

end Kirby
