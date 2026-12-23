/-
The angle around the great circle of the 3-sphere.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The linking angle of the great circle

Off the great circle `w = 0` of the 3-sphere of `ℂ²` the direction `w / ‖w‖` is a map to the unit
circle.  It gives the class of the complement that counts linking numbers with the great circle:
on the standard meridian `z ↦ tube k (0, 2 z)` it is the identity.

## Main definitions

* `Knot.SphereTube.linkingAngle`: the angle, on all of the sphere.
* `Knot.SphereTube.linkingAngleMap`: the same as a continuous map of the complement.
* `Knot.SphereTube.linkingClass`: the homomorphism of the fundamental group of the complement to
  `ℤ` that it induces.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot.SphereTube

/-- The second complex coordinate of a point of the 3-sphere. -/
def secondCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ :=
  ⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩

/-- The argument of the second complex coordinate, as a point of the circle. -/
def linkingAngle (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Circle :=
  Circle.exp (Complex.arg (secondCoord x))

/-- On the circle of radius `2` of the normal disc the second coordinate is a positive multiple
of the coordinate of the disc. -/
theorem exists_secondCoord_tube (k : ℤ) (z : Circle) : ∃ r : ℝ, 0 < r ∧
    secondCoord (tube k 0 (0, 2 * (z : ℂ))) = (r : ℂ) * z := by
  refine ⟨2 * (rho (0, 2 * (z : ℂ)))⁻¹, mul_pos two_pos (inv_pos.2 (rho_pos _)), ?_⟩
  apply Complex.ext <;> simp [secondCoord, tube, tubeMap, tubeFun, twist] <;> ring

/-- The circle of radius `2` of the normal disc lies off the great circle. -/
theorem tube_mem_complement (k : ℤ) (z : Circle) :
    tube k 0 (0, 2 * (z : ℂ)) ∈ (greatCircle).complement := by
  obtain ⟨r, hr, hb⟩ := exists_secondCoord_tube k z
  refine (Manifold3.UnknotSurgery.mem_complement_greatCircle _).2 fun h => ?_
  exact mul_ne_zero (by simpa using hr.ne') (Circle.coe_ne_zero z) (hb.symm.trans h)

/-- On the circle of radius `2` of the normal disc the angle is the coordinate. -/
theorem linkingAngle_tube (k : ℤ) (z : Circle) :
    linkingAngle (tube k 0 (0, 2 * (z : ℂ))) = z := by
  obtain ⟨r, hr, hb⟩ := exists_secondCoord_tube k z
  refine Subtype.ext ?_
  show Complex.exp (Complex.arg _ * Complex.I) = z
  rw [hb, Complex.arg_real_mul _ hr]
  have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at this

/-- The second coordinate does not vanish off the great circle. -/
theorem secondCoord_ne_zero (x : (greatCircle).complement) : secondCoord x.1 ≠ 0 :=
  (Manifold3.UnknotSurgery.mem_complement_greatCircle x.1).1 x.2

/-- The angle around the great circle, as a continuous map of the complement. -/
def linkingAngleMap : C((greatCircle).complement, Circle) where
  toFun x := ⟨secondCoord x.1 / (‖secondCoord x.1‖ : ℂ), by
    rw [Submonoid.unitSphere]; simp [secondCoord_ne_zero x]⟩
  continuous_toFun := by
    have hp : Continuous fun x : (greatCircle).complement =>
        ((x.1 : EuclideanSpace ℝ (Fin 4)) 2, (x.1 : EuclideanSpace ℝ (Fin 4)) 3) := by fun_prop
    have hb : Continuous fun x : (greatCircle).complement => secondCoord x.1 :=
      Complex.equivRealProdCLM.symm.continuous.comp hp
    exact (hb.div₀ (Complex.continuous_ofReal.comp hb.norm) fun x => by
      simpa using secondCoord_ne_zero x).subtype_mk fun x => by
        rw [Submonoid.unitSphere]; simp [secondCoord_ne_zero x]

/-- Off the great circle the continuous map is the angle. -/
theorem linkingAngleMap_apply (x : (greatCircle).complement) :
    linkingAngleMap x = linkingAngle x.1 := by
  refine Subtype.ext ?_
  show secondCoord x.1 / (‖secondCoord x.1‖ : ℂ) =
    Complex.exp (Complex.arg (secondCoord x.1) * Complex.I)
  rw [div_eq_iff (by simpa using secondCoord_ne_zero x), mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

/-- The class of the complement of the great circle that counts linking with it. -/
def linkingClass (x : (greatCircle).complement) :
    FundamentalGroup (greatCircle).complement x →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (linkingAngleMap x)).toMonoidHom.comp
    (FundamentalGroup.map linkingAngleMap x)

/-- The linking class takes the value `1` on a loop that lies over the standard meridian. -/
theorem linkingClass_eq_ofAdd_one (k : ℤ) {x : (greatCircle).complement}
    {η : C(Circle, (greatCircle).complement)} (hη : ∀ z, (η z).1 = tube k 0 (0, 2 * (z : ℂ)))
    {v : FundamentalGroup (greatCircle).complement x}
    (hv : FundamentalGroup.RepresentsLoop v η) :
    linkingClass x v = Multiplicative.ofAdd 1 := by
  have hid : linkingAngleMap.comp η = ContinuousMap.id Circle := ContinuousMap.ext fun z => by
    rw [ContinuousMap.comp_apply, linkingAngleMap_apply, hη, linkingAngle_tube]
    rfl
  have h := (Circle.representsLoop_iff (linkingAngleMap.comp η) _).1 (hv.map linkingAngleMap)
  rwa [hid, Circle.degree_id] at h

end Knot.SphereTube

end
