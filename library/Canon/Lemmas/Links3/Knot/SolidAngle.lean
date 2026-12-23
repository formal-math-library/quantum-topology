/-
The solid angle of a closed curve computed by cones and by monopole potentials.
-/
import Canon.Published3.Knot.SolidAngle
import Canon.Lemmas.Links3.Knot.ConeSolidAngle

/-!
# Cones over a closed curve and monopole potentials

The solid angle under which the cone with apex `p` over a closed curve `K` is seen from `x` is the
integral along `K` of the monopole potential of the direction from `x` to `p`, divided by `4π`
(`Published3.SolidAngle.cone_eq_monopole`).  So the solid angle `Published3.solidAngle` of a
continuously differentiable closed curve does not depend on the cone
(`Published3.SolidAngle.solidAngle_eq_cone`), and it is the solid angle modulo `4π` of the library,
`Knot.solidAngleAt`, divided by `4π` (`Published3.SolidAngle.solidAngle_eq`).
-/

open MeasureTheory Set GaussLinking Knot

namespace Published3.SolidAngle

/-- The solid angle of a cone over a closed curve is the integral along the curve of the monopole
potential of the direction of the apex. -/
theorem cone_eq_monopole {K : ℝ → EuclideanSpace ℝ (Fin 3)} {p x : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ t, x ∉ segment ℝ p (K t)) :
    coneSolidAngle K p x = (4 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
      monopole (‖p - x‖⁻¹ • coords3 (p - x)) (coords3 (K t - x)) (coords3 (deriv K t)) :=
  integral_cone_eq_monopole h

/-- The solid angle of a cone that misses the point, modulo `1`, is the solid angle modulo `4π` of
the library divided by `4π`. -/
theorem coe_cone_eq {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) {p x : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ t, x ∉ segment ℝ p (K t)) : (coneSolidAngle K p x : UnitAddCircle) =
      AddCircle.equivAddCircle (4 * Real.pi) 1 (by positivity) one_ne_zero (solidAngleAt K x) :=
  coe_integral_cone_eq hK hp h

/-- The solid angle of a closed continuously differentiable curve is the solid angle modulo `4π` of
the library divided by `4π`. -/
theorem solidAngle_eq {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) (x : EuclideanSpace ℝ (Fin 3)) : solidAngle K x =
      AddCircle.equivAddCircle (4 * Real.pi) 1 (by positivity) one_ne_zero (solidAngleAt K x) := by
  unfold solidAngle
  split_ifs with h
  · exact coe_cone_eq hK hp h.choose_spec
  · rw [solidAngleAt, GaussLinking.solidAngle, dif_neg (mt exists_apex_iff.2 h), map_zero]

/-- The solid angle of a closed curve, computed with any cone that misses the point. -/
theorem solidAngle_eq_cone {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) {p x : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ t, x ∉ segment ℝ p (K t)) :
    solidAngle K x = (coneSolidAngle K p x : UnitAddCircle) := by
  rw [solidAngle_eq hK hp, coe_cone_eq hK hp h]

end Published3.SolidAngle
