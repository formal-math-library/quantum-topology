/-
The unknot is doubly primitive.
-/
import Canon.Lemmas.Knot.DoublyPrimitiveMap
import Canon.Lemmas.Knot.DoublyPrimitiveTorusKnot
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# The unknot is doubly primitive

The circle of the surface of genus two of the great circle with one tunnel is carried onto the
great circle by an isometry of `ℝ⁴`, so the great circle, which is the unknot of the 3-sphere, is
doubly primitive.

## Main results

* `Knot.isDoublyPrimitive_greatCircle`, `Knot.isDoublyPrimitive_unknot`.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.TunnelOne

/-- The isometry of `ℝ⁴` that carries the circle to the great circle. -/
def circleFlatten : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ({ toFun := fun y => !₂[side * (y 2 - y 1), side * (y 0 + y 3), side * (y 2 + y 1),
        side * (y 0 - y 3)]
     map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun c y => by ext i; fin_cases i <;> simp <;> ring } :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).isometryOfInner (fun x y => by
      simp [PiLp.inner_apply, Fin.sum_univ_four]
      linear_combination (2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3)) * side_spec.1)
    |>.toLinearIsometryEquiv rfl

/-- `circleFlatten` in coordinates. -/
theorem circleFlatten_apply (y : EuclideanSpace ℝ (Fin 4)) :
    circleFlatten y = !₂[side * (y 2 - y 1), side * (y 0 + y 3), side * (y 2 + y 1),
      side * (y 0 - y 3)] :=
  rfl

end Manifold3.TunnelOne

namespace Knot

open Manifold3 TunnelOne SphereTube

/-- The great circle is doubly primitive.

Route: it is the image of the circle on the surface of genus two under an isometry of the sphere
(`Knot.IsDoublyPrimitive.mapDiffeo`). -/
theorem isDoublyPrimitive_greatCircle : IsDoublyPrimitive SphereTube.greatCircle := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv circleFlatten
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 3) circleFlatten).of_le le_top
      contMDiff_invFun :=
        (Manifold.contMDiff_sphereEquiv (n := 3) circleFlatten.symm).of_le le_top }
  have hc : IsDoublyPrimitive circleKnot :=
    ⟨sideOne, sideTwo, circleKnot, isSmoothHeegaardSplitting_sides,
      Link.UnorientedEquivalent.refl _,
      ⟨fun t => (circleKnot_mem t).1, isPrimitiveElement_circleLoop_one⟩,
      ⟨fun t => (circleKnot_mem t).2, isPrimitiveElement_circleLoop_two⟩⟩
  have e : circleKnot.mapDiffeo Φ = SphereTube.greatCircle := Link.ext fun i t => Subtype.ext <| by
    obtain rfl := Subsingleton.elim i 0
    change circleFlatten (circleKnot 0 t).1 = _
    rw [circleFlatten_apply, circleKnot_apply, coe_greatCircle]
    ext j
    have h2 := side_spec.1
    fin_cases j <;> simp [circleFnVec] <;> ring_nf <;> simp only [h2] <;> ring
  exact e ▸ hc.mapDiffeo Φ

/-- The unknot of the 3-sphere is doubly primitive. -/
theorem isDoublyPrimitive_unknot : IsDoublyPrimitive unknot.toSphere :=
  SphereTube.greatCircle_eq_unknot_toSphere ▸ isDoublyPrimitive_greatCircle

end Knot

end
