/-
A reflection of the 3-sphere exchanges the two trefoil knots.
-/
import Canon.Knot.Sphere
import Canon.Knot.Standard

/-!
# A reflection exchanging the two trefoils

The left-handed and the right-handed trefoil are mirror images of each other, so a reflection of
the ambient space maps one onto the other.  This file writes the reflection down, in Euclidean
3-space and in the 3-sphere.

## Main results

* `Knot.sphereReflect`: the reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the 3-sphere, as a
  homeomorphism.
* `Knot.sphereReflect_stereoInv`: under the inverse stereographic projection it corresponds to the
  reflection `Knot.mirrorMap` of `ℝ³`.
* `Knot.mirrorMap_image_carrier_leftTrefoil`: the reflection of `ℝ³` maps the left-handed trefoil
  onto the right-handed one.
* `Knot.sphereReflect_image_carrier_toSphere_leftTrefoil`: the reflection of the 3-sphere maps the
  left-handed trefoil onto the right-handed one.
-/

open Metric
open scoped Manifold

noncomputable section

namespace Knot

/-- The reflection of `ℝ⁴` in the hyperplane `x₂ = 0`, as a linear isometry. -/
def reflectFour : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 4 => if i = 2 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- The reflection of `ℝ⁴` in the hyperplane `x₂ = 0` changes the sign of the coordinate `x₂` and
keeps the others. -/
theorem reflectFour_apply (y : EuclideanSpace ℝ (Fin 4)) :
    reflectFour y = !₂[y 0, y 1, -y 2, y 3] := by
  ext i
  fin_cases i <;> simp [reflectFour]

/-- The reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the 3-sphere, a homeomorphism of the
sphere onto itself. -/
def sphereReflect :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  reflectFour.toHomeomorph.subtype (fun y => by simp)

/-- The reflection of the 3-sphere in coordinates. -/
theorem sphereReflect_coe (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereReflect y : EuclideanSpace ℝ (Fin 4)) = !₂[y.1 0, y.1 1, -y.1 2, y.1 3] :=
  reflectFour_apply y.1

/-- The reflection of the 3-sphere is an involution. -/
theorem sphereReflect_sphereReflect (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereReflect (sphereReflect y) = y := by
  apply Subtype.ext
  rw [sphereReflect_coe, sphereReflect_coe]
  ext i
  fin_cases i <;> simp

/-- The inverse stereographic projection turns the reflection `(x, y, z) ↦ (x, y, -z)` of `ℝ³`
into the reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the 3-sphere. -/
theorem sphereReflect_stereoInv (p : EuclideanSpace ℝ (Fin 3)) :
    sphereReflect (stereoInv p) = stereoInv (mirrorMap p) := by
  have hn : ‖mirrorMap p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_eq_sum_three, norm_sq_eq_sum_three, mirrorMap_apply]
    simp
  apply Subtype.ext
  rw [sphereReflect_coe, stereoInv_apply, stereoInv_apply, hn, mirrorMap_apply]
  ext i
  fin_cases i <;> simp [neg_div]

/-- The reflection of `ℝ³` in the plane `z = 0` maps the image of the left-handed trefoil onto the
image of the right-handed trefoil. -/
theorem mirrorMap_image_carrier_leftTrefoil :
    mirrorMap.toHomeomorph '' leftTrefoil.carrier = rightTrefoil.carrier := by
  simp only [rightTrefoil, Link.mirror, Link.carrier_map]
  rfl

/-- The reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the 3-sphere maps the image of the
left-handed trefoil onto the image of the right-handed trefoil. -/
theorem sphereReflect_image_carrier_toSphere_leftTrefoil :
    sphereReflect '' leftTrefoil.toSphere.carrier = rightTrefoil.toSphere.carrier := by
  simp only [Link.toSphere, rightTrefoil, Link.mirror, Link.carrier_map, Set.image_image]
  exact Set.image_congr fun p _ => sphereReflect_stereoInv p

end Knot
