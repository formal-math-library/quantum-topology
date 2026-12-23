import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# A form on the Lie algebra of the quaternions

## Main definitions

* `Goldman.planarForm`: `x₁ y₁ + x₂ y₂` in the coordinates of `i` and `j`.
-/

open scoped Manifold Quaternion

noncomputable section

namespace Goldman

/-- The form `x₁ y₁ + x₂ y₂` in the coordinates of `i` and `j`. -/
def planarFormQuaternion : LinearMap.BilinForm ℝ ℍ[ℝ] :=
  LinearMap.mk₂ ℝ (fun x y : ℍ[ℝ] => x.imI * y.imI + x.imJ * y.imJ)
    (fun x y z => by simp; ring) (fun a x y => by simp; ring)
    (fun x y z => by simp; ring) (fun a x y => by simp; ring)

/-- The form on the Lie algebra of the quaternions. -/
def planarForm : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) :=
  planarFormQuaternion

end Goldman

end
