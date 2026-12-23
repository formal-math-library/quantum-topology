/-
The height field of the three-sphere and its two hemispheres.
-/
import Canon.Lemmas.Manifold.QuaternionFrame

/-!
# The height field of the three-sphere

The hemispheres `0 ≤ x₁` and `x₁ ≤ 0` of the unit sphere of `ℝ⁴`, their poles, a point of the
equator, and the gradient of `-x₁` written in the quaternion frame.
-/

namespace HeegaardFloer

namespace SpinClassSanity

open scoped Manifold
open Set Metric Manifold

/-- The unit sphere of `ℝ⁴`. -/
abbrev S3 : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The hemisphere `0 ≤ x₁`. -/
def upperHemisphere : Set S3 :=
  {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 1}

/-- The hemisphere `x₁ ≤ 0`. -/
def lowerHemisphere : Set S3 :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0}

/-- The point with `i`-th coordinate `r` of absolute value one and the others zero. -/
noncomputable def pole (i : Fin 4) (r : ℝ) (hr : |r| = 1) : S3 :=
  ⟨EuclideanSpace.single i r, by simp [hr]⟩

/-- The point `(0, 1, 0, 0)`. -/
noncomputable def north : S3 := pole 1 1 (by simp)

/-- The point `(0, -1, 0, 0)`. -/
noncomputable def south : S3 := pole 1 (-1) (by simp)

/-- The basepoint `(-1, 0, 0, 0)`. -/
noncomputable def basepoint : S3 := pole 0 (-1) (by simp)

/-- The ambient field `-e₁ + x₁ x`, the gradient of `-x₁` on the sphere. -/
noncomputable def ambientField (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  x 1 • x - EuclideanSpace.single 1 1

/-- The gradient of `-x₁` in the quaternion frame. -/
noncomputable def gradientField (q : S3) : TangentSpace (𝓡 3) q :=
  quatFrame q !₂[-(q : EuclideanSpace ℝ (Fin 4)) 0, (q : EuclideanSpace ℝ (Fin 4)) 3,
    -(q : EuclideanSpace ℝ (Fin 4)) 2]

end SpinClassSanity

end HeegaardFloer
