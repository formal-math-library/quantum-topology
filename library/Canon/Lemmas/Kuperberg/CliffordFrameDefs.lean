/-
A framing of the 3-sphere for the standard Heegaard diagram of genus one: definitions.
-/
import Canon.Lemmas.Manifold.QuaternionFrame

/-!
# A framing of the 3-sphere adapted to the Clifford torus: definitions

The quaternion frame `(p i, p j, p k)` of the 3-sphere is turned, at the point `p`, by the
rotation of `ℝ³` which is conjugation with the quaternion `1 + v₁ j + v₂ k`, where `v₁ + v₂ i` is
a polynomial in the coordinates of `p`. On the Clifford torus, at the point
`(cos A, sin A, cos B, sin B) / √2`, this polynomial is `i e^(i (B - A)) w` with

`w = (cos A - cos B) / 2 + (5 / 12) sin (A + B) + (5 / 12) (sin A + sin B) i`.

For this frame, the first frame vector is normal to the torus exactly where `w = 1` or `w = -1`:
at the base points `(1, 0, -1, 0) / √2` and `(-1, 0, 1, 0) / √2` of the two circles of the
standard Heegaard diagram of genus one, and at two more points.

* `Kuperberg.cliffRe`, `Kuperberg.cliffIm`: the real and the imaginary part of `w`, as functions
  of `cos A`, `sin A`, `cos B`, `sin B`.
* `Kuperberg.cliffXA`, `Kuperberg.cliffXB`: positive multiples of the first frame coordinates of
  the two coordinate directions of the torus.
* `Kuperberg.cliffN1`, `Kuperberg.cliffN2`: positive multiples of the derivatives of the
  function `x₀² + x₁² - x₂² - x₃²` along the second and the third frame vector.
* `Kuperberg.cliffCos`, `Kuperberg.cliffSin`: the cosine and the sine of an angle in a rational
  parameter.
* `Kuperberg.cliffordTurn`, `Kuperberg.cliffordFrame`: the rotation and the frame.
* `Kuperberg.cliffordHeight`: the function `x₀² + x₁² - x₂² - x₃²` on the 3-sphere.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric Module

namespace Kuperberg

/-! ### Functions of the angle coordinates of the torus -/

/-- The real part of `w` at the point of the torus with angle coordinates `A` and `B`, as a
function of `cos A`, `sin A`, `cos B`, `sin B`. -/
noncomputable def cliffRe (cA sA cB sB : ℝ) : ℝ :=
  (cA - cB) / 2 + 5 / 12 * (sA * cB + cA * sB)

/-- The imaginary part of `w`, as a function of `cos A`, `sin A`, `cos B`, `sin B`. -/
noncomputable def cliffIm (_cA sA _cB sB : ℝ) : ℝ :=
  5 / 12 * (sA + sB)

/-- A positive multiple of the first frame coordinate of the direction of the first angle of the
torus: `1 - |w|² + 2 Im w`. -/
noncomputable def cliffXA (cA sA cB sB : ℝ) : ℝ :=
  1 - cliffRe cA sA cB sB ^ 2 - cliffIm cA sA cB sB ^ 2 + 2 * cliffIm cA sA cB sB

/-- A positive multiple of the first frame coordinate of the direction of the second angle of
the torus: `-(1 - |w|²) + 2 Im w`. -/
noncomputable def cliffXB (cA sA cB sB : ℝ) : ℝ :=
  -(1 - cliffRe cA sA cB sB ^ 2 - cliffIm cA sA cB sB ^ 2) + 2 * cliffIm cA sA cB sB

/-- A positive multiple of the derivative of the height along the second frame vector: the real
part of `-e^(i (B - A)) (1 - w²)`. -/
noncomputable def cliffN1 (cA sA cB sB : ℝ) : ℝ :=
  -((cA * cB + sA * sB) * (1 - cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2) +
    2 * (cA * sB - sA * cB) * cliffRe cA sA cB sB * cliffIm cA sA cB sB)

/-- A positive multiple of the derivative of the height along the third frame vector: the
imaginary part of `-e^(i (B - A)) (1 - w²)`. -/
noncomputable def cliffN2 (cA sA cB sB : ℝ) : ℝ :=
  -((cA * sB - sA * cB) * (1 - cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2) -
    2 * (cA * cB + sA * sB) * cliffRe cA sA cB sB * cliffIm cA sA cB sB)

/-- The cosine of the angle `θ₀ + 2 arctan (κ v)`, where `c = cos θ₀` and `s = sin θ₀`. -/
noncomputable def cliffCos (c s κ v : ℝ) : ℝ :=
  (c * (1 - κ ^ 2 * v ^ 2) - s * (2 * κ * v)) / (1 + κ ^ 2 * v ^ 2)

/-- The sine of the angle `θ₀ + 2 arctan (κ v)`, where `c = cos θ₀` and `s = sin θ₀`. -/
noncomputable def cliffSin (c s κ v : ℝ) : ℝ :=
  (s * (1 - κ ^ 2 * v ^ 2) + c * (2 * κ * v)) / (1 + κ ^ 2 * v ^ 2)

/-! ### The rotation -/

/-- The matrix of the rotation of `ℝ³` which is conjugation with the quaternion
`1 + v₁ j + v₂ k`. -/
noncomputable def cliffordTurnMatrix (v₁ v₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 + v₁ ^ 2 + v₂ ^ 2)⁻¹ •
    !![1 - v₁ ^ 2 - v₂ ^ 2, -(2 * v₂), 2 * v₁;
      2 * v₂, 1 + v₁ ^ 2 - v₂ ^ 2, 2 * v₁ * v₂;
      -(2 * v₁), 2 * v₁ * v₂, 1 - v₁ ^ 2 + v₂ ^ 2]

/-- The matrix `Kuperberg.cliffordTurnMatrix` is orthogonal. -/
theorem cliffordTurnMatrix_mul_transpose (v₁ v₂ : ℝ) :
    cliffordTurnMatrix v₁ v₂ * (cliffordTurnMatrix v₁ v₂).transpose = 1 := by
  have h : (1 + v₁ ^ 2 + v₂ ^ 2) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliffordTurnMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

/-- The matrix `Kuperberg.cliffordTurnMatrix` is orthogonal. -/
theorem cliffordTurnMatrix_transpose_mul (v₁ v₂ : ℝ) :
    (cliffordTurnMatrix v₁ v₂).transpose * cliffordTurnMatrix v₁ v₂ = 1 := by
  have h : (1 + v₁ ^ 2 + v₂ ^ 2) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliffordTurnMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

/-- The matrix `Kuperberg.cliffordTurnMatrix` has determinant `1`. -/
theorem det_cliffordTurnMatrix (v₁ v₂ : ℝ) : (cliffordTurnMatrix v₁ v₂).det = 1 := by
  have h : (1 + v₁ ^ 2 + v₂ ^ 2) ≠ 0 := by positivity
  simp [cliffordTurnMatrix, Matrix.det_fin_three]
  field_simp
  ring

/-- The rotation of `ℝ³` which is conjugation with the quaternion `1 + v₁ j + v₂ k`. -/
noncomputable def cliffordTurn (v₁ v₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofLinearMap (Matrix.toLpLin 2 2 (cliffordTurnMatrix v₁ v₂))
    (Matrix.toLpLin 2 2 (cliffordTurnMatrix v₁ v₂).transpose)
    (by
      rw [Matrix.toLpLin_eq_toLin, ← Matrix.toLin_mul, cliffordTurnMatrix_mul_transpose,
        Matrix.toLin_one])
    (by
      rw [Matrix.toLpLin_eq_toLin, ← Matrix.toLin_mul, cliffordTurnMatrix_transpose_mul,
        Matrix.toLin_one])

/-- The coordinates of the image of a vector under the rotation. -/
theorem cliffordTurn_apply (v₁ v₂ : ℝ) (a : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    cliffordTurn v₁ v₂ a i = ∑ k, cliffordTurnMatrix v₁ v₂ i k * a k := by
  simp [cliffordTurn, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The coordinates of the image of a vector under the inverse of the rotation: the transposed
matrix. -/
theorem cliffordTurn_symm_apply (v₁ v₂ : ℝ) (a : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (cliffordTurn v₁ v₂).symm a i = ∑ k, cliffordTurnMatrix v₁ v₂ k i * a k := by
  simp [cliffordTurn, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- The rotation has determinant `1`. -/
theorem det_cliffordTurn (v₁ v₂ : ℝ) :
    LinearMap.det
      (cliffordTurn v₁ v₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  have h : (cliffordTurn v₁ v₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 (cliffordTurnMatrix v₁ v₂) := rfl
  rw [h, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, det_cliffordTurnMatrix]

/-! ### The frame -/

/-- The real part of the polynomial `w` at the point `x` of `ℝ⁴`. -/
noncomputable def cliffordW1 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (x 0 - x 2) / √2 + 5 / 6 * (x 1 * x 2 + x 0 * x 3)

/-- The imaginary part of the polynomial `w` at the point `x` of `ℝ⁴`. -/
noncomputable def cliffordW2 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  5 * √2 / 12 * (x 1 + x 3)

/-- The real part of `2 i (x₂ + x₃ i) (x₀ - x₁ i) w`. -/
noncomputable def cliffordV1 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  -(cliffordW1 x * (2 * (x 0 * x 3 - x 1 * x 2)) + cliffordW2 x * (2 * (x 0 * x 2 + x 1 * x 3)))

/-- The imaginary part of `2 i (x₂ + x₃ i) (x₀ - x₁ i) w`. -/
noncomputable def cliffordV2 (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  cliffordW1 x * (2 * (x 0 * x 2 + x 1 * x 3)) - cliffordW2 x * (2 * (x 0 * x 3 - x 1 * x 2))

/-- The frame of the tangent space of the 3-sphere at `p`: the quaternion frame
`(p i, p j, p k)` turned by the rotation `Kuperberg.cliffordTurn` for the polynomial values
`Kuperberg.cliffordV1 p` and `Kuperberg.cliffordV2 p`. -/
noncomputable def cliffordFrame (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  (cliffordTurn (cliffordV1 (p : EuclideanSpace ℝ (Fin 4)))
    (cliffordV2 (p : EuclideanSpace ℝ (Fin 4)))).trans (Manifold.quatFrame p)

/-- The function `x₀² + x₁² - x₂² - x₃²` on the 3-sphere: negative inside the solid torus
`x₀² + x₁² ≤ x₂² + x₃²`, positive inside the other one, zero on the Clifford torus. -/
noncomputable def cliffordHeight (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  (p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 -
    (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 - (p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2

/-- The derivatives of `x₀² + x₁² - x₂² - x₃²` at `x` along `x i`, `x j`, `x k`. -/
noncomputable def cliffordQuatGradient (x : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℝ :=
  ![0, -4 * (x 0 * x 2 + x 1 * x 3), -4 * (x 0 * x 3 - x 1 * x 2)]

end Kuperberg
