import Canon.Lemmas.Topology.LocalDegreeNormed
import Canon.Lemmas.Topology.PlanarSign
import Canon.Lemmas.Topology.PlanarSignConstant

/-!
# The planar part of a map of space and its local sign

The coordinate plane `y₀ = 0` of `ℝ³` is parametrised by `ℂ`, and a map of `ℝ³` read in these
parameters is a map of the complex plane, whose local sign is that of its Jacobian determinant.

## Main definitions

* `Knot.complexPlaneIncl`, `Knot.complexPlaneProj`: the coordinate plane `y₀ = 0` of `ℝ³`
  parametrised by `ℂ`, and the last two coordinates of a point of `ℝ³` as a complex number.
* `Knot.planarPart f`: the planar part of a map `f` of `ℝ³`.

## Main results

* `Complex.localSign_eq_one_or`, `Complex.localSign_mul_self`, `Complex.localSign_congr`: the
  local sign is `1` or `-1` and depends only on the germ of the map.
* `Complex.localSign_eq_one_of_hasFDerivAt`, `Complex.localSign_eq_neg_one_of_hasFDerivAt`: the
  local sign of a differentiable map is the sign of its Jacobian determinant.
-/

open scoped Manifold ContDiff
open Set Topology Filter

noncomputable section

/-- The determinant of a real-linear endomorphism of `ℂ` in the basis `(1, I)`. -/
theorem Complex.det_continuousLinearMap (B : ℂ →L[ℝ] ℂ) :
    B.det = (B 1).re * (B Complex.I).im - (B Complex.I).re * (B 1).im := by
  have h := LinearMap.det_toMatrix Complex.basisOneI (B : ℂ →ₗ[ℝ] ℂ)
  rw [ContinuousLinearMap.det, ← h, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI]

/-- The determinant of an endomorphism of `ℝ³` which maps the plane `v₀ = 0` into itself: the
corner entry times the determinant of the planar block. -/
theorem EuclideanSpace.det_of_forall_apply_zero
    (M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 → M v 0 = 0) :
    M.det = M (EuclideanSpace.single 0 1) 0 *
      (M (EuclideanSpace.single 1 1) 1 * M (EuclideanSpace.single 2 1) 2 -
        M (EuclideanSpace.single 2 1) 1 * M (EuclideanSpace.single 1 1) 2) := by
  have hdet := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (M : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  have h1 : M (EuclideanSpace.single 1 1) 0 = 0 := h _ (by simp)
  have h2 : M (EuclideanSpace.single 2 1) 0 = 0 := h _ (by simp)
  rw [ContinuousLinearMap.det, ← hdet, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, h1, h2]
  ring

namespace Complex

/-- The local sign of a map of the plane at a point is `1` or `-1`. -/
theorem localSign_eq_one_or (g : ℂ → ℂ) (x : ℂ) : localSign g x = 1 ∨ localSign g x = -1 := by
  unfold localSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The square of a local sign is `1`. -/
theorem localSign_mul_self (g : ℂ → ℂ) (x : ℂ) : localSign g x * localSign g x = 1 := by
  rcases localSign_eq_one_or g x with h | h <;> rw [h] <;> norm_num

/-- Two maps of the plane that agree near a point have the same local sign there. -/
theorem localSign_congr {g g' : ℂ → ℂ} {x : ℂ} (h : g =ᶠ[𝓝 x] g') :
    localSign g x = localSign g' x := by
  by_cases hg : IsOrientationPreservingAt g x
  · rw [localSign, localSign, if_pos hg, if_pos (hg.congr h)]
  · rw [localSign, localSign, if_neg hg, if_neg fun hg' => hg (hg'.congr h.symm)]

/-- **The Jacobian criterion, positive case.**  A map of the plane that is continuous near `x`
and differentiable at `x` with a derivative of positive determinant has local sign `1` at `x`. -/
theorem localSign_eq_one_of_hasFDerivAt {g : ℂ → ℂ} {x : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hg : HasFDerivAt g L x) (hc : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (hL : 0 < L.det) :
    localSign g x = 1 := by
  rw [localSign, if_pos (isOrientationPreservingAt_of_hasFDerivAt hg hc hL)]

/-- **The Jacobian criterion, negative case.**  A map of the plane that is differentiable at
`x` with a derivative of negative determinant has local sign `-1` at `x`. -/
theorem localSign_eq_neg_one_of_hasFDerivAt {g : ℂ → ℂ} {x : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hg : HasFDerivAt g L x) (hL : L.det < 0) : localSign g x = -1 := by
  rw [localSign, if_neg (not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hg hL)]

end Complex

namespace Knot

/-- The coordinate plane `y₀ = 0` of `ℝ³`, parametrised by `ℂ`: the number `z` goes to the point
`(0, re z, im z)`. -/
def complexPlaneIncl (z : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[0, z.re, z.im]

/-- The last two coordinates of a point of `ℝ³`, as a complex number. -/
def complexPlaneProj (y : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨y 1, y 2⟩

/-- The planar part of a map of `ℝ³`: the map of the plane `y₀ = 0` read in its last two
coordinates. -/
def planarPart (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℂ → ℂ :=
  fun z => complexPlaneProj (f (complexPlaneIncl z))

/-- The parametrisation of the plane `y₀ = 0` by `ℂ`, as a continuous linear map. -/
def complexPlaneInclL : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    Complex.imCLM.smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The last two coordinates of a point of `ℝ³` as a complex number, as a continuous linear
map. -/
def complexPlaneProjL : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight Complex.I

/-- The linear parametrisation of the plane `y₀ = 0` is `Knot.complexPlaneIncl`. -/
theorem complexPlaneInclL_apply (z : ℂ) : complexPlaneInclL z = complexPlaneIncl z := by
  ext i
  fin_cases i <;> simp [complexPlaneInclL, complexPlaneIncl]

/-- The linear map of the last two coordinates is `Knot.complexPlaneProj`. -/
theorem complexPlaneProjL_apply (y : EuclideanSpace ℝ (Fin 3)) :
    complexPlaneProjL y = complexPlaneProj y := by
  apply Complex.ext <;> simp [complexPlaneProjL, complexPlaneProj]

/-- The last two coordinates of the point `(0, re z, im z)` give back `z`. -/
theorem complexPlaneProj_complexPlaneIncl (z : ℂ) : complexPlaneProj (complexPlaneIncl z) = z := by
  apply Complex.ext <;> simp [complexPlaneIncl, complexPlaneProj]

/-- The points `(0, re z, im z)` lie in the plane `y₀ = 0`. -/
theorem complexPlaneIncl_apply_zero (z : ℂ) : complexPlaneIncl z 0 = 0 := by
  simp [complexPlaneIncl]

/-- The parametrisation of the plane `y₀ = 0` by `ℂ` is continuous. -/
theorem continuous_complexPlaneIncl : Continuous complexPlaneIncl := by
  have h : complexPlaneIncl = complexPlaneInclL := funext fun z =>
    (complexPlaneInclL_apply z).symm
  rw [h]
  exact complexPlaneInclL.continuous

/-- The last two coordinates of a point of `ℝ³`, as a complex number, depend continuously on
the point. -/
theorem continuous_complexPlaneProj : Continuous complexPlaneProj := by
  have h : complexPlaneProj = complexPlaneProjL := funext fun z =>
    (complexPlaneProjL_apply z).symm
  rw [h]
  exact complexPlaneProjL.continuous

/-- A point of the plane `y₀ = 0` is the image of its last two coordinates. -/
theorem complexPlaneIncl_complexPlaneProj {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 0) :
    complexPlaneIncl (complexPlaneProj y) = y := by
  ext i
  fin_cases i <;> simp [complexPlaneIncl, complexPlaneProj, hy]

end Knot
