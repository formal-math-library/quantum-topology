/-
Coordinates of the three-sphere by two angles and a latitude.
-/
import Canon.Lemmas.Manifold3.CliffordChart

/-!
# Two angles and a latitude

A point of the unit sphere of `ℝ⁴` off the two circles where the first or the last two coordinates
vanish has the angle `A` of the first two coordinates, the angle `B` of the last two and a latitude
`t`, which is negative where the last two are larger.  With `A = x + κ y` and `B = τ y`, `τ > 0`,
this is a smooth map of `ℝ³` to the sphere that preserves orientation.

## Main definitions

* `FloerAnalysis.LensDiagram.anglePoint A B t`: the point with these angles and this latitude.
* `FloerAnalysis.LensDiagram.angleMap κ τ`: the map of `ℝ³`.

## Main results

* `FloerAnalysis.LensDiagram.contMDiff_angleMap`, `FloerAnalysis.LensDiagram.preserves_angleMap`:
  it is smooth and preserves orientation.
-/

open scoped Manifold Real ContDiff
open Module Metric Manifold3

noncomputable section

namespace FloerAnalysis.LensDiagram

/-- The point of the sphere with the angles `A`, `B` and the latitude `t`. -/
def anglePoint (A B t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[Real.cos (cliffordAngle t) * Real.cos A, Real.cos (cliffordAngle t) * Real.sin A,
    Real.sin (cliffordAngle t) * Real.cos B, Real.sin (cliffordAngle t) * Real.sin B], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    simp
    linear_combination Real.cos (cliffordAngle t) ^ 2 * Real.cos_sq_add_sin_sq A +
      Real.sin (cliffordAngle t) ^ 2 * Real.cos_sq_add_sin_sq B +
      Real.cos_sq_add_sin_sq (cliffordAngle t)⟩

/-- The coordinates of the point. -/
theorem coe_anglePoint (A B t : ℝ) : (anglePoint A B t : EuclideanSpace ℝ (Fin 4)) =
    !₂[Real.cos (cliffordAngle t) * Real.cos A, Real.cos (cliffordAngle t) * Real.sin A,
      Real.sin (cliffordAngle t) * Real.cos B, Real.sin (cliffordAngle t) * Real.sin B] := rfl

/-- The map of `ℝ³` to the sphere with the angles `x + κ y`, `τ y` and the latitude `t`. -/
def angleMap (κ τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  anglePoint (v 0 + κ * v 1) (τ * v 1) (v 2)

variable (κ τ : ℝ)

/-- The coordinates are smooth functions. -/
theorem contDiff_coe_angleMap :
    ContDiff ℝ ∞ fun v => (angleMap κ τ v : EuclideanSpace ℝ (Fin 4)) := by
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hφ : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => cliffordAngle (v 2) := by
    unfold cliffordAngle
    exact contDiff_const.sub ((hp 2).arctan.div_const 2)
  have hA := (hp 0).add ((contDiff_const (c := κ)).mul (hp 1))
  have hB := (contDiff_const (c := τ)).mul (hp 1)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  exacts [hφ.cos.mul hA.cos, hφ.cos.mul hA.sin, hφ.sin.mul hB.cos, hφ.sin.mul hB.sin]

/-- The map is smooth. -/
theorem contMDiff_angleMap : ContMDiff (𝓡 3) (𝓡 3) ∞ (angleMap κ τ) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (n := 3)
    (f := fun v => (angleMap κ τ v : EuclideanSpace ℝ (Fin 4)))
    (contMDiff_iff_contDiff.2 (contDiff_coe_angleMap κ τ)) fun v => (angleMap κ τ v).2

/-- The partial derivatives of the map. -/
theorem fderiv_angleMap_single (v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    fderiv ℝ (fun v => (angleMap κ τ v : EuclideanSpace ℝ (Fin 4))) v (EuclideanSpace.single j 1) =
      let a := v 0 + κ * v 1
      let b := τ * v 1
      let c := Real.cos (cliffordAngle (v 2))
      let s := Real.sin (cliffordAngle (v 2))
      let k := 1 / (1 + v 2 ^ 2) / 2
      ![!₂[c * -Real.sin a, c * Real.cos a, 0, 0],
        !₂[c * (-Real.sin a * κ), c * (Real.cos a * κ), s * (-Real.sin b * τ),
          s * (Real.cos b * τ)],
        !₂[s * k * Real.cos a, s * k * Real.sin a, -c * k * Real.cos b,
          -c * k * Real.sin b]] j := by
  have hd := (contDiff_coe_angleMap κ τ).differentiable (by simp) v
  have hA : HasDerivAt (fun t : ℝ => v 0 + t + κ * v 1) 1 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add (v 0)).add_const _
  have hA' : HasDerivAt (fun t : ℝ => v 0 + κ * (v 1 + t)) κ 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (v 1)).const_mul κ).const_add (v 0)
  have hB : HasDerivAt (fun t : ℝ => τ * (v 1 + t)) τ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (v 1)).const_mul τ
  ext i
  refine fderiv_single_apply_eq hd j i ?_
  have hc := hasDerivAt_cos_cliffordAngle_add (v 2)
  have hs := hasDerivAt_sin_cliffordAngle_add (v 2)
  fin_cases j <;> fin_cases i
  · refine (hA.cos.const_mul (Real.cos (cliffordAngle (v 2)))).congr_of_eventuallyEq
      (.of_forall fun t => ?_) |>.congr_deriv ?_ <;> simp [angleMap, coe_anglePoint]
  · refine (hA.sin.const_mul (Real.cos (cliffordAngle (v 2)))).congr_of_eventuallyEq
      (.of_forall fun t => ?_) |>.congr_deriv ?_ <;> simp [angleMap, coe_anglePoint]
  · refine (hasDerivAt_const (0 : ℝ) (Real.sin (cliffordAngle (v 2)) *
      Real.cos (τ * v 1))).congr_of_eventuallyEq (.of_forall fun t => ?_) |>.congr_deriv ?_ <;>
      simp [angleMap, coe_anglePoint]
  · refine (hasDerivAt_const (0 : ℝ) (Real.sin (cliffordAngle (v 2)) *
      Real.sin (τ * v 1))).congr_of_eventuallyEq (.of_forall fun t => ?_) |>.congr_deriv ?_ <;>
      simp [angleMap, coe_anglePoint]
  · refine (hA'.cos.const_mul (Real.cos (cliffordAngle (v 2)))).congr_of_eventuallyEq
      (.of_forall fun t => ?_) |>.congr_deriv ?_ <;> simp [angleMap, coe_anglePoint]
  · refine (hA'.sin.const_mul (Real.cos (cliffordAngle (v 2)))).congr_of_eventuallyEq
      (.of_forall fun t => ?_) |>.congr_deriv ?_ <;> simp [angleMap, coe_anglePoint]
  · refine (hB.cos.const_mul (Real.sin (cliffordAngle (v 2)))).congr_of_eventuallyEq
      (.of_forall fun t => ?_) |>.congr_deriv ?_ <;> simp [angleMap, coe_anglePoint]
  · refine (hB.sin.const_mul (Real.sin (cliffordAngle (v 2)))).congr_of_eventuallyEq
      (.of_forall fun t => ?_) |>.congr_deriv ?_ <;> simp [angleMap, coe_anglePoint]
  · refine (hc.mul_const (Real.cos (v 0 + κ * v 1))).congr_of_eventuallyEq
      (.of_forall fun t => ?_) |>.congr_deriv ?_ <;> simp [angleMap, coe_anglePoint]
  · refine (hc.mul_const (Real.sin (v 0 + κ * v 1))).congr_of_eventuallyEq
      (.of_forall fun t => ?_) |>.congr_deriv ?_ <;> simp [angleMap, coe_anglePoint]
  · refine (hs.mul_const (Real.cos (τ * v 1))).congr_of_eventuallyEq
      (.of_forall fun t => ?_) |>.congr_deriv ?_ <;> simp [angleMap, coe_anglePoint]
  · refine (hs.mul_const (Real.sin (τ * v 1))).congr_of_eventuallyEq
      (.of_forall fun t => ?_) |>.congr_deriv ?_ <;> simp [angleMap, coe_anglePoint]

variable {τ}

/-- The map preserves orientation. -/
theorem preserves_angleMap (hτ : 0 < τ) : (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.sphereOrientation 3) (angleMap κ τ) := by
  intro v
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) (angleMap κ τ) v :=
    (contMDiff_angleMap κ τ).mdifferentiableAt (by simp)
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hf]
  have hcons : (Fin.cons (angleMap κ τ v : EuclideanSpace ℝ (Fin 4)) (fun j : Fin 3 =>
      fderiv ℝ (fun y => (angleMap κ τ y : EuclideanSpace ℝ (Fin 4))) v
        (EuclideanSpace.single j (1 : ℝ))) : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![(angleMap κ τ v : EuclideanSpace ℝ (Fin 4)),
        fderiv ℝ (fun y => (angleMap κ τ y : EuclideanSpace ℝ (Fin 4))) v
          (EuclideanSpace.single 0 1),
        fderiv ℝ (fun y => (angleMap κ τ y : EuclideanSpace ℝ (Fin 4))) v
          (EuclideanSpace.single 1 1),
        fderiv ℝ (fun y => (angleMap κ τ y : EuclideanSpace ℝ (Fin 4))) v
          (EuclideanSpace.single 2 1)] := by
    ext j : 1
    fin_cases j <;> rfl
  rw [hcons, det_basisFun_fin_four, fderiv_angleMap_single, fderiv_angleMap_single,
    fderiv_angleMap_single, angleMap, coe_anglePoint]
  have hcf := cos_cliffordAngle_pos (v 2)
  have hsf := sin_cliffordAngle_pos (v 2)
  have hF : 0 < (1 + v 2 ^ 2)⁻¹ / 2 := by positivity
  have ha := Real.cos_sq_add_sin_sq (v 0 + κ * v 1)
  have hb := Real.cos_sq_add_sin_sq (τ * v 1)
  have hc := Real.cos_sq_add_sin_sq (cliffordAngle (v 2))
  simp
  refine lt_of_lt_of_eq (?_ : 0 < τ *
    (Real.cos (cliffordAngle (v 2)) * Real.sin (cliffordAngle (v 2))) *
    (Real.cos (v 0 + κ * v 1) ^ 2 + Real.sin (v 0 + κ * v 1) ^ 2) *
    (Real.cos (τ * v 1) ^ 2 + Real.sin (τ * v 1) ^ 2) *
    (Real.cos (cliffordAngle (v 2)) ^ 2 + Real.sin (cliffordAngle (v 2)) ^ 2) *
    ((1 + v 2 ^ 2)⁻¹ / 2)) (by ring)
  rw [ha, hb, hc]
  positivity

end FloerAnalysis.LensDiagram

end
