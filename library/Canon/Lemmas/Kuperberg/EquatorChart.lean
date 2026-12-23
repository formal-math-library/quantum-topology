/-
A chart of the 3-sphere which straightens the equator.
-/
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Lemmas.Manifold3.HeegaardCode
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A chart of the 3-sphere around the equator

* `Kuperberg.equatorChart`: a parametrisation of the 3-sphere minus one point by `ℝ³` which
  takes the plane `v₂ = 0` into the sphere `x₀ = 0` and the half space `v₂ > 0` to the side
  `x₀ < 0`.
* `Kuperberg.quatFrame_symm_mfderiv_equatorChart_circle`: the first coordinates, in the
  quaternion frame, of its two coordinate directions along the unit circle.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric Module

namespace Kuperberg

/-! ### A chart of the 3-sphere which straightens the equator -/

/-- The inverse of the stereographic projection of the 3-sphere from the point `(0, 0, 0, 1)`,
composed with the linear map `v ↦ (-2 v₂, 2 v₁, 2 v₀)`: a map from `ℝ³` to `ℝ⁴`. -/
noncomputable def equatorChartMap (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-4 * v 2 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1),
    4 * v 1 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1),
    4 * v 0 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1),
    (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1)]

/-- The coordinate `x₀` of `Kuperberg.equatorChartMap`. -/
theorem equatorChartMap_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    equatorChartMap v 0 = -4 * v 2 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) := rfl

/-- The coordinate `x₁` of `Kuperberg.equatorChartMap`. -/
theorem equatorChartMap_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    equatorChartMap v 1 = 4 * v 1 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) := rfl

/-- The coordinate `x₂` of `Kuperberg.equatorChartMap`. -/
theorem equatorChartMap_apply_two (v : EuclideanSpace ℝ (Fin 3)) :
    equatorChartMap v 2 = 4 * v 0 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) := rfl

/-- The coordinate `x₃` of `Kuperberg.equatorChartMap`. -/
theorem equatorChartMap_apply_three (v : EuclideanSpace ℝ (Fin 3)) :
    equatorChartMap v 3 =
      (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) := rfl

/-- The denominator of `Kuperberg.equatorChartMap` is positive. -/
theorem equatorChartDen_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < 4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1 := by positivity

/-- The map `Kuperberg.equatorChartMap` takes its values in the unit sphere. -/
theorem norm_equatorChartMap (v : EuclideanSpace ℝ (Fin 3)) : ‖equatorChartMap v‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [equatorChartMap_apply_zero, equatorChartMap_apply_one, equatorChartMap_apply_two,
    equatorChartMap_apply_three, Real.norm_eq_abs, sq_abs]
  have h := (equatorChartDen_pos v).ne'
  field_simp
  ring

/-- The map `Kuperberg.equatorChartMap` is smooth. -/
theorem contDiff_equatorChartMap : ContDiff ℝ ∞ equatorChartMap := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hD : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1 :=
    (contDiff_const.mul ((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2))).add
      contDiff_const
  have hD0 : ∀ v : EuclideanSpace ℝ (Fin 3), 4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1 ≠ 0 :=
    fun v => (equatorChartDen_pos v).ne'
  fin_cases i
  · exact (contDiff_const.mul (hp 2)).div hD hD0
  · exact (contDiff_const.mul (hp 1)).div hD hD0
  · exact (contDiff_const.mul (hp 0)).div hD hD0
  · exact ((contDiff_const.mul ((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2))).sub
      contDiff_const).div hD hD0

/-- The map `Kuperberg.equatorChartMap` is differentiable at every point. -/
theorem differentiableAt_equatorChartMap (v : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ equatorChartMap v :=
  (contDiff_equatorChartMap.differentiable (by simp)).differentiableAt

/-- The map `Kuperberg.equatorChartMap` is injective. -/
theorem equatorChartMap_injective : Function.Injective equatorChartMap := by
  intro v w h
  have hv := equatorChartDen_pos v
  have hw := equatorChartDen_pos w
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  simp only [equatorChartMap_apply_three] at h3
  have hr : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [div_eq_div_iff hv.ne' hw.ne'] at h3
    linarith
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  simp only [equatorChartMap_apply_zero, equatorChartMap_apply_one, equatorChartMap_apply_two]
      at h0 h1 h2
  rw [hr, div_left_inj' hw.ne'] at h0 h1 h2
  ext i
  fin_cases i
  · simpa using h2
  · simpa using h1
  · simpa using h0

/-- The derivative at `0` of a quotient of two quadratic polynomials. -/
theorem hasDerivAt_quadratic_div (a b c d e f : ℝ) (hd : d ≠ 0) :
    HasDerivAt (fun t : ℝ => (a + b * t + c * t ^ 2) / (d + e * t + f * t ^ 2))
      ((b * d - a * e) / d ^ 2) 0 := by
  have hq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hN : HasDerivAt (fun t : ℝ => a + b * t + c * t ^ 2) b 0 := by
    have h1 : HasDerivAt (fun t : ℝ => a + b * t) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a
    simpa using h1.fun_add (hq.const_mul c)
  have hD : HasDerivAt (fun t : ℝ => d + e * t + f * t ^ 2) e 0 := by
    have h1 : HasDerivAt (fun t : ℝ => d + e * t) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul e).const_add d
    simpa using h1.fun_add (hq.const_mul f)
  have h := hN.fun_div hD (by simpa using hd)
  simpa using h

/-- The first partial derivative of the chart `Kuperberg.equatorChartMap`. -/
theorem fderiv_equatorChartMap_single_zero (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ equatorChartMap v (EuclideanSpace.single 0 1) =
      !₂[(0 * (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) - -4 * v 2 * (8 * v 0)) /
          (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2,
        (0 * (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) - 4 * v 1 * (8 * v 0)) /
            (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2,
        (4 * (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) - 4 * v 0 * (8 * v 0)) /
            (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2,
        (8 * v 0 * (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) -
            (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) * (8 * v 0)) /
            (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2] := by
  have hd := differentiableAt_equatorChartMap v
  have hD := (equatorChartDen_pos v).ne'
  ext i
  fin_cases i
  · refine Manifold3.fderiv_single_apply_eq hd 0 0 ?_
    refine (hasDerivAt_quadratic_div (-4 * v 2) (0) (0) (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1)
        (8 * v 0) 4
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [equatorChartMap_apply_zero, PiLp.add_apply, PiLp.single_apply]
    simp
    ring
  · refine Manifold3.fderiv_single_apply_eq hd 0 1 ?_
    refine (hasDerivAt_quadratic_div (4 * v 1) (0) (0) (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1)
        (8 * v 0) 4
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [equatorChartMap_apply_one, PiLp.add_apply, PiLp.single_apply]
    simp
    ring
  · refine Manifold3.fderiv_single_apply_eq hd 0 2 ?_
    refine (hasDerivAt_quadratic_div (4 * v 0) (4) (0) (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1)
        (8 * v 0) 4
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [equatorChartMap_apply_two, PiLp.add_apply, PiLp.single_apply]
    simp
    ring
  · refine Manifold3.fderiv_single_apply_eq hd 0 3 ?_
    refine (hasDerivAt_quadratic_div ((4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1)) (8 * v 0) (4)
        (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) (8 * v 0) 4
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [equatorChartMap_apply_three, PiLp.add_apply, PiLp.single_apply]
    simp
    ring

/-- The second partial derivative of the chart `Kuperberg.equatorChartMap`. -/
theorem fderiv_equatorChartMap_single_one (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ equatorChartMap v (EuclideanSpace.single 1 1) =
      !₂[(0 * (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) - -4 * v 2 * (8 * v 1)) /
          (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2,
        (4 * (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) - 4 * v 1 * (8 * v 1)) /
            (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2,
        (0 * (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) - 4 * v 0 * (8 * v 1)) /
            (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2,
        (8 * v 1 * (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) -
            (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) * (8 * v 1)) /
            (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2] := by
  have hd := differentiableAt_equatorChartMap v
  have hD := (equatorChartDen_pos v).ne'
  ext i
  fin_cases i
  · refine Manifold3.fderiv_single_apply_eq hd 1 0 ?_
    refine (hasDerivAt_quadratic_div (-4 * v 2) (0) (0) (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1)
        (8 * v 1) 4
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [equatorChartMap_apply_zero, PiLp.add_apply, PiLp.single_apply]
    simp
    ring
  · refine Manifold3.fderiv_single_apply_eq hd 1 1 ?_
    refine (hasDerivAt_quadratic_div (4 * v 1) (4) (0) (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1)
        (8 * v 1) 4
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [equatorChartMap_apply_one, PiLp.add_apply, PiLp.single_apply]
    simp
    ring
  · refine Manifold3.fderiv_single_apply_eq hd 1 2 ?_
    refine (hasDerivAt_quadratic_div (4 * v 0) (0) (0) (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1)
        (8 * v 1) 4
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [equatorChartMap_apply_two, PiLp.add_apply, PiLp.single_apply]
    simp
    ring
  · refine Manifold3.fderiv_single_apply_eq hd 1 3 ?_
    refine (hasDerivAt_quadratic_div ((4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1)) (8 * v 1) (4)
        (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) (8 * v 1) 4
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [equatorChartMap_apply_three, PiLp.add_apply, PiLp.single_apply]
    simp
    ring

/-- The third partial derivative of the chart `Kuperberg.equatorChartMap`. -/
theorem fderiv_equatorChartMap_single_two (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ equatorChartMap v (EuclideanSpace.single 2 1) =
      !₂[(-4 * (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) - -4 * v 2 * (8 * v 2)) /
          (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2,
        (0 * (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) - 4 * v 1 * (8 * v 2)) /
            (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2,
        (0 * (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) - 4 * v 0 * (8 * v 2)) /
            (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2,
        (8 * v 2 * (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) -
            (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) * (8 * v 2)) /
            (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2] := by
  have hd := differentiableAt_equatorChartMap v
  have hD := (equatorChartDen_pos v).ne'
  ext i
  fin_cases i
  · refine Manifold3.fderiv_single_apply_eq hd 2 0 ?_
    refine (hasDerivAt_quadratic_div (-4 * v 2) (-4) (0) (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1)
        (8 * v 2) 4
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [equatorChartMap_apply_zero, PiLp.add_apply, PiLp.single_apply]
    simp
    ring
  · refine Manifold3.fderiv_single_apply_eq hd 2 1 ?_
    refine (hasDerivAt_quadratic_div (4 * v 1) (0) (0) (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1)
        (8 * v 2) 4
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [equatorChartMap_apply_one, PiLp.add_apply, PiLp.single_apply]
    simp
    ring
  · refine Manifold3.fderiv_single_apply_eq hd 2 2 ?_
    refine (hasDerivAt_quadratic_div (4 * v 0) (0) (0) (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1)
        (8 * v 2) 4
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [equatorChartMap_apply_two, PiLp.add_apply, PiLp.single_apply]
    simp
    ring
  · refine Manifold3.fderiv_single_apply_eq hd 2 3 ?_
    refine (hasDerivAt_quadratic_div ((4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1)) (8 * v 2) (4)
        (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) (8 * v 2) 4
      hD).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [equatorChartMap_apply_three, PiLp.add_apply, PiLp.single_apply]
    simp
    ring

/-- The chart `Kuperberg.equatorChartMap` as a map into the 3-sphere. -/
noncomputable def equatorChart (v : EuclideanSpace ℝ (Fin 3)) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨equatorChartMap v, mem_sphere_zero_iff_norm.2 (norm_equatorChartMap v)⟩

/-- The chart `Kuperberg.equatorChart`, followed by the inclusion of the 3-sphere in `ℝ⁴`, is
`Kuperberg.equatorChartMap`. -/
theorem coe_equatorChart (v : EuclideanSpace ℝ (Fin 3)) :
    (equatorChart v : EuclideanSpace ℝ (Fin 4)) = equatorChartMap v := rfl

/-- The chart `Kuperberg.equatorChart` is smooth. -/
theorem contMDiff_equatorChart : ContMDiff (𝓡 3) (𝓡 3) ∞ equatorChart := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (n := 3)
    (contMDiff_iff_contDiff.2 contDiff_equatorChartMap)
    fun v => mem_sphere_zero_iff_norm.2 (norm_equatorChartMap v)

/-- The chart `Kuperberg.equatorChart` is injective. -/
theorem equatorChart_injective : Function.Injective equatorChart := fun _ _ h =>
  equatorChartMap_injective (congrArg Subtype.val h)

/-- The chart `Kuperberg.equatorChart` preserves orientation, for the standard orientations of
`ℝ³` and of the 3-sphere. -/
theorem equatorChart_preserves :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) equatorChart := by
  intro v
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) equatorChart v :=
    contMDiff_equatorChart.mdifferentiableAt (by simp)
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hf]
  have hcons : (Fin.cons
      ((equatorChart v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
        (fun j : Fin 3 => fderiv ℝ
            (fun y => ((equatorChart y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4))) v
          (EuclideanSpace.single j (1 : ℝ))) : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![equatorChartMap v, fderiv ℝ equatorChartMap v (EuclideanSpace.single 0 1),
        fderiv ℝ equatorChartMap v (EuclideanSpace.single 1 1),
        fderiv ℝ equatorChartMap v (EuclideanSpace.single 2 1)] := by
    ext j : 1
    fin_cases j <;> rfl
  rw [hcons, Manifold3.det_basisFun_fin_four, fderiv_equatorChartMap_single_zero,
    fderiv_equatorChartMap_single_one, fderiv_equatorChartMap_single_two]
  have hD := equatorChartDen_pos v
  refine lt_of_lt_of_eq
    (?_ : (0 : ℝ) < 64 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 3) ?_
  · positivity
  · simp only [equatorChartMap_apply_zero, equatorChartMap_apply_one, equatorChartMap_apply_two,
      equatorChartMap_apply_three]
    simp
    field_simp
    ring

/-- The derivative of the chart `Kuperberg.equatorChart`, seen in `ℝ⁴`, is the derivative of
`Kuperberg.equatorChartMap`. -/
theorem mvfderiv_coe_mfderiv_equatorChart (u e : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (equatorChart u)
        (mfderiv (𝓡 3) (𝓡 3) equatorChart u e) = fderiv ℝ equatorChartMap u e :=
  (Manifold.fderiv_coe_sphere_comp_apply 3
    (contMDiff_equatorChart.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 3) (𝓡 3)
      equatorChart u) e).symm

/-- The first coordinates, in the quaternion frame, of the two coordinate directions of the
chart along its unit circle. -/
theorem quatFrame_symm_mfderiv_equatorChart_circle (s : ℝ) :
    (Manifold.quatFrame (equatorChart !₂[Real.cos s, Real.sin s, 0])).symm
        (mfderiv (𝓡 3) (𝓡 3) equatorChart !₂[Real.cos s, Real.sin s, 0]
          (EuclideanSpace.single 0 (1 : ℝ))) 0 = -(4 / 25) * (1 + 4 * Real.cos (2 * s)) ∧
      (Manifold.quatFrame (equatorChart !₂[Real.cos s, Real.sin s, 0])).symm
        (mfderiv (𝓡 3) (𝓡 3) equatorChart !₂[Real.cos s, Real.sin s, 0]
          (EuclideanSpace.single 1 (1 : ℝ))) 0 = -(16 / 25) * Real.sin (2 * s) := by
  have h1 := Real.cos_sq_add_sin_sq s
  rw [Manifold.quatFrame_symm_apply, Manifold.quatFrame_symm_apply,
      mvfderiv_coe_mfderiv_equatorChart,
    mvfderiv_coe_mfderiv_equatorChart, coe_equatorChart, fderiv_equatorChartMap_single_zero,
    fderiv_equatorChartMap_single_one]
  constructor
  · simp [PiLp.inner_apply, Fin.sum_univ_four, Manifold.quatMul_apply_zero,
      Manifold.quatMul_apply_one,
      Manifold.quatMul_apply_two, Manifold.quatMul_apply_three, equatorChartMap_apply_zero,
          equatorChartMap_apply_one,
      equatorChartMap_apply_two, equatorChartMap_apply_three]
    rw [Real.cos_two_mul]
    ring
  · simp [PiLp.inner_apply, Fin.sum_univ_four, Manifold.quatMul_apply_zero,
      Manifold.quatMul_apply_one,
      Manifold.quatMul_apply_two, Manifold.quatMul_apply_three, equatorChartMap_apply_zero,
          equatorChartMap_apply_one,
      equatorChartMap_apply_two, equatorChartMap_apply_three]
    rw [Real.sin_two_mul]
    ring

end Kuperberg
