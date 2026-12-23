/-
The Wess–Zumino integral of a latitude sphere of `SU(2)`.
-/
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionWessZumino
import Canon.Lemmas.Manifold.SphereTriangulationClass
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A latitude sphere of `SU(2)` and the ball that it bounds

For an angle `a` the map `u ↦ cos a + sin a · u` embeds the two-sphere in the unit quaternions as
a sphere of latitude. The boundary of a tetrahedron, projected radially, gives a smooth
fundamental cycle of the sphere, and the map `y ↦ cos θ + sin θ · y / ‖y‖` of the tetrahedron,
with a smooth radial angle `θ` that is `0` near the centre and `a` near the faces, is a smooth
simplex bounded by the image of the cycle. The integral of the three-form over it is
`-(a - sin a cos a) / π`.

## Main definitions

* `Quaternion.latitudeMap a`: the map of the sphere.
* `Quaternion.sphereCycle`: the fundamental cycle.
* `Quaternion.latitudeBall a`: the simplex.

## Main results

* `Quaternion.isFundamentalCycle_sphereCycle`: the cycle is fundamental.
* `Quaternion.chainBoundary_latitudeBall`: the boundary of the simplex.
* `Quaternion.chainIntegral_latitudeBall`: the value of the integral.
-/

open Metric MeasureTheory RadialCone Set Filter
open scoped Quaternion Manifold ContDiff Real Topology RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Quaternion

attribute [local instance] fact_finrank_eq_three_add_one lieGroup_infty_unitSphere

/-- The coordinates of a vertex combination of the tetrahedron. -/
theorem simplexPoint_two_apply (b : Fin 4 → ℝ) (k : Fin 3) :
    Manifold.simplexPoint 2 b k = b k.succ - b 0 := by
  rw [Manifold.simplexPoint_apply]
  fin_cases k <;>
    simp [Fin.sum_univ_succ, Manifold.simplexVertex] <;> ring

/-- A point of the tetrahedron near the centre has positive barycentric coordinates. -/
theorem pos_of_norm_simplexPoint_le {b : Fin 4 → ℝ} (hb : ∑ i, b i = 1)
    (h : ‖Manifold.simplexPoint 2 b‖ ^ 2 ≤ 1 / 16) (i : Fin 4) : 0 < b i := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs, simplexPoint_two_apply] at h
  rw [Fin.sum_univ_four] at hb
  have e0 : (Fin.succ 0 : Fin 4) = 1 := rfl
  have e1 : (Fin.succ 1 : Fin 4) = 2 := rfl
  have e2 : (Fin.succ 2 : Fin 4) = 3 := rfl
  rw [e0, e1, e2] at h
  set x := b 1 - b 0
  set y := b 2 - b 0
  set z := b 3 - b 0
  fin_cases i
  · show 0 < b 0
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  · show 0 < b 1
    nlinarith [sq_nonneg (x + 3 * y), sq_nonneg (y - z), sq_nonneg (x + 3 * z)]
  · show 0 < b 2
    nlinarith [sq_nonneg (y + 3 * x), sq_nonneg (x - z), sq_nonneg (y + 3 * z)]
  · show 0 < b 3
    nlinarith [sq_nonneg (z + 3 * y), sq_nonneg (y - x), sq_nonneg (z + 3 * x)]

/-- A point of a face of the tetrahedron is away from the centre. -/
theorem norm_simplexPoint_face (j : Fin 4) (t : stdSimplex ℝ (Fin 3)) :
    1 / 16 < ‖Manifold.simplexPoint 2 (stdSimplex.map j.succAbove t).1‖ ^ 2 := by
  by_contra h
  push Not at h
  have hp := pos_of_norm_simplexPoint_le (stdSimplex.map j.succAbove t).2.2 h j
  refine hp.ne' ?_
  show FunOnFinite.linearMap ℝ ℝ j.succAbove t.1 j = 0
  rw [FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  exact absurd (Finset.mem_filter.1 hx).2 (Fin.succAbove_ne j x)

/-- The point of a face of the tetrahedron is not the centre. -/
theorem simplexPoint_face_ne_zero (j : Fin 4) (t : stdSimplex ℝ (Fin 3)) :
    Manifold.simplexPoint 2 (stdSimplex.map j.succAbove t).1 ≠ 0 := fun h => by
  have := norm_simplexPoint_face j t
  rw [h, norm_zero] at this
  norm_num at this

/-- A face of the tetrahedron projected radially to the sphere. -/
def sphereFace (j : Fin 4) : Manifold.SmoothSimplex (𝓡 2)
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 :=
  ⟨fun t => Manifold.sphereTriangulationMap 2 (stdSimplex.map j.succAbove t).1,
    ⟨(Manifold.simplexPoint 2 ∘ FunOnFinite.linearMap ℝ ℝ j.succAbove) ⁻¹' {y | y ≠ 0},
      Manifold.sphereTriangulationMap 2 ∘ FunOnFinite.linearMap ℝ ℝ j.succAbove,
      isOpen_ne.preimage ((Manifold.simplexPoint 2).continuous.comp
        (FunOnFinite.continuous_linearMap ℝ ℝ j.succAbove)),
      fun x hx => simplexPoint_face_ne_zero j ⟨x, hx⟩,
      Manifold.contMDiffOn_sphereTriangulationMap.comp (LinearMap.toContinuousLinearMap
        (FunOnFinite.linearMap ℝ ℝ j.succAbove)).contMDiff.contMDiffOn fun _ hy => hy,
      fun _ => rfl⟩⟩

/-- The boundary of the tetrahedron as a smooth chain of the sphere. -/
def sphereCycle : Manifold.SmoothSimplex (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 →₀ ℤ :=
  ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • Finsupp.single (sphereFace j) 1

/-- The boundary of the tetrahedron is a fundamental cycle of the sphere. -/
theorem isFundamentalCycle_sphereCycle :
    Manifold.IsFundamentalCycle (Manifold.sphereOrientation 2)
      (Manifold.toSingularChain 2 sphereCycle) := by
  have h := Manifold.isFundamentalCycle_sphereBoundaryChain 2 (Manifold.surrounds_simplexVertex 2)
    (by rw [Manifold.det_simplexVertex_comp_succAbove_zero]; exact one_pos)
  rw [AlgebraicTopology.sphereBoundaryChain_eq_sum _
    (Manifold.toMap_affSimplex_simplexVertex_ne_zero 2)] at h
  convert h using 1
  rw [sphereCycle, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Manifold.toSingularChain_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  congr 1
  refine SingularSimplex.ext_toMap fun t => Subtype.ext ?_
  rw [AlgebraicTopology.toMap_radialSimplex, AlgebraicTopology.toMap_affSimplex]
  refine (congrArg Subtype.val ((sphereFace j).toSingular_apply t)).trans ?_
  have e : Manifold.simplexPoint 2 (stdSimplex.map j.succAbove t).1 =
      ∑ i, (t : Fin 3 → ℝ) i • (Manifold.simplexVertex 2 ∘ j.succAbove) i := by
    rw [Manifold.simplexPoint_apply]
    show ∑ i, FunOnFinite.linearMap ℝ ℝ j.succAbove t.1 i • Manifold.simplexVertex 2 i = _
    simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_).trans
      (Finset.sum_fiberwise Finset.univ j.succAbove _)
    rw [← (Finset.mem_filter.1 hk).2]
    rfl
  exact (Manifold.coe_sphereTriangulationMap (simplexPoint_face_ne_zero j t)).trans (by rw [e])

/-- The angle as a function of the distance from the centre. -/
def radialAngle (a r : ℝ) : ℝ := a * Real.smoothTransition (32 * r ^ 2 - 1)

/-- The angle is smooth. -/
theorem contDiff_radialAngle (a : ℝ) : ContDiff ℝ ∞ (radialAngle a) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const))

/-- The angle is zero near the centre. -/
theorem radialAngle_eq_zero {a r : ℝ} (h : 32 * r ^ 2 ≤ 1) : radialAngle a r = 0 := by
  rw [radialAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The angle is constant near the faces. -/
theorem radialAngle_eq {a r : ℝ} (h : 1 / 16 ≤ r ^ 2) : radialAngle a r = a := by
  rw [radialAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The quaternion `cos θ + sin θ · y / ‖y‖`. -/
def ballMap (a : ℝ) (y : (EuclideanSpace ℝ (Fin 3))) : ℍ[ℝ] :=
  Real.cos (radialAngle a ‖y‖) • 1 + (Real.sin (radialAngle a ‖y‖) / ‖y‖) • ofEuclidean y

/-- The components of `ofEuclidean`. -/
theorem ofEuclidean_components (y : (EuclideanSpace ℝ (Fin 3))) :
    ofEuclidean y = ofIm (y 0) (y 1) (y 2) :=
  rfl

/-- The value of `ballMap` has norm one. -/
theorem norm_ballMap (a : ℝ) (y : (EuclideanSpace ℝ (Fin 3))) : ‖ballMap a y‖ = 1 := by
  have hq : normSq (ballMap a y) = Real.cos (radialAngle a ‖y‖) ^ 2 +
      (Real.sin (radialAngle a ‖y‖) / ‖y‖) ^ 2 * ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [ballMap, Quaternion.normSq_def', ofEuclidean_components]
    ring
  have h1 : normSq (ballMap a y) = 1 := by
    rw [hq]
    rcases eq_or_ne ‖y‖ 0 with h | h
    · rw [h, radialAngle_eq_zero (by norm_num)]
      simp
    · field_simp
      exact Real.cos_sq_add_sin_sq _
  rw [Quaternion.normSq_eq_norm_mul_self] at h1
  nlinarith [norm_nonneg (ballMap a y)]

/-- The map of the ball is smooth. -/
theorem contDiff_ballMap (a : ℝ) : ContDiff ℝ ∞ (ballMap a) := by
  have hθ : ContDiff ℝ ∞ fun y : (EuclideanSpace ℝ (Fin 3)) => radialAngle a ‖y‖ := by
    show ContDiff ℝ ∞ fun y : (EuclideanSpace ℝ (Fin 3)) => a * Real.smoothTransition
        (32 * ‖y‖ ^ 2 - 1)
    exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const))
  have hs : ContDiff ℝ ∞ fun y : (EuclideanSpace ℝ (Fin 3)) => Real.sin (radialAngle a ‖y‖) / ‖y‖
      := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    rcases eq_or_ne y 0 with rfl | hy
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (f := fun z : (EuclideanSpace ℝ (Fin 3)) => 32 * ‖z‖ ^ 2)
          (by fun_prop)
        (continuous_const (y := (1 : ℝ)))).mem_nhds
          (by norm_num : (32 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 < 1)] with z hz
      rw [radialAngle_eq_zero (le_of_lt hz), Real.sin_zero, zero_div]
    · exact (Real.contDiff_sin.comp hθ).contDiffAt.div (contDiffAt_norm ℝ hy)
        (norm_ne_zero_iff.2 hy)
  exact ((Real.contDiff_cos.comp hθ).smul contDiff_const).add (hs.smul ofEuclidean.contDiff)

/-- The map of the sphere to the latitude sphere of angle `a`. -/
def latitudeMap (a : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : ℍ[ℝ]) 1 :=
  Set.codRestrict
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      Real.cos a • (1 : ℍ[ℝ]) + Real.sin a • ofEuclidean (u : EuclideanSpace ℝ (Fin 3)))
    (sphere (0 : ℍ[ℝ]) 1)
    fun u => by
      have hu : ‖(u : (EuclideanSpace ℝ (Fin 3)))‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.1 u.2]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hu
      simp only [Real.norm_eq_abs, sq_abs] at hu
      have h1 : normSq (Real.cos a • (1 : ℍ[ℝ]) + Real.sin a • ofEuclidean
          (u : (EuclideanSpace ℝ (Fin 3)))) = 1 := by
        simp [Quaternion.normSq_def', ofEuclidean_components]
        nlinarith [Real.cos_sq_add_sin_sq a]
      rw [Quaternion.normSq_eq_norm_mul_self] at h1
      rw [mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg (Real.cos a • (1 : ℍ[ℝ]) + Real.sin a • ofEuclidean
          (u : (EuclideanSpace ℝ (Fin 3))))]

/-- The map of the sphere is smooth. -/
theorem contMDiff_latitudeMap (a : ℝ) : ContMDiff (𝓡 2) (𝓡 3) ∞ (latitudeMap a) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  refine ContMDiff.codRestrict_sphere ?_ _
  exact (contDiff_const.add (ofEuclidean.contDiff.const_smul (Real.sin a))).contMDiff.comp
    contMDiff_coe_sphere

/-- The tetrahedron mapped to the unit quaternions. -/
def latitudeBall (a : ℝ) : Manifold.SmoothSimplex (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 3 :=
  ⟨fun b => ⟨ballMap a (Manifold.simplexPoint 2 b.1),
      mem_sphere_zero_iff_norm.2 (norm_ballMap a _)⟩,
    ⟨univ, Set.codRestrict (fun b => ballMap a (Manifold.simplexPoint 2 b)) _
      fun _ => mem_sphere_zero_iff_norm.2 (norm_ballMap a _),
      isOpen_univ, subset_univ _,
      (ContMDiff.codRestrict_sphere
        ((contDiff_ballMap a).comp (Manifold.simplexPoint 2).contDiff).contMDiff _).contMDiffOn,
      fun _ => rfl⟩⟩

/-- The boundary of the tetrahedron in `SU(2)` is the image of the fundamental cycle. -/
theorem chainBoundary_latitudeBall (a : ℝ) :
    Manifold.chainBoundary 2 (Finsupp.single (latitudeBall a) 1) =
      Manifold.pushChain (contMDiff_latitudeMap a) 2 sphereCycle := by
  rw [Manifold.chainBoundary_single, sphereCycle, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Manifold.pushChain_single]
  congr 2
  refine Subtype.ext (funext fun t => Subtype.ext ?_)
  let y := Manifold.simplexPoint 2 (stdSimplex.map j.succAbove t).1
  show ballMap a y = Real.cos a • (1 : ℍ[ℝ]) + Real.sin a • ofEuclidean
    (Manifold.sphereTriangulationMap 2 (stdSimplex.map j.succAbove t).1 :
        (EuclideanSpace ℝ (Fin 3)))
  rw [Manifold.coe_sphereTriangulationMap (simplexPoint_face_ne_zero j t), ballMap,
    radialAngle_eq (norm_simplexPoint_face j t).le, map_smul, smul_smul, div_eq_mul_inv]

/-- The determinant of a radial map. -/
theorem detForm_radial (C s k m : ℝ) (y : Fin 3 → ℝ) :
    detForm (Matrix.vecCons ![C, s * y 0, s * y 1, s * y 2] fun j =>
      ![m * y j, k * y j * y 0 + (if j = 0 then s else 0),
        k * y j * y 1 + (if j = 1 then s else 0), k * y j * y 2 + (if j = 2 then s else 0)]) =
      C * s ^ 2 * (s + k * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) -
        s ^ 3 * m * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
  rw [detForm_apply, Module.Basis.det_apply, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Module.Basis.toMatrix_apply, Fin.succAbove]
  ring

/-- The coordinates of the derivative of a radial map along a basis vector. -/
theorem coordinates_radial (A B s : ℝ) (y : (EuclideanSpace ℝ (Fin 3))) (j : Fin 3) :
    coordinates (A • (1 : ℍ[ℝ]) + (s • ofEuclidean (EuclideanSpace.single j 1) +
      B • ofEuclidean y)) = ![A, B * y 0 + (if j = 0 then s else 0),
        B * y 1 + (if j = 1 then s else 0), B * y 2 + (if j = 2 then s else 0)] := by
  funext l
  fin_cases l <;> fin_cases j <;>
    simp [coordinates, linearIsometryEquivTuple_apply, ofEuclidean_components, add_comm]

/-- The density of the volume form along the map of the ball. -/
def ballDensity (a : ℝ) (y : (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  detForm (Matrix.vecCons (coordinates (ballMap a y)) fun j =>
    coordinates (fderiv ℝ (ballMap a) y (EuclideanSpace.single j 1)))

/-- The radial profile of the density. -/
def densityProfile (a r : ℝ) : ℝ :=
  deriv (radialAngle a) r * Real.sin (radialAngle a r) ^ 2 / r ^ 2

/-- The density is radial. -/
theorem ballDensity_eq (a : ℝ) (y : (EuclideanSpace ℝ (Fin 3))) : ballDensity a y = densityProfile
    a ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · have he : ballMap a =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] fun _ => (1 : ℍ[ℝ]) := by
      filter_upwards [(isOpen_lt (f := fun z : (EuclideanSpace ℝ (Fin 3)) => 32 * ‖z‖ ^ 2)
          (by fun_prop)
        (continuous_const (y := (1 : ℝ)))).mem_nhds
          (by norm_num : (32 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 < 1)] with z hz
      simp [ballMap, radialAngle_eq_zero (le_of_lt hz)]
    have h0 : (fun j => coordinates (fderiv ℝ (ballMap a) (0 : EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace.single j 1))) = (0 : Fin 3 → Fin 4 → ℝ) := by
      funext j
      rw [he.fderiv_eq]
      simp
    rw [ballDensity, h0, norm_zero, densityProfile]
    rw [detForm.map_coord_zero (1 : Fin 4) rfl]
    simp
  · have hr : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    set r := ‖y‖ with hrdef
    have hn : HasFDerivAt (fun z : (EuclideanSpace ℝ (Fin 3)) => ‖z‖) (r⁻¹ • innerSL ℝ y) y := by
      have h1 := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (by positivity)
      simp only [Real.sqrt_sq (norm_nonneg _)] at h1
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      show 1 / (2 * ‖y‖) * ((2 : ℕ) • ⟪y, v⟫) = r⁻¹ * ⟪y, v⟫
      rw [nsmul_eq_mul, hrdef]
      push_cast
      field_simp
    have hΘ : HasDerivAt (radialAngle a) (deriv (radialAngle a) r) r :=
      (((contDiff_radialAngle a).differentiable (by simp)) r).hasDerivAt
    set Θ := radialAngle a r
    set D := deriv (radialAngle a) r
    have hC : HasFDerivAt (fun z : (EuclideanSpace ℝ (Fin 3)) => Real.cos (radialAngle a ‖z‖))
        ((-Real.sin Θ * D) • (r⁻¹ • innerSL ℝ y)) y :=
      by
        have h := hΘ.cos.comp_hasFDerivAt y hn
        exact h
    have hS : HasFDerivAt (fun z : (EuclideanSpace ℝ (Fin 3)) => Real.sin (radialAngle a ‖z‖) / ‖z‖)
        (((Real.cos Θ * D * r - Real.sin Θ) / r ^ 2) • (r⁻¹ • innerSL ℝ y)) y := by
      have h := (hΘ.sin.div (hasDerivAt_id' r) hr).comp_hasFDerivAt y hn
      simp only [mul_one] at h
      exact h
    have hb : HasFDerivAt (ballMap a) _ y :=
      (hC.smul_const (1 : ℍ[ℝ])).add (hS.smul ofEuclidean.hasFDerivAt)
    set m := -Real.sin Θ * D * r⁻¹
    set s := Real.sin Θ / r
    set k := (Real.cos Θ * D * r - Real.sin Θ) / r ^ 2 * r⁻¹
    have hcol : ∀ j : Fin 3, coordinates (fderiv ℝ (ballMap a) y (EuclideanSpace.single j 1)) =
        ![m * y j, k * y j * y 0 + (if j = 0 then s else 0),
          k * y j * y 1 + (if j = 1 then s else 0),
          k * y j * y 2 + (if j = 2 then s else 0)] := fun j => by
      have hi : ⟪y, EuclideanSpace.single j (1 : ℝ)⟫ = y j := by
        simp [EuclideanSpace.inner_single_right]
      rw [← coordinates_radial, hb.fderiv]
      refine congrArg coordinates ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, hi, smul_eq_mul, m, k]
      congr 2
      · ring
      · congr 1
        ring
    have hpos : coordinates (ballMap a y) = ![Real.cos Θ, s * y 0, s * y 1, s * y 2] := by
      funext l
      fin_cases l <;>
        simp [coordinates, linearIsometryEquivTuple_apply, ofEuclidean_components, ballMap, s,
          Θ, ← hrdef]
    have hq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = r ^ 2 := by
      rw [hrdef, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    rw [ballDensity, hpos]
    simp only [hcol]
    rw [detForm_radial, hq, densityProfile]
    show Real.cos Θ * s ^ 2 * (s + k * r ^ 2) - s ^ 3 * m * r ^ 2 = D * Real.sin Θ ^ 2 / r ^ 2
    simp only [s, k, m]
    field_simp
    linear_combination D * Real.sin Θ ^ 2 * r * Real.cos_sq_add_sin_sq Θ

/-- The density vanishes away from the centre. -/
theorem densityProfile_eq_zero {a r : ℝ} (h : 1 / 16 < r ^ 2) : densityProfile a r = 0 := by
  have he : radialAngle a =ᶠ[𝓝 r] fun _ => a := by
    filter_upwards [(isOpen_lt (f := fun _ : ℝ => (1 / 16 : ℝ)) continuous_const
      (continuous_pow 2)).mem_nhds h] with z hz
    exact radialAngle_eq (le_of_lt hz)
  rw [densityProfile, he.deriv_eq, deriv_const, zero_mul, zero_div]

/-- The integral of the radial profile over space. -/
theorem integral_densityProfile (a : ℝ) :
    ∫ y : (EuclideanSpace ℝ (Fin 3)), densityProfile a ‖y‖ = 2 * π * (a - Real.sin a * Real.cos a)
        := by
  rw [integral_fun_norm_addHaar, finrank_euclideanSpace_fin, measureReal_def,
    EuclideanSpace.volume_ball_fin_three]
  have he : ∀ r ∈ Ioi (0 : ℝ), r ^ (3 - 1) • densityProfile a r =
      (Ioc (0 : ℝ) 1).indicator
        (fun r => deriv (radialAngle a) r * Real.sin (radialAngle a r) ^ 2) r := fun r hr => by
    have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
    by_cases h1 : r ≤ 1
    · rw [indicator_of_mem (show r ∈ Ioc (0 : ℝ) 1 from ⟨hr, h1⟩), densityProfile, smul_eq_mul]
      field_simp
      ring
    · rw [indicator_of_notMem fun h => h1 h.2, densityProfile_eq_zero (by nlinarith), smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.2 (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0),
    ← intervalIntegral.integral_of_le zero_le_one]
  have hG : ∀ r : ℝ, HasDerivAt (fun r => (radialAngle a r -
      Real.sin (radialAngle a r) * Real.cos (radialAngle a r)) / 2)
      (deriv (radialAngle a) r * Real.sin (radialAngle a r) ^ 2) r := fun r => by
    have h := (((contDiff_radialAngle a).differentiable (by simp)) r).hasDerivAt
    refine ((h.fun_sub (h.sin.fun_mul h.cos)).div_const 2).congr_deriv ?_
    linear_combination -(deriv (radialAngle a) r / 2) * Real.cos_sq_add_sin_sq (radialAngle a r)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hG r)
      ((((contDiff_radialAngle a).continuous_deriv (by simp)).mul
        ((Real.continuous_sin.comp (contDiff_radialAngle a).continuous).pow 2)).intervalIntegrable
        _ _), radialAngle_eq (by norm_num), radialAngle_eq_zero (by norm_num)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul, nsmul_eq_mul, Real.sin_zero]
  push_cast
  ring

/-- The linear part of the barycentric parametrisation of the tetrahedron. -/
def tetrahedronMap : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
  Matrix.toLin' !![(2 : ℝ), 1, 1; 1, 2, 1; 1, 1, 2]

/-- The barycentric parametrisation of the tetrahedron. -/
def tetrahedronPoint (x : Fin 3 → ℝ) : (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.simplexPoint 2 (Fin.cons (1 - ∑ j, x j) x)

/-- The parametrisation is affine. -/
theorem tetrahedronPoint_eq (x : Fin 3 → ℝ) :
    tetrahedronPoint x = WithLp.toLp 2 (tetrahedronMap x + fun _ => (-1 : ℝ)) := by
  ext k
  rw [tetrahedronPoint, simplexPoint_two_apply, Fin.cons_succ, Fin.cons_zero]
  fin_cases k <;>
    simp [tetrahedronMap, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- The determinant of the linear part is four. -/
theorem det_tetrahedronMap : LinearMap.det tetrahedronMap = 4 := by
  rw [tetrahedronMap, LinearMap.det_toLin', Matrix.det_fin_three]
  simp
  norm_num

/-- The integral of the density over the tetrahedron. -/
theorem setIntegral_ballDensity (a : ℝ) :
    ∫ x in Manifold.affineSimplex 3, 4 * ballDensity a (tetrahedronPoint x) =
      2 * π * (a - Real.sin a * Real.cos a) := by
  have hz : ∀ x, x ∉ Manifold.affineSimplex 3 →
      4 * ballDensity a (tetrahedronPoint x) = 0 := fun x hx => by
    rw [ballDensity_eq, densityProfile_eq_zero, mul_zero]
    by_contra h
    push Not at h
    have hp := pos_of_norm_simplexPoint_le (b := Fin.cons (1 - ∑ j, x j) x)
      (by simp [Fin.sum_univ_succ (n := 3)]) h
    exact hx ⟨fun j => by simpa using (hp j.succ).le, by simpa using (hp 0).le⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_const_mul]
  let e : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := (LinearEquiv.ofIsUnitDet (f := tetrahedronMap)
    (v := Pi.basisFun ℝ (Fin 3)) (v' := Pi.basisFun ℝ (Fin 3)) (by
      rw [LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)) tetrahedronMap,
        det_tetrahedronMap]
      exact isUnit_iff_ne_zero.2 four_ne_zero)).toContinuousLinearEquiv.toHomeomorph
  have h1 : ∀ f : (Fin 3 → ℝ) → ℝ, ∫ x, f (tetrahedronMap x) = (1 / 4) * ∫ y, f y := fun f => by
    have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := tetrahedronMap)
      (by rw [det_tetrahedronMap]; norm_num)
    have h := e.measurableEmbedding.integral_map (μ := volume) f
    have he : ⇑e = ⇑tetrahedronMap := rfl
    rw [he, hmap, integral_smul_measure, det_tetrahedronMap,
      ENNReal.toReal_ofReal (abs_nonneg _)] at h
    rw [← h]
    norm_num
  simp only [ballDensity_eq, tetrahedronPoint_eq]
  rw [h1 fun y => densityProfile a ‖WithLp.toLp 2 (y + fun _ => (-1 : ℝ))‖,
    integral_add_right_eq_self (fun y => densityProfile a ‖WithLp.toLp 2 y‖)]
  have h2 := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding fun y => densityProfile a ‖y‖
  rw [h2, integral_densityProfile]
  ring

/-- **The integral over the ball**: it is `-(a - sin a cos a) / π`. -/
theorem chainIntegral_latitudeBall (a : ℝ) :
    Manifold.chainIntegral (𝓡 3) unitTrace.wessZuminoThreeForm
      (Finsupp.single (latitudeBall a) 1) = -((a - Real.sin a * Real.cos a) / π) := by
  rw [wessZuminoThreeForm_unitTrace, Manifold.chainIntegral_const_smul,
    Manifold.chainIntegral_single, Int.cast_one, one_mul]
  let g : (Fin 3 → ℝ) → sphere (0 : ℍ[ℝ]) 1 := Set.codRestrict
    (fun x => ballMap a (tetrahedronPoint x)) _
      fun x => mem_sphere_zero_iff_norm.2 (norm_ballMap a _)
  have hT : ContDiff ℝ ∞ tetrahedronPoint :=
    (Manifold.simplexPoint 2).contDiff.comp (AffineSimplex.contDiff_cons 3)
  have hg : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ g :=
    ContMDiff.codRestrict_sphere ((contDiff_ballMap a).comp hT).contMDiff _
  have hval : ∀ x ∈ Manifold.affineSimplex 3, (latitudeBall a).affine (𝓡 3) x = g x := fun x hx =>
    Subtype.ext (congrArg Subtype.val (Manifold.SmoothSimplex.affine_of_mem _ hx))
  have hint : (latitudeBall a).integral (𝓡 3)
      (Manifold.pullback (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) sphereCoordinates
        (Manifold.coordForm sphereForm)) =
      ∫ x in Manifold.affineSimplex 3, 4 * ballDensity a (tetrahedronPoint x) := by
    refine setIntegral_congr_fun (AffineSimplex.isClosed 3).measurableSet fun x hx => ?_
    refine ((latitudeBall a).integrand_eq _ isOpen_univ (subset_univ _) hg.contMDiffOn hval
      hx).trans ?_
    have hd := mfderiv_comp x ((contMDiff_sphereCoordinates (g x)).mdifferentiableAt (by simp))
      ((hg x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    let L : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (Fin 4 → ℝ) :=
      coordinates.comp (fderiv ℝ (ballMap a) (tetrahedronPoint x))
    let emb : (Fin 3 → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap)
    let A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap tetrahedronMap
    have hTd : HasFDerivAt tetrahedronPoint (emb.comp A) x := by
      rw [show tetrahedronPoint = fun x => emb (A x + fun _ => (-1 : ℝ)) from
        funext tetrahedronPoint_eq]
      exact emb.hasFDerivAt.comp x (A.hasFDerivAt.add_const _)
    have hcomp : HasFDerivAt (sphereCoordinates ∘ g) (L.comp (emb.comp A)) x :=
      (coordinates.hasFDerivAt.comp (tetrahedronPoint x)
        (((contDiff_ballMap a).differentiable (by simp)) _).hasFDerivAt).comp x hTd
    let μ : (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ :=
      ((sphereForm (coordinates (ballMap a (tetrahedronPoint x)))).compContinuousLinearMap
        (L.comp emb))
    show sphereForm (sphereCoordinates (g x)) (fun j =>
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) sphereCoordinates (g x)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g x (Pi.single j 1))) = _
    have hcols : (fun j => mfderiv (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) sphereCoordinates (g x)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g x (Pi.single j 1))) =
        fun j => L (emb (tetrahedronMap (Pi.single j 1))) := funext fun j => by
      refine (congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) => T (Pi.single j 1)) hd).symm.trans
        ?_
      rw [hcomp.fderiv]
      rfl
    refine (congrArg (sphereForm (sphereCoordinates (g x))) hcols).trans ?_
    have h := DFunLike.congr_fun (μ.toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin 3)))
      fun j => tetrahedronMap (Pi.single j 1)
    have hbd : (Pi.basisFun ℝ (Fin 3)).det (fun j => tetrahedronMap (Pi.single j 1)) = 4 := by
      have h2 := (Pi.basisFun ℝ (Fin 3)).det_comp tetrahedronMap (Pi.basisFun ℝ (Fin 3))
      rw [Module.Basis.det_self, mul_one, det_tetrahedronMap] at h2
      rw [← h2]
      congr 1
      funext j
      simp
    simp only [AlternatingMap.smul_apply, ContinuousAlternatingMap.coe_toAlternatingMap,
      smul_eq_mul, hbd] at h
    rw [mul_comm]
    refine Eq.trans h (congrArg (· * (4 : ℝ)) ?_)
    show μ ⇑(Pi.basisFun ℝ (Fin 3)) = _
    show sphereForm _ (fun j => L (emb (Pi.basisFun ℝ (Fin 3) j))) = _
    refine congrArg (sphereForm _) (funext fun j => congrArg L ?_)
    rw [Pi.basisFun_apply]
    rfl
  rw [hint, setIntegral_ballDensity]
  field_simp

end Quaternion
