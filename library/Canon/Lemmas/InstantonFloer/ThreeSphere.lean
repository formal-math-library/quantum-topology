/-
The three-sphere as a closed connected oriented three-manifold, with its great circle.
-/
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The three-sphere and its great circle

The unit sphere of `ℝ⁴`, with Mathlib's manifold structure, is a closed connected three-manifold.
Its standard orientation, outward normal first, is given here by chart signs: the sign at a point
is the sign of the volume form `(v₁, v₂, v₃) ↦ det (x, dι v₁, dι v₂, dι v₃)` on the frame of the
chart at that point, where `dι` is the differential of the inclusion into `ℝ⁴`.  The great circle
of the points whose last two coordinates vanish is run by the curve `t ↦ (cos t, sin t, 0, 0)`.
A tangent vector at one of its points is a combination of velocity vectors of curves in the
circle exactly when its image under `dι` has no component in the last two coordinate directions.

* `InstantonFloer.ThreeSphere.orientation`, `InstantonFloer.ThreeSphere.manifold`: the oriented
  three-sphere.
* `InstantonFloer.ThreeSphere.greatCircle`, `InstantonFloer.ThreeSphere.exists_greatCircle_eq`:
  the curve that runs through the great circle.
* `InstantonFloer.ThreeSphere.notMem_span_circle`, `InstantonFloer.ThreeSphere.mem_span_circle`:
  the vectors that are not, and that are, tangent to the great circle.
* `InstantonFloer.ThreeSphere.basepoint`, `InstantonFloer.ThreeSphere.normal`: the point
  `(1, 0, 0, 0)` and the tangent vector there with image `(0, 0, 1, 0)`.
* `InstantonFloer.ThreeSphere.velocity`: the velocity of the great circle.
-/

open Set Topology Filter Metric Module
open scoped Manifold ContDiff Real

noncomputable section

namespace InstantonFloer.ThreeSphere

/-- The value of the volume form of the three-sphere on the standard frame of the chart at a
point. -/
def volume (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  Manifold.sphereForm 3 x (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3)))

/-- The volume form of the three-sphere does not vanish on the standard frame of a chart. -/
theorem volume_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : volume x ≠ 0 :=
  AlternatingMap.apply_basis_ne_zero
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3)) :
      Basis _ ℝ (TangentSpace (𝓡 3) x)) _ (Manifold.sphereForm_ne_zero 3 x)

/-- The value of the volume form at `y` on the frame of the chart at `x` is the determinant of
the change of coordinates times its value on the frame of the chart at `y`. -/
theorem sphereForm_tangentCoordChange (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (Manifold.sphereForm 3 y fun i =>
      tangentCoordChange (𝓡 3) x y y (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3)) i)) =
      LinearMap.det (tangentCoordChange (𝓡 3) x y y :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) * volume y := by
  have h := AlternatingMap.eq_smul_basis_det
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3)) : Basis _ ℝ (TangentSpace (𝓡 3) y))
    (Manifold.sphereForm 3 y)
  have h1 := DFunLike.congr_fun h fun i =>
    tangentCoordChange (𝓡 3) x y y (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3)) i)
  have h2 := Basis.det_comp (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3)))
    (tangentCoordChange (𝓡 3) x y y : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3)))
  rw [Basis.det_self, mul_one] at h2
  exact h1.trans ((mul_comm (volume y) _).trans (congrArg (· * volume y) h2))

/-- The standard orientation of the three-sphere, outward normal first, by chart signs: the
sign at `x` is the sign of the volume form on the frame of the chart at `x`. -/
def orientation : HQFT.ManifoldOrientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  sign x := if 0 < volume x then 1 else -1
  eventually_coherent x := by
    have hcont := Manifold.continuousAt_sphereForm 3 x
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3)))
    have hval : (Manifold.sphereForm 3 x fun i => tangentCoordChange (𝓡 3) x x x
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3)) i)) = volume x :=
      congrArg (Manifold.sphereForm 3 x)
        (funext fun i => tangentCoordChange_self (mem_extChartAt_source x))
    have h0 : 0 < volume x * (Manifold.sphereForm 3 x fun i => tangentCoordChange (𝓡 3) x x x
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3)) i)) := by
      rw [hval]
      exact mul_self_pos.2 (volume_ne_zero x)
    have hpos : ∀ᶠ y in 𝓝 x, 0 < volume x * (Manifold.sphereForm 3 y fun i =>
        tangentCoordChange (𝓡 3) x y y (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3)) i)) :=
      (continuousAt_const.mul hcont).eventually (lt_mem_nhds h0)
    filter_upwards [hpos] with y hy
    rw [sphereForm_tangentCoordChange] at hy
    have hy0 := volume_ne_zero y
    have hx0 := volume_ne_zero x
    by_cases hx : 0 < volume x <;> by_cases hy' : 0 < volume y
    · simp only [hx, hy', if_true, mul_one, Units.val_one, Int.cast_one, one_mul]
      by_contra hd
      nlinarith [mul_pos hx hy', not_lt.1 hd]
    · simp only [hx, hy', if_true, if_false, one_mul, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, neg_mul]
      have hy'' : volume y < 0 := lt_of_le_of_ne (not_lt.1 hy') hy0
      by_contra hd
      nlinarith [mul_pos hx (neg_pos.2 hy''), not_lt.1 hd]
    · simp only [hx, hy', if_true, if_false, mul_one, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, neg_mul, one_mul]
      have hx'' : volume x < 0 := lt_of_le_of_ne (not_lt.1 hx) hx0
      by_contra hd
      nlinarith [mul_pos (neg_pos.2 hx'') hy', not_lt.1 hd]
    · simp only [hx, hy', if_false, neg_mul_neg, mul_one, Units.val_one, Int.cast_one, one_mul]
      have hx'' : volume x < 0 := lt_of_le_of_ne (not_lt.1 hx) hx0
      have hy'' : volume y < 0 := lt_of_le_of_ne (not_lt.1 hy') hy0
      by_contra hd
      nlinarith [mul_pos (neg_pos.2 hx'') (neg_pos.2 hy''), not_lt.1 hd]

/-- The three-sphere is connected. -/
theorem connectedSpace : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere
    (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)

/-- The unit sphere of `ℝ⁴`, compact, Hausdorff and connected, with its standard orientation,
as a closed connected oriented three-manifold. -/
def manifold : OrientedThreeManifold :=
  haveI := connectedSpace
  { Y := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    orientation := orientation }

/-- The points of the manifold are the points of the unit sphere of `ℝ⁴`. -/
theorem manifold_Y : manifold.Y = sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  rfl

/-- The great circle `t ↦ (cos t, sin t, 0, 0)`, as a curve in `ℝ⁴`. -/
def greatCurve (t : ℝ) : EuclideanSpace ℝ (Fin 4) := !₂[Real.cos t, Real.sin t, 0, 0]

/-- The great circle lies on the unit sphere. -/
theorem greatCurve_mem (t : ℝ) : greatCurve t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  change ‖Real.cos t‖ ^ 2 + ‖Real.sin t‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 1
  simp only [Real.norm_eq_abs, sq_abs, abs_zero]
  linarith [Real.cos_sq_add_sin_sq t]

/-- The great circle is a smooth curve in `ℝ⁴`. -/
theorem contDiff_greatCurve : ContDiff ℝ ∞ greatCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const
  · exact contDiff_const

/-- The velocity of the great circle. -/
theorem hasDerivAt_greatCurve (t : ℝ) :
    HasDerivAt greatCurve (!₂[-Real.sin t, Real.cos t, 0, 0] : EuclideanSpace ℝ (Fin 4)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)

/-- The great circle `t ↦ (cos t, sin t, 0, 0)`, as a curve on the three-sphere. -/
def greatCircle (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨greatCurve t, greatCurve_mem t⟩

/-- The great circle is a smooth curve on the three-sphere. -/
theorem contMDiff_greatCircle : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ greatCircle :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  Manifold.contMDiff_sphere_of_contDiff contDiff_greatCurve greatCurve_mem

/-- The curve `t ↦ (cos t, sin t, 0, 0)` runs in the great circle of the points whose last two
coordinates vanish. -/
theorem greatCircle_mem (t : ℝ) :
    greatCircle t ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} :=
  ⟨rfl, rfl⟩

/-- Every point of the great circle is a point `(cos t, sin t, 0, 0)`. -/
theorem exists_greatCircle_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0}) :
    ∃ t : ℝ, greatCircle t = x := by
  obtain ⟨h2, h3⟩ := hx
  have hn : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four, h2, h3] at hn
  simp only [Real.norm_eq_abs, sq_abs, abs_zero] at hn
  obtain ⟨t, hc, hs⟩ := Knot.exists_cos_eq_sin_eq
    (x := (x : EuclideanSpace ℝ (Fin 4)) 0) (y := (x : EuclideanSpace ℝ (Fin 4)) 1)
    (by linarith)
  refine ⟨t, Subtype.ext ?_⟩
  ext i
  fin_cases i
  · exact hc
  · exact hs
  · exact h2.symm
  · exact h3.symm

/-- A one-sided velocity vector of a curve on the three-sphere that runs in the great circle,
carried into `ℝ⁴` by the differential of the inclusion, has no component in the last two
coordinate directions. -/
theorem mfderiv_coe_apply_eq_zero {γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : γ '' Ici 0 ⊆ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0})
    (hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 3) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w))
    {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (γ 0) w) = 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hval : HasMFDerivAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (γ 0)
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (γ 0)) :=
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hproj : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      ((γ 0 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasMFDerivAt
  have hcomp := (hproj.comp (γ 0) hval).comp_hasMFDerivWithinAt 0 hd
  have hzero : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) ∘
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))) ∘ γ)
      (Ici 0) 0 (0 : ℝ →L[ℝ] ℝ) := by
    refine (hasMFDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hmem := hγ ⟨t, ht, rfl⟩
      rcases hi with rfl | rfl
      · exact hmem.1
      · exact hmem.2
    · have hmem := hγ ⟨0, self_mem_Ici, rfl⟩
      rcases hi with rfl | rfl
      · exact hmem.1
      · exact hmem.2
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Ici (0 : ℝ)) 0 :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  have heq := DFunLike.congr_fun (huniq.eq hcomp hzero) (1 : ℝ)
  have h1 : ((1 : ℝ →L[ℝ] ℝ).smulRight w) (1 : ℝ) = w := by simp
  change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (γ 0)
      (((1 : ℝ →L[ℝ] ℝ).smulRight w) (1 : ℝ))) = 0 at heq
  rwa [h1] at heq

/-- A vector with a component in one of the last two coordinate directions of `ℝ⁴`, after the
differential of the inclusion, is not a combination of one-sided velocity vectors of curves
that start at a given point of the three-sphere and run in the great circle. -/
theorem notMem_span_circle (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v : EuclideanSpace ℝ (Fin 3))
    (hv : (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          x v) ≠ 0 ∨
      (EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          x v) ≠ 0) :
    v ∉ Submodule.span ℝ {w : EuclideanSpace ℝ (Fin 3) |
      ∃ γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, γ 0 = x ∧
        γ '' Ici 0 ⊆ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∧
        HasMFDerivWithinAt 𝓘(ℝ) (𝓡 3) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} := by
  intro h
  have hle : Submodule.span ℝ {w : EuclideanSpace ℝ (Fin 3) |
      ∃ γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, γ 0 = x ∧
        γ '' Ici 0 ⊆ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∧
        HasMFDerivWithinAt 𝓘(ℝ) (𝓡 3) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} ≤
      LinearMap.ker ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp
          (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
            x)).toLinearMap ⊓
        LinearMap.ker ((EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp
          (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
            x)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨γ, rfl, hγ, hd⟩
    exact ⟨mfderiv_coe_apply_eq_zero hγ hd (Or.inl rfl),
      mfderiv_coe_apply_eq_zero hγ hd (Or.inr rfl)⟩
  have hmem := hle h
  rcases hv with hv | hv
  · exact hv hmem.1
  · exact hv hmem.2

/-- A vector of `ℝ⁴` orthogonal to a point of the three-sphere is the image of a tangent vector
at that point under the differential of the inclusion. -/
theorem exists_mfderiv_coe_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {u : EuclideanSpace ℝ (Fin 4)} (hu : inner ℝ (x : EuclideanSpace ℝ (Fin 4)) u = 0) :
    ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      x v = u := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : u ∈ (mvfderiv (𝓡 3)
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      x).range := by
    rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hu
  obtain ⟨v, hv⟩ := h
  exact ⟨v, hv⟩

/-- The point `(1, 0, 0, 0)` of the great circle. -/
def basepoint : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := greatCircle 0

/-- The coordinates of the base point. -/
theorem basepoint_coe :
    (basepoint : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp [basepoint, greatCircle, greatCurve]

/-- The base point lies on the great circle. -/
theorem basepoint_mem :
    basepoint ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} :=
  greatCircle_mem 0

/-- The third coordinate vector of `ℝ⁴` is orthogonal to the base point. -/
theorem inner_basepoint_single :
    inner ℝ (basepoint : EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 4)) = 0 := by
  rw [basepoint_coe, EuclideanSpace.inner_single_left]
  simp

/-- The tangent vector of the three-sphere at the base point `(1, 0, 0, 0)` that the
differential of the inclusion carries to the third coordinate vector `(0, 0, 1, 0)`. -/
def normal : EuclideanSpace ℝ (Fin 3) :=
  Classical.choose (exists_mfderiv_coe_eq basepoint inner_basepoint_single)

/-- The differential of the inclusion carries the vector `normal` to `(0, 0, 1, 0)`. -/
theorem mfderiv_coe_normal :
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      basepoint normal = EuclideanSpace.single 2 1 :=
  Classical.choose_spec (exists_mfderiv_coe_eq basepoint inner_basepoint_single)

/-- The vector `normal` is the only tangent vector at the base point that the differential of
the inclusion carries to `(0, 0, 1, 0)`. -/
theorem eq_normal_of_mfderiv_coe_eq {v : EuclideanSpace ℝ (Fin 3)}
    (hv : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      basepoint v = EuclideanSpace.single 2 1) : v = normal :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  Manifold.injective_mfderiv_coe_sphere basepoint (hv.trans mfderiv_coe_normal.symm)

/-- The velocity of the great circle at the time `t`, a tangent vector of the three-sphere at
the point `greatCircle t`. -/
def velocity (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) greatCircle t (1 : ℝ)

/-- The differential of the inclusion carries the velocity of the great circle at the time `t`
to the vector `(-sin t, cos t, 0, 0)`. -/
theorem mfderiv_coe_velocity (t : ℝ) :
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      (greatCircle t) (velocity t) =
      (!₂[-Real.sin t, Real.cos t, 0, 0] : EuclideanSpace ℝ (Fin 4)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := DFunLike.congr_fun (Manifold.mfderiv_coe_sphere_comp
    (contMDiff_greatCircle.mdifferentiableAt (by simp) :
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) greatCircle t)) (1 : ℝ)
  have h1 : fderiv ℝ (fun s => (greatCircle s : EuclideanSpace ℝ (Fin 4))) t 1 =
      (!₂[-Real.sin t, Real.cos t, 0, 0] : EuclideanSpace ℝ (Fin 4)) :=
    (fderiv_apply_one_eq_deriv).trans (hasDerivAt_greatCurve t).deriv
  exact h.symm.trans h1

/-- The velocity of the great circle is a one-sided velocity vector of a curve that runs in
the great circle. -/
theorem velocity_mem_span (t : ℝ) :
    velocity t ∈ Submodule.span ℝ {w : EuclideanSpace ℝ (Fin 3) |
      ∃ γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, γ 0 = greatCircle t ∧
        γ '' Ici 0 ⊆ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∧
        HasMFDerivWithinAt 𝓘(ℝ) (𝓡 3) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} := by
  refine Submodule.subset_span ⟨fun s => greatCircle (t + s), by simp, ?_, ?_⟩
  · rintro _ ⟨s, -, rfl⟩
    exact greatCircle_mem _
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) greatCircle ((fun s : ℝ => t + s) 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) greatCircle t) := by
      rw [show (fun s : ℝ => t + s) 0 = t from add_zero t]
      exact (contMDiff_greatCircle.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t + s) 0
        (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (0 : ℝ)).const_add t).hasMFDerivAt
    refine ((h1.comp 0 h2).hasMFDerivWithinAt (s := Ici 0)).congr_mfderiv ?_
    exact ContinuousLinearMap.ext_ring (one_smul ℝ (velocity t)).symm

/-- A tangent vector of the three-sphere at a point of the great circle whose image under the
differential of the inclusion has no component in the last two coordinate directions is a
multiple of the velocity of the great circle: a combination of one-sided velocity vectors of
curves that run in the great circle. -/
theorem mem_span_circle (t : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (h2 : (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (greatCircle t) v) = 0)
    (h3 : (EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (greatCircle t) v) = 0) :
    v ∈ Submodule.span ℝ {w : EuclideanSpace ℝ (Fin 3) |
      ∃ γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, γ 0 = greatCircle t ∧
        γ '' Ici 0 ⊆ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∧
        HasMFDerivWithinAt 𝓘(ℝ) (𝓡 3) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 4), mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      (greatCircle t) v = u := ⟨_, rfl⟩
  rw [hu] at h2 h3
  have horth : inner ℝ (greatCircle t : EuclideanSpace ℝ (Fin 4)) u = 0 := by
    have hmem : u ∈ (mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (greatCircle t)).range := ⟨v, hu⟩
    rwa [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
  have h0 : Real.cos t * u 0 + Real.sin t * u 1 = 0 := by
    have e : inner ℝ (greatCircle t : EuclideanSpace ℝ (Fin 4)) u =
        Real.cos t * u 0 + Real.sin t * u 1 := by
      simp [greatCircle, greatCurve, PiLp.inner_apply, Fin.sum_univ_four, mul_comm]
    rw [← e]
    exact horth
  have hkey : u = (-Real.sin t * u 0 + Real.cos t * u 1) •
      (!₂[-Real.sin t, Real.cos t, 0, 0] : EuclideanSpace ℝ (Fin 4)) := by
    ext i
    fin_cases i
    · change u 0 = (-Real.sin t * u 0 + Real.cos t * u 1) * -Real.sin t
      linear_combination (Real.cos t) * h0 - u 0 * Real.sin_sq_add_cos_sq t
    · change u 1 = (-Real.sin t * u 0 + Real.cos t * u 1) * Real.cos t
      linear_combination (Real.sin t) * h0 - u 1 * Real.sin_sq_add_cos_sq t
    · change u 2 = (-Real.sin t * u 0 + Real.cos t * u 1) * 0
      rw [mul_zero]
      exact h2
    · change u 3 = (-Real.sin t * u 0 + Real.cos t * u 1) * 0
      rw [mul_zero]
      exact h3
  have hv : v = (-Real.sin t * u 0 + Real.cos t * u 1) • velocity t :=
    Manifold.injective_mfderiv_coe_sphere (greatCircle t) (hu.trans (hkey.trans
      (((mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (greatCircle t)).map_smul (-Real.sin t * u 0 + Real.cos t * u 1) (velocity t)).trans
        (congrArg ((-Real.sin t * u 0 + Real.cos t * u 1) • ·)
          (mfderiv_coe_velocity t))).symm))
  rw [hv]
  exact Submodule.smul_mem _ _ (velocity_mem_span t)

end InstantonFloer.ThreeSphere
