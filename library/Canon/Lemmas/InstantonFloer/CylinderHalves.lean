/-
The two halves of the cylinder over a closed manifold.
-/
import Canon.Lemmas.InstantonFloer.CylinderSign
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The two halves of the cylinder

The cylinder `[0, 1] × Y` over a closed oriented manifold is the union of two copies of itself:
the first copy goes onto the lower half `[0, 1/2] × Y` by `(t, y) ↦ (t / 2, y)`, the second onto
the upper half `[1/2, 1] × Y` by `(t, y) ↦ ((1 + t) / 2, y)`.

* `InstantonFloer.OrientedCylinder.affineMap a c`: the map `(t, y) ↦ (a + c * t, y)` of the
  cylinder; for `c > 0` it is a smooth closed embedding with injective differential that
  preserves the orientation by chart signs.
* `InstantonFloer.OrientedCylinder.lowerHalf`, `InstantonFloer.OrientedCylinder.upperHalf`: the
  two halves; each is a smooth closed embedding with injective differentials that preserves the
  orientation, they cover the cylinder and meet in the middle slice.
* `InstantonFloer.OrientedCylinder.lowerHalf_ends_inl`,
  `InstantonFloer.OrientedCylinder.lowerHalf_ends_inr`,
  `InstantonFloer.OrientedCylinder.upperHalf_ends_inr`,
  `InstantonFloer.OrientedCylinder.range_lowerHalf_inter_range_upperHalf_ends`: the two halves
  and the two ends of the cylinder bordism.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer

namespace OrientedCylinder

/-! ### The preferred charts of the segment -/

namespace IntervalOverPoint

/-- The sign with which the preferred chart at a point of the segment sees the direction of
increasing parameter. -/
def chartSign (t : Icc (0 : ℝ) 1) : ℝ :=
  if (t : ℝ) < 1 then 1 else -1

/-- The chart sign squares to one. -/
theorem chartSign_mul_self (t : Icc (0 : ℝ) 1) : chartSign t * chartSign t = 1 := by
  unfold chartSign
  split_ifs <;> norm_num

/-- The chart sign is not zero. -/
theorem chartSign_ne_zero (t : Icc (0 : ℝ) 1) : chartSign t ≠ 0 := by
  unfold chartSign
  split_ifs <;> norm_num

/-- The preferred chart at a point of the segment, in terms of the chart sign. -/
theorem extChartAt_apply (t q : Icc (0 : ℝ) 1) :
    WithLp.ofLp (extChartAt (𝓡∂ 1) t q) 0 =
      chartSign t * (q : ℝ) + (1 - chartSign t) / 2 := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  by_cases h : (t : ℝ) < 1
  · have e : chartAt (EuclideanHalfSpace 1) t = IccLeftChart 0 1 := by
      change (if (t : ℝ) < 1 then IccLeftChart 0 1 else IccRightChart 0 1) = _
      exact if_pos h
    have h1 : WithLp.ofLp (extChartAt (𝓡∂ 1) t q) 0 = (q : ℝ) - 0 := by
      change WithLp.ofLp (chartAt (EuclideanHalfSpace 1) t q).val 0 = _
      rw [e]
      rfl
    have hs : chartSign t = 1 := if_pos h
    refine h1.trans ?_
    rw [hs]
    ring
  · have e : chartAt (EuclideanHalfSpace 1) t = IccRightChart 0 1 := by
      change (if (t : ℝ) < 1 then IccLeftChart 0 1 else IccRightChart 0 1) = _
      exact if_neg h
    have h1 : WithLp.ofLp (extChartAt (𝓡∂ 1) t q) 0 = 1 - (q : ℝ) := by
      change WithLp.ofLp (chartAt (EuclideanHalfSpace 1) t q).val 0 = _
      rw [e]
      rfl
    have hs : chartSign t = -1 := if_neg h
    refine h1.trans ?_
    rw [hs]
    ring

/-- The differential of the inclusion of the segment into the line, in the preferred chart. -/
theorem mfderiv_subtypeVal (t : Icc (0 : ℝ) 1) (w : TangentSpace (𝓡∂ 1) t) :
    @Eq ℝ (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t w)
      (chartSign t * WithLp.ofLp w 0) := by
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ,
      ∀ u : EuclideanSpace ℝ (Fin 1), L u = chartSign t * WithLp.ofLp u 0 :=
    ⟨chartSign t • EuclideanSpace.proj (0 : Fin 1), fun u => rfl⟩
  have key : ∀ u ∈ (extChartAt (𝓡∂ 1) t).target,
      (((extChartAt (𝓡∂ 1) t).symm u : Icc (0 : ℝ) 1) : ℝ) =
        L u + (1 - chartSign t) / 2 := by
    intro u hu
    have hq := extChartAt_apply t ((extChartAt (𝓡∂ 1) t).symm u)
    rw [(extChartAt (𝓡∂ 1) t).right_inv hu] at hq
    have hs := chartSign_mul_self t
    rw [hL u]
    linear_combination (1 / 2 - (((extChartAt (𝓡∂ 1) t).symm u : Icc (0 : ℝ) 1) : ℝ)) * hs -
      chartSign t * hq
  have hd : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t L := by
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    refine (L.hasFDerivAt.add_const
      ((1 - chartSign t) / 2)).hasFDerivWithinAt.congr_of_eventuallyEq ?_
      (key (extChartAt (𝓡∂ 1) t t) (mem_extChartAt_target (I := 𝓡∂ 1) t))
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 1) t] with u hu
    exact key u hu
  exact (DFunLike.congr_fun hd.mfderiv w).trans (hL w)

/-- The map `t ↦ t / 2` keeps the segment inside itself. -/
theorem lowerHalf_mem : ∀ t ∈ Icc (0 : ℝ) 1, (0 : ℝ) + 1 / 2 * t ∈ Icc (0 : ℝ) 1 :=
  fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The map `t ↦ (1 + t) / 2` keeps the segment inside itself. -/
theorem upperHalf_mem : ∀ t ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) + 1 / 2 * t ∈ Icc (0 : ℝ) 1 :=
  fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

end IntervalOverPoint

/-! ### Affine maps of the segment -/

/-- The map `t ↦ a + c * t` of the segment `[0, 1]`, pushed back into the segment. -/
def segMap (a c : ℝ) (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  projIcc 0 1 zero_le_one (a + c * t)

variable {a c : ℝ}

/-- The value of an affine map that keeps the segment inside itself. -/
theorem coe_segMap (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) (t : Icc (0 : ℝ) 1) :
    (segMap a c t : ℝ) = a + c * t :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (h t t.2))

/-- An affine map that keeps the segment inside itself is smooth. -/
theorem contMDiff_segMap (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (segMap a c) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hk : ContDiff ℝ ∞ fun r : ℝ => a + c * r := by fun_prop
  have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun t : Icc (0 : ℝ) 1 => a + c * (t : ℝ) :=
    hk.comp_contMDiff contMDiff_subtype_coe_Icc
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) :=
    contMDiffOn_projIcc
  exact h2.comp_contMDiff h1 fun t => h t t.2

/-- The differential of an affine map of the segment, in the preferred charts: the slope, with
the signs of the charts at the point and at its image. -/
theorem mfderiv_segMap (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) (t : Icc (0 : ℝ) 1)
    (w : TangentSpace (𝓡∂ 1) t) :
    WithLp.ofLp (mfderiv (𝓡∂ 1) (𝓡∂ 1) (segMap a c) t w) 0 =
      IntervalOverPoint.chartSign (segMap a c t) * c * IntervalOverPoint.chartSign t *
        WithLp.ofLp w 0 := by
  have hf : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (segMap a c) t :=
    (contMDiff_segMap h).mdifferentiableAt (by simp)
  have hg : ∀ s : Icc (0 : ℝ) 1, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ)
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s := fun s => by
    haveI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    exact (contMDiff_subtype_coe_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have hd : HasFDerivAt (fun r : ℝ => a + c * r) (c • ContinuousLinearMap.id ℝ ℝ) (t : ℝ) :=
    ((hasFDerivAt_id (t : ℝ)).const_smul c).const_add a
  have hk : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => a + c * r) (t : ℝ) :=
    hd.differentiableAt.mdifferentiableAt
  have h1 := mfderiv_comp t (hg (segMap a c t)) hf
  have h2 : (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ segMap a c =
      (fun r : ℝ => a + c * r) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    funext (coe_segMap h)
  have h3 := mfderiv_comp t hk (hg t)
  rw [h2, h3, mfderiv_eq_fderiv, hd.fderiv] at h1
  have h4 : IntervalOverPoint.chartSign (segMap a c t) *
      WithLp.ofLp (mfderiv (𝓡∂ 1) (𝓡∂ 1) (segMap a c) t w) 0 =
      c * (IntervalOverPoint.chartSign t * WithLp.ofLp w 0) := by
    rw [← IntervalOverPoint.mfderiv_subtypeVal, ← IntervalOverPoint.mfderiv_subtypeVal]
    exact (congrArg (fun L => L w) h1).symm
  have hs := IntervalOverPoint.chartSign_mul_self (segMap a c t)
  calc WithLp.ofLp (mfderiv (𝓡∂ 1) (𝓡∂ 1) (segMap a c) t w) 0
      = IntervalOverPoint.chartSign (segMap a c t) *
        (IntervalOverPoint.chartSign (segMap a c t) *
          WithLp.ofLp (mfderiv (𝓡∂ 1) (𝓡∂ 1) (segMap a c) t w) 0) := by
        rw [← mul_assoc, hs, one_mul]
    _ = _ := by rw [h4]; ring

/-! ### Affine maps of the cylinder -/

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]

/-- The map `(t, y) ↦ (a + c * t, y)` of the cylinder `[0, 1] × Y`, the first coordinate pushed
back into the segment. -/
def affineMap (a c : ℝ) (p : Space m Y) : Space m Y :=
  ofProd (segMap a c (toProd p).1, (toProd p).2)

/-- The point of `[0, 1] × Y` under the image of a point by an affine map of the cylinder. -/
@[simp]
theorem toProd_affineMap (a c : ℝ) (p : Space m Y) :
    toProd (affineMap a c p) = (segMap a c (toProd p).1, (toProd p).2) :=
  Equiv.symm_apply_apply _ _

/-- An affine map of the cylinder at the point given by a point of `[0, 1] × Y`. -/
theorem affineMap_ofProd (a c : ℝ) (x : Icc (0 : ℝ) 1 × Y) :
    affineMap a c (ofProd x : Space m Y) = ofProd (Prod.map (segMap a c) id x) := by
  unfold affineMap
  rw [show toProd (ofProd x : Space m Y) = x from Equiv.symm_apply_apply _ _]
  rfl

variable [IsManifold (𝓡 m) ∞ Y]

/-- An affine map of the cylinder that keeps the segment inside itself is smooth. -/
theorem contMDiff_affineMap (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (affineMap a c : Space m Y → Space m Y) := by
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (Prod.map (segMap a c) (id : Y → Y)) :=
    (contMDiff_segMap h).prodMap contMDiff_id
  exact ((ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × Y) ∞).contMDiff.comp h1).comp
    (ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × Y) ∞).symm.contMDiff

/-- The differential of an affine map of the cylinder, after the differential of the identity
from `[0, 1] × Y`: the differential of the affine map of the segment on the first factor and the
identity on the second. -/
theorem mfderiv_affineMap_comp (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1)
    (x : Icc (0 : ℝ) 1 × Y) :
    (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (affineMap a c) (ofProd x : Space m Y)).comp
        (modelEquiv m).toContinuousLinearMap =
      (modelEquiv m).toContinuousLinearMap.comp
        ((mfderiv (𝓡∂ 1) (𝓡∂ 1) (segMap a c) x.1).prodMap
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) := by
  have hf : MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (affineMap a c)
      (ofProd x : Space m Y) :=
    (contMDiff_affineMap h).mdifferentiableAt (by simp)
  have h0 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1))
      (ofProd : Icc (0 : ℝ) 1 × Y → Space m Y) x (modelEquiv m).toContinuousLinearMap :=
    hasMFDerivAt_ofProd x
  have h1 := HasMFDerivAt.comp (I := (𝓡∂ 1).prod (𝓡 m)) (I' := 𝓡∂ (m + 1))
    (I'' := 𝓡∂ (m + 1)) x hf.hasMFDerivAt h0
  have hs : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (segMap a c) x.1 :=
    (contMDiff_segMap h).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt (𝓡 m) (𝓡 m) (id : Y → Y) x.2 := mdifferentiableAt_id
  have h2 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m))
      (Prod.map (segMap a c) (id : Y → Y)) x
      ((mfderiv (𝓡∂ 1) (𝓡∂ 1) (segMap a c) x.1).prodMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) := by
    have := (hs.prodMap hi).hasMFDerivAt
    rw [mfderiv_prodMap hs hi, mfderiv_id] at this
    exact this
  have h0' : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1))
      (ofProd : Icc (0 : ℝ) 1 × Y → Space m Y) (Prod.map (segMap a c) (id : Y → Y) x)
      (modelEquiv m).toContinuousLinearMap :=
    hasMFDerivAt_ofProd _
  have h3 := HasMFDerivAt.comp (I := (𝓡∂ 1).prod (𝓡 m)) (I' := (𝓡∂ 1).prod (𝓡 m))
    (I'' := 𝓡∂ (m + 1)) x h0' h2
  have hfun : (affineMap a c : Space m Y → Space m Y) ∘ ofProd =
      ofProd ∘ Prod.map (segMap a c) (id : Y → Y) :=
    funext fun z => affineMap_ofProd a c z
  rw [hfun] at h1
  have h4 := hasMFDerivAt_unique h1 h3
  exact h4

/-- The differential of an affine map of the cylinder: the differential of the affine map of the
segment on the first factor and the identity on the second, conjugated by `modelEquiv m`. -/
theorem mfderiv_affineMap (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) (p : Space m Y) :
    mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (affineMap a c) p =
      ((modelEquiv m).toContinuousLinearMap.comp
        ((mfderiv (𝓡∂ 1) (𝓡∂ 1) (segMap a c) (toProd p).1).prodMap
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))))).comp
        (modelEquiv m).symm.toContinuousLinearMap := by
  have h1 := mfderiv_affineMap_comp (m := m) (Y := Y) h (toProd p)
  rw [show (ofProd (toProd p) : Space m Y) = p from Equiv.apply_symm_apply _ _] at h1
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : modelEquiv m ((modelEquiv m).symm (show EuclideanSpace ℝ (Fin (m + 1)) from v)) = v :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have h2 := congrArg
    (fun L => L ((modelEquiv m).symm (show EuclideanSpace ℝ (Fin (m + 1)) from v))) h1
  exact (congrArg (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (affineMap a c) p) hv).symm.trans h2

/-- The determinant of the differential of an affine map of the segment in the preferred charts:
the slope, with the signs of the charts at the point and at its image. -/
theorem det_mfderiv_segMap (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1)
    (t : Icc (0 : ℝ) 1) :
    LinearMap.det (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
        mfderiv (𝓡∂ 1) (𝓡∂ 1) (segMap a c) t).toLinearMap =
      IntervalOverPoint.chartSign (segMap a c t) * c * IntervalOverPoint.chartSign t := by
  have h1 : (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv (𝓡∂ 1) (𝓡∂ 1) (segMap a c) t).toLinearMap =
      (IntervalOverPoint.chartSign (segMap a c t) * c * IntervalOverPoint.chartSign t) •
        LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    ext i
    rw [Subsingleton.elim i 0]
    exact mfderiv_segMap h t w
  rw [h1, LinearMap.det_smul]
  simp

/-- The determinant of the differential of an affine map of the cylinder in the preferred
charts: the slope, with the signs of the charts of the segment at the level of the point and at
the level of its image. -/
theorem det_mfderiv_affineMap (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1)
    (p : Space m Y) :
    LinearMap.det (show EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) from
        mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (affineMap a c) p).toLinearMap =
      IntervalOverPoint.chartSign (segMap a c (toProd p).1) * c *
        IntervalOverPoint.chartSign (toProd p).1 := by
  rw [mfderiv_affineMap h p]
  change LinearMap.det ((modelEquiv m).toLinearEquiv.toLinearMap ∘ₗ
    ((show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
        mfderiv (𝓡∂ 1) (𝓡∂ 1) (segMap a c) (toProd p).1).toLinearMap.prodMap
      (LinearMap.id : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _)) ∘ₗ
    (modelEquiv m).toLinearEquiv.symm.toLinearMap) = _
  rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
    det_mfderiv_segMap h]

/-- The derivative of an affine map of the cylinder with nonzero slope is injective at every
point. -/
theorem injective_mfderiv_affineMap (hc : c ≠ 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) (p : Space m Y) :
    Function.Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (affineMap a c) p) := by
  have hdet : LinearMap.det
      (show EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) from
        mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (affineMap a c) p).toLinearMap ≠ 0 := by
    rw [det_mfderiv_affineMap h p]
    exact mul_ne_zero (mul_ne_zero (IntervalOverPoint.chartSign_ne_zero _) hc)
      (IntervalOverPoint.chartSign_ne_zero _)
  exact (LinearMap.equivOfDetNeZero _ hdet).injective

/-- The chart sign of the cylinder at `(t, y)`, as a real number: the chart sign of `Y` at `y`
times the sign of the preferred chart of the segment at `t`. -/
theorem coe_sign (o : HQFT.ManifoldOrientation (𝓡 m) Y) (p : Space m Y) :
    (((sign o p : ℤˣ) : ℤ) : ℝ) =
      IntervalOverPoint.chartSign (toProd p).1 * (((o.sign (toProd p).2 : ℤˣ) : ℤ) : ℝ) := by
  unfold sign IntervalOverPoint.chartSign
  split_ifs <;> simp

/-- An affine map of the cylinder with positive slope that keeps the segment inside itself
preserves the orientation of the cylinder by chart signs. -/
theorem isPreserving_affineMap (o : HQFT.ManifoldOrientation (𝓡 m) Y) (hc : 0 < c)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) :
    (orientation o).IsPreserving (orientation o) (affineMap a c : Space m Y → Space m Y) := by
  intro p
  have hdet := det_mfderiv_affineMap (m := m) (Y := Y) h p
  have hu : ∀ u : ℤˣ, (((u : ℤ) : ℝ)) * ((u : ℤ) : ℝ) = 1 := fun u => by
    rcases Int.units_eq_one_or u with hu | hu <;> simp [hu]
  have hs : (((sign o p * sign o (affineMap a c p) : ℤˣ) : ℤ) : ℝ) =
      IntervalOverPoint.chartSign (toProd p).1 *
        IntervalOverPoint.chartSign (segMap a c (toProd p).1) := by
    rw [Units.val_mul, Int.cast_mul, coe_sign, coe_sign, toProd_affineMap]
    have := hu (o.sign (toProd p).2)
    linear_combination IntervalOverPoint.chartSign (toProd p).1 *
      IntervalOverPoint.chartSign (segMap a c (toProd p).1) * this
  change 0 < (((sign o p * sign o (affineMap a c p) : ℤˣ) : ℤ) : ℝ) *
    LinearMap.det (show EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) from
      mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (affineMap a c) p).toLinearMap
  rw [hs, hdet]
  have h1 := IntervalOverPoint.chartSign_mul_self (toProd p).1
  have h2 := IntervalOverPoint.chartSign_mul_self (segMap a c (toProd p).1)
  have h3 : IntervalOverPoint.chartSign (toProd p).1 *
      IntervalOverPoint.chartSign (segMap a c (toProd p).1) *
      (IntervalOverPoint.chartSign (segMap a c (toProd p).1) * c *
        IntervalOverPoint.chartSign (toProd p).1) = c := by
    linear_combination c * IntervalOverPoint.chartSign (segMap a c (toProd p).1) *
      IntervalOverPoint.chartSign (segMap a c (toProd p).1) * h1 + c * h2
  rw [h3]
  exact hc

omit [IsManifold (𝓡 m) ∞ Y] in
/-- An affine map of the cylinder with nonzero slope that keeps the segment inside itself is
injective. -/
theorem injective_affineMap (hc : c ≠ 0) (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (affineMap a c : Space m Y → Space m Y) := by
  intro p q hpq
  have h1 := congrArg toProd hpq
  rw [toProd_affineMap, toProd_affineMap] at h1
  have h2 := congrArg (fun z : Icc (0 : ℝ) 1 × Y => (z.1 : ℝ)) h1
  simp only [coe_segMap h] at h2
  have h3 : (toProd p).1 = (toProd q).1 :=
    Subtype.ext (mul_left_cancel₀ hc (add_left_cancel h2))
  exact (ModelChange.equiv _ (Icc (0 : ℝ) 1 × Y) _).symm.injective
    (Prod.ext h3 (Prod.ext_iff.1 h1).2)

/-- An affine map of the cylinder over a compact Hausdorff manifold with nonzero slope that keeps
the segment inside itself is a closed embedding. -/
theorem isClosedEmbedding_affineMap [CompactSpace Y] [T2Space Y] (hc : c ≠ 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) :
    Topology.IsClosedEmbedding (affineMap a c : Space m Y → Space m Y) :=
  (contMDiff_affineMap h).continuous.isClosedEmbedding (injective_affineMap hc h)

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The image of an affine map of the cylinder with positive slope that keeps the segment inside
itself: the points whose level lies between the images of the two ends of the segment. -/
theorem range_affineMap (hc : 0 < c) (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) :
    range (affineMap a c : Space m Y → Space m Y) =
      {p | a ≤ ((toProd p).1 : ℝ) ∧ ((toProd p).1 : ℝ) ≤ a + c} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    rw [Set.mem_ofPred_eq, toProd_affineMap, coe_segMap h]
    have h0 : 0 ≤ ((toProd q).1 : ℝ) := (toProd q).1.2.1
    have h1 : ((toProd q).1 : ℝ) ≤ 1 := (toProd q).1.2.2
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    have ht : (((toProd p).1 : ℝ) - a) / c ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 h1) hc.le, (div_le_one hc).2 (by linarith)⟩
    refine ⟨ofProd (⟨(((toProd p).1 : ℝ) - a) / c, ht⟩, (toProd p).2), ?_⟩
    rw [affineMap_ofProd]
    refine (ModelChange.equiv _ (Icc (0 : ℝ) 1 × Y) _).symm.injective ?_
    refine (Equiv.symm_apply_apply _ _).trans ?_
    refine Prod.ext (Subtype.ext ?_) rfl
    refine (coe_segMap h _).trans ?_
    change a + c * ((((toProd p).1 : ℝ) - a) / c) = _
    rw [mul_div_cancel₀ _ hc.ne']
    ring

/-! ### The two halves -/

/-- The lower half of the cylinder: `(t, y) ↦ (t / 2, y)`. -/
def lowerHalf : Space m Y → Space m Y :=
  affineMap 0 (1 / 2)

/-- The upper half of the cylinder: `(t, y) ↦ ((1 + t) / 2, y)`. -/
def upperHalf : Space m Y → Space m Y :=
  affineMap (1 / 2) (1 / 2)

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The lower half sends `(t, y)` to the level `t / 2`. -/
@[simp]
theorem coe_fst_toProd_lowerHalf (p : Space m Y) :
    ((toProd (lowerHalf p)).1 : ℝ) = ((toProd p).1 : ℝ) / 2 := by
  rw [lowerHalf, toProd_affineMap, coe_segMap IntervalOverPoint.lowerHalf_mem]
  ring

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The lower half keeps the point of `Y`. -/
@[simp]
theorem snd_toProd_lowerHalf (p : Space m Y) : (toProd (lowerHalf p)).2 = (toProd p).2 := by
  rw [lowerHalf, toProd_affineMap]

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The upper half sends `(t, y)` to the level `(1 + t) / 2`. -/
@[simp]
theorem coe_fst_toProd_upperHalf (p : Space m Y) :
    ((toProd (upperHalf p)).1 : ℝ) = (1 + ((toProd p).1 : ℝ)) / 2 := by
  rw [upperHalf, toProd_affineMap, coe_segMap IntervalOverPoint.upperHalf_mem]
  ring

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The upper half keeps the point of `Y`. -/
@[simp]
theorem snd_toProd_upperHalf (p : Space m Y) : (toProd (upperHalf p)).2 = (toProd p).2 := by
  rw [upperHalf, toProd_affineMap]

omit [IsManifold (𝓡 m) ∞ Y] in
/-- Two points of the cylinder with the same level and the same point of `Y` are equal. -/
theorem ext_toProd {p q : Space m Y} (h1 : ((toProd p).1 : ℝ) = ((toProd q).1 : ℝ))
    (h2 : (toProd p).2 = (toProd q).2) : p = q :=
  (ModelChange.equiv _ (Icc (0 : ℝ) 1 × Y) _).symm.injective (Prod.ext (Subtype.ext h1) h2)

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The lower half of the cylinder consists of the points of level at most `1 / 2`. -/
theorem range_lowerHalf :
    range (lowerHalf : Space m Y → Space m Y) = {p | ((toProd p).1 : ℝ) ≤ 1 / 2} := by
  rw [lowerHalf, range_affineMap (by norm_num) IntervalOverPoint.lowerHalf_mem]
  ext p
  have h0 : 0 ≤ ((toProd p).1 : ℝ) := (toProd p).1.2.1
  simp only [Set.mem_ofPred_eq, zero_add]
  exact ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The upper half of the cylinder consists of the points of level at least `1 / 2`. -/
theorem range_upperHalf :
    range (upperHalf : Space m Y → Space m Y) = {p | 1 / 2 ≤ ((toProd p).1 : ℝ)} := by
  rw [upperHalf, range_affineMap (by norm_num) IntervalOverPoint.upperHalf_mem]
  ext p
  have h1 : ((toProd p).1 : ℝ) ≤ 1 := (toProd p).1.2.2
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The lower half starts at the bottom of the cylinder. -/
theorem lowerHalf_bot (y : Y) : lowerHalf (ofProd (⊥, y) : Space m Y) = ofProd (⊥, y) := by
  refine ext_toProd ?_ (snd_toProd_lowerHalf _)
  rw [coe_fst_toProd_lowerHalf]
  change (0 : ℝ) / 2 = 0
  norm_num

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The upper half ends at the top of the cylinder. -/
theorem upperHalf_top (y : Y) : upperHalf (ofProd (⊤, y) : Space m Y) = ofProd (⊤, y) := by
  refine ext_toProd ?_ (snd_toProd_upperHalf _)
  rw [coe_fst_toProd_upperHalf]
  change (1 + (1 : ℝ)) / 2 = 1
  norm_num

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The lower half ends where the upper half starts. -/
theorem lowerHalf_top (y : Y) :
    lowerHalf (ofProd (⊤, y) : Space m Y) = upperHalf (ofProd (⊥, y)) := by
  refine ext_toProd ?_ ((snd_toProd_lowerHalf _).trans (snd_toProd_upperHalf _).symm)
  rw [coe_fst_toProd_lowerHalf, coe_fst_toProd_upperHalf]
  change (1 : ℝ) / 2 = (1 + (0 : ℝ)) / 2
  norm_num

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The two halves cover the cylinder. -/
theorem range_lowerHalf_union_range_upperHalf :
    range (lowerHalf : Space m Y → Space m Y) ∪ range upperHalf = univ := by
  rw [range_lowerHalf, range_upperHalf]
  exact eq_univ_of_forall fun p => le_total ((toProd p).1 : ℝ) (1 / 2)

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The two halves meet exactly in the slice where the lower half ends. -/
theorem range_lowerHalf_inter_range_upperHalf :
    range (lowerHalf : Space m Y → Space m Y) ∩ range upperHalf =
      range fun y : Y => lowerHalf (ofProd (⊤, y) : Space m Y) := by
  rw [range_lowerHalf, range_upperHalf]
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(toProd p).2, ext_toProd ?_ (snd_toProd_lowerHalf _)⟩
    rw [coe_fst_toProd_lowerHalf]
    change (1 : ℝ) / 2 = _
    exact le_antisymm h2 h1
  · rintro ⟨y, rfl⟩
    have h : ((toProd (lowerHalf (ofProd (⊤, y) : Space m Y))).1 : ℝ) = 1 / 2 := by
      rw [coe_fst_toProd_lowerHalf]
      rfl
    exact ⟨h.le, h.ge⟩

/-! ### The two halves as embeddings, and the ends of the cylinder bordism -/

/-- The lower half of the cylinder over a compact Hausdorff manifold is a closed embedding. -/
theorem isClosedEmbedding_lowerHalf [CompactSpace Y] [T2Space Y] :
    Topology.IsClosedEmbedding (lowerHalf : Space m Y → Space m Y) :=
  isClosedEmbedding_affineMap (by norm_num) IntervalOverPoint.lowerHalf_mem

/-- The upper half of the cylinder over a compact Hausdorff manifold is a closed embedding. -/
theorem isClosedEmbedding_upperHalf [CompactSpace Y] [T2Space Y] :
    Topology.IsClosedEmbedding (upperHalf : Space m Y → Space m Y) :=
  isClosedEmbedding_affineMap (by norm_num) IntervalOverPoint.upperHalf_mem

/-- The lower half of the cylinder is smooth. -/
theorem contMDiff_lowerHalf :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (lowerHalf : Space m Y → Space m Y) :=
  contMDiff_affineMap IntervalOverPoint.lowerHalf_mem

/-- The upper half of the cylinder is smooth. -/
theorem contMDiff_upperHalf :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (upperHalf : Space m Y → Space m Y) :=
  contMDiff_affineMap IntervalOverPoint.upperHalf_mem

/-- The lower half of the cylinder has injective differentials. -/
theorem injective_mfderiv_lowerHalf (p : Space m Y) :
    Function.Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) lowerHalf p) :=
  injective_mfderiv_affineMap (by norm_num) IntervalOverPoint.lowerHalf_mem p

/-- The upper half of the cylinder has injective differentials. -/
theorem injective_mfderiv_upperHalf (p : Space m Y) :
    Function.Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) upperHalf p) :=
  injective_mfderiv_affineMap (by norm_num) IntervalOverPoint.upperHalf_mem p

/-- The lower half of the cylinder preserves the orientation by chart signs. -/
theorem isPreserving_lowerHalf (o : HQFT.ManifoldOrientation (𝓡 m) Y) :
    (orientation o).IsPreserving (orientation o) (lowerHalf : Space m Y → Space m Y) :=
  isPreserving_affineMap o (by norm_num) IntervalOverPoint.lowerHalf_mem

/-- The upper half of the cylinder preserves the orientation by chart signs. -/
theorem isPreserving_upperHalf (o : HQFT.ManifoldOrientation (𝓡 m) Y) :
    (orientation o).IsPreserving (orientation o) (upperHalf : Space m Y → Space m Y) :=
  isPreserving_affineMap o (by norm_num) IntervalOverPoint.upperHalf_mem

variable (M : BordismB.ClosedOrientedManifold m)

/-- The lower half keeps the incoming end of the cylinder over `M`. -/
theorem lowerHalf_ends_inl (y : M.carrier) :
    lowerHalf (m := m) (Y := M.carrier)
        (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd (Sum.inl y)) =
      Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd (Sum.inl y) :=
  (congrArg lowerHalf (inEnd_cylinder M y)).trans
    ((lowerHalf_bot y).trans (inEnd_cylinder M y).symm)

/-- The upper half keeps the outgoing end of the cylinder over `M`. -/
theorem upperHalf_ends_inr (y : M.carrier) :
    upperHalf (m := m) (Y := M.carrier)
        (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd (Sum.inr y)) =
      Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd (Sum.inr y) :=
  (congrArg upperHalf (outEnd_cylinder M y)).trans
    ((upperHalf_top y).trans (outEnd_cylinder M y).symm)

/-- The lower half carries the outgoing end of the cylinder over `M` to the place where the
upper half carries the incoming end. -/
theorem lowerHalf_ends_inr (y : M.carrier) :
    lowerHalf (m := m) (Y := M.carrier)
        (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd (Sum.inr y)) =
      upperHalf (m := m) (Y := M.carrier)
        (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd (Sum.inl y)) :=
  (congrArg lowerHalf (outEnd_cylinder M y)).trans
    ((lowerHalf_top y).trans (congrArg upperHalf (inEnd_cylinder M y).symm))

/-- The two halves of the cylinder over `M` meet exactly in the image of the outgoing end under
the lower half. -/
theorem range_lowerHalf_inter_range_upperHalf_ends :
    range (lowerHalf : Space m M.carrier → Space m M.carrier) ∩ range upperHalf =
      range fun y : M.carrier => lowerHalf (m := m) (Y := M.carrier)
        (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd (Sum.inr y)) :=
  range_lowerHalf_inter_range_upperHalf.trans (congrArg range (funext fun y =>
    congrArg lowerHalf (outEnd_cylinder M y).symm))

end OrientedCylinder

end InstantonFloer
