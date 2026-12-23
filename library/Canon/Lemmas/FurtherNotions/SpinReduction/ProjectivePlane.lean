/-
The complex projective plane has no spin structure.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopPower
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.SpinReverse
import Canon.Lemmas.FurtherNotions.SpinReduction.DavisKirk
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The complex projective plane has no spin structure

A complex basis `v₀, w₁, w₂` of `ℂ³` gives a positive frame of the complex projective plane at the
point `v₀`: the tangent vectors in the directions `w₁, i w₁, w₂, i w₂`.  The loop of bases
`z̄ e₀, z² e₁, z̄ e₂` can be contracted through bases.  Its frames all lie at the point `e₀`, and
after scaling by `z` they are the frame of `e₀, z³ e₁, e₂`: the first complex line of the frame is
turned three times.  So the cube of a rotation loop is trivial in the fundamental group of the frame
bundle, and no homomorphism to `{1, -1}` takes the value `-1` on a rotation loop.

## Main results

* `FurtherNotions.ProjectivePlaneSpin.isEmpty_spinStructureB`: there is no spin structure on the complex
  projective plane.
* `FurtherNotions.ProjectivePlaneSpin.isEmpty_tangentReduction`: there is no principal `Spin(4)`-bundle
  `P` with an isomorphism of `P ×_{Spin(4)} ℝ⁴` with the tangent bundle.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold Kirby

noncomputable section

universe u

namespace FurtherNotions.ProjectivePlaneSpin

/-- The point with homogeneous coordinates `v`; a fixed point for `v = 0`. -/
def pt (v : Fin 3 → ℂ) : ProjectivePlane :=
  if h : v ≠ 0 then ProjectivePlane.mk ⟨v, h⟩
  else ProjectivePlane.mk ⟨1, one_ne_zero⟩

/-- The point with given homogeneous coordinates. -/
theorem pt_eq {v : Fin 3 → ℂ} (h : v ≠ 0) : pt v = ProjectivePlane.mk ⟨v, h⟩ :=
  dif_pos h

/-- Proportional coordinates give the same point. -/
theorem pt_smul {c : ℂ} (hc : c ≠ 0) (v : Fin 3 → ℂ) : pt (c • v) = pt v := by
  by_cases hv : v = 0
  · rw [hv, smul_zero]
  · rw [pt_eq hv, pt_eq (smul_ne_zero hc hv)]
    exact ProjectivePlane.mk_eq_mk_iff.2 ⟨c, rfl⟩

/-- The affine coordinates in the chart `i` as functions of the homogeneous ones. -/
def ratio (i : Fin 3) (v : Fin 3 → ℂ) : ℂ × ℂ :=
  (v (i.succAbove 0) / v i, v (i.succAbove 1) / v i)

/-- The affine coordinates are holomorphic where they are defined. -/
theorem contDiffAt_ratio {i : Fin 3} {v : Fin 3 → ℂ} (hv : v i ≠ 0) :
    ContDiffAt ℂ ∞ (ratio i) v :=
  ((contDiff_apply ℂ ℂ _).contDiffAt.div (contDiff_apply ℂ ℂ _).contDiffAt hv).prodMk
    ((contDiff_apply ℂ ℂ _).contDiffAt.div (contDiff_apply ℂ ℂ _).contDiffAt hv)

/-- A vector with a nonzero entry is not zero. -/
theorem ne_zero_of_apply {i : Fin 3} {v : Fin 3 → ℂ} (hv : v i ≠ 0) : v ≠ 0 := fun h =>
  hv (congrFun h i)

/-- The affine coordinates of a point with given homogeneous coordinates. -/
theorem chartFun_pt {i : Fin 3} {v : Fin 3 → ℂ} (hv : v i ≠ 0) :
    ProjectivePlane.chartFun i (pt v) = toR4 (ratio i v) := by
  rw [pt_eq (ne_zero_of_apply hv)]
  rfl

/-- The point with given homogeneous coordinates, by its affine coordinates. -/
theorem pt_eq_chartInv {i : Fin 3} {v : Fin 3 → ℂ} (hv : v i ≠ 0) :
    pt v = ProjectivePlane.chartInv i (toR4 (ratio i v)) := by
  rw [← chartFun_pt hv, ProjectivePlane.chartInv_chartFun]
  rw [pt_eq (ne_zero_of_apply hv)]
  exact ProjectivePlane.mk_mem_affine.2 hv

/-- A nonzero entry stays nonzero nearby. -/
theorem eventually_apply_ne {i : Fin 3} {v : Fin 3 → ℂ} (hv : v i ≠ 0) :
    ∀ᶠ u in 𝓝 v, u i ≠ 0 :=
  (continuous_apply i).continuousAt.eventually_ne hv

/-- The point depends smoothly on its homogeneous coordinates. -/
theorem contMDiffAt_pt {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) (𝓡 4) ∞ pt v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hi : v i ≠ 0 := hi
  have h1 : ContDiffAt ℝ ∞ (fun u => toR4 (ratio i u)) v :=
    toR4.contDiff.contDiffAt.comp v ((contDiffAt_ratio hi).restrict_scalars ℝ)
  have h2 : pt =ᶠ[𝓝 v] ProjectivePlane.chartInv i ∘ fun u => toR4 (ratio i u) := by
    filter_upwards [eventually_apply_ne hi] with u hu
    exact pt_eq_chartInv hu
  exact ((ProjectivePlane.contMDiff_chartInv i).contMDiffAt.comp v
    h1.contMDiffAt).congr_of_eventuallyEq h2

/-- The tangent vector at the point `v` of the curve `t ↦ v + t w` of homogeneous coordinates. -/
def tang (v w : Fin 3 → ℂ) : TangentBundle (𝓡 4) ProjectivePlane :=
  tangentMap 𝓘(ℝ, Fin 3 → ℂ) (𝓡 4) pt ⟨v, w⟩

/-- The tangent vector depends continuously on the point and the direction. -/
theorem continuous_tang {Z : Type*} [TopologicalSpace Z] {v w : Z → Fin 3 → ℂ}
    (hv : Continuous v) (hw : Continuous w) (h : ∀ z, v z ≠ 0) :
    Continuous fun z => tang (v z) (w z) := by
  have hU : IsOpen {u : Fin 3 → ℂ | u ≠ 0} := isOpen_ne
  have h1 : ContMDiffOn 𝓘(ℝ, Fin 3 → ℂ) (𝓡 4) ∞ pt {u | u ≠ 0} := fun u hu =>
    (contMDiffAt_pt hu).contMDiffWithinAt
  have h2 := h1.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn
  have h3 : Continuous fun z => (⟨v z, w z⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 3 → ℂ)).symm.continuous.comp (hv.prodMk hw)
  refine (h2.comp_continuous h3 fun z => h z).congr fun z => ?_
  exact tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn _ (h z))
    ((contMDiffAt_pt (h z)).mdifferentiableAt (by simp))

/-- Scaling the homogeneous coordinates changes no tangent vector. -/
theorem tang_smul {c : ℂ} (hc : c ≠ 0) {v : Fin 3 → ℂ} (hv : v ≠ 0) (w : Fin 3 → ℂ) :
    tang (c • v) (c • w) = tang v w := by
  have h : pt ∘ (fun u => c • u) = pt := funext fun u => pt_smul hc u
  have hd : HasFDerivAt (fun u : Fin 3 → ℂ => c • u)
      (c • ContinuousLinearMap.id ℝ (Fin 3 → ℂ)) v := (hasFDerivAt_id v).const_smul c
  have h1 := tangentMap_comp_at (I := 𝓘(ℝ, Fin 3 → ℂ)) (I' := 𝓘(ℝ, Fin 3 → ℂ)) (I'' := 𝓡 4)
    (g := pt) (f := fun u => c • u) ⟨v, w⟩
    ((contMDiffAt_pt (smul_ne_zero hc hv)).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt
  rw [h] at h1
  refine (h1.trans ?_).symm
  congr 1
  show (⟨c • v, mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) (fun u => c • u) v w⟩ :
    TangentBundle 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ)) = ⟨c • v, c • w⟩
  rw [mfderiv_eq_fderiv, hd.fderiv]
  rfl

/-- The derivative of one ratio of homogeneous coordinates in the direction `w`. -/
theorem hasDerivAt_ratio {i : Fin 3} {v : Fin 3 → ℂ} (hv : v i ≠ 0) (w : Fin 3 → ℂ) (j : Fin 3) :
    HasDerivAt (fun t : ℂ => (v + t • w) j / (v + t • w) i)
      ((w j * v i - v j * w i) / v i ^ 2) 0 := by
  have h : ∀ k, HasDerivAt (fun t : ℂ => (v + t • w) k) (w k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (w k)).const_add (v k)
  simpa using (h j).fun_div (h i) (by simpa using hv)

/-- The differential of the map of homogeneous coordinates is complex linear in an affine chart,
and its kernel at `v` is the line of `v`. -/
theorem exists_mfderiv_pt {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    ∃ L : (Fin 3 → ℂ) →L[ℂ] ℂ × ℂ,
      (∀ w, mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 4) pt v w = toR4 (L w)) ∧
        ∀ w, L w = 0 → ∃ c : ℂ, w = c • v := by
  set i := ProjectivePlane.index (pt v) with hi
  have hvi : v i ≠ 0 := by
    have h := (ProjectivePlane.exists_mem_affine (pt v)).choose_spec
    rw [pt_eq hv] at h
    rw [hi, pt_eq hv]
    exact ProjectivePlane.mk_mem_affine.1 h
  have hL := ((contDiffAt_ratio hvi).differentiableAt (by simp)).hasFDerivAt
  refine ⟨fderiv ℂ (ratio i) v, fun w => ?_, fun w hw => ?_⟩
  · have h1 : HasFDerivAt (ProjectivePlane.chartFun i ∘ pt)
        ((toR4 : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
          ((fderiv ℂ (ratio i) v).restrictScalars ℝ)) v := by
      refine (toR4.hasFDerivAt.comp v (hL.restrictScalars ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_apply_ne hvi] with u hu
      exact chartFun_pt hu
    have h2 : mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 4) pt v =
        fderiv ℝ (ProjectivePlane.chartFun i ∘ pt) v := by
      rw [((contMDiffAt_pt hv).mdifferentiableAt (by simp)).mfderiv]
      simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
      rfl
    rw [h2, h1.fderiv]
    rfl
  · have h1 : HasDerivAt (fun t : ℂ => ratio i (v + t • w)) 0 0 := by
      have h := hL.hasLineDerivAt w
      rw [hw] at h
      exact h
    have hk : ∀ k : Fin 2, w (i.succAbove k) * v i = v (i.succAbove k) * w i := by
      intro k
      have h2 : HasDerivAt (fun t : ℂ => (v + t • w) (i.succAbove k) / (v + t • w) i) 0 0 := by
        fin_cases k
        · exact h1.fst
        · exact h1.snd
      have h3 := (hasDerivAt_ratio hvi w (i.succAbove k)).unique h2
      rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hvi), sub_eq_zero] at h3
      exact h3
    refine ⟨w i / v i, funext fun k => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hvi]
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · rfl
    · rw [hk j, mul_comm]

/-- The directions `w₁, i w₁, w₂, i w₂` that complex vectors `v₀, w₁, w₂` give. -/
def directions (v : Fin 3 → Fin 3 → ℂ) : Fin 4 → Fin 3 → ℂ :=
  ![v 1, Complex.I • v 1, v 2, Complex.I • v 2]

/-- A complex basis `v₀, w₁, w₂` of `ℂ³` gives a positively oriented frame at the point `v₀`. -/
theorem isOrientedFrame {v : Fin 3 → Fin 3 → ℂ} (hv : LinearIndependent ℂ v) :
    IsOrientedFrame ProjectivePlane.orientation
      (pt (v 0), fun k => tang (v 0) (directions v (Fin.cast finrank_euclideanSpace_fin k))) := by
  obtain ⟨L, hL, hk⟩ := exists_mfderiv_pt (hv.ne_zero 0)
  let A : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
    (LinearMap.toSpanSingleton ℂ (ℂ × ℂ) (L (v 1))).coprod
      (LinearMap.toSpanSingleton ℂ (ℂ × ℂ) (L (v 2)))
  have hA : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun x hx => ?_
    obtain ⟨c, hc⟩ := hk (x.1 • v 1 + x.2 • v 2) (by
      rw [map_add, map_smul, map_smul]
      exact hx)
    have h := Fintype.linearIndependent_iff.1 hv ![-c, x.1, x.2] (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val]
      rw [add_assoc, hc, ← add_smul, neg_add_cancel, zero_smul])
    exact Prod.ext (h 1) (h 2)
  let B : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    toR4.toLinearEquiv.symm ≪≫ₗ (LinearEquiv.ofInjectiveEndo A hA).restrictScalars ℝ ≪≫ₗ
      toR4.toLinearEquiv
  have hB : 0 < LinearMap.det (B : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    refine lt_of_le_of_ne ?_ (LinearEquiv.isUnit_det' B).ne_zero.symm
    exact le_of_le_of_eq (det_restrictScalars_nonneg A)
      (LinearMap.det_conj (A.restrictScalars ℝ) toR4.toLinearEquiv).symm
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
  have he : (e.map B).orientation = ProjectivePlane.standardOrientation :=
    ((Basis.orientation_comp_linearEquiv_eq_iff_det_pos e B).2 hB).trans
      (Basis.orientation_reindex _ _)
  have hv : ∀ m : Fin 4, toR4 (L (directions v m)) =
      toR4 (A (toR4.symm (EuclideanSpace.single m (1 : ℝ)))) := by
    have h0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    have h1 : (⟨1, 0⟩ : ℂ) = 1 := rfl
    have hI : (⟨0, 1⟩ : ℂ) = Complex.I := rfl
    intro m
    congr 1
    fin_cases m <;> simp [directions, A, toR4_symm_apply, h0, h1, hI]
  refine ⟨e.map B, he.trans (ProjectivePlane.orientation_toFun _).symm, fun k => ?_⟩
  have hk : (e.map B) k = toR4 (L (directions v (Fin.cast finrank_euclideanSpace_fin k))) := by
    rw [hv, Basis.map_apply, Basis.reindex_apply]
    simp [B]
  show (⟨pt (v 0), mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 4) pt (v 0) _⟩ :
      TangentBundle (𝓡 4) ProjectivePlane) = _
  rw [hL, ← hk]
  rfl

/-- The frame `w₁, i w₁, w₂, i w₂` at the point `v₀`, for a complex basis `v₀, w₁, w₂`. -/
def frame (v : {v : Fin 3 → Fin 3 → ℂ // LinearIndependent ℂ v}) :
    OrientedFrameBundle ProjectivePlane.orientation :=
  ⟨_, isOrientedFrame v.2⟩

/-- The frame depends continuously on the complex basis. -/
theorem continuous_frame : Continuous frame := by
  have h0 : ∀ k, Continuous fun v : {v : Fin 3 → Fin 3 → ℂ // LinearIndependent ℂ v} => v.1 k :=
    fun k => (continuous_apply k).comp continuous_subtype_val
  have hd : ∀ m, Continuous fun v : {v : Fin 3 → Fin 3 → ℂ // LinearIndependent ℂ v} =>
      directions v.1 m := by
    intro m
    fin_cases m
    exacts [h0 1, (h0 1).const_smul Complex.I, h0 2, (h0 2).const_smul Complex.I]
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_pi fun k =>
    continuous_tang (h0 0) (hd _) fun v => v.2.ne_zero 0)) _
  exact (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡 4))).comp
    (continuous_tang (h0 0) (h0 0) fun v => v.2.ne_zero 0)

/-- A family of matrices that joins `diag (w, z², w)` for `a = 1`, `b = 0` to a permutation matrix
for `a = 0`, `b = 1`. -/
def sweep (a b z w : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a * w, b, 0; -(b * a * z), a ^ 2 * z ^ 2, b; b ^ 2, -(b * a * z), a * w]

/-- The determinant of these matrices. -/
theorem det_sweep {a b z w : ℂ} (h : z * w = 1) : (sweep a b z w).det = (a ^ 2 + b ^ 2) ^ 2 := by
  rw [sweep, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val]
  linear_combination (a ^ 4 * (z * w + 1) + 2 * a ^ 2 * b ^ 2) * h

/-- The rows of these matrices are independent for real `s`, `a = 1 - s` and `b = s`. -/
theorem linearIndependent_sweep (s : unitInterval) (z : Circle) :
    LinearIndependent ℂ (sweep (1 - s : ℝ) (s : ℝ) z (z⁻¹ : Circle)).row := by
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_sweep (by rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one])]
  have h : (0 : ℝ) < (1 - s) ^ 2 + (s : ℝ) ^ 2 := by nlinarith [sq_nonneg (1 - 2 * (s : ℝ))]
  exact pow_ne_zero 2 (by exact_mod_cast h.ne')

/-- The homotopy of loops of frames that the matrices give. -/
def sweepFrame : C(unitInterval × Circle, OrientedFrameBundle ProjectivePlane.orientation) where
  toFun q := frame ⟨_, linearIndependent_sweep q.1 q.2⟩
  continuous_toFun := by
    refine continuous_frame.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have h1 : Continuous fun q : unitInterval × Circle => ((1 - q.1 : ℝ) : ℂ) := by fun_prop
    have h2 : Continuous fun q : unitInterval × Circle => ((q.1 : ℝ) : ℂ) := by fun_prop
    have h3 : Continuous fun q : unitInterval × Circle => (q.2 : ℂ) := by fun_prop
    have h4 : Continuous fun q : unitInterval × Circle => ((q.2⁻¹ : Circle) : ℂ) := by fun_prop
    fin_cases i <;> fin_cases j <;> simp [sweep, -Circle.coe_inv] <;> fun_prop

/-- At the end of the homotopy the loop is constant. -/
theorem sweepFrame_one (z : Circle) : sweepFrame (1, z) = sweepFrame (1, 1) := by
  show frame _ = frame _
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sweep]

/-- The standard frame at the point `(1, 0, 0)`. -/
def base : OrientedFrameBundle ProjectivePlane.orientation :=
  sweepFrame (0, 1)

/-- The number of a vector in a frame of the plane. -/
abbrev idx (m : Fin 4) : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) :=
  Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm m

/-- The first two vectors have different numbers. -/
theorem idx_ne : idx 0 ≠ idx 1 := by simp [idx]

/-- The differential at `v` of the map of homogeneous coordinates. -/
def differential (v : Fin 3 → ℂ) : (Fin 3 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  mfderiv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 4) pt v

/-- The differential on a complex multiple of a direction, in real coordinates. -/
theorem differential_smul (v w : Fin 3 → ℂ) (c : ℂ) : differential v (c • w) =
    c.re • differential v w + c.im • differential v (Complex.I • w) := by
  have h : c • w = c.re • w + c.im • (Complex.I • w) := by
    funext k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(w k)) * Complex.re_add_im c
  rw [h, map_add, map_smul, map_smul]

/-- At the beginning of the homotopy the first complex line of the frame is turned three times. -/
theorem sweepFrame_zero (z : Circle) :
    sweepFrame (0, z) =
      OrientedFrameBundle.rotationLoop base (idx 0) (idx 1) idx_ne (z ^ (3 : ℤ)) := by
  -- the rows at time zero are multiples of the unit vectors
  have hz : ((z⁻¹ : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  let u : Fin 3 → Fin 3 → ℂ := (sweep (1 - (0 : unitInterval) : ℝ) ((0 : unitInterval) : ℝ)
    (1 : Circle) ((1 : Circle)⁻¹ : Circle)).row
  let v : Fin 3 → Fin 3 → ℂ := (sweep (1 - (0 : unitInterval) : ℝ) ((0 : unitInterval) : ℝ)
    z (z⁻¹ : Circle)).row
  have h0 : v 0 = ((z⁻¹ : Circle) : ℂ) • u 0 := by
    ext j; fin_cases j <;> simp [u, v, sweep]
  have h1 : v 1 = ((z⁻¹ : Circle) : ℂ) • (((z ^ (3 : ℤ) : Circle) : ℂ) • u 1) := by
    ext j; fin_cases j <;> simp [u, v, sweep]
    rw [pow_succ' _ 2, inv_mul_cancel_left₀ (Circle.coe_ne_zero z)]
  have h2 : v 2 = ((z⁻¹ : Circle) : ℂ) • u 2 := by
    ext j; fin_cases j <;> simp [u, v, sweep]
  have hu : u 0 ≠ 0 := (linearIndependent_sweep 0 1).ne_zero 0
  have ht : ∀ w, tang (v 0) (((z⁻¹ : Circle) : ℂ) • w) = ⟨pt (u 0), differential (u 0) w⟩ :=
    fun w => by rw [h0, tang_smul hz hu]; rfl
  refine Subtype.ext (Prod.ext (show pt (v 0) = pt (u 0) by rw [h0, pt_smul hz])
    (funext fun k => ?_))
  obtain ⟨m, rfl⟩ : ∃ m, k = idx m := ⟨Fin.cast finrank_euclideanSpace_fin k, by simp [idx]⟩
  show tang (v 0) (directions v m) =
    ⟨pt (u 0), OrientedFrameBundle.rotatedVec base (idx 0) (idx 1) (z ^ (3 : ℤ)) (idx m)⟩
  fin_cases m
  · show tang (v 0) (v 1) = _
    rw [h1, ht, differential_smul]
    rfl
  · show tang (v 0) (Complex.I • v 1) = _
    have h : Complex.I • v 1 = ((z⁻¹ : Circle) : ℂ) •
        ((Complex.I * ((z ^ (3 : ℤ) : Circle) : ℂ)) • u 1) := by
      rw [h1, smul_comm, mul_smul]
    rw [h, ht, differential_smul, Complex.I_mul_re, Complex.I_mul_im]
    exact congrArg (Bundle.TotalSpace.mk _)
      (OrientedFrameBundle.rotatedVec_right base idx_ne (z ^ (3 : ℤ))).symm
  · show tang (v 0) (v 2) = _
    rw [h2, ht]
    exact congrArg (Bundle.TotalSpace.mk _)
      (OrientedFrameBundle.rotatedVec_of_ne base (m := idx 2) (i := idx 0) (j := idx 1)
        (by simp [idx]) (by simp [idx]) (z ^ (3 : ℤ))).symm
  · show tang (v 0) (Complex.I • v 2) = _
    rw [h2, smul_comm, ht]
    exact congrArg (Bundle.TotalSpace.mk _)
      (OrientedFrameBundle.rotatedVec_of_ne base (m := idx 3) (i := idx 0) (j := idx 1)
        (by simp [idx]) (by simp [idx]) (z ^ (3 : ℤ))).symm

/-- A full turn of the first complex line of a frame, run three times, can be undone by moving
the frame over the plane. -/
theorem nullhomotopic : ((OrientedFrameBundle.rotationLoop base (idx 0) (idx 1) idx_ne).comp
    ⟨fun u : Circle => u ^ (3 : ℤ), continuous_zpow 3⟩).Nullhomotopic :=
  ⟨sweepFrame (1, 1), ⟨⟨sweepFrame, sweepFrame_zero, sweepFrame_one⟩⟩⟩

/-- The complex projective plane is connected. -/
theorem connectedSpace : ConnectedSpace ProjectivePlane := by
  have h : IsConnected ({0}ᶜ : Set (Fin 3 → ℂ)) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp; norm_num) 0
  have : ConnectedSpace {v : Fin 3 → ℂ // v ≠ 0} := isConnected_iff_connectedSpace.1 h
  exact ProjectivePlane.surjective_mk.connectedSpace ProjectivePlane.continuous_mk

attribute [local instance] connectedSpace

/-- The complex projective plane has no spin structure for its complex orientation. -/
theorem isEmpty_of_orientation (p₀ : OrientedFrameBundle ProjectivePlane.orientation) :
    IsEmpty (SpinStructureB ProjectivePlane.orientation p₀) := by
  refine ⟨fun σ => ?_⟩
  have : PathConnectedSpace (OrientedFrameBundle ProjectivePlane.orientation) :=
    ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀
    (OrientedFrameBundle.rotationLoop base (idx 0) (idx 1) idx_ne)
  have h := congrArg σ.1
    ((FundamentalGroup.representsLoop_zpow hg 3).eq_one_iff_nullhomotopic.2 nullhomotopic)
  rw [map_zpow, σ.2 _ _ _ _ g hg, map_one] at h
  exact absurd h (by decide)

/-- **The complex projective plane has no spin structure**, for any orientation. -/
theorem isEmpty_spinStructureB (o : Manifold.Orientation (𝓡 4) ProjectivePlane)
    (p₀ : OrientedFrameBundle o) : IsEmpty (SpinStructureB o p₀) := by
  rcases Manifold.Orientation.eq_or_eq_neg o ProjectivePlane.orientation with rfl | rfl
  · exact isEmpty_of_orientation p₀
  · obtain ⟨q, rfl⟩ := OrientedFrameBundle.negVec_surjective (idx 0) p₀
    rw [← not_nonempty_iff, SpinStructureB.nonempty_neg_iff, not_nonempty_iff]
    exact isEmpty_of_orientation q

/-- There is no principal `Spin(4)`-bundle `P` over the complex projective plane with an isomorphism
of the oriented vector bundle `P ×_{Spin(4)} ℝ⁴` with the tangent bundle. -/
theorem isEmpty_tangentReduction (o : Manifold.Orientation (𝓡 4) ProjectivePlane) :
    IsEmpty (SpinReduction.TangentReduction.{u} o) := by
  refine ⟨fun R => ?_⟩
  obtain ⟨p₀⟩ : Nonempty (OrientedFrameBundle o) := by
    rcases Manifold.Orientation.eq_or_eq_neg o ProjectivePlane.orientation with rfl | rfl
    · exact ⟨base⟩
    · exact ⟨OrientedFrameBundle.negVec (idx 0) base⟩
  obtain ⟨Φ, -⟩ := SpinReduction.exists_equiv_tangentReduction.{0, 0, 0, u} p₀
  exact (isEmpty_spinStructureB o p₀).false (Φ.symm (Quot.mk _ R))

end FurtherNotions.ProjectivePlaneSpin
