/-
The volume of the projective plane.
-/
import Canon.Lemmas.Manifold.FrameVolumeImage
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Latitude
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The volume of the projective plane

Off a line a point of the projective plane is given by the unit vector in it whose first coordinate
is positive.  The other two coordinates of this vector identify the complement of the line with the
unit ball, and they carry the volume of Fubini and Study to that of the ball.

## Main results

* `FurtherProofs.InstantonKnot.volume_latitudeFrame_univ`: the volume is `π ^ 2 / 2`.
-/

open scoped Manifold ContDiff InnerProductSpace ComplexConjugate Topology ENNReal
open Function Set Manifold MeasureTheory Kirby Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The last two coordinates of a vector. -/
private def tail : EuclideanSpace ℂ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (toR4 : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
    (((EuclideanSpace.proj 1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ).restrictScalars ℝ).prod
      ((EuclideanSpace.proj 2 : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ).restrictScalars ℝ))

private theorem tail_apply (v : EuclideanSpace ℂ (Fin 3)) : tail v = toR4 (v 1, v 2) := rfl

private theorem inner_tail (v w : EuclideanSpace ℂ (Fin 3)) :
    ⟪tail v, tail w⟫_ℝ = Complex.re ⟪v, w⟫_ℂ - (conj (v 0) * w 0).re := by
  simp [tail_apply, toR4_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

/-- **The Jacobian of the coordinates** is one. -/
private theorem abs_det_tail {c : ℝ} (hc : 0 < c)
    (L : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3)) (h0 : L planeBasis.point 0 = c)
    {r : Fin 4 → ℝ} (hr : ∀ i, (L (planeBasis.vec i) 0).im + r i * c = 0) :
    |(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det fun i =>
      tail (L (planeBasis.vec i) + (r i * Complex.I : ℂ) • L planeBasis.point)| = 1 := by
  set b := L.symm (EuclideanSpace.single 0 1)
  have hL (v : EuclideanSpace ℂ (Fin 3)) : L v 0 = ⟪b, v⟫_ℂ := by
    rw [← L.inner_map_map, L.apply_symm_apply, EuclideanSpace.inner_single_left]
    simp
  have hb0 : b 0 = c := by
    have h1 : ⟪b, planeBasis.point⟫_ℂ = conj (b 0) := by
      simp [planeBasis, EuclideanSpace.inner_single_right]
    rw [← Complex.conj_conj (b 0), ← h1, ← hL, h0, Complex.conj_ofReal]
  have hb : (b 1).re ^ 2 + (b 1).im ^ 2 + (b 2).re ^ 2 + (b 2).im ^ 2 = 1 - c ^ 2 := by
    have h1 : ‖b‖ ^ 2 = 1 := by
      rw [L.symm.norm_map, PiLp.norm_single, norm_one, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hb0, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h1
    linarith
  -- the first coordinates of the frame
  let S : Fin 4 → ℝ := ![(b 1).re, (b 1).im, (b 2).im, (b 2).re]
  let R : Fin 4 → ℝ := ![-(b 1).im, (b 1).re, (b 2).re, -(b 2).im]
  have hSR (i : Fin 4) : L (planeBasis.vec i) 0 = S i + R i * Complex.I := by
    rw [hL]
    apply Complex.ext <;> fin_cases i <;>
      simp [planeBasis, EuclideanSpace.inner_single_right, S, R]
  have hr' (i : Fin 4) : R i = -(r i * c) := by
    have h1 := hr i
    rw [hSR] at h1
    simp at h1
    linarith
  set D : Fin 4 → EuclideanSpace ℂ (Fin 3) := fun i =>
    L (planeBasis.vec i) + (r i * Complex.I : ℂ) • L planeBasis.point with hD
  have hD0 (i : Fin 4) : D i 0 = S i := by
    have h1 : D i 0 = L (planeBasis.vec i) 0 + r i * Complex.I * L planeBasis.point 0 := rfl
    rw [h1, hSR, h0, hr']
    push_cast
    ring
  have hDD (i k : Fin 4) : Complex.re ⟪D i, D k⟫_ℂ = (if i = k then 1 else 0) + r i * r k := by
    simp only [hD, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      L.inner_map_map, planeBasis.inner_vec_point, planeBasis.inner_point_vec,
      planeBasis.inner_point_point, mul_zero, add_zero, zero_add, mul_one, Complex.add_re]
    rw [← RCLike.re_eq_complex_re, planeBasis.re_inner_vec]
    simp [mul_comm]
  -- the matrix of the inner products
  let V : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => tail (D i) j
  let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i => ![r i, S i]
  let B : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![r, -S]
  have hV : V * V.transpose = 1 + A * B := by
    ext i k
    have h1 : (V * V.transpose) i k = ⟪tail (D i), tail (D k)⟫_ℝ := by
      rw [Matrix.mul_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h1, inner_tail, hDD, hD0, hD0, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp [A, B]
    ring
  have hdet : (V * V.transpose).det = 1 := by
    have h1 : B * A = !![∑ i, r i * r i, ∑ i, r i * S i; -∑ i, S i * r i, -∑ i, S i * S i] := by
      ext i k
      fin_cases i <;> fin_cases k <;> simp [A, B, Matrix.mul_apply]
    have h2 : (∑ i, r i * r i) * c ^ 2 = 1 - c ^ 2 := by
      rw [← hb, Finset.sum_mul]
      have h3 (i : Fin 4) : r i * r i * c ^ 2 = R i ^ 2 := by rw [hr']; ring
      simp only [h3, Fin.sum_univ_four, R]
      simp
      ring
    have h4 : (∑ i, S i * r i) * c = 0 := by
      rw [Finset.sum_mul]
      have h3 (i : Fin 4) : S i * r i * c = -(S i * R i) := by rw [hr']; ring
      simp only [h3, Fin.sum_univ_four, S, R]
      simp
      ring
    have h5 : ∑ i, S i * S i = 1 - c ^ 2 := by
      rw [← hb, Fin.sum_univ_four]
      simp [S]
      ring
    have h6 := (mul_eq_zero.1 h4).resolve_right hc.ne'
    rw [hV, Matrix.det_one_add_mul_comm, Matrix.det_fin_two, h1]
    simp [h6, h5]
    linarith
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, ← sq_abs] at hdet
  rw [Basis.det_apply, ← Matrix.det_transpose]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 hdet

/-- The unit vector in a line whose first coordinate is positive. -/
private def unitVec (x : ProjectivePlane) : EuclideanSpace ℂ (Fin 3) :=
  latitudeCover.lift (some 0) x planeBasis.point

/-- The point with the given last two coordinates of the unit vector. -/
private def ballMap (y : EuclideanSpace ℝ (Fin 4)) : ProjectivePlane :=
  ProjectivePlane.chartInv 0 ((√(1 - ‖y‖ ^ 2))⁻¹ • y)

private theorem chartInv_smul {c : ℝ} (hc : c ≠ 0) {v : Fin 3 → ℂ} (hv : v ≠ 0) (h : v 0 = c) :
    ProjectivePlane.chartInv 0 (c⁻¹ • toR4 (v 1, v 2)) = ProjectivePlane.mk ⟨v, hv⟩ := by
  refine ProjectivePlane.mk_eq_mk_iff.2 ⟨(c : ℂ)⁻¹, funext fun k => ?_⟩
  have h1 : toR4.symm (c⁻¹ • toR4 (v 1, v 2)) = c⁻¹ • (v 1, v 2) := by
    rw [map_smul, toR4.symm_apply_apply]
  refine Eq.trans ?_ (congrFun (congrArg (ProjectivePlane.vec 0) h1) k).symm
  fin_cases k
  · exact (congrArg _ h).trans (inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hc))
  · simp [ProjectivePlane.vec]
  · simp [ProjectivePlane.vec]

private theorem exists_unitVec {x : ProjectivePlane} (hx : x ∈ ProjectivePlane.affine 0) :
    ∃ c : ℝ, 0 < c ∧ unitVec x 0 = c ∧ c ^ 2 + ‖tail (unitVec x)‖ ^ 2 = 1 ∧
      ballMap (tail (unitVec x)) = x := by
  obtain ⟨v, hv, rfl, h1, r, hr, hi⟩ := exists_norm_eq_one hx
  have h2 : unitVec (ProjectivePlane.mk ⟨v, hv⟩) = WithLp.toLp 2 v :=
    lift_planeCover_point hv h1 hr hi
  have h3 : r ^ 2 + ‖tail (WithLp.toLp 2 v)‖ ^ 2 = 1 := by
    have h := congrArg (· ^ 2) h1
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hi, Complex.norm_real] at h
    rw [tail_apply, norm_toR4_sq]
    simpa [add_assoc] using h
  refine ⟨r, hr, by rw [h2]; exact hi, by rw [h2]; exact h3, ?_⟩
  rw [h2, ballMap, ← eq_sub_of_add_eq h3, Real.sqrt_sq hr.le]
  exact chartInv_smul hr.ne' hv hi

private theorem tail_unitVec_ballMap {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ < 1) :
    tail (unitVec (ballMap y)) = y := by
  have h0 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  obtain ⟨⟨z, w⟩, rfl⟩ := toR4.surjective y
  have hc := Real.sqrt_pos.2 h0
  have hv : (![(√(1 - ‖toR4 (z, w)‖ ^ 2) : ℂ), z, w] : Fin 3 → ℂ) ≠ 0 := fun h =>
    hc.ne' (Complex.ofReal_eq_zero.1 (congrFun h 0))
  refine (congrArg (fun x => tail (unitVec x)) (chartInv_smul hc.ne' hv rfl)).trans
    (congrArg tail (lift_planeCover_point hv ?_ hc rfl))
  have h1 := norm_toR4_sq (z, w)
  have h2 := Real.sq_sqrt h0.le
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp
  linarith

private theorem contMDiffAt_ballMap {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ < 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4) ∞ ballMap y := by
  have h0 : 1 - ‖y‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg y]
  have h1 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => (√(1 - ‖y‖ ^ 2))⁻¹ • y) y :=
    (((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt h0).inv
      (Real.sqrt_ne_zero'.2 (by nlinarith [norm_nonneg y]))).smul contDiffAt_id
  exact (ProjectivePlane.contMDiff_chartInv 0 _).comp y h1.contMDiffAt

private theorem contMDiffAt_unitVec {x : ProjectivePlane} (hx : x ∈ ProjectivePlane.affine 0) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ unitVec x :=
  ProjectiveCover.contMDiffAt_lift (C := latitudeCover) (k := some 0) hx planeBasis.point

private theorem image_ballMap :
    ballMap '' Metric.ball 0 1 = ProjectivePlane.affine 0 := by
  refine subset_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, -, rfl⟩
    exact ProjectivePlane.chartInv_mem_affine 0 _
  · obtain ⟨c, hc, -, h1, h2⟩ := exists_unitVec hx
    refine ⟨_, mem_ball_zero_iff.2 ?_, h2⟩
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 (by nlinarith)

/-- The chart about the origin of an affine plane. -/
private theorem chartAt_source (i : Fin 3) :
    (chartAt (EuclideanSpace ℝ (Fin 4)) (ProjectivePlane.chartInv i 0)).source =
      ProjectivePlane.affine i := by
  have h : ProjectivePlane.chartInv i 0 ∈
      ProjectivePlane.affine (ProjectivePlane.index (ProjectivePlane.chartInv i 0)) :=
    mem_chart_source (EuclideanSpace ℝ (Fin 4)) _
  have h1 : ProjectivePlane.index (ProjectivePlane.chartInv i 0) = i := by
    by_contra hne
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    refine ProjectivePlane.mk_mem_affine.1 h ?_
    rw [← hj]
    refine (ProjectivePlane.vec_succAbove i _ j).trans ?_
    rw [map_zero]
    fin_cases j <;> rfl
  exact congrArg ProjectivePlane.affine h1

/-- The coordinates and the map of the ball are inverse to each other. -/
private theorem mfderiv_ballMap {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ < 1) :
    Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4) ballMap y) ∧
      ∀ v : TangentSpace (𝓡 4) (ballMap y),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4) ballMap y (mfderiv (𝓡 4)
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun x => tail (unitVec x)) (ballMap y) v) = v := by
  have hx : ballMap y ∈ ProjectivePlane.affine 0 :=
    image_ballMap ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 hy)
  have h1 := (contMDiffAt_ballMap hy).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun x => tail (unitVec x))
      (ballMap y) :=
    (tail.contMDiff.contMDiffAt.comp _ (contMDiffAt_unitVec hx)).mdifferentiableAt
      (n := ∞) (by simp)
  have h3 := mfderiv_comp y h2 h1
  have h4 : (fun x => tail (unitVec x)) ∘ ballMap =ᶠ[𝓝 y] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
      using tail_unitVec_ballMap (mem_ball_zero_iff.1 hz)
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  let A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun x => tail (unitVec x)) (ballMap y)
  let B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4) ballMap y
  have h5 : A.toLinearMap * B.toLinearMap = 1 :=
    LinearMap.ext fun v => (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) => L v) h3).symm
  exact ⟨LeftInverse.injective (g := A) (LinearMap.congr_fun h5),
    LinearMap.congr_fun (mul_eq_one_comm.1 h5)⟩

/-- The determinant of the frame of the gauge in the coordinates. -/
private theorem abs_det_frameDeriv {x : ProjectivePlane} (hx : x ∈ ProjectivePlane.affine 0) :
    |(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det fun i =>
      frameDeriv (latitudeFrame.gauge (some 0)) i (fun x => tail (unitVec x)) x| = 1 := by
  set e := latitudeFrame.gauge (some 0)
  obtain ⟨c, hc, h0, -⟩ := exists_unitVec hx
  have h1 := (contMDiffAt_unitVec hx).mdifferentiableAt (by simp)
  have h2 (i : Fin 4) := ProjectiveCover.frameDeriv_lift_point (C := latitudeCover) (hE := by simp)
    (k := some 0) hx i
  have h3 (i : Fin 4) : frameDeriv e i (fun x => tail (unitVec x)) x = _ :=
    (frameDeriv_clm_apply e i tail h1).trans (congrArg tail (h2 i))
  rw [funext h3]
  refine abs_det_tail hc _ h0 fun i => ?_
  let P : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℝ := Complex.imCLM.comp
    ((EuclideanSpace.proj 0 : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ).restrictScalars ℝ)
  have h4 : (fun x => P (unitVec x)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(ProjectivePlane.isOpen_affine 0).mem_nhds hx] with y hy
    obtain ⟨c, -, h, -⟩ := exists_unitVec hy
    exact (congrArg Complex.im h).trans (Complex.ofReal_im c)
  have h5 : frameDeriv e i (fun x => P (unitVec x)) x = 0 := by
    rw [frameDeriv, h4.mfderiv_eq, mfderiv_const]
    rfl
  have h6 := (congrArg P (h2 i)).symm.trans ((frameDeriv_clm_apply e i P h1).symm.trans h5)
  have h7 : unitVec x 0 = latitudeCover.lift (some 0) x planeBasis.point 0 := rfl
  simpa [P, ← h7, h0] using h6

variable [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane]

private theorem volume_affine :
    latitudeFrame.volume (ProjectivePlane.affine 0) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  set e := latitudeFrame.gauge (some 0)
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  set μ := (finBasis ℝ (EuclideanSpace ℝ (Fin 4))).addHaar
  have hμ : (μ (parallelepiped b))⁻¹ • μ = volume := by
    rw [← frameVolume_vectorSpace_const μ b, frameVolume_vectorSpace_const volume b,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped, inv_one, one_smul]
  have h1 := frameVolume_image_eq_lintegral e (f := ballMap) (s := Metric.ball 0 1)
    (ProjectivePlane.chartInv 0 0) Metric.isOpen_ball.measurableSet
    (image_ballMap ▸ (ProjectivePlane.isOpen_affine 0).measurableSet) ?_
    ((image_ballMap.trans (chartAt_source 0).symm).subset)
    fun t ht => (contMDiffAt_ballMap (mem_ball_zero_iff.1 ht)).mdifferentiableAt (by simp)
  · rw [← latitudeFrame.frameVolume_gauge (some 0), ← image_ballMap, h1, ← hμ, Measure.smul_apply,
      smul_eq_mul, ← setLIntegral_const]
    refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun t ht => ?_
    have ht' := mem_ball_zero_iff.1 ht
    have hx : ballMap t ∈ ProjectivePlane.affine 0 := image_ballMap ▸ mem_image_of_mem _ ht
    obtain ⟨h2, h3⟩ := mfderiv_ballMap ht'
    refine (abs_det_mul_chartDensity_eq e ((chartAt_source 0).symm ▸ hx)
      ((contMDiffAt_ballMap ht').mdifferentiableAt (by simp)) h2
      (fun i => frameDeriv e i (fun x => tail (unitVec x)) (ballMap t))
      fun i => (h3 _).symm).trans ?_
    rw [addHaar_parallelepiped_eq_mul μ b, abs_det_frameDeriv hx, ENNReal.ofReal_one, one_mul]
  · intro y hy z hz h
    rw [← tail_unitVec_ballMap (mem_ball_zero_iff.1 hy), h,
      tail_unitVec_ballMap (mem_ball_zero_iff.1 hz)]

private theorem volume_compl_affine : latitudeFrame.volume (ProjectivePlane.affine 0)ᶜ = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
    LinearMap.ker (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).toLinearMap
  have hS : (finBasis ℝ (EuclideanSpace ℝ (Fin 4))).addHaar S = 0 := by
    refine Measure.addHaar_submodule _ S fun h => ?_
    have h1 : EuclideanSpace.single 0 1 ∈ S := h ▸ Submodule.mem_top
    simp [S] at h1
  have hS' : MeasurableSet (S : Set (EuclideanSpace ℝ (Fin 4))) :=
    S.closed_of_finiteDimensional.measurableSet
  have h1 (i : Fin 3) : latitudeFrame.volume (ProjectivePlane.chartInv i '' S) = 0 := by
    have hinj : InjOn (ProjectivePlane.chartInv i) (S : Set (EuclideanSpace ℝ (Fin 4))) :=
      (LeftInverse.injective (ProjectivePlane.chartFun_chartInv i)).injOn
    refine (frameVolume_image_eq_lintegral _ (ProjectivePlane.chartInv i 0) hS'
      (hS'.image_of_continuousOn_injOn (ProjectivePlane.continuous_chartInv i).continuousOn hinj)
      hinj ?_ fun t _ => (ProjectivePlane.contMDiff_chartInv i t).mdifferentiableAt
        (by simp)).trans (setLIntegral_measure_zero _ _ hS)
    rw [chartAt_source]
    rintro _ ⟨y, -, rfl⟩
    exact ProjectivePlane.chartInv_mem_affine i y
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null h1)
  obtain ⟨i, hi⟩ := ProjectivePlane.exists_mem_affine x
  refine mem_iUnion.2 ⟨i, ProjectivePlane.chartFun i x, ?_, ProjectivePlane.chartInv_chartFun hi⟩
  obtain ⟨v, rfl⟩ := ProjectivePlane.surjective_mk x
  have h2 : v.1 0 = 0 := not_not.1 fun h => hx (ProjectivePlane.mk_mem_affine.2 h)
  have h3 : i.succAbove 0 = 0 := by
    have h4 : i ≠ 0 := fun h => ProjectivePlane.mk_mem_affine.1 hi (h ▸ h2)
    exact Fin.succAbove_ne_zero_zero h4
  simp [S, ProjectivePlane.chartFun, ProjectivePlane.coord_mk, toR4_apply, h3, h2]

/-- **The volume of the projective plane.** -/
theorem volume_latitudeFrame_univ :
    latitudeFrame.volume univ = ENNReal.ofReal (Real.pi ^ 2 / 2) := by
  rw [← measure_add_measure_compl (ProjectivePlane.isOpen_affine 0).measurableSet,
    volume_compl_affine, add_zero, volume_affine,
    InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
  simp

end FurtherProofs.InstantonKnot
