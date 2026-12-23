/-
The tautological line bundle of complex projective spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Basic

/-!
# The tautological line bundle

The points of a complex projective space are lines, and these lines are the fibres of a line bundle
with the connection of the surrounding vector space.

## Main definition

* `FurtherProofs.InstantonKnot.ProjectiveCover.line`: the tautological line bundle.

## Main results

* `FurtherProofs.InstantonKnot.ProjectiveCover.gaugeCurvature_line`: its curvature.
* `FurtherProofs.InstantonKnot.ProjectiveCover.isKaehler_line`: its curvature over the projective
  plane is a multiple of the Kähler form.
-/

open scoped InnerProductSpace Manifold ContDiff Topology Quaternion ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.ProjectiveCover

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {n : ℕ} {B : ProjectiveBasis ℂ W n}
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (C : ProjectiveCover B I M) {k l m : C.Index} {x : M}

/-- The phase between the unit vectors of two lifts. -/
def change (k l : C.Index) (x : M) : Circle :=
  direction ⟪C.lift k x B.point, C.lift l x B.point⟫_ℂ

variable {C}

omit [IsScalarTower ℝ ℂ W] in
theorem coe_change (hk : x ∈ C.source k) (hl : x ∈ C.source l) :
    (C.change k l x : ℂ) = ⟪C.lift k x B.point, C.lift l x B.point⟫_ℂ := by
  obtain ⟨c, hc⟩ := C.exists_smul hl hk
  have h1 : ⟪C.lift k x B.point, C.lift l x B.point⟫_ℂ = c := by
    rw [hc, inner_smul_right, (C.lift k x).inner_map_map, B.inner_point_point, mul_one]
  have h2 : ‖c‖ = 1 := by
    have h := congrArg norm hc
    rwa [norm_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, B.norm_point,
      mul_one, eq_comm] at h
  have h3 := norm_mul_direction c
  rw [h2, Complex.ofReal_one, one_mul] at h3
  rw [change, h1, h3]

omit [IsScalarTower ℝ ℂ W] in
theorem lift_point_eq_change (hk : x ∈ C.source k) (hl : x ∈ C.source l) :
    C.lift l x B.point = (C.change k l x : ℂ) • C.lift k x B.point := by
  obtain ⟨c, hc⟩ := C.exists_smul hl hk
  rw [coe_change hk hl, hc, inner_smul_right, (C.lift k x).inner_map_map, B.inner_point_point,
    mul_one]

omit [IsScalarTower ℝ ℂ W] in
theorem change_mul_change (hk : x ∈ C.source k) (hl : x ∈ C.source l) (hm : x ∈ C.source m) :
    C.change k l x * C.change l m x = C.change k m x := by
  refine Subtype.ext ?_
  rw [Circle.coe_mul, coe_change hk hm, lift_point_eq_change hl hm, lift_point_eq_change hk hl,
    inner_smul_right, inner_smul_right, (C.lift k x).inner_map_map, B.inner_point_point, mul_one,
    mul_comm]

omit [IsScalarTower ℝ ℂ W] in
theorem contMDiffOn_coe_change (k l : C.Index) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => (C.change k l x : ℂ)) (C.source k ∩ C.source l) :=
  fun x hx => ((contDiff_inner (𝕜 := ℂ) (E := W)).contMDiff.contMDiffAt.comp x
    ((contMDiffAt_lift hx.1 B.point).prodMk_space
      (contMDiffAt_lift hx.2 B.point))).contMDiffWithinAt.congr
        (fun _ hy => coe_change hy.1 hy.2) (coe_change hx.1 hx.2)

variable (C) in
/-- The potential of the connection on the lines, for the unit vectors of a lift. -/
def rate {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (k : C.Index) (i : ι) (x : M) : ℝ :=
  Complex.im ⟪C.lift k x B.point, frameDeriv e i (fun y => C.lift k y B.point) x⟫_ℂ

/-- The inner product as a bilinear map over the real numbers. -/
private def innerBilin : W →L[ℝ] W →L[ℝ] ℂ :=
  (LinearMap.mk₂ ℝ (fun v w : W => ⟪v, w⟫_ℂ) inner_add_left
    (fun r v w => by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r v, inner_smul_left, RCLike.conj_ofReal,
        RCLike.real_smul_eq_coe_mul])
    inner_add_right fun r v w => by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r w, inner_smul_right,
        RCLike.real_smul_eq_coe_mul]).mkContinuous₂ 1 fun v w => by
      rw [one_mul]
      exact norm_inner_le_norm v w

section Rate

variable {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (i : ι)

theorem inner_frameDeriv_lift (hk : x ∈ C.source k) :
    ⟪C.lift k x B.point, frameDeriv e i (fun y => C.lift k y B.point) x⟫_ℂ =
      C.rate e k i x * Complex.I := by
  have hd : MDifferentiableAt I 𝓘(ℝ, W) (fun y => C.lift k y B.point) x :=
    (contMDiffAt_lift hk B.point).mdifferentiableAt (by simp)
  have h1 := frameDeriv_fun_bilin e i innerBilin hd hd
  have h2 : (fun y => innerBilin (C.lift k y B.point) (C.lift k y B.point)) = fun _ => (1 : ℂ) :=
    funext fun y => ((C.lift k y).inner_map_map _ _).trans B.inner_point_point
  rw [h2, frameDeriv_fun_const] at h1
  have h3 : ⟪frameDeriv e i (fun y => C.lift k y B.point) x, C.lift k x B.point⟫_ℂ +
      ⟪C.lift k x B.point, frameDeriv e i (fun y => C.lift k y B.point) x⟫_ℂ = 0 := h1.symm
  rw [← inner_conj_symm] at h3
  have h4 := congrArg Complex.re h3
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h4
  refine Complex.ext ?_ ?_
  · simp
    linarith
  · simp [rate]

/-- The connection of the line changes with the lift. -/
theorem frameDeriv_change (hk : x ∈ C.source k) (hl : x ∈ C.source l) :
    frameDeriv e i (fun y => (C.change k l y : ℂ)) x =
      ((C.rate e l i x - C.rate e k i x : ℝ) : ℂ) * Complex.I * (C.change k l x : ℂ) := by
  have hdk : MDifferentiableAt I 𝓘(ℝ, W) (fun y => C.lift k y B.point) x :=
    (contMDiffAt_lift hk B.point).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (C.change k l y : ℂ)) x :=
    ((contMDiffOn_coe_change k l).contMDiffAt (((C.isOpen_source k).inter
      (C.isOpen_source l)).mem_nhds ⟨hk, hl⟩)).mdifferentiableAt (by simp)
  have h1 := frameDeriv_fun_bilin e i
    (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] W →L[ℝ] W) hg hdk
  have h2 : (fun y => C.lift l y B.point) =ᶠ[𝓝 x] fun y =>
      (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] W →L[ℝ] W) (C.change k l y : ℂ)
        (C.lift k y B.point) := by
    filter_upwards [(C.isOpen_source k).mem_nhds hk, (C.isOpen_source l).mem_nhds hl]
      with y hy hy' using lift_point_eq_change hy hy'
  have h3 : frameDeriv e i (fun y => C.lift l y B.point) x =
      frameDeriv e i (fun y => (C.change k l y : ℂ)) x • C.lift k x B.point +
        (C.change k l x : ℂ) • frameDeriv e i (fun y => C.lift k y B.point) x :=
    (congrArg (fun L : TangentSpace I x →L[ℝ] W => L (e i x)) h2.mfderiv_eq).trans h1
  have h4 := inner_frameDeriv_lift e i hl
  rw [h3, lift_point_eq_change hk hl, inner_smul_left, inner_add_right, inner_smul_right,
    inner_smul_right, inner_frameDeriv_lift e i hk, (C.lift k x).inner_map_map,
    B.inner_point_point] at h4
  have h5 := conj_mul_circle (C.change k l x)
  push_cast
  linear_combination (C.change k l x : ℂ) * h4 - (frameDeriv e i
    (fun y => (C.change k l y : ℂ)) x + C.change k l x * (C.rate e k i x * Complex.I)) * h5

end Rate

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] [IsManifold I ∞ M]

open scoped Classical in
variable (C) in
/-- The phase from the unit vector of the first lift to that of the lift `k`. -/
def phase (hE : Module.finrank ℝ E = n) (k : C.Index) (x : M) : Circle :=
  if x ∈ C.source k then C.change k ((C.toFrameCover hE).first x) x else 1

variable {hE : Module.finrank ℝ E = n}

theorem phase_of_mem (hk : x ∈ C.source k) :
    C.phase hE k x = C.change k ((C.toFrameCover hE).first x) x :=
  if_pos hk

theorem phase_div_phase (hk : x ∈ C.source k) (hl : x ∈ C.source l) :
    C.phase hE k x / C.phase hE l x = C.change k l x := by
  rw [phase_of_mem hk, phase_of_mem hl, div_eq_iff_eq_mul,
    change_mul_change hk hl ((C.toFrameCover hE).mem_source_first x)]

/-- The potential along the frame of a gauge. -/
theorem rate_gauge (k l : C.Index) (i : Fin n) (x : M) :
    C.rate ((C.toMetricFrame hE).gauge l) k i x =
      ∑ j, (C.toMetricFrame hE).turn l x i j • C.rate (C.toMetricFrame hE).frame k j x := by
  have h : frameDeriv ((C.toMetricFrame hE).gauge l) i (fun y => C.lift k y B.point) x =
      ∑ j, (C.toMetricFrame hE).turn l x i j •
        frameDeriv (C.toMetricFrame hE).frame j (fun y => C.lift k y B.point) x := by
    refine (map_sum (mfderiv I 𝓘(ℝ, W) (fun y => C.lift k y B.point) x) _ _).trans ?_
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  rw [rate, h, inner_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  simp [rate]

omit [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
/-- The potential is smooth. -/
theorem contMDiffAt_rate {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {i : ι}
    (he : ContMDiffAt I I.tangent ∞ (fun x => (⟨x, e i x⟩ : TangentBundle I M)) x)
    (hk : x ∈ C.source k) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (C.rate e k i) x :=
  Complex.imCLM.contMDiff.contMDiffAt.comp x
    ((contDiff_inner (𝕜 := ℂ) (E := W)).contMDiff.contMDiffAt.comp x
      ((contMDiffAt_lift hk B.point).prodMk_space
        (contMDiffAt_frameDeriv he (contMDiffAt_lift hk B.point))))

variable (C) in
/-- **The tautological line bundle.**  In the gauge `k` the unit vector of the lift `k` is the
section of norm one. -/
def line (hE : Module.finrank ℝ E = n) : LineBundle (C.toMetricFrame hE) where
  phase := C.phase hE
  measurable_phase k := (C.toFrameCover hE).measurable_of_continuousOn (C.isOpen_source k)
    (f := fun l x => (C.change k l x : ℂ)) (fun l => (contMDiffOn_coe_change k l).continuousOn) 1
    (fun x hx => by rw [phase_of_mem hx]) fun x hx => by simp [phase, hx]
  contMDiffOn_phase k l := (contMDiffOn_coe_change k l).congr fun x hx => by
    rw [phase_div_phase hx.1 hx.2]
  rate := C.rate (C.toMetricFrame hE).frame
  contMDiffOn_rate k i x hx := by
    refine ((contMDiffAt_rate
      (((C.toMetricFrame hE).isLocalFrameOn_gauge k).contMDiffAt
        ((C.toMetricFrame hE).isOpen_source k) hx i) hx).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)).contMDiffWithinAt
    exact (rate_gauge k k i y).symm
  frameDeriv_phase k l i x hk hl := by
    have h : (fun y => ((C.phase hE k y / C.phase hE l y : Circle) : ℂ)) =ᶠ[𝓝 x]
        fun y => (C.change k l y : ℂ) := by
      filter_upwards [(C.isOpen_source k).mem_nhds hk, (C.isOpen_source l).mem_nhds hl]
        with y hy hy' using by rw [phase_div_phase hy hy']
    rw [phase_div_phase hk hl, ← frameDeriv_change _ i hk hl, frameDeriv, frameDeriv, h.mfderiv_eq]
    rfl

variable [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
/-- The derivative of the unit vector of a lift along the frame of the gauge. -/
theorem frameDeriv_lift_point (hk : x ∈ C.source k) (i : Fin n) :
    frameDeriv ((C.toMetricFrame hE).gauge k) i (fun y => C.lift k y B.point) x =
      C.lift k x (B.vec i) + (C.rate ((C.toMetricFrame hE).gauge k) k i x * Complex.I : ℂ) •
        C.lift k x B.point := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨c, hc⟩ := (isotropyForm_mem (hE := hE) hk i).2.2
  have h1 : frameDeriv ((C.toMetricFrame hE).gauge k) i (fun y => C.lift k y B.point) x =
      C.lift k x (B.vec i) + c • C.lift k x B.point := by
    refine (frameDeriv_clm_apply _ i (ContinuousLinearMap.apply ℝ W B.point)
      ((contMDiffAt_liftMap hk).mdifferentiableAt (by simp))).trans ?_
    rw [frameDeriv_liftMap, ← map_smul, ← map_add, ← hc]
    exact congrArg (fun w => C.lift k x (w + C.isotropyForm hE k i x B.point))
      (B.shear_point _ (B.inner_vec_point i))
  have h2 := inner_frameDeriv_lift ((C.toMetricFrame hE).gauge k) i hk
  rw [h1, inner_add_right, inner_smul_right, (C.lift k x).inner_map_map,
    (C.lift k x).inner_map_map, B.inner_point_vec, B.inner_point_point, zero_add, mul_one] at h2
  rw [h1, h2]

/-- The curvature of the tautological line bundle. -/
theorem frameDeriv_rate_sub (hk : x ∈ C.source k) (i j : Fin n) :
    frameDeriv ((C.toMetricFrame hE).gauge k) i (C.rate ((C.toMetricFrame hE).gauge k) k j) x -
        frameDeriv ((C.toMetricFrame hE).gauge k) j (C.rate ((C.toMetricFrame hE).gauge k) k i) x -
        ∑ m, (C.toMetricFrame hE).bracket k i j m x * C.rate ((C.toMetricFrame hE).gauge k) k m x =
      2 * Complex.im ⟪B.vec i, B.vec j⟫_ℂ := by
  set e := (C.toMetricFrame hE).gauge k with he
  have hs (i : Fin n) : ContMDiffAt I I.tangent ∞ (fun x => (⟨x, e i x⟩ : TangentBundle I M)) x :=
    ((C.toMetricFrame hE).isLocalFrameOn_gauge k).contMDiffAt
      ((C.toMetricFrame hE).isOpen_source k) hk i
  have hv : ContMDiffAt I 𝓘(ℝ, W) ∞ (fun y => C.lift k y B.point) x := contMDiffAt_lift hk B.point
  have h1 (i j : Fin n) : frameDeriv e i (C.rate e k j) x =
      Complex.im ⟪frameDeriv e i (fun y => C.lift k y B.point) x,
        frameDeriv e j (fun y => C.lift k y B.point) x⟫_ℂ +
      Complex.im ⟪C.lift k x B.point,
        frameDeriv e i (frameDeriv e j fun y => C.lift k y B.point) x⟫_ℂ := by
    have h2 := (contMDiffAt_frameDeriv (hs j) hv).mdifferentiableAt (n := ∞) (by simp)
    have h3 := hv.mdifferentiableAt (n := ∞) (by simp)
    have h4 := frameDeriv_fun_bilin e i innerBilin h3 h2
    have h5 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => innerBilin (C.lift k y B.point)
        (frameDeriv e j (fun y => C.lift k y B.point) y)) x :=
      ((contDiff_inner (𝕜 := ℂ) (E := W)).contMDiff.contMDiffAt.comp x
        (hv.prodMk_space (contMDiffAt_frameDeriv (hs j) hv))).mdifferentiableAt (n := ∞) (by simp)
    refine (frameDeriv_clm_apply e i Complex.imCLM h5).trans ?_
    rw [h4, map_add]
    rfl
  have h2 := (C.toMetricFrame hE).frameDeriv_gauge_frameDeriv_sub hk
    (hv.of_le (WithTop.coe_le_coe.2 le_top)) i j
  rw [← he] at h2
  have h3 := congrArg (fun w => Complex.im ⟪C.lift k x B.point, w⟫_ℂ) h2
  have h4 (m : Fin n) : Complex.im ⟪C.lift k x B.point, (C.toMetricFrame hE).bracket k i j m x •
      frameDeriv e m (fun y => C.lift k y B.point) x⟫_ℂ =
        (C.toMetricFrame hE).bracket k i j m x * C.rate e k m x := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
    simp [rate]
  have h5 (i j : Fin n) : Complex.im ⟪frameDeriv e i (fun y => C.lift k y B.point) x,
      frameDeriv e j (fun y => C.lift k y B.point) x⟫_ℂ = Complex.im ⟪B.vec i, B.vec j⟫_ℂ := by
    rw [frameDeriv_lift_point hk, frameDeriv_lift_point hk]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      LinearIsometryEquiv.inner_map_map, B.inner_vec_point, B.inner_point_vec,
      B.inner_point_point]
    simp
  have h6 : Complex.im ⟪B.vec j, B.vec i⟫_ℂ = -Complex.im ⟪B.vec i, B.vec j⟫_ℂ := by
    rw [← inner_conj_symm, Complex.conj_im]
  simp only [inner_sub_right, inner_sum, Complex.sub_im, Complex.im_sum, h4] at h3
  rw [h1, h1, h5, h5, h6]
  linarith

/-- **The curvature** of the tautological line bundle. -/
theorem gaugeCurvature_line (hk : x ∈ C.source k) (i j : Fin n) :
    (C.line hE).gaugeCurvature k i j x = 2 * Complex.im ⟪B.vec i, B.vec j⟫_ℂ := by
  have h (i : Fin n) : (C.line hE).gaugeRate k i = C.rate ((C.toMetricFrame hE).gauge k) k i :=
    funext fun y => (rate_gauge k k i y).symm
  have h1 := frameDeriv_rate_sub (hE := hE) hk i j
  simp only [← h] at h1
  exact h1

/-- **On the projective plane** the curvature is a multiple of the Kähler form. -/
theorem isKaehler_line (C : ProjectiveCover planeBasis I M) (hE : Module.finrank ℝ E = 4) :
    (C.line hE).toQuaternionBundle.IsKaehler := fun k x hk => by
  refine ⟨(2 : ℝ) • (timesJ ∘ₗ LinearMap.mulLeft ℝ Complex.I ∘ₗ partJ).toContinuousLinearMap,
    fun v => ?_, fun i j => ContinuousLinearMap.ext fun v => ?_⟩
  · have h1 : ‖partJ v‖ ≤ ‖v‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [← Complex.normSq_eq_norm_sq, sq, ← Quaternion.normSq_eq_norm_mul_self,
        Quaternion.normSq_def', Complex.normSq_apply]
      show v.imJ * v.imJ + v.imK * v.imK ≤ _
      nlinarith [sq_nonneg v.re, sq_nonneg v.imI]
    have h2 : ‖timesJ (Complex.I * partJ v)‖ = ‖partJ v‖ := by
      rw [show timesJ (Complex.I * partJ v) = ofPair 0 (Complex.I * partJ v) from rfl,
        norm_ofPair_zero, norm_mul, Complex.norm_I, one_mul]
    rw [_root_.smul_apply, norm_smul, Real.norm_two]
    exact mul_le_mul_of_nonneg_left (h2.trans_le h1) two_pos.le
  · have h1 : Complex.im ⟪planeBasis.vec i, planeBasis.vec j⟫_ℂ = kaehlerMatrix i j := by
      fin_cases i <;> fin_cases j <;>
        simp [planeBasis, kaehlerMatrix, EuclideanSpace.inner_single_left]
    rw [LineBundle.gaugeCurvature_toQuaternionBundle hk, gaugeCurvature_line hk, h1, mul_comm,
      mul_smul]
    rfl

end FurtherProofs.InstantonKnot.ProjectiveCover
