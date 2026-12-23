/-
The tautological line bundle over a complex projective space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Lift

/-!
# The tautological line bundle

The points of a complex projective space are lines in a unitary space.  The lifts contain a unit
vector of each line, and the connection is the orthogonal projection of the derivative.

## Main definitions

* `FurtherProofs.InstantonKnot.ProjectiveCover.tautologicalLine`: the line bundle.
* `FurtherProofs.InstantonKnot.ProjectiveCover.linearSection`: the projections of a vector.

## Main results

* `FurtherProofs.InstantonKnot.ProjectiveCover.phase_div_phase_tautologicalLine`: the changes of
  gauge.
* `FurtherProofs.InstantonKnot.ProjectiveCover.gaugeCurvature_tautologicalLine`: the curvature.
* `FurtherProofs.InstantonKnot.ProjectiveCover.read_gradient_linearSection`: the derivatives of
  the projections of a vector.
-/

open scoped InnerProductSpace Manifold ContDiff Topology ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.ProjectiveCover

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {n : ℕ} {B : ProjectiveBasis ℂ W n} {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {C : ProjectiveCover B I M} {k l : C.Index}
  {x : M}

omit [IsScalarTower ℝ ℂ W] in
/-- The unit vectors of two lifts differ by their inner product. -/
theorem lift_point_eq_inner_smul (hk : x ∈ C.source k) (hl : x ∈ C.source l) :
    C.lift k x B.point = ⟪C.lift l x B.point, C.lift k x B.point⟫_ℂ • C.lift l x B.point := by
  obtain ⟨c, hc⟩ := C.exists_smul hk hl
  rw [hc, inner_smul_right, (C.lift l x).inner_map_map, B.inner_point_point, mul_one]

omit [IsScalarTower ℝ ℂ W] in
/-- The inner product of the unit vectors of two lifts has absolute value one. -/
theorem norm_inner_lift_point (hk : x ∈ C.source k) (hl : x ∈ C.source l) :
    ‖⟪C.lift k x B.point, C.lift l x B.point⟫_ℂ‖ = 1 := by
  have h := congrArg norm (lift_point_eq_inner_smul hl hk)
  rwa [norm_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, B.norm_point,
    mul_one, eq_comm] at h

variable [IsManifold I ∞ M] [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
  {hE : Module.finrank ℝ E = n}

open scoped Classical in
/-- The phase from the unit vector of the first lift to that of the lift `k`. -/
private def phase (C : ProjectiveCover B I M) (hE : Module.finrank ℝ E = n) (k : C.Index) (x : M) :
    Circle :=
  if x ∈ C.source k then Circle.exp (Complex.arg
    ⟪C.lift k x B.point, C.lift ((C.toFrameCover hE).first x) x B.point⟫_ℂ) else 1

private theorem coe_phase (hk : x ∈ C.source k) : (C.phase hE k x : ℂ) =
    ⟪C.lift k x B.point, C.lift ((C.toFrameCover hE).first x) x B.point⟫_ℂ := by
  have h := norm_inner_lift_point hk ((C.toFrameCover hE).mem_source_first x)
  rw [phase, if_pos hk, Circle.coe_exp]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I
    ⟪C.lift k x B.point, C.lift ((C.toFrameCover hE).first x) x B.point⟫_ℂ]
  rw [h]
  simp

private theorem phase_div_phase (hk : x ∈ C.source k) (hl : x ∈ C.source l) :
    ((C.phase hE k x / C.phase hE l x : Circle) : ℂ) =
      ⟪C.lift k x B.point, C.lift l x B.point⟫_ℂ := by
  have hf := (C.toFrameCover hE).mem_source_first x
  rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, coe_phase hk, coe_phase hl,
    inner_conj_symm]
  conv_rhs => rw [lift_point_eq_inner_smul hl hf]
  rw [inner_smul_right, mul_comm]

private theorem measurable_phase (k : C.Index) :
    @Measurable M ℂ (borel M) (borel ℂ) fun x => C.phase hE k x := by
  have h (l : C.Index) : ContinuousOn (fun x => ⟪C.lift k x B.point, C.lift l x B.point⟫_ℂ)
      (C.source k ∩ C.source l) :=
    ((C.contMDiffOn_lift k B.point).continuousOn.mono inter_subset_left).inner
      ((C.contMDiffOn_lift l B.point).continuousOn.mono inter_subset_right)
  exact (C.toFrameCover hE).measurable_of_continuousOn (C.isOpen_source k) h 1
    (fun x hx => coe_phase hx) fun x hx => by simp [phase, hx]

/-- The rate of rotation. -/
private def rate (C : ProjectiveCover B I M) (hE : Module.finrank ℝ E = n) (k : C.Index) (i : Fin n)
    (x : M) : ℝ :=
  (⟪C.lift k x B.point,
    frameDeriv (C.toMetricFrame hE).frame i (fun y => C.lift k y B.point) x⟫_ℂ).im

private theorem sum_turn_rate (k : C.Index) (i : Fin n) (x : M) :
    ∑ j, (C.toMetricFrame hE).turn k x i j * C.rate hE k j x = (⟪C.lift k x B.point,
      frameDeriv ((C.toMetricFrame hE).gauge k) i (fun y => C.lift k y B.point) x⟫_ℂ).im := by
  have h : frameDeriv ((C.toMetricFrame hE).gauge k) i (fun y => C.lift k y B.point) x =
      ∑ j, (C.toMetricFrame hE).turn k x i j •
        frameDeriv (C.toMetricFrame hE).frame j (fun y => C.lift k y B.point) x :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun p _ => map_smul _ _ _)
  rw [h, inner_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rate, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  exact (Complex.im_ofReal_mul _ _).symm

/-- The inner product as a bilinear map over the real numbers. -/
private def innerBilin (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] : W →L[ℝ] W →L[ℝ] ℂ :=
  (LinearMap.mk₂ ℝ (fun v w : W => ⟪v, w⟫_ℂ) inner_add_left
    (fun r v w => by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r v, inner_smul_left, RCLike.conj_ofReal,
        RCLike.real_smul_eq_coe_mul])
    inner_add_right fun r v w => by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r w, inner_smul_right,
        RCLike.real_smul_eq_coe_mul]).toContinuousBilinearMap

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
private theorem frameDeriv_inner {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (i : ι)
    {f g : M → W} (hf : MDifferentiableAt I 𝓘(ℝ, W) f x) (hg : MDifferentiableAt I 𝓘(ℝ, W) g x) :
    frameDeriv e i (fun y => ⟪f y, g y⟫_ℂ) x =
      ⟪frameDeriv e i f x, g x⟫_ℂ + ⟪f x, frameDeriv e i g x⟫_ℂ :=
  frameDeriv_fun_bilin e i (innerBilin W) hf hg

omit [IsScalarTower ℝ ℂ W] [IsManifold I ∞ M] [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_lift (hk : x ∈ C.source k) (w : W) :
    MDifferentiableAt I 𝓘(ℝ, W) (fun y => C.lift k y w) x :=
  (contMDiffAt_lift hk w).mdifferentiableAt (by simp)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The derivative of a unit vector in the direction of the vector is imaginary. -/
private theorem inner_frameDeriv_lift {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (i : ι)
    (hk : x ∈ C.source k) :
    ⟪C.lift k x B.point, frameDeriv e i (fun y => C.lift k y B.point) x⟫_ℂ =
      (⟪C.lift k x B.point, frameDeriv e i (fun y => C.lift k y B.point) x⟫_ℂ).im * Complex.I := by
  have h1 := frameDeriv_inner e i (mdifferentiableAt_lift hk B.point)
    (mdifferentiableAt_lift hk B.point)
  have h2 : (fun y => ⟪C.lift k y B.point, C.lift k y B.point⟫_ℂ) = fun _ => 1 :=
    funext fun y => by rw [(C.lift k y).inner_map_map, B.inner_point_point]
  rw [h2, frameDeriv_fun_const, ← inner_conj_symm] at h1
  generalize ⟪C.lift k x B.point, frameDeriv e i (fun y => C.lift k y B.point) x⟫_ℂ = z at h1 ⊢
  have h3 := congrArg Complex.re h1
  apply Complex.ext <;> simp at h3 ⊢
  linarith

/-- **The tautological line bundle**, with the connection which projects the derivative. -/
def tautologicalLine (C : ProjectiveCover B I M) (hE : Module.finrank ℝ E = n) :
    LineBundle (C.toMetricFrame hE) where
  phase := C.phase hE
  measurable_phase := measurable_phase
  contMDiffOn_phase k l := by
    have h : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => ⟪C.lift k x B.point, C.lift l x B.point⟫_ℂ)
        (C.source k ∩ C.source l) :=
      (innerBilin W).isBoundedBilinearMap.contDiff.contMDiff.comp_contMDiffOn
        (((C.contMDiffOn_lift k B.point).mono inter_subset_left).prodMk_space
          ((C.contMDiffOn_lift l B.point).mono inter_subset_right))
    exact h.congr fun x hx => phase_div_phase hx.1 hx.2
  rate := C.rate hE
  contMDiffOn_rate k i := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have h (x : M) (hx : x ∈ C.source k) : ContMDiffAt I 𝓘(ℝ) ∞ (fun x => (⟪C.lift k x B.point,
        frameDeriv ((C.toMetricFrame hE).gauge k) i (fun y => C.lift k y B.point) x⟫_ℂ).im) x :=
      Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x
        ((innerBilin W).isBoundedBilinearMap.contDiff.contMDiff.contMDiffAt.comp x
          ((contMDiffAt_lift hx B.point).prodMk_space (contMDiffAt_frameDeriv
            (((C.toMetricFrame hE).isLocalFrameOn_gauge k).contMDiffAt
              ((C.toMetricFrame hE).isOpen_source k) hx i) (contMDiffAt_lift hx B.point))))
    exact fun x hx => (h x hx).contMDiffWithinAt.congr (fun y _ => sum_turn_rate k i y)
      (sum_turn_rate k i x)
  frameDeriv_phase k l i x hk hl := by
    have hk' : x ∈ C.source k := hk
    have hl' : x ∈ C.source l := hl
    have h1 : (fun y => ((C.phase hE k y / C.phase hE l y : Circle) : ℂ)) =ᶠ[𝓝 x]
        fun y => ⟪C.lift k y B.point, C.lift l y B.point⟫_ℂ := by
      filter_upwards [(C.isOpen_source k).mem_nhds hk, (C.isOpen_source l).mem_nhds hl]
        with y hy hy' using phase_div_phase hy hy'
    set e := (C.toMetricFrame hE).frame with he
    have h2 : frameDeriv e i (fun y => ((C.phase hE k y / C.phase hE l y : Circle) : ℂ)) x =
        frameDeriv e i (fun y => ⟪C.lift k y B.point, C.lift l y B.point⟫_ℂ) x :=
      congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L (e i x)) h1.mfderiv_eq
    have h3 : ⟪frameDeriv e i (fun y => C.lift k y B.point) x, C.lift l x B.point⟫_ℂ =
        ⟪C.lift k x B.point, C.lift l x B.point⟫_ℂ * conj (C.rate hE k i x * Complex.I) := by
      conv_lhs => rw [lift_point_eq_inner_smul hl' hk']
      rw [inner_smul_right, ← inner_conj_symm _ (C.lift k x B.point), inner_frameDeriv_lift e i hk']
      rfl
    have h4 : ⟪C.lift k x B.point, frameDeriv e i (fun y => C.lift l y B.point) x⟫_ℂ =
        ⟪C.lift k x B.point, C.lift l x B.point⟫_ℂ * (C.rate hE l i x * Complex.I) := by
      conv_lhs => rw [lift_point_eq_inner_smul hk' hl']
      rw [inner_smul_left, inner_conj_symm, inner_frameDeriv_lift e i hl']
      rfl
    rw [h2, phase_div_phase hk hl, frameDeriv_inner e i (mdifferentiableAt_lift hk' B.point)
      (mdifferentiableAt_lift hl' B.point), h3, h4]
    simp
    ring

/-- The changes of gauge are the inner products of the unit vectors. -/
theorem phase_div_phase_tautologicalLine (hk : x ∈ C.source k) (hl : x ∈ C.source l) :
    (((C.tautologicalLine hE).phase k x / (C.tautologicalLine hE).phase l x : Circle) : ℂ) =
      ⟪C.lift k x B.point, C.lift l x B.point⟫_ℂ :=
  phase_div_phase hk hl

private theorem gaugeForm_apply (hk : x ∈ C.source k) (i : Fin n) (v : ℂ) :
    (C.tautologicalLine hE).toMetricBundle.gaugeForm k i x v = ⟪C.lift k x B.point,
      frameDeriv ((C.toMetricFrame hE).gauge k) i (fun y => C.lift k y B.point) x⟫_ℂ * v := by
  rw [inner_frameDeriv_lift _ i hk, ← sum_turn_rate]
  refine (MetricBundle.gaugeForm_apply _ _ _ _).trans ?_
  rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, mul_assoc, mul_assoc, ← Complex.real_smul, ← Complex.real_smul]
  rfl

/-- The derivative of the unit vector along the frame. -/
private theorem exists_frameDeriv_lift (hk : x ∈ C.source k) (i : Fin n) : ∃ c : ℂ, conj c = -c ∧
    frameDeriv ((C.toMetricFrame hE).gauge k) i (fun y => C.lift k y B.point) x =
      C.lift k x (B.vec i + c • B.point) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := C.isotropyForm_mem hk i (hE := hE)
  obtain ⟨-, h2, c, hc⟩ := h1
  refine ⟨c, conj_eq_neg_of_apply_eq_smul B.norm_point h2 hc, ?_⟩
  refine (frameDeriv_clm_apply _ i (ContinuousLinearMap.apply ℝ W B.point)
    ((contMDiffAt_liftMap hk).mdifferentiableAt (by simp))).trans ?_
  rw [frameDeriv_liftMap]
  change C.lift k x (shear ℂ B.point (B.vec i) B.point + C.isotropyForm hE k i x B.point) = _
  rw [hc, B.shear_point _ (B.inner_vec_point i)]

variable (C hE) in
/-- The orthogonal projections of a vector to the lines, as a section. -/
def linearSection (w : W) (x : M) : ℂ :=
  ⟪C.lift ((C.toFrameCover hE).first x) x B.point, w⟫_ℂ

/-- The orthogonal projections of a vector in a gauge. -/
theorem read_linearSection (hk : x ∈ C.source k) (w : W) :
    (C.tautologicalLine hE).toMetricBundle.read k (C.linearSection hE w) x =
      ⟪C.lift k x B.point, w⟫_ℂ := by
  refine (congrArg (· * C.linearSection hE w x) (coe_phase hk)).trans ?_
  conv_rhs => rw [lift_point_eq_inner_smul hk ((C.toFrameCover hE).mem_source_first x),
    inner_smul_left, inner_conj_symm]
  rfl

theorem isSmooth_linearSection (w : W) :
    (C.tautologicalLine hE).toMetricBundle.IsSmooth (C.linearSection hE w) := fun k =>
  (((innerBilin W).flip w).contMDiff.comp_contMDiffOn (C.contMDiffOn_lift k B.point)).congr
    fun _ hx => read_linearSection hx w

/-- The covariant derivatives of the projections of a vector. -/
theorem read_gradient_linearSection (hk : x ∈ C.source k) (w : W) (i : Fin n) :
    (C.tautologicalLine hE).toMetricBundle.forms.read k
      ((C.tautologicalLine hE).toMetricBundle.gradient (C.linearSection hE w)) x i =
        ⟪C.lift k x (B.vec i), w⟫_ℂ := by
  obtain ⟨c, hc, h1⟩ := exists_frameDeriv_lift hk i (hE := hE)
  have h2 : (C.tautologicalLine hE).toMetricBundle.read k (C.linearSection hE w) =ᶠ[𝓝 x]
      fun y => ⟪C.lift k y B.point, w⟫_ℂ := by
    filter_upwards [(C.isOpen_source k).mem_nhds hk] with y hy using read_linearSection hy w
  have h3 := frameDeriv_inner ((C.toMetricFrame hE).gauge k) i (mdifferentiableAt_lift hk B.point)
    (mdifferentiableAt_const (c := w))
  have h4 : frameDeriv ((C.toMetricFrame hE).gauge k) i
      ((C.tautologicalLine hE).toMetricBundle.read k (C.linearSection hE w)) x = _ :=
    (congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L ((C.toMetricFrame hE).gauge k i x))
      h2.mfderiv_eq).trans h3
  refine (MetricBundle.forms_read_gradient hk ((isSmooth_linearSection w).isDiffAt x) i).trans ?_
  rw [h4, gaugeForm_apply hk, h2.self_of_nhds, frameDeriv_fun_const, h1]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hc, (C.lift k x).inner_map_map, B.inner_point_vec, B.inner_point_point, inner_zero_right]
  ring

variable [BoundarylessManifold I M]

/-- **The curvature of the tautological line bundle.** -/
theorem gaugeCurvature_tautologicalLine (hk : x ∈ C.source k) (i j : Fin n) :
    (C.tautologicalLine hE).toMetricBundle.gaugeCurvature k i j x 1 =
      ⟪B.vec i, B.vec j⟫_ℂ - ⟪B.vec j, B.vec i⟫_ℂ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set T := C.toMetricFrame hE
  set F := (C.tautologicalLine hE).toMetricBundle
  set u : M → W := fun y => C.lift k y B.point
  have hu : ContMDiffAt I 𝓘(ℝ, W) ∞ u x := contMDiffAt_lift hk B.point
  have hT (i : Fin n) := (T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk i
  have h1 (i j : Fin n) : frameDeriv (T.gauge k) i (F.gaugeForm k j) x 1 =
      ⟪frameDeriv (T.gauge k) i u x, frameDeriv (T.gauge k) j u x⟫_ℂ +
        ⟪u x, frameDeriv (T.gauge k) i (frameDeriv (T.gauge k) j u) x⟫_ℂ := by
    refine (frameDeriv_clm_apply _ i (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ))
      ((F.contMDiffAt_gaugeForm hk j).mdifferentiableAt (by simp))).symm.trans ?_
    rw [← frameDeriv_inner _ i (hu.mdifferentiableAt (by simp))
      ((contMDiffAt_frameDeriv (hT j) hu).mdifferentiableAt (by simp))]
    have h2 : (fun y => ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) (F.gaugeForm k j y)) =ᶠ[𝓝 x]
        fun y => ⟪u y, frameDeriv (T.gauge k) j u y⟫_ℂ := by
      filter_upwards [(C.isOpen_source k).mem_nhds hk] with y hy
      exact (gaugeForm_apply hy j 1).trans (mul_one _)
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L (T.gauge k i x)) h2.mfderiv_eq
  have h2 : ∑ m, T.bracket k i j m x • F.gaugeForm k m x 1 =
      ⟪u x, frameDeriv (T.gauge k) i (frameDeriv (T.gauge k) j u) x⟫_ℂ -
        ⟪u x, frameDeriv (T.gauge k) j (frameDeriv (T.gauge k) i u) x⟫_ℂ := by
    rw [← inner_sub_right, T.frameDeriv_gauge_frameDeriv_sub hk (hu.of_le ENat.LEInfty.out) i j,
      inner_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) _ (frameDeriv _ m u x), inner_smul_right]
    exact (congrArg (T.bracket k i j m x • ·)
      ((gaugeForm_apply hk m 1).trans (mul_one _))).trans Complex.real_smul
  have h3 : F.gaugeForm k i x (F.gaugeForm k j x 1) = F.gaugeForm k j x (F.gaugeForm k i x 1) := by
    refine (gaugeForm_apply hk i _).trans (Eq.trans ?_ (gaugeForm_apply hk j _).symm)
    rw [gaugeForm_apply hk i, gaugeForm_apply hk j]
    ring
  obtain ⟨c, hc, h4⟩ := exists_frameDeriv_lift hk i (hE := hE)
  obtain ⟨d, hd, h5⟩ := exists_frameDeriv_lift hk j (hE := hE)
  have h6 (v w : W) (a b : ℂ) : ⟪C.lift k x (v + a • B.point), C.lift k x (w + b • B.point)⟫_ℂ =
      ⟪v, w⟫_ℂ + b * ⟪v, B.point⟫_ℂ + conj a * (⟪B.point, w⟫_ℂ + b) := by
    rw [(C.lift k x).inner_map_map, inner_add_left, inner_add_right, inner_smul_left,
      inner_add_right, inner_smul_right, inner_smul_right, B.inner_point_point, mul_one]
  change frameDeriv (T.gauge k) i (F.gaugeForm k j) x 1 -
    frameDeriv (T.gauge k) j (F.gaugeForm k i) x 1 +
      (F.gaugeForm k i x (F.gaugeForm k j x 1) - F.gaugeForm k j x (F.gaugeForm k i x 1)) -
        (∑ m, T.bracket k i j m x • F.gaugeForm k m x) 1 = _
  rw [h3, h1, h1, sum_apply]
  simp only [smul_apply]
  rw [h2, h4, h5, h6, h6, hc, hd]
  simp only [B.inner_vec_point, B.inner_point_vec]
  ring

end FurtherProofs.InstantonKnot.ProjectiveCover
