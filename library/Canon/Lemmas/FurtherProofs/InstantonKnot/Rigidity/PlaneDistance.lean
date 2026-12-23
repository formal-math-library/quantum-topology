/-
The squared cosine of the distance to a point of the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Basic

/-!
# The distance on the projective plane

For the metric of Fubini and Study the cosine of the distance of two points of a complex projective
space is the length of the projection of a unit vector of one line to the other line.  The
derivatives of its square are computed in a moving frame.

## Main definition

* `FurtherProofs.InstantonKnot.ProjectiveCover.cosineSq`: the square of the cosine.

## Main results

* `FurtherProofs.InstantonKnot.laplacian_trivial`: the Laplacian of a function in a gauge.
* `FurtherProofs.InstantonKnot.ProjectiveCover.laplacian_cosineSq`: its Laplacian.
* `FurtherProofs.InstantonKnot.ProjectiveCover.isCosineSq_cosineSq`: the case of planes.
* `FurtherProofs.InstantonKnot.exists_isCosineSq_planeCover`: the case of the projective plane.
-/

open scoped InnerProductSpace Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.MonopoleKnot (laplacian)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {u : M → ℝ} {x : M}
  {k : T.Index}

private theorem read_gradient_trivial (hk : x ∈ T.source k) (hu : MDifferentiableAt I 𝓘(ℝ) u x)
    (i : Fin n) : (MetricBundle.trivial T ℝ).forms.read k
      ((MetricBundle.trivial T ℝ).gradient u) x i = frameDeriv (T.gauge k) i u x := by
  refine (MetricBundle.forms_read_gradient hk (MetricBundle.isDiffAt_trivial.2 hu) i).trans ?_
  simp [MetricBundle.gaugeForm_apply, MetricBundle.trivial]
  rfl

/-- The length of the gradient of a function in a gauge. -/
theorem norm_sq_gradient_trivial (hk : x ∈ T.source k) (hu : MDifferentiableAt I 𝓘(ℝ) u x) :
    ‖(MetricBundle.trivial T ℝ).gradient u x‖ ^ 2 = ∑ i, frameDeriv (T.gauge k) i u x ^ 2 := by
  rw [← ((MetricBundle.trivial T ℝ).forms.turn k x).norm_map, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg (fun t : ℝ => ‖t‖ ^ 2) (read_gradient_trivial hk hu i)).trans (by simp)

/-- The Laplacian of a function in a gauge. -/
theorem laplacian_trivial (hk : x ∈ T.source k) (hu : ContMDiffAt I 𝓘(ℝ) ∞ u x) :
    laplacian (MetricBundle.trivial T ℝ) u x =
      ∑ i, (frameDeriv (T.gauge k) i (frameDeriv (T.gauge k) i u) x -
        ∑ m, T.leviCivita k i i m x * frameDeriv (T.gauge k) m u x) := by
  set F := MetricBundle.trivial T ℝ
  have hs : F.IsSmoothAt u x := hu
  have h1 (i : Fin n) : (fun y => F.forms.read k (F.gradient u) y i) =ᶠ[𝓝 x]
      frameDeriv (T.gauge k) i u := by
    filter_upwards [hs.eventually_isDiffAt, (T.isOpen_source _).mem_nhds hk] with y hy hky
      using read_gradient_trivial hky (MetricBundle.isDiffAt_trivial.1 hy) i
  have h2 (i : Fin n) := MetricBundle.sum_turn_forms_deriv hk hs.gradient.isDiffAt i i
  have h3 (p q : Fin n) : ∑ i, T.turn k x i p * T.turn k x i q =
      (1 : Matrix (Fin n) (Fin n) ℝ) p q := congrFun (congrFun (T.transpose_mul_turn k x) p) q
  have h4 : laplacian F u x = ∑ i, ∑ p, ∑ q, (T.turn k x i p * T.turn k x i q) •
      F.turn k x (F.forms.deriv p (F.gradient u) x q) := by
    rw [Finset.sum_comm, laplacian, MetricBundle.divergence]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h3, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  rw [h4]
  refine Finset.sum_congr rfl fun i _ => (h2 i).trans ?_
  have h5 : frameDeriv (T.gauge k) i (fun y => F.forms.read k (F.gradient u) y i) x =
      frameDeriv (T.gauge k) i (frameDeriv (T.gauge k) i u) x :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (T.gauge k i x)) (h1 i).mfderiv_eq
  have h6 : ∑ p, T.turn k x i p • F.form k p x (F.forms.read k (F.gradient u) x i) = 0 :=
    Finset.sum_eq_zero fun p _ => smul_zero _
  rw [h5, h6, add_zero]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => congrArg _ (h1 m).eq_of_nhds)

end Gauge

namespace ProjectiveCover

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {n : ℕ} {B : ProjectiveBasis ℂ W n} {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] (C : ProjectiveCover B I M) {c : W} {k : C.Index} {x : M}

/-- The squared length of the projection of the vector `c` to the line that belongs to a point. -/
def cosineSq (c : W) (x : M) : ℝ :=
  ‖⟪c, C.lift (C.exists_mem_source x).choose x B.point⟫_ℂ‖ ^ 2

variable {C}

omit [IsScalarTower ℝ ℂ W] in
theorem cosineSq_eq (hk : x ∈ C.source k) : C.cosineSq c x = ‖⟪c, C.lift k x B.point⟫_ℂ‖ ^ 2 := by
  obtain ⟨a, ha⟩ := C.exists_smul (C.exists_mem_source x).choose_spec hk
  have h := congrArg norm ha
  rw [norm_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, B.norm_point,
    mul_one] at h
  rw [cosineSq, ha, inner_smul_right, norm_mul, ← h, one_mul]

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {hE : Module.finrank ℝ E = n}

/-- The real inner product of two complex numbers. -/
private def dot : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ

private theorem dot_apply (z w : ℂ) : dot z w = z.re * w.re + z.im * w.im := by
  refine (Complex.inner z w).trans ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

variable (c) in
/-- The inner product with the vector `c`. -/
private def pair : W →L[ℝ] ℂ := (innerSL ℂ c).restrictScalars ℝ

/-- The derivative of the inner product with a vector of the moving frame. -/
private theorem frameDeriv_pair (hk : x ∈ C.source k) (i : Fin n) (w : W) :
    frameDeriv ((C.toMetricFrame hE).gauge k) i (fun y => ⟪c, C.lift k y w⟫_ℂ) x =
      ⟪c, C.lift k x (shear ℂ B.point (B.vec i) w + C.isotropyForm hE k i x w)⟫_ℂ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := (contMDiffAt_liftMap hk).mdifferentiableAt (n := ∞) (by simp)
  have h2 := frameDeriv_clm_apply ((C.toMetricFrame hE).gauge k) i
    ((pair c).comp (ContinuousLinearMap.apply ℝ W w)) h1
  refine h2.trans ?_
  rw [frameDeriv_liftMap]
  rfl

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mdifferentiableAt_pair (hk : x ∈ C.source k) (w : W) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => ⟪c, C.lift k y w⟫_ℂ) x :=
  ((pair c).contMDiff.contMDiffAt.comp x (contMDiffAt_lift hk w)).mdifferentiableAt
    (n := ∞) (by simp)

omit [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem cosineSq_eventuallyEq (hk : x ∈ C.source k) : C.cosineSq c =ᶠ[𝓝 x]
    fun y => dot ⟪c, C.lift k y B.point⟫_ℂ ⟪c, C.lift k y B.point⟫_ℂ := by
  filter_upwards [(C.isOpen_source k).mem_nhds hk] with y hy
  rw [cosineSq_eq hy]
  exact (real_inner_self_eq_norm_sq _).symm

/-- The derivative of the squared cosine. -/
private theorem frameDeriv_cosineSq (hk : x ∈ C.source k) (i : Fin n) :
    frameDeriv ((C.toMetricFrame hE).gauge k) i (C.cosineSq c) x =
      2 * dot ⟪c, C.lift k x B.point⟫_ℂ ⟪c, C.lift k x (B.vec i)⟫_ℂ := by
  set e := (C.toMetricFrame hE).gauge k with he
  have hd := mdifferentiableAt_pair (c := c) hk B.point
  have h1 : frameDeriv e i (C.cosineSq c) x = frameDeriv e i (fun y =>
      dot ⟪c, C.lift k y B.point⟫_ℂ ⟪c, C.lift k y B.point⟫_ℂ) x :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) (cosineSq_eventuallyEq hk).mfderiv_eq
  obtain ⟨-, h2, a, ha⟩ := isotropyForm_mem (hE := hE) hk i
  have h3 : a.re = 0 := by
    have h := congrArg Complex.re (conj_eq_neg_of_apply_eq_smul B.norm_point h2 ha)
    simp at h
    linarith
  rw [h1, frameDeriv_fun_bilin e i dot hd hd, he, frameDeriv_pair hk, ha,
    B.shear_point _ (B.inner_vec_point i), map_add, map_smul, inner_add_right, inner_smul_right]
  simp only [dot_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, h3]
  ring

variable [BoundarylessManifold I M]

/-- The second derivatives of the squared cosine. -/
private theorem frameDeriv_frameDeriv_cosineSq (hk : x ∈ C.source k) (i : Fin n) :
    frameDeriv ((C.toMetricFrame hE).gauge k) i
        (frameDeriv ((C.toMetricFrame hE).gauge k) i (C.cosineSq c)) x -
      ∑ m, (C.toMetricFrame hE).leviCivita k i i m x *
        frameDeriv ((C.toMetricFrame hE).gauge k) m (C.cosineSq c) x =
      2 * ‖⟪c, C.lift k x (B.vec i)⟫_ℂ‖ ^ 2 - 2 * ‖⟪c, C.lift k x B.point⟫_ℂ‖ ^ 2 := by
  set e := (C.toMetricFrame hE).gauge k with he
  have h1 : frameDeriv e i (C.cosineSq c) =ᶠ[𝓝 x] fun y => ((2 : ℝ) • dot)
      ⟪c, C.lift k y B.point⟫_ℂ ⟪c, C.lift k y (B.vec i)⟫_ℂ := by
    filter_upwards [(C.isOpen_source k).mem_nhds hk] with y hy using frameDeriv_cosineSq hy i
  have h2 : frameDeriv e i (frameDeriv e i (C.cosineSq c)) x = frameDeriv e i (fun y =>
      ((2 : ℝ) • dot) ⟪c, C.lift k y B.point⟫_ℂ ⟪c, C.lift k y (B.vec i)⟫_ℂ) x :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h1.mfderiv_eq
  have hf := isotropyForm_mem (hE := hE) hk i
  obtain ⟨a, ha⟩ := hf.2.2
  have h3 : a.re = 0 := by
    have h := congrArg Complex.re (conj_eq_neg_of_apply_eq_smul B.norm_point hf.2.1 ha)
    simp at h
    linarith
  obtain ⟨-, h4, h5⟩ := B.lie_shear_vec hf ha i
  have h6 : ⟪B.vec i, B.vec i⟫_ℂ = 1 := by
    have h := B.re_inner_vec i i
    rw [if_pos rfl] at h
    exact Complex.ext h (inner_self_im (𝕜 := ℂ) _)
  let P : W →L[ℝ] ℂ := (pair c).comp (C.liftMap k x)
  have hP (w : W) : ⟪c, C.lift k x w⟫_ℂ = P w := rfl
  have hPc (b : ℂ) (w : W) : P (b • w) = b * P w := by
    rw [← hP, ← hP, map_smul, inner_smul_right]
  have h7 : P (C.isotropyForm hE k i x (B.vec i)) = a * P (B.vec i) +
      ∑ m, (C.toMetricFrame hE).leviCivita k i i m x • P (B.vec m) := by
    have h := congrArg P (B.eq_sum h4)
    simp only [← h5, ← leviCivita_toMetricFrame hk, map_sub, map_sum, map_smul, hPc] at h
    rw [← h]
    ring
  have h8 : P (shear ℂ B.point (B.vec i) (B.vec i)) = -P B.point := by
    rw [shear_apply, B.inner_point_vec, h6, zero_smul, one_smul, zero_sub, map_neg]
  rw [h2, frameDeriv_fun_bilin e i _ (mdifferentiableAt_pair hk _) (mdifferentiableAt_pair hk _),
    he]
  simp only [frameDeriv_pair hk, frameDeriv_cosineSq hk, hP, map_add P, h7, h8, ha, hPc,
    B.shear_point _ (B.inner_vec_point i)]
  have h9 : dot (P B.point)
      (∑ m, (C.toMetricFrame hE).leviCivita k i i m x • P (B.vec m)) =
        ∑ m, (C.toMetricFrame hE).leviCivita k i i m x * dot (P B.point) (P (B.vec m)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => map_smul _ _ _
  have h10 (z w : ℂ) : ((2 : ℝ) • dot) z w = 2 * dot z w := rfl
  simp only [h10, map_add (dot (P B.point)), h9, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [dot_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, h3]
  ring

omit [FiniteDimensional ℝ W] in
/-- The basis of the complement is orthonormal. -/
private theorem sum_sq_re_inner {w : W} (hw : ⟪B.point, w⟫_ℂ = 0) :
    ∑ m, (⟪B.vec m, w⟫_ℂ).re ^ 2 = ‖w‖ ^ 2 := by
  have h1 : ‖w‖ ^ 2 = reInner ℂ w w := (inner_self_eq_norm_sq (𝕜 := ℂ) w).symm
  have h2 := congrArg (reInner ℂ w) (B.eq_sum hw)
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul, reInner_apply, ← inner_conj_symm, RCLike.conj_re]
  exact pow_two _

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] in
/-- The squared lengths of the coordinates of a unit vector. -/
private theorem sum_coordinates (hc : ‖c‖ = 1) (k : C.Index) (x : M) :
    ∑ i, ‖⟪c, C.lift k x (B.vec i)⟫_ℂ‖ ^ 2 = 2 * (1 - ‖⟪c, C.lift k x B.point⟫_ℂ‖ ^ 2) ∧
    ∑ i, dot ⟪c, C.lift k x B.point⟫_ℂ ⟪c, C.lift k x (B.vec i)⟫_ℂ ^ 2 =
      ‖⟪c, C.lift k x B.point⟫_ℂ‖ ^ 2 * (1 - ‖⟪c, C.lift k x B.point⟫_ℂ‖ ^ 2) := by
  set w := (C.lift k x).symm c with hw
  have h1 (v : W) : ⟪c, C.lift k x v⟫_ℂ = ⟪w, v⟫_ℂ := by
    rw [← (C.lift k x).inner_map_map w, hw, (C.lift k x).apply_symm_apply]
  set s := ⟪B.point, w⟫_ℂ with hs
  set w' := w - s • B.point with hw'
  have h2 : ⟪B.point, w'⟫_ℂ = 0 := by
    rw [hw', inner_sub_right, inner_smul_right, B.inner_point_point, mul_one, sub_self]
  have h3 (i : Fin n) : ⟪w, B.vec i⟫_ℂ = (starRingEnd ℂ) ⟪B.vec i, w'⟫_ℂ := by
    rw [inner_conj_symm, hw', inner_sub_left, inner_smul_left, B.inner_point_vec, mul_zero,
      sub_zero]
  have h4 : ‖w'‖ ^ 2 = 1 - ‖s‖ ^ 2 := by
    have h : ‖w‖ ^ 2 = ‖w'‖ ^ 2 + ‖s • B.point‖ ^ 2 := by
      have h := norm_add_sq (𝕜 := ℂ) w' (s • B.point)
      rw [inner_smul_right, ← inner_conj_symm, h2, map_zero, mul_zero, map_zero, mul_zero,
        add_zero, hw', sub_add_cancel] at h
      exact h
    rw [norm_smul, B.norm_point, mul_one, hw, LinearIsometryEquiv.norm_map, hc, one_pow] at h
    linarith
  have h5 : ⟪w, B.point⟫_ℂ = (starRingEnd ℂ) s := (inner_conj_symm _ _).symm
  have h6 : ∑ i, (⟪B.vec i, w'⟫_ℂ).im ^ 2 = ‖w'‖ ^ 2 := by
    have h := sum_sq_re_inner (B := B) (w := Complex.I • w')
      (by rw [inner_smul_right, h2, mul_zero])
    rw [norm_smul, Complex.norm_I, one_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by simp [inner_smul_right]
  have h7 : ∑ i, (⟪B.vec i, w'⟫_ℂ).re ^ 2 = ‖w'‖ ^ 2 := sum_sq_re_inner h2
  have h8 : ∑ i, (⟪B.vec i, (starRingEnd ℂ) s • w'⟫_ℂ).re ^ 2 = (‖s‖ * ‖w'‖) ^ 2 := by
    rw [← RCLike.norm_conj s, ← norm_smul]
    exact sum_sq_re_inner (by rw [inner_smul_right, h2, mul_zero])
  simp only [h1, h3, h5, RCLike.norm_conj]
  constructor
  · have h (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [h ⟪_, w'⟫_ℂ, Finset.sum_add_distrib, h6, h7, h4]
    ring
  · rw [← h4, ← mul_pow, ← h8]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, dot_apply, Complex.mul_re, Complex.conj_im, Complex.conj_im,
      Complex.conj_re, Complex.conj_re]
    ring

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] in
/-- The squared cosine is smooth. -/
theorem contMDiff_cosineSq (C : ProjectiveCover B I M) (c : W) :
    ContMDiff I 𝓘(ℝ) ∞ (C.cosineSq c) := fun x => by
  obtain ⟨k, hk⟩ := C.exists_mem_source x
  have h := (pair c).contMDiff.contMDiffAt.comp x (contMDiffAt_lift hk B.point)
  exact ((contDiff_norm_sq ℝ (E := ℂ)).contMDiff.contMDiffAt.comp x h).congr_of_eventuallyEq
    (eventually_of_mem ((C.isOpen_source k).mem_nhds hk) fun y hy => cosineSq_eq hy)

omit [BoundarylessManifold I M] in
/-- The length of the gradient of the squared cosine. -/
theorem norm_sq_gradient_cosineSq (hc : ‖c‖ = 1) (x : M) :
    ‖(MetricBundle.trivial (C.toMetricFrame hE) ℝ).gradient (C.cosineSq c) x‖ ^ 2 =
      4 * C.cosineSq c x * (1 - C.cosineSq c x) := by
  obtain ⟨k, hk⟩ := C.exists_mem_source x
  rw [norm_sq_gradient_trivial (k := k) hk ((C.contMDiff_cosineSq c).mdifferentiableAt (by simp))]
  simp only [frameDeriv_cosineSq hk, mul_pow, ← Finset.mul_sum, (sum_coordinates hc k x).2,
    cosineSq_eq hk]
  ring

/-- **The Laplacian of the squared cosine.** -/
theorem laplacian_cosineSq (hc : ‖c‖ = 1) (x : M) :
    laplacian (MetricBundle.trivial (C.toMetricFrame hE) ℝ) (C.cosineSq c) x =
      4 - (2 * n + 4) * C.cosineSq c x := by
  obtain ⟨k, hk⟩ := C.exists_mem_source x
  rw [laplacian_trivial (k := k) hk (C.contMDiff_cosineSq c x)]
  simp only [frameDeriv_frameDeriv_cosineSq hk, Finset.sum_sub_distrib, ← Finset.mul_sum,
    (sum_coordinates hc k x).1, cosineSq_eq hk]
  simp
  ring

/-- **The squared cosine of the distance** on a complex projective plane. -/
theorem isCosineSq_cosineSq {B : ProjectiveBasis ℂ W 4} {C : ProjectiveCover B I M}
    (hE : Module.finrank ℝ E = 4) (hC : ∀ {k l : C.Index} {x y : M}, x ∈ C.source k →
      y ∈ C.source l → ∀ {a : ℂ}, C.lift k x B.point = a • C.lift l y B.point → x = y)
    {p : M} {k : C.Index} (hk : p ∈ C.source k) :
    (C.toMetricFrame hE).IsCosineSq p (C.cosineSq (C.lift k p B.point)) := by
  set c := C.lift k p B.point with hc
  have h1 (l : C.Index) (x : M) : ‖C.lift l x B.point‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, B.norm_point]
  have h0 (l : C.Index) (x : M) : C.lift l x B.point ≠ 0 := fun h => by simpa [h] using h1 l x
  refine ⟨C.contMDiff_cosineSq c, ?_, fun x hx => ?_, norm_sq_gradient_cosineSq (h1 k p),
    fun x => (laplacian_cosineSq (h1 k p) x).trans (by push_cast; ring)⟩
  · rw [cosineSq_eq hk, hc, inner_self_eq_norm_sq_to_K, h1]
    simp
  · obtain ⟨l, hl⟩ := C.exists_mem_source x
    have h3 : ‖⟪c, C.lift l x B.point⟫_ℂ‖ ≤ 1 := by
      simpa [h1, hc] using norm_inner_le_norm (𝕜 := ℂ) c (C.lift l x B.point)
    rw [cosineSq_eq hl]
    refine (sq_lt_one_iff₀ (norm_nonneg _)).2 (h3.lt_of_ne fun h4 => hx ?_)
    obtain ⟨a, -, ha⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) (h0 k p) (h0 l x)).1
      (by rw [h1, h1, mul_one]; exact h4)
    exact hC hl hk ha

end ProjectiveCover

/-- **The squared cosine of the distance on the projective plane.** -/
theorem exists_isCosineSq_planeCover (p : Kirby.ProjectivePlane) :
    ∃ r, (planeCover.toMetricFrame (by simp)).IsCosineSq p r := by
  obtain ⟨k, hk⟩ := planeCover.exists_mem_source p
  exact ⟨_, ProjectiveCover.isCosineSq_cosineSq _
    (fun hx hy _ h => eq_of_lift_planeCover_eq hx hy h) hk⟩

end FurtherProofs.InstantonKnot
