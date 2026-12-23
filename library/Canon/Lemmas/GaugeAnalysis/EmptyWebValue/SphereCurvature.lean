/-
The curvature of a Riemannian manifold which is locally a unit sphere.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Lift

/-!
# The curvature of the unit sphere

Let a map from a Riemannian manifold of dimension `n` to the unit sphere of a space of dimension
`n + 1` carry the frames to orthonormal ones.  The point and the frame form a moving frame, and this
gives the Riemannian curvature.

## Main result

* `GaugeAnalysis.EmptyWebValue.riemann_of_sphere`: the curvature is constant.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold Filter FurtherProofs.InstantonKnot

noncomputable section

namespace GaugeAnalysis.EmptyWebValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {k : T.Index} {x : M} {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A unit vector with an orthonormal basis of its complement. -/
def sphereBasis (b : OrthonormalBasis (Fin (n + 1)) ℝ W) : ProjectiveBasis ℝ W n where
  point := b 0
  vec i := b i.succ
  norm_point := b.norm_eq_one 0
  inner_point_vec i := b.inner_eq_zero (Fin.succ_ne_zero i).symm
  re_inner_vec i j := by
    rw [b.inner_eq_ite]
    simp
  eq_sum {w} hw := by
    conv_lhs => rw [← b.sum_repr' w, Fin.sum_univ_succ, hw, zero_smul, zero_add]
    simp

variable {b : OrthonormalBasis (Fin (n + 1)) ℝ W} {f : M → W} {y : M} {U : Set M}

variable (T) in
/-- A point of the sphere with the images of a frame. -/
def pointFrame (k : T.Index) (f : M → W) (y : M) : Fin (n + 1) → W :=
  Fin.cons (f y) fun i => frameDeriv (T.gauge k) i f y

variable (T) in
/-- The moving frame of a map to the sphere. -/
def movingFrame (b : OrthonormalBasis (Fin (n + 1)) ℝ W) (k : T.Index) (f : M → W) (y : M) :
    W →L[ℝ] W :=
  ∑ j, (innerSL ℝ (b j)).smulRight (pointFrame T k f y j)

theorem movingFrame_apply (v : W) :
    movingFrame T b k f y v = ∑ j, ⟪b j, v⟫ • pointFrame T k f y j := by
  simp [movingFrame]

theorem movingFrame_basis (j : Fin (n + 1)) :
    movingFrame T b k f y (b j) = pointFrame T k f y j := by
  simp [movingFrame_apply, b.inner_eq_ite]

/-- On the open set `U` of the gauge `k` the map `f` to the unit sphere carries the frame to an
orthonormal one. -/
structure IsSphereMap (T : MetricFrame I M n) (k : T.Index) (f : M → W) (U : Set M) : Prop where
  isOpen : IsOpen U
  subset_source : U ⊆ T.source k
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, W) ∞ f U
  norm_eq_one {y : M} : y ∈ U → ‖f y‖ = 1
  inner_frameDeriv {y : M} (i j : Fin n) : y ∈ U →
    ⟪frameDeriv (T.gauge k) i f y, frameDeriv (T.gauge k) j f y⟫ = if i = j then 1 else 0

namespace IsSphereMap

variable (h : IsSphereMap T k f U)
include h

private theorem contMDiffAt (hy : y ∈ U) : ContMDiffAt I 𝓘(ℝ, W) ∞ f y :=
  h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy)

private theorem inner_apply_frameDeriv (hy : y ∈ U) (i : Fin n) :
    ⟪f y, frameDeriv (T.gauge k) i f y⟫ = 0 := by
  have hd := (h.contMDiffAt hy).mdifferentiableAt (by simp)
  have h1 := frameDeriv_fun_bilin (T.gauge k) i (innerSL ℝ) hd hd
  have h2 : (fun z => innerSL ℝ (f z) (f z)) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [h.isOpen.mem_nhds hy] with z hz
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, h.norm_eq_one hz, one_pow]
  have h3 : frameDeriv (T.gauge k) i (fun z => innerSL ℝ (f z) (f z)) y = 0 :=
    (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (T.gauge k i y)) h2.mfderiv_eq).trans
      (frameDeriv_fun_const _ _ _ _)
  rw [h3, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm] at h1
  linarith

private theorem orthonormal_pointFrame (hy : y ∈ U) : Orthonormal ℝ (pointFrame T k f y) := by
  refine orthonormal_iff_ite.2 fun i j => ?_
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · rw [if_pos rfl, real_inner_self_eq_norm_sq]
    exact (congrArg (· ^ 2) (h.norm_eq_one hy)).trans (one_pow 2)
  · exact (h.inner_apply_frameDeriv hy j).trans (if_neg (Fin.succ_ne_zero j).symm).symm
  · exact (real_inner_comm _ _).trans
      ((h.inner_apply_frameDeriv hy i).trans (if_neg (Fin.succ_ne_zero i)).symm)
  · refine (h.inner_frameDeriv i j hy).trans ?_
    simp

/-- The moving frame is an isometry. -/
theorem inner_movingFrame (hy : y ∈ U) (v w : W) :
    ⟪movingFrame T b k f y v, movingFrame T b k f y w⟫ = ⟪v, w⟫ := by
  rw [movingFrame_apply, movingFrame_apply, (h.orthonormal_pointFrame hy).inner_sum,
    ← b.sum_inner_mul_inner v w]
  simp [real_inner_comm]

variable [FiniteDimensional ℝ W]

private theorem adjoint_mul_movingFrame (hy : y ∈ U) :
    ContinuousLinearMap.adjoint (movingFrame T b k f y) * movingFrame T b k f y = 1 := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℝ fun w => ?_
  show ⟪w, ContinuousLinearMap.adjoint (movingFrame T b k f y) (movingFrame T b k f y v)⟫ = ⟪w, v⟫
  rw [ContinuousLinearMap.adjoint_inner_right, h.inner_movingFrame hy]

private theorem movingFrame_mul_adjoint (hy : y ∈ U) :
    movingFrame T b k f y * ContinuousLinearMap.adjoint (movingFrame T b k f y) = 1 := by
  have h1 : (ContinuousLinearMap.adjoint (movingFrame T b k f y)).toLinearMap *
      (movingFrame T b k f y).toLinearMap = 1 :=
    congrArg ContinuousLinearMap.toLinearMap (h.adjoint_mul_movingFrame (b := b) hy)
  exact ContinuousLinearMap.coe_injective (mul_eq_one_comm.1 h1)

private theorem contMDiffAt_movingFrame [FiniteDimensional ℝ E] (hy : y ∈ U) :
    ContMDiffAt I 𝓘(ℝ, W →L[ℝ] W) ∞ (movingFrame T b k f) y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine contMDiffAt_clm_of_apply fun v => ?_
  simp only [movingFrame_apply]
  refine ContMDiffAt.sum fun j _ => (contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := ⟪b j, v⟫)).smul ?_
  refine Fin.cases (h.contMDiffAt hy) (fun i => ?_) j
  exact contMDiffAt_frameDeriv (((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k)
    (h.subset_source hy)) i) (h.contMDiffAt hy)

end IsSphereMap

variable [FiniteDimensional ℝ W]

variable (T) in
/-- The part of the moving frame with values in the isotropies. -/
def isotropyForm (b : OrthonormalBasis (Fin (n + 1)) ℝ W) (k : T.Index) (f : M → W) (i : Fin n)
    (y : M) : W →L[ℝ] W :=
  ContinuousLinearMap.adjoint (movingFrame T b k f y) *
    frameDeriv (T.gauge k) i (movingFrame T b k f) y - shear ℝ (b 0) (b i.succ)

namespace IsSphereMap

variable [FiniteDimensional ℝ E] (h : IsSphereMap T k f U)
include h

omit [FiniteDimensional ℝ E] in
private theorem frameDeriv_movingFrame (hy : y ∈ U) (i : Fin n) :
    frameDeriv (T.gauge k) i (movingFrame T b k f) y =
      movingFrame T b k f y * (shear ℝ (b 0) (b i.succ) + isotropyForm T b k f i y) := by
  rw [isotropyForm, add_sub_cancel, ← mul_assoc, h.movingFrame_mul_adjoint hy, one_mul]

private theorem frameDeriv_movingFrame_apply (hy : y ∈ U) (i : Fin n) (v : W) :
    frameDeriv (T.gauge k) i (movingFrame T b k f) y v =
      frameDeriv (T.gauge k) i (fun z => movingFrame T b k f z v) y :=
  (frameDeriv_clm_apply (T.gauge k) i (ContinuousLinearMap.apply ℝ W v)
    ((h.contMDiffAt_movingFrame hy).mdifferentiableAt (by simp))).symm

private theorem isotropyForm_mem (hy : y ∈ U) (i : Fin n) :
    isotropyForm T b k f i y ∈ lineIsotropy ℝ (b 0) := by
  set s := movingFrame T b k f with hs
  have hd (v : W) : MDifferentiableAt I 𝓘(ℝ, W) (fun z => s z v) y :=
    ((ContinuousLinearMap.apply ℝ W v).contMDiff.contMDiffAt.comp y
      (h.contMDiffAt_movingFrame hy)).mdifferentiableAt (by simp)
  have h1 (v w : W) : ⟪v, isotropyForm T b k f i y w⟫ = ⟪s y v, frameDeriv (T.gauge k) i s y w⟫ -
      (⟪b 0, w⟫ * ⟪v, b i.succ⟫ - ⟪b i.succ, w⟫ * ⟪v, b 0⟫) := by
    show ⟪v, ContinuousLinearMap.adjoint (s y) (frameDeriv (T.gauge k) i s y w) -
      shear ℝ (b 0) (b i.succ) w⟫ = _
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, shear_apply, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right]
  refine ⟨fun c w => map_smul _ _ _, fun v w => ?_, 0, ?_⟩
  · have h2 := frameDeriv_fun_bilin (T.gauge k) i (innerSL ℝ) (hd v) (hd w)
    have h3 : (fun z => innerSL ℝ (s z v) (s z w)) =ᶠ[𝓝 y] fun _ => ⟪v, w⟫ := by
      filter_upwards [h.isOpen.mem_nhds hy] with z hz using h.inner_movingFrame hz v w
    have h4 : frameDeriv (T.gauge k) i (fun z => innerSL ℝ (s z v) (s z w)) y = 0 :=
      (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (T.gauge k i y)) h3.mfderiv_eq).trans
        (frameDeriv_fun_const _ _ _ _)
    rw [h4, ← h.frameDeriv_movingFrame_apply hy, ← h.frameDeriv_movingFrame_apply hy,
      innerSL_apply_apply, innerSL_apply_apply, ← hs] at h2
    rw [real_inner_comm w, h1, h1, real_inner_comm (b i.succ) w, real_inner_comm (b 0) w,
      real_inner_comm (b i.succ) v, real_inner_comm (b 0) v, real_inner_comm _ (s y w)]
    linear_combination -h2
  · have h2 : frameDeriv (T.gauge k) i s y (b 0) = s y (b i.succ) := by
      rw [h.frameDeriv_movingFrame_apply hy, hs, movingFrame_basis]
      simp only [movingFrame_basis]
      rfl
    refine ext_inner_left ℝ fun v => ?_
    rw [h1, h2, h.inner_movingFrame hy]
    simp [b.inner_eq_ite]

private theorem mdifferentiableAt_isotropyForm [BoundarylessManifold I M] (hy : y ∈ U) (i : Fin n) :
    MDifferentiableAt I 𝓘(ℝ, W →L[ℝ] W) (isotropyForm T b k f i) y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := h.contMDiffAt_movingFrame (b := b) hy
  have h2 : MDifferentiableAt I 𝓘(ℝ, W →L[ℝ] W)
      (frameDeriv (T.gauge k) i (movingFrame T b k f)) y :=
    mdifferentiableAt_frameDeriv ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k)
      (h.subset_source hy) i) (h1.of_le ENat.LEInfty.out)
  have h3 : MDifferentiableAt I 𝓘(ℝ, W →L[ℝ] W)
      (fun z => ContinuousLinearMap.adjoint (movingFrame T b k f z)) y :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := W)
      (F := W)).toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.contMDiffAt.comp y
        h1).mdifferentiableAt (by simp)
  exact (h3.mul h2).sub mdifferentiableAt_const

private theorem leviCivita_eq [BoundarylessManifold I M] (hy : y ∈ U) (i j m : Fin n) :
    T.leviCivita k i j m y =
      (sphereBasis b).coord m ⁅isotropyForm T b k f i y, shear ℝ (b 0) (b j.succ)⁆ := by
  refine T.leviCivita_eq_coord (P := (sphereBasis b).toSymmetricAlgebra)
    (f := isotropyForm T b k f) (h.subset_source hy) (h.contMDiffAt_movingFrame (b := b) hy)
    (h.adjoint_mul_movingFrame hy) (fun i => h.mdifferentiableAt_isotropyForm hy i) (fun i => ?_)
    (fun i => ?_) i j m
  · filter_upwards [h.isOpen.mem_nhds hy] with z hz using h.isotropyForm_mem hz i
  · filter_upwards [h.isOpen.mem_nhds hy] with z hz using h.frameDeriv_movingFrame hz i

end IsSphereMap

/-- **The curvature of the unit sphere.** -/
theorem riemann_of_sphere [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (hW : Module.finrank ℝ W = n + 1) (h : IsSphereMap T k f U) (hx : x ∈ U)
    (i j m l : Fin n) : T.riemann k i j x m l =
      (if m = i then 1 else 0) * (if j = l then 1 else 0) -
        (if m = j then 1 else 0) * (if i = l then 1 else 0) := by
  let b : OrthonormalBasis (Fin (n + 1)) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  refine (T.riemann_eq_neg_coord (P := (sphereBasis b).toSymmetricAlgebra)
    (f := isotropyForm T b k f) (h.subset_source hx) (h.contMDiffAt_movingFrame (b := b) hx)
    (h.adjoint_mul_movingFrame hx) (fun i => h.mdifferentiableAt_isotropyForm hx i)
    (fun i => h.isotropyForm_mem hx i) (fun i => ?_) (fun i j m => ?_) i j m l).trans ?_
  · filter_upwards [h.isOpen.mem_nhds hx] with z hz using h.frameDeriv_movingFrame hz i
  · filter_upwards [h.isOpen.mem_nhds hx] with z hz
    rw [h.leviCivita_eq hz]
    exact (sphereBasis b).toSymmetricAlgebra.coord_lie_vec (h.isotropyForm_mem hz i) j m
  · refine (congrArg Neg.neg ((sphereBasis b).coord_lie_lie i j l m)).trans ?_
    have h1 (i j : Fin n) :
        ⟪(sphereBasis b).vec i, (sphereBasis b).vec j⟫ = if i = j then 1 else 0 :=
      (sphereBasis b).re_inner_vec i j
    simp only [inner_sub_right, real_inner_smul_right, h1, eq_comm (a := j) (b := i), sub_self,
      zero_mul, sub_zero, RCLike.re_to_real]
    ring

end GaugeAnalysis.EmptyWebValue
