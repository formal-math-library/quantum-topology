/-
Manifolds which are locally spheres or complex projective spaces, as Riemannian manifolds in frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Coframe
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Projective

/-!
# Spheres and complex projective spaces in frames

A smooth lift of the points of a manifold to the isometries of a space `W` over `𝕜` gives a map to
the lines in `W`.  If the map is an immersion and the dimensions agree, the lift gives a frame which
is orthonormal for the round metric (over the real numbers) or the metric of Fubini and Study (over
the complex numbers).  The frames of several lifts differ by rotations.

## Main definitions

* `FurtherProofs.InstantonKnot.ProjectiveCover`: lifts on the sets of an open cover.
* `FurtherProofs.InstantonKnot.ProjectiveCover.coframe`: the coframe of a lift.
* `FurtherProofs.InstantonKnot.ProjectiveCover.toFrameCover`: the frames of the cover.
-/

open scoped InnerProductSpace Manifold ContDiff Topology
open RCLike Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {𝕜 : Type*} [RCLike 𝕜] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W]

/-- The real part of the inner product with a vector. -/
def reInner (𝕜 : Type*) [RCLike 𝕜] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] : W →ₗ[ℝ] W →L[ℝ] ℝ where
  toFun w := reCLM.comp ((innerSL 𝕜 w).restrictScalars ℝ)
  map_add' w w' := by
    ext v
    show re ⟪w + w', v⟫_𝕜 = re ⟪w, v⟫_𝕜 + re ⟪w', v⟫_𝕜
    rw [inner_add_left, map_add]
  map_smul' r w := by
    ext v
    show re ⟪r • w, v⟫_𝕜 = r * re ⟪w, v⟫_𝕜
    rw [real_smul_eq_coe_smul (K := 𝕜), inner_smul_left, conj_ofReal, re_ofReal_mul]

theorem reInner_apply (w v : W) : reInner 𝕜 w v = re ⟪w, v⟫_𝕜 := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {n : ℕ}

/-- Smooth lifts of the points of a manifold to the isometries of `W` on the sets of an open cover.
They make the manifold an open piece of a sphere or of a complex projective space. -/
structure ProjectiveCover (B : ProjectiveBasis 𝕜 W n) (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] where
  /-- The index set of the cover. -/
  Index : Type
  countable_index : Countable Index
  /-- The sets of the cover. -/
  source : Index → Set M
  isOpen_source (k : Index) : IsOpen (source k)
  exists_mem_source (x : M) : ∃ k, x ∈ source k
  /-- The lifts. -/
  lift : Index → M → W ≃ₗᵢ[𝕜] W
  contMDiffOn_lift (k : Index) (w : W) :
    ContMDiffOn I 𝓘(ℝ, W) ∞ (fun x => lift k x w) (source k)
  eq_zero {k : Index} {x : M} (hk : x ∈ source k) {v : TangentSpace I x} {c : 𝕜} :
    mfderiv I 𝓘(ℝ, W) (fun y => lift k y B.point) x v = c • lift k x B.point → v = 0
  exists_smul {k l : Index} {x : M} (hk : x ∈ source k) (hl : x ∈ source l) :
    ∃ c : 𝕜, lift k x B.point = c • lift l x B.point
  det_nonneg {k l : Index} {x : M} (hk : x ∈ source k) (hl : x ∈ source l) {c : 𝕜} :
    lift k x B.point = c • lift l x B.point → 0 ≤ Matrix.det (Matrix.of fun i j =>
      re ⟪B.vec j, (starRingEnd 𝕜) c • (lift l x).symm (lift k x (B.vec i))⟫_𝕜)

namespace ProjectiveCover

variable {B : ProjectiveBasis 𝕜 W n} {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] (C : ProjectiveCover B I M)

/-- The derivative of the lifted point. -/
def pointDeriv (k : C.Index) (x : M) : E →L[ℝ] W :=
  mfderiv I 𝓘(ℝ, W) (fun y => C.lift k y B.point) x

/-- The coefficients of the derivative of the lifted point. -/
def coframe (k : C.Index) (x : M) : E →L[ℝ] Fin n → ℝ :=
  ContinuousLinearMap.pi fun m => (reInner 𝕜 (C.lift k x (B.vec m))).comp (C.pointDeriv k x)

variable {C} {k l : C.Index} {x : M}

theorem coframe_apply (k : C.Index) (x : M) (v : E) (m : Fin n) :
    C.coframe k x v m = re ⟪C.lift k x (B.vec m), C.pointDeriv k x v⟫_𝕜 := rfl

omit [IsScalarTower ℝ 𝕜 W] in
theorem contMDiffAt_lift (hk : x ∈ C.source k) (w : W) :
    ContMDiffAt I 𝓘(ℝ, W) ∞ (fun y => C.lift k y w) x :=
  (C.contMDiffOn_lift k w).contMDiffAt ((C.isOpen_source k).mem_nhds hk)

/-- The coframe is smooth. -/
theorem isSmoothCoframeAt_coframe [IsManifold I ∞ M] [FiniteDimensional ℝ W]
    (hk : x ∈ C.source k) : IsSmoothCoframeAt I (C.coframe k) x := by
  have h1 : IsSmoothCoframeAt 𝓘(ℝ, W) (fun _ : W => ContinuousLinearMap.id ℝ W)
      (C.lift k x B.point) := by
    refine (contMDiffAt_const (c := ContinuousLinearMap.id ℝ W)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ContinuousLinearMap.ext fun v => ?_)
    exact DFunLike.congr_fun (tangentBundleCore_coordChange_model_space _ _ _) v
  have h2 := h1.comp_mfderiv (g := fun y => C.lift k y B.point) (contMDiffAt_lift hk B.point)
  have h3 : ContMDiffAt I 𝓘(ℝ, W →L[ℝ] Fin n → ℝ) ∞ (fun y => ContinuousLinearMap.pi fun m =>
      reInner 𝕜 (C.lift k y (B.vec m))) x := by
    let L : (Fin n → W) →ₗ[ℝ] W →L[ℝ] Fin n → ℝ :=
      { toFun := fun w => ContinuousLinearMap.pi fun m => reInner 𝕜 (w m)
        map_add' := fun w w' => by
          ext v m
          simp
        map_smul' := fun r w => by
          ext v m
          simp }
    exact L.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      (contMDiffAt_pi_space.2 fun m => contMDiffAt_lift hk (B.vec m))
  exact h3.clm_comp h2

/-- The coframe is a basis at each point. -/
theorem isInvertible_coframe [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = n)
    (hk : x ∈ C.source k) : (C.coframe k x).IsInvertible := by
  have h : Function.Injective (C.coframe k x : E →ₗ[ℝ] Fin n → ℝ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    set d := C.pointDeriv k x v with hd
    set w := (C.lift k x).symm d with hw
    have h1 : ⟪B.point, w - ⟪B.point, w⟫_𝕜 • B.point⟫_𝕜 = 0 := by
      rw [inner_sub_right, inner_smul_right, B.inner_point_point, mul_one, sub_self]
    have h2 (m : Fin n) : re ⟪B.vec m, w - ⟪B.point, w⟫_𝕜 • B.point⟫_𝕜 = 0 := by
      have h3 : C.coframe k x v m = 0 := congrFun hv m
      rw [inner_sub_right, inner_smul_right, B.inner_vec_point, mul_zero, sub_zero,
        ← (C.lift k x).inner_map_map, hw, (C.lift k x).apply_symm_apply]
      exact h3
    have h4 := B.eq_sum h1
    simp only [h2, zero_smul, Finset.sum_const_zero, sub_eq_zero] at h4
    refine C.eq_zero hk (c := ⟪B.point, w⟫_𝕜) ?_
    rw [← map_smul, ← h4, hw, (C.lift k x).apply_symm_apply]
    rfl
  exact ⟨(LinearMap.linearEquivOfInjective _ h (by simp [hE])).toContinuousLinearEquiv, rfl⟩

/-- The matrix of the change of lifts. -/
private def turnMatrix (k l : C.Index) (x : M) (c : 𝕜) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => re ⟪B.vec j, (starRingEnd 𝕜) c • (C.lift l x).symm (C.lift k x (B.vec i))⟫_𝕜

omit [IsScalarTower ℝ 𝕜 W] in
private theorem conj_mul_eq_one {c : 𝕜} (hc : C.lift k x B.point = c • C.lift l x B.point) :
    (starRingEnd 𝕜) c * c = 1 := by
  have h := congrArg norm hc
  rw [norm_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, B.norm_point,
    mul_one] at h
  rw [RCLike.conj_mul, ← h]
  simp

omit [IsScalarTower ℝ 𝕜 W] in
private theorem lift_point_eq {c : 𝕜} (hc : C.lift k x B.point = c • C.lift l x B.point) :
    C.lift l x B.point = (starRingEnd 𝕜) c • C.lift k x B.point := by
  rw [hc, smul_smul, conj_mul_eq_one hc, one_smul]

omit [IsScalarTower ℝ 𝕜 W] in
/-- The change of lifts keeps the complement of the point. -/
private theorem inner_point_change {c : 𝕜} (hc : C.lift k x B.point = c • C.lift l x B.point)
    (i : Fin n) :
    ⟪B.point, (starRingEnd 𝕜) c • (C.lift l x).symm (C.lift k x (B.vec i))⟫_𝕜 = 0 := by
  rw [inner_smul_right, ← (C.lift l x).inner_map_map, (C.lift l x).apply_symm_apply,
    lift_point_eq hc, inner_smul_left, (C.lift k x).inner_map_map, B.inner_point_vec, mul_zero,
    mul_zero]

/-- The derivatives of the two lifts of a point. -/
private theorem exists_mfderiv_eq (hk : x ∈ C.source k) (hl : x ∈ C.source l) {c : 𝕜}
    (hc : C.lift k x B.point = c • C.lift l x B.point) (v : E) :
    ∃ c' : 𝕜, C.pointDeriv k x v = c • C.pointDeriv l x v + c' • C.lift l x B.point := by
  have h1 : (fun y => C.lift k y B.point) =ᶠ[𝓝 x] fun y =>
      ⟪C.lift l y B.point, C.lift k y B.point⟫_𝕜 • C.lift l y B.point := by
    filter_upwards [(C.isOpen_source k).mem_nhds hk, (C.isOpen_source l).mem_nhds hl] with y hy hy'
    obtain ⟨d, hd⟩ := C.exists_smul hy hy'
    rw [hd, inner_smul_right, (C.lift l y).inner_map_map, B.inner_point_point, mul_one]
  have h2 : MDifferentiableAt I 𝓘(ℝ, 𝕜)
      (fun y => ⟪C.lift l y B.point, C.lift k y B.point⟫_𝕜) x :=
    ((contDiff_inner (𝕜 := 𝕜) (E := W) (n := 1)).contMDiff.contMDiffAt.comp x
      (((contMDiffAt_lift hl B.point).prodMk_space (contMDiffAt_lift hk B.point)).of_le
        (by simp))).mdifferentiableAt one_ne_zero
  have h3 := frameDeriv_fun_bilin (I := I) (fun (_ : Unit) (_ : M) => v) ()
    (ContinuousLinearMap.lsmul ℝ 𝕜 : 𝕜 →L[ℝ] W →L[ℝ] W) h2
      ((contMDiffAt_lift hl B.point).mdifferentiableAt (by simp))
  refine ⟨frameDeriv (I := I) (fun (_ : Unit) (_ : M) => v) ()
    (fun y => ⟪C.lift l y B.point, C.lift k y B.point⟫_𝕜) x, ?_⟩
  have h4 : C.pointDeriv k x v = frameDeriv (I := I) (fun (_ : Unit) (_ : M) => v) ()
      (fun y => ⟪C.lift l y B.point, C.lift k y B.point⟫_𝕜 • C.lift l y B.point) x :=
    congrArg (fun L : TangentSpace I x →L[ℝ] W => L v) h1.mfderiv_eq
  have h5 : ⟪C.lift l x B.point, C.lift k x B.point⟫_𝕜 = c := by
    rw [hc, inner_smul_right, (C.lift l x).inner_map_map, B.inner_point_point, mul_one]
  rw [h4, add_comm]
  refine h3.trans ?_
  rw [h5]
  rfl

omit [IsScalarTower ℝ 𝕜 W] in
private theorem sum_re_inner_mul {w : W} (hw : ⟪B.point, w⟫_𝕜 = 0) (L : W →L[ℝ] ℝ) :
    L w = ∑ j, re ⟪B.vec j, w⟫_𝕜 * L (B.vec j) := by
  conv_lhs => rw [B.eq_sum hw, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

/-- The coframes of two lifts differ by a rotation. -/
private theorem coframe_eq_sum (hk : x ∈ C.source k) (hl : x ∈ C.source l) {c : 𝕜}
    (hc : C.lift k x B.point = c • C.lift l x B.point) (v : E) (m : Fin n) :
    C.coframe k x v m = ∑ j, turnMatrix k l x c m j * C.coframe l x v j := by
  obtain ⟨c', h1⟩ := exists_mfderiv_eq hk hl hc v
  set w := (starRingEnd 𝕜) c • (C.lift l x).symm (C.lift k x (B.vec m)) with hw
  have h2 : (starRingEnd 𝕜) c • C.lift k x (B.vec m) = C.lift l x w := by
    rw [hw, map_smul, (C.lift l x).apply_symm_apply]
  have h3 := B.eq_sum (inner_point_change hc m)
  rw [coframe_apply, h1, inner_add_right, inner_smul_right, inner_smul_right, lift_point_eq hc,
    inner_smul_right, (C.lift k x).inner_map_map, B.inner_vec_point, mul_zero, mul_zero, add_zero]
  have h4 (z : W) : c * ⟪C.lift k x (B.vec m), z⟫_𝕜 = ⟪C.lift l x w, z⟫_𝕜 := by
    rw [← h2, inner_smul_left, conj_conj]
  have h5 (z : W) : re ⟪C.lift l x z, C.pointDeriv l x v⟫_𝕜 =
      reInner 𝕜 ((C.lift l x).symm (C.pointDeriv l x v)) z := by
    rw [reInner_apply, ← (C.lift l x).inner_map_map _ z, (C.lift l x).apply_symm_apply,
      ← inner_conj_symm, conj_re]
  rw [h4, h5, sum_re_inner_mul (inner_point_change hc m)]
  exact Finset.sum_congr rfl fun j _ => by rw [← h5, coframe_apply, turnMatrix, Matrix.of_apply]

private theorem turnMatrix_mul_transpose {c : 𝕜}
    (hc : C.lift k x B.point = c • C.lift l x B.point) :
    turnMatrix k l x c * (turnMatrix k l x c).transpose = 1 := by
  ext m i
  have h1 := sum_re_inner_mul (inner_point_change hc i)
    (reInner 𝕜 ((starRingEnd 𝕜) c • (C.lift l x).symm (C.lift k x (B.vec m))))
  rw [reInner_apply, inner_smul_left, inner_smul_right, ← mul_assoc, conj_conj, mul_comm c,
    conj_mul_eq_one hc, one_mul, (C.lift l x).symm.inner_map_map, (C.lift k x).inner_map_map,
    B.re_inner_vec] at h1
  rw [Matrix.one_apply, h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [reInner_apply, ← inner_conj_symm _ (B.vec j), conj_re, mul_comm]
  rfl

private theorem det_turnMatrix (hk : x ∈ C.source k) (hl : x ∈ C.source l) {c : 𝕜}
    (hc : C.lift k x B.point = c • C.lift l x B.point) : (turnMatrix k l x c).det = 1 := by
  have h1 := congrArg Matrix.det (turnMatrix_mul_transpose hc)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  exact (mul_self_eq_one_iff.1 h1).resolve_right fun h2 => by
    have h3 : 0 ≤ (turnMatrix k l x c).det := C.det_nonneg hk hl hc
    linarith

/-- The frames of the cover. -/
def toFrameCover [IsManifold I ∞ M] [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    (C : ProjectiveCover B I M) (hE : Module.finrank ℝ E = n) : FrameCover I M n where
  Index := C.Index
  countable_index := C.countable_index
  source := C.source
  isOpen_source := C.isOpen_source
  exists_mem_source := C.exists_mem_source
  frame k := dualFrame I (C.coframe k)
  isLocalFrameOn k := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    exact isLocalFrameOn_dualFrame (C.isOpen_source k) (fun x hk => isSmoothCoframeAt_coframe hk)
      fun x hk => isInvertible_coframe hE hk
  exists_turn k l x hk hl := by
    obtain ⟨c, hc⟩ := C.exists_smul hk hl
    refine ⟨turnMatrix k l x c, Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 (turnMatrix_mul_transpose hc),
        det_turnMatrix hk hl hc⟩, fun i => ?_⟩
    have hk' := isInvertible_coframe hE hk
    have hl' := isInvertible_coframe hE hl
    refine hk'.injective (funext fun m => ?_)
    have h1 (j : Fin n) : C.coframe k x (dualFrame I (C.coframe l) j x) m =
        turnMatrix k l x c m j :=
      (coframe_eq_sum hk hl hc (dualFrame I (C.coframe l) j x) m).trans
        ((Finset.sum_congr rfl fun p _ => congrArg (turnMatrix k l x c m p * ·)
          (congrFun (apply_dualFrame hl' j) p)).trans (by simp [Pi.single_apply]))
    have h2 : C.coframe k x (dualFrame I (C.coframe k) i x) m =
        (turnMatrix k l x c * (turnMatrix k l x c).transpose) i m := by
      rw [turnMatrix_mul_transpose hc, Matrix.one_apply]
      exact (congrFun (apply_dualFrame hk' i) m).trans (by simp [Pi.single_apply, eq_comm])
    refine h2.trans ?_
    rw [Matrix.mul_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (congrFun (map_sum (C.coframe k x) _ _) m |>.trans (Finset.sum_apply _ _ _)).symm
    exact (congrArg (turnMatrix k l x c i j * ·) (h1 j).symm).trans
      (congrFun (map_smul (C.coframe k x) (turnMatrix k l x c i j)
        (dualFrame I (C.coframe l) j x)) m).symm

end ProjectiveCover

end FurtherProofs.InstantonKnot
