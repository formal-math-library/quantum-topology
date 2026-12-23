/-
The Levi-Civita connection of spheres and complex projective spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Cover

/-!
# The Levi-Civita connection of spheres and complex projective spaces

A lift of the points of a sphere or a complex projective space to the isometries of the vector space
is a moving frame.  Its derivative is the sum of constant infinitesimal rotations and of a form with
values in the isotropies.  This gives the Levi-Civita connection and the Riemannian curvature, which
has constant coefficients.

## Main definitions

* `FurtherProofs.InstantonKnot.ProjectiveCover.toMetricFrame`: the Riemannian manifold.
* `FurtherProofs.InstantonKnot.ProjectiveCover.isotropyForm`: the form with values in the
  isotropies.

## Main results

* `FurtherProofs.InstantonKnot.ProjectiveCover.leviCivita_toMetricFrame`: the connection.
* `FurtherProofs.InstantonKnot.ProjectiveCover.riemann_toMetricFrame`: the curvature.
-/

open scoped InnerProductSpace Manifold ContDiff Topology
open RCLike Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.ProjectiveCover

variable {𝕜 : Type*} [RCLike 𝕜] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {n : ℕ} {B : ProjectiveBasis 𝕜 W n}
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (C : ProjectiveCover B I M) {k : C.Index} {x : M}

/-- A lift as a linear map over the real numbers. -/
def liftMap (k : C.Index) (x : M) : W →L[ℝ] W :=
  (C.lift k x).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

theorem liftMap_apply (k : C.Index) (x : M) (w : W) : C.liftMap k x w = C.lift k x w := rfl

/-- The inverse of a lift. -/
def liftInv (k : C.Index) (x : M) : W →L[ℝ] W :=
  (C.lift k x).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

theorem liftInv_apply (k : C.Index) (x : M) (w : W) : C.liftInv k x w = (C.lift k x).symm w := rfl

theorem liftInv_mul_liftMap (k : C.Index) (x : M) : C.liftInv k x * C.liftMap k x = 1 := by
  ext w
  exact (C.lift k x).symm_apply_apply w

theorem liftMap_mul_liftInv (k : C.Index) (x : M) : C.liftMap k x * C.liftInv k x = 1 := by
  ext w
  exact (C.lift k x).apply_symm_apply w

variable {C} [FiniteDimensional ℝ W]

theorem contMDiffAt_liftMap [CompleteSpace E] [IsManifold I ∞ M] (hk : x ∈ C.source k) :
    ContMDiffAt I 𝓘(ℝ, W →L[ℝ] W) ∞ (C.liftMap k) x :=
  contMDiffAt_clm_of_apply fun w => contMDiffAt_lift hk w

theorem contMDiffAt_liftInv [CompleteSpace E] [IsManifold I ∞ M] (hk : x ∈ C.source k) :
    ContMDiffAt I 𝓘(ℝ, W →L[ℝ] W) ∞ (C.liftInv k) x := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  let e (y : M) : W ≃L[ℝ] W := ContinuousLinearEquiv.equivOfInverse (C.liftMap k y) (C.liftInv k y)
    (fun w => (C.lift k y).symm_apply_apply w) fun w => (C.lift k y).apply_symm_apply w
  have h : C.liftInv k = fun y => ContinuousLinearMap.inverse (C.liftMap k y) :=
    funext fun y => (ContinuousLinearMap.inverse_equiv (e y)).symm
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (C.liftMap k x) :=
    contDiffAt_map_inverse (e x)
  rw [h]
  exact h1.comp_contMDiffAt (contMDiffAt_liftMap hk)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

variable (C) in
/-- The Riemannian manifold. -/
def toMetricFrame (hE : Module.finrank ℝ E = n) : MetricFrame I M n :=
  (C.toFrameCover hE).toMetricFrame

variable {hE : Module.finrank ℝ E = n}

theorem gauge_toMetricFrame (hk : x ∈ C.source k) (i : Fin n) :
    (C.toMetricFrame hE).gauge k i x = dualFrame I (C.coframe k) i x :=
  ((C.toFrameCover hE).frame_eq_sum hk i).symm

variable (C) in
/-- The part of the moving frame with values in the isotropies. -/
def isotropyForm (hE : Module.finrank ℝ E = n) (k : C.Index) (i : Fin n) (x : M) : W →L[ℝ] W :=
  C.liftInv k x * frameDeriv ((C.toMetricFrame hE).gauge k) i (C.liftMap k) x -
    shear 𝕜 B.point (B.vec i)

/-- The equation of the moving frame. -/
theorem frameDeriv_liftMap (k : C.Index) (i : Fin n) (x : M) :
    frameDeriv ((C.toMetricFrame hE).gauge k) i (C.liftMap k) x =
      C.liftMap k x * (shear 𝕜 B.point (B.vec i) + C.isotropyForm hE k i x) := by
  rw [isotropyForm, add_sub_cancel, ← mul_assoc, liftMap_mul_liftInv, one_mul]

private theorem frameDeriv_liftMap_apply (hk : x ∈ C.source k) {ι : Type*}
    (e : ι → (x : M) → TangentSpace I x) (i : ι) (w : W) :
    frameDeriv e i (C.liftMap k) x w = frameDeriv e i (fun y => C.lift k y w) x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact (frameDeriv_clm_apply e i (ContinuousLinearMap.apply ℝ W w)
    ((contMDiffAt_liftMap hk).mdifferentiableAt (by simp))).symm

/-- The moving frame differs from the infinitesimal rotations by isotropies. -/
theorem isotropyForm_mem (hk : x ∈ C.source k) (i : Fin n) :
    C.isotropyForm hE k i x ∈ lineIsotropy 𝕜 B.point := by
  set e := (C.toMetricFrame hE).gauge k with he
  set X : W →L[ℝ] W := C.liftInv k x * frameDeriv e i (C.liftMap k) x with hX
  have hd (w : W) : MDifferentiableAt I 𝓘(ℝ, W) (fun y => C.lift k y w) x :=
    (contMDiffAt_lift hk w).mdifferentiableAt (by simp)
  have hXw (w : W) : C.lift k x (X w) = frameDeriv e i (fun y => C.lift k y w) x := by
    rw [← frameDeriv_liftMap_apply hk]
    exact (C.lift k x).apply_symm_apply _
  have hf (w : W) : C.isotropyForm hE k i x w = X w - shear 𝕜 B.point (B.vec i) w := rfl
  refine ⟨fun c w => ?_, fun v w => ?_, ⟪B.point, X B.point⟫_𝕜, ?_⟩
  · have h1 : X (c • w) = c • X w := by
      apply (C.lift k x).injective
      rw [hXw, map_smul, hXw]
      refine Eq.trans ?_ (frameDeriv_clm_apply e i (ContinuousLinearMap.lsmul ℝ 𝕜 c) (hd w))
      simp only [map_smul]
      rfl
    rw [hf, hf, h1, shear_apply, shear_apply, inner_smul_right, inner_smul_right]
    module
  · let b : W →ₗ[ℝ] W →ₗ[ℝ] 𝕜 := LinearMap.mk₂ ℝ (fun v w => ⟪v, w⟫_𝕜) inner_add_left
      (fun r v w => by
        rw [real_smul_eq_coe_smul (K := 𝕜) r v, inner_smul_left, conj_ofReal, real_smul_eq_coe_mul])
      inner_add_right fun r v w => by
        rw [real_smul_eq_coe_smul (K := 𝕜) r w, inner_smul_right, real_smul_eq_coe_mul]
    have h1 := frameDeriv_fun_bilin e i b.toContinuousBilinearMap (hd v) (hd w)
    have h2 : (fun y => b.toContinuousBilinearMap (C.lift k y v) (C.lift k y w)) =
        fun _ => ⟪v, w⟫_𝕜 := funext fun y => (C.lift k y).inner_map_map v w
    rw [h2, frameDeriv_fun_const, ← hXw, ← hXw] at h1
    have h3 : ⟪X v, w⟫_𝕜 + ⟪v, X w⟫_𝕜 = 0 := by
      rw [← (C.lift k x).inner_map_map (X v), ← (C.lift k x).inner_map_map v]
      exact h1.symm
    rw [hf, hf, inner_sub_left, inner_sub_right, shear_apply, shear_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_conj_symm, inner_conj_symm]
    linear_combination h3
  · have h1 : C.lift k x (X B.point) = C.pointDeriv k x (dualFrame I (C.coframe k) i x) := by
      rw [hXw, ← gauge_toMetricFrame hk (hE := hE)]
      rfl
    have h2 (m : Fin n) : re ⟪B.vec m, X B.point - ⟪B.point, X B.point⟫_𝕜 • B.point⟫_𝕜 =
        if m = i then 1 else 0 := by
      rw [inner_sub_right, inner_smul_right, B.inner_vec_point, mul_zero, sub_zero,
        ← (C.lift k x).inner_map_map, h1]
      exact (congrFun (apply_dualFrame (isInvertible_coframe hE hk) i) m).trans
        (by simp [Pi.single_apply])
    have h3 : ⟪B.point, X B.point - ⟪B.point, X B.point⟫_𝕜 • B.point⟫_𝕜 = 0 := by
      rw [inner_sub_right, inner_smul_right, B.inner_point_point, mul_one, sub_self]
    have h4 := B.eq_sum h3
    simp only [h2, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h4
    rw [hf, B.shear_point _ (B.inner_vec_point i), ← h4]
    module

variable [BoundarylessManifold I M]

theorem mdifferentiableAt_isotropyForm (hk : x ∈ C.source k) (i : Fin n) :
    MDifferentiableAt I 𝓘(ℝ, W →L[ℝ] W) (C.isotropyForm hE k i) x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : MDifferentiableAt I 𝓘(ℝ, W →L[ℝ] W)
      (frameDeriv ((C.toMetricFrame hE).gauge k) i (C.liftMap k)) x :=
    mdifferentiableAt_frameDeriv (((C.toMetricFrame hE).isLocalFrameOn_gauge k).contMDiffAt
      ((C.toMetricFrame hE).isOpen_source k) hk i)
        ((contMDiffAt_liftMap hk).of_le ENat.LEInfty.out)
  exact (((contMDiffAt_liftInv hk).mdifferentiableAt (by simp)).mul h1).sub mdifferentiableAt_const

/-- **The Levi-Civita connection.** -/
theorem leviCivita_toMetricFrame (hk : x ∈ C.source k) (i j m : Fin n) :
    (C.toMetricFrame hE).leviCivita k i j m x =
      B.coord m ⁅C.isotropyForm hE k i x, shear 𝕜 B.point (B.vec j)⁆ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine (C.toMetricFrame hE).leviCivita_eq_coord (P := B.toSymmetricAlgebra)
    (f := C.isotropyForm hE k) hk (contMDiffAt_liftMap hk) (C.liftInv_mul_liftMap k x)
    (fun i => mdifferentiableAt_isotropyForm hk i) (fun i => ?_)
    (fun i => Filter.Eventually.of_forall fun y => frameDeriv_liftMap k i y) i j m
  filter_upwards [(C.isOpen_source k).mem_nhds hk] with y hy using isotropyForm_mem hy i

/-- **The Riemannian curvature.** -/
theorem riemann_toMetricFrame (hk : x ∈ C.source k) (i j m l : Fin n) :
    (C.toMetricFrame hE).riemann k i j x m l = re ⟪B.vec m, ⟪B.vec j, B.vec l⟫_𝕜 • B.vec i -
      ⟪B.vec i, B.vec l⟫_𝕜 • B.vec j +
        (⟪B.vec j, B.vec i⟫_𝕜 - ⟪B.vec i, B.vec j⟫_𝕜) • B.vec l⟫_𝕜 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ((C.toMetricFrame hE).riemann_eq_neg_coord (P := B.toSymmetricAlgebra)
    (f := C.isotropyForm hE k) hk (contMDiffAt_liftMap hk) (C.liftInv_mul_liftMap k x)
    (fun i => mdifferentiableAt_isotropyForm hk i) (fun i => isotropyForm_mem hk i)
    (fun i => Filter.Eventually.of_forall fun y => frameDeriv_liftMap k i y) (fun i j m => ?_)
    i j m l).trans ?_
  · filter_upwards [(C.isOpen_source k).mem_nhds hk] with y hy
    rw [leviCivita_toMetricFrame hy]
    exact B.toSymmetricAlgebra.coord_lie_vec (isotropyForm_mem hy i) j m
  · refine (congrArg Neg.neg (B.coord_lie_lie i j l m)).trans ?_
    rw [← map_neg, ← inner_neg_right]
    congr 2
    module

end FurtherProofs.InstantonKnot.ProjectiveCover
