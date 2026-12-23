/-
The extended Hessian of one frame read on the fields of another one by an isometry.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PairFields
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CompletionCongr
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.BaseChange
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus

/-!
# Moving frames on the fields of one frame

For two frames `e`, `f` the fields of `f` become those of `e` when multiplied by the square root
of the ratio of the volumes, an isometry of square means.  It makes the extended Hessian of the
trivial connection in the frame `f` a symmetric operator on the fields of `e`, with an eigenbasis
in their completion, so a path of frames gives a path of symmetric operators on one space.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.frameFields e f`: the isometry.
* `FarTopology.InstantonClosed.Cylinder.frameHessian e f`: the operator on the fields of `e`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.inner_frameHessian`: symmetry in the completion.
* `FarTopology.InstantonClosed.Cylinder.exists_eigenBasis_frameHessian`: the eigenbasis.
-/

open Set Module MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The square root of the ratio of the volumes of two frames. -/
def rootDensity (e f : OrientedFrame o) (x : M) : ℝ :=
  (frameScale e.isFrame f.toFun x)⁻¹

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The root is positive. -/
theorem rootDensity_pos (e f : OrientedFrame o) (x : M) : 0 < rootDensity e f x :=
  inv_pos.2 (frameScale_pos e.isFrame f.isFrame x)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The root is smooth. -/
theorem contMDiff_rootDensity (e f : OrientedFrame o) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (rootDensity e f) :=
  (contMDiff_frameScale e.isFrame f.isFrame).inv₀ fun x =>
    (frameScale_pos e.isFrame f.isFrame x).ne'

/-- **The fields of the frame `f` as fields of the frame `e`.** -/
def frameFields (e f : OrientedFrame o) : PairFields f ≃ₗᵢ[ℝ] PairFields e :=
  LinearEquiv.isometryOfInner
    { toFun := fun u => FrameFields.mk e.isFrame (fun x => rootDensity e f x • u x)
        ((contMDiff_rootDensity e f).smul u.contMDiff)
      invFun := fun v => FrameFields.mk f.isFrame (fun x => (rootDensity e f x)⁻¹ • v x)
        (((contMDiff_rootDensity e f).inv₀ fun x => (rootDensity_pos e f x).ne').smul v.contMDiff)
      map_add' := fun u v => FrameFields.ext' (funext fun x => by simp)
      map_smul' := fun c u => FrameFields.ext' (funext fun x => by simp [smul_comm c])
      left_inv := fun u => FrameFields.ext' (funext fun x =>
        inv_smul_smul₀ (rootDensity_pos e f x).ne' (u x))
      right_inv := fun v => FrameFields.ext' (funext fun x =>
        smul_inv_smul₀ (rootDensity_pos e f x).ne' (v x)) }
    fun u v => by
      rw [FrameFields.inner_def, FrameFields.inner_def,
        Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame f.isFrame]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have h := frameScale_mul_self_mul e.isFrame f.isFrame x
      have hs := (frameScale_pos e.isFrame f.isFrame x).ne'
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, FrameFields.coe_mk,
        real_inner_smul_left, inner_smul_right, smul_eq_mul, rootDensity]
      field_simp
      linear_combination ⟪u x, v x⟫ * h.symm

/-- The values of the isometry. -/
@[simp]
theorem frameFields_apply (e f : OrientedFrame o) (u : PairFields f) (x : M) :
    frameFields e f u x = rootDensity e f x • u x := rfl

/-- The values of the inverse. -/
@[simp]
theorem frameFields_symm_apply (e f : OrientedFrame o) (v : PairFields e) (x : M) :
    (frameFields e f).symm v x = (rootDensity e f x)⁻¹ • v x := rfl

/-- **The extended Hessian of the frame `f`** at the trivial connection, on the fields of `e`. -/
def frameHessian (e f : OrientedFrame o) : End ℝ (PairFields e) :=
  (frameFields e f).toLinearEquiv.conj (extendedHessianEnd (e := f) isConnection_trivial)

/-- The operator through the isometry. -/
theorem frameHessian_apply (e f : OrientedFrame o) (v : PairFields e) :
    frameHessian e f v =
      frameFields e f (extendedHessianEnd isConnection_trivial ((frameFields e f).symm v)) := rfl

variable [T2Space M]

/-- The operator is symmetric. -/
theorem inner_frameHessian (e f : OrientedFrame o) (v w : PairFields e) :
    ⟪frameHessian e f v, w⟫ = ⟪v, frameHessian e f w⟫ := by
  obtain ⟨u, rfl⟩ := (frameFields e f).surjective v
  obtain ⟨u', rfl⟩ := (frameFields e f).surjective w
  simp only [frameHessian_apply, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.inner_map_map]
  exact isSymmetric_extendedHessianEnd _ u u'

/-- **The eigenbasis** of the operator in the completion of the fields of `e`. -/
theorem exists_eigenBasis_frameHessian (e f : OrientedFrame o) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion (PairFields e))) (ev : ι → PairFields e)
      (lam : ι → ℝ), (∀ k, (ev k : Completion (PairFields e)) = b k) ∧
        (∀ k, frameHessian e f (ev k) = lam k • ev k) ∧
        ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k| := by
  obtain ⟨ι, b, ev, lam, hb, heig, hfin⟩ := exists_eigenBasis
    (solvableOperator_extendedHessianEnd (e := f) isConnection_trivial).toRegularOperator
  refine ⟨ι, mapBasis (completionCongr (frameFields e f)) b, fun k => frameFields e f (ev k), lam,
    fun k => by rw [mapBasis_apply, ← hb, completionCongr_coe], fun k => ?_, hfin⟩
  rw [frameHessian_apply, LinearIsometryEquiv.symm_apply_apply, heig, map_smul]

end FarTopology.InstantonClosed.Cylinder
