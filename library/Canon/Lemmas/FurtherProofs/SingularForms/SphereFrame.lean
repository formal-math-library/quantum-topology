/-
The left-invariant frame of the 3-sphere under the 3-sphere as an orbifold.
-/
import Canon.Lemmas.Manifold.QuaternionFrameSmooth
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FrameDet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeCylinder
import Canon.Lemmas.FurtherProofs.SingularForms.Sphere
import Canon.Lemmas.FurtherProofs.SingularForms.SphereMap

/-!
# The orientation of the 3-sphere as an orbifold

The frames of the 3-sphere with cone angle `π` along the zeros of a function are positive for the
orientation of the left-invariant frame, if they are so over a dense set.

## Main definition

* `FurtherProofs.Orbifold.sphereFrame`: the left-invariant frame.

## Main results

* `FurtherProofs.Orbifold.IsSphere.det_derivMatrix_pos`: orientations.
* `FurtherProofs.Orbifold.IsSphere.isSmoothAt_const`: constant sections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric SingularInstanton Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The metric for which the left-invariant frame of the 3-sphere is orthonormal. -/
def sphereFrame : InstantonKnot.MetricFrame (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  .ofFrame isLocalFrameOn_quatFrame

/-- The projection of the double cover to the sphere. -/
private theorem contMDiff_proj {ζ : SimpleFunction} :
    ContMDiff (𝓡 3) (𝓡 3) ∞ ((toConeSphere ζ).symm ∘ (DoubleCover.proj : DoubleCover ζ → _)) :=
  fun y => (DoubleCover.isRootAt y).eventually_contMDiffAt_proj.self_of_nhds

variable {ζ : SimpleFunction} {V : Set ℍ[ℝ]} {A : Form} {G R : Gram}
  {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}

/-- Over the open part the frames are the left-invariant one, turned by the matrices `R`. -/
theorem IsSphere.derivMatrix_eq (hF : IsSphere V G A R F fun x => x.1)
    {y : Cover (𝓡 3) (ConeSphere ζ)} (hy : (proj y).1 ∈ V) :
    T.cover.derivMatrix sphereFrame ((toConeSphere ζ).symm ∘ proj) y = R (proj y).1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let q : DoubleCover ζ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (toConeSphere ζ).symm ∘ DoubleCover.proj
  have hq (z : DoubleCover ζ) : toQuaternion (q z) = z.point :=
    congrArg Subtype.val ((toConeSphere ζ).apply_symm_apply z.proj)
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ] :=
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv
  have h1 (v : TangentSpace (𝓡 3) y) : mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) DoubleCover.point y v =
      L (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) (q y)
        (mfderiv (𝓡 3) (𝓡 3) q y v)) := by
    have h2 := L.hasMFDerivAt.comp y (((contMDiff_coe_sphere (m := 1) (q y)).mdifferentiableAt
      one_ne_zero).hasMFDerivAt.comp y (contMDiff_proj.mdifferentiable (by simp) y).hasMFDerivAt)
    exact DFunLike.congr_fun (h2.congr_of_eventuallyEq (.of_forall fun z => (hq z).symm)).mfderiv v
  refine sphereFrame.eq_of_sum_smul_frame_eq (x := q y) fun i =>
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover sphereFrame q y i).symm.trans ?_
  refine injective_mvfderiv_coe_sphere_three (q y)
    (Quaternion.linearIsometryEquivTuple.symm.injective ?_)
  refine (h1 _).symm.trans ((hF.isReading.mfderiv_frame i hy).trans ?_)
  have h3 (a : Fin 3) : Quaternion.linearIsometryEquivTuple.symm
      (quatMul (q y) (EuclideanSpace.single a 1)) = DoubleCover.point y * imUnit a :=
    (InstantonKnot.toQuaternion_quatMul _ a).trans (congrArg (· * imUnit a) (hq y))
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun a _ => congrArg (_ • ·)
    ((congrArg _ (mvfderiv_coe_quatFrame (q y) _)).trans (h3 a)).symm

/-- **The frames are positive** for the orientation of the left-invariant frame at all regular
points. -/
theorem IsSphere.det_derivMatrix_pos (hF : IsSphere V G A R F fun x => x.1)
    {y : Cover (𝓡 3) (ConeSphere ζ)} (hy : y ∈ regular) :
    0 < (T.cover.derivMatrix sphereFrame ((toConeSphere ζ).symm ∘ proj) y).det := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ζ.toFun (toQuaternion x) :=
    (ζ.contDiff_extension.contMDiff.comp
      (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
        contMDiff_coe_sphere)).congr fun x =>
          (ζ.extension_apply (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere x))).symm
  have h0 : ζ.toFun (toQuaternion ((toConeSphere ζ).symm (proj y))) ≠ 0 :=
    ne_of_eq_of_ne (DoubleCover.isRootAt y).eventually_sq.self_of_nhds.symm
      (pow_ne_zero 2 (DoubleCover.mem_regular_iff.1 hy))
  obtain ⟨Φ, hyΦ, hΦ⟩ := (DoubleCover.isRootAt y).isLocalDiffeomorphAt_proj rfl
    (hd.mdifferentiable (by simp) _) h0
  have h1 {z : Cover (𝓡 3) (ConeSphere ζ)} (hz : z ∈ Φ.source) :
      T.cover.derivMatrix sphereFrame ((toConeSphere ζ).symm ∘ proj) z =
        T.cover.derivMatrix sphereFrame Φ z := InstantonKnot.MetricFrame.derivMatrix_congr <| by
    filter_upwards [Φ.open_source.mem_nhds hz] with w hw using hΦ hw
  have hc := InstantonKnot.MetricFrame.continuousAt_det_derivMatrix (T := sphereFrame)
    (T' := T.cover) (j := Φ.toOpenPartialHomeomorph) Φ.contMDiffOn_toFun Φ.contMDiffOn_invFun hyΦ
  have h2 : (T.cover.derivMatrix sphereFrame Φ y).det ≠ 0 :=
    InstantonKnot.MetricFrame.det_derivMatrix_ne_zero
      ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hyΦ)).mdifferentiableAt (by simp))
      ((Φ.contMDiffOn_invFun.contMDiffAt
        (Φ.open_target.mem_nhds (Φ.map_source hyΦ))).mdifferentiableAt (by simp)) <| by
        filter_upwards [Φ.open_source.mem_nhds hyΦ] with z hz using Φ.left_inv hz
  rw [h1 hyΦ]
  refine (lt_or_gt_of_ne h2).resolve_left fun h3 => ?_
  obtain ⟨z, hz, h4, h5⟩ := ((mem_closure_iff_frequently.1 (hF.isThin.dense_compl y)).and_eventually
    ((hc.eventually (gt_mem_nhds h3)).and (Φ.open_source.mem_nhds hyΦ))).exists
  rw [compl_compl] at hz
  have h6 := hF.isReading.det_pos hz
  rw [Function.comp_apply, ← hF.derivMatrix_eq hz, h1 h5] at h6
  exact lt_asymm h4 h6

/-- **Constants are smooth sections** over the open part. -/
theorem IsSphere.isSmoothAt_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {T : MetricFrame I X 3} {F : QuaternionBundle T} {r : X → ℍ[ℝ]} (hF : IsSphere V G A R F r)
    {x : X} (hx : r x ∈ V) (q : ℍ[ℝ]) : F.IsSmoothAt (fun _ => q) x := by
  obtain ⟨k, hk, h⟩ := hF.isReading.exists_gauge (y := lift x) (by
    rwa [Function.comp_apply, proj_lift])
  refine (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2
    ((contMDiffAt_const (c := q)).congr_of_eventuallyEq ?_)
  filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with y hy using (h y hy).2.2.1 q

end FurtherProofs.Orbifold
