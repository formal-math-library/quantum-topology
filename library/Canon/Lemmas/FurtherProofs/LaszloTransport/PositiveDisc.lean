/-
Positive discs on a uniformised surface whose boundary is a round circle of the half-plane, and the
value of a path transport there.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.RoundSphere
import Canon.Lemmas.FurtherProofs.LaszloRoute.Uniformisation
import Canon.Lemmas.Surface.PunctureOrientation

/-!
# Small circles on a uniformised surface

The image of a small round circle about a point `c` of the half-plane is the boundary of a disc
about the image of `c`, embedded with the orientation of the surface.

## Main results

* `LaszloTransport.exists_disc`.
* `LaszloTransport.toFun_circle_eq`.
-/

open FarTopology FarTopology.ConformalBlocks LaszloRoute Metric OpenPartialHomeomorph Set Topology
  UpperHalfPlane
open Surface.PunctureMarking (loopClass)
open scoped Manifold ContDiff MatrixGroups unitInterval

noncomputable section

namespace LaszloTransport

variable {S : BordismB.ClosedOrientedManifold 2} {Γ : Subgroup SL(2, ℝ)} {P : ℂ → S.carrier}

/-- The contraction of the plane to a ball. -/
theorem univBall_apply (c : ℂ) {s : ℝ} (hs : 0 < s) (v : ℂ) :
    univBall c s v = s • (√(1 + ‖v‖ ^ 2))⁻¹ • v + c := by
  rw [univBall, dif_pos hs]
  simp [univUnitBall]

/-- The contraction of the plane to a ball is a multiple of the identity to first order. -/
theorem hasFDerivAt_univBall_zero (c : ℂ) {s : ℝ} (hs : 0 < s) :
    HasFDerivAt (univBall c s : ℂ → ℂ) (s • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hc : DifferentiableAt ℝ (fun z : ℂ => (√(1 + ‖z‖ ^ 2))⁻¹) 0 :=
    ((contDiff_const (c := (1 : ℝ))).add (contDiff_norm_sq ℝ) |>.sqrt
      (fun z : ℂ => by positivity) |>.inv fun z => by positivity).differentiable
        (n := ∞) (by simp) 0
  refine ((((hc.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))).const_smul s).add_const
    c).congr_fderiv (by ext v; simp)).congr_of_eventuallyEq (.of_forall (univBall_apply c hs))

/-- About a point of a uniformised surface there is a positive disc whose boundary is the image of a
round circle. -/
theorem exists_disc (hP : IsSmoothUniformisation S Γ P) {c : ℂ} (hc : 0 < c.im) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s < ε ∧ ball c s ⊆ upperHalfPlaneSet ∧ InjOn P (ball c s) ∧
      ∃ D : EuclideanSpace ℝ (Fin 2) → S.carrier, IsOpenEmbedding D ∧ D 0 = P c ∧
        (Manifold.Orientation.euclidean 2).PreservesAt S.orientation D 0 ∧
        ∀ z : Circle, D (Surface.circlePlane z) = P (c + (s * (√2)⁻¹ : ℝ) * z) := by
  obtain ⟨Φ, hcΦ, hΦ⟩ := hP.isLocalDiffeomorphAt ⟨c, hc⟩
  obtain ⟨s₀, hs₀, hsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Φ.open_source.mem_nhds hcΦ)
    (isOpen_upperHalfPlaneSet.mem_nhds (show c ∈ upperHalfPlaneSet from hc)))
  set s := min s₀ (ε / 2)
  have hs0 : 0 < s := lt_min hs₀ (half_pos hε)
  replace hsub : ball c s ⊆ Φ.source ∩ upperHalfPlaneSet :=
    (ball_subset_ball (min_le_left _ _)).trans hsub
  refine ⟨s, hs0, (min_le_right _ _).trans_lt (half_lt_self hε), fun z hz => (hsub hz).2,
    fun z hz w hw e => ?_, ?_⟩
  · rw [hΦ (hsub hz).1, hΦ (hsub hw).1] at e
    exact Φ.injOn (hsub hz).1 (hsub hw).1 e
  let L := RoundSphere.planeCoordinate
  let T := (L.toHomeomorph.toOpenPartialHomeomorph.trans (univBall c s)).trans
    Φ.toOpenPartialHomeomorph
  have hball : ∀ v : ℂ, univBall c s v ∈ ball c s := fun v => by
    have h := (univBall c s).map_source (x := v) (by simp)
    rwa [univBall_target c hs0] at h
  have hTP : ∀ v, T v = P (univBall c s (L v)) := fun v => (hΦ (hsub (hball _)).1).symm
  have hL0 : L 0 = 0 := map_zero _
  have h0 : univBall c s (L 0) = c := by rw [hL0, univBall_apply_zero]
  refine ⟨T, T.isOpenEmbedding (eq_univ_of_forall fun v => ⟨by simp, (hsub (hball _)).1⟩),
    by rw [hTP, h0], ?_, fun z => ?_⟩
  · have hA := hasFDerivAt_univBall_zero c hs0
    have hL : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) L 0 :=
      L.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)
    have h1 : planeOrientation.PreservesAt planeOrientation (univBall c s) (L 0) := by
      rw [hL0]
      refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
        (mfderiv_eq_fderiv.trans hA.fderiv) ?_
      rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
      simp [hs0]
    have hA' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (univBall c s) (L 0) := by
      rw [hL0]
      exact hA.differentiableAt.mdifferentiableAt
    have h3 : planeOrientation.PreservesAt S.orientation P ((univBall c s ∘ L) 0) := by
      rw [Function.comp_apply, h0]
      exact hP.preservesAt ⟨c, hc⟩
    have h4 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) P ((univBall c s ∘ L) 0) := by
      rw [Function.comp_apply, h0]
      exact (hP.isLocalDiffeomorphAt ⟨c, hc⟩).mdifferentiableAt (by simp)
    have h5 := h3.comp (h1.comp (RoundSphere.preservesAt_planeCoordinate 0) hA' hL) h4
      (hA'.comp (0 : EuclideanSpace ℝ (Fin 2)) hL)
    rwa [show P ∘ (univBall c s ∘ L) = T from funext fun v => (hTP v).symm] at h5
  · have hz : L (Surface.circlePlane z) = (z : ℂ) := by
      refine Complex.ext ?_ ?_ <;> simp [L, RoundSphere.planeCoordinate, Surface.circlePlane]
    rw [hTP, hz, univBall_apply c hs0, Circle.norm_coe, smul_smul, Complex.real_smul, add_comm]
    norm_num

/-- The value of a path transport on a circle, from the class of the circle. -/
theorem toFun_circle_eq {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]
    (τ : PathTransport X G) {q : X} (c : C(Circle, X)) (δ : Path (c 1) q)
    {M : FundamentalGroup.Concat X q → G}
    (hτ : ∀ γ : Path q q, τ.toFun γ =
      M (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))
    (hM : M (loopClass c δ) ∈ Subgroup.center G) {x : X} (γ : Path x x)
    (hγ : ∀ t : I, γ t = c (Circle.exp (2 * Real.pi * t))) :
    τ.toFun γ = M (loopClass c δ) := by
  have h := hτ (δ.symm.trans ((FundamentalGroup.circleLoop c).trans δ))
  rw [τ.map_trans, τ.map_trans, PathTransport.toFun_symm] at h
  replace h : (τ.toFun δ)⁻¹ * (τ.toFun (FundamentalGroup.circleLoop c) * τ.toFun δ) =
    M (loopClass c δ) := h
  rw [inv_mul_eq_iff_eq_mul, Subgroup.mem_center_iff.1 hM (τ.toFun δ)] at h
  exact (τ.toFun_congr γ (FundamentalGroup.circleLoop c) hγ).trans (mul_right_cancel h)

end LaszloTransport
