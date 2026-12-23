/-
The two closed unit balls, and the frames that begin with the outward normal.
-/
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Manifold.Models.BoundaryFrame
import Canon.Manifold.Models.ClosedBallSignature
import Canon.Published2.ClosedBall.Outward
import Canon.Published2.SpinStructure.Pullback

/-!
# The unit sphere as the boundary of the two closed balls

The closed unit ball has two atlases in the library: the one of `Manifold.ClosedBall` comes from
inversions, the one of `Published2.ClosedBall` from regular domains of `ℝⁿ`.  The identity is a
diffeomorphism between them and preserves the orientation.  It carries the frames of the sphere with
the outward normal in front to the same frames, and so both balls induce the same spin structure on
the sphere.

## Main results

* `Published2.Links.ClosedBall.diffeomorph`
* `Published2.Links.ClosedBall.differential_comp_boundaryFrame`
* `Published2.Links.ClosedBall.boundarySpin_pullback`
* `Published2.Links.ClosedBall.boundarySpin_eq`
-/

open Manifold Module Published2.OrientedFrames
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.ClosedBall

section

variable (n : ℕ) [NeZero n]

/-- The identity between the two closed unit balls is a diffeomorphism. -/
def diffeomorph : Manifold.ClosedBall n ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ Published2.ClosedBall n where
  toFun x := ⟨x.val, x.2⟩
  invFun x := Manifold.ClosedBall.mk x.val (mem_closedBall_zero_iff.1 x.2)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun :=
    Published2.ClosedBall.isSmoothDomain.contMDiff_of_comp Manifold.ClosedBall.contMDiff_val
  contMDiff_invFun := Manifold.ClosedBall.contMDiff_mk
    Published2.ClosedBall.isSmoothDomain.contMDiff fun x => mem_closedBall_zero_iff.1 x.2

/-- The identity between the two closed unit balls preserves the orientation. -/
theorem preserves_diffeomorph : (Manifold.ClosedBall.orientation n).Preserves
    (Published2.ClosedBall.orientation n) (diffeomorph n) := fun x =>
  Manifold.Orientation.PreservesAt.of_comp_left (f := diffeomorph n)
    (Published2.ClosedBall.preserves_val _)
    (show (Manifold.ClosedBall.orientation n).PreservesAt _
      (Published2.ClosedBall.val ∘ diffeomorph n) x from Manifold.ClosedBall.preserves_val x)
    (Published2.ClosedBall.isSmoothDomain.contMDiff.mdifferentiable (by simp) _)
    ((diffeomorph n).mdifferentiable (by simp) _)

/-- The identity between the two closed unit balls, as a map of oriented frames. -/
abbrev frameMap : C(OrientedFrameBundle (Manifold.ClosedBall.orientation n),
    OrientedFrameBundle (Published2.ClosedBall.orientation n)) :=
  differential (preserves_diffeomorph n) ((diffeomorph n).contMDiff.of_le (by simp)) rfl

end

variable {n : ℕ}

/-- The frame that the second ball gives to a frame of the sphere, read in `ℝⁿ⁺¹`. -/
theorem tangentMap_val_outwardVectors (p : OrientedFrameBundle (sphereOrientation n))
    (k : Fin (n + 1)) :
    tangentMap (𝓡∂ (n + 1)) (𝓡 (n + 1)) (Published2.ClosedBall.val (n := n + 1))
      (Published2.ClosedBall.outwardVectors p k) =
        ⟨p.1.1, Manifold.ClosedBall.boundaryVectors n p k⟩ := by
  refine Fin.cases ?_ (fun j => ?_) k
  · exact congrArg (Bundle.TotalSpace.mk _) (Published2.ClosedBall.mfderiv_val_outwardNormal p.1.1)
  · refine (congrArg (fun v => tangentMap (𝓡∂ (n + 1)) (𝓡 (n + 1)) Published2.ClosedBall.val
      (tangentMap (𝓡 n) (𝓡∂ (n + 1)) Published2.ClosedBall.ofSphere v))
        (OrientedFrameBundle.totalSpaceMk_vec p _).symm).trans ?_
    exact congrArg (Bundle.TotalSpace.mk _)
      (Published2.ClosedBall.mfderiv_val_mfderiv_ofSphere p.1.1 _)

/-- The frame that the first ball gives to a frame of the sphere, read in `ℝⁿ⁺¹`. -/
theorem tangentMap_val_boundaryFrame (p : OrientedFrameBundle (sphereOrientation n))
    (k : Fin (n + 1)) :
    tangentMap (𝓡∂ (n + 1)) (𝓡 (n + 1)) (Manifold.ClosedBall.val (n := n + 1))
      ((Manifold.ClosedBall.boundaryFrame n p).1.2 (finCongr finrank_euclideanSpace_fin.symm k)) =
        ⟨p.1.1, Manifold.ClosedBall.boundaryVectors n p k⟩ := by
  rw [Manifold.ClosedBall.frame_apply_eq]
  exact Manifold.ClosedBall.totalSpace_mk_congr
    (congrArg Manifold.ClosedBall.val (Manifold.ClosedBall.boundaryFrame_proj p))
    (Manifold.ClosedBall.mvfderiv_val_vec_boundaryFrame p k)

variable (n)

/-- **The outward normal first.**  The identity between the two closed unit balls carries the frame
that the first one gives to a frame of the sphere to the frame that the second one gives to it. -/
theorem differential_comp_boundaryFrame :
    (frameMap (n + 1)).comp (Manifold.ClosedBall.boundaryFrame n) =
      Published2.ClosedBall.outwardFrame n := by
  have hv := (Published2.ClosedBall.isSmoothDomain (n := n + 1)).contMDiff
  have he : Topology.IsEmbedding (Published2.ClosedBall.val (n := n + 1)) :=
    Topology.IsEmbedding.subtypeVal
  have hinj := (isEmbedding_tangentMap he (hv.of_le (by simp))
    (OrientedFrameBundle.injective_mfderiv_of_preserves
      Published2.ClosedBall.preserves_val)).injective
  refine ContinuousMap.ext fun p => Subtype.ext (Prod.ext
    (congrArg (diffeomorph (n + 1)) (Manifold.ClosedBall.boundaryFrame_proj p)) (funext fun i =>
      hinj (Eq.trans ?_ (tangentMap_val_outwardVectors p _).symm)))
  refine Eq.trans ?_ (tangentMap_val_boundaryFrame p _)
  exact (tangentMap_comp_at _ (hv.mdifferentiable (by simp) _)
    ((diffeomorph (n + 1)).mdifferentiable (by simp) _)).symm

attribute [local instance] connectedSpace_sphere Published2.ClosedBall.connectedSpace

variable {n}

/-- **The induced spin structure.**  A spin structure of the second closed unit ball and its
pull-back to the first one induce the same spin structure on the unit sphere. -/
theorem boundarySpin_pullback [NeZero n] {p₀ : OrientedFrameBundle (sphereOrientation n)}
    (σ : SpinStructureB (Published2.ClosedBall.orientation (n + 1))
      (Published2.ClosedBall.outwardFrame n p₀)) :
    Manifold.ClosedBall.boundarySpin (SpinStructure.pullback (preserves_diffeomorph (n + 1))
      ((diffeomorph (n + 1)).contMDiff.of_le (by simp)) rfl
        (DFunLike.congr_fun (differential_comp_boundaryFrame n) p₀ ▸ σ)) =
      Published2.ClosedBall.boundarySpin σ := by
  suffices h : ∀ (G : C(OrientedFrameBundle (sphereOrientation n), _))
      (hG : (frameMap (n + 1)).comp (Manifold.ClosedBall.boundaryFrame n) = G)
      (σ : SpinStructureB (Published2.ClosedBall.orientation (n + 1)) (G p₀)),
      (SpinStructure.pullback (preserves_diffeomorph (n + 1))
        ((diffeomorph (n + 1)).contMDiff.of_le (by simp)) rfl
          (DFunLike.congr_fun hG p₀ ▸ σ)).1.comp (FundamentalGroup.map
            (Manifold.ClosedBall.boundaryFrame n) p₀) = σ.1.comp (FundamentalGroup.map G p₀) from
    Subtype.ext (h _ (differential_comp_boundaryFrame n) σ)
  rintro _ rfl σ
  refine MonoidHom.ext fun g => congrArg σ.1 ?_
  induction g using Quotient.inductionOn
  rfl

/-- **The two balls induce the same spin structure**: every spin structure of the one and every spin
structure of the other induce the same spin structure on the unit sphere. -/
theorem boundarySpin_eq [NeZero n] {p₀ : OrientedFrameBundle (sphereOrientation n)}
    (τ : SpinStructureB (Manifold.ClosedBall.orientation (n + 1))
      (Manifold.ClosedBall.boundaryFrame n p₀))
    (σ : SpinStructureB (Published2.ClosedBall.orientation (n + 1))
      (Published2.ClosedBall.outwardFrame n p₀)) :
    Manifold.ClosedBall.boundarySpin τ = Published2.ClosedBall.boundarySpin σ := by
  have : Subsingleton (Abelianization (FundamentalGroup (Manifold.ClosedBall (n + 1))
      (OrientedFrameBundle.proj (Manifold.ClosedBall.boundaryFrame n p₀)))) :=
    QuotientGroup.mk_surjective.subsingleton
  have := SpinStructureB.subsingleton_of_subsingleton_abelianization
    (o := Manifold.ClosedBall.orientation (n + 1)) (p₀ := Manifold.ClosedBall.boundaryFrame n p₀)
  rw [← boundarySpin_pullback σ]
  exact congrArg _ (Subsingleton.elim _ _)

end Published2.Links.ClosedBall
