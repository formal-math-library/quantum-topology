/-
Frames of the closed unit ball at points of the unit sphere.
-/
import Canon.Lemmas.Links2.Manifold.ClosedBallCollar
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.SpinTQFT.Rigid.PushEmbedding
import Canon.Manifold.FrameBundle

/-!
# Frames of the closed unit ball at its boundary

At a point of the unit sphere, the outward normal followed by a positively oriented frame of the
sphere is a positively oriented frame of the closed unit ball.

## Main definitions and results

* `Published2.ClosedBall.ofSphere`: the inclusion of the unit sphere in the closed unit ball.
* `Published2.ClosedBall.outwardNormal`: the outward normal.
* `Published2.ClosedBall.outwardVectors`: the outward normal followed by a frame of the sphere.
* `Published2.ClosedBall.isOrientedFrame_outwardVectors`: they form a frame of the ball.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.ClosedBall

variable {n : ℕ}

/-- The closed unit ball is path connected. -/
theorem pathConnectedSpace (n : ℕ) : PathConnectedSpace (ClosedBall n) :=
  isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).isPathConnected
      (Metric.nonempty_closedBall.2 zero_le_one))

/-- The closed unit ball is connected. -/
theorem connectedSpace (n : ℕ) : ConnectedSpace (ClosedBall n) :=
  have := pathConnectedSpace n
  inferInstance

/-- The inclusion of the unit sphere in the closed unit ball. -/
def ofSphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ClosedBall (n + 1) :=
  ⟨x, Metric.sphere_subset_closedBall x.2⟩

/-- The inclusion of the unit sphere in the closed unit ball is smooth. -/
theorem contMDiff_ofSphere : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (ofSphere (n := n)) :=
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  isSmoothDomain.contMDiff_of_comp (f := ofSphere (n := n)) (contMDiff_coe_sphere (n := n))

/-- The outward normal of the unit sphere at the point `x`: the tangent vector of the closed unit
ball at `x` whose image in `ℝⁿ⁺¹` is `x`. -/
def outwardNormal (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TangentSpace (𝓡∂ (n + 1)) (ofSphere x) :=
  (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) (val : ClosedBall (n + 1) → _) (ofSphere x)).inverse
    (x : EuclideanSpace ℝ (Fin (n + 1)))

/-- The image of the outward normal at `x` in `ℝⁿ⁺¹` is `x`. -/
theorem mfderiv_val_outwardNormal (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) (val : ClosedBall (n + 1) → _) (ofSphere x)
      (outwardNormal x) = (x : EuclideanSpace ℝ (Fin (n + 1))) := by
  obtain ⟨A, hA, -⟩ := preserves_val (ofSphere x)
  let B : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearEquiv.toContinuousLinearEquiv A
  have h1 : mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) (val : ClosedBall (n + 1) → _) (ofSphere x) =
      B.toContinuousLinearMap := ContinuousLinearMap.ext fun v => (hA v).symm
  have h2 : outwardNormal x = B.symm (x : EuclideanSpace ℝ (Fin (n + 1))) :=
    (congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) =>
      L.inverse (x : EuclideanSpace ℝ (Fin (n + 1)))) h1).trans
        (congrArg (fun L => L (x : EuclideanSpace ℝ (Fin (n + 1))))
          (ContinuousLinearMap.inverse_equiv B))
  rw [h2]
  exact (hA _).symm.trans (B.apply_symm_apply _)

/-- The outward normal of the sphere at the point `x` of a frame `(x, (v₁, …, vₙ))`, followed by the
vectors `v₁, …, vₙ` of the frame. -/
def outwardVectors (p : Manifold.OrientedFrameBundle (Manifold.sphereOrientation n)) :
    Fin (n + 1) → TangentBundle (𝓡∂ (n + 1)) (ClosedBall (n + 1)) :=
  Fin.cons ⟨ofSphere p.1.1, outwardNormal p.1.1⟩ fun i =>
    tangentMap (𝓡 n) (𝓡∂ (n + 1)) ofSphere (p.1.2 (finCongr finrank_euclideanSpace_fin.symm i))

/-- The differential of the inclusion of the sphere in `ℝⁿ⁺¹` is the one of its inclusion in the
ball, followed by the one of the inclusion of the ball. -/
theorem mfderiv_val_mfderiv_ofSphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) (val : ClosedBall (n + 1) → _) (ofSphere x)
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) ofSphere x v) =
        mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x v := by
  have h1 := mfderiv_comp x (isSmoothDomain.contMDiff.mdifferentiableAt (by simp))
    (contMDiff_ofSphere.mdifferentiableAt (x := x) (by simp))
  exact (congrArg (fun L => L v) h1).symm

/-- The outward normal and the vectors of a positively oriented frame of the sphere form a
positively oriented frame of the closed unit ball. -/
theorem isOrientedFrame_outwardVectors
    (p : Manifold.OrientedFrameBundle (Manifold.sphereOrientation n)) :
    Manifold.IsOrientedFrame (orientation (n + 1))
      (ofSphere p.1.1, fun i => outwardVectors p (finCongr finrank_euclideanSpace_fin i)) := by
  obtain ⟨b, hb, hv⟩ := p.2
  obtain ⟨A', hA', hA'o⟩ := preserves_val (ofSphere p.1.1)
  let A : TangentSpace (𝓡∂ (n + 1)) (ofSphere p.1.1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := A'
  let e := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let w : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) (ofSphere p.1.1) :=
    Fin.cons (outwardNormal p.1.1) fun j => mfderiv (𝓡 n) (𝓡∂ (n + 1)) ofSphere p.1.1
      (b (finCongr finrank_euclideanSpace_fin.symm j))
  have hw : ∀ i, outwardVectors p i = ⟨ofSphere p.1.1, w i⟩ := by
    refine Fin.cases rfl fun j => ?_
    refine (congrArg (tangentMap (𝓡 n) (𝓡∂ (n + 1)) ofSphere) (hv _)).trans ?_
    rfl
  have hdet : 0 < e.det fun i => A (w i) := by
    refine lt_of_lt_of_eq ((Manifold.basis_orientation_eq_sphereOrientation_iff n p.1.1 b).1 hb)
      (congrArg e.det (funext (Fin.cases ?_ fun j => ?_)))
    · exact ((hA' _).trans (mfderiv_val_outwardNormal p.1.1)).symm
    · exact ((hA' _).trans (mfderiv_val_mfderiv_ofSphere p.1.1 _)).symm
  obtain ⟨hli, hsp⟩ := e.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hdet.ne')
  let c := ((Basis.mk hli hsp.ge).map A.symm).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)).symm)
  have hc : ∀ i, c i = w (finCongr finrank_euclideanSpace_fin i) := fun i => by
    rw [Basis.reindex_apply, Basis.map_apply, Basis.mk_apply, LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨c, ?_, fun i => (hw _).trans (congrArg _ (hc i).symm)⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) (ofSphere p.1.1)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (n + 1))))
  refine (c.orientation.eq_or_eq_neg ((orientation (n + 1)).toFun (ofSphere p.1.1))
    (Fintype.card_fin _)).resolve_right fun h => ?_
  obtain ⟨B, hB, hBo⟩ : (-orientation (n + 1)).PreservesAt
      (Manifold.Orientation.euclidean (n + 1)) val (ofSphere p.1.1) := by
    refine (Manifold.Orientation.preservesAt_euclidean_iff_det_pos finrank_euclideanSpace_fin c h).2
      (lt_of_lt_of_eq hdet (congrArg e.det (funext fun j => ?_)))
    rw [hc]
    exact hA' _
  obtain rfl : A' = B := LinearEquiv.ext fun v => (hA' v).trans (hB v).symm
  exact Module.Ray.ne_neg_self _ ((_root_.Orientation.map _ A').injective
    ((_root_.Orientation.reindex ℝ _ (finCongr A'.finrank_eq)).injective (hA'o.trans hBo.symm)))

/-- The outward normal depends continuously on the point. -/
theorem continuous_outwardNormal :
    Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      (⟨ofSphere x, outwardNormal x⟩ : TangentBundle (𝓡∂ (n + 1)) (ClosedBall (n + 1))) := by
  have he : Topology.IsEmbedding (val : ClosedBall (n + 1) → _) := Topology.IsEmbedding.subtypeVal
  refine (Manifold.isEmbedding_tangentMap he (isSmoothDomain.contMDiff.of_le (by simp))
    (Manifold.OrientedFrameBundle.injective_mfderiv_of_preserves preserves_val)).continuous_iff.2 ?_
  have h1 : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      (tangentBundleModelSpaceHomeomorph (𝓡 (n + 1))).symm
        ((x, x) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 (n + 1))).symm.continuous.comp
      (continuous_subtype_val.prodMk continuous_subtype_val)
  exact h1.congr fun x => congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) =>
    (⟨x, v⟩ : TangentBundle (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))))
      (mfderiv_val_outwardNormal x).symm

/-- The outward normal and the vectors of a frame depend continuously on the frame. -/
theorem continuous_outwardVectors (i : Fin (n + 1)) :
    Continuous fun p : Manifold.OrientedFrameBundle (Manifold.sphereOrientation n) =>
      outwardVectors p i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_outwardNormal.comp (continuous_fst.comp continuous_subtype_val)
  · exact (contMDiff_ofSphere.continuous_tangentMap (by simp)).comp
      ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val))

end Published2.ClosedBall
