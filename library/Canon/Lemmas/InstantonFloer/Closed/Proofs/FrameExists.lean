/-
Oriented frames of closed oriented three-manifolds exist.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.StandardFraming.Smoothing
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.Exists
import Canon.Manifold3.HomologySphere

/-!
# Oriented frames exist

By Stiefel's theorem a closed connected oriented three-manifold has a smooth positive frame.

* `InstantonFloer.Closed.nonempty_orientedFrame`: such manifolds have oriented frames.
* `InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace`: the connectedness is not needed.
* `InstantonFloer.Closed.nonempty_orientedFrame_of_isIntegralHomologySphere`: so have integral
  homology spheres.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **A closed connected oriented three-manifold has an oriented frame.** -/
theorem nonempty_orientedFrame [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) : Nonempty (OrientedFrame o) := by
  let N : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace N.carrier := ‹ConnectedSpace M›
  obtain ⟨A, hA, hc⟩ := FurtherProofs.SurgeryFrame.exists_coframe N
  obtain ⟨σ, hσ, hσo⟩ := Manifold.exists_smooth_positive_frame o A hA hc
  set u : Fin 3 → (x : M) → TangentSpace (𝓡 3) x :=
    fun i x => σ x (EuclideanSpace.basisFun (Fin 3) ℝ i) with hu
  let b : ∀ x : M, Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) := fun x =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (σ x)
  have hb : ∀ i x, b x i = u i x := fun i x => by simp [b, hu]
  have hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ u univ :=
    ⟨fun {x} _ => by simpa only [← hb] using (b x).linearIndependent,
      fun {x} _ => by simpa only [← hb] using (b x).span_eq.ge,
      fun i => (hσ _).contMDiffOn⟩
  refine ⟨⟨u, hframe, fun x => ?_⟩⟩
  have hbx : hframe.toBasisAt (mem_univ x) = b x :=
    Module.Basis.eq_of_apply_eq fun i => (IsLocalFrameOn.toBasisAt_coe hframe (mem_univ x) i).trans (hb i x).symm
  rw [hbx, ← hσo x]
  show _ = _root_.Orientation.map _ (σ x) (_root_.Orientation.reindex ℝ _ _ _)
  rw [← Basis.orientation_reindex, ← Basis.orientation_map]
  refine congrArg Basis.orientation ?_
  ext i
  simp [b]

/-- **A closed oriented three-manifold has an oriented frame.**  The connected components are
open, and each of them has one. -/
theorem nonempty_orientedFrame_of_compactSpace [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M) : Nonempty (OrientedFrame o) := by
  have hlpc : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hopen : ∀ c : ConnectedComponents M, IsOpen (ConnectedComponents.mk ⁻¹' {c}) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent
  let U : ConnectedComponents M → TopologicalSpace.Opens M := fun c => ⟨_, hopen c⟩
  have hex : ∀ c, Nonempty (OrientedFrame (o.restrictOpens (U c))) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hU : (U x : Set M) = connectedComponent x := connectedComponents_preimage_singleton
    have hconn : ConnectedSpace (U x) :=
      isConnected_iff_connectedSpace.1 (hU ▸ isConnected_connectedComponent)
    have hcomp : CompactSpace (U x) :=
      isCompact_iff_compactSpace.1 (hU ▸ isClosed_connectedComponent.isCompact)
    exact nonempty_orientedFrame _
  let f := fun c => (hex c).some
  let e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x := fun i x =>
    ((f x).toFun i ⟨x, rfl⟩ : EuclideanSpace ℝ (Fin 3))
  have key : ∀ (y : M) c (hy : ConnectedComponents.mk y = c) i,
      (e i y : EuclideanSpace ℝ (Fin 3)) = (f c).toFun i ⟨y, hy⟩ := by
    rintro y c rfl i
    rfl
  have hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ := by
    refine ⟨fun {x} _ => (f x).isFrame.linearIndependent
        (mem_univ (⟨x, rfl⟩ : U x)),
      fun {x} _ => (f x).isFrame.generating (mem_univ (⟨x, rfl⟩ : U x)),
      fun i => contMDiffOn_univ.2 fun x => ?_⟩
    let z : U x := ⟨x, rfl⟩
    refine (contMDiffAt_subtype_iff (x := z)).1 ?_
    refine (((contMDiff_subtype_val (n := ∞)).contMDiff_tangentMap le_rfl).comp
      (contMDiffOn_univ.1 ((f x).isFrame.contMDiffOn i)) z).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply, tangentMap, Manifold.mfderiv_opens_subtype_val]
    exact congrArg (fun v => (⟨y.1, v⟩ : TangentBundle (𝓡 3) M)) (key y.1 x y.2 i)
  refine ⟨⟨e, hframe, fun x => ?_⟩⟩
  refine Eq.trans (congrArg Basis.orientation ?_) ((f x).positive ⟨x, rfl⟩)
  refine congrArg (fun b => Basis.reindex b (finCongr finrank_euclideanSpace_fin.symm)) ?_
  refine Module.Basis.eq_of_apply_eq fun i => ?_
  exact (IsLocalFrameOn.toBasisAt_coe hframe (mem_univ x) i).trans
    (IsLocalFrameOn.toBasisAt_coe (f x).isFrame (mem_univ _) i).symm

/-- An integral homology sphere has an oriented frame. -/
theorem nonempty_orientedFrame_of_isIntegralHomologySphere (o : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) : Nonempty (OrientedFrame o) := by
  obtain ⟨-, _, _, -, _, -⟩ := hM
  exact nonempty_orientedFrame o

end InstantonFloer.Closed

end
