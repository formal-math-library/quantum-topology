/-
Positive frames of the closures of the exteriors of knots of the 3-sphere.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Supplements.InstantonKnot.SeifertCoframe
import Canon.Lemmas.Manifold.QuaternionFrameSmooth
import Canon.Lemmas.Manifold.StandardFraming.Smoothing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.StandardCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Connected

/-!
# Frames of closures

Every knot of the 3-sphere has a preferred closure of genus one whose manifold has a smooth positive
frame.

## Main results

* `FurtherNotions.ClosureFrame.nonempty_orientedFrame_of_coframe`: frames from coframes.
* `FurtherNotions.ClosureFrame.exists_closure_orientedFrame`: the closure with its frame.
-/

open Set Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.ClosureFrame

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior InstantonFloer.Closed
open FurtherProofs.InstantonKnot
open Metric (sphere)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- A closed connected oriented three-manifold with a continuous coframe has an oriented frame. -/
theorem nonempty_orientedFrame_of_coframe {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    {A : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ} (hA : ∀ x, Injective (A x))
    (hc : Continuous fun u : TangentBundle (𝓡 3) M => A u.proj u.2) :
    Nonempty (OrientedFrame o) := by
  let A' : (x : M) → TangentSpace (𝓡 3) x →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
    (flatCoords.symm.toLinearEquiv.toLinearMap).comp (A x).toLinearMap
  have hA' : ∀ x, Bijective (A' x) := fun x => by
    let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (flatCoords.symm.toLinearEquiv.toLinearMap).comp (A x).toLinearMap
    have h1 : Injective D := flatCoords.symm.injective.comp (hA x)
    exact ⟨h1, (LinearMap.injective_iff_surjective (f := D)).1 h1⟩
  obtain ⟨σ, hσ, hσo⟩ := Manifold.exists_smooth_positive_frame o A' hA'
    (flatCoords.symm.continuous.comp hc)
  let b : ∀ x : M, Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) := fun x =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (σ x)
  have hb : ∀ i x, b x i = σ x (EuclideanSpace.basisFun (Fin 3) ℝ i) := fun i x => by simp [b]
  have hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i x => b x i) univ :=
    ⟨fun {x} _ => (b x).linearIndependent, fun {x} _ => (b x).span_eq.ge, fun i => by
      simp only [hb]
      exact (hσ _).contMDiffOn⟩
  refine ⟨⟨_, hframe, fun x => ?_⟩⟩
  have hbx : hframe.toBasisAt (mem_univ x) = b x :=
    Module.Basis.eq_of_apply_eq fun i => IsLocalFrameOn.toBasisAt_coe hframe (mem_univ x) i
  rw [hbx, ← hσo x]
  show _ = _root_.Orientation.map _ (σ x) (_root_.Orientation.reindex ℝ _ _ _)
  rw [← Basis.orientation_reindex, ← Basis.orientation_map]
  refine congrArg Basis.orientation ?_
  ext i
  simp [b]

/-- **A framed closure**: every knot of the 3-sphere has a preferred closure with a standard curve
whose manifold has an oriented frame. -/
theorem exists_closure_orientedFrame
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (G : Sutured.KnotClosure K) (w : Set G.Y), IsPreferredClosure G ∧
      InstantonFloer.Admissible.IsStandardCurve G.closure w ∧
      Nonempty (OrientedFrame G.orientation) := by
  obtain ⟨T, F, δ, θ, h⟩ := exists_isSeifertMap K
  obtain ⟨A, hA, hc⟩ := Supplements.exists_coframe_closed_of_angle
    Manifold.isLocalFrameOn_quatFrame (Manifold.sphereOrientation 3) T
    (hasFDerivAt_im_collapse h.pos) (fun z => collapse_eq_one_iff h.pos h.le_one) h.contMDiffOn
    h.norm_eq_one h.angularForm_ne_zero h.apply_tube
  have : ConnectedSpace (Closed T) := connectedSpace_knotClosure (seifertClosure h)
  exact ⟨seifertClosure h, _, isPreferredClosure_seifertClosure h,
    isStandardCurve_annulusClosure h.preservesOrientation (preserves_seifertClosure h),
    nonempty_orientedFrame_of_coframe (M := Closed T) _ hA hc⟩

end FurtherNotions.ClosureFrame

end
