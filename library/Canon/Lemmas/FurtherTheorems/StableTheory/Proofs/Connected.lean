/-
Steps between connected closed four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Good
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Exchange

/-!
# Steps between connected manifolds

A surgery on two points or on a circle keeps a closed four-manifold connected.

## Main results

* `FurtherTheorems.StableTheory.IsPointStep.connectedSpace`,
  `FurtherTheorems.StableTheory.IsCircleStep.connectedSpace`: the surgeries.
-/

open Set Function Metric Filter Topology
open HandleCalculus.Wall (ClosedFour CircleModel SphereModel IsExchange circleCore sphereCore)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

variable {p q : ℕ} {Z M : ClosedFour} {K : Type*} [TopologicalSpace K] {A B : FourOver K}

/-- A set with dense connected complement. -/
theorem connectedSpace_of_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X}
    {h : X → Y} (hS : IsConnected S) (hh : ∀ x ∈ S, ContinuousAt h x) (hd : Dense (h '' S)) :
    ConnectedSpace Y :=
  connectedSpace_iff_univ.2 (hd.closure_eq ▸ (hS.image h fun x hx =>
    (hh x hx).continuousWithinAt).closure)

/-- The points off the core are dense. -/
theorem dense_compl_image {n : ℕ} {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {T : S × EuclideanSpace ℝ (Fin (n + 1)) → X} (hT : Continuous T) (hTi : Injective T) :
    Dense (T '' {x | x.2 = 0})ᶜ := by
  intro z
  by_cases hz : z ∈ T '' {x | x.2 = 0}
  · obtain ⟨⟨s, v⟩, rfl, rfl⟩ := hz
    have h1 : Dense ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := dense_compl_singleton 0
    have h2 : ContinuousAt (fun v => T (s, v)) (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
      (hT.comp (by fun_prop)).continuousAt
    refine closure_mono ?_ (h2.continuousWithinAt.mem_closure_image (h1 0))
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_compl_iff, hTi.mem_set_image]
    exact hv
  · exact subset_closure hz

/-- The complement of two points of a connected manifold is connected. -/
theorem isConnected_compl_core_zero [ConnectedSpace Z.carrier] {T : TubeModel 0 3 → Z.carrier}
    (hT : Continuous T) (hTi : Injective T) : IsConnected (core T)ᶜ := by
  have : DiscreteTopology (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :=
    ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) _
  have : Finite (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) := finite_of_compact_of_discrete
  have hf : (core T).Finite := by
    rw [core, show {x : TubeModel 0 3 | x.2 = 0} = univ ×ˢ {0} by ext; simp]
    exact (finite_univ.prod (finite_singleton 0)).image T
  refine ⟨(dense_compl_image hT hTi).nonempty, ?_⟩
  rw [compl_eq_univ_sdiff]
  exact Manifold.isPreconnected_diff_finite (I := 𝓡∂ 4)
    (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num))
    isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) hf

/-- A surgery on two points keeps a manifold connected. -/
theorem IsPointStep.connectedSpace (hs : IsPointStep A B) [ConnectedSpace A.space.carrier] :
    ConnectedSpace B.space.carrier := by
  obtain ⟨T, F, h, e, -⟩ := hs
  exact connectedSpace_of_image
    (isConnected_compl_core_zero e.isLocalDiffeomorph_source.contMDiff.continuous
      e.injective_source)
    (fun x hx => (e.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt)
    (e.image_eq ▸ dense_compl_image e.isLocalDiffeomorph_target.contMDiff.continuous
      e.injective_target)

/-- A surgery on a circle keeps a manifold connected. -/
theorem IsCircleStep.connectedSpace (hs : IsCircleStep A B) [ConnectedSpace A.space.carrier] :
    ConnectedSpace B.space.carrier := by
  obtain ⟨T, F, h, e, -⟩ := hs
  have : LocallyPathConnectedSpace A.space.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) _
  have : PathConnectedSpace A.space.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact connectedSpace_of_image e.circleTube.isPathConnected_compl_core.isConnected
    (fun x hx => (e.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt)
    (e.image_eq ▸ dense_compl_image e.sphereTube.isLocalDiffeomorph.contMDiff.continuous
      e.sphereTube.injective)

/-- Equivalent manifolds are connected together. -/
theorem FourOver.Equiv.connectedSpace (hs : A.Equiv B) [ConnectedSpace A.space.carrier] :
    ConnectedSpace B.space.carrier :=
  let ⟨φ, _⟩ := hs
  φ.surjective.connectedSpace φ.continuous

end FurtherTheorems.StableTheory
