/-
Flat bundles with a given transport.
-/
import Canon.Lemmas.Covering.LocalPotential
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Gauge.FlatBundle.Gluing
import Canon.Lemmas.Gauge.FlatHolonomy.Transport
import Canon.Lemmas.Manifold.ModelTopology

/-!
# Flat bundles with a given transport

Every path transport on a manifold, possibly with boundary, with values in a Lie group is the
transport of a flat connection on a smooth principal bundle, glued from the potentials on small
open sets.

## Main results

* `PrincipalBundle.exists_flatBundle_of_transport`: the flat bundle.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u v

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) {M : Type u} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {G : Type v} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Every path transport with values in a Lie group is the transport of a flat bundle.** -/
theorem exists_flatBundle_of_transport (τ : PathTransport M G) :
    ∃ (P : PrincipalBundle.{max u v} G M) (_ : ChartedSpace (ModelProd HM H) P.E)
      (_ : IsManifold (IM.prod I) ∞ P.E) (hP : P.IsSmooth IM I (IM.prod I)) (q : M → P.E),
      ∃ Θ ∈ P.flatConnections I (IM.prod I) hP, (∀ x, P.proj (q x) = x) ∧
        IsFlatTransport IM (IM.prod I) Θ q τ := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners IM M
  have : ContinuousMul G := continuousMul_of_contMDiffMul I ∞
  choose U u hU hxU hu using τ.exists_isPotentialOn_nhds
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners IM M)
  let A : PotentialCovering.Atlas M M G :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := id
      mem_baseSet_at := hxU
      pot := fun i y => (u i y)⁻¹
      pot_ratio := fun i j y hy => by
        have hV : IsOpen (U i ∩ U j) := (hU i).inter (hU j)
        obtain ⟨c, hc⟩ := PathTransport.IsPotentialOn.exists_const_mul
          ((hu i).mono (pathComponentIn_subset.trans inter_subset_left))
          ((hu j).mono (pathComponentIn_subset.trans inter_subset_right))
          (isPathConnected_pathComponentIn hy)
        filter_upwards [(hV.pathComponentIn y).mem_nhds (mem_pathComponentIn_self hy)] with z hz
        rw [hc z hz, hc y (mem_pathComponentIn_self hy)]
        group }
  obtain ⟨P, _, _, hP, q, Θ, hΘ, hq, hs⟩ := A.exists_flatBundle M G IM I
  refine ⟨P, _, _, hP, q, Θ, hΘ, hq, fun V s hs' g hg => ?_⟩
  refine PathTransport.isPotentialOn_of_cover hU (fun x => ⟨x, hxU x⟩) hu hs'.1 fun i x hx => ?_
  have := hs'.eventually_coord (hs i) hΘ.1 hg (fun y _ => rfl) hx
  exact this.filter_mono nhdsWithin_le_nhds

end PrincipalBundle
