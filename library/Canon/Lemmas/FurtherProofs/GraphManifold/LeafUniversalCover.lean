/-
The universal cover of a leaf of a foliated three-manifold is a plane.
-/
import Canon.Lemmas.Covering.ClopenPiece
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Port.Manifold.Surface.OpenPlane
import Canon.Lemmas.Port.Topology.CoveringLocallyCompact
import Canon.Lemmas.Port.Topology.CoveringSecondCountable
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlane

/-!
# The universal covers of the leaves

If no leaf of a foliation of codimension one of a three-manifold is compact, then the universal
covers of the leaves are planes.

## Main results

* `Leafwise.secondCountableTopology`: the leaves are second countable.
* `exists_isLeafPlane`: the universal covers of the leaves are planes.
-/

open Set Filter Topology Topology.Pseudogroup

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

/-- A connected space is second countable if it has an open cover by second countable sets each of
which meets only countably many of them. -/
theorem secondCountableTopology_of_countable_inter {X ι : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {U : ι → Set X} (hU : ∀ a, IsOpen (U a)) (hcov : ∀ x, ∃ a, x ∈ U a)
    (hsc : ∀ a, SecondCountableTopology (U a))
    (hmeet : ∀ a, {b | (U a ∩ U b).Nonempty}.Countable) : SecondCountableTopology X := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · infer_instance
  obtain ⟨a₀, ha₀⟩ := hcov x₀
  -- the sets which are joined to the first one by a chain
  let f (s : Set ι) : Set ι := ⋃ a ∈ s, {b | (U a ∩ U b).Nonempty}
  have hR (n : ℕ) : (f^[n] {a₀}).Countable := Function.Iterate.rec Set.Countable
    (countable_singleton a₀) (fun s hs => hs.biUnion fun a _ => hmeet a) n
  have : Countable (⋃ n, f^[n] {a₀}) := (countable_iUnion hR).to_subtype
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun a : ⋃ n, f^[n] {a₀} => hU a) (IsClopen.eq_univ ⟨?_, isOpen_iUnion fun a => hU a⟩
      ⟨x₀, mem_iUnion.2 ⟨⟨a₀, mem_iUnion.2 ⟨0, rfl⟩⟩, ha₀⟩⟩)
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_)
  obtain ⟨b, hb⟩ := hcov x
  refine ⟨U b, fun y hy hyW => hx ?_, hU b, hb⟩
  obtain ⟨a, hya⟩ := mem_iUnion.1 hyW
  obtain ⟨n, hn⟩ := mem_iUnion.1 a.2
  refine mem_iUnion.2 ⟨⟨b, mem_iUnion.2 ⟨n + 1, ?_⟩⟩, hb⟩
  rw [Function.iterate_succ_apply']
  exact mem_biUnion hn ⟨y, hya, hy⟩

variable {Y : Type u} [TopologicalSpace Y] [SecondCountableTopology Y]
  {F : CodimensionFoliation 3 1 Y}

/-- **The leaves are second countable.** -/
theorem Leafwise.secondCountableTopology {C : Set (Leafwise F)} (hC : IsPreconnected C) :
    SecondCountableTopology C := by
  have := isPreconnected_iff_preconnectedSpace.1 hC
  choose φ hφ hz using F.exists_mem_charts
  obtain ⟨J, hJ, hJY⟩ := TopologicalSpace.countable_cover_nhds fun z =>
    (φ z).open_source.mem_nhds (hz z)
  have := hJ.to_subtype
  -- the plaques of countably many charts
  let e (a : J × EuclideanSpace ℝ (Fin 1)) := chart (hφ a.1) a.2
  let U (a : J × EuclideanSpace ℝ (Fin 1)) : Set C := Subtype.val ⁻¹' (e a).source
  have hU (a) : IsOpen (U a) := (e a).open_source.preimage continuous_subtype_val
  have hsc (a) : SecondCountableTopology (U a) := by
    have h1 := (e a).toHomeomorphSourceTarget.secondCountableTopology
    have h2 : IsInducing fun u : U a => (u.1.1 : Leafwise F) :=
      IsInducing.subtypeVal.comp .subtypeVal
    exact (IsInducing.of_comp (f := fun u : U a => (⟨u.1.1, u.2⟩ : (e a).source)) (by fun_prop)
      continuous_subtype_val h2).secondCountableTopology
  refine secondCountableTopology_of_countable_inter hU (fun x => ?_) hsc fun a => ?_
  · obtain ⟨z, hzJ, hxz⟩ := mem_iUnion₂.1 (hJY.superset (mem_univ ((of F).symm x)))
    exact ⟨(⟨z, hzJ⟩, (φ z ((of F).symm x)).2), hxz, rfl⟩
  · have := hsc a
    have h1 (j : J) : {c | (U a ∩ U (j, c)).Nonempty}.Countable := by
      refine PairwiseDisjoint.countable_of_isOpen (s := fun c => (Subtype.val ⁻¹' U (j, c) :
        Set (U a))) (fun c _ c' _ hcc => disjoint_left.2 fun x hx hx' =>
          hcc (hx.2.symm.trans hx'.2)) (fun c _ => (hU _).preimage continuous_subtype_val) ?_
      rintro c ⟨x, hx, hx'⟩
      exact ⟨⟨x, hx⟩, hx'⟩
    refine (countable_iUnion fun j => (h1 j).image (Prod.mk j)).mono fun b hb => ?_
    exact mem_iUnion.2 ⟨b.1, b.2, hb, rfl⟩

/-- **The universal covers of the leaves are planes**, if no leaf is compact. -/
theorem exists_isLeafPlane [T2Space Y]
    (hF : ∀ C : Set (Leafwise F), IsOpen C → C.Nonempty → ¬ IsCompact C) (y : Y) :
    ∃ p, IsLeafPlane F p ∧ p 0 = y := by
  -- the leaf and its universal cover
  set C := pathComponent (Leafwise.of F y)
  have hC : IsClopen C := .pathComponent _
  have : PathConnectedSpace C :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent
  have : LocallyPathConnectedSpace C := hC.isOpen.locallyPathConnectedSpace
  have := Leafwise.secondCountableTopology (isPathConnected_pathComponent
    (x := Leafwise.of F y)).isConnected.isPreconnected
  obtain ⟨E, _, p, hp, hps, hE⟩ :=
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2))
      (⟨C, hC.isOpen⟩ : TopologicalSpace.Opens
        (Leafwise F))).exists_isCoveringMap_simplyConnectedSpace
  have hq := hp.subtypeVal_comp_of_isClopen hC
  have : T2Space E := Port.t2Space_of_isCoveringMap hp
  have : SecondCountableTopology E := Port.secondCountableTopology_of_isCoveringMap hp
  have : LocallyCompactSpace (Leafwise F) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) _
  have : LocallyCompactSpace E := Port.locallyCompactSpace_of_isCoveringMap hq
  obtain ⟨e⟩ := Port.HasPlaneCharts.nonempty_homeomorph_complex (X := E) (fun x => by
    obtain ⟨e, hxe, he⟩ := hq.isLocalHomeomorph x
    refine ⟨e.trans ((chartAt (EuclideanSpace ℝ (Fin 2)) (p x : Leafwise F)).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph), ?_⟩
    simp [hxe, ← congrFun he x]) fun hE => hF C hC.isOpen ⟨_, mem_pathComponent_self _⟩ (by
      have h1 := isCompact_range hq.continuous
      rwa [range_comp' Subtype.val p, hps.range_eq, image_univ, Subtype.range_coe] at h1)
  -- the given point becomes the origin
  obtain ⟨x, hx⟩ := hps ⟨Leafwise.of F y, mem_pathComponent_self _⟩
  refine ⟨fun z => (Leafwise.of F).symm (p (e (z + e.symm x))),
    hq.comp_homeomorph ((Homeomorph.addRight (e.symm x)).trans e), ?_⟩
  simp [hx]

end FurtherProofs.GraphManifold
