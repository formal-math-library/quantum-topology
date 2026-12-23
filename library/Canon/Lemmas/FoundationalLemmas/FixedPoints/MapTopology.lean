import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Separation.Hausdorff

/-!
# Two continuity facts about compact-open topologies

Precomposition with a family of maps parametrised by a locally compact space is jointly
continuous, although composition of maps is not continuous when the middle space fails to be
locally compact; and currying is continuous out of a Hausdorff space.

## Main results

* `FoundationalLemmas.FixedPoints.MapTopology.continuous_precompFamily`
* `FoundationalLemmas.FixedPoints.MapTopology.continuous_curry_of_t2Space`
-/

open Set Filter Topology

namespace FoundationalLemmas.FixedPoints.MapTopology

variable {T X X' Y : Type*} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y]

/-- Precomposition `(f, t) ↦ f ∘ Φ t` with a continuous family `Φ : T × X → X'` is jointly
continuous when the parameter space `T` is locally compact. -/
theorem continuous_precompFamily [LocallyCompactSpace T] (Φ : C(T × X, X')) :
    Continuous fun p : C(X', Y) × T ↦ p.1.comp (Φ.curry p.2) := by
  refine continuous_iff_continuousAt.2 fun ⟨f, t⟩ ↦ ?_
  rw [ContinuousAt, ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU H
  obtain ⟨N, W, hN, -, htN, hKW, hNW⟩ := generalized_tube_lemma (isCompact_singleton (x := t)) hK
    (hU.preimage (f.continuous.comp Φ.continuous))
    (fun p hp ↦ by
      obtain ⟨rfl, hp₂⟩ := hp
      exact H hp₂)
  obtain ⟨V, hV, hVN, hVc⟩ := local_compact_nhds (hN.mem_nhds (htN rfl))
  refine Filter.eventually_of_mem (prod_mem_nhds
    (ContinuousMap.eventually_mapsTo ((hVc.prod hK).image Φ.continuous) hU ?_) hV) ?_
  · rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    exact hNW ⟨hVN hs, hKW hx⟩
  · rintro ⟨f', s⟩ ⟨hf', hs⟩ x hx
    exact hf' ⟨(s, x), ⟨hs, hx⟩, rfl⟩

/-- Currying `C(X × X', Y) → C(X, C(X', Y))` is continuous for a Hausdorff space `X`. -/
theorem continuous_curry_of_t2Space [T2Space X] :
    Continuous (ContinuousMap.curry : C(X × X', Y) → C(X, C(X', Y))) := by
  classical
  refine continuous_iff_continuousAt.2 fun F ↦ ?_
  rw [ContinuousAt, ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK V hV H
  have hS : ∀ x : K, ∃ S : Set (Set X' × Set Y), S.Finite ∧
      (∀ L U, (L, U) ∈ S → IsCompact L ∧ IsOpen U ∧ MapsTo (F.curry x.1) L U) ∧
      {g : C(X', Y) | ∀ L U, (L, U) ∈ S → MapsTo g L U} ⊆ V := fun x ↦
    ContinuousMap.mem_nhds_iff.1 (hV.mem_nhds (H x.2))
  choose S hSf hS hSV using hS
  let N : K → Set X := fun x ↦ F.curry ⁻¹' ⋂ q ∈ S x, {g : C(X', Y) | MapsTo g q.1 q.2}
  have hNo : ∀ x, IsOpen (N x) := fun x ↦ ((hSf x).isOpen_biInter fun q hq ↦
    ContinuousMap.isOpen_setOfPred_mapsTo (hS x q.1 q.2 hq).1 (hS x q.1 q.2 hq).2.1).preimage
      F.curry.continuous
  have hNx : ∀ x : K, x.1 ∈ N x := fun x ↦ mem_iInter₂.2 fun q hq ↦ (hS x q.1 q.2 hq).2.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover N hNo fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hNx ⟨x, hx⟩⟩
  obtain ⟨C, hC, hCN, hKC⟩ := hK.finite_compact_cover t N (fun i _ ↦ hNo i) ht
  have key : ∀ x ∈ t, ∀ᶠ (G : C(X × X', Y)) in 𝓝 F, ∀ q ∈ S x, MapsTo G (C x ×ˢ q.1) q.2 := by
    intro x _
    refine (hSf x).eventually_all.2 fun q hq ↦ ContinuousMap.eventually_mapsTo
      ((hC x).prod (hS x q.1 q.2 hq).1) (hS x q.1 q.2 hq).2.1 fun p hp ↦ ?_
    exact mem_iInter₂.1 (hCN x hp.1) q hq hp.2
  filter_upwards [(eventually_all_finset t).2 key] with G hG e he
  obtain ⟨x, hx, hex⟩ := mem_iUnion₂.1 (hKC ▸ he : e ∈ ⋃ i ∈ t, C i)
  exact hSV x fun L U hq y hy ↦ hG x hx (L, U) hq (Set.mk_mem_prod hex hy)

end FoundationalLemmas.FixedPoints.MapTopology
