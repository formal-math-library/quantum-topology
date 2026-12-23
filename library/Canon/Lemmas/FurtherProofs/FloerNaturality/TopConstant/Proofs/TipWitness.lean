/-
The tips of a family of circles give a finite witness.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.TippedFamily

/-!
# Witnesses from tips

A family with tips in the complement of a closed set has a finite witness there, against every
other family of a diagram in the closed set: the ends of the paths through the tips.

## Main results

* `FurtherProofs.FloerNaturality.HasTips.exists_isCircleWitness`: the witness.
-/

open Set Function Topology HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy Manifold3
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

/-- Finitely many disjoint closed connected sets are determined by their union. -/
theorem range_eq_of_iUnion_eq {X ι : Type*} [TopologicalSpace X] [Finite ι] {A B : ι → Set X}
    (hA : ∀ i, IsClosed (A i)) (hA' : ∀ i, IsConnected (A i)) (hAd : Pairwise (Disjoint on A))
    (hB : ∀ i, IsClosed (B i)) (hB' : ∀ i, IsConnected (B i)) (hBd : Pairwise (Disjoint on B))
    (h : ⋃ i, A i = ⋃ i, B i) : range A = range B := by
  have sub : ∀ {A B : ι → Set X}, (∀ i, IsClosed (A i)) → (∀ i, IsConnected (A i)) →
      (∀ i, IsClosed (B i)) → Pairwise (Disjoint on B) → ⋃ i, A i = ⋃ i, B i →
        ∀ i, ∃ j, A i ⊆ B j := by
    intro A B hA hA' hB hBd h i
    obtain ⟨x, hx⟩ := (hA' i).nonempty
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h.le (mem_iUnion.2 ⟨i, hx⟩))
    refine ⟨j, ((isPreconnected_iff_subset_of_fully_disjoint_closed (hA i)).1
      (hA' i).isPreconnected _ (⋃ k : {k // k ≠ j}, B k) (hB j)
      (isClosed_iUnion_of_finite fun k => hB k) (fun y hy => ?_)
      (disjoint_iUnion_right.2 fun k => hBd k.2.symm)).resolve_right fun hs => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (h.le (mem_iUnion.2 ⟨i, hy⟩))
      by_cases e : k = j
      · exact .inl (e ▸ hk)
      · exact .inr (mem_iUnion.2 ⟨⟨k, e⟩, hk⟩)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hs hx)
      exact disjoint_left.1 (hBd k.2) hk hj
  have sub' : ∀ {A B : ι → Set X}, (∀ i, IsClosed (A i)) → (∀ i, IsConnected (A i)) →
      Pairwise (Disjoint on A) → (∀ i, IsClosed (B i)) → (∀ i, IsConnected (B i)) →
        Pairwise (Disjoint on B) → ⋃ i, A i = ⋃ i, B i → range A ⊆ range B := by
    rintro A B hA hA' hAd hB hB' hBd h _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := sub hA hA' hB hBd h i
    obtain ⟨k, hk⟩ := sub hB hB' hA hAd h.symm j
    obtain rfl : i = k := by
      by_contra hne
      obtain ⟨x, hx⟩ := (hA' i).nonempty
      exact disjoint_left.1 (hAd hne) hx (hk (hj hx))
    exact ⟨j, hk.antisymm hj⟩
  exact (sub' hA hA' hAd hB hB' hBd h).antisymm (sub' hB hB' hBd hA hA' hAd h.symm)

variable {E : PointedDiagram} {C : Set E.Surface} {t c : Fin E.d → Circle → E.Surface}

/-- **Tips give a finite witness** off the closed set. -/
theorem HasTips.exists_isCircleWitness (h : HasTips (range E.w) C t) (ht : IsDiagramFamily E t)
    (hc : IsDiagramFamily E c) (hC : circleSet c ⊆ C) :
    ∃ Q : Set E.Surface, Q.Finite ∧ Disjoint Q C ∧ IsCircleWitness (range E.w) Q t c := by
  have : LocallyPathConnectedSpace E.Surface := ChartedSpace.locallyPathConnectedSpace ℂ E.Surface
  obtain ⟨F, hF, htips⟩ := h
  choose x hx y hy γ hγ hγi hγl using htips
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hc.isSmoothEmbedding hc.disjoint
  have hG' : G.union = circleSet c := union_eq_circleSet (congrArg range (funext hG))
  have hcomp : ∀ {b : Fin E.d → Circle → E.Surface}, IsDiagramFamily E b →
      (∀ i, IsClosed (range (b i))) ∧ ∀ i, IsConnected (range (b i)) := fun hb =>
    ⟨fun i => (isCompact_range (hb.isSmoothEmbedding i).isEmbedding.continuous).isClosed,
      fun i => isConnected_range (hb.isSmoothEmbedding i).isEmbedding.continuous⟩
  let Q : Set E.Surface := ⋃ i, {y i 1 (.inl rfl), y i (-1) (.inr rfl)}
  have hQ : ∀ {q}, q ∈ Q → ∃ i e he, q = y i e he := fun hq => by
    obtain ⟨i, rfl | rfl⟩ := mem_iUnion.1 hq
    exacts [⟨i, _, _, rfl⟩, ⟨i, _, _, rfl⟩]
  have hQC : Disjoint Q C := disjoint_left.2 fun q hq hqC => by
    obtain ⟨i, e, he, rfl⟩ := hQ hq
    exact hγ i e he 1 (by rwa [Path.target])
  refine ⟨Q, finite_iUnion fun i => (finite_singleton _).insert _, hQC,
    disjoint_union_left.2 ⟨?_, disjoint_union_right.2 ⟨?_, hQC.mono_right hC⟩⟩, F, G,
    range_eq_of_iUnion_eq (fun i => (F.isCut i).isClosed) F.isConnected F.disjoint (hcomp ht).1
      (hcomp ht).2 ht.disjoint hF, congrArg range (funext hG), isWitness_of_crossing
      (fun i e he => ⟨x i e he, hx i e he, y i e he, ?_, γ i e he, fun s hs =>
        hγ i e he s (hC (hG' ▸ hs)), hγi i e he, hγl i e he⟩) fun p hp => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨m, rfl⟩ (hm | hm)
    exacts [ht.w_notMem m hm, hc.w_notMem m hm]
  · exact disjoint_left.2 fun q hq hqt => by
      obtain ⟨i, e, he, rfl⟩ := hQ hq
      exact hy i e he (hF ▸ hqt)
  · obtain rfl | rfl := he
    exacts [mem_iUnion.2 ⟨i, .inl rfl⟩, mem_iUnion.2 ⟨i, .inr rfl⟩]
  · have ho : IsOpen G.unionᶜ := G.isClosed_union.isOpen_compl
    rw [hG'] at hp ho ⊢
    obtain ⟨q, hq, hqp⟩ := hc.exists_mem p hp
    exact ⟨q, hq, (((ho.connectedComponentIn (x := p)).isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hp)).joinedIn q hqp p
      (mem_connectedComponentIn hp)).mono (connectedComponentIn_subset _ _)⟩

end FurtherProofs.FloerNaturality
