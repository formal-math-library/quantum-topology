/-
Regions whose edges lie in a set.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Finger

/-!
# Regions inside a set

If the edges of a region lie in a set with connected complement, then the region lies in this set or
holds its complement.

## Main results

* `FurtherProofs.BorderedSlides.mem_of_mem_closure_regionSet`: the frontier of a region is in its
  edges.
* `FurtherProofs.BorderedSlides.regionSet_subset_of_edges`: a region with its edges in a set.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.CurveSystem.CurveFrame

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Canon.ManifoldOrientation (𝓡 2) S} {m k : ℕ}
  {H : CurveSystem S m k} (F : H.CurveFrame o) {R : H.Region} {K : Set S}

/-- The edges of a region with their ends lie in a set. -/
def EdgesIn (R : H.Region) (K : Set S) : Prop :=
  ∀ d, dartRegion F.isTransverse d = R →
    (d.1 : S) ∈ K ∧ ∀ a i u v, F.OnEdge a i u v d → F.core a i u ∈ K

variable {F}

/-- **The frontier of a region** lies in its edges. -/
theorem mem_of_mem_closure_regionSet (h : EdgesIn F R K) (hne : ∀ a i, (F.times a i).Nonempty)
    {y : S} (hy : y ∈ closure (H.regionSet R)) (hyR : y ∉ H.regionSet R) : y ∈ K := by
  have hyc : y ∉ H.complement := fun hc => hyR (F.mem_regionSet_of_mem_closure hc hy)
  by_cases hyx : y ∈ H.crossings
  · set c := dartChart F.isTransverse (⟨y, hyx⟩ : H.crossings)
    obtain ⟨z, hz, hzR⟩ :=
      mem_closure_iff.1 hy c.chart.source c.chart.open_source c.mem_source
    have hzc := regionSet_subset_complement R hzR
    obtain ⟨q, hq⟩ := exists_mem_openQuadrant
      (fun h => ((mem_complement_iff false).1 hzc).1 ((c.beta_iff z hz).2 h))
      (fun h => ((mem_complement_iff true).1 hzc).1 ((c.alpha_iff z hz).2 h))
    exact (h (⟨y, hyx⟩, q) (eq_of_mem_regionSet
      (mem_regionSet_dartRegion F.isTransverse (⟨y, hyx⟩, q) hz hq) hzR)).1
  · obtain ⟨a, ha⟩ := exists_circleUnion_of_notMem_complement hyc
    obtain ⟨i, u, rfl⟩ := F.exists_core_eq ha
    have hu : u ∉ F.times a i := hyx
    obtain ⟨v, hv⟩ := F.exists_sideMem_of_mem_closure hu hy
    obtain ⟨d, hd⟩ := F.exists_onEdge hu (hne a i) v
    exact (h d (F.sideMem_unique hd.dartRegion hv)).2 a i u v hd

/-- **A region with its edges in a set** lies in this set, if the complement of the set is
connected and not all in the region. -/
theorem regionSet_subset_of_edges (h : EdgesIn F R K) (hne : ∀ a i, (F.times a i).Nonempty)
    (hc : IsPreconnected Kᶜ) {p : S} (hpK : p ∉ K) (hpR : p ∉ H.regionSet R) :
    H.regionSet R ⊆ K := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  intro z hz
  by_contra hzK
  have hopen : IsOpen (H.regionSet R) := by
    rw [regionSet_eq_connectedComponentIn hz]
    exact F.isOpen_complement.connectedComponentIn
  have hsub : Kᶜ ⊆ H.regionSet R := hc.subset_left_of_subset_union hopen
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
    (fun y hy => or_iff_not_imp_left.2 fun hyR hyc =>
      hy (mem_of_mem_closure_regionSet h hne hyc hyR)) ⟨z, hzK, hz⟩
  exact hpR (hsub hpK)

end FurtherProofs.BorderedSlides

end
