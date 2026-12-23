import Canon.Lemmas.LowDimensionalTopology.Tower.ChainCoordinates
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Published2.OrderComplex
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Weights on chains of labels

The weights on chains of labels, `LowDimensionalTopology.Tower.IsChainWeight`, are the points of the standard
realisation of the order complex of the set of labels.

## Main result

* `Published3.Links.ChainWeight.bijOn_isChainWeight`
-/

namespace Published3.Links.ChainWeight

open Published2.OrderComplex (orderComplex)
open Geometry.SimplicialComplex LowDimensionalTopology.Tower

/-- **Weights on chains.** Let `l` label the points of a set `C` by elements of a partial order. The
points of the standard realisation of the order complex of the set of labels, extended by zero to
all elements, are exactly the weights on chains of labels of points of `C`. -/
theorem bijOn_isChainWeight {E L : Type*} [PartialOrder L] [DecidableEq L] (C : Set E) (l : E → L) :
    Set.BijOn (Finsupp.mapDomain ((↑) : l '' C → L))
      (orderComplex (l '' C)).toPreAbstractSimplicialComplex.realization.space
      {w : L →₀ ℝ | IsChainWeight C l w} := by
  have hi : Function.Injective ((↑) : l '' C → L) := Subtype.val_injective
  have key (v : l '' C →₀ ℝ) :
      v ∈ (orderComplex (l '' C)).toPreAbstractSimplicialComplex.realization.space ↔
        IsChainWeight C l (v.mapDomain Subtype.val) := by
    have hs : ((v.mapDomain Subtype.val).support : Set L) =
        Subtype.val '' (v.support : Set (l '' C)) := by
      rw [Finsupp.mapDomain_support_of_injective hi, Finset.coe_image]
    have h0 : (∀ s, 0 ≤ v.mapDomain Subtype.val s) ↔ ∀ s, 0 ≤ v s := by
      refine ⟨fun h s => Finsupp.mapDomain_apply hi v s ▸ h s, fun h s => ?_⟩
      by_cases hs : s ∈ Set.range ((↑) : l '' C → L)
      · obtain ⟨s, rfl⟩ := hs
        exact (Finsupp.mapDomain_apply hi v s).symm ▸ h s
      · rw [Finsupp.mapDomain_of_notMem_range v s hs]
    have h1 : (v.mapDomain Subtype.val).sum (fun _ a => a) = coordSum _ v := by
      rw [Finsupp.sum_mapDomain_index_inj hi]
      simp [coordSum, Finsupp.linearCombination_apply]
    rw [mem_space_onFinsupp_iff_support, IsChainWeight, h0, h1, hs]
    refine and_congr_right fun _ => and_congr_right fun h2 => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
    · rintro _ ⟨s, -, rfl⟩
      exact s.2
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
      exact h.2 hs ht (ne_of_apply_ne _ hst)
    · refine Finsupp.support_nonempty_iff.2 fun h => ?_
      rw [h, map_zero] at h2
      exact zero_ne_one h2
    · exact fun s hs t ht hst => h.2 ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ (hi.ne hst)
  refine ⟨fun v => (key v).1, (Finsupp.mapDomain_injective hi).injOn, fun w hw => ?_⟩
  have h := Finsupp.mapDomain_comapDomain Subtype.val hi w (Subtype.range_coe.symm ▸ hw.2.2.1)
  exact ⟨_, (key _).2 (h.symm ▸ hw), h⟩

end Published3.Links.ChainWeight
