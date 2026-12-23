import Canon.Lemmas.LowDimensionalTopology.Tower.ModelPoint
import Canon.Lemmas.Links3.Proofs.Combinatorics.ChainWeight

/-!
# Weights on chains of subsets of a group

The proofs on towers of coverings use weights on chains in a family of subsets of a group.  They are
the points of the standard realisation of the order complex of the family.

## Main result

* `Published3.Links.LabelWeight.bijOn_isLabelWeight`
-/

open LowDimensionalTopology.Tower
open Published2.OrderComplex (orderComplex)

namespace Published3.Links.LabelWeight

variable {G : Type*} (L : Set (Set G))

/-- Weights on chains of labels, where every label is its own label. -/
theorem isLabelWeight_iff {w : Set G →₀ ℝ} : IsLabelWeight L w ↔ IsChainWeight L id w := by
  rw [IsChainWeight, Set.image_id]
  exact ⟨fun h => ⟨h.nonneg, h.sum_eq, h.support_subset, h.isChain⟩,
    fun h => ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩⟩

/-- **Weights on chains.** The points of the standard realisation of the order complex of a family
of subsets, extended by zero to all subsets, are exactly the weights on chains of the family. -/
theorem bijOn_isLabelWeight : Set.BijOn (Finsupp.mapDomain ((↑) : L → Set G))
    (orderComplex L).toPreAbstractSimplicialComplex.realization.space {w | IsLabelWeight L w} := by
  classical
  have h := ChainWeight.bijOn_isChainWeight L id
  rw [Set.image_id] at h
  simpa only [isLabelWeight_iff] using h

end Published3.Links.LabelWeight
