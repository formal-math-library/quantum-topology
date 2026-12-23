/-
Foams in standard position at their tetrahedral points.
-/
import Canon.Lemmas.FurtherNotions.FoamSeams.TetrahedralPoints
import Canon.Lemmas.FurtherProofs.ConicalBifolds.TetrahedralFoam

/-!
# Foams all of whose tetrahedral points are regular

The theorems on cobordism maps are about the foams all of whose tetrahedral points are regular.
These are the foams with three local models: a smooth surface, three half-planes along a seam, and
the cone on the edges of a regular tetrahedron.

## Main results

* `InstantonWeb.Foam.subset_regularTetrahedralPoints_iff`
-/

open Set FurtherNotions.FoamSeams

namespace InstantonWeb.Foam

/-- **Foams with regular tetrahedral points:** all tetrahedral points of a foam are regular if and
only if each point between its ends has a neighbourhood modelled, in smooth coordinates, on a plane,
on three half-planes meeting in a line, or on the cone on the edges of a regular tetrahedron. -/
theorem subset_regularTetrahedralPoints_iff {K₀ K₁ : Web} {F : Foam K₀ K₁} :
    F.tetrahedralPoints ⊆ F.regularTetrahedralPoints ↔ F.IsTetrahedral := by
  refine ⟨isTetrahedral_of_subset, fun h q ⟨hq, hq1, _, _, hv, hm⟩ => ?_⟩
  have hn := not_hasSeamModel_of_data hv hm
  obtain h1 | h1 | h1 := h q hq hq1
  exacts [(hn (.inl h1)).elim, (hn (.inr h1)).elim, ⟨hq, hq1, h1⟩]

end InstantonWeb.Foam
