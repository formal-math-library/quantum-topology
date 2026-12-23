import Canon.Lemmas.Hyperbolic.SpaceStructure
import Canon.Published3.Hyperbolic.SpaceStructure

/-!
# The hyperbolic structures of hyperbolic space and of its open subsets

The structure for which the identity, or the inclusion of an open subset, is a chart is the
structure whose charts agree near each point with an isometry.

## Main results

* `Published3.Links.SpaceStructure.selfStructure_eq`
* `Published3.Links.SpaceStructure.openStructure_eq`
-/

open Hyperbolic

namespace Published3.Links.SpaceStructure

/-- The two structures of hyperbolic space are equal. -/
theorem selfStructure_eq (d : ℕ) :
    Space.selfStructure d = Published3.Hyperbolic.spaceStructure d :=
  ManifoldStructure.eq_of_atlas_subset_atlas fun _ hφ =>
    (GX.Structure.mem_atlas_ofLocalHomeomorph_iff (Homeomorph.refl _).isLocalHomeomorph).1 hφ

/-- The two structures of an open subset of hyperbolic space are equal. -/
theorem openStructure_eq {d : ℕ} {U : Set (Space d)} (hU : IsOpen U) :
    Space.openStructure hU = Published3.Hyperbolic.openStructure ⟨U, hU⟩ :=
  ManifoldStructure.eq_of_atlas_subset_atlas fun _ hφ =>
    (GX.Structure.mem_atlas_ofLocalHomeomorph_iff
      hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph).1 hφ

end Published3.Links.SpaceStructure
