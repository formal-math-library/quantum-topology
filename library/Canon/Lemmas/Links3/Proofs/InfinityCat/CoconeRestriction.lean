import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Other.Proofs.Lemmas.HigherCategory.CoconeReindex
import Canon.Published3.InfinityCategory.CoconeSlice

/-!
# Restriction of cocones

The spaces of cocones under a diagram are the same in the two descriptions, and so are the
restrictions of cocones along a map of the indexing simplicial sets.
-/

universe u

open CategoryTheory SSet

namespace Published3.Links.CoconeRestriction

variable {K L C : SSet.{u}}

/-- **Restriction of cocones is the same in the two descriptions.** -/
theorem restrict_comp_isoCoconeSpace (i : L ⟶ K) (p : K ⟶ C) :
    CoconeSlice.restrict i p ≫ (InfinityCat.altSlice.isoCoconeSpace (i ≫ p)).hom =
      (InfinityCat.altSlice.isoCoconeSpace p).hom ≫ coconeSpace_o.reindex i p :=
  rfl

end Published3.Links.CoconeRestriction
