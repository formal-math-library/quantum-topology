/-
Two versions of the restriction of homotopy coherent natural transformations.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Reindex
import Canon.Published3.HigherCat.CoherentRestriction

/-!
# Restriction of homotopy coherent natural transformations

The construction of framed field theories restricts homotopy coherent natural transformations along
functors of the indexing categories with `BraidedDualizability.FFTEngine.reindex`.  It is the
restriction `Published3.restrictCoherentNat` of the library.

## Main results

* `Published3.Links.CoherentReindexing.reindexFamily_eq`: the two restrictions of a family agree.
* `Published3.Links.CoherentReindexing.reindex_eq`: the two maps of simplicial sets agree.
-/

universe u

open CategoryTheory HigherCat BraidedDualizability

namespace Published3.Links.CoherentReindexing

variable {C D : Type} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

/-- The restriction of a family of maps along a functor that the proofs use is the one of the
library. -/
theorem reindexFamily_eq {F G : D ⥤ SSet.{u}} {K : SSet.{u}} (φ : CoherentFamily F G K) :
    FFTEngine.reindexFamily P φ = restrictCoherentFamily P φ :=
  rfl

/-- The restriction of homotopy coherent natural transformations along a functor that the proofs use
is the one of the library, as a map of simplicial sets. -/
theorem reindex_eq (F G : D ⥤ SSet.{u}) :
    FFTEngine.reindex P F G = restrictCoherentNat P F G :=
  rfl

end Published3.Links.CoherentReindexing
