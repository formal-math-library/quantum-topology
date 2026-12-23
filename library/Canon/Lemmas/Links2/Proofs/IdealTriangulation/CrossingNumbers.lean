/-
The numbers of crossings of a tangle with the edges of an ideal triangulation.
-/
import Canon.Export.Skein.LeadingTerm
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Punctured
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Basic

/-!
# Crossing numbers with the edges of an ideal triangulation

The proofs count the points in which the projection of a tangle over a marked surface meets an open
edge of an ideal triangulation.  For the triangulation of the punctured surface with the same edges
these are the official crossing numbers of the projection.

## Main results

* `Published2.Links.IdealTriangulation.crossingCount_eq`: the crossing numbers agree.
-/

open Set

namespace Published2.Links.IdealTriangulation

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

/-- **Crossing numbers with an edge.**  For every tangle and every edge the number of the proofs is
the official crossing number of the projection of the tangle with the edge. -/
theorem crossingCount_eq (α : Canon.Skein.Tangle M.punctured) (i : Fin T.numEdges) :
    (T.crossingCount α i : ℤ) =
      Export.edgeCrossingNumbers (toOfficial T) (Prod.fst '' α.image) i := by
  rw [Canon.IdealTriangulation.crossingCount, Export.edgeCrossingNumbers,
    ← image_edgeSet_toOfficial, ← image_image (g := Subtype.val) (f := Prod.fst),
    ← image_inter Subtype.val_injective, ncard_image_of_injective _ Subtype.val_injective]

end Published2.Links.IdealTriangulation
