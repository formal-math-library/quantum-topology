import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.PathData
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.TableData
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.TaggedFacets

/-!
# From the reduced complex to ideal tetrahedra

The reduced complex less its cone vertex is a space of glued tetrahedra, which checked flips turn
into `43` tetrahedra with all corners ideal.
-/

namespace FurtherProofs.HaydenSundberg.RingDrilling

open Canon.GluedTetrahedra NamedTetra VolumeConjecture.Expansion

/-- The table fits the reduced complex. -/
theorem checkFacets_reduced :
    checkFacets 320 0 reducedFacets vertexLists reducedTable = true :=
  checkFacets_of_tagged (by decide +kernel)

/-- The flips are allowed. -/
theorem checkFlips_reduced :
    checkFlips reducedTable flippedTable tableFlips idealPlaces = true := by
  decide +kernel

/-- The moves of the corners are allowed. -/
theorem checkMoves_flipped : checkMoves cornerMoves flippedTable idealTable = true :=
  TableKernel.checkMoves_of_check (by decide +kernel)

/-- The reduced complex less its cone vertex is glued from the ideal tetrahedra. -/
theorem nonempty_homeomorph_idealTable :
    Nonempty (Space reducedTable ≃ₜ Space idealTable) := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_checkFlips checkFlips_reduced
  obtain ⟨f⟩ := nonempty_homeomorph_of_checkMoves checkMoves_flipped
  exact ⟨e.trans f⟩

end FurtherProofs.HaydenSundberg.RingDrilling
