import Canon.Other.Proofs.Lemmas.Skein.Positivity.PairingTensor
import Canon.Published2.Matching.Crossings

/-!
# The crossings of a pairing

The proofs count the crossings of the chords of a pairing of points of a line by adding ones. This
is the official number of crossings of a matching.
-/

namespace Published2.Links.TemperleyLieb

open Canon

/-- For every map from the points of a finite line to its points, the number of crossings in the
proofs is the official one. -/
theorem pairingCrossings_eq {l : ℕ} (f : Fin l → Fin l) :
    PlanarMatching.pairingCrossings f = Published2.Matching.crossings f := by
  rw [PlanarMatching.pairingCrossings, Published2.Matching.crossings, Finset.card_filter,
    Fintype.sum_prod_type]
  rfl

end Published2.Links.TemperleyLieb
