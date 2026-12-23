/-
Lemmas only: sampled chains have covering paths.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.EvenOwnersPair
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.EvenOwnersProof
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.PairedForests

/-!
# Sampled chains have covering paths

A sampled chain is moved to one with even owners, its vertices off the curve are paired in a
refinement, and in a further refinement a forest of pushes gives the covering path.  The class of
the curve and the count of the first level are kept.

## Main results

* `FloerLinks.Lattice.sampledChainsCover`
-/

noncomputable section

namespace FloerLinks.Lattice

/-- **Sampled chains have covering paths.** -/
theorem sampledChainsCover : SampledChainsCover :=
  sampledChainsCover_of_pairings (pairingsExist evenOwnersExist evenOwnersPair) pairedForests

end FloerLinks.Lattice

end
