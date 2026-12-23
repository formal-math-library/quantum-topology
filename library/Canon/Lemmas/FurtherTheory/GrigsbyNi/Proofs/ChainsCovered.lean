/-
Lemmas only: a copy of the development in Detection/Proofs/Lattice/ChainsCovered
over the quick check of stars.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.EvenOwnersPair
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Proofs.EvenOwners
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.PairedForests

/-!
# Sampled chains have covering paths

A sampled chain is moved to one with even owners, its vertices off the curve are paired in a
refinement, and in a further refinement a forest of pushes gives the covering path.  The class of
the curve and the count of the first level are kept.

## Main results

* `FurtherTheory.GrigsbyNi.sampledChainsCover`
-/

noncomputable section

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.Lattice

/-- **Sampled chains have covering paths.** -/
theorem sampledChainsCover : SampledChainsCover :=
  sampledChainsCover_of_pairings (pairingsExist evenOwnersExist evenOwnersPair) pairedForests

end FurtherTheory.GrigsbyNi

end
