/-
Foam homology is a lasagna algebra.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.SideClause
import Canon.Lemmas.KhovanovStudies.LasagnaNatural.Proofs.Natural
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.LinkMaps

/-!
# The lasagna algebra of foam homology

In two or more colours and over a field, foam homology of drawn links is a lasagna algebra: movies
give the maps of cobordisms, and the product of separated links gives split diagrams.

## Main results

* `KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra`: **foam homology is a lasagna algebra.**
-/

open FoamCat FloerLinks FurtherProofs.LasagnaAlgebra

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **In two or more colours foam homology over a field is a lasagna algebra.** -/
theorem exists_isFoamKhRAlgebra {N : ℕ} {k : Type} [Field k] (hN : 2 ≤ N) :
    ∃ A : Lasagna.Theory.{0} k N, IsFoamKhRAlgebra A :=
  exists_isFoamKhRAlgebra_of_linkMaps (hasLinkMaps hN) (TwoColours.hasOneMovieMap hN)
    (Ball.hasMovieDegree N k) (LasagnaNatural.isMovieNatural_diagramMul hN) hN (sphereBlind hN _)
    (forgetsTurns hN _)

end KhovanovStudies.LasagnaAlgebra

end
