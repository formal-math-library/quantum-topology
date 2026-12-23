/-
Integral foam homology is a lasagna algebra.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaNatural.Proofs.Natural
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Mirror.SideClause
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.LinkMaps

/-!
# The lasagna algebra of integral foam homology

In two or more colours and over a principal ideal domain, the integers among them, foam homology
of drawn links is a lasagna algebra: movies give the maps of cobordisms, and the product of
separated links gives split diagrams, injective on tensor products and bijective when one factor
is flat.

## Main results

* `KhovanovStudies.LasagnaIntegral.exists_isFoamKhRAlgebra`: **foam homology is a lasagna algebra.**
-/

open FoamCat FloerLinks FurtherProofs.LasagnaAlgebra

noncomputable section

namespace KhovanovStudies.LasagnaIntegral

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **In two or more colours foam homology over a principal ideal domain is a lasagna algebra.** -/
theorem exists_isFoamKhRAlgebra {N : ℕ} {k : Type} [CommRing k] [IsDomain k]
    [IsPrincipalIdealRing k] (hN : 2 ≤ N) :
    ∃ A : Lasagna.Theory.{0} k N, IsFoamKhRAlgebra A :=
  RingMachine.exists_isFoamKhRAlgebra_of_linkMaps (hasLinkMaps hN) (TwoColours.hasOneMovieMap hN)
    (Ball.hasMovieDegree N k) (LasagnaNatural.isMovieNatural_diagramMul hN) hN (sphereBlind hN _)
    (forgetsTurns hN _)

end KhovanovStudies.LasagnaIntegral

end
