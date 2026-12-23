/-
The maps of link cobordisms in two or more colours do not see the point at infinity.
-/
import Canon.FoamCategories.Ball.Proofs.MovieMaps
import Canon.Lemmas.FloerLinks.Ball.FullTurn
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.PoleLoops
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.FloerLinks.MovieDegree.Movie
import Canon.Lemmas.FloerLinks.Picture.Existence

/-!
# What the link theory of foam homology needs

A link homology of the sphere is made from maps of link cobordisms in space whose functors on
isotopies do not see the point at infinity and forget full turns.  In two or more colours foam
homology has such maps.

## Main results

* `FurtherProofs.LasagnaAlgebra.hasLinkMaps`: each link cobordism has one map.
* `FurtherProofs.LasagnaAlgebra.sphereBlind`: the point at infinity is not seen.
* `FurtherProofs.LasagnaAlgebra.forgetsTurns`: full turns are forgotten.
-/

noncomputable section

open FloerLinks FoamCat

namespace FurtherProofs.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]

/-- **In two or more colours each link cobordism has one map**, as every movie has one. -/
theorem hasLinkMaps (hN : 2 ≤ N) : Ball.HasLinkMaps N k :=
  Ball.hasLinkMaps (fun _ L => Picture.nonempty_linkPicture L) (TwoColours.hasOneMovieMap hN)
    (Ball.hasMovieDegree N k)

/-- **The maps do not see the point at infinity**, as they forget loops of turned arcs. -/
theorem sphereBlind (hN : 2 ≤ N) (hl : Ball.HasLinkMaps N k) (n : ℕ) :
    Lasagna.SphereBlind (Ball.linkFunctor hl n) :=
  SphereLoops.sphereBlind_of_turnedArcs (TwoColours.hasTurnedArcs hN hl n)

/-- **The maps forget full turns.** -/
theorem forgetsTurns (hN : 2 ≤ N) (hl : Ball.HasLinkMaps N k) (n : ℕ) :
    Lasagna.ForgetsTurns (Ball.linkFunctor hl n) :=
  Ball.forgetsTurns_linkFunctor (TwoColours.hasOneMovieMap hN) hl n

end FurtherProofs.LasagnaAlgebra

end
