/-
The maps of a first move at a standard curl in every surrounding.
-/
import Canon.Lemmas.FloerLinks.MoveStep.LocalMaps
import Canon.Lemmas.FloerLinks.Reidemeister.OnePigmentCurl
import Canon.Lemmas.FoamCategories.Reidemeister.StandardCurlMap

/-!
# Maps of a first move at a standard curl, whatever lies outside

The pieces of a standard curl give the map of a first move wherever the curl replaces a standard
strand, in both directions, for any positive number of pigments.

* `FoamCat.StandardCurl.hasLocalMaps_curl`: the maps.
-/

open GlFoam FloerLinks.MovePlacement

namespace FoamCat.StandardCurl

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **Maps of a first move at a standard curl**, whatever lies outside, in both directions. -/
theorem hasLocalMaps_curl {N : ℕ} (hN : 0 < N) (pos : Bool) :
    HasLocalMaps N strand (curl pos) disc ∧ HasLocalMaps N (curl pos) strand disc :=
  hasLocalMaps_of_isMoveMatrix (agreeOutside pos)
    (fun E E' m hA hs hs' => by
      rcases (show N = 1 ∨ 2 ≤ N by omega) with rfl | h
      exacts [exists_isHomotopyInverse_one hA hs hs', exists_isHomotopyInverse hA hs hs' h])
    (.inl ⟨isFirstMove pos, hasFirstEntries N pos⟩)

end FoamCat.StandardCurl
