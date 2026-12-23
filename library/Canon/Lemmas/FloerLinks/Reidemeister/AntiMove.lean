/-
The map of an antiparallel second Reidemeister move in a standard position.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.OnePigmentAnti
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveLayers

/-!
# The map of an antiparallel second move in a standard position

The pieces of a standard antiparallel bigon give maps of a second move, in both directions, in
every pair of diagrams that agree outside the disc and are the straight strands and the bigon
inside.

* `FloerLinks.StandardAntiBigon.hasLocalMaps`: the maps, in both directions.
-/

open GlFoam.Witness

namespace FloerLinks.StandardAntiBigon

open FoamCat.StandardBigon (disc)

/-- **Antiparallel second moves in a standard position have maps in both directions**, whatever
lies outside the disc. -/
theorem hasLocalMaps {N : ℕ} (hN : 0 < N) (l : Bool) :
    MovePlacement.HasLocalMaps N (strands l) (bigon l false) disc ∧
      MovePlacement.HasLocalMaps N (bigon l false) (strands l) disc :=
  MovePlacement.hasLocalMaps_of_isMoveMatrix (agreeOutside l false)
    (fun _ _ _ hA hs hs' => by
      rcases (show N = 1 ∨ 2 ≤ N by omega) with rfl | h
      exacts [exists_isHomotopyInverse_one hA hs hs', exists_isHomotopyInverse h hA hs hs'])
    (.inr (.inr (.inl ⟨isSecondMove l, hasSecondEntries N l⟩)))

end FloerLinks.StandardAntiBigon
