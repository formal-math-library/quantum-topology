/-
Models of all moves, from one of a third move.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.BigonModels
import Canon.Lemmas.FloerLinks.Reidemeister.KinkModels
import Canon.Lemmas.FloerLinks.Reidemeister.RightCurlOne

/-!
# Models of all moves

With one or more pigments the standard curls and bigons are models of first and second moves of
every type, so one model of a positive third move is all that more is needed.

* `FloerLinks.MovePlacement.hasMoveModels_of_triangle`: models of every type.
-/

open GlFoam FoamCat

namespace FloerLinks.MovePlacement

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **There are models of moves of every type**, given one of a positive third move. -/
theorem hasMoveModels_of_triangle {N : ℕ} (hN : 0 < N)
    (h : ∃ S S' c r, IsMoveModel N S S' c r ∧ IsMoveShape S (roundDisc c r) 0 3 3 ∧
      HasTriangleType S (roundDisc c r) 0 true true true) :
    HasMoveModels N :=
  ⟨fun pos first => exists_kinkModel_of_localMaps
      (fun p => (StandardCurl.hasLocalMaps_curl hN p).1)
      (fun p => (RightCurl.hasLocalMaps_of_pos hN p).1) pos first,
    fun parallel pos => exists_standardBigonModel hN parallel pos, h⟩

end FloerLinks.MovePlacement
