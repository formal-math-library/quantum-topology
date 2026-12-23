/-
Regular structures have differentials.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CappingExists
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.CappingPaths

/-!
# The differential of a regular structure

The rigid discs of a conormal torus with a regular structure can be counted, and equal discs have
equal signs.  So the structure has a differential.

## Main results

* `KnotContact.IsStandardRegular.exists_isFramedDifferential`
-/

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- **Regular structures have differentials.** -/
theorem IsStandardRegular.exists_isFramedDifferential (hJ : IsStandardRegular K J) :
    ∃ d, IsFramedDifferential K J d := by
  obtain ⟨p, hp⟩ := hJ.transverse.1.hasMorseChords.exists_hasMorseLinkChords
  obtain ⟨N, hN⟩ := exists_isSeifertNormal K
  obtain ⟨R, hR⟩ := hN.exists_isTorusFrame
  let S : LinkCoordinates K p := ⟨N, hN, R, hR, hp.notMem⟩
  let cap (c : ReebChord K) : FramedCapping J c :=
    (nonempty_framedCapping hJ.admissible.1 hp c).some
  let path (c : ReebChord K) : FramedPath K N c := (hR.nonempty_framedPath hN c).some
  obtain ⟨C⟩ := (isGeneric_torusData (S := S) (path := path) (cap := cap) hJ hp).nonempty_count
  exact ⟨conormalValue (torusCount C), hJ, N, hN, cap, path,
    isSumOverClasses_conormalValue (torusCount C) fun _ _ hD hDE _ hσ => hσ.of_isSame hJ hD hDE⟩

end KnotContact

end
