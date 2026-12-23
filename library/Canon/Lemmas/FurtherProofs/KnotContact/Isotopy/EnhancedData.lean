/-
Enhanced data of a regular structure.
-/
import Canon.Lemmas.KnotContact.LinkArcs
import Canon.Lemmas.FurtherNotions.KnotContact.LinkChoices
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CoherentExists
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertNormal

/-!
# Enhanced data exist

A structure that is regular for a knot and a point is that of enhanced data: a Seifert normal field,
coordinates of the ends of the chords on the torus and coherent operators of the chords exist.

## Main results

* `KnotContact.IsRegularLinkStructure.exists_linkChoices`
-/

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- **A regular structure gives enhanced data.** -/
theorem IsRegularLinkStructure.exists_linkChoices (hJ : IsRegularLinkStructure K p J) :
    ∃ D : LinkChoices K, D.point = p ∧ D.acs = J := by
  obtain ⟨N, hN⟩ := exists_isSeifertNormal K
  obtain ⟨coord, hcoord⟩ := exists_isEndCoordinates hN p
  choose cap cocap h using fun c : LinkChord K p =>
    c.exists_areCoherent hJ.cylindrical hJ.nondegenerate.hasMorseLinkChords
  exact ⟨⟨p, J, hJ, N, coord, hcoord, cap, fun c => (h c).1, fun c => cocap c.1,
    fun c => (h c.1).2⟩, rfl, rfl⟩

end KnotContact
