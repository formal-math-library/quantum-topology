import Canon.Bridge.Proofs.ChordDiagram.Circles
import Canon.Lemmas.ChordDiagram.FramedSpace
import Canon.Other.Proofs.FiniteType.CircleChordAlgebra

/-!
# Chord diagrams with `n` chords on the circle

The framed chord diagrams with `n` chords on the circle, modulo the four-term relations, are spelled
in words whose letters are numbered chords, or in Gauss codes. The two spaces are isomorphic,
diagram by diagram.
-/

noncomputable section

namespace Published3.Links.CircleChords

open Canon.FiniteType (CircleChordSpace FramedChordSpace Skeleton)
open ChordDiagram

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The spaces of chord diagrams with `n` chords on the circle. -/
def circleEquiv : CircleChordSpace R n ≃ₗ[R] FramedSpace R n :=
  (Space.degreeEquiv 1 n R).symm.trans (FramedSpace.equivDegree R n).symm

/-- **Chord diagrams on the circle.** The isomorphism sends the class of a chord diagram to the
class of the same diagram. -/
theorem circleChordSpace_agreement (D : Canon.FiniteType.ChordDiagram Skeleton.circle n) :
    circleEquiv R n (FramedChordSpace.ofDiagram R D) = FramedSpace.of R n (otherEquiv 1 n D) := by
  refine (FramedSpace.equivDegree R n).symm_apply_eq.2 (Subtype.ext ?_)
  exact (Space.ofFramed_ofDiagram 1 n R D).trans
    (FramedSpace.coe_equivDegree_of R n (otherEquiv 1 n D)).symm

end Published3.Links.CircleChords
