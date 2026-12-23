/-
The differential of a conormal torus with the weights of discs by frames.
-/
import Canon.Lemmas.KnotContact.BoundaryOrder.Words
import Canon.Lemmas.KnotContact.FramedWeight
import Canon.Lemmas.KnotContact.StandardRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Problem

/-!
# The differential with weights by frames

* `KnotContact.IsFramedDifferential K J d`: `d` gives the differential of the conormal torus on the
  generators when the weights of discs are found by frames over them.
-/

open ComplementaryLemmas (lineWord)

noncomputable section

namespace KnotContact

/-- The values `d` on the chords are those of the differential of the conormal torus with the
weights of discs for some framed paths. -/
def IsFramedDifferential (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
    (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)) : Prop :=
  IsStandardRegular K J ∧ ∃ (N : ℝ → Space) (hN : IsSeifertNormal K N)
      (cap : ∀ c : ReebChord K, FramedCapping J c) (path : ∀ c : ReebChord K, FramedPath K N c),
    ∀ c : ReebChord K, IsSumOverClasses
      (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid) ConeDisc.IsSame
      (fun D σ m => D.HasFramedSign cap σ ∧ D.HasFramedWeight hN path m) lineWord (d c)

end KnotContact

end
