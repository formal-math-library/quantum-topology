/-
The point of the projective model on the ray of a Hermitian matrix.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.LightCone
import Canon.Published2.KleinModel

/-!
# The projective model in Hermitian coordinates

The proofs about canonical cells write a vector of Minkowski space as a Hermitian matrix of size
two, given by its two diagonal entries and one entry off the diagonal. The point of the projective
model on the ray of a vector is then `SpineCalculus.EpsteinPenner.klein`. Officially it is
`Published2.KleinModel.centralProjection`, the projection from the origin.

## Main results

* `Published2.Links.KleinModel.klein_eq`
-/

open Hyperbolic.SiteCells SpineCalculus.EpsteinPenner
open Published2.LorentzModel (hermitianMatrix)

namespace Published2.Links.KleinModel

/-- **The points of the projective model agree.** For every Hermitian matrix the three coordinates
of its point in the proofs are the last three coordinates of the official central projection of the
vector that corresponds to the matrix; the first one is the coordinate one of the hyperplane. -/
theorem klein_eq (x : Space) :
    klein x = Fin.tail (Published2.KleinModel.centralProjection
      (hermitianMatrix.symm ⟨toMatrix x, isHermitian_toMatrix x⟩)) := by
  ext i
  fin_cases i <;>
    simp [klein, height, kleinMap, Fin.tail, Published2.KleinModel.centralProjection,
      hermitianMatrix, toMatrix]
  all_goals ring

end Published2.Links.KleinModel
