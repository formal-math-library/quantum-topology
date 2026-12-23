import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.FloerShift
import Canon.SymplecticKhovanov.Invariant.Data

/-!
# Shifts of the gradings of data

An integer may be added to the grading of the nested matching Lagrangian of data for the symplectic
Khovanov cohomology, and with it to the continued grading.

## Main definitions

* `KhovanovStudies.SymplecticKhovanov.shiftData D m`.
-/

open EmbeddedKahler SymplecticKhovanov Braid
open HeegaardFloer (CoherentOrientation)

noncomputable section

namespace KhovanovStudies.SymplecticKhovanov

variable {n : ℕ} {β : BraidGroup n}

/-- The data of a braid with the integer `m` added to the gradings. -/
def shiftData (D : InvariantData n β) (m : ℤ) : InvariantData n β where
  points := D.points
  strictMono := D.strictMono
  sum_eq_zero := D.sum_eq_zero
  lagrangian := D.lagrangian
  isNestedMatchingLagrangian := D.isNestedMatchingLagrangian
  grading := fun y => D.grading y + m
  isGrading := isGrading_add_intCast D.isGrading m
  loop := D.loop
  isBraidLoop := D.isBraidLoop
  radius := D.radius
  rescaling := D.rescaling
  transport := D.transport
  isRescaledTransport := D.isRescaledTransport
  norm_sq_le_radius := D.norm_sq_le_radius
  transportedGrading := fun y s => D.transportedGrading y s + m
  continuousOn_transportedGrading := D.continuousOn_transportedGrading.add continuousOn_const
  transportedGrading_zero := fun y hy => by rw [D.transportedGrading_zero y hy]
  hasSquaredPhase := fun y hy s hs => by
    rw [exp_two_pi_add_intCast]; exact D.hasSquaredPhase y hy s hs
  imageGrading := fun y => D.imageGrading y + m
  imageGrading_eq := fun y hy => by rw [D.imageGrading_eq y hy]
  floer := shiftFloer D.floer m

/-- The orientations of the shifted data of a braid. -/
def shiftDataOrientations (D : InvariantData n β) (m : ℤ)
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) :
    CoherentOrientation {(shiftData D m).floer.J}
      (shiftData D m).floer.firstSet (shiftData D m).floer.secondSet :=
  o

end KhovanovStudies.SymplecticKhovanov
