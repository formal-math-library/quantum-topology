/-
The doubly pointed diagrams and the paths for which the minus complex is invariant.
-/
import Canon.Lemmas.FloerAnalysis.BP.RigidInvariance
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.MINUS.MoveChain
import Canon.Lemmas.FloerAnalysis.MINUS.RegularPath
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.SpannedMoves

/-!
# Valid diagrams and good paths

A doubly pointed diagram is valid when it is rigid for its further point and its circles span the
windings of the surface: then periodic domains avoiding both points vanish and any two generators
are joined by a class.  Both properties are kept by moves.  A path is good when it is a path of
structures for some analytic data and every non-constant disc between generators is regular.

## Main definitions

* `FloerAnalysis.DoublyPointed.IsValid`: rigid and spanned.
* `FloerAnalysis.DoublyPointed.IsGood`: paths of structures with all discs regular.

## Main results

* `FloerAnalysis.DoublyPointed.IsValid.of_isMove`: moves keep validity.
-/

open scoped ENNReal
open HeegaardFloer Set

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed

open _root_.FloerAnalysis _root_.FloerAnalysis.DoublyPointed
open FurtherProofs.RationalSurgery

/-- The diagram is rigid for the further point and its circles span. -/
structure IsValid (P : DoublyPointed) : Prop where
  /-- Periodic domains filter and are determined by their values at the further point. -/
  isRigid : BP.IsRigid P.D {P.z}
  /-- The circles span the windings of the surface. -/
  isSpanned : P.D.IsSpanned

/-- A path of structures for the data all whose non-constant discs between generators are
regular in the Sobolev exponent three. -/
def IsGood (P : DoublyPointed) (A : AnalyticData P.D) (J : P.Path) : Prop :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  A.IsPath J ∧ P.D.IsMinusRegular 3 J

/-- A valid diagram has its further point off the circles. -/
theorem IsValid.mem_offCurves {P : DoublyPointed} (h : P.IsValid) :
    P.z ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) :=
  PointedDiagram.VanishesOnPeriodic.mem_offCurves h.isRigid.vanishes (Finset.mem_singleton_self _)

/-- Moves keep validity. -/
theorem IsValid.of_isMove {P Q : DoublyPointed} (hP : P.IsValid) (h : IsMove P Q) : Q.IsValid :=
  ⟨hP.isRigid.of_isMove (by rw [Finset.coe_singleton, Finset.coe_singleton]; exact h),
    PointedDiagram.IsMove.isSpanned h hP.isSpanned⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed
