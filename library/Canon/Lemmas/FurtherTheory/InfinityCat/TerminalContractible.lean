import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.ContractibleKan
import Canon.Lemmas.SSet.HomSpaceKanComplex

/-!
# Terminal and initial objects and weakly contractible mapping spaces

The mapping spaces of a quasicategory are Kan complexes, so their maps to the point are trivial
fibrations exactly when they are weak equivalences.

## Main results

* `FurtherTheory.isHomTerminal_iff_isWeakEquivalence`
* `FurtherTheory.isHomInitial_iff_isWeakEquivalence`
-/

universe u

open CategoryTheory CartesianMonoidalCategory Simplicial

namespace FurtherTheory

/-- A vertex of a quasicategory is terminal exactly when all mapping spaces to it are weakly
contractible. -/
theorem isHomTerminal_iff_isWeakEquivalence {Q : SSet.{u}} [SSet.Quasicategory Q] (v : Q _⦋0⦌) :
    SSet.IsHomTerminal Q v ↔
      ∀ w : Q _⦋0⦌, SSet.IsWeakEquivalence (toUnit (SSet.homSpace Q w v)) := by
  refine forall_congr' fun w => ⟨SSet.isWeakEquivalence_of_trivialFibrations, fun h => ?_⟩
  have := SSet.kanComplex_homSpace_of_quasicategory w v
  exact SSet.trivialFibrations_toUnit_of_isWeakEquivalence h

/-- A vertex of a quasicategory is initial exactly when all mapping spaces out of it are weakly
contractible. -/
theorem isHomInitial_iff_isWeakEquivalence {Q : SSet.{u}} [SSet.Quasicategory Q] (v : Q _⦋0⦌) :
    SSet.IsHomInitial Q v ↔
      ∀ w : Q _⦋0⦌, SSet.IsWeakEquivalence (toUnit (SSet.homSpace Q v w)) := by
  refine forall_congr' fun w => ⟨SSet.isWeakEquivalence_of_trivialFibrations, fun h => ?_⟩
  have := SSet.kanComplex_homSpace_of_quasicategory v w
  exact SSet.trivialFibrations_toUnit_of_isWeakEquivalence h

end FurtherTheory
