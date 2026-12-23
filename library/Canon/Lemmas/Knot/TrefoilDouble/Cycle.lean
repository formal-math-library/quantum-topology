/-
A Lee cycle of the code of the double of the trefoil
-/
import Canon.Lemmas.Knot.TrefoilDouble.CycleData
import Canon.Lemmas.Lee.SparseCertificate

/-!
# A lower bound on Rasmussen's number of the code of the double of the trefoil

* `Knot.TrefoilDouble.two_le_rasmussenS`.
-/

namespace Knot.TrefoilDouble

open Diagram KhovanovB

/-- The cycle is closed at part 0 of the states next to it. -/
theorem cycle_closedAt0 : ∀ T ∈ cycleTargets0,
    ClosedAt code.numCrossings ((cycleTable, cycleTerms) :: cycleRest) T := by
  suffices h : ∀ T ∈ cycleTargets0,
      SparseClosedAt code.numCrossings ((cycleTable, cycleTerms) :: cycleRest) T from
    fun T hT => (h T hT).closedAt
  decide +kernel

/-- The cycle is closed at part 1 of the states next to it. -/
theorem cycle_closedAt1 : ∀ T ∈ cycleTargets1,
    ClosedAt code.numCrossings ((cycleTable, cycleTerms) :: cycleRest) T := by
  suffices h : ∀ T ∈ cycleTargets1,
      SparseClosedAt code.numCrossings ((cycleTable, cycleTerms) :: cycleRest) T from
    fun T hT => (h T hT).closedAt
  decide +kernel

/-- The cycle is closed at part 2 of the states next to it. -/
theorem cycle_closedAt2 : ∀ T ∈ cycleTargets2,
    ClosedAt code.numCrossings ((cycleTable, cycleTerms) :: cycleRest) T := by
  suffices h : ∀ T ∈ cycleTargets2,
      SparseClosedAt code.numCrossings ((cycleTable, cycleTerms) :: cycleRest) T from
    fun T hT => (h T hT).closedAt
  decide +kernel

/-- The cycle is closed at part 3 of the states next to it. -/
theorem cycle_closedAt3 : ∀ T ∈ cycleTargets3,
    ClosedAt code.numCrossings ((cycleTable, cycleTerms) :: cycleRest) T := by
  suffices h : ∀ T ∈ cycleTargets3,
      SparseClosedAt code.numCrossings ((cycleTable, cycleTerms) :: cycleRest) T from
    fun T hT => (h T hT).closedAt
  decide +kernel

/-- The cycle is closed at part 4 of the states next to it. -/
theorem cycle_closedAt4 : ∀ T ∈ cycleTargets4,
    ClosedAt code.numCrossings ((cycleTable, cycleTerms) :: cycleRest) T := by
  suffices h : ∀ T ∈ cycleTargets4,
      SparseClosedAt code.numCrossings ((cycleTable, cycleTerms) :: cycleRest) T from
    fun T hT => (h T hT).closedAt
  decide +kernel

/-- The cycle is closed at part 5 of the states next to it. -/
theorem cycle_closedAt5 : ∀ T ∈ cycleTargets5,
    ClosedAt code.numCrossings ((cycleTable, cycleTerms) :: cycleRest) T := by
  suffices h : ∀ T ∈ cycleTargets5,
      SparseClosedAt code.numCrossings ((cycleTable, cycleTerms) :: cycleRest) T from
    fun T hT => (h T hT).closedAt
  decide +kernel

/-- The shift of the `q`-grading is `-2`. -/
theorem cycle_shift_eq :
    (-2 : ℤ) = ((Finset.univ.filter fun c => code.sign direction c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c => code.sign direction c = -1).card : ℤ) := by
  decide +kernel

/-- Rasmussen's number of the code is at least two. -/
theorem two_le_rasmussenS :
    2 ≤ rasmussenS code direction := by
  have h := le_rasmussenS_of_certificate numbering (PD.isPlanar _) direction (depth := 25)
    (L₀ := 210)
    (M := 3) (T₀ := cycleTable) (ts := cycleTerms) (S := cycleRest)
    (targets := cycleTargets0 ++ cycleTargets1 ++ cycleTargets2 ++ cycleTargets3 ++ cycleTargets4 ++
      cycleTargets5) cycle_shift_eq
    (by decide +kernel) (by decide +kernel)
    (fun T hT => by
      simp only [List.mem_append] at hT
      rcases hT with ((((h | h) | h) | h) | h) | h
      · exact cycle_isValid0 T h
      · exact cycle_isValid1 T h
      · exact cycle_isValid2 T h
      · exact cycle_isValid3 T h
      · exact cycle_isValid4 T h
      · exact cycle_isValid5 T h)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun T hT => by
      simp only [List.mem_append] at hT
      rcases hT with ((((h | h) | h) | h) | h) | h
      · exact cycle_closedAt0 T h
      · exact cycle_closedAt1 T h
      · exact cycle_closedAt2 T h
      · exact cycle_closedAt3 T h
      · exact cycle_closedAt4 T h
      · exact cycle_closedAt5 T h)
  omega

end Knot.TrefoilDouble
