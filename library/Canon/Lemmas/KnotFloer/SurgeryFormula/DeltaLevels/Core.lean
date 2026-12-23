/-
The plus complex of a graded diagram as a plus complex.
-/
import Canon.HeegaardFloer.RelativeGrading

/-!
# The residues of the degrees without indeterminacy

* `KnotFloer.SurgeryFormula.homologyPiece_levelResidue_zero`: without indeterminacy the residues of
  the degrees are the degrees.
-/

noncomputable section

open Finsupp HeegaardFloer
open scoped Polynomial

namespace KnotFloer.SurgeryFormula

variable {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2} {M : G → ℤ}

omit [Finite G] in
/-- Without indeterminacy the residues of the degrees are the degrees. -/
theorem homologyPiece_levelResidue_zero (L : Set ℤ) (k : ℤ) :
    homologyPiece (lowerLevel (ZMod 2) G L) (levelDifferential c L) (levelResidue 0 M)
        (k % ((0 : ℕ) : ℤ)) =
      homologyPiece (lowerLevel (ZMod 2) G L) (levelDifferential c L) (levelDegree M) k := by
  rw [Nat.cast_zero, Int.emod_zero]
  congr 1
  funext p
  simp [levelResidue]

end KnotFloer.SurgeryFormula
