import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Homology
import Canon.Lemmas.Surface.MeyerFormSignature

/-!
# Real vectors of integral classes

An integral class of a surface has a real vector, and the intersection form of two classes is the
symplectic form of their vectors.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.realVec`: the vector.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.cast_omega`: the form of two classes.
-/

open FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  Matrix

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

variable {g : ℕ}

/-- The real vector of an integral class. -/
def realVec (v : Vec g) : Fin g ⊕ Fin g → ℝ := fun i => v i

/-- The form on integral classes is the symplectic form of their real vectors. -/
theorem cast_omega (u v : Vec g) :
    (omega u v : ℝ) = meyerSymplecticForm (Fin g) (realVec u) (realVec v) := by
  rw [omega_apply, meyerSymplecticForm, Matrix.toBilin'_apply']
  simp [realVec, Matrix.J, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
    ite_mul]
  ring

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
