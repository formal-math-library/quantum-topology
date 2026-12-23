/-
The real vector of an integral class.
-/
import Canon.Casson.Morita.Proofs.Core.Signature
import Canon.Lemmas.FloerTheory.AbsoluteGrading.MeyerMaslov

/-!
# Real vectors of integral classes

An integral class of a surface has a real vector, and the intersection form of two classes is the
symplectic form of their vectors.

## Main definitions

* `FloerTheory.AbsoluteGrading.realVec`: the vector.

## Main results

* `FloerTheory.AbsoluteGrading.cast_omega`: the form of two classes.
-/

open FiniteTypeFoundations.MoritaCore Matrix

noncomputable section

namespace FloerTheory.AbsoluteGrading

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

end FloerTheory.AbsoluteGrading
