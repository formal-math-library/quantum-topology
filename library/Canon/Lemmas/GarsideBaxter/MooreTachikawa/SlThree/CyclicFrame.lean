/-
The frame of a vector under a 3 × 3 matrix.
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cyclic frames

The frame of `v` under a `3 × 3` matrix `ν` has the columns `v`, `ν v` and `ν² v`; the vector is
cyclic when its determinant is not zero.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.cyclicFrame ν v`: the frame.
-/

open Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The matrix with columns `v`, `ν v` and `ν² v`. -/
def cyclicFrame (ν : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  (Matrix.of ![v, ν *ᵥ v, ν *ᵥ (ν *ᵥ v)])ᵀ

/-- The frame commutes with homomorphisms. -/
theorem cyclicFrame_map (f : R →+* S) (ν : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) :
    (cyclicFrame ν v).map f = cyclicFrame (ν.map f) (f ∘ v) := by
  ext i j
  fin_cases j <;> simp [cyclicFrame, mulVec, dotProduct, -mulVec_mulVec]

/-- The frame after a change of basis. -/
theorem mul_cyclicFrame {P M ν : Matrix (Fin 3) (Fin 3) R} (h : ν * P = P * M) (v : Fin 3 → R) :
    P * cyclicFrame M v = cyclicFrame ν (P *ᵥ v) := by
  have h₁ : ∀ w, ν *ᵥ (P *ᵥ w) = P *ᵥ (M *ᵥ w) := fun w ↦ by rw [mulVec_mulVec, mulVec_mulVec, h]
  ext i j
  have hmul : (P * cyclicFrame M v) i j = (P *ᵥ fun r ↦ cyclicFrame M v r j) i := rfl
  rw [hmul]
  fin_cases j <;> simp [cyclicFrame, h₁, -mulVec_mulVec]

end GarsideBaxter.MooreTachikawa.SlThree
