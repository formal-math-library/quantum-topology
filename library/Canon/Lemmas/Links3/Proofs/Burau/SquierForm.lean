/-
Squier's form at a representation, as the proof that twisted Alexander polynomials detect knots has
it.
-/
import Canon.Lemmas.TwistedAlexander.Detection.SquierForm
import Canon.Published3.Burau.SquierForm

/-!
# Squier's form at a representation

The official form belongs to invertible elements of a ring.  For a representation `ρ` of the free
group by matrices of size `n` these are the matrices `ρ xᵢ`, and the entries of the form are the
blocks of the proof, which assembles them to one matrix.

## Main results

* `Published3.Links.squierBlock_eq`: the blocks.
* `Published3.Links.squierForm_eq`: the matrix.

This file contains lemmas and a helper definition only.
-/

open Matrix

namespace Published3.Links

variable {N : ℕ} {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The invertible matrix of a generator. -/
def generatorUnit (ρ : FreeGroup (Fin N) →* Matrix n n R) (i : Fin N) : (Matrix n n R)ˣ :=
  Units.map ρ (toUnits (FreeGroup.of i))

/-- The blocks of the form at a representation are the entries of **Squier's form** of the matrices
of the generators. -/
theorem squierBlock_eq (ρ : FreeGroup (Fin N) →* Matrix n n R) (i j : Fin N) :
    TwistedAlexanderB.Detection.squierBlock ρ i j = squierForm (generatorUnit ρ) i j :=
  rfl

/-- The form at a representation is **Squier's form** of the matrices of the generators, written as
one matrix. -/
theorem squierForm_eq (ρ : FreeGroup (Fin N) →* Matrix n n R) :
    TwistedAlexanderB.Detection.squierForm ρ =
      comp _ _ _ _ R (squierForm (generatorUnit ρ)) :=
  rfl

end Published3.Links
