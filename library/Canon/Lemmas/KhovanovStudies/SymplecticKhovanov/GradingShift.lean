/-
Adding an integer to both gradings changes neither the data nor the cohomology.
-/
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.DataShift
import Canon.SymplecticKhovanov.Invariant

/-!
# Shifts of the gradings

Data for the symplectic Khovanov cohomology with an integer added to the gradings have the same
cohomology, mod two and with signs.

## Main results

* `KhovanovStudies.SymplecticKhovanov.cohomology_shiftData`
* `KhovanovStudies.SymplecticKhovanov.cohomologyOver_shiftData`
-/

open EmbeddedKahler SymplecticKhovanov Braid
open HeegaardFloer (CoherentOrientation)

namespace KhovanovStudies.SymplecticKhovanov

variable {n : ℕ} {β : BraidGroup n}

/-- The data with shifted gradings have the same symplectic Khovanov cohomology. -/
theorem cohomology_shiftData (D : InvariantData n β) (m k : ℤ) :
    Nonempty ((shiftData D m).cohomology k ≃ₗ[ZMod 2] D.cohomology k) :=
  cohomology_shiftFloer D.floer m (floerDegree β k)

/-- They have the same cohomology with signs. -/
theorem cohomologyOver_shiftData (D : InvariantData n β) (m k : ℤ) (R : Type) [CommRing R]
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) :
    Nonempty ((shiftData D m).cohomologyOver R (shiftDataOrientations D m o) k ≃ₗ[R]
      D.cohomologyOver R o k) :=
  cohomologyOver_shiftFloer D.floer m (floerDegree β k) R o

/-- The degree of Floer cohomology moves with the degree, one step for one step. -/
theorem floerDegree_add (β : BraidGroup n) (k l : ℤ) :
    floerDegree β (k + l) = floerDegree β k + l := by
  unfold floerDegree; ring

end KhovanovStudies.SymplecticKhovanov
