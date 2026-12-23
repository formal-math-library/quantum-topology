import Canon.Other.Proofs.Lemmas.Category.Frobenius.OfAlgebra
import Canon.Other.Proofs.Lemmas.Category.Frobenius.Pairing
import Canon.RingTheory.Frobenius.OrientationReversal
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# The pairing of a Frobenius algebra: two versions that agree

The map `a ↦ ε (a ·)` of a Frobenius object in the category of modules into its dual, on which a
proof in the library rests (`Canon.FrobeniusAlgebra.pairing`), is the official one
(`LinearMap.orientationReversal`) for the counit `ε` and the underlying algebra.

## Main results

In the namespace `Published3.Links.FrobeniusPairing`:

* `pairing_eq_orientationReversal`: the two maps agree for every Frobenius object in the category
  of modules.
* `pairing_ofTriple`: they agree for every algebra with a counit and a copairing.
-/

universe u

open CategoryTheory
open scoped MonObj ComonObj

namespace Published3.Links.FrobeniusPairing

variable {k : Type u} [CommRing k]

section Object

open ModuleCat.MonModuleEquivalenceAlgebra

/-- The pairing of a Frobenius object in the category of `k`-modules, as a map into the dual module,
is the official orientation-reversal map of its counit, for the multiplication of the underlying
algebra. -/
theorem pairing_eq_orientationReversal (A : Canon.FrobeniusAlgebra k) :
    A.pairing = LinearMap.orientationReversal (K := k) (A := A.X) ε[A.X].hom :=
  rfl

end Object

/-- For an algebra with a Frobenius triple, the pairing of the associated Frobenius object is the
official orientation-reversal map of the counit. -/
theorem pairing_ofTriple {A : Type u} [Ring A] [Algebra k A] (F : Canon.FrobeniusTriple k A) :
    (Canon.FrobeniusAlgebra.ofTriple F).pairing = LinearMap.orientationReversal F.counit :=
  rfl

end Published3.Links.FrobeniusPairing
