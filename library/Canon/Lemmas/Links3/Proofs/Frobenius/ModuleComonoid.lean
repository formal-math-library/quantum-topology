import Canon.Other.Proofs.Lemmas.Category.Frobenius.Comonoid
import Canon.Published3.Frobenius.Coalgebra
import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence

/-!
# The comonoid of a Frobenius algebra

A proof in the library attaches to an algebra with a functional and a copairing
(`Canon.FrobeniusTriple`) a comonoid in the category of modules.  It is the official coalgebra of
the Frobenius algebra, seen as a comonoid.

## Main results

* `Published3.Links.FrobeniusComonoid.comonObj_eq`: the agreement.
-/

universe u

open CategoryTheory

namespace Published3.Links.FrobeniusComonoid

variable {k A : Type u} [CommRing k] [Ring A] [Algebra k A]

/-- A Frobenius algebra in the official sense is a triple of the proof with the same counit and
copairing. -/
def tripleEquiv : Algebra.FrobeniusStructure k A ≃ Canon.FrobeniusTriple k A where
  toFun F := ⟨F.counit, F.copairing, F.isBimoduleCentral, F.lid_rTensor_copairing,
    F.rid_lTensor_copairing⟩
  invFun F := ⟨F.counit, F.copairing, F.central, F.counit_left, F.counit_right⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The comonoid of the triple is the coalgebra of the Frobenius algebra.** -/
theorem comonObj_eq (F : Algebra.FrobeniusStructure k A) :
    (tripleEquiv F).comonObj_o =
      letI := Frobenius.coalgebra F
      (CoalgCat.toComonObj (CoalgCat.of k A)).comon :=
  rfl

end Published3.Links.FrobeniusComonoid
