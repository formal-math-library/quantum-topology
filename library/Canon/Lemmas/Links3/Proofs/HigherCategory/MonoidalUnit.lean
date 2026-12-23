import Canon.Lemmas.Links3.Proofs.HigherCategory.MonoidalHigherCategory
import Canon.Other.Proofs.HigherCategory.Quasicategory.MonoidalUnit

/-!
# The choices of a monoidal unit

The monoidal units of a symmetric monoidal higher category in the proofs are the objects of its
value at the finite pointed set with no further point. They are the official choices of a unit.

## Main result

* `Published3.Links.MonoidalUnit.unitPoint_equiv`
-/

universe u

namespace Published3.Links.MonoidalUnit

/-- **The choices of a unit** of a symmetric monoidal higher category are the official ones. -/
theorem unitPoint_equiv {m : ℕ} (C : Canon.SymmetricMonoidalHigherCategory.{u} m) :
    (MonoidalHigherCategory.equiv C).UnitPoint = C.MonoidalUnit :=
  rfl

end Published3.Links.MonoidalUnit
