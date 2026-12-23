/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Anyon.UnitaryDual
import Canon.Published.Anyon.VacuumPair

/-!
# Pairs created from the vacuum

The pairing of a simple charge `a` with its unitary dual, and the two unit states of a pair created
from the vacuum, are defined in `Anyon.UnitaryDual` and in `Published.Anyon`. They are equal.

## Main results

* `Published.Links.VacuumPair.exactPairing_eq`: the exact pairings agree.
* `Published.Links.VacuumPair.unitPair_eq`, `Published.Links.VacuumPair.unitPair'_eq`: the states
  agree.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open _root_.Anyon (UnitaryDual)

namespace Published.Links.VacuumPair

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a] (p : UnitaryDual a)

/-- The exact pairing `Anyon.UnitaryDual.exactPairing` of a simple charge with its unitary dual is
`Published.Anyon.exactPairing`. -/
theorem exactPairing_eq : p.exactPairing = Published.Anyon.exactPairing p := rfl

/-- The state `Anyon.UnitaryDual.unitPair` of a pair `a`, `a*` created from the vacuum is
`Published.Anyon.pairState`. -/
theorem unitPair_eq : p.unitPair = Published.Anyon.pairState p := rfl

/-- The state `Anyon.UnitaryDual.unitPair'` of a pair `a*`, `a` created from the vacuum is
`Published.Anyon.conjPairState`. -/
theorem unitPair'_eq : p.unitPair' = Published.Anyon.conjPairState p := rfl

end Published.Links.VacuumPair
