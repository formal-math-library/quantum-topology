/-
Braided and symmetric monoidal categories with duals of diagrams of crossings, cups and caps.
-/
import Canon.Lemmas.Tangle.Symmetric.Dagger
import Canon.FurtherTheorems.NormalTangle.Duals

/-!
# Monoidal categories with duals of tangle diagrams

## Main definitions

* `FurtherTheorems.space`: the braided monoidal category with duals of diagrams of crossings, cups and
  caps.
* `FurtherTheorems.high`: its quotient in which a crossing is its own inverse.
-/

open TangleB

namespace FurtherTheorems

/-- The braided monoidal category with duals of diagrams of crossings, cups and caps. -/
noncomputable abbrev space : CategoryWithDuals.{0, 0} 1 where
  carrier := RibbonCat
  braidedCategory _ := inferInstance
  isUnitary_braiding _ := RibbonCat.isUnitary_braiding
  isUnitary_balancing _ := RibbonCat.isUnitary_braidedTwist
  symmetry hk := absurd hk (Nat.lt_irrefl 1)

/-- The symmetric monoidal category with duals of diagrams of crossings, cups and caps in which a
crossing is its own inverse. -/
noncomputable abbrev high (k : ℕ) : CategoryWithDuals.{0, 0} k where
  carrier := SymCat
  braidedCategory _ := inferInstance
  isUnitary_braiding _ := SymCat.isUnitary_braiding
  isUnitary_balancing _ := SymCat.isUnitary_braidedTwist
  symmetry _ := SymCat.braiding_braiding

end FurtherTheorems
