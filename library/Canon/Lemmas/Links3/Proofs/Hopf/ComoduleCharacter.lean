import Canon.Lemmas.Links3.Proofs.Hopf.FiniteComodules
import Canon.Other.Proofs.Lemmas.HopfAlgebra.ComoduleCharacter
import Canon.Published3.Comodule.Character

/-!
# Characters of comodules

The diagonal coefficients and the character of a finite-dimensional comodule of the proofs are the
official ones of the same comodule.

## Main results

* `diagonalCoefficient_eq_comoduleCoefficient`, `character_eq_comoduleCharacter`.
-/

noncomputable section

open Canon

universe u v

namespace Published3.Links.ComoduleCharacter

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] (V : FDComodule k H)

/-- **A diagonal coefficient** is the matrix coefficient of a basis vector and its coordinate. -/
theorem diagonalCoefficient_eq_comoduleCoefficient {ι : Type*} (b : Module.Basis ι k V) (i : ι) :
    FDComodule.diagonalCoefficient b i =
      comoduleCoefficient ((FiniteComodules.toFDComod k H).obj V) (b.coord i) (b i) :=
  rfl

/-- **The characters agree.** -/
theorem character_eq_comoduleCharacter :
    FDComodule.character V = comoduleCharacter ((FiniteComodules.toFDComod k H).obj V) :=
  rfl

end Published3.Links.ComoduleCharacter
