import Canon.Lemmas.Bimod.Component
import Canon.Published2.ComponentAlgebra

/-!
# Algebras of a diagonal component of a monoidal category

A direct summand `U` of the unit object of a monoidal category cuts out a diagonal component with
unit object `U`, and an algebra in this component is an algebra of it. The structure
`TensorCat.componentMonObj` of the proofs is the official one, `Published2.ComponentAlgebra.monObj`.

## Main statements

* `Published2.Links.ComponentAlgebra.componentMonObj_eq`
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.ComponentAlgebra

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] {U : Q}

/-- **Algebras of a diagonal component.** For every direct summand `U` of the unit object and every
algebra in the diagonal component of `U`, the structure of an algebra of the component in the proofs
is the official one. -/
theorem componentMonObj_eq (R : Retract U (𝟙_ Q)) (A : Mon Q)
    (hA : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) A.X) :
    componentMonObj R A hA = Published2.ComponentAlgebra.monObj R ⟨A.X, hA⟩ :=
  rfl

end Published2.Links.ComponentAlgebra
