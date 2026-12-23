/-
The Heisenberg group as a group object of affine schemes, with the three coordinate tangent
vectors at its unit: a noncommutative group on which right- and left-invariant fields differ.
-/
import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Lemmas.GroupScheme.Heisenberg

/-!
# The Heisenberg group as a group object and its tangent vectors

* `HeisenbergGroup.grp R`: the Heisenberg group over `R` as a group object of the opposite of
  the category of commutative `R`-algebras, with ring of functions `HeisenbergGroup.CoordRing R`.
* `HeisenbergGroup.tangent R i`: the tangent vector `f ↦ (∂f/∂X_i)(0)` at its unit, as an element
  of `HopfAlgebra.TangentLieAlgebra R (grp R)`; its linear form is `derivAt R i`
  (`toDual_tangent`).
-/

universe u

open CategoryTheory Opposite HopfAlgebra

noncomputable section

namespace HeisenbergGroup

variable (R : Type u) [CommRing R]

/-- The Heisenberg group over `R` as a group object of the opposite of the category of
commutative `R`-algebras: the object of the Hopf algebra `R[x, y, z]`. -/
abbrev grp : Grp (CommAlgCat.{u} R)ᵒᵖ := Grp.mk (op (CommAlgCat.of R (CoordRing R)))

/-- The tangent vector at the unit of the Heisenberg group in the `i`-th coordinate direction:
the linear form `f ↦ (∂f/∂X_i)(0)`, which has the Leibniz rule at the counit. -/
def tangent (i : Fin 3) : TangentLieAlgebra R (grp R) :=
  ⟨WithConv.toConv (derivAt R i), derivAt_mul R i⟩

/-- The linear form of the `i`-th coordinate tangent vector is `f ↦ (∂f/∂X_i)(0)`. -/
theorem toDual_tangent (i : Fin 3) :
    TangentLieAlgebra.toDual R (grp R) (tangent R i) = derivAt R i :=
  rfl

end HeisenbergGroup
