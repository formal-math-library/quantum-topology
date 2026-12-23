import Canon.Lemmas.TensorCat.EquivariantFusion.Rigid
import Canon.Published2.Equivariantization.Rigid

/-!
# Duals of equivariant objects

Let a group act on a monoidal category. If the underlying object of an equivariant object has a
dual, then the dual is an equivariant object, and is the dual in the category of equivariant
objects. `TensorCat.Equivariant.rightDual` takes a duality as an argument, and
`Published2.Equivariantization.rightDual` the chosen dual of an object that has one. For every
equivariant object and every dual of its underlying object the two agree, with their evaluation and
coevaluation, and so do the left duals.

## Main results

* `Published2.Links.EquivariantDual.rightDual_eq`, `Published2.Links.EquivariantDual.leftDual_eq`.
* `Published2.Links.EquivariantDual.hasRightDual_eq`,
  `Published2.Links.EquivariantDual.hasLeftDual_eq`.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.EquivariantDual

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : GroupAction G C} (X : Equivariant T) (X' : C)

/-- For every equivariant object `X` and every right dual `X'` of its underlying object, the
equivariant object `TensorCat.Equivariant.rightDual X X'` is
`Published2.Equivariantization.rightDual X` for the choice of `X'` as the right dual. -/
theorem rightDual_eq [ExactPairing X.obj X'] :
    Equivariant.rightDual X X' = @Equivariantization.rightDual G _ C _ _ T X ⟨X'⟩ :=
  rfl

/-- For every equivariant object `X` and every left dual `X'` of its underlying object, the
equivariant object `TensorCat.Equivariant.leftDual X X'` is
`Published2.Equivariantization.leftDual X` for the choice of `X'` as the left dual. -/
theorem leftDual_eq [ExactPairing X' X.obj] :
    Equivariant.leftDual X X' = @Equivariantization.leftDual G _ C _ _ T X ⟨X'⟩ :=
  rfl

/-- The right dual in the category of equivariant objects given by
`Published2.Equivariantization.hasRightDual` is that of `TensorCat.Equivariant.rightDual` with the
evaluation and the coevaluation of `TensorCat.Equivariant.exactPairingRightDual`. -/
theorem hasRightDual_eq [ExactPairing X.obj X'] :
    @Equivariantization.hasRightDual G _ C _ _ T X ⟨X'⟩ =
      { rightDual := Equivariant.rightDual X X'
        exact := Equivariant.exactPairingRightDual X X' } :=
  rfl

/-- The left dual in the category of equivariant objects given by
`Published2.Equivariantization.hasLeftDual` is that of `TensorCat.Equivariant.leftDual` with the
evaluation and the coevaluation of `TensorCat.Equivariant.exactPairingLeftDual`. -/
theorem hasLeftDual_eq [ExactPairing X' X.obj] :
    @Equivariantization.hasLeftDual G _ C _ _ T X ⟨X'⟩ =
      { leftDual := Equivariant.leftDual X X'
        exact := Equivariant.exactPairingLeftDual X X' } :=
  rfl

end Published2.Links.EquivariantDual
