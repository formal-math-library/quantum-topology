import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing

/-!
# Images of exact pairings under monoidal functors

The image of an exact pairing under a strong monoidal functor is defined twice, as
`Canon.mapExactPairing` and as `CategoryTheory.Functor.mapExactPairing`.  We prove that the two
pairings are equal.
-/

open CategoryTheory MonoidalCategory

namespace Published.Links

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- **Images of exact pairings.**  For a strong monoidal functor `F` and an exact pairing of `X`
and `Y`, the exact pairings `Canon.mapExactPairing F X Y` and
`CategoryTheory.Functor.mapExactPairing F X Y` of `F.obj X` and `F.obj Y` are equal: they have the
same coevaluation and the same evaluation. -/
theorem mapExactPairing_eq (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    Canon.mapExactPairing F X Y = F.mapExactPairing X Y :=
  rfl

end Published.Links
