import Canon.Lemmas.CategoryTheory.AdjunctionHopfMonad.Monad
import Canon.Published.HopfMonad.AdjunctionRMatrix

/-!
# The R-matrix of a monoidal adjunction

For a functor `F` to a braided category with a strong monoidal right adjoint `U`, the braiding gives
a family of morphisms `X ⊗ Y ⟶ UF(Y) ⊗ UF(X)`. `CategoryTheory.Adjunction.braidingRMatrix` and
`Published.HopfMonad.adjunctionRMatrix` are both this family.

## Main results

* `Published.Links.AdjunctionRMatrix.braidingRMatrix_eq`: the two families are equal.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory

namespace Published.Links.AdjunctionRMatrix

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] [BraidedCategory D] {F : C ⥤ D} {U : D ⥤ C}

/-- **The R-matrices of a monoidal adjunction agree**:
`CategoryTheory.Adjunction.braidingRMatrix` is `Published.HopfMonad.adjunctionRMatrix`. -/
theorem braidingRMatrix_eq (adj : F ⊣ U) [U.Monoidal] (X Y : C) :
    adj.braidingRMatrix X Y = HopfMonad.adjunctionRMatrix adj X Y :=
  rfl

end Published.Links.AdjunctionRMatrix
