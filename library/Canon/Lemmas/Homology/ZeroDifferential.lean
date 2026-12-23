import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Cochain complexes with zero differentials

A family of objects indexed by the integers is a cochain complex, with all differentials zero.
The image of this complex under a functor that preserves the zero morphisms is exact in a
degree exactly when the functor sends the term of that degree to a zero object.

## Main definitions

* `CochainComplex.zeroDiff X`: the cochain complex with the terms `X i` and zero differentials.
-/

open CategoryTheory Limits

namespace CochainComplex

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]

/-- The cochain complex with the terms `X i` and with all differentials zero. -/
def zeroDiff (X : ℤ → C) : CochainComplex C ℤ where
  X := X
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

variable {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] (F : C ⥤ D)
  [F.PreservesZeroMorphisms]

/-- The image of a complex with zero differentials under a functor that preserves the zero
morphisms is exact in degree `n` exactly when the functor sends the term of degree `n` to a
zero object. -/
theorem exactAt_map_zeroDiff_iff (X : ℤ → C) (n : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (zeroDiff X)).ExactAt n ↔
      IsZero (F.obj (X n)) :=
  (ShortComplex.HomologyData.ofZeros
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (zeroDiff X)).sc n)
    (F.map_zero _ _) (F.map_zero _ _)).exact_iff

end CochainComplex
