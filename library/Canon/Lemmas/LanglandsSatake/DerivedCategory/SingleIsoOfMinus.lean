/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Whiskering

/-!
# Isomorphisms on bounded above complexes restricted to objects

An isomorphism of functors on the bounded above objects of a derived category restricts to one on
the objects of the abelian category placed in a degree. Stated for any abelian category, so that at
a category of sheaves of modules only this statement is instantiated.

## Main definitions

* `DerivedCategory.singleIsoOfMinus`
-/

open CategoryTheory

namespace DerivedCategory

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C] {E : Type*} [Category E]

/-- An isomorphism of functors on bounded above objects restricts to the objects of `C` placed
in degree `n`. -/
noncomputable def singleIsoOfMinus (n : ℤ) {F F' : DerivedCategory C ⥤ E}
    (ι : (TStructure.t (C := C)).minus.ι ⋙ F ≅ (TStructure.t (C := C)).minus.ι ⋙ F') :
    singleFunctor C n ⋙ F ≅ singleFunctor C n ⋙ F' :=
  Functor.isoWhiskerLeft (ObjectProperty.lift _ (singleFunctor C n) fun M =>
    (⟨n, inferInstanceAs (((singleFunctor C n).obj M).IsLE n)⟩ :
      (TStructure.t (C := C)).minus ((singleFunctor C n).obj M))) ι

end DerivedCategory
