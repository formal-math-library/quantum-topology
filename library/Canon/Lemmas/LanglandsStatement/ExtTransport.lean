import Canon.Lemmas.LanglandsStatement.StandardModules
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Ext groups and the passage between left and right modules

Restriction of scalars along a ring isomorphism preserves all `Ext` groups. For the principal
antiautomorphism of the Weyl algebra this turns `Ext` groups of right modules into the transposed
standard module into `Ext` groups of left modules into the standard module.

## Main results

* `Monodromic.ext_restrictScalars_bijective`: invariance under a ring isomorphism.
* `Monodromic.Weyl.subsingleton_ext_transposedModule`: the passage from left to right modules.
-/

noncomputable section

open CategoryTheory Abelian

universe u v

namespace Monodromic

/-- Restriction of scalars along a ring isomorphism is bijective on `Ext`. -/
theorem ext_restrictScalars_bijective {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
    (X Y : ModuleCat.{u} S) (n : ℕ) :
    Function.Bijective ((ModuleCat.restrictScalars e.toRingHom).mapExtAddHom X Y n) :=
  (ModuleCat.restrictScalars e.toRingHom).mapExt_bijective_of_preservesProjectiveObjects X Y n

namespace Weyl

variable {k : Type u} [Field k] {ι : Type v}

/-- The functor from left to right modules given by the principal antiautomorphism. -/
abbrev leftToRight : ModuleCat.{max u v} (WeylAlgebra k ι) ⥤
    ModuleCat.{max u v} (WeylAlgebra k ι)ᵐᵒᵖ :=
  ModuleCat.restrictScalars
    (WeylAlgebra.principalAntiautomorphism k ι).toRingEquiv.toRingHom

/-- The right module made from the standard module is the transposed standard module. -/
theorem leftToRight_standardModule (T : ι → Bool) :
    leftToRight.obj (standardModule (k := k) T) = transposedModule T := rfl

/-- A left module without `Ext` into a standard module gives a right module without `Ext` into the
transposed standard module. -/
theorem subsingleton_ext_transposedModule (T : ι → Bool)
    (M : ModuleCat.{max u v} (WeylAlgebra k ι)) (q : ℕ)
    [Subsingleton (Ext M (standardModule (k := k) T) q)] :
    Subsingleton (Ext (leftToRight.obj M) (transposedModule (k := k) T) q) := by
  rw [← leftToRight_standardModule]
  exact (ext_restrictScalars_bijective _ M (standardModule T) q).2.subsingleton

end Weyl

end Monodromic
