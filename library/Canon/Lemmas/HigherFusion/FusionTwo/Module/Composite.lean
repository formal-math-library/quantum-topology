import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeAssoc
import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeChi

/-!
# The axioms of the composite of two module 2-functors

The composite pseudofunctor with the transformation `compχ` and the cells `compω` and `compγ`
satisfies the two axioms of a module 2-functor.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D)

/-- The cells `ω` of a composite satisfy the associativity axiom. -/
theorem comp_assocAxiom :
    ModuleTwoFunctorData.AssocAxiom
      { toPseudofunctor := F.toPseudofunctor.comp G.toPseudofunctor
        χ := compχ F G
        χ_isEquivalence := compχ_isEquivalence F G } (compω F G) :=
  fun a b c m => comp_assoc_axiom F G a b c m

/-- The cells `ω` and `γ` of a composite satisfy the unit axiom. -/
theorem comp_unitAxiom :
    ModuleTwoFunctorData.UnitAxiom
      { toPseudofunctor := F.toPseudofunctor.comp G.toPseudofunctor
        χ := compχ F G
        χ_isEquivalence := compχ_isEquivalence F G } (compω F G) (compγ F G) :=
  fun a m => comp_unit_axiom F G a m

end HigherFusion.ModuleTwoFunctor
