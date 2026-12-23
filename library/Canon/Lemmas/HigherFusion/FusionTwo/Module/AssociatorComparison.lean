import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Associator
import Canon.Lemmas.HigherFusion.FusionTwo.Module.AssociatorOmega
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ChangeComparison
import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationComp

/-!
# The associativity transformations of composite module 2-functors

The cells `ω` of the two bracketings of a composite, as the change of comparison needs them.

## Main results

* `HigherFusion.ModuleTwoFunctor.compω_bracketing'`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P] {Q : Type u₅} [Bicategory.{w₅, v₅} Q]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {R : ModuleTwoCategory MC Q}
  (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D) (G : ModuleTwoFunctor D R)

/-- The cells `ω` of the two bracketings, read with the comparisons. -/
theorem compω_bracketing' (a b : C) (m : M) :
    (compω (E.comp F) G a b m).hom ≫
        R.assocApp a b (G.obj (F.obj (E.obj m))) ◁
          (R.act.map₂ (𝟙 (𝟙 a) ×ₘ (assocχIso E F G b m).hom) ▷
              compχApp (E.comp F) G a (A.actObj b m) ≫
            R.actHom (𝟙 a) (compχApp E (F.comp G) b m) ◁
              (assocχIso E F G a (A.actObj b m)).hom) =
      (assocχIso E F G (MC.tensorObj a b) m).hom ▷ G.map (F.map (E.map (A.assocApp a b m))) ≫
        (compω E (F.comp G) a b m).hom := by
  rw [← compω_bracketing E F G a b m]
  exact (hom_inv_whiskerRight_assoc _ _ _).symm

end HigherFusion.ModuleTwoFunctor
