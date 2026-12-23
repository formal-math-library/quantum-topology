/-
Free module 2-functors followed by a module 2-functor are free.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ModuleTwoFunctorEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Evaluation.Assoc

/-!
# Free module 2-functors and composition

For a module 2-functor `F` and an object `x` of its source, the 1-morphisms `χ_{c,x}` form a
module equivalence from the free module 2-functor at `F x` to the free one at `x` followed by
`F`.

* `HigherFusion.ModuleTwoFunctor.evalHom`: the transformation.
* `HigherFusion.ModuleTwoFunctor.isEquivalence_evalHom`: it is an equivalence.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor

open ActionData ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B) (x : M)

/-- **The comparison of free module 2-functors along `F`.** -/
def evalHom : B.freeFunctor (F.obj x) ⟶ (A.freeFunctor x).comp F where
  trans := F.evalTrans x
  comparison := F.evalComparison x
  comparison_naturality := F.evalComparison_naturality x
  assoc_axiom a b c := assocPrism_of_isoNat _ _ _ _ _ _ _ (F.evalComparison_isoNat x a b c)
  unit_axiom c := (B.freeFunctor (F.obj x)).unit_axiom_of_assoc_axiom c
    (G := (A.freeFunctor x).comp F) (F.evalTrans x) (F.evalComparison x)
    (fun f h => F.evalComparison_naturality x f h)
    fun a b c => assocPrism_of_isoNat _ _ _ _ _ _ _ (F.evalComparison_isoNat x a b c)

@[simp]
theorem evalHom_app (c : C) : (F.evalHom x).trans.app c = F.χApp c x := rfl

/-- The comparison is an equivalence. -/
theorem isEquivalence_evalHom : Bicategory.IsEquivalence (F.evalHom x) :=
  isEquivalence_of_app (F.evalHom x) fun c => F.isEquivalence_χApp c x

end HigherFusion.ModuleTwoFunctor
