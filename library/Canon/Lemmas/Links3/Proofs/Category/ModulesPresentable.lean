import Canon.Lemmas.Links3.Proofs.Category.PresentableLinear
import Canon.Lemmas.PrTensor.PrComparison
import Canon.Other.Proofs.Lemmas.Category.PresentableLinearCategory.ModPresentable
import Canon.Published3.Category.ModulePr

/-!
# The category of modules over an algebra

Some proofs realise the modules over an algebra `a` in a tensor category `A` as the algebras over
the monad `a ⊗ -`. The presentable linear category of these is equivalent to the official
`Published3.modulePr A a`, by a functor that keeps the underlying objects, actions and morphisms.

## Main results

* `Published3.Links.ModulesPresentable.toModulePr`: the functor, as a 1-cell of `Pr k`.
* `Published3.Links.ModulesPresentable.isEquivalence_toModulePr`: it is an equivalence.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Published3.Links.ModulesPresentable

variable {k : Type w} [CommRing k] (A : Pr.{w, v, u} k) [MonoidalCategory A]
  [Pr.IsTensorCategory k A]

attribute [local instance] PrTensorLemmas.monoidalPreadditive_of_isTensorCategory
  PrTensorLemmas.monoidalLinear_of_isTensorCategory

/-- Tensoring with an object of a tensor category preserves small colimits. -/
theorem preservesColimitsOfSize_tensorLeft (X : A) :
    PreservesColimitsOfSize.{v, v} (tensorLeft X) :=
  ((Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).1 X).choose_spec.2

attribute [local instance] preservesColimitsOfSize_tensorLeft

variable (a : A) [MonObj a]

/-- The functor from the modules of the proofs to the official ones. An algebra over the monad
`a ⊗ -` goes to the same object with the same action. -/
def toModulePr :
    PresentableLinear.equiv k (Canon.modPresentable (Mon.mk a) k) ⟶ modulePr A a where
  functor := Canon.algebraToMod (Mon.mk a)
  additive := ⟨rfl⟩
  linear := ⟨fun _ _ => rfl⟩
  preservesColimits :=
    (Canon.algebraEquivMod (Mon.mk a)).toAdjunction.leftAdjoint_preservesColimits

/-- The modules of the proofs form the official category of modules. -/
theorem isEquivalence_toModulePr : (toModulePr A a).functor.IsEquivalence :=
  (Canon.algebraEquivMod (Mon.mk a)).isEquivalence_functor

end Published3.Links.ModulesPresentable
