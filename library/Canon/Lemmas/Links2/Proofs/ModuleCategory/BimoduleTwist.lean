import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Restrict
import Canon.Published2.BimoduleTwist

/-!
# Bimodule categories restricted along monoidal functors

A monoidal functor into a monoidal category `C` turns a category on which `C` acts into one on which
its source acts, and a bimodule category over `C` into one over its source. The restricted actions
of the proofs, `Canon.restrictLeftAction` and `Canon.restrictRightAction`, and the restricted
bimodule categories of the proofs on the Morita theory of tensor categories,
`BraidedDualizability.TensBridge.restrictLeft` and `restrictRight`, are the official twists of
`Published2.BimoduleTwist`.

## Main statements

* `Published2.Links.BimoduleTwist.restrictLeftAction_eq`, `restrictRightAction_eq`: actions.
* `Published2.Links.BimoduleTwist.bimoduleStructure_restrictLeft`,
  `bimoduleStructure_restrictRight`: bimodule categories.
-/

open CategoryTheory MonoidalCategory PrTensor

universe v₁ v₂ v₃ u₁ u₂ u₃ u

namespace Published2.Links.BimoduleTwist

section Action

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  (F : A ⥤ C) [F.Monoidal] (M : Type u₃) [Category.{v₃} M]

/-- The restricted left actions agree. -/
theorem restrictLeftAction_eq [MonoidalLeftAction C M] :
    Canon.restrictLeftAction F M = Published2.BimoduleTwist.restrictLeft F M := by
  unfold Canon.restrictLeftAction Published2.BimoduleTwist.restrictLeft
    MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
  congr 2
  funext c c' d d' f g
  exact MonoidalLeftAction.actionHom_def (F.map f) g

/-- The restricted right actions agree. -/
theorem restrictRightAction_eq [MonoidalRightAction C M] :
    Canon.restrictRightAction F M = Published2.BimoduleTwist.restrictRight F M := by
  unfold Canon.restrictRightAction Published2.BimoduleTwist.restrictRight
    MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
  congr 2
  funext c c' d d' f g
  exact MonoidalRightAction.actionHom_def f (F.map g)

end Action

variable {k : Type u} [Field k] {A B A' B' : TensCat k}

/-- The bimodule category structure of a bimodule category between tensor categories: its two
actions and its middle associator. -/
def bimoduleStructure (M : BimodCatB A B) :
    TensorCat.BimoduleStructure A.carrier B.carrier M.carrier where
  middle := TensorCat.BimoduleCategory.middleAssocIso
  middle_hom_naturality := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality
  pentagon_left := TensorCat.BimoduleCategory.pentagon_left
  pentagon_right := TensorCat.BimoduleCategory.pentagon_right

/-- **Restriction on the left.** The restriction of a bimodule category along a cocontinuous linear
monoidal functor into the tensor category on the left is the official twist. -/
theorem bimoduleStructure_restrictLeft (F : A'.carrier ⥤ A.carrier) [F.Monoidal]
    (hF : IsCocontinuousLinear k F) (M : BimodCatB A B) :
    bimoduleStructure (BraidedDualizability.TensBridge.restrictLeft F hF M) =
      Published2.BimoduleTwist.twistLeft F (bimoduleStructure M) := by
  have h := restrictLeftAction_eq F M.carrier
  unfold bimoduleStructure Published2.BimoduleTwist.twistLeft
  congr 1
  exact proof_irrel_heq _ _

/-- **Restriction on the right.** The restriction of a bimodule category along a cocontinuous linear
monoidal functor into the tensor category on the right is the official twist. -/
theorem bimoduleStructure_restrictRight (F : B'.carrier ⥤ B.carrier) [F.Monoidal]
    (hF : IsCocontinuousLinear k F) (M : BimodCatB A B) :
    bimoduleStructure (BraidedDualizability.TensBridge.restrictRight F hF M) =
      Published2.BimoduleTwist.twistRight F (bimoduleStructure M) := by
  have h := restrictRightAction_eq F M.carrier
  unfold bimoduleStructure Published2.BimoduleTwist.twistRight
  congr 1
  exact proof_irrel_heq _ _

end Published2.Links.BimoduleTwist
