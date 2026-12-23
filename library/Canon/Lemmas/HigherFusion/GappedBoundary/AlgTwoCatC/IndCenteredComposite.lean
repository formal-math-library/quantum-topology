/-
Ind-completion of composites of centered bimodule categories in finitely cocomplete categories.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.BimoduleBalanced
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndCentered
import Canon.PrTensor.CenteredComposite

/-!
# Ind-completion of composites of 2-morphisms

* `HigherFusion.BimodCatC.Composite.ind`, `HigherFusion.CenteredBimodC.Composite.ind`: the
  ind-completion of a composite is a composite of the ind-completions.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat IndDiagram

open scoped MonoidalLeftAction MonoidalRightAction

namespace HigherFusion

variable {k : Type u} [Field k]

/-- The ind-completion of a composite of bimodule categories. -/
noncomputable def BimodCatC.Composite.ind {A B C : TensorCatC k} {M : BimodCatC k A B}
    {N : BimodCatC k B C} {P : BimodCatC k A C} (c : BimodCatC.Composite M N P) :
    BimodCatB.Composite N.ind M.ind P.ind where
  functor := balancedFunctor c.functor
  bimoduleStructure := balancedBimoduleStructure c.isBimoduleBalanced
  isRelativeDeligneKellyProduct := IndDiagram.isRelativeDeligneKellyProduct N.rightAction_bilinear
    c.isRelativeDeligneKellyProduct

variable {A B : BrTensorCatC k} {C D E : CentralAlgC A B}

/-- The ind-completion of a composite of centered bimodule categories. -/
noncomputable def CenteredBimodC.Composite.ind {M : CenteredBimodC C D} {N : CenteredBimodC D E}
    {P : CenteredBimodC C E} (c : CenteredBimodC.Composite M N P) :
    CenteredBimod.Composite M.ind N.ind P.ind :=
  .ofCenteringEq c.toComposite.ind fun _ _ _ => hom_ext fun _ =>
    congrArg Point.mk (c.centering_eq _ _ _)

end HigherFusion
