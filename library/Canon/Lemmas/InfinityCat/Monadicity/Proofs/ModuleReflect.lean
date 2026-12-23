/-
Colimits of split diagrams of modules over a monad are preserved and reflected.
-/
import Canon.Bridge.Proofs.InfinityCat.SplitModules.Realization
import Canon.Lemmas.InfinityCat.ConservativeReflection
import Canon.Lemmas.InfinityCat.Monadicity.ForgetModulesConservative
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories

/-!
# Colimits of split diagrams of modules over a monad

A simplicial module that is split after forgetting has a colimit, which forgetting preserves: this
is the case of evaluation in the statement for left-tensored infinity-categories (compare Lurie,
*Higher algebra*, Lemma 4.7.3.12).  A cocone on a simplicial module that is split after forgetting is a colimit cocone as soon as it
becomes one after forgetting: the forgetful map is conservative and preserves the colimit, which
exists (compare Lurie, *Higher algebra*, Remark 4.7.3.7).

## Main results

* `InfinityCat.Monadicity.hasPreservedRealization_monadModulesForget`
* `InfinityCat.Monadicity.isColimitCocone_of_comp_monadModulesForget`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Monadicity

variable {C : SSet.{u}} [Quasicategory C] {T : (monads C) _⦋0⦌}

/-- The map to `C` of the underlying infinity-category of evaluation is an equivalence. -/
theorem isEquivalence_evaluationUnderlying : IsEquivalence (evaluationUnderlying C) := by
  have := (isLeftTensored_evaluationAction C).isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  rw [evaluationUnderlying_eq]
  exact isEquivalence_of_isIso _

/-- **Split simplicial modules over a monad have realizations**, which the forgetful map
preserves. -/
theorem hasPreservedRealization_monadModulesForget (W : SimplicialObjectIn (monadModules C T))
    (hW : IsGSplit (monadModulesForget C T) W) :
    HasPreservedRealization (monadModulesForget C T) W :=
  ((isLeftTensored_evaluationAction C).monadicity_conditions T
    isEquivalence_evaluationUnderlying).2 W hW

/-- **The forgetful map reflects colimits of split diagrams.** -/
theorem isColimitCocone_of_comp_monadModulesForget (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ monadModules C T)
    (m : (monadModules C T) _⦋0⦌) (hsplit : IsGSplit (monadModulesForget C T) (ι₀ ≫ h))
    (hm : ι₁ ≫ h = SSet.const m)
    (hcol : IsColimitCocone (h ≫ monadModulesForget C T) ((monadModulesForget C T).app _ m)) :
    IsColimitCocone h m := by
  have := innerFibration_evaluationAction (C := C)
  have : Quasicategory (monadModules C T) := quasicategory_leftModulesOver _ T
  obtain ⟨h', x, h₀, hx, hxU⟩ := hasPreservedRealization_monadModulesForget (ι₀ ≫ h) hsplit
  exact hx.of_comp_of_reflects (fun e he => isConservative_monadModulesForget C T e he) hxU
    h₀.symm hm hcol

end InfinityCat.Monadicity
