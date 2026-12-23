/-
The symmetric monoidal complete Segal space of a symmetric monoidal infinity-category.
-/
import Canon.Lemmas.FurtherTheory.GammaClassifyingSegal
import Canon.Lemmas.HigherCat.ClassifyingGamma
import Canon.Lemmas.HigherCat.MoritaRows
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.InfinityTwo.CompleteRows

/-!
# Symmetric monoidal infinity-categories as symmetric monoidal complete Segal spaces

The functor on Segal's category of classifying diagrams that a symmetric monoidal infinity-category
gives is a symmetric monoidal complete Segal space.

## Main results

* `HigherCat.isSymmetricMonoidalComplete_gammaClassifyingDiagram`
* `HigherCat.isRowPresentation_gammaClassifyingDiagram`: the infinity-category presents it by rows.
-/

universe u

open CategoryTheory InfinityCat

namespace HigherCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **A symmetric monoidal infinity-category is a symmetric monoidal complete Segal space.** -/
theorem isSymmetricMonoidalComplete_gammaClassifyingDiagram
    (hq : InfinityCat.IsSymmetricMonoidal q) :
    IsSymmetricMonoidalComplete (gammaClassifyingDiagram q) := by
  have h (m : SegalGamma) : IsCompleteNFoldSegal ((gammaClassifyingDiagram q).obj m) :=
    have := FurtherTheory.quasicategory_gammaSections hq.1 m
    (NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff _).2
      (AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_classifyingDiagram _)
  exact ⟨⟨fun m => (h m).1, FurtherTheory.isWeakEquivalence_segal_gammaClassifyingDiagram hq⟩, h⟩

/-- A symmetric monoidal infinity-category presents its symmetric monoidal complete Segal space. -/
theorem isRowPresentation_gammaClassifyingDiagram (hq : InfinityCat.IsSymmetricMonoidal q) :
    IsRowPresentation (constRows 0 q) (gammaClassifyingDiagram q) :=
  isRowPresentation_of_isAlgRows (fun _ => hq)
    ((isAlgRows_constRows_zero_iff q 0 _).2 (isAlgGamma_gammaClassifyingDiagram hq.1))

end HigherCat
