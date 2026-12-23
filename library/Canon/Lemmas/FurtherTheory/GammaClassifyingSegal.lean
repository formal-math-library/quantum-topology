import Canon.HigherCat.Gamma
import Canon.Lemmas.FurtherTheory.ClassifyingSegalSpace
import Canon.Lemmas.FurtherTheory.GammaSectionsEvaluation
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The Segal maps of the `Γ`-object of a symmetric monoidal infinity-category

For a symmetric monoidal infinity-category `q` the Segal maps of the `Γ`-object of classifying
diagrams of coCartesian sections are levelwise weak equivalences, and at `⟨1⟩` it is levelwise
weakly equivalent to the classifying Segal space of the underlying infinity-category.

## Main results

* `FurtherTheory.isWeakEquivalence_segal_gammaClassifyingDiagram`
* `FurtherTheory.isWeakEquivalence_toUnderlying`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits
open HigherCat InfinityCat
open SSet

namespace FurtherTheory

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- For a coCartesian fibration the comparison at `⟨1⟩` is a levelwise weak equivalence. -/
theorem isWeakEquivalence_toUnderlying (hq : IsCoCartesianFibration q)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((gammaClassifyingDiagram.toUnderlying q).app K) :=
  isWeakEquivalence_classifyingSegalSpace_map
    (isEquivalence_gammaSectionsEval hq ((1 : ℕ) : SegalGamma)) K

/-- For a coCartesian fibration every space of every value is a Kan complex. -/
theorem kanComplex_gammaClassifyingDiagram (hq : IsCoCartesianFibration q) (m : SegalGamma)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) : KanComplex (((gammaClassifyingDiagram q).obj m).obj K) :=
  have := quasicategory_gammaSections hq m
  kanComplex_classifyingSegalSpace _ K

/-- Maps to a power that form an equivalence give maps of classifying Segal spaces that form a
levelwise weak equivalence. -/
theorem isWeakEquivalence_piLift_classifyingSegalSpace {ι : Type} {X Y : SSet.{u}}
    (g : ι → (X ⟶ Y)) (hg : IsEquivalence (Pi.lift g)) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (Pi.lift fun i => (classifyingSegalSpace.map (g i)).app k) := by
  let ψ := Pi.lift fun i => (classifyingSegalSpace.map (Pi.π (fun _ : ι => Y) i)).app k
  have : IsIso ψ := isIso_piComparison_classifyingSegalSpace (fun _ : ι => Y) k
  have e : Pi.lift (fun i => (classifyingSegalSpace.map (g i)).app k) =
      (classifyingSegalSpace.map (Pi.lift g)).app k ≫ ψ := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Pi.lift_π, Category.assoc, Pi.lift_π, ← NatTrans.comp_app,
      ← CategoryTheory.Functor.map_comp, Pi.lift_π]
  rw [e]
  exact (isWeakEquivalence_classifyingSegalSpace_map hg k).comp
    (HigherCat.isWeakEquivalence_of_isIso ψ)

/-- For a symmetric monoidal infinity-category the Segal maps are levelwise weak equivalences. -/
theorem isWeakEquivalence_segal_gammaClassifyingDiagram (hq : InfinityCat.IsSymmetricMonoidal q)
    (m : ℕ) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (Pi.lift fun β : Fin m =>
      ((gammaClassifyingDiagram q).map (SegalGamma.segalMorphism m β)).app k) :=
  isWeakEquivalence_piLift_classifyingSegalSpace _ (isEquivalence_segal_gammaSections hq m) k

end FurtherTheory
