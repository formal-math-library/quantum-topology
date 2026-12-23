import Canon.Lemmas.InfinityCat.AdjunctionAcrossEquivalence
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaConverse
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange
import Canon.Lemmas.StatementNotions.DerivedGeometry.BaseChange.ProjectionTransport

/-!
# Right adjoints with the projection formula along equivalences

In a commutative square of symmetric monoidal functors whose horizontal sides are equivalences, a
right adjoint of one vertical side that preserves small colimits and satisfies the projection
formula gives one of the other.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_rightAdjoint_of_equivalences`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace FurtherTheorems.PerfectTransforms

variable {C D C' D' : SymmetricMonoidalInfinityCategory.{u + 1}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {f' : C'.total ⟶ D'.total}
  (hf' : IsSymmetricMonoidalFunctor C' D' f') {a : C.total ⟶ C'.total}
  (ha : IsSymmetricMonoidalFunctor C C' a) {b : D.total ⟶ D'.total}
  (hb : IsSymmetricMonoidalFunctor D D' b) (w : a ≫ f' = f ≫ b)
  (hae : InfinityCat.IsEquivalence (InfinityCat.underlyingMap a ha.1))
  (hbe : InfinityCat.IsEquivalence (InfinityCat.underlyingMap b hb.1))

include hf ha hb w hae hbe in
/-- The projection formula passes along equivalences. -/
theorem satisfiesProjectionFormula_of_equivalences {G : underlyingQCat D ⟶ underlyingQCat C}
    {adj : InfinityCat.Adjunction (underlyingFunctor hf) G}
    (h : SatisfiesProjectionFormula hf adj) {G' : underlyingQCat D' ⟶ underlyingQCat C'}
    (adj' : InfinityCat.Adjunction (underlyingFunctor hf') G') :
    SatisfiesProjectionFormula hf' adj' := by
  have := isLeftAdjoint_colourFunctor hf adj
  have := isLeftAdjoint_colourFunctor hf' adj'
  obtain ⟨e, _, -⟩ := exists_strictColourSquare hf ha hb hf' w
  have : (colourMap ha).IsEquivalence := isEquivalence_colourMap ha hae
  have : (colourMap hb).IsEquivalence := isEquivalence_colourMap hb hbe
  exact satisfiesProjectionFormula_of_isIso_projectionMap hf' adj'
    (CategoryTheory.Adjunction.ofIsLeftAdjoint _)
    (StatementNotions.isIso_projectionMap_of_equivalences (Q := colourMap ha) (Q' := colourMap hb)
      (CategoryTheory.Adjunction.ofIsLeftAdjoint _) _ e (isIso_projectionMap hf adj h _))

include ha hb w hae hbe in
/-- **Right adjoints with the projection formula pass along equivalences.** -/
theorem exists_rightAdjoint_of_equivalences
    (hC' : SSet.IsCocomplete.{u} (underlying C'.proj : SSet.{u + 1}))
    {G : underlyingQCat D ⟶ underlyingQCat C}
    {adj : InfinityCat.Adjunction (underlyingFunctor hf) G}
    (hG : SSet.PreservesSmallColimits.{u} G.hom) (h : SatisfiesProjectionFormula hf adj) :
    ∃ (G' : underlyingQCat D' ⟶ underlyingQCat C')
      (adj' : InfinityCat.Adjunction (underlyingFunctor hf') G'),
      SSet.PreservesSmallColimits.{u} G'.hom ∧ SatisfiesProjectionFormula hf' adj' := by
  obtain ⟨G', adj', hG', -⟩ := exists_rightAdjoint_across_equivalences (underlyingFunctor hf') adj
    (DA := underlyingFunctor ha) (DB := underlyingFunctor hb) hae hbe
    (congrArg (·.hom) (underlyingFunctor_square hf ha hb hf' w))
  exact ⟨G', adj', hG' hC' hG,
    satisfiesProjectionFormula_of_equivalences hf hf' ha hb w hae hbe h adj'⟩

end FurtherTheorems.PerfectTransforms
