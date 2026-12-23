import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionMapUniversal
import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaClass
import Canon.Lemmas.InfinityCat.Operators.TensorTriple

/-!
# The projection formula from homotopy categories

A symmetric monoidal functor with a right adjoint on underlying infinity-categories satisfies
the projection formula as soon as, for one right adjoint of its functor of homotopy categories,
all projection maps are invertible.

See more: Ben-Zvi, Francis and Nadler, proof of Proposition 3.10.

## Main results

* `InfinityCat.Operators.satisfiesProjectionFormula_of_isIso_projectionMap`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {G : underlyingQCat D ⟶ underlyingQCat C}
  (adj : Adjunction (underlyingFunctor hf) G)

/-- **Invertible projection maps of colours give the projection formula.** -/
theorem satisfiesProjectionFormula_of_isIso_projectionMap
    {Γ : Colours (isOperatorCategory_homotopyIndex D) ⥤ Colours (isOperatorCategory_homotopyIndex C)}
    (adjC : colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
      (ofSymMon hf) ⊣ Γ)
    (h : ∀ B A, IsIso (adjC.projectionMap B A)) : SatisfiesProjectionFormula hf adj := by
  intro M N
  refine ⟨exists_isProjectionMap hf adj M N, fun P Q d hd => ?_⟩
  obtain ⟨x, c', hc', hx, hiff⟩ := exists_projection_of_isProjectionMap hf adj hd
  refine hiff.1 ?_
  have := h (colourAt C N) (colourAt D M)
  have : IsIso (adjC.projectionMapRight (colourAt D M) (colourAt C N)) := by
    rw [adjC.projectionMapRight_eq]
    infer_instance
  exact adjC.isIso_of_isIso_projectionMapRight _ c' (bijective_colourCounit hf adj M) hc' x hx

end Operators

end InfinityCat
