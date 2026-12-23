import Canon.Lemmas.FurtherProofs.CoherentPoint.Contractible
import Canon.Lemmas.FurtherProofs.CoherentPoint.Recursion

/-!
# Contractible functors over a functor with values in Kan complexes

Let `X` be a functor from a small category to Kan complexes in which every boundary of a simplex
extends, except those of dimension five. The one obstruction to a coherent choice of points in the
values lies in the fifth cohomology of the category, with the fourth homology groups of the values
as coefficients.

## Main results

* `CoherentPoint.exists_contractible`: if this cohomology vanishes, a functor with contractible
  Kan complexes as values maps to `X`.

Original citation: Goerss, Jardine, Simplicial homotopy theory.
See more: Miller, Nonabelian cohomology and obstructions, following Wojtkowiak, tot tower of holim
(second half) (obstruction theory).
-/

open CategoryTheory Simplicial

namespace CoherentPoint

variable {E : Type} [SmallCategory E]

/-- A functor to Kan complexes in which every boundary of a simplex extends, except those of
dimension five, receives a map from a functor in which all of them extend, if the cohomology of the
category with values in the fourth homology groups vanishes in degree five. -/
theorem exists_contractible (X : E ⥤ SSet.{0}) (hX : ∀ e, SSet.KanComplex (X.obj e))
    (hfill : ∀ e n, n ≠ 5 → ∀ f : (∂Δ[n] : SSet.{0}) ⟶ X.obj e,
      ∃ g : Δ[n] ⟶ X.obj e, ∂Δ[n].ι ≫ g = f)
    (h : CohomologyVanishes (X ⋙ SSet.homologyFunctor (AddCommGrpCat.of ℤ) 4) 4) :
    ∃ Q : E ⥤ SSet.{0}, (∀ e n, ∀ f : (∂Δ[n] : SSet.{0}) ⟶ Q.obj e,
      ∃ g : Δ[n] ⟶ Q.obj e, ∂Δ[n].ι ≫ g = f) ∧ Nonempty (Q ⟶ X) := by
  obtain ⟨x, hx⟩ := exists_isCoherent X hX hfill h
  exact exists_contractible_of_isCoherent hX hx

end CoherentPoint
