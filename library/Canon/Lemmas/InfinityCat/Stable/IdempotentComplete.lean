import Canon.Lemmas.CategoryTheory.Triangulated.IdempotentSplitting
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts

/-!
# Idempotents of the homotopy category of a cocomplete stable quasicategory

A cocomplete quasicategory has countable coproducts in its homotopy category, so a triangulated
structure on that category makes every idempotent of it split.

Original citation: Neeman, Triangulated categories.
See more: Lurie, Higher algebra, Lemma 1.2.4.6.

## Main results

* `InfinityCat.isIdempotentComplete_homotopyCategory`: split idempotents.
-/

universe w u

open CategoryTheory SSet Limits

namespace InfinityCat

/-- A cocomplete quasicategory with pretriangulated homotopy category has split idempotents in
its homotopy category. -/
theorem isIdempotentComplete_homotopyCategory [UnivLE.{w, u}] {C : SSet.{u}} [SSet.Quasicategory C]
    [HasZeroObject ((truncation 2).obj C).HomotopyCategory]
    [HasShift ((truncation 2).obj C).HomotopyCategory ℤ]
    [Preadditive ((truncation 2).obj C).HomotopyCategory]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj C).HomotopyCategory n).Additive]
    [Pretriangulated ((truncation 2).obj C).HomotopyCategory] (hC : SSet.IsCocomplete.{w} C) :
    IsIdempotentComplete ((truncation 2).obj C).HomotopyCategory := by
  have := DiscreteDiagram.hasCoproducts hC
  have : HasCoproductsOfShape ℕ ((truncation 2).obj C).HomotopyCategory :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{w})
  exact Triangulated.IdempotentSplitting.isIdempotentComplete_of_hasCoproducts

end InfinityCat
