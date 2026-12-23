import Canon.Lemmas.GroupTheory.MagnusOrder
import Canon.Published.GroupTheory.MagnusSeriesOrder

/-!
# The ordering of Magnus series

Formal power series in non-commuting variables are compared at the first word where they differ.
`FreeGroup.SeriesLT` and `Published.GroupTheory.MagnusSeriesLT` both say this; the former describes
the order of the words by hand, the latter with `List.Shortlex`. They are the same order.
-/

namespace Published.Links.MagnusSeriesOrder

variable {X : Type*} [LinearOrder X]

/-- The order `FreeGroup.WordPrecedes` on words is the shortlex order. -/
theorem wordPrecedes_iff (u v : List X) :
    FreeGroup.WordPrecedes u v ↔ List.Shortlex (· < ·) u v :=
  List.shortlex_def.symm

/-- **The orderings of Magnus series agree**: `FreeGroup.SeriesLT` holds for two series exactly when
`Published.GroupTheory.MagnusSeriesLT` does. -/
theorem seriesLT_iff (f g : GradedCompletion (FreeAlgebra.gradedPart ℤ X)) :
    FreeGroup.SeriesLT f g ↔ Published.GroupTheory.MagnusSeriesLT f g := by
  simp only [FreeGroup.SeriesLT, wordPrecedes_iff, Published.GroupTheory.MagnusSeriesLT]

end Published.Links.MagnusSeriesOrder
