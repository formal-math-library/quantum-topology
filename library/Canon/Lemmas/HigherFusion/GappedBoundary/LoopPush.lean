/-
A category equivalent to the double loops is the category of double loops.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.GridBraiding
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopTransfer

/-!
# Double loops along a braided equivalence

A braided category equivalent to the category of double loops is the category of double loops,
because a braided functor carries composition along the object to composition along it.

* `HigherFusion.LoopComparisons.push`: the comparisons with the equivalent category.
-/

universe u v w v' w'

open CategoryTheory MonoidalCategory HigherCat

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B'] [BraidedCategory B']

/-- **A braided category equivalent to that of double loops is the category of double loops.** -/
noncomputable def LoopComparisons.push (H : B ⥤ B') [H.IsEquivalence] [H.Braided]
    (c : LoopComparisons X x B) : LoopComparisons X x B' :=
  ((Supplements.toGridComparisons c).push H).toLoopComparisonsOfSegal c.isNFoldSegal

end HigherFusion
