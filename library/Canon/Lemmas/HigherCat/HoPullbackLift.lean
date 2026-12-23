import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Comparison maps into homotopy fibre products: congruence

The comparison map of a commuting square into the homotopy fibre product depends only on the two
sides of the square out of the corner. A simplicial set isomorphic to a Kan complex is a Kan
complex.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- A simplicial set isomorphic to a Kan complex is a Kan complex. -/
theorem kanComplex_of_isIso {X Y : SSet.{u}} (e : Y ⟶ X) [IsIso e] [SSet.KanComplex X] :
    SSet.KanComplex Y :=
  isFibrant_of_fibration e

/-- The comparison map of a commuting square depends only on the two sides of the square. -/
theorem hoPullback.lift_congr {W X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {p p' : W ⟶ X}
    {q q' : W ⟶ Y} (w : p ≫ f = q ≫ g) (hp : p = p') (hq : q = q') :
    hoPullback.lift w = hoPullback.lift (a := p') (b := q') (by rw [← hp, ← hq, w]) := by
  subst hp hq
  rfl

end HigherCat
