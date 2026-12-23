/-
Generators of a graded set have torsion.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading

/-!
# Generators of a graded set have torsion

## Main results

* `FloerTheory.AbsoluteGrading.IsGradedSet.isTorsionAt`: Generators of a graded set have torsion.
-/

open Set Function Manifold3 HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- Every class from the generator to itself has degree zero. -/
def IsTorsionAt (D : PointedDiagram) (x : D.Generator) : Prop :=
  ∀ m, D.HasDegreeDifference x x m → m = 0

/-- Between any two generators of the set there is exactly one relative degree. -/
def IsGradedSet (D : PointedDiagram) (S : Set D.Generator) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃! m, D.HasDegreeDifference x y m

/-- Generators of a graded set have torsion. -/
theorem IsGradedSet.isTorsionAt {D : PointedDiagram} {S : Set D.Generator} (h : IsGradedSet D S)
    {x : D.Generator} (hx : x ∈ S) : IsTorsionAt D x :=
  fun _ hm => (h x hx x hx).unique hm (D.hasDegreeDifference_self x)

/-- A rational degree of the generators of all pointed diagrams. -/
abbrev PointedDegree : Type 1 :=
  ∀ E : PointedDiagram, E.Generator → ℚ

end FloerTheory.AbsoluteGrading

end
