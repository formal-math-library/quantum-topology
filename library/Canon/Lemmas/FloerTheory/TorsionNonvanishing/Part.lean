/-
The parts of the generators of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws

/-!
# Parts of torsion generators

The part of a generator is the set of those that have a degree over it.  At a torsion generator
(`FloerTheory.AbsoluteGrading.IsTorsionAt`) the degree is single valued on the part: it is a graded
set.  This says the generators of one torsion structure with no manifold.

## Main definitions

* `FloerTheory.TorsionNonvanishing.part`: the generators that have a degree over one.

## Main results

* `FloerTheory.TorsionNonvanishing.isGradedSet_part`: a torsion part is graded.
-/

open FloerAnalysis FloerTheory.AbsoluteGrading

namespace FloerTheory.TorsionNonvanishing

/-- The part of a generator: those that have a degree over it. -/
def part (D : PointedDiagram) (x : D.Generator) : Set D.Generator :=
  {y | ∃ m, D.HasDegreeDifference x y m}

/-- The part of a torsion generator has one degree between any two of its members. -/
theorem isGradedSet_part {D : PointedDiagram} {x : D.Generator} (hx : IsTorsionAt D x) :
    IsGradedSet D (part D x) := by
  rintro y ⟨m, hm⟩ y' ⟨m', hm'⟩
  refine ⟨-m + m', hm.symm.trans hm', fun n hn => ?_⟩
  have := hx _ ((hm.trans hn).trans hm'.symm)
  omega

end FloerTheory.TorsionNonvanishing
