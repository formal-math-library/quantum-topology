/-
The change of a degree under the stabilisations next to the basepoint.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws

/-!
# The gap of a stabilisation

A degree of generators may change by a number under the stabilisations of a diagram next to its
basepoint.

## Main definitions

* `FloerTheory.AbsoluteGrading.HasStabilisationGap δ E x g`: at every generator over `x` of every
  stabilisation next to a basepoint the degree is higher by `g`.
-/

open Set FloerAnalysis

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- Every stabilisation of `E` next to a basepoint has at the generators over `x` a degree higher
by `g` than that of `x`. -/
def HasStabilisationGap (δ : PointedDegree) (E : PointedDiagram) (x : E.Generator) (g : ℚ) :
    Prop :=
  ∀ (E' : PointedDiagram) (p : E.Surface) (f : OpenPartialHomeomorph E.Surface E'.Surface),
    PointedDiagram.IsStabilisationMap E E' p f → f '' range E.w = range E'.w →
    (∃ m, p ∈ connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m)) →
    ∀ y : E'.Generator,
      (∀ a ∈ SymmetricProductSpace.points x.1, f a ∈ SymmetricProductSpace.points y.1) →
      δ E' y - δ E x = g

end FloerTheory.AbsoluteGrading

end
