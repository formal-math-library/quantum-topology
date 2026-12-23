/-
Balls with a Hopf link off a web.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.Web
import Canon.Manifold.Orientation.Euclidean

/-!
# Balls for a Hopf link

A Hopf link is added to a web in a ball off the web.  It consists of the zeros of two complex
functions on the ball.

## Main definitions

* `FurtherProofs.WebHomology.IsHopfBall o K φ`: the balls.
* `FurtherProofs.WebHomology.hopfFunctions`: the functions.
* `FurtherProofs.WebHomology.IsNearHopf φ ψ`: other functions with the same zeros.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Metric TopologicalSpace

noncomputable section

namespace FurtherProofs.WebHomology

open TightWeb

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]

/-- The unit ball of the chart `φ` is disjoint from the web `K`, and `φ` respects the orientation
`o`. -/
structure IsHopfBall [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) N) (K : Set N)
    (φ : OpenPartialHomeomorph N Space) : Prop where
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source
  contMDiffOn_symm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target
  preservesAt {x : Space} : x ∈ φ.target → (Manifold.Orientation.euclidean 3).PreservesAt o φ.symm x
  closedBall_subset : closedBall 0 1 ⊆ φ.target
  disjoint : Disjoint (φ.symm '' closedBall 0 1) K

/-- Two complex functions on space, the zeros of which are the two circles of the Hopf link of size
one.  Both are real and not negative on the segment that joins the circles. -/
def hopfFunctions (x : Space) : ℂ × ℂ :=
  (⟨1 / 16 - ((x 0 + 1 / 8) ^ 2 + x 1 ^ 2 + x 2 ^ 2), x 2⟩,
    ⟨(x 0 - 1 / 8) ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1 / 16, x 1⟩)

/-- The part of a chart over the open unit ball. -/
def unitPart (φ : OpenPartialHomeomorph N Space) : Opens N :=
  ⟨φ.source ∩ φ ⁻¹' ball 0 1, φ.isOpen_inter_preimage isOpen_ball⟩

/-- On the unit ball of the chart `φ` the two functions `ψ` have the same zeros as `hopfFunctions`,
and elsewhere they point to the same side. -/
def IsNearHopf (φ : OpenPartialHomeomorph N Space) (ψ : unitPart φ → ℂ × ℂ) : Prop :=
  (∀ x, (ψ x).1 = 0 ∧ (hopfFunctions (φ x)).1 = 0 ∨ 0 < ⟪(ψ x).1, (hopfFunctions (φ x)).1⟫) ∧
    ∀ x, (ψ x).2 = 0 ∧ (hopfFunctions (φ x)).2 = 0 ∨ 0 < ⟪(ψ x).2, (hopfFunctions (φ x)).2⟫

end FurtherProofs.WebHomology
