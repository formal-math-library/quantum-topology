/-
Functions on the regions of a winding which jump along arcs.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Translate
import Canon.Lemmas.FloerAnalysis.CLS.Basic

/-!
# Functions with arcs of jumps

The domain of a class, less its value at the base point, and a periodic domain are functions on
the regions of a winding that jump across each circle along an arc, from the end `s` to the end
`t`, whose span is the number of jumps.  The estimates of the index depend only on the spans and
on the levels of the ends in the dual bands.

## Main definitions

* `FloerTheory.TorsionNonvanishing.WindFrame.IsArcFunction`: such a function.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsBoundedPoint`: a point at a bounded level.
-/

open scoped Manifold ContDiff Topology Real
open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- The function `g` is zero at the base point, constant on the regions of the lower circles and
`γ`, and jumps across the circles along the arcs from `sa` to `ta` and from `sb` to `tb`, of span
at most `L`. -/
structure IsArcFunction (γ : Fin d → Circle → X) (g : X → ℤ) (sa ta sb tb : Fin d → ℝ) (L : ℝ) :
    Prop where
  /-- It is zero at the base point. -/
  apply_z : g F.z = 0
  /-- It is constant on the regions. -/
  eq_of_mem_component : ∀ p ∈ (circleSet F.lower ∪ circleSet γ)ᶜ,
    ∀ q ∈ connectedComponentIn (circleSet F.lower ∪ circleSet γ)ᶜ p, g q = g p
  /-- The jumps across the lower circles. -/
  hasJump_lower : ∀ j θ, F.lower j (Circle.exp θ) ∉ circleSet γ →
    HasJump g (F.lower j) θ (crossCount θ (sa j) (ta j))
  /-- The jumps across the other circles. -/
  hasJump_upper : ∀ j θ, γ j (Circle.exp θ) ∉ circleSet F.lower →
    HasJump g (γ j) θ (crossCount θ (sb j) (tb j))
  /-- The arcs of the lower circles are short. -/
  abs_lower_le : ∀ j, |ta j - sa j| ≤ L
  /-- The arcs of the other circles are short. -/
  abs_upper_le : ∀ j, |tb j - sb j| ≤ L

/-- If the point `p` is on the wound angle in the dual band of a direction of `A`, its level has
absolute value at most `B`. -/
def IsBoundedPoint (A : Finset (Fin k)) (n : ℤ) (h : Fin d → ℝ → ℝ) (B : ℕ) (p : X) : Prop :=
  ∀ i ∈ A, ∀ t : ℝ, |t| < 39 / 40 → p = F.dual i (F.windAngle n h i t, t) → |turns n t| ≤ B

end FloerTheory.TorsionNonvanishing.WindFrame
