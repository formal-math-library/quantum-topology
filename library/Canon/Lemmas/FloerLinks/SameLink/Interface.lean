/-
The geometric input of the maps between two drawings of one link.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FloerLinks.SameLink.Motion

/-!
# Straightenings

Two drawings of one link differ by a homeomorphism of the plane, isotopic to the identity, that
carries the one diagram onto the other, crossings and over branches included.  The geometric input
for joining them by maps is that a piecewise linear motion brings the second diagram back onto
the first, segment by segment, keeping the over branch of every crossing straight on the way.

## Main definitions

* `FloerLinks.SameLink.CrossesAt`: the parameters of a crossing on its two segments.
* `FloerLinks.SameLink.MatchesCrossings`: a homeomorphism respects crossings and over branches.
* `FloerLinks.SameLink.HasStraightenings`: the motions exist.

This file contains helper definitions only.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.SameLink

/-- The point at `s` on the over segment of the crossing is the point at `s'` on the under
segment. -/
def CrossesAt (D : DrawnDiagram) (c : Fin D.numCrossings) (s s' : ℝ) : Prop :=
  lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s =
    lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) s'

/-- The homeomorphism carries every crossing `c` of `D` to the crossing `σ c` of `D'`, and the
over branch near it into the over segment. -/
def MatchesCrossings (D D' : DrawnDiagram) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) : Prop :=
  ∀ c s s', CrossesAt D c s s' →
    g (lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s) ∈
        segment ℝ (D'.tail (D'.underEdge (σ c))) (D'.head (D'.underEdge (σ c))) ∧
      ∀ᶠ r in 𝓝 s, g (lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) r) ∈
        segment ℝ (D'.tail (D'.overEdge (σ c))) (D'.head (D'.overEdge (σ c)))

/-- If the end `g` of an isotopy of the plane carries the diagram `D` onto `D'`, crossings and
over branches included, some motion made of pushes keeps the over segments of `D'` straight at
the crossings at all stages and, after `g`, fixes the start of every segment of `D` and carries
every segment onto itself. -/
def HasStraightenings : Prop :=
  ∀ (D D' : DrawnDiagram) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings),
    (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = g x) →
    g '' diagramSupport D = diagramSupport D' → MatchesCrossings D D' g σ →
    ∃ l : List (ℝ × ℝ → ℝ × ℝ), (∀ d ∈ l, IsPush d) ∧
      (∀ j c s s', CrossesAt D' c s s' → IsStraightAt (motion (l.take j))
        (D'.tail (D'.overEdge c)) (D'.head (D'.overEdge c)) s) ∧
      ∀ e, motion l (g (D.tail e)) = D.tail e ∧
        (motion l ∘ g) '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e)

end FloerLinks.SameLink
