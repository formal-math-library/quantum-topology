/-
The image of a pointed diagram in the proofs and the official diffeomorphisms of pointed diagrams.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward

/-!
# The image of a pointed diagram

The proofs carry a pointed Heegaard diagram along an orientation preserving diffeomorphism `e` of
its surface, `FloerAnalysis.PointedDiagram.pushforward`. Officially `e` is a diffeomorphism between
two pointed diagrams if it carries the circles and the basepoints of the first to those of the
second, `FloerAnalysis.PointedDiagram.IsPointedDiffeomorphism`. So a diagram is the image of the
first one in the official sense exactly if it has the circles and the basepoints of the diagram of
the proofs, up to their numbering and the parametrisation of the circles.

## Main statements

* `Published2.Links.FloerAnalysis.isPointedDiffeomorphism_iff_pushforward`
-/

open scoped Manifold ContDiff
open Set FloerAnalysis

namespace Published2.Links.FloerAnalysis

variable (D D' : PointedDiagram) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)

/-- **The image of a pointed diagram**: a diffeomorphism `e` of the surfaces is officially one from
the pointed diagram `D` to the pointed diagram `D'` exactly if it preserves orientation and the
image of `D` under `e` in the proofs has the lower circles, the upper circles and the basepoints of
`D'`. -/
theorem isPointedDiffeomorphism_iff_pushforward :
    D.IsPointedDiffeomorphism D' e ↔
      ∃ he : IsOrientationPreservingOn e univ,
        range (range ∘ (D.pushforward e he).lower) = range (range ∘ D'.lower) ∧
        range (range ∘ (D.pushforward e he).upper) = range (range ∘ D'.upper) ∧
        range (D.pushforward e he).w = range D'.w := by
  rw [PointedDiagram.IsPointedDiffeomorphism, ← range_comp]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩

end Published2.Links.FloerAnalysis
