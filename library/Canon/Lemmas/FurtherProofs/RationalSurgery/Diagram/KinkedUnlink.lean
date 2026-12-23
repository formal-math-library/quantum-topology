/-
The one-crossing diagram of a trivial link and its skein triple.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.PresentsNatural

/-!
# The kink: a skein triple of diagrams of trivial links

The trivial link with `n + 1` components has a diagram with one positive crossing, the figure
eight in its first component.  Changing the crossing gives a diagram of the same link, and
smoothing it gives the diagram without crossings of the trivial link with `n + 2` components.
These three diagrams form a skein triple; it is the triple that computes the value of a skein
invariant on the trivial links.

## Main definitions and results

* `Diagram.kinkedUnlinkDiagram n`: the plane diagram with one crossing of the trivial link.
* `Diagram.kinkCode n`, `Diagram.kinkOrientation n`: its oriented code.
* `Diagram.PD.IsDiagramOfSphere.of_equivalent`: a diagram of a link in the 3-sphere is a diagram
  of every equivalent oriented link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram
open FurtherProofs.RationalSurgery

namespace PD

open scoped Manifold

/-! ### Diagrams of links in the 3-sphere -/

/-- A diagram of a link in the 3-sphere is a diagram of every equivalent oriented link. -/
theorem IsDiagramOfSphere.of_equivalent {k : ℕ} {P : PD} {o : P.Orientation}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (hK : K.Equivalent K') : P.IsDiagramOfSphere o K' := by
  obtain ⟨σ, hσ⟩ := hK
  obtain ⟨L, h1, h2⟩ := h
  exact IsDiagramOfSphere.of_isotopic ⟨L.reindex σ, h1.reindex σ, h2.reindex σ⟩ hσ

end PD

end FurtherProofs.RationalSurgery.Diagram
