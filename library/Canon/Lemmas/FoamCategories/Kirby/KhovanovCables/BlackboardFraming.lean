/-
The framings of tangle diagrams without ends as linking numbers with push-offs.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.LinkFraming
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.RibbonCable

/-!
# Framings of diagrams as linking numbers

The framing of a component of a framed tangle diagram without ends is the linking number of the
component with its push-off beside it in the plane of projection.

## Main results

* `FoamCat.FramedTangle.IsDiagramOf.exists_framing_eq`: the framing as a linking number.
-/

open Diagram
open scoped Manifold Topology

noncomputable section

namespace FoamCat.FramedTangle

variable {r : ℕ} {T : FramedTangle r [] []}

/-- **The framing of a component as a linking number.**  A link that `T` draws can be moved, by an
isotopy, to one that projects to the picture `T`.  For every narrow ribbon tube of the moved link,
whose parallels lie beside the link in the plane of projection, the framing of each component is its
linking number with its parallel; and there are such tubes. -/
theorem IsDiagramOf.exists_framing_eq {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}
    (hT : T.IsDiagramOf L) : ∃ L', L.IsotopicB L' ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ τ : Knot.Tube L', τ.IsRibbon ε) ∧ ∀ τ : Knot.Tube L', τ.IsRibbon ε →
        ∀ i, (τ.corePair i).linkingNumber 0 1 = T.framing i := by
  obtain ⟨o, D, comp, par, hm, ⟨L', hL, hD⟩, hc⟩ := hT
  refine ⟨L', hL, ?_⟩
  filter_upwards [Knot.eventually_exists_isRibbon hD.deriv_horizontal,
    Knot.Tube.IsRibbon.eventually_linkingNumber_corePair hD] with ε hτ hlk
  exact ⟨hτ, fun τ h i => (hlk τ h i).trans (T.finsum_overCrossings_eq_framing hm hc i)⟩

end FoamCat.FramedTangle

end
