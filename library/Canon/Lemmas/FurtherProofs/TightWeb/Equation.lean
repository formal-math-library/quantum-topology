/-
Webs without vertices have equations.
-/
import Canon.Lemmas.Knot.TubeEquation
import Canon.Lemmas.FurtherProofs.TightWeb.Link

/-!
# The equation of a link

A web without vertices in an oriented closed 3-manifold is a link, and links have equations.

## Main results

* `FurtherProofs.TightWeb.IsWeb.exists_isEquationSystem`
-/

open Manifold
open scoped ContDiff

namespace FurtherProofs.TightWeb

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace Space N]
  [IsManifold (𝓡 3) ∞ N]

/-- **A web without vertices** has an equation in a neighbourhood. -/
theorem IsWeb.exists_isEquationSystem {L : Set N} (h : IsWeb L ∅) (o : Orientation (𝓡 3) N) :
    ∃ (O : Set N) (g : N → ℂ), L ⊆ O ∧ IsEquationSystem (𝓡 3) L (fun _ : Unit => O) fun _ => g := by
  obtain ⟨K, hK⟩ := h.exists_link
  exact hK ▸ K.exists_isEquationSystem o

end FurtherProofs.TightWeb
