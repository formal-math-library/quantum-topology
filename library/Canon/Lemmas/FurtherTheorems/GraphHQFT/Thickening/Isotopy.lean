/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.ThickChart
import Mathlib.Topology.UnitInterval

/-!
# Isotopies of cobordisms

An injective homotopy of a cobordism that starts at the identity and keeps the boundary consists of
homeomorphisms.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.isHomeomorph_of_isotopy`.
-/

open Set Function Topology TopManifold
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

variable {W : HQFT.Cobordism.{0} 2}

/-- **Injective homotopies of the identity that keep the boundary consist of homeomorphisms.** -/
theorem isHomeomorph_of_isotopy {G : I → W.W → W.W} (hG : Continuous fun p : I × W.W => G p.1 p.2)
    (hi : ∀ u, Injective (G u)) (h₀ : ∀ w, G 0 w = w)
    (hb : ∀ u, MapsTo (G u) ((𝓡∂ (2 + 1)).boundary W.W) ((𝓡∂ (2 + 1)).boundary W.W)) (u : I) :
    IsHomeomorph (G u) := by
  have hW := isTopologicalManifold_cobordism W
  have hc : Continuous (G u) := hG.comp (f := fun w => (u, w)) (by fun_prop)
  have he : IsOpenEmbedding (G u) :=
    FurtherTheory.isOpenEmbedding_of_mapsTo_boundary hW hW hc (hi u) fun x hx => by
      rw [boundary_eq_modelBoundary] at hx ⊢
      exact hb u hx
  have hcl : IsClopen (range (G u)) := ⟨(isCompact_range hc).isClosed, he.isOpen_range⟩
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨he.isEmbedding, fun w => ?_⟩
  have hp : IsPreconnected (range fun v => G v w) :=
    isPreconnected_range (hG.comp (f := fun v => (v, w)) (by fun_prop))
  exact hcl.connectedComponent_subset (mem_range_self w)
    (hp.subset_connectedComponent (mem_range_self u) ⟨0, h₀ w⟩)

end FurtherTheorems.GraphHQFT.Thickening

end
