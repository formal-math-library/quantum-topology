/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Tracks of a map

A map of a space to itself that is the end of a homotopy from the identity moves every point along a
path, its track.  Up to homotopy the tracks move the paths of the space to their images.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsTrack`: classes of paths that may be those of the tracks.
* `FurtherTheorems.GraphHQFT.trackPath`: the track of a point in a homotopy.
-/

open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {S : Type*} [TopologicalSpace S]

/-- **Tracks** of a map: a class of paths from every point to its image, along which paths are moved
to their images. -/
def IsTrack (h : C(S, S)) (δ : ∀ q, Path.Homotopic.Quotient q (h q)) : Prop :=
  ∀ ⦃a b : S⦄ (p : Path a b), (Path.Homotopic.Quotient.mk p).trans (δ b) =
    (δ a).trans (Path.Homotopic.Quotient.mk (p.map h.continuous))

/-- The track of a point in a homotopy from the identity to a map. -/
def trackPath {h : C(S, S)} (H : (ContinuousMap.id S).Homotopy h) (q : S) : Path q (h q) where
  toFun t := H (t, q)
  continuous_toFun := H.continuous.comp (Continuous.prodMk_left q)
  source' := H.apply_zero q
  target' := H.apply_one q

end FurtherTheorems.GraphHQFT

end
