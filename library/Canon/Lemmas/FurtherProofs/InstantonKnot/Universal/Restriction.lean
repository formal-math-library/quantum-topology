/-
The sections of a bundle as sections of a bundle over another manifold.
-/
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Restriction of sections along maps

## Main results

* `FurtherProofs.InstantonKnot.restriction`: the sections of a bundle over `M` as sections of a
  bundle over `N`, for maps of the manifolds and of the fibres.
-/

open scoped Topology
open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M V N W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The sections of a bundle over `M` as sections of a bundle over `N`, for maps of the manifolds
and of the fibres. -/
def restriction (φ : N → M) (τ : V →ₗ[ℝ] W) : (M → V) →ₗ[ℝ] N → W :=
  τ.compLeft N ∘ₗ LinearMap.funLeft ℝ V φ

end FurtherProofs.InstantonKnot
