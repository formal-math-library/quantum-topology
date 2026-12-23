/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.StolzTeichner.CohomologyRing
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# Mapping spaces of compactly generated Hausdorff spaces

The space of functions in the definition of function ring spectra is that of continuous maps with
the compact-open topology if the source is a compactly generated Hausdorff space.

## Main definitions

* `FurtherNotions.FunctionRing.homeomorphContinuousMap`
-/

open FurtherTheory Topology

noncomputable section

namespace FurtherNotions.FunctionRing

variable (L X : Type) [TopologicalSpace L] [TopologicalSpace X] [T2Space L]
  [CompactlyGeneratedSpace L]

/-- On a compactly generated Hausdorff space `L` the maps that are continuous along maps from
compact Hausdorff spaces are the continuous maps, with the compact-open topology. -/
def homeomorphContinuousMap : MapSpace L X ≃ₜ C(L, X) where
  toFun f := ⟨f, continuous_from_compactlyGeneratedSpace _ fun K _ _ _ p hp =>
    f.prop (i := .of K) ⟨p, hp⟩⟩
  invFun f := ⟨f, f.continuous.continuousGeneratedBy⟩
  continuous_toFun := by
    rw [ContinuousMap.compactOpen_eq_iInf_induced]
    refine continuous_iInf_rng.2 fun K => continuous_iInf_rng.2 fun hK =>
      continuous_induced_rng.2 ?_
    have := isCompact_iff_compactSpace.1 hK
    exact ContinuousMap.continuous_of_continuous_uncurry _ (MapSpace.continuous_iff.1 continuous_id
      (K := .of K) ⟨Subtype.val, continuous_subtype_val⟩)
  continuous_invFun := MapSpace.continuous_iff.2 fun p =>
    ContinuousMap.continuous_uncurry_of_continuous ⟨_, ContinuousMap.continuous_precomp p⟩

end FurtherNotions.FunctionRing
