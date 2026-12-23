/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.TopologicalTheories.Rank.Survival.BoundaryCycle
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cycle
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Lemmas.TopManifold.RelativeFundamentalClass
import Canon.TopManifold.RelativeFundamentalClass

/-!
# Relative fundamental cycles and relative fundamental classes

A chain of a 4-manifold is a relative fundamental cycle exactly if its boundary lies in the
boundary and its class in the homology relative to the boundary is the relative fundamental class
of an orientation.

## Main results

* `FurtherTheory.Rho.isRelativeFundamentalCycle_iff_exists_class`
-/

open AlgebraicTopology Set Topology
open TopManifold TopManifold.IsRhoInvariant FarTopology.Rho

noncomputable section

namespace FurtherTheory.Rho

variable {V : Type} [TopologicalSpace V]

/-- The class of a chain modulo the boundary restricts to its class at an interior point. -/
theorem map_relChainClass_interior {z : singularChain V 4}
    (hz : singularChainBoundary V 4 z ∈ singularChainsIn V (boundary 4 V) 3)
    (x : ↥(manifoldBoundary 4 V)ᶜ) :
    (relativeHomology.map ℤ (ContinuousMap.id V) (subset_univ (manifoldBoundary 4 V))
      (subset_univ ({(x : V)}ᶜ : Set V)) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val x) 4).hom (relChainClass (manifoldBoundary 4 V) 4 z) =
      relChainClass ({(x : V)}ᶜ : Set V) 4 z := by
  have h := map_relChainClass (ContinuousMap.id V) (mapsTo_id_compl_singleton_val x) (n := 4) hz
  rwa [show singularChainPush 4 (ContinuousMap.id V) z = z from Finsupp.mapDomain_id] at h

/-- **Cycles and classes.**  A chain of a 4-manifold is a relative fundamental cycle exactly if its
boundary lies in the boundary and its class is the relative fundamental class of an orientation of
the interior. -/
theorem isRelativeFundamentalCycle_iff_exists_class [CompactSpace V] (hV : IsTopologicalManifold 4 V)
    {z : singularChain V 4} :
    IsRelativeFundamentalCycle z ↔
      singularChainBoundary V 4 z ∈ singularChainsIn V (boundary 4 V) 3 ∧
        ∃ μ : ROrientation ℤ 4 ↥(manifoldBoundary 4 V)ᶜ,
          IsRelativeFundamentalClass μ (relChainClass (manifoldBoundary 4 V) 4 z) := by
  have : T2Space V := hV.2.1
  have hcl : IsClosed (boundary 4 V) :=
    isClosed_boundary_of_forall_exists_chart fun x => hV.exists_halfSpace_chart x
  rw [isRelativeFundamentalCycle_iff]
  refine and_congr_right fun hz => ⟨fun hg => ?_, fun ⟨μ, hμ⟩ x hx => ?_⟩
  · obtain ⟨μ, hμ⟩ := exists_rOrientation_of_span_map_eq_top (R := ℤ) (B := manifoldBoundary 4 V)
      hcl (relChainClass (manifoldBoundary 4 V) 4 z) fun x => by
        rw [map_relChainClass_interior hz x]
        exact FarTopology.Rank.span_relChainClass_eq_top (hg x x.2)
    exact ⟨μ, fun x => (hμ x).symm⟩
  · have hs : boundary 4 V ⊆ {x}ᶜ := subset_compl_singleton_iff.2 hx
    refine ⟨singularChainsIn_mono hs 3 hz, fun c hc => ?_⟩
    have h := (hμ ⟨x, hx⟩).symm.trans (map_relChainClass_interior hz ⟨x, hx⟩)
    have hspan := LinearMap.span_singleton_apply_eq_top _
      (relativeHomology.bijective_map_val_compl_singleton ℤ (B := manifoldBoundary 4 V) hcl ⟨x, hx⟩
        isClosed_singleton 4).2 (μ.toFun ⟨x, hx⟩).2
    rw [h] at hspan
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1
      (hspan ▸ Submodule.mem_top : relChainClass ({x}ᶜ : Set V) 4 c ∈ _)
    have hz' := singularChainsIn_mono hs 3 hz
    refine ⟨m, homologousRel_of_relChainClass_eq (d := 3) hc ?_
      (hm.symm.trans ((int_smul_eq_zsmul _ m _).trans (relChainClass_zsmul (n := 4) hz' m).symm))⟩
    rw [map_zsmul]
    exact zsmul_mem hz' m

end FurtherTheory.Rho

end
