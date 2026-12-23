/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionCompact
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.LowCells

/-!
# The homology of a complex above its dimension

The complex of finitely many singular simplices of dimension at most `n` has no homology in the
degrees above `n`: a cycle is pushed off the cells, one after the other.

## Main results

* `FurtherTheorems.StableTheory.exists_boundary_eq_realize`: the cycles above the dimension bound.
-/

open Set Function AlgebraicTopology CategoryTheory Simplicial

noncomputable section

namespace FurtherTheorems.StableTheory

variable {X : Type} [TopologicalSpace X]

/-- **A cycle of a complex in a degree above its dimension bounds.** -/
theorem exists_boundary_eq_realize {n : ℕ} (S : Finset (Cell X)) (hS : IsFaceClosed S)
    (hdim : ∀ τ ∈ S, τ.1 ≤ n) {z : singularChain (realize S) (n + 1)}
    (hz : singularChainBoundary (realize S) (n + 1) z = 0) :
    ∃ w : singularChain (realize S) (n + 2), singularChainBoundary (realize S) (n + 2) w = z := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, S.card = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing S with
  | _ N ih =>
    obtain rfl | hne := S.eq_empty_or_nonempty
    · refine ⟨0, (map_zero _).trans (Finsupp.ext fun s => ?_)⟩
      obtain ⟨τ, hτ, -⟩ := mem_realize.1 (SingularSimplex.toMap s stdSimplex.barycenter).2
      exact (Finset.notMem_empty τ hτ).elim
    obtain ⟨σ, hσ, hmax⟩ := S.exists_max_image (fun τ => τ.1) hne
    have hT := hS.isTop hσ hmax
    obtain ⟨Φ, hΦ, hΦ0⟩ := hT.exists_isOpenEmbedding
    -- the cycle is homologous to one which misses the barycentre of the cell
    let e : EuclideanSpace ℝ (Fin σ.1) ≃L[ℝ] (Fin σ.1 → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ fun _ => ℝ
    have h1 := (IsLocallyDetected.of_isOpenEmbedding (hΦ.comp e.toHomeomorph.isOpenEmbedding)
      isCompact_singleton (isLocallyDetected_of_convex isCompact_singleton
        (convex_singleton 0))).1 (n + 1) (Nat.lt_succ_of_le (hdim σ hσ)) z
          (by rw [hz]; exact Submodule.zero_mem _)
    rw [image_singleton, comp_apply, show e.toHomeomorph 0 = 0 from map_zero e] at h1
    obtain ⟨w, u, hu, hw⟩ := h1
    let d : singularChain (realize S) (n + 2) →ₗ[ℤ] singularChain (realize S) (n + 1) :=
      singularChainBoundary (realize S) (n + 2)
    have hdd : ∀ c, singularChainBoundary (realize S) (n + 1) (d c) = 0 := fun c =>
      singularChainBoundary_singularChainBoundary n c
    replace hw : d w = 0 - z - u := hw
    have hdu : singularChainBoundary (realize S) (n + 1) u = 0 := by
      rw [show u = -z - d w by rw [hw]; abel, map_sub, map_neg, hz, hdd, neg_zero, sub_zero]
    -- this cycle moves to the other cells
    let K : Set (realize S) := ⋃ s ∈ u.support, range (SingularSimplex.toMap s)
    have hK : IsCompact K := u.support.isCompact_biUnion fun s _ =>
      isCompact_range (SingularSimplex.toMap s).continuous
    have huK : u ∈ singularChainsIn (realize S) K (n + 1) :=
      (mem_singularChainsIn_iff u).2 fun s hs t => mem_iUnion₂.2 ⟨s, hs, t, rfl⟩
    obtain ⟨H, hH0, hH1, -⟩ := hT.exists_motion_erase hK fun y hy hb => by
      obtain ⟨s, hs, t, rfl⟩ := mem_iUnion₂.1 hy
      exact (mem_singularChainsIn_iff u).1 hu s hs t (Subtype.ext (hb.trans hΦ0.symm))
    let r : C(realize S, realize S) :=
      ⟨fun y => H (1, y), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    obtain ⟨w', hw'⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy
      (⟨H, hH0, fun _ => rfl⟩ : (ContinuousMap.id (realize S)).Homotopy r) u hdu
    replace hw' : d w' = singularChainPush (n + 1) r u - u :=
      hw'.trans (congrArg (singularChainPush (n + 1) r u - ·) Finsupp.mapDomain_id)
    have hS' : realize (S.erase σ) ⊆ realize S :=
      biUnion_subset_biUnion_left fun τ hτ => Finset.mem_of_mem_erase hτ
    let ι : C(realize (S.erase σ), realize S) := ⟨inclusion hS', continuous_inclusion hS'⟩
    have hι : Topology.IsEmbedding ι := Topology.IsEmbedding.inclusion hS'
    obtain ⟨v, hv⟩ := exists_singularChainPush_eq_of_isEmbedding hι
      (singularChainPush_mem_singularChainsIn (n + 1) r (S := K) (T := range ι)
        (fun y hy => ⟨⟨_, hH1 y hy⟩, rfl⟩) huK)
    have hdv : singularChainBoundary (realize (S.erase σ)) (n + 1) v = 0 :=
      singularChainPush_injective n hι.injective (by
        refine (singularChainBoundary_singularChainPush (n + 1) ι v).symm.trans ?_
        rw [hv, singularChainBoundary_singularChainPush, hdu, map_zero, map_zero])
    obtain ⟨w'', hw''⟩ := ih _ (hN ▸ Finset.card_erase_lt_of_mem hσ) (S.erase σ) (hS.erase hT)
      (fun τ hτ => hdim τ (Finset.mem_of_mem_erase hτ)) hdv rfl
    have h3 : d (singularChainPush (n + 2) ι w'') = singularChainPush (n + 1) r u :=
      (singularChainBoundary_singularChainPush (n + 2) ι w'').trans
        ((congrArg (singularChainPush (n + 1) ι) hw'').trans hv)
    refine ⟨w' - w - singularChainPush (n + 2) ι w'', ?_⟩
    show d _ = z
    rw [map_sub, map_sub, hw, hw', h3]
    abel

end FurtherTheorems.StableTheory
