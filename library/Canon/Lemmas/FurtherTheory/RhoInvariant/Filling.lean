/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.Independence

/-!
# Bounding manifolds with a given boundary cycle

A 4-manifold that gives the rho invariant of its boundary has, for every fundamental cycle of the
boundary, a relative fundamental cycle with that boundary and the same signatures.

## Main results

* `FurtherTheory.Rho.exists_filling`: the filling and its cycles.
-/

open AlgebraicTopology Set Topology
open GroupRing TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo FarTopology.Rho
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Rho

/-- A chain in the boundary does not matter for a relative fundamental cycle. -/
theorem isRelativeFundamentalCycle_sub {V : Type} [TopologicalSpace V] {z b : singularChain V 4}
    (hz : IsRelativeFundamentalCycle z) (hb : b ∈ singularChainsIn V (boundary 4 V) 4) :
    IsRelativeFundamentalCycle (z - b) := by
  obtain ⟨hd, hg⟩ := isRelativeFundamentalCycle_iff.1 hz
  have hb' : singularChainBoundary V 4 b ∈ singularChainsIn V (boundary 4 V) 3 :=
    singularChainBoundary_mem_singularChainsIn (n := 4) hb
  have hd' : singularChainBoundary V 4 (z - b) ∈ singularChainsIn V (boundary 4 V) 3 := by
    rw [map_sub]
    exact sub_mem hd hb'
  refine isRelativeFundamentalCycle_iff.2 ⟨hd', fun v hv => ?_⟩
  have hs : boundary 4 V ⊆ {v}ᶜ := subset_compl_singleton_iff.2 hv
  refine (hg v hv).of_homologousRel (HomologousRel.of_sub (HomologousRel.of_mem ?_))
    (singularChainsIn_mono hs 3 hd')
  rw [sub_sub_cancel_left]
  exact neg_mem (singularChainsIn_mono hs 4 hb)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {x : M} {Γ : Type} [Group Γ]
  {φ : FundamentalGroup M x →* Γ} {r : ℝ}

/-- **A filling with a given boundary cycle.** -/
theorem exists_filling (H : IsRhoInvariant o φ r) :
    ∃ (V : Type) (_ : TopologicalSpace V) (i : C(M, V)) (a : singularCochain V Γ 1) (s s₀ : ℝ),
      Group.IsPolyTorsionFreeAbelian Γ ∧ IsTopologicalManifold 4 V ∧ CompactSpace V ∧
      IsEmbedding i ∧ range i = boundary 4 V ∧ IsGroupCocycle a ∧
      InducesHom (pullCochain i a) x φ ∧ r = s - s₀ ∧
      ∀ zM, Manifold.IsFundamentalCycle o zM → ∃ z : singularChain V 4,
        IsRelativeFundamentalCycle z ∧ singularChainBoundary V 4 z = singularChainPush 3 i zM ∧
          HasPairingSignature (cocyclePairing a z (range i)) s ∧
            HasPairingSignature (cocyclePairing (fun _ => (1 : Unit)) z (range i)) s₀ := by
  obtain ⟨hMc, V, _, i, zM, z, b, a, hV, _, hi, hr, hzM, hz, hb, hd, ha, hx, s, s₀, hs, hs₀, e⟩ := H
  have := hV.t2Space
  have := hV.1
  have := compactSpace_of_range_eq_boundary (n := 3) hV hi hr
  have : T2Space M := hi.t2Space
  refine ⟨V, inferInstance, i, a, s, s₀, hs.1, hV, ‹_›, hi, hr, ha, hx, e, fun zM' hzM' => ?_⟩
  obtain ⟨w, hw⟩ := hzM'.exists_boundary_eq_sub hzM
  have hb' : b + singularChainPush 4 i w ∈ singularChainsIn V (boundary 4 V) 4 := add_mem hb
    (singularChainPush_mem_singularChainsIn_of_forall 4 i (fun m => hr ▸ mem_range_self m) w)
  let _ := TopologicalSpace.metrizableSpaceMetric V
  have key : ∀ {G : Type} [Group G] (hG : Group.IsPolyTorsionFreeAbelian G)
      {a : singularCochain V G 1} (ha : IsGroupCocycle a) {t : ℝ}, IsEquivariantL2Signature a z t →
      HasPairingSignature (cocyclePairing a (z - (b + singularChainPush 4 i w)) (range i)) t := by
    intro G _ hG a ha t ht
    have := uniqueProds_of_isPolyTorsionFreeAbelian hG
    rw [hr, cocyclePairing_sub_chain hb']
    exact (isEquivariantL2Signature_iff hV hG ha hz.1 (cocyclePairing_symm ha hz.1)).1 ht
  refine ⟨_, isRelativeFundamentalCycle_sub hz hb', ?_, key hs.1 ha hs,
    key hs₀.1 (fun _ => rfl) hs₀⟩
  have e : singularChainBoundary V 4 z =
      singularChainPush 3 i zM + singularChainBoundary V 4 b := hd
  rw [map_sub, map_add, singularChainBoundary_singularChainPush, hw, map_sub, e]
  abel

end FurtherTheory.Rho

end
