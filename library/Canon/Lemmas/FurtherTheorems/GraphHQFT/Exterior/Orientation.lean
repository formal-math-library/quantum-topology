/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Duality.OrientationToManifold
import Canon.Lemmas.FurtherTheory.Manifold3.BoundaryEmbedding
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.LocalSimplexFaces
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.ShortProofs.TuraevViro.Invariance.InteriorOrientation

/-!
# The orientation of an embedded manifold

A compact manifold with boundary lies in an oriented manifold of the same dimension, by an
injective continuous map that need not be smooth anywhere.  Then it has an orientation whose local
classes at inner points are those of the manifold around.

## Main results

* `FurtherTheorems.GraphHQFT.exists_orientation_push`: the orientation.
-/

open Set Function Module AlgebraicTopology TopologicalSpace Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- A chain that an injective map carries into a set lies in the preimage. -/
theorem mem_singularChainsIn_preimage {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {n : ℕ}
    {f : C(M, N)} (hf : Injective f) {c : singularChain M n} {T : Set N}
    (h : singularChainPush n f c ∈ singularChainsIn N T n) :
    c ∈ singularChainsIn M (f ⁻¹' T) n := by
  classical
  rw [mem_singularChainsIn_iff] at h ⊢
  intro σ hσ t
  have hσ' : singularSimplexMap n f σ ∈ (singularChainPush n f c).support := by
    rw [singularChainPush, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_support_of_injective (singularSimplexMap_injective n hf)]
    exact Finset.mem_image_of_mem _ hσ
  have := h _ hσ' t
  rwa [toMap_singularSimplexMap] at this

/-- The boundary of a chain that an injective map carries to a local cycle misses the point. -/
theorem singularChainBoundary_mem_of_push {n : ℕ} [NeZero n] {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) 1 N]
    {o : Manifold.Orientation (𝓡∂ n) N} {f : C(M, N)} (hf : Injective f) {w : M}
    {z : singularChain M n} (hz : Manifold.IsLocalCycleAt o (singularChainPush n f z) (f w)) :
    singularChainBoundary M n z ∈ singularChainsIn M {w}ᶜ (n - 1) := by
  obtain ⟨a, v, t₀, τ, y, u, l, hv, -, ht₀, hp, hτ, hu, hy⟩ := hz
  have h := Manifold.singularChainBoundary_mem_compl_of_local finrank_euclideanSpace_fin v hv ht₀ hp
    hτ hu hy
  rw [singularChainBoundary_singularChainPush] at h
  have e : f ⁻¹' {f w}ᶜ = {w}ᶜ := by
    ext y
    exact not_congr hf.eq_iff
  exact e ▸ mem_singularChainsIn_preimage hf h

/-- **The orientation of a manifold embedded in an oriented manifold**: the local cycles at inner
points are the chains that the embedding carries to local cycles. -/
theorem exists_orientation_push {n : ℕ} [NeZero n] {M N : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
    [IsManifold (𝓡∂ n) ∞ N] (o' : Manifold.Orientation (𝓡∂ n) N) {f : C(M, N)} (hf : Injective f)
    (hint : ∀ w, (𝓡∂ n).IsInteriorPoint w → (𝓡∂ n).IsInteriorPoint (f w)) :
    ∃ o : Manifold.Orientation (𝓡∂ n) M, ∀ w, (𝓡∂ n).IsInteriorPoint w → ∀ z : singularChain M n,
      Manifold.IsLocalCycleAt o z w ↔
        Manifold.IsLocalCycleAt o' (singularChainPush n f z) (f w) := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have h0 : n ≠ 0 := NeZero.ne n
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  have : IsManifold (𝓡∂ n) 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ n) 1 N := .of_le (n := ∞) (by simp)
  let U : Opens M := ⟨(𝓡∂ n).interior M, (𝓡∂ n).isOpen_interior hinf⟩
  let V : Opens N := ⟨(𝓡∂ n).interior N, (𝓡∂ n).isOpen_interior hinf⟩
  have hU : ∀ q : U, (𝓡∂ n).IsInteriorPoint q := fun q => q.2
  have hV : ∀ q : V, (𝓡∂ n).IsInteriorPoint q := fun q => q.2
  have : BoundarylessManifold (𝓡∂ n) U := ⟨fun {q} => hU q⟩
  have : BoundarylessManifold (𝓡∂ n) V := ⟨fun {q} => hV q⟩
  have hMt : IsTopologicalManifold n M := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace n) x, mem_chart_source _ x⟩
  have hNt : IsTopologicalManifold n N := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace n) x, mem_chart_source _ x⟩
  have : LocallyConnectedSpace (EuclideanHalfSpace n) := by
    have hc : Convex ℝ {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} :=
      convex_halfSpace_ge (f := fun v : EuclideanSpace ℝ (Fin n) => v 0)
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    have := hc.locallyPathConnectedSpace
    exact inferInstanceAs (LocallyConnectedSpace {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0})
  have : LocallyConnectedSpace U := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace n) U
  -- the map of the interiors is an open embedding
  let φ : C(U, V) := ⟨fun q => ⟨f q, hint q q.2⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hφ : IsOpenEmbedding φ := by
    refine FurtherTheory.isOpenEmbedding_of_mapsTo_boundary (hMt.of_isOpen U.2) (hNt.of_isOpen V.2)
      φ.continuous (fun a b h => Subtype.ext (hf (congrArg Subtype.val h))) fun x hx => ?_
    have h := (mem_boundary_iff_of_isOpenEmbedding U.2.isOpenEmbedding_subtypeVal x).2 hx
    rw [boundary_eq_modelBoundary] at h
    exact absurd (hU x) (disjoint_right.1 (𝓡∂ n).disjoint_interior_boundary h)
  have hO := (Manifold.isOrientation_isLocalCycleAt (o'.restrictOpens V) hn h0 hV).pullback
    hφ.isLocalHomeomorph
  obtain ⟨oU, hoU⟩ := Manifold.exists_orientation_isLocalCycleAt_iff (I := 𝓡∂ n) hn h0 hO
  obtain ⟨o, ho⟩ := ShortProofs.TVInvariance.exists_orientation_of_interior U rfl oU
  have hres : o.restrictOpens U = oU := Manifold.Orientation.ext ho
  refine ⟨o, fun w hw => ?_⟩
  -- a chain in the interior
  obtain ⟨S, hS, c, -, hc⟩ := hO.exists_nhds ⟨w, hw⟩
  have hcw := hc _ (mem_of_mem_nhds hS)
  obtain ⟨T, -, hwT, -, c', -, hcc, hc'⟩ := id hcw
  have hpush := (hc'.of_homologousRel (by
    have := hcc.symm.singularChainPush_compl hφ.injective
    rwa [image_singleton] at this)).push hn (x := φ ⟨w, hw⟩) ⟨Subtype.val, continuous_subtype_val⟩
    (hV _) (hint w hw) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (o'.restrictOpens_preserves V) _)
    (fun a ha => Subtype.ext ha)
  have hMc := (hres.symm ▸ (hoU _ _).1 hcw).push hn
    (x := (⟨w, hw⟩ : U)) ⟨Subtype.val, continuous_subtype_val⟩ (hU _) hw
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (o.restrictOpens_preserves U) _)
    (fun a ha => Subtype.ext ha)
  rw [← singularChainPush_comp] at hpush
  change Manifold.IsLocalCycleAt o (singularChainPush n _ c) w at hMc
  set b := singularChainPush n (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)) c
  have hb : Manifold.IsLocalCycleAt o' (singularChainPush n f b) (f w) := by
    rw [← singularChainPush_comp]
    exact hpush
  have move : ∀ {z z' : singularChain M n}, HomologousRel {w}ᶜ z z' →
      HomologousRel {f w}ᶜ (singularChainPush n f z) (singularChainPush n f z') := fun h => by
    have := h.singularChainPush_compl hf
    rwa [image_singleton] at this
  refine fun z => ⟨fun hz => hb.of_homologousRel (move (hMc.homologousRel hn hw hz)), fun hz => ?_⟩
  have hbd := singularChainBoundary_mem_of_push hf hz
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h0
  obtain ⟨m, hm⟩ := hMc.exists_homologousRel_zsmul hn hw hbd
  have h := (move hm).trans (hz.homologousRel hn (hint w hw) hb)
  rw [map_zsmul] at h
  obtain rfl : m = 1 := by
    by_contra hne
    refine hb.zsmul_not_homologousRel_zero hn (hint w hw) (N := m - 1) (sub_ne_zero.2 hne) ?_
    have := h.symm.sub_zero
    rwa [sub_smul, one_smul]
  rw [one_smul] at hm
  exact hMc.of_homologousRel hm

end FurtherTheorems.GraphHQFT

end
