/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SmoothMaps.Immersions
import Canon.Lemmas.KTheory.SmoothMaps.Logarithms
import Canon.Lemmas.KTheory.SmoothMaps.Orientations
import Canon.Lemmas.KTheory.SmoothMaps.TubularNeighbourhoods
import Canon.Lemmas.KTheory.Spinors.Complex

/-!
# Smooth maps with a `K`-oriented normal bundle

An equivariant map of compact manifolds with a `K`-oriented normal bundle is `K`-oriented: it has an
embedding in the product of the target with a representation and a tubular neighbourhood.

## Main results

* `KTheory.SmoothMaps.exists_kOrientation_of_iso`: the orientation of the map.
-/

noncomputable section

open Bundle Function Module Set Topology Manifold Matrix
open scoped ContDiff

namespace KTheory.SmoothMaps

open EquivariantVectorBundle

/-- A finite-dimensional unitary representation has spinors. -/
theorem nonempty_spinorModule {G W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [MulAction G W] [ContinuousSMul G W]
    (hW : ∀ g : G, ∃ L : W →ₗᵢ[ℂ] W, ∀ w, L w = g • w) :
    Nonempty (SpinorModule G W fun w => ‖w‖ ^ 2) := by
  let B := stdOrthonormalBasis ℂ W
  let e : W ≃ₗ[ℂ] (Fin (finrank ℂ W) → ℂ) :=
    B.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ (Fin (finrank ℂ W) → ℂ))
  have he (w : W) : ‖w‖ ^ 2 = linesNorm (e w) := by
    rw [← B.repr.norm_map w, EuclideanSpace.norm_sq_eq]
    rfl
  refine Spinors.nonempty_spinorModule_of_unitary (e.restrictScalars ℝ) he fun g => ?_
  obtain ⟨L, hL⟩ := hW g
  have hU (w : W) : e (g • w) =
      LinearMap.toMatrix' (e.toLinearMap ∘ₗ L.toLinearMap ∘ₗ e.symm.toLinearMap) *ᵥ e w := by
    rw [LinearMap.toMatrix'_mulVec]
    exact congrArg e ((hL w).symm.trans (congrArg L (e.symm_apply_apply w).symm))
  refine ⟨_, Spinors.mem_unitaryGroup_of_linesNorm fun z => ?_, hU⟩
  obtain ⟨w, rfl⟩ := e.surjective z
  rw [← hU, ← he, ← he, ← hL, L.norm_map]

variable {k m n : ℕ} {G X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin k)) G] [LieGroup (𝓡 k) ∞ G]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [MulAction G X] [ContinuousSMul G X] [ContMDiffSMul (𝓡 k) (𝓡 m) ∞ G X]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  [IsManifold (𝓡 n) ∞ Y] [MulAction G Y] [ContinuousSMul G Y] [ContMDiffSMul (𝓡 k) (𝓡 n) ∞ G Y]
  {a b : ℕ} {S : Type} [AddCommGroup S] [Module ℝ S] [TopologicalSpace S] [IsTopologicalAddGroup S]
  [ContinuousSMul ℝ S] [T2Space S] [MulAction G S] [ContinuousSMul G S] {q : S → ℝ}

/-- **Smooth maps with a `K`-oriented normal bundle are `K`-oriented.**  Let `f` be an equivariant
map of a compact manifold `X` to a manifold `Y` and `N` a `K`-oriented vector bundle over `X` that
is stably the normal bundle of `f`: the sum of `N`, of `ℝᵃ` and of the tangent bundle of `X` is
isomorphic to the sum of the pull-back of the tangent bundle of `Y`, of `ℝᵇ` and of a
representation with spinors. Then `f` has an orientation whose normal bundle is the sum of `N` with
a representation. -/
theorem exists_kOrientation_of_iso (f : EquivariantMap G X Y) (N : KOrientedBundle G X)
    (σ : SpinorModule G S q)
    (c : Iso ((((tangent (𝓡 k) (𝓡 n) G Y).pullback f).sum (trivialBundle G X b)).sum
      (KOrientedBundle.productBundle X σ))
      ((N.toEquivariantVectorBundle.sum (trivialBundle G X a)).sum (tangent (𝓡 k) (𝓡 m) G X))) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : MulAction G F)
      (_ : ContinuousSMul G F) (τ : SpinorModule G F fun w => ‖w‖ ^ 2) (O : KOrientation f a b),
        O.normal = N.sum (.ofSpinors X τ) := by
  obtain ⟨F, _, _, _, _, _, j, hF, hj, hg, hd, hi⟩ :=
    exists_embedding (k := k) (m := m) (G := G) (M := X) isCompact_univ
  obtain ⟨W, _, _, _, _, _, J, hW, hJ, hJg, hJd, -⟩ :=
    exists_embedding (k := k) (m := n) (G := G) (M := Y) (isCompact_range f.1.continuous)
  have hr {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [MulAction G V]
      (hV : ∀ g : G, ∃ L : V →ₗᵢ[ℂ] V, ∀ w, L w = g • w) (g : G) :
      ∃ L : V →ₗᵢ[ℝ] V, ∀ w, L w = g • w :=
    let ⟨L, hL⟩ := hV g
    ⟨⟨L.toLinearMap.restrictScalars ℝ, L.norm_map⟩, hL⟩
  let _ : InnerProductSpace ℝ F := .complexToReal
  let _ : InnerProductSpace ℝ W := .complexToReal
  have hF' : (InnerProductSpace.toNormedSpace : NormedSpace ℝ F) = .complexToReal := rfl
  have hW' : (InnerProductSpace.toNormedSpace : NormedSpace ℝ W) = .complexToReal := rfl
  obtain ⟨τ⟩ := nonempty_spinorModule hF
  obtain ⟨l⟩ := exists_graphLogarithm (𝓡 k) f (hr hW) (hJ.of_le (by simp)) hJg
    (by rw [hW']; exact fun x => hJd _ ⟨x, rfl⟩)
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, τ, ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · let N' := N.sum (.ofSpinors X τ)
    have : IsEmpty (Suspended G N'.Total a) := ⟨fun v => hX.false v.1.1⟩
    let t (v : Suspended G N'.Total a) : Suspended G Y b × F := isEmptyElim v
    have ht : IsOpenEmbedding t := ⟨.of_subsingleton t, range_eq_empty t ▸ isOpen_empty⟩
    exact ⟨{ normal := N'
             Thickening := F
             form := _
             spinors := τ
             tube := ⟨⟨t, ht.continuous⟩, fun _ v => isEmptyElim v⟩
             isOpenEmbedding_tube := ht
             tube_zeroAt := fun x => isEmptyElim x }, rfl⟩
  · obtain ⟨p⟩ := exists_tubularProjection (𝓡 k) (hr hF) (hj.of_le (m := 2) ENat.LEInfty.out) hg
      (injOn_univ.1 hi) (by rw [hF']; exact fun x => hd x trivial)
    exact exists_kOrientation l p N σ τ c (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩)
      (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩) (fun _ => finrank_euclideanSpace_fin)
      fun _ => finrank_euclideanSpace_fin

end KTheory.SmoothMaps
