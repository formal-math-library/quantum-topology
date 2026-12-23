/-
Smooth singular homology of compact smooth retracts, read on singular chains.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothCycleHomology
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.SmallFundamentalCycle

/-!
# Smooth cycles of compact manifolds

For a manifold that is a smooth retract of an open set of a normed space, a smooth cycle that is
a singular boundary is a smooth boundary, and every singular cycle is homologous to a smooth one,
both read on `AlgebraicTopology.singularChain`.  So a closed manifold has no smooth homology
above its dimension.

## Main results

* `Manifold.exists_chainBoundary_eq_of_singularChainBoundary_eq`: smooth from singular boundaries.
* `Manifold.exists_toSingularChain_homologous`: smooth representatives of singular classes.
* `Manifold.exists_isFundamentalCycle_toSingularChain`: smooth fundamental cycles.
* `Manifold.exists_chainBoundary_eq_of_finrank_lt`: no smooth homology above the dimension.
-/

open scoped Manifold ContDiff
open SingularSubdivision AlgebraicTopology

universe u

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {n k : ℕ}

/-- The singular chain underlying a smooth chain, as a chain of continuous maps. -/
theorem chainEquiv_toSingularChain (c : SmoothSimplex I M k →₀ ℤ) :
    chainEquiv (TopCat.of M) k (toSingularChain k c) = toSChain k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [toSingularChain_single, show toSChain (I := I) k (Finsupp.single σ a) =
      Finsupp.single ⟨σ.1, σ.continuous⟩ a from Finsupp.mapDomain_single]
    simp only [chainEquiv, Finsupp.domLCongr_single]
    exact congrArg (Finsupp.single · a) (ContinuousMap.ext fun x => σ.toSingular_apply x)

/-- The boundary of singular chains, as chains of continuous maps. -/
theorem chainEquiv_singularChainBoundary (w : singularChain M (k + 1)) :
    chainEquiv (TopCat.of M) k (singularChainBoundary M (k + 1) w) =
      sbdry M k (chainEquiv (TopCat.of M) (k + 1) w) :=
  chainEquiv_intBoundary (TopCat.of M) k w

variable [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : M → V}
  {U : Set V} {r : V → M} (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) (hU : IsOpen U)
  (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U) (hmem : ∀ x, ι x ∈ U) (hrι : ∀ x, r (ι x) = x)

include hι hU hr hmem hrι

/-- A smooth cycle that is the boundary of a singular chain is the boundary of a smooth one. -/
theorem exists_chainBoundary_eq_of_singularChainBoundary_eq
    {c : SmoothSimplex I M (n + 1) →₀ ℤ} {w : singularChain M (n + 2)}
    (hw : singularChainBoundary M (n + 2) w = toSingularChain (n + 1) c) :
    ∃ v, chainBoundary (n + 1) v = c :=
  exists_chainBoundary_eq_of_retraction hι hU hr hmem hrι (w := chainEquiv (TopCat.of M) (n + 2) w)
    (by rw [← chainEquiv_toSingularChain, ← hw]; exact (chainEquiv_singularChainBoundary w).symm)

/-- Every singular cycle of positive degree is homologous to a smooth cycle. -/
theorem exists_toSingularChain_homologous {z : singularChain M (n + 1)}
    (hz : singularChainBoundary M (n + 1) z = 0) :
    ∃ c : SmoothSimplex I M (n + 1) →₀ ℤ, chainBoundary n c = 0 ∧
      ∃ w, singularChainBoundary M (n + 2) w = toSingularChain (n + 1) c - z := by
  obtain ⟨c, hc, w, hw⟩ := exists_smooth_cycle_of_retraction hι hU hr hmem hrι
    (z := chainEquiv (TopCat.of M) (n + 1) z) (by
      rw [← chainEquiv_singularChainBoundary, hz, map_zero])
  refine ⟨c, hc, (chainEquiv (TopCat.of M) (n + 2)).symm w,
    (chainEquiv (TopCat.of M) (n + 1)).injective ?_⟩
  rw [chainEquiv_singularChainBoundary, LinearEquiv.apply_symm_apply, map_sub,
    chainEquiv_toSingularChain]
  exact hw

omit hι hU hr hmem hrι in
/-- A closed manifold that is a smooth retract has no smooth homology above its dimension. -/
theorem exists_chainBoundary_eq_of_finrank_lt {E₀ : Type} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
    {J : ModelWithCorners ℝ E₀ H₀} {N : Type} [TopologicalSpace N] [ChartedSpace H₀ N]
    [IsManifold J ∞ N] [T2Space N] [CompactSpace N] [BoundarylessManifold J N]
    {ι : N → V} {U : Set V} {r : V → N} (hι : ContMDiff J 𝓘(ℝ, V) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, V) J ∞ r U) (hmem : ∀ x, ι x ∈ U) (hrι : ∀ x, r (ι x) = x)
    (hn : Module.finrank ℝ E₀ < n + 1)
    {c : SmoothSimplex J N (n + 1) →₀ ℤ} (hc : chainBoundary n c = 0) :
    ∃ v, chainBoundary (n + 1) v = c := by
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨b, hb⟩ := exists_boundary_eq_of_finrank_lt (I := J) hn
    (c := toSingularChain (n + 1) c)
    (by rw [singularChainBoundary_toSingularChain, hc, map_zero])
  exact exists_chainBoundary_eq_of_singularChainBoundary_eq hι hU hr hmem hrι hb

omit hι hU hr hmem hrι in
/-- A closed oriented manifold of positive dimension that is a smooth retract has a smooth
fundamental cycle. -/
theorem exists_isFundamentalCycle_toSingularChain {E₀ : Type} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
    {J : ModelWithCorners ℝ E₀ H₀} {N : Type} [TopologicalSpace N] [ChartedSpace H₀ N]
    [IsManifold J ∞ N] [IsManifold J 1 N] [T2Space N] [CompactSpace N] [BoundarylessManifold J N]
    {ι : N → V} {U : Set V} {r : V → N} (hι : ContMDiff J 𝓘(ℝ, V) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, V) J ∞ r U) (hmem : ∀ x, ι x ∈ U) (hrι : ∀ x, r (ι x) = x)
    (o : Orientation J N) (hn : Module.finrank ℝ E₀ = n + 1) :
    ∃ c : SmoothSimplex J N (n + 1) →₀ ℤ, chainBoundary n c = 0 ∧
      IsFundamentalCycle o (toSingularChain (n + 1) c) := by
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace o hn
  obtain ⟨c, hc, w, hw⟩ :=
    exists_toSingularChain_homologous hι hU hr hmem hrι (n := n) hz.boundary_eq_zero
  refine ⟨c, hc, hz.of_boundary_eq_sub_sub ?_ (Submodule.zero_mem _) (w := -w) ?_⟩
  · rw [singularChainBoundary_toSingularChain, hc, map_zero]
    exact Submodule.zero_mem _
  · rw [map_neg, hw]
    abel

end Manifold
