import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.Manifold.OrientationAtlas

/-!
# The fundamental class as a generator

At an interior point `x` of an oriented manifold of positive dimension a chain which represents
the orientation at `x` generates the chains with boundary off `x`, up to homology relative to the
complement of `x`.  On a closed manifold this makes the fundamental cycles one homology class,
and on a connected one this class generates the homology in the dimension of the manifold.

## Main results

* `FurtherProofs.DInvariant.Manifold.IsLocalCycleAt.exists_homologousRel_zsmul`: generation at a
  point.
* `FurtherProofs.DInvariant.Manifold.isFundamentalCycle_iff_homologous`: on a closed manifold with
  a fundamental cycle `z`, the fundamental cycles are the cycles homologous to `z`.
* `FurtherProofs.DInvariant.Manifold.IsFundamentalCycle.exists_boundary_eq_sub_zsmul`: on a
  connected closed manifold every cycle in the dimension of the manifold is homologous to a multiple
  of a fundamental cycle. -/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology

open scoped Manifold Topology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

open FurtherProofs.DInvariant

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {o : Manifold.Orientation I M}

/-- **Generation at a point.**  If `z` represents the orientation at the interior point `x` of a
manifold of dimension `d + 1`, then every chain of that degree with boundary off `x` is
homologous relative to the complement of `x` to a multiple of `z`. -/
theorem IsLocalCycleAt.exists_homologousRel_zsmul {d : ℕ} (hE : finrank ℝ E = d + 1)
    {z : singularChain M (d + 1)} {x : M} (hx : I.IsInteriorPoint x) (hz : IsLocalCycleAt o z x)
    {c : singularChain M (d + 1)}
    (hc : singularChainBoundary M (d + 1) c ∈ singularChainsIn M {x}ᶜ d) :
    ∃ m : ℤ, HomologousRel {x}ᶜ (m • z) c := by
  have hq : extChartAt I x x ∈ interior (extChartAt I x).target :=
    extChartAt_mem_interior_target (mem_extChartAt_source x) hx
  obtain ⟨a, ha, t₀, w, ht₀, haff, hw, hωw, hgen, -⟩ :=
    exists_affineSimplexOn_isLocalGenerator hE isOpen_interior
      (continuousOn_extChartAt_symm_interior (I := I) x) (injOn_extChartAt_symm_interior x)
      (fun U hU hUo => isOpen_extChartAt_symm_image x hU hUo) hq
      (finBasisOfFinrankEq ℝ E hE).orientation
  obtain ⟨s, hs, hrep⟩ := exists_chartRep o (Nat.succ_ne_zero d) hE hE isOpen_interior
    (continuousOn_extChartAt_symm_interior (I := I) x) (injOn_extChartAt_symm_interior x)
    (fun U hU hUo => isOpen_extChartAt_symm_image x hU hUo) hq
    (finBasisOfFinrankEq ℝ E hE).orientation
  have hloc := hrep.isLocalCycleAt (isOpen_interior.mem_nhds hq)
    (injOn_extChartAt_symm_interior x) a ha t₀ ht₀ haff w hw hωw
  rw [(extChartAt I x).left_inv (mem_extChartAt_source x)] at hloc hgen
  obtain ⟨m, hm⟩ := hgen.2 c hc
  refine ⟨m * s, (((IsLocalCycleAt.homologousRel hE hx hloc hz).zsmul (m * s)).symm.trans ?_)⟩
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [Finsupp.smul_single, smul_eq_mul, mul_assoc, hs2, mul_one]
  exact hm.symm

/-- **The fundamental cycles of a closed manifold form one homology class.**  For a fundamental
cycle `z`, a chain is a fundamental cycle exactly when it is a cycle and differs from `z` by a
boundary. -/
theorem isFundamentalCycle_iff_homologous [CompactSpace M] [BoundarylessManifold I M] {n : ℕ}
    {z z' : singularChain M n} (hz : IsFundamentalCycle o z) :
    IsFundamentalCycle o z' ↔ singularChainBoundary M n z' = 0 ∧
      ∃ c : singularChain M (n + 1), singularChainBoundary M (n + 1) c = z' - z := by
  refine ⟨fun h => ⟨h.boundary_eq_zero, hz.exists_boundary_eq_sub h⟩, ?_⟩
  rintro ⟨-, c, hc⟩
  simpa using hz.add_singularChainBoundary c hc.symm

/-- **A fundamental cycle generates the top homology of a connected closed manifold.**  Every
cycle of degree `d + 1` of a connected closed manifold of that dimension differs from a multiple
of a fundamental cycle by a boundary. -/
theorem IsFundamentalCycle.exists_boundary_eq_sub_zsmul [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold I M] {d : ℕ} {z c : singularChain M (d + 1)}
    (hz : IsFundamentalCycle o z) (hc : singularChainBoundary M (d + 1) c = 0) :
    ∃ (m : ℤ) (w : singularChain M (d + 1 + 1)),
      singularChainBoundary M (d + 1 + 1) w = c - m • z := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hint : ∀ y : M, I.IsInteriorPoint y := fun y => BoundarylessManifold.isInteriorPoint
  have hzx : IsLocalCycleAt o z x := hz.2.2 x (hint x)
  obtain ⟨m, hm⟩ := hzx.exists_homologousRel_zsmul hz.1 (hint x) (c := c) (by
    rw [hc]
    exact Submodule.zero_mem _)
  -- `c - (m - 1) z` is a cycle which represents the orientation at `x`, hence everywhere
  have hb : singularChainBoundary M (d + 1) (c - (m - 1) • z) = 0 := by
    rw [map_sub, map_zsmul, hc, hz.boundary_eq_zero, smul_zero, sub_zero]
  have hx : IsLocalCycleAt o (c - (m - 1) • z) x := by
    refine hzx.of_homologousRel ?_
    have h := hm.add (HomologousRel.refl {x}ᶜ (-((m - 1) • z)))
    rwa [show m • z + -((m - 1) • z) = z by module, ← sub_eq_add_neg] at h
  have hfund : IsFundamentalCycle o (c - (m - 1) • z) := by
    refine ⟨hz.1, ?_, fun y _ => ?_⟩
    · rw [hb]
      exact Submodule.zero_mem _
    · refine IsLocalCycleAt.of_isPreconnected hz.1 isOpen_univ isPreconnected_univ
        (fun p _ => hint p) ?_ (Set.mem_univ x) (Set.mem_univ y) hx
      rw [hb]
      exact Submodule.zero_mem _
  obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hfund
  refine ⟨m, w, ?_⟩
  rw [hw]
  module

end FurtherProofs.DInvariant.Manifold
