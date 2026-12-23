/-
The local orientation classes of an oriented manifold are generators.
-/
import Canon.Lemmas.Duality.Orientation
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.ChartSign

/-!
# Orientation classes are generators

Let `M` be a Hausdorff manifold of dimension `n ≠ 0` with an orientation `O` on chains
(`AlgebraicTopology.IsOrientation`).

* A chain `z` which represents the orientation at a point `x` generates the local homology
  `H_n(M, M ∖ x)`, on finite chains: no multiple `k • z` with `k ≠ 0` is homologous to zero
  relative to the complement of `x`, and every chain of degree `n` whose boundary misses `x` is
  homologous to a multiple of `z` relative to the complement of `x`.
* Every chain of degree `n` whose boundary misses a connected compact set `K` is homologous,
  relative to the complement of `K`, to a multiple of a fundamental chain of `K` (Hatcher,
  Lemma 3.27 with the remark that the sections of the orientation sheaf over a connected set are
  constant).

## Main results

* `AlgebraicTopology.isOpen_setOf_homologousRel_compl_singleton`: being homologous relative to
  the complement of a point is an open condition on the point.
* `AlgebraicTopology.IsOrientationCycleAt.eq_zero_of_homologousRel_zsmul`,
  `AlgebraicTopology.IsOrientationCycleAt.exists_homologousRel_zsmul`: the local statements for
  the orientation of a chart.
* `AlgebraicTopology.IsOrientation.eq_zero_of_homologousRel_zsmul`,
  `AlgebraicTopology.IsOrientation.exists_homologousRel_zsmul`: the local statements.
* `AlgebraicTopology.IsOrientedFundamentalChain.exists_homologousRel_zsmul`: the statement for
  connected compact sets.
-/

open CategoryTheory Simplicial Opposite Module
open scoped Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology
open FurtherProofs.RationalSurgery

section Open

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The points of a Hausdorff space which a given chain misses form an open set: the simplices of
the chain are finitely many, with compact images. -/
theorem isOpen_setOf_mem_singularChainsIn_compl_singleton [T2Space X] {n : ℕ}
    (u : singularChain X n) : IsOpen {y | u ∈ singularChainsIn X {y}ᶜ n} := by
  have h : {y | u ∈ singularChainsIn X {y}ᶜ n} =
      (⋃ σ ∈ u.support, Set.range (SingularSimplex.toMap σ))ᶜ := by
    ext y
    rw [Set.mem_ofPred_eq, mem_singularChainsIn_iff, Set.mem_compl_iff, Set.mem_iUnion₂]
    constructor
    · rintro h ⟨σ, hσ, t, ht⟩
      exact h σ hσ t ht
    · intro h σ hσ t ht
      exact h ⟨σ, hσ, t, ht⟩
  rw [h]
  exact (u.support.isCompact_biUnion fun σ _ =>
    isCompact_range (SingularSimplex.toMap σ).continuous).isClosed.isOpen_compl

/-- In a Hausdorff space, the points `y` such that two given chains are homologous relative to
the complement of `y` form an open set. -/
theorem isOpen_setOf_homologousRel_compl_singleton [T2Space X] {n : ℕ}
    (c c' : singularChain X n) : IsOpen {y | HomologousRel {y}ᶜ c c'} := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨w, u, hu, hw⟩ := hy
  exact Filter.mem_of_superset
    ((isOpen_setOf_mem_singularChainsIn_compl_singleton u).mem_nhds hu)
    fun y' hy' => ⟨w, u, hy', hw⟩

end Open

/-! ### The orientation class of a chart -/

section Chart

variable {M : Type} [TopologicalSpace M] {n : ℕ} {π : M → EuclideanSpace ℝ (Fin n)}

/-- A chain which represents the orientation at `x` is homologous, relative to the complement of
`x`, to a singular simplex which generates the local homology at `x`. -/
theorem IsOrientationCycleAt.exists_isLocalGenerator [T2Space M] (hn : n ≠ 0)
    {z : singularChain M n} {x : M} (hz : IsOrientationCycleAt π z x) :
    ∃ σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌, IsLocalGenerator x σ ∧
      HomologousRel {x}ᶜ (Finsupp.single σ (1 : ℤ)) z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hz' := hz
  obtain ⟨e, -, -, -, -, hx, he, -⟩ := hz'
  have hpe : π x ∈ e.target := he hx ▸ e.map_source hx
  have hgx : e.symm (π x) = x := by rw [← he hx, e.left_inv hx]
  obtain ⟨a, ha, t₀, w, ht₀, h₀, hw, hω, hgen, -⟩ :=
    exists_affineSimplexOn_isLocalGenerator (X := M)
      (by simp : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) e.open_target
      e.continuousOn_symm e.symm.injOn
      (fun U hU hUo => e.symm.isOpen_image_of_subset_source hUo hU) hpe
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.orientation
  rw [hgx] at hgen
  exact ⟨_, hgen, hz.homologousRel_single hx he a ha t₀ ht₀ h₀ w hw
    ((Basis.orientation_eq_iff_det_pos _ w).1 hω.symm)⟩

/-- **The local orientation class is not a torsion class.**  If a multiple `k • z` of a chain
which represents the orientation at `x` is homologous to zero relative to the complement of `x`,
then `k = 0`. -/
theorem IsOrientationCycleAt.eq_zero_of_homologousRel_zsmul [T2Space M] (hn : n ≠ 0)
    {z : singularChain M n} {x : M} (hz : IsOrientationCycleAt π z x) {k : ℤ}
    (h : HomologousRel {x}ᶜ (k • z) 0) : k = 0 := by
  obtain ⟨σ, hgen, hσ⟩ := hz.exists_isLocalGenerator hn
  refine hgen.1 k ?_
  have h1 := (hσ.zsmul k).trans h
  rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h1

/-- **The local orientation class generates the local homology.**  Every chain of degree `n`
whose boundary misses `x` is homologous, relative to the complement of `x`, to a multiple of any
chain which represents the orientation at `x`. -/
theorem IsOrientationCycleAt.exists_homologousRel_zsmul [T2Space M] (hn : n ≠ 0)
    {z : singularChain M n} {x : M} (hz : IsOrientationCycleAt π z x) (c : singularChain M n)
    (hc : singularChainBoundary M n c ∈ singularChainsIn M {x}ᶜ (n - 1)) :
    ∃ m : ℤ, HomologousRel {x}ᶜ c (m • z) := by
  obtain ⟨σ, hgen, hσ⟩ := hz.exists_isLocalGenerator hn
  obtain ⟨m, hm⟩ := hgen.2 c hc
  refine ⟨m, hm.trans ?_⟩
  have h1 := hσ.zsmul m
  rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h1

end Chart

/-! ### Orientation classes -/

variable {M : Type} [TopologicalSpace M] {n : ℕ} {O : singularChain M n → M → Prop}

namespace IsOrientation

variable {z : singularChain M n} {x : M}

/-- **The local orientation class is not a torsion class.**  If a multiple `k • z` of a chain
which represents the orientation at `x` is homologous to zero relative to the complement of `x`,
then `k = 0`. -/
theorem eq_zero_of_homologousRel_zsmul [T2Space M] (hn : n ≠ 0) (hO : IsOrientation O)
    (hz : O z x) {k : ℤ} (h : HomologousRel {x}ᶜ (k • z) 0) : k = 0 := by
  obtain ⟨e, hx, he⟩ := hO x
  exact ((he x hx z).1 hz).eq_zero_of_homologousRel_zsmul hn h

/-- **The local orientation class generates the local homology.**  Every chain of degree `n`
whose boundary misses `x` is homologous, relative to the complement of `x`, to a multiple of any
chain which represents the orientation at `x`. -/
theorem exists_homologousRel_zsmul [T2Space M] (hn : n ≠ 0) (hO : IsOrientation O) (hz : O z x)
    (c : singularChain M n)
    (hc : singularChainBoundary M n c ∈ singularChainsIn M {x}ᶜ (n - 1)) :
    ∃ m : ℤ, HomologousRel {x}ᶜ c (m • z) := by
  obtain ⟨e, hx, he⟩ := hO x
  exact ((he x hx z).1 hz).exists_homologousRel_zsmul hn c hc

end IsOrientation

namespace IsOrientedFundamentalChain

variable {K : Set M} {z : singularChain M n}

/-- **A fundamental chain of a connected compact set generates the top relative homology.**  Let
`K` be a compact preconnected subset of a Hausdorff oriented manifold of dimension `n ≠ 0`, and
`z` a fundamental chain of `K`.  Every chain of degree `n` whose boundary misses `K` is homologous
to a multiple of `z` relative to the complement of `K`. -/
theorem exists_homologousRel_zsmul [T2Space M] (hO : IsOrientation O) (hn : n ≠ 0)
    (hK : IsCompact K) (hKc : IsPreconnected K) (hz : IsOrientedFundamentalChain O K z)
    (c : singularChain M n)
    (hc : singularChainBoundary M n c ∈ singularChainsIn M Kᶜ (n - 1)) :
    ∃ m : ℤ, HomologousRel Kᶜ c (m • z) := by
  have hsub : ∀ {x : M}, x ∈ K → Kᶜ ⊆ ({x}ᶜ : Set M) := fun hx =>
    Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx)
  -- at every point of `K` the chain is a multiple of `z`
  have hloc : ∀ x ∈ K, ∃ m : ℤ, HomologousRel {x}ᶜ c (m • z) := fun x hx =>
    hO.exists_homologousRel_zsmul hn (hz.2 x hx) c (singularChainsIn_mono (hsub hx) _ hc)
  rcases K.eq_empty_or_nonempty with hK0 | ⟨x₀, hx₀⟩
  · refine ⟨0, HomologousRel.of_sub (HomologousRel.of_mem ?_)⟩
    rw [hK0, Set.compl_empty]
    exact (mem_singularChainsIn_iff _).2 fun _ _ _ => Set.mem_univ _
  obtain ⟨m₀, hm₀⟩ := hloc x₀ hx₀
  -- the multiple is locally constant, hence constant on `K`
  have hu : IsOpen {y | HomologousRel {y}ᶜ c (m₀ • z)} :=
    isOpen_setOf_homologousRel_compl_singleton _ _
  have hv : IsOpen (⋃ m ∈ ({m₀}ᶜ : Set ℤ), {y | HomologousRel {y}ᶜ c (m • z)}) :=
    isOpen_biUnion fun m _ => isOpen_setOf_homologousRel_compl_singleton _ _
  have hcov : K ⊆ {y | HomologousRel {y}ᶜ c (m₀ • z)} ∪
      ⋃ m ∈ ({m₀}ᶜ : Set ℤ), {y | HomologousRel {y}ᶜ c (m • z)} := by
    intro x hx
    obtain ⟨m, hm⟩ := hloc x hx
    by_cases hmm : m = m₀
    · exact Or.inl (hmm ▸ hm)
    · exact Or.inr (Set.mem_biUnion (show m ∈ ({m₀}ᶜ : Set ℤ) from hmm) hm)
  have hall : ∀ x ∈ K, HomologousRel {x}ᶜ c (m₀ • z) := by
    intro x hx
    rcases hcov hx with h | h
    · exact h
    · exfalso
      obtain ⟨y, hyK, hy₀, hy⟩ := hKc _ _ hu hv hcov ⟨x₀, hx₀, hm₀⟩ ⟨x, hx, h⟩
      obtain ⟨m, hm, hym⟩ := Set.mem_iUnion₂.1 hy
      have h1 : HomologousRel {y}ᶜ ((m - m₀) • z) 0 := by
        have h2 := (hy₀.symm.trans hym).sub_zero
        rwa [← sub_smul] at h2
      exact hm (sub_eq_zero.1 (hO.eq_zero_of_homologousRel_zsmul hn (hz.2 y hyK) h1))
  -- detection at the points of `K`
  refine ⟨m₀, HomologousRel.of_sub ((hO.isLocallyDetected hK).2 (m₀ • z - c) ?_ fun x hx => ?_)⟩
  · rw [map_sub, map_smul]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hz.1) hc
  · obtain ⟨w, u, hu', hw⟩ := hall x hx
    exact ⟨-w, -u, Submodule.neg_mem _ hu', by rw [map_neg, hw]; abel⟩

end IsOrientedFundamentalChain

end FurtherProofs.RationalSurgery.AlgebraicTopology
