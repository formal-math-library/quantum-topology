/-
Cocycles with compact support in a convex chart of an oriented manifold.
-/
import Canon.Lemmas.Duality.CompactSupport
import Canon.Lemmas.Duality.OrientationSmall
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.ConvexChartHomology
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.OrientationGenerator

/-!
# The cohomology with compact supports of a convex chart

Let `M` be a Hausdorff manifold of dimension `n` with an orientation `O` on chains
(`AlgebraicTopology.IsOrientation`), and let `W` be an open subset of `M` which a function `f` to
`ℝⁿ` maps by an open embedding onto a convex set, for instance an open subset of the source of a
chart with convex image.  The rational cohomology with compact supports in `W` vanishes off the
degree `n`, and for `n ≠ 0` it is `ℚ` in the degree `n`, by the evaluation on fundamental chains:

* in a degree `q ≠ n` every rational cocycle with compact support in `W` is the coboundary of a
  cochain with compact support in `W`
  (`AlgebraicTopology.Oriented.compactSupportCocycles_le_compactSupportCoboundaries_of_isOpenEmbedding`);
* a rational `n`-cocycle with compact support in `W` which takes the value zero on a fundamental
  chain of a compact set off which it vanishes is the coboundary of a cochain with compact
  support in `W`
  (`AlgebraicTopology.Oriented.mem_compactSupportCoboundaries_of_linearCombination_eq_zero`);
* if `W` is not empty, some `n`-cocycle with compact support in `W` takes the value `1` on such a
  fundamental chain
  (`AlgebraicTopology.Oriented.exists_compactSupportCocycle_linearCombination_eq_one`).

All three follow from the universal coefficient theorem over `ℚ`: the homology relative to the
complement of a compact subset of `W` with convex image vanishes off the degree `n`, and is
generated in the degree `n` by a fundamental chain.  The first statement does not use the
orientation, and the chart `f` is not related to it in the second.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology
open FurtherProofs.RationalSurgery

section Evaluation

universe u v w

variable {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A] {R : Type w}
  [CommRing R] [Module R A]

/-- A cocycle which vanishes on `S` takes the same value on two chains which are homologous
relative to `S`. -/
theorem HomologousRel.linearCombination_eq {S : Set X} {k : ℕ} {φ : singularCochain X A k}
    (hφ : IsVanishingOn φ S) (hδ : singularCoboundary R X A k φ = 0) {c c' : singularChain X k}
    (h : HomologousRel S c c') :
    Finsupp.linearCombination ℤ φ c = Finsupp.linearCombination ℤ φ c' := by
  obtain ⟨w, u, hu, hw⟩ := h
  have h1 : Finsupp.linearCombination ℤ φ (singularChainBoundary X (k + 1) w) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := R), hδ]
    simp
  rw [hw, map_sub, map_sub, hφ.linearCombination_eq_zero hu, _root_.sub_zero, sub_eq_zero] at h1
  exact h1.symm

end Evaluation

variable {M : Type} [TopologicalSpace M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- The multiple of a chain which represents the orientation at `x` is determined by its class
relative to the complement of `x`. -/
theorem IsOrientation.eq_of_homologousRel_zsmul [T2Space M] (hn : n ≠ 0) (hO : IsOrientation O)
    {z : singularChain M n} {x : M} (hz : O z x) {k k' : ℤ}
    (h : HomologousRel {x}ᶜ (k • z) (k' • z)) : k = k' := by
  have h1 := h.sub_zero
  rw [← sub_smul] at h1
  exact (sub_eq_zero.1 (hO.eq_zero_of_homologousRel_zsmul hn hz h1)).symm

namespace Oriented

variable {f : M → EuclideanSpace ℝ (Fin n)} {W : Set M}

/-- **The cohomology with compact supports of a convex chart vanishes off the dimension.**  Let
`W` be an open subset of a Hausdorff space which a function `f` to `ℝⁿ` maps by an open embedding
onto a convex set.  In a degree `q ≠ n` every rational cocycle with compact support in `W` is
the coboundary of a cochain with compact support in `W` (and is zero for `q = 0`). -/
theorem compactSupportCocycles_le_compactSupportCoboundaries_of_isOpenEmbedding [T2Space M]
    (hW : IsOpen W) (hf : Topology.IsOpenEmbedding (W.domRestrict f))
    (hWc : Convex ℝ (f '' W)) {q : ℕ} (hq : q ≠ n) :
    compactSupportCocycles W q ≤ compactSupportCoboundaries W q := by
  rintro φ ⟨⟨K, hK, hKW, hφK⟩, hδ⟩
  have hδ' : singularCoboundary ℚ M ℚ q φ = 0 := hδ
  -- a compact set with convex image which contains `K`: no relative homology in degree `q`
  obtain ⟨K', hK', hKK', hK'W, hK'c, -⟩ :=
    exists_isCompact_convex_image_superset_of_isOpenEmbedding hf hWc hK hKW
  have hφK' : IsVanishingOn φ K'ᶜ := hφK.mono (Set.compl_subset_compl.2 hKK')
  have hzero : ∀ c ∈ relativeCycles M K'ᶜ q, Finsupp.linearCombination ℤ φ c = 0 := fun c hc => by
    rw [(homologousRel_compl_zero_of_isOpenEmbedding hW hf hK' hK'W hK'c hq c
      hc).linearCombination_eq hφK' hδ', map_zero]
  cases q with
  | zero =>
    rw [mem_compactSupportCoboundaries_zero]
    exact eq_zero_of_forall_relativeCycles hzero
  | succ m =>
    obtain ⟨χ, hχ, hχφ⟩ := exists_isVanishingOn_coboundary_eq (R := ℚ) (S := K'ᶜ)
      (Module.Baer.of_divisible ℚ) hzero
    exact mem_compactSupportCoboundaries_succ.2 ⟨χ, ⟨K', hK', hK'W, hχ⟩, hχφ⟩

/-- **Top cocycles with compact support in a convex chart which vanish on the fundamental
class.**  Let `W` be an open subset of a Hausdorff oriented manifold of dimension `n ≠ 0` which a
function `f` to `ℝⁿ` maps by an open embedding onto a convex set.  A rational `n`-cocycle with
compact support in `W` which vanishes off a compact subset `K` of `W` and takes the value zero on
a fundamental chain of `K` is the coboundary of a cochain with compact support in `W`. -/
theorem mem_compactSupportCoboundaries_of_linearCombination_eq_zero [T2Space M]
    (hO : IsOrientation O) (hn : n ≠ 0) (hf : Topology.IsOpenEmbedding (W.domRestrict f))
    (hWc : Convex ℝ (f '' W)) {φ : singularCochain M ℚ n}
    (hφ : φ ∈ compactSupportCocycles W n) {K : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hφK : IsVanishingOn φ Kᶜ) {z : singularChain M n} (hz : IsOrientedFundamentalChain O K z)
    (h0 : Finsupp.linearCombination ℤ φ z = 0) : φ ∈ compactSupportCoboundaries W n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  -- a connected compact set which contains `K`, with a fundamental chain
  obtain ⟨K', hK', hKK', hK'W, -, hK'c⟩ :=
    exists_isCompact_convex_image_superset_of_isOpenEmbedding hf hWc hK hKW
  obtain ⟨z', hz'⟩ := exists_isOrientedFundamentalChain hO hK'
  have hδ : singularCoboundary ℚ M ℚ (m + 1) φ = 0 := (mem_compactSupportCocycles.1 hφ).2
  have hφK' : IsVanishingOn φ K'ᶜ := hφK.mono (Set.compl_subset_compl.2 hKK')
  have hz'0 : Finsupp.linearCombination ℤ φ z' = 0 := by
    rw [← (hz.homologousRel hO hK (hz'.mono hKK')).linearCombination_eq hφK hδ]
    exact h0
  -- the cocycle vanishes on all relative cycles, which are multiples of the fundamental chain
  obtain ⟨χ, hχ, hχφ⟩ := exists_isVanishingOn_coboundary_eq (R := ℚ) (S := K'ᶜ)
    (Module.Baer.of_divisible ℚ) (φ := φ) (fun c hc => by
      obtain ⟨k, hk⟩ := hz'.exists_homologousRel_zsmul hO (Nat.succ_ne_zero m) hK' hK'c c hc
      rw [hk.linearCombination_eq hφK' hδ, map_zsmul, hz'0, smul_zero])
  exact mem_compactSupportCoboundaries_succ.2 ⟨χ, ⟨K', hK', hK'W, hχ⟩, hχφ⟩

/-- **A top cocycle with compact support of integral one.**  Let `W` be a nonempty open subset
of a Hausdorff oriented manifold of dimension `n ≠ 0`.  There is a rational `n`-cocycle with
compact support in `W`, vanishing off a compact subset `K` of `W`, which takes the value `1` on a
fundamental chain of `K` carried by `W`. -/
theorem exists_compactSupportCocycle_linearCombination_eq_one [T2Space M]
    (hO : IsOrientation O) (hn : n ≠ 0) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ φ ∈ compactSupportCocycles W n, ∃ (K : Set M) (z : singularChain M n),
      IsCompact K ∧ K ⊆ W ∧ IsVanishingOn φ Kᶜ ∧ z ∈ singularChainsIn M W n ∧
        IsOrientedFundamentalChain O K z ∧ Finsupp.linearCombination ℤ φ z = 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨z, hzW, hz⟩ := exists_isOrientedFundamentalChain_mem hO (isCompact_singleton (x := x))
    hW (Set.singleton_subset_iff.2 hx)
  have hzx : O z x := hz.2 x rfl
  -- the local degree at `x` of a relative cycle
  have hex : ∀ c : relativeCycles M {x}ᶜ n,
      ∃ k : ℤ, HomologousRel {x}ᶜ (c : singularChain M n) (k • z) := fun c =>
    hO.exists_homologousRel_zsmul hn hzx c c.2
  choose deg hdeg using hex
  have huniq : ∀ (c : relativeCycles M {x}ᶜ n) (k : ℤ),
      HomologousRel {x}ᶜ (c : singularChain M n) (k • z) → deg c = k := fun c k hk =>
    hO.eq_of_homologousRel_zsmul hn hzx ((hdeg c).symm.trans hk)
  have hadd : ∀ c c' : relativeCycles M {x}ᶜ n, deg (c + c') = deg c + deg c' := fun c c' => by
    refine huniq _ _ ?_
    rw [add_smul]
    exact (hdeg c).add (hdeg c')
  -- it is the evaluation of a cocycle which vanishes off `x`
  obtain ⟨φ, hφS, hφδ, hφl⟩ := exists_isVanishingOn_cocycle_eq (R := ℚ) (S := ({x}ᶜ : Set M))
    (Module.Baer.of_divisible ℚ)
    ((Int.castAddHom ℚ).comp (AddMonoidHom.mk' deg hadd)).toIntLinearMap
    (fun c hc => by
      have h1 : deg c = 0 := huniq c 0 (by
        rw [zero_smul]
        exact HomologousRel.of_mem hc)
      change ((deg c : ℤ) : ℚ) = 0
      rw [h1, Int.cast_zero])
    (fun w c hc => by
      have h1 : deg c = 0 := huniq c 0 (by
        rw [zero_smul, hc]
        exact ⟨-w, 0, Submodule.zero_mem _, by rw [map_neg, sub_zero, zero_sub]⟩)
      change ((deg c : ℤ) : ℚ) = 0
      rw [h1, Int.cast_zero])
  refine ⟨φ, ⟨⟨{x}, isCompact_singleton, Set.singleton_subset_iff.2 hx, hφS⟩, hφδ⟩, {x}, z,
    isCompact_singleton, Set.singleton_subset_iff.2 hx, hφS, hzW, hz, ?_⟩
  have h1 : deg ⟨z, hz.1⟩ = 1 := huniq _ 1 (by
    rw [one_smul]
    exact HomologousRel.refl _ _)
  have h2 := hφl ⟨z, hz.1⟩
  rw [h2]
  change ((deg ⟨z, hz.1⟩ : ℤ) : ℚ) = 1
  rw [h1, Int.cast_one]

end Oriented

end FurtherProofs.RationalSurgery.AlgebraicTopology
