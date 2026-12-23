/-
Homology along compact convex subsets of a chart with values in a Euclidean space.
-/
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.FurtherProofs.RationalSurgery.SingularHomology.DetectionInterior
import Canon.Lemmas.SingularHomology.DetectionDimension
import Canon.Lemmas.SingularHomology.DetectionTransport

/-!
# Homology along a compact convex subset of a chart, off the top degree

Let `W` be an open subset of a Hausdorff space `M` which a function `f : M → ℝⁿ` maps by an open
embedding, and `K` a compact subset of `W` whose image `f '' K` is convex.  Then
`H_i(M, M ∖ K; ℤ) = 0` for every `i ≠ n`; on finite chains: every chain of degree `i ≠ n` whose
boundary misses `K` is homologous to zero relative to the complement of `K`.

## Main results

* `AlgebraicTopology.homologousRel_zero_of_isZero_relativeHomology`: vanishing of a relative
  homology group, said on finite chains.
* `AlgebraicTopology.homologousRel_compl_zero_of_isOpenEmbedding`: the vanishing off the degree
  `n`.
-/

open CategoryTheory Limits Set

universe u

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

/-- **Vanishing relative homology, on finite chains.**  If the integral homology of a space `X`
relative to a subset `S` vanishes in degree `i`, then every chain of degree `i` whose boundary is
carried by `S` is homologous to zero relative to `S`. -/
theorem homologousRel_zero_of_isZero_relativeHomology {X : Type u} [TopologicalSpace X]
    {S : Set X} {i : ℕ}
    (h : IsZero (relativeHomology ℤ (univ : Set X) S (subset_univ S) i))
    (c : singularChain X i)
    (hc : singularChainBoundary X i c ∈ singularChainsIn X S (i - 1)) : HomologousRel S c 0 := by
  have hcyc : IsCycle ℤ (relativeChainComplex ℤ univ S (subset_univ S)) i
      (toRelativeChain S i c) := by
    cases i with
    | zero => exact isCycle_zero ℤ _
    | succ j =>
      rw [isCycle_succ_iff, ← toRelativeChain_singularChainBoundary]
      exact toRelativeChain_eq_zero_of_mem _ _ hc
  have hcls : cycleClass ℤ (relativeChainComplex ℤ univ S (subset_univ S)) i
      (toRelativeChain S i c) = 0 :=
    (ModuleCat.isZero_iff_subsingleton.1 h).elim _ _
  obtain ⟨v, hv⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ i _ hcyc hcls
  obtain ⟨w, rfl⟩ := toRelativeChain_surjective S (i + 1) v
  obtain ⟨a, ha⟩ : ∃ a : singularChain X i, a = singularChainBoundary X (i + 1) w := ⟨_, rfl⟩
  rw [← toRelativeChain_singularChainBoundary, ← ha, ← sub_eq_zero, ← map_sub,
    toRelativeChain_eq_zero_iff] at hv
  refine ⟨-w, a - c, hv, ?_⟩
  rw [map_neg, ← ha]
  abel

variable {M : Type} [TopologicalSpace M] {n : ℕ}

/-- **Homology along a compact convex subset of a chart vanishes off the top degree.**  Let `W`
be an open subset of a Hausdorff space which a function `f` to `ℝⁿ` maps by an open embedding,
and `K` a compact subset of `W` with convex image `f '' K`.  Every chain of degree `i ≠ n` whose
boundary misses `K` is homologous to zero relative to the complement of `K`. -/
theorem homologousRel_compl_zero_of_isOpenEmbedding [T2Space M]
    {f : M → EuclideanSpace ℝ (Fin n)} {W : Set M} (hW : IsOpen W)
    (hf : Topology.IsOpenEmbedding (W.domRestrict f)) {K : Set M} (hK : IsCompact K)
    (hKW : K ⊆ W) (hKc : Convex ℝ (f '' K)) {i : ℕ} (hi : i ≠ n) (c : singularChain M i)
    (hc : singularChainBoundary M i c ∈ singularChainsIn M Kᶜ (i - 1)) :
    HomologousRel Kᶜ c 0 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine HomologousRel.of_mem ((mem_singularChainsIn_iff c).2 fun σ _ t => ?_)
    simp
  refine homologousRel_zero_of_isZero_relativeHomology ?_ c hc
  have hfK : IsCompact (f '' K) := isCompact_image_of_continuous_domRestrict hf.continuous hK hKW
  -- the two charts of `W`: the inclusion into `M` and the restriction of `f`
  let g₁ : C(W, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let g₂ : C(W, EuclideanSpace ℝ (Fin n)) := ⟨W.domRestrict f, hf.continuous⟩
  have hg₁ : Topology.IsOpenEmbedding g₁ := hW.isOpenEmbedding_subtypeVal
  have hg₂ : Topology.IsOpenEmbedding g₂ := hf
  have h₁ : K ⊆ range g₁ := fun x hx => ⟨⟨x, hKW hx⟩, rfl⟩
  have h₂ : f '' K ⊆ range g₂ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hKW hx⟩, rfl⟩
  have hpre : g₁ ⁻¹' K = g₂ ⁻¹' (f '' K) := by
    ext w
    constructor
    · intro hw
      exact ⟨w, hw, rfl⟩
    · rintro ⟨x, hx, hxw⟩
      have hxw' : (⟨x, hKW hx⟩ : W) = w := hf.injective hxw
      exact (hxw' ▸ hx : (w : M) ∈ K)
  refine relativeHomology.isZero_compl_of_isOpenEmbedding ℤ g₁ hg₁ g₂ hg₂ hK.isClosed h₁
    hfK.isClosed h₂ hpre i ?_
  -- in the Euclidean space: restrict to a point and use the dimension
  have hm : MapsTo (ContinuousMap.id (EuclideanSpace ℝ (Fin n))) (f '' K)ᶜ {f x₀}ᶜ :=
    fun y hy hyx => hy (by
      rw [show y = f x₀ from hyx]
      exact mem_image_of_mem f hx₀)
  have hiso := relativeHomology.isIso_map_compl_of_convex ℤ hKc hfK.isBounded
    (mem_image_of_mem f hx₀) hm i
  have hz : IsZero (homologyAlong ℤ ({f x₀} : Set (EuclideanSpace ℝ (Fin n))) i) :=
    homologyAlong.isZero_singleton_of_ne_finrank ℤ (f x₀) (by simpa using hi)
  exact IsZero.of_iso hz (asIso (relativeHomology.map ℤ
    (ContinuousMap.id (EuclideanSpace ℝ (Fin n))) (subset_univ (f '' K)ᶜ) (subset_univ {f x₀}ᶜ)
    (mapsTo_univ _ _) hm i))

end FurtherProofs.RationalSurgery.AlgebraicTopology
