/-
Branched coverings of the 3-sphere over tame links are closed 3-manifolds.
-/
import Canon.Lemmas.FurtherTheory.BranchedCover.LinkIndex
import Canon.Lemmas.Manifold3.DehnSurgeryManifold
import Canon.Lemmas.FurtherNotions.BranchedCover.Circles
import Canon.Lemmas.FurtherNotions.BranchedCover.OpenTube

/-!
# Branched coverings over tame links are closed manifolds

Let `p : M → S³` be a branched covering over the union `L` of finitely many disjoint tame knots.
Near each point over `L` the map `p` is `(z, t) ↦ (z ^ m, t)` in coordinates in which `L` is the
axis.  So `M` is a closed 3-manifold, the branching indices exist, and the points over `L` form
finitely many circles.

## Main results

* `FurtherNotions.exists_powerChart_of_isTame`: the coordinates.
* `FurtherNotions.exists_hasBranchingIndex_of_isTame`: the branching indices.
* `FurtherNotions.nonempty_chartedSpace_of_isTame`: the total space is a manifold.
* `FurtherNotions.exists_homeomorph_preimage_of_isTame`: the points over the link form circles.
-/

open Set Topology

namespace FurtherNotions

variable {n : ℕ} {K : Fin n → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {M : Type*} [TopologicalSpace M] {p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- In a branched covering over a link every point over the link has arbitrarily small open
neighbourhoods that stay connected when the points over the link are removed. -/
theorem exists_isConnected_diff_preimage {L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hp : IsBranchedCoveringOverLink L p) :
    ∀ x ∈ p ⁻¹' L, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ p ⁻¹' L) := by
  intro x hx N hN
  obtain ⟨V, ⟨hV, hxV, hVc⟩, hVN⟩ := (hp.hasBasis_nhds x hx).mem_iff.1 hN
  exact ⟨V, hVN, hV, hxV, hVc⟩

/-- Near each point over a tame link a branched covering is `(z, t) ↦ (z ^ m, t)`, in coordinates
of the 3-sphere in which the link is the axis. -/
theorem exists_powerChart_of_isTame (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) (hp : IsBranchedCoveringOverLink (⋃ i, K i) p) {x : M}
    (hx : p x ∈ ⋃ i, K i) :
    ∃ c : ℂ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding c ∧
      (∀ q, c q ∈ ⋃ i, K i ↔ q.1 = 0) ∧ ∃ m : ℕ, 0 < m ∧ ∃ G : ℂ × ℝ → M, IsOpenEmbedding G ∧
        (∀ q, p (G q) = c (q.1 ^ m, q.2)) ∧ x ∈ range G := by
  have := hp.compactSpace
  have := hp.t2Space
  obtain ⟨c, hc, hL, hxc⟩ := exists_tameChart hd ht hx
  exact ⟨c, hc, hL, FurtherTheory.exists_power_chart hp.continuous hp.isCoveringMapOn
    (exists_isConnected_diff_preimage hp) hp.spread hc hL hxc hx⟩

/-- In a branched covering over a tame link every point over the link has a branching index. -/
theorem exists_hasBranchingIndex_of_isTame (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) (hp : IsBranchedCoveringOverLink (⋃ i, K i) p) {x : M}
    (hx : p x ∈ ⋃ i, K i) : ∃ m, HasBranchingIndex ℝ p (⋃ i, K i) x m := by
  have := hp.compactSpace
  have := hp.t2Space
  obtain ⟨c, hc, hL, hxc⟩ := exists_tameChart hd ht hx
  exact FurtherTheory.exists_hasBranchingIndex hp.continuous hp.isCoveringMapOn
    (exists_isConnected_diff_preimage hp) hp.spread hc hL hxc hx

/-- The total space of a branched covering over a tame link is a 3-manifold without boundary. -/
theorem nonempty_chartedSpace_of_isTame (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) (hp : IsBranchedCoveringOverLink (⋃ i, K i) p) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) := by
  refine Manifold3.nonempty_chartedSpace_of_forall_exists fun x => ?_
  by_cases hx : p x ∈ ⋃ i, K i
  · obtain ⟨-, -, -, m, -, G, hG, -, q, rfl⟩ := exists_powerChart_of_isTame hd ht hp hx
    let Φ : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq
      (by simp [Complex.finrank_real_complex])
    exact Manifold3.exists_openPartialHomeomorph_of_isOpenEmbedding hG q
      ⟨Φ.toHomeomorph.toOpenPartialHomeomorph, mem_univ _⟩
  · obtain ⟨e, hxe, -⟩ := hp.isCoveringMapOn.isLocalHomeomorphOn x hx
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact ⟨e.trans (chartAt (EuclideanSpace ℝ (Fin 3)) (e x)), by simp [hxe]⟩

/-- The points over a tame link of a branched covering form finitely many circles. -/
theorem exists_homeomorph_preimage_of_isTame (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) (hp : IsBranchedCoveringOverLink (⋃ i, K i) p) :
    ∃ m : ℕ, Nonempty (Fin m × Circle ≃ₜ p ⁻¹' ⋃ i, K i) := by
  have := hp.compactSpace
  have := hp.t2Space
  have : CompactSpace ↥(p ⁻¹' ⋃ i, K i) := isCompact_iff_compactSpace.1
    ((TameLink.isClosed_iUnion ht).preimage hp.continuous).isCompact
  refine exists_homeomorph_fin_prod_circle fun ⟨x, hx⟩ => ?_
  obtain ⟨c, hc, hL, m, hm, G, hG, hpG, ⟨z, t⟩, hzt⟩ := exists_powerChart_of_isTame hd ht hp hx
  have hGL : ∀ q, p (G q) ∈ ⋃ i, K i ↔ q.1 = 0 := fun q => by
    rw [hpG, hL, pow_eq_zero_iff hm.ne']
  let φ : ℝ → ↥(p ⁻¹' ⋃ i, K i) := fun s => ⟨G (0, s), (hGL _).2 rfl⟩
  have hφ : IsEmbedding φ := IsEmbedding.of_comp
    ((hG.continuous.comp (by fun_prop)).subtype_mk _) continuous_subtype_val
    (hG.isEmbedding.comp (isEmbedding_prodMkRight (0 : ℂ)))
  obtain rfl : z = 0 := (hGL (z, t)).1 (hzt ▸ hx)
  refine ⟨φ, ⟨hφ, ?_⟩, t, Subtype.ext hzt⟩
  have hr : range φ = Subtype.val ⁻¹' range G := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨⟨w, s⟩, hw⟩
      obtain rfl : w = 0 := (hGL (w, s)).1 (hw ▸ y.2)
      exact ⟨s, Subtype.ext hw⟩
  exact hr ▸ hG.isOpen_range.preimage continuous_subtype_val

end FurtherNotions
