/-
Every node has pieces.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Exists
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BuiltSide
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.LevelCopy

/-!
# Pieces of nodes

The field of a node of a Morse function is convergent and has a cut with exactly the zeros of index
at most two below it, so a good side of the tubes of the node has built pieces.

## Main results

* `HandleCalculus.Trisect.isConvergentFlow_of_isPseudoGradient`: pseudo-gradients converge.
* `HandleCalculus.Trisect.exists_cut_two`: the cut above the zeros of index two.
* `HandleCalculus.Trisect.exists_isTubedTriple`: the pieces of a node.
-/

noncomputable section

open Set Filter Function Metric Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

/-- A pseudo-gradient of a Morse function with linear zeros is convergent. -/
theorem isConvergentFlow_of_isPseudoGradient (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsPseudoGradient f X) (hφ : IsFlowOf φ X)
    (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) : IsConvergentFlow X φ where
  contMDiff_field := hX.contMDiff_field
  isFlow := hφ
  isLinearZero := hlin
  exists_tendsto_atBot x :=
    let ⟨p, hp, hl⟩ := (hX.isLyapunovFlow hf hφ).reverse.exists_tendsto x
    ⟨p, hp, by simpa [comp_def] using hl.comp tendsto_neg_atBot_atTop⟩
  exists_tendsto_atTop x := (hX.isLyapunovFlow hf hφ).exists_tendsto x

/-- The field of a node has a cut with exactly the zeros of index at most two below it. -/
theorem exists_cut_two (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X) {N : Node M}
    (hN : IsFieldNode X φ N) :
    ∃ k, IsFlowCut X k ∧ ∀ p i, IsLinearZero X p i → (k p < 0 ↔ i ≤ 2) := by
  set L : Set M := {p | ∃ i, i ≤ 2 ∧ IsLinearZero X p i}
  have hno : HasNoConnection X φ L := by
    rintro x a b ha - haL ⟨j, hj, hb⟩ hbot htop
    obtain ⟨i, hi⟩ := hN.isLinearZero a ha
    have hi3 : 3 ≤ i := by
      by_contra hlt
      exact haL ⟨i, by omega, hi⟩
    by_cases hj2 : j = 2
    · subst hj2
      have e := hN.noConnection x a b i hi (by omega) hb hbot htop
      have hfix : Tendsto (fun t => φ t x) atBot (𝓝 b) := tendsto_const_nhds.congr fun t => by
        rw [e, hN.isFlow.eq_self_of_field_eq_zero hN.contMDiff_field hb.field_eq_zero]
      have := (tendsto_nhds_unique hfix hbot ▸ hb).unique hi
      omega
    · have hha : 0 < N.cut a := (hN.isFlowCut.ne_zero_of_field_eq_zero ha).lt_or_gt.resolve_left
        fun hlt => by have := (hN.neg_iff a i hi).1 hlt; omega
      have hhb : N.cut b < 0 := (hN.neg_iff b j hb).2 (by omega)
      have hc := hN.isFlowCut.contMDiff.continuous
      obtain ⟨s, hs⟩ := (((hc.tendsto a).comp hbot).eventually (eventually_gt_nhds hha)).exists
      obtain ⟨t, ht, hst⟩ := ((((hc.tendsto b).comp htop).eventually
        (eventually_lt_nhds hhb)).and (eventually_gt_atTop s)).exists
      exact ht.not_gt (hN.isFlowCut.pos_of_lt hN.isFlow hs.le hst)
  have hψ := hX.isLyapunovFlow hf hN.isFlow
  obtain ⟨k, hk, hz, -, -⟩ := hno.exists_isFlowCut hX.contMDiff_field hN.isFlow hψ.finite
    hψ.continuous_height hψ.strictMono
  refine ⟨k, hk, fun p i hp => ?_⟩
  rw [hz p hp.field_eq_zero]
  exact ⟨fun ⟨j, hj, hj'⟩ => (hp.unique hj').trans_le hj, fun hi => ⟨i, hi, hp⟩⟩

/-- **A node has pieces.** -/
theorem exists_isTubedTriple [ConnectedSpace M] (o : ManifoldOrientation (𝓡 4) M)
    (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X) {N : Node M}
    (hN : IsFieldNode X φ N) : ∃ T, IsTubedTriple X φ N.cut N.tube T := by
  obtain ⟨L, κ, hL, hκ⟩ :=
    exists_connected_levelCopy o hf hX hN.isLinearZero hN.isFlowCut hN.neg_iff
  obtain ⟨k, hk, hk2⟩ := exists_cut_two hf hX hN
  obtain ⟨hS, hSt⟩ := hκ.exists_isTubes hN.isFlowCut (tube := N.tube) hN.isTubeSystem
  set S := fun i p => invFun κ (N.tube i p)
  obtain ⟨g, hg⟩ := exists_isTubeFun hS (ρ := 3 / 4) (by norm_num)
  obtain ⟨U, hU⟩ := (hg.isGoodDomain hS (by norm_num)).exists_isGoodSide
  have hsub : twoSet X φ N.cut ⊆ ⋃ i, N.tube i '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) :=
    (twoSet_subset_core hN).trans (iUnion_mono fun i => image_mono (prod_mono Subset.rfl
      (singleton_subset_iff.2 (mem_ball_self (by norm_num)))))
  obtain ⟨T, ν, v, hb, hν⟩ := exists_isBuiltOver_of_cut
    (isConvergentFlow_of_isPseudoGradient hf hX hN.isFlow hN.isLinearZero) hN.isFlowCut hk
    (fun p i hp => ⟨hN.neg_iff p i hp, hk2 p i hp⟩) hκ (.of_isGoodSide hU) fun q hq => by
      obtain ⟨i, p, ⟨hp1, hp2⟩, he⟩ := mem_iUnion.1 (hsub hq)
      obtain ⟨_, _, _, -, hDU⟩ := hU
      exact hDU (mem_iUnion.2 ⟨i, p, ⟨hp1, ball_subset_closedBall hp2⟩,
        hκ.injective (by rw [hSt, he])⟩)
  exact ⟨T, hsub, L, κ, S, g, U, ν, v, hL, hκ, hS, hSt, hg, hU, hb, hν⟩

end HandleCalculus.Trisect

end
