import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.Stability
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleSpoke
import Canon.Published2.PointedGraph.QuadruplePoint

/-!
# Quadruple points with two univalent neighbours

The proofs exclude pairs of principal graphs that branch at a quadruple point next to two univalent
vertices and are stable from there on. These are conditions on the official pointed graphs.

## Main statements

* `Published2.Links.SmallIndexSubfactors.hasUnivalentQuadruplePoint_iff`: one graph.
* `Published2.Links.SmallIndexSubfactors.exists_isQuadrupleSpoke_iff`: the pair of a λ-lattice.
-/

open Set

namespace Published2.Links.SmallIndexSubfactors

open Published2.PointedGraph Published2.Links.Subfactor _root_.Subfactor.Gap

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- A weighted graded graph has an official quadruple point next to two univalent vertices, at depth
`m`, exactly when it is a chain up to depth `m` and has three vertices of depth `m + 1`, two of them
without an edge up. -/
theorem hasUnivalentQuadruplePoint_iff (h : G.IsGraded d) {m : ℕ} (hm : 0 < m) :
    HasUnivalentQuadruplePoint (toPointedGraph h) m ↔
      ∃ c P B C, G.IsChainOf (m + 1) c ∧ (P ≠ B ∧ P ≠ C ∧ B ≠ C) ∧
        (∀ w, G.depth w = m + 1 ↔ w = P ∨ w = B ∨ w = C) ∧
        (∀ w, G.depth w = m + 1 → G.adj (c m) w = 1) ∧
        ∀ y, G.depth y = m + 1 + 1 → G.adj B y = 0 ∧ G.adj C y = 0 := by
  have h1 {k : ℕ} {v : V} : depth (toPointedGraph h) v = k ↔ G.depth v = k := by
    rw [depth_toPointedGraph h, Nat.cast_inj]
  have h2 {v : V} : depth (toPointedGraph h) v = m + 1 ↔ G.depth v = m + 1 := h1 (k := m + 1)
  constructor
  · rintro ⟨-, hu, hs, hc, hl⟩
    have : Nonempty V := ⟨G.base⟩
    choose! c hc₁ hc₂ using hu
    have h3 {k : ℕ} {v : V} (hk : k ≤ m) (hv : G.depth v = k + 1) : G.adj (c k) v = 1 := by
      obtain ⟨u, hu, huv⟩ := h.exists_parent v (by omega)
      have hu' : depth (toPointedGraph h) u = k := h1.2 (by omega)
      obtain rfl := hc₂ k hk u hu'
      exact le_antisymm ((hs _ (hu'.trans_le (Nat.cast_le.2 hk))).2 v)
        (Nat.one_le_iff_ne_zero.2 huv)
    have hf : {v | depth (toPointedGraph h) v = m + 1}.Finite :=
      finite_of_ncard_ne_zero (by rw [hc]; norm_num)
    obtain ⟨B, C, hB, hC, hBC⟩ := (one_lt_ncard_iff (hf.subset fun v hv => hv.1)).1 hl
    have h4 := ncard_sdiff_add_ncard_of_subset (s := {B, C})
      (t := {v | depth (toPointedGraph h) v = m + 1}) (pair_subset hB.1 hC.1) hf
    rw [hc, ncard_pair hBC] at h4
    obtain ⟨P, hP⟩ := ncard_eq_one.1 (Nat.add_right_cancel (m := 2) (k := 1) h4)
    have h5 : ∀ w, (G.depth w = m + 1 ∧ ¬ (w = B ∨ w = C)) ↔ w = P := fun w => by
      rw [← h2]
      exact Set.ext_iff.1 hP w
    have hP' := (h5 P).2 rfl
    refine ⟨c, P, B, C, ⟨fun k hk => ⟨h1.1 (hc₁ k (Nat.le_of_lt_succ hk)), fun v hv =>
      hc₂ k (Nat.le_of_lt_succ hk) v (h1.2 hv)⟩, fun k hk => h3 (by omega)
        (h1.1 (hc₁ _ (Nat.le_of_lt_succ hk)))⟩, ⟨fun e => hP'.2 (.inl e), fun e => hP'.2 (.inr e),
          hBC⟩, fun w => ⟨fun hw => ?_, ?_⟩, fun w => h3 le_rfl, fun y hy => ⟨?_, ?_⟩⟩
    · by_cases hw' : w = B ∨ w = C
      · exact .inr hw'
      · exact .inl ((h5 w).1 ⟨hw, hw'⟩)
    · rintro (rfl | rfl | rfl)
      exacts [hP'.1, h2.1 hB.1, h2.1 hC.1]
    · by_contra h0
      have := h1.1 (hB.2 y h0)
      omega
    · by_contra h0
      have := h1.1 (hC.2 y h0)
      omega
  · rintro ⟨c, P, B, C, hc, ⟨hPB, hPC, hBC⟩, hl, ha, hu⟩
    have h3 {v w : V} (hv : G.depth v ≤ m) (hw : G.depth w = G.depth v + 1) :
        G.adj v w = 1 := by
      rw [(hc.1 _ (Nat.lt_succ_of_le hv)).2 v rfl]
      rcases hv.eq_or_lt with hn | hn
      · rw [hn]
        exact ha w (by omega)
      · rw [(hc.1 (G.depth v + 1) (by omega)).2 w hw]
        exact hc.2 _ (by omega)
    have h4 : {v | depth (toPointedGraph h) v = m + 1} = {P, B, C} :=
      Set.ext fun v => h2.trans (hl v)
    refine ⟨hm, fun k hk => ?_, fun v hv => ?_, ?_, ?_⟩
    · have hc := hc.1 k (Nat.lt_succ_of_le hk)
      exact ⟨c k, h1.2 hc.1, fun v hv => hc.2 v (h1.1 hv)⟩
    · rw [depth_toPointedGraph h, Nat.cast_le] at hv
      refine ⟨by_contra fun h0 => ?_, fun w => ?_⟩
      · have := depth_eq_of_adj_ne_zero h h0
        omega
      · by_cases h0 : G.adj v w = 0
        · exact h0.le.trans zero_le_one
        · rcases depth_eq_of_adj_ne_zero h h0 with hw | hw
          · exact (h3 hv hw).le
          · exact (h.adj_comm v w).trans_le (h3 (by omega) hw).le
    · rw [h4]
      exact ncard_eq_three.2 ⟨P, B, C, hPB, hPC, hBC, rfl⟩
    · have h5 {v : V} (hv : v = P ∨ v = B ∨ v = C)
          (h0 : ∀ y, G.depth y = m + 1 + 1 → G.adj v y = 0) :
          v ∈ {v | depth (toPointedGraph h) v = m + 1 ∧
            ∀ w, (toPointedGraph h).adj v w ≠ 0 → depth (toPointedGraph h) w = m} := by
        refine ⟨h2.2 ((hl v).2 hv), fun w hw => h1.2 ?_⟩
        have hv' := (hl v).2 hv
        rcases depth_eq_of_adj_ne_zero h hw with h6 | h6
        · exact absurd (h0 w (by omega)) hw
        · omega
      rw [← ncard_pair hBC]
      exact ncard_le_ncard (pair_subset (h5 (.inr (.inl rfl)) fun y hy => (hu y hy).1)
        (h5 (.inr (.inr rfl)) fun y hy => (hu y hy).2))
        ((toFinite {P, B, C}).subset fun v hv => h4.le hv.1)

/-- **The two principal graphs of a standard λ-lattice form a quadruple spoke** in the sense of the
proofs exactly when both have an official quadruple point next to two univalent vertices, at the
same depth, and both are stable at the next depth. -/
theorem exists_isQuadrupleSpoke_iff {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} (hL : L.IsStandard) {m : ℕ} :
    (∃ c₁ c₂ P B C P' B' C',
      _root_.SmallIndexSubfactors.IsQuadrupleSpoke L (m + 1) c₁ c₂ P B C P' B' C') ↔
      (HasUnivalentQuadruplePoint L.principalGraph m ∧
        HasUnivalentQuadruplePoint L.dual.principalGraph m) ∧
          IsStableAt L.principalGraph (m + 1) ∧ IsStableAt L.dual.principalGraph (m + 1) := by
  have g₁ := L.isGraded_wgraph hL
  have g₂ := L.dual.isGraded_wgraph (L.dual_isStandard hL)
  have s₁ := isStableDepth_iff g₁ (k := m + 1)
  have s₂ := isStableDepth_iff g₂ (k := m + 1)
  constructor
  · rintro ⟨c₁, c₂, P, B, C, P', B', C', h⟩
    have hm : 0 < m := by have := h.two_le; omega
    exact ⟨⟨(hasUnivalentQuadruplePoint_iff g₁ hm).2 ⟨c₁, P, B, C, h.chain, h.ne, h.level, h.adj,
      h.univalent⟩, (hasUnivalentQuadruplePoint_iff g₂ hm).2 ⟨c₂, P', B', C', h.dual_chain,
        h.dual_ne, h.dual_level, h.dual_adj, h.dual_univalent⟩⟩, s₁.1 h.stable, s₂.1 h.dual_stable⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    obtain ⟨c₁, P, B, C, h5, h6, h7, h8, h9⟩ := (hasUnivalentQuadruplePoint_iff g₁ h₁.1).1 h₁
    obtain ⟨c₂, P', B', C', k5, k6, k7, k8, k9⟩ := (hasUnivalentQuadruplePoint_iff g₂ h₁.1).1 h₂
    exact ⟨c₁, c₂, P, B, C, P', B', C', Nat.succ_le_succ h₁.1, h5, k5, h6, k6, h7, k7, h8, k8, h9,
      k9, s₁.2 h₃, s₂.2 h₄⟩

end Published2.Links.SmallIndexSubfactors
