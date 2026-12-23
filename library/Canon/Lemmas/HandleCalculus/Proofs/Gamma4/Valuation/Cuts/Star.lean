/-
An admissible ball meeting no level is star-like.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Extremum

/-!
# Balls between the levels

When no level meets the boundary, the whole boundary is one sheet. It has a highest and a lowest
point, tangencies of opposite signs, so it is lidded, and turned away from the level of its lid:
the ball is star-like.

## Main results

* `HandleCalculus.Gamma4.isStar_of_disjoint_levels`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- **Without circles on the levels, admissible balls are star-like.** -/
theorem isStar_of_disjoint_levels {A : Finset ℝ} {B : Set (ℂ × ℝ)} (hB : IsBall B)
    (hadm : IsAdmissible A B) (hA : ∀ a ∈ A, Disjoint (frontier B) (Prod.snd ⁻¹' {a})) :
    IsStar B := by
  have hne : B.Nonempty := hB.isConnected_frontier.nonempty.mono hB.frontier_subset
  obtain ⟨top, htop, hmax⟩ := hB.isCompact.exists_isMaxOn hne continuous_snd.continuousOn
  obtain ⟨bot, hbot, hmin⟩ := hB.isCompact.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨τ, hτ, ht⟩ := exists_isTangency_of_le hB htop (.of_forall fun y hy => hmax hy)
  obtain ⟨τ', hτ', ht'⟩ := exists_isTangency_of_ge hB hbot (.of_forall fun y hy => hmin hy)
  have hfr : ∀ {p : ℂ × ℝ} {t : ℝ}, IsTangency B p t → p ∈ frontier B := fun {p t} h => by
    obtain ⟨φ, rfl, h0, -⟩ := h
    rw [frontier_image_unitBall]
    exact h0
  have hnot : ∀ p ∈ frontier B, p.2 ∉ A := fun p hp ha => disjoint_left.1 (hA _ ha) hp rfl
  -- one sheet
  have hsheet : sheet A B top = frontier B := by
    refine Subset.antisymm (fun p hp => (connectedComponentIn_subset _ _ hp).1) ?_
    exact hB.isConnected_frontier.isPreconnected.subset_connectedComponentIn (hfr ht)
      fun p hp => ⟨hp, hnot p hp⟩
  rcases hadm.2 top (hfr ht) (hnot _ (hfr ht)) with ⟨σ, hσ⟩ | ⟨z₀, ε, hsec, hsign, -⟩
  · rw [hsheet] at hσ
    have h1 := hσ top (hfr ht) τ ht
    have h2 := hσ bot (hfr ht') τ' ht'
    nlinarith [mul_neg_of_pos_of_neg hτ hτ', mul_pos h1 h2, sq_nonneg σ]
  · rw [hsheet] at hsec hsign
    refine ⟨hB, z₀, hsec, fun y t hy => ?_⟩
    obtain ⟨q, hq, hqz⟩ := hsec.nonempty
    have hle : q.2 ≤ top.2 := hmax (hB.frontier_subset hq)
    rw [(hqz : q.2 = z₀)] at hle
    have h1 := hsign top (hfr ht) τ ht
    rcases hle.lt_or_eq with hlt | heq
    · have hε : 0 < ε := by
        by_contra! hε
        nlinarith [mul_pos (sub_pos.2 hlt) hτ]
      have h2 := hsign y (hfr hy) t hy
      rw [mul_assoc] at h2
      exact pos_of_mul_pos_right h2 hε.le
    · simp [heq] at h1

end HandleCalculus.Gamma4

end
