/-
The crossings of a tight pair are off the filled bands.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FilledLayer
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelCount

/-!
# Crossings and filled bands

In the band about a filled suture the two sheets of a tight pair climb one after the other, so they
do not meet there.

## Main results

* `FurtherTheorems.ZeroSurgery.IsTightPair.exists_turn_of_filledBand`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {P : Piece N} {δ : ℝ} {o : N → ℝ}
  {e : N × ℝ → N} {k l : ℕ} {ζ η : ℝ} {φ₀ ψ₀ φ ψ : N → ℂ} {v : N → ℝ} {V : Set N}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A count sheet is minus one on the filled sutures. -/
theorem IsCountSheet.eq_neg_one_of_filled (h : IsCountSheet P δ o e φ) {y : N} (hy : y ∈ P.filled) :
    φ y = -1 := by
  have hs := P.filled_subset hy
  exact (h.isBanded.turning y hs).1 (fun z hz => h.isSheet.ne_one_of_filled z
    (P.filled_components y hy hz)) y (mem_connectedComponentIn hs)

/-- **Crossings are off the filled bands.** -/
theorem IsTightPair.exists_turn_of_filledBand (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ x ∈ P.filledBand δ, |turn (φ x)| < w →
      ¬ |turn (ψ x)| < w := by
  have hb := h.isCountPair.left.isBanded
  have hδ := hb.pos
  have hc : IsCompact (e '' P.filled ×ˢ Icc (-δ) δ) :=
    ((P.isCompact_sutures.of_isClosed_subset P.isClosed_filled P.filled_subset).prod
      isCompact_Icc).image_of_continuousOn
        (hb.chart.continuousOn.mono (prod_mono P.filled_subset subset_rfl))
  have hE : e '' P.filled ×ˢ Icc (-δ) δ ⊆ P.edge := by
    rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    exact hb.chart.mem_edge (P.filled_subset hy) ht
  have hne : ∀ x ∈ e '' P.filled ×ˢ Icc (-δ) δ, φ x = 1 → ψ x ≠ 1 := by
    rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ h1 h2
    have hx := hE ⟨(y, t), ⟨hy, ht⟩, rfl⟩
    have hs := P.filled_subset hy
    rw [h.isTurnedEdge.left hx] at h1
    have h3 : ¬ (|t| ≤ δ / 16 ∨ δ / 8 ≤ |t|) := fun h' => by
      rw [h.isCountPair.straight_left hs ht h', h.isCountPair.left.eq_neg_one_of_filled hy] at h1
      norm_num at h1
    rw [not_or, not_le, not_le] at h3
    rw [h.isTurnedEdge.right _ hx, h.isCountPair.straight_right hs ht (.inl (by linarith)),
      h.isCountPair.right.eq_neg_one_of_filled hy] at h2
    have hc := abs_le.1 (abs_bandTurn_le δ (P.sign (e (y, t)))
      (h.isCountPair.isSideChoice.mem_Icc (e (y, t))))
    set c := bandTurn δ (o (e (y, t))) (P.sign (e (y, t)))
    have h4 : (Circle.exp (2 * π * (1 / 2 - (ζ * c + η))) : ℂ) = 1 := by
      rw [← h2, mul_sub, sub_eq_add_neg, Circle.exp_add, Circle.coe_mul]
      congr 1
      rw [show 2 * π * (1 / 2) = π by ring, Circle.coe_exp, Complex.exp_pi_mul_I]
      simp
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (Circle.coe_eq_one.1 h4)
    have hm : 1 / 2 - (ζ * c + η) = m := mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hm, mul_comm])
    obtain ⟨h5, h6⟩ := h.turn_mem
    have h7 : η < ζ := h.shift_mem.2.trans_le
      (mul_le_of_le_one_right h5.le (le_of_abs_le (abs_bandStep_le 1 (1 / 32))))
    have h8 := h.shift_mem.1
    have h9 : ζ * c ≤ ζ := mul_le_of_le_one_right h5.le hc.2
    have h10 : -ζ ≤ ζ * c := by nlinarith [hc.1]
    have h11 : (0 : ℝ) < m := by linarith
    have h12 : (m : ℝ) < 1 := by linarith
    norm_cast at h11 h12
    lia
  obtain ⟨w₀, hw₀, hw⟩ := exists_turn_of_disjoint h.isLiftedPair.isSheet_left
    h.isLiftedPair.isSheet_right hc (hE.trans edge_subset_side) hne
  refine ⟨w₀, hw₀, fun w hw' x hx => ?_⟩
  obtain ⟨y, hy, t, ht, rfl⟩ := exists_of_mem_filledBand hb.chart hδ.le hx
  exact hw w hw' _ ⟨(y, t), ⟨hy, ht⟩, rfl⟩

end FurtherTheorems.ZeroSurgery

end
