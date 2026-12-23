/-
Pieces of sheets that meet the edge where the second sheet turns steadily along the first.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Reduced

/-!
# Pieces that meet the edge along lines

Suppose that through every point of the first sheet on the edge runs a path in that sheet along
which the second map makes whole turns at unit speed.  A piece that meets the edge then has zeros
on both sides, so it has no positive weight, and two sheets reduced inside are reduced.

## Main results

* `FloerLinks.GrigsbyNi.isReduced_of_lines`
-/

noncomputable section

open Set Metric Filter Topology Function Real
open scoped Manifold ContDiff

namespace FloerLinks.GrigsbyNi

open Canon Canon.Sutured Manifold3.DoubleSum

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {h : N → ℝ} {φ ψ : N → ℂ}

/-- Two sheets reduced inside, the second turning steadily along paths of the first through all
its points on the edge, are reduced. -/
theorem isReduced_of_lines (hN : IsOrientableManifold 3 N) (hc : IsCrossing h φ ψ)
    (hline : ∀ x ∈ sheet h φ, h x = 0 → ∃ γ : ℝ → N, Continuous γ ∧ γ 0 = x ∧
      ∀ t, γ t ∈ sheet h φ ∧ ψ (γ t) = ψ x * (Circle.exp (2 * π * t) : ℂ))
    (hin : IsReducedInside h φ ψ) : IsReduced h φ ψ := by
  obtain ⟨ε₀, hε₀, hε₀40, hcutw⟩ := hc.exists_width
  obtain ⟨ε₁, hε₁, hins⟩ := hin
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun w hw x₀ hx₀ hzero m hm => ?_⟩
  obtain ⟨hwε₀, hwε₁⟩ := lt_min_iff.1 hw.2
  set D := sheet h φ ∩ {x | 0 ≤ gap ψ w x}
  set P := connectedComponentIn D x₀
  by_cases hedge : ∀ y ∈ P, h y ≠ 0
  · exact hins w ⟨hw.1, hwε₁⟩ x₀ hx₀ hedge hzero m hm
  push Not at hedge
  obtain ⟨y₀, hy₀, hy₀0⟩ := hedge
  by_contra! hpos
  have hw0 := hw.1
  have hcut := hcutw w ⟨hw0, hwε₀⟩
  have hψn := hc.right.norm_eq_one
  have hPc : IsClosed P := TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
    (hc.left.isClosed_sheet.inter (isClosed_le continuous_const hcut.contMDiff.continuous)) _
  obtain ⟨V, hV, hPV⟩ := hcut.exists_isOpen_component hN hx₀
  -- the side of a zero
  set σ : N → ℝ := fun x => smoothTransition ((nearTurn (ψ x) + w) / (2 * w))
  have hσ : Continuous σ := (smoothTransition.contDiff (n := 1)).continuous.comp
    ((hc.right.contMDiff_nearTurn.continuous.add continuous_const).div_const _)
  have hσv : ∀ x, (nearTurn (ψ x) = w → σ x = 1) ∧ (nearTurn (ψ x) = -w → σ x = 0) := fun x =>
    ⟨fun e => smoothTransition.one_of_one_le (by rw [e, le_div_iff₀ (by linarith)]; linarith),
      fun e => smoothTransition.zero_of_nonpos (by rw [e, neg_add_cancel, zero_div])⟩
  have hconst := hcut.constant_of_weight_pos hN hPc hV hPV isPreconnected_connectedComponentIn
    hzero hm hpos hσ fun x _ h0 => by
      obtain ⟨-, ⟨e, -⟩ | ⟨e, -⟩⟩ := nearTurn_of_gap_eq_zero hψn hw0 (by linarith) h0
      · exact Or.inr ((hσv x).1 e)
      · exact Or.inl ((hσv x).2 e)
  -- the stretch of the path through the point on the edge
  obtain ⟨hyS, hyg⟩ := connectedComponentIn_subset _ _ hy₀
  obtain ⟨γ, hγ, hγ0, hγv⟩ := hline y₀ hyS hy₀0
  obtain ⟨hne, hs⟩ := (gap_nonneg_iff hψn hw0 (by linarith)).1 hyg
  set s₀ := sheetTurn (ψ y₀)
  have hval : ∀ t, ψ (γ t) = (Circle.exp (2 * π * (s₀ + t)) : ℂ) := fun t => by
    rw [(hγv t).2, mul_add, Circle.exp_add, Circle.coe_mul, exp_sheetTurn (hψn y₀) hne]
  have hgap : ∀ t, gap ψ w (γ t) = cos (2 * π * w) - cos (2 * π * (s₀ + t)) := fun t => by
    simp only [gap, hval, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hD : γ '' Icc (w - s₀) (1 - w - s₀) ⊆ D := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨(hγv t).1, ?_⟩
    show 0 ≤ gap ψ w (γ t)
    rw [hgap, sub_nonneg]
    rcases le_total (s₀ + t) (1 / 2) with h2 | h2
    · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
        (mul_le_mul_of_nonneg_left (by linarith [ht.1]) two_pi_pos.le)
    · rw [← cos_two_pi_sub (2 * π * (s₀ + t)), ← mul_one_sub]
      exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
        (mul_le_mul_of_nonneg_left (by linarith [ht.2]) two_pi_pos.le)
  have hP : γ '' Icc (w - s₀) (1 - w - s₀) ⊆ P := by
    rw [show P = connectedComponentIn D y₀ from connectedComponentIn_eq hy₀]
    exact (isPreconnected_Icc.image γ hγ.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hγ0⟩ hD
  -- at its ends the second map is on the two sides
  have hw8 : |w| < 1 / 4 := by rw [abs_of_pos hw0]; linarith
  have hcw : 1 / 4 ≤ cos (2 * π * w) := by
    have hb : |2 * π * w| ≤ 1 / 5 := by
      rw [abs_of_pos (mul_pos two_pi_pos hw0)]
      nlinarith [mul_le_mul pi_lt_four.le (hwε₀.le.trans hε₀40) hw0.le (by norm_num : (0 : ℝ) ≤ 4)]
    nlinarith [one_sub_sq_div_two_le_cos (x := 2 * π * w),
      sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2]
  have hturn : ∀ t u : ℝ, |u| < 1 / 4 → 1 / 4 ≤ cos (2 * π * u) → (∃ j : ℤ, s₀ + t = u + j) →
      nearTurn (ψ (γ t)) = u := fun t u hu hcu hj => by
    rw [hval, exp_two_pi_eq_iff.2 hj, nearTurn_eq, signedTurn_exp hu]
    rwa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have e₁ : nearTurn (ψ (γ (w - s₀))) = w := hturn _ _ hw8 hcw ⟨0, by push_cast; ring⟩
  have e₂ : nearTurn (ψ (γ (1 - w - s₀))) = -w := hturn _ _ (by rwa [abs_neg])
    (by rwa [mul_neg, cos_neg]) ⟨1, by push_cast; ring⟩
  have hab : w - s₀ ≤ 1 - w - s₀ := by linarith
  have h1 := hconst _ (hP ⟨_, left_mem_Icc.2 hab, rfl⟩) (by rw [hgap, add_sub_cancel, sub_self])
    _ (hP ⟨_, right_mem_Icc.2 hab, rfl⟩) (by
      rw [hgap, add_sub_cancel, mul_one_sub, cos_two_pi_sub, sub_self])
  rw [(hσv _).1 e₁, (hσv _).2 e₂] at h1
  exact one_ne_zero h1

end FloerLinks.GrigsbyNi

end
