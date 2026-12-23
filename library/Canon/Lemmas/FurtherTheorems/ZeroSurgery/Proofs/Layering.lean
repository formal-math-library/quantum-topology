/-
The layers between the levels of a tight pair.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ChildMotion
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.MovedNecks
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TightNecks

/-!
# The layering of a tight pair

The level sheet of a tight pair, moved near the edge to copies of `R₊`, is a layering: its children
are taut with at most one filled suture, and the necks between the levels move with it.

## Main results

* `FurtherTheorems.ZeroSurgery.IsTightPair.exists_isLayering`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {δ : ℝ}
  {o : N → ℝ} {e : N × ℝ → N} {k l : ℕ} {ζ η : ℝ} {φ₀ ψ₀ φ ψ : N → ℂ} {v : N → ℝ} {V : Set N}

/-- **Layers.**  The moved level sheet of a tight pair cuts the piece into taut layers with at most
one filled suture, in which the class of the first sheet is that of a sheet of necks. -/
theorem IsTightPair.exists_isLayering (oN : ManifoldOrientation (𝓡 3) N)
    (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) (hP : P.IsTaut) (hE : IsConnected P.edge)
    (hf : IsConnected P.filled) :
    ∃ χ ε, IsLayering P δ φ₀ χ ε := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation oN
  obtain ⟨w₁, hw₁, hpath⟩ := h.exists_isLevelPath
  obtain ⟨w₂, hw₂, hstep⟩ := h.exists_isStepSheet hN hP
  obtain ⟨w₃, hw₃, hnecks⟩ := h.exists_necks oN hP (hf.nonempty.mono P.filled_subset)
  obtain ⟨w, hw, hw'⟩ : ∃ w, 0 < w ∧ w < min w₁ (min w₂ w₃) :=
    exists_between (by positivity)
  simp only [lt_min_iff] at hw'
  obtain ⟨Φ, u, hΦ⟩ := hpath w ⟨hw, hw'.1⟩
  have hst := hstep w ⟨hw, hw'.2.1⟩ Φ u hΦ
  have hχ := hΦ.isSheetPath.isSheet 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨ε₁, hε₁, hfill⟩ := h.exists_isPreconnected_filled hN hf hΦ
  obtain ⟨ε₂, hε₂, hneck⟩ : ∃ ε₂ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₂, ∀ P', P.IsChildOfWidth (Φ 0) ε P' →
      ∃ (σ : N → ℂ) (θ : N → ℝ), P'.IsSheet σ ∧ ContinuousOn θ P'.side ∧
        (∀ x ∈ P'.side, σ x = φ x * (Circle.exp (θ x) : ℂ)) ∧
        ∀ x ∈ P'.sheet σ, IsNeck P' (connectedComponentIn (P'.sheet σ) x) := by
    have := hnecks w ⟨hw, hw'.2.2⟩
    rw [hΦ.zero_eq]
    exact mem_nhdsGT_iff_exists_Ioo_subset.1 this
  obtain ⟨ε₃, hε₃, hwidth⟩ := hχ.exists_isAdmissibleWidth (lt_min hε₁ (half_pos hε₂))
  obtain ⟨ε, hε, hmotion⟩ := exists_childMotion hΦ.isSheetPath.reverse.isSheetFamily hwidth.1
  obtain ⟨B, hB, hB0, hBside, hBchild⟩ := hmotion ε ⟨hε.1, le_rfl⟩
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, sub_self]
    at hBside hBchild
  have htaut : ∀ {Q}, P.IsChild (Φ 1) Q → Q.IsTaut ∧ Q.sutures.Nonempty :=
    h.isTaut_child oN hP hE (hf.nonempty.mono P.filled_subset) hΦ hst
  have hlow : ε ≤ ε₁ ∧ ε < ε₂ := by
    have := hε.2.trans hε₃
    rw [le_min_iff] at this
    exact ⟨this.1, by linarith⟩
  have hφ := h.isLiftedPair.isSheet_left
  obtain ⟨θ₀, hθ₀, hφθ⟩ := exists_angle_of_eqOn_edge hφ.contMDiff.continuous
    h.isCountPair.left.isSheet.contMDiff.continuous hφ.norm_eq_one
    h.isCountPair.left.isSheet.norm_eq_one h.isTurnedEdge.left
  refine ⟨Φ 1, ε, hχ, ⟨o, k + l, h.isCountPair.pos, h.isCountPair.isSideChoice,
    h.isCountPair.sidesAway, h.isShifted hΦ⟩, hst.1, (h.hasNormalRim hN hP hf.nonempty hΦ).1,
    (h.hasNormalRim hN hP hf.nonempty hΦ).2, fun Q hQ => (htaut hQ).1, fun Q hQ => (htaut hQ).2,
    ⟨hε.1, fun r hr => hwidth.2 r ⟨hr.1, hr.2.trans hε.2⟩⟩, hfill ε ⟨hε.1, hlow.1⟩,
    fun P' hP' _ => ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := hBchild P' hP'
  obtain ⟨σ, θ, hσ, hθ, hσθ, hn⟩ := hneck ε ⟨hε.1, hlow.2⟩ Q hQ
  have hB1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ P'.side, ‖φ (B t x)‖ = 1 := fun t ht x hx =>
    hφ.norm_eq_one _ (le_of_lt (P.cutHeight_nonneg_subset hε.1
      (hBside t ht x (hP'.cutHeight_nonneg hx))).1)
  obtain ⟨σ', θ', hσ', hθ', hσθ', hn'⟩ :=
    exists_necks_of_motion hφ.contMDiff.continuous hB hB0 hB1 hPQ hσ hθ hσθ hn
  refine ⟨σ', fun x => θ₀ x + θ' x, hσ', hθ₀.continuousOn.add hθ', fun x hx => ?_, hn'⟩
  rw [hσθ' x hx, hφθ x (show 0 ≤ P.height x from le_of_lt (hP'.side_subset hx).1),
    Circle.exp_add, Circle.coe_mul, mul_assoc]

end FurtherTheorems.ZeroSurgery

end
