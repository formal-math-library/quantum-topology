/-
The supports of the images of added unknowns.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Targets
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndBounds

/-!
# Supports of right-hand sides

The right-hand sides of a problem whose ends are those of operators with one end vanish off a
compact set without marked points.  So small changes of them are small in the weighted spaces.

## Main results

* `KnotContact.exists_eLpNorm_scale_smul_le`: small functions with given support.
* `KnotContact.DiscProblem.HasEnds.exists_isCompact`: the support.
* `KnotContact.DiscProblem.IsMarkedBy.exists_le_norm_sub`: its distance from the punctures.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace KnotContact

open ScaledHalfPlane (IsMarking IsWeight area scale)

/-- Small functions that vanish off a compact set without marked points. -/
theorem exists_eLpNorm_scale_smul_le {X : Finset ℂ} (hX : IsMarking X) {C : ℝ} {w : ℂ → ℝ}
    (hw : IsWeight X C w) {K : Set ℂ} (hK : IsCompact K) (hKX : K ⊆ upperHalf \ X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (D : ℂ → Vec) (η : ℝ), 0 ≤ η → (∀ z, ‖D z‖ ≤ η) →
      (∀ z ∈ upperHalf, z ∉ K → D z = 0) →
        eLpNorm (fun z => scale X z • D z) 4 (area X w) ≤ ENNReal.ofReal (B * η) := by
  let g (z : ℂ) : ℝ := (w z)⁻¹ * min (scale X z) (scale X z)⁻¹
  have hs : ContinuousOn (scale X) (upperHalf \ X) := ScaledHalfPlane.continuousOn_scale hX
  have hs₀ : ∀ z ∈ upperHalf \ X, 0 < scale X z := fun z hz => ScaledHalfPlane.scale_pos hX.1 hz.2
  have hg : ContinuousOn g (upperHalf \ X) :=
    (hw.contDiffOn.continuousOn.inv₀ fun z hz => (hw.pos z hz).ne').mul
      (continuous_min.comp_continuousOn (hs.prodMk (hs.inv₀ fun z hz => (hs₀ z hz).ne')))
  have hg₀ : ∀ z ∈ upperHalf \ X, 0 < g z := fun z hz =>
    mul_pos (inv_pos.2 (hw.pos z hz)) (lt_min (hs₀ z hz) (inv_pos.2 (hs₀ z hz)))
  have hgm : MemLp g 4 (area X w) := ScaledHalfPlane.memLp_area_of_norm_le hX hw hg (C := 1)
    one_pos fun z hz => by
      rw [Real.norm_of_nonneg (hg₀ z hz).le, mul_inv_cancel_left₀ (hw.pos z hz).ne', one_mul,
        Real.rpow_one]
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((hs.div hg fun z hz => (hg₀ z hz).ne').mono hKX)
  refine ⟨|B| * (eLpNorm g 4 (area X w)).toReal, by positivity, fun D η hη hD hD₀ => ?_⟩
  have h₁ : ∀ᵐ z ∂area X w, ‖scale X z • D z‖ ≤ ‖(|B| * η) • g z‖ := by
    filter_upwards [ScaledHalfPlane.ae_mem_area X w] with z hz
    have h₂ := hg₀ z hz
    by_cases hzK : z ∈ K
    · have h₃ := (hB z hzK).trans (le_abs_self B)
      rw [Pi.div_apply, norm_div, Real.norm_of_nonneg h₂.le, div_le_iff₀ h₂] at h₃
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h₂.le,
        Real.norm_of_nonneg (show 0 ≤ |B| * η by positivity), mul_right_comm]
      exact mul_le_mul h₃ (hD z) (norm_nonneg _) (by positivity)
    · rw [hD₀ z hz.1 hzK, smul_zero, norm_zero]
      exact norm_nonneg _
  refine (eLpNorm_mono_ae h₁).trans ((eLpNorm_const_smul (|B| * η) g 4 _).trans_le ?_)
  have h₂ : 0 ≤ |B| * η := by positivity
  rw [Real.enorm_of_nonneg h₂, mul_right_comm |B|, ENNReal.ofReal_mul h₂,
    ENNReal.ofReal_toReal hgm.2.ne]

namespace DiscProblem

variable {P : DiscProblem} {top : EndOperator} {C : Fin P.arity → EndOperator} {X : Finset ℂ}

/-- The images of the added unknowns vanish off a compact set without marked points. -/
theorem HasEnds.exists_isCompact (h : P.HasEnds top C) (hX : P.IsMarkedBy X) :
    ∃ K, IsCompact K ∧ K ⊆ upperHalf \ X ∧ ∀ j, ∀ z ∈ upperHalf, z ∉ K → P.image j =ᶠ[𝓝 z] 0 := by
  obtain ⟨η, hη, h⟩ := h.image_eq_zero
  refine ⟨Metric.closedBall 0 η⁻¹ ∩ (⋂ i, {z | η ≤ ‖z - P.puncture i‖}) ∩ upperHalf,
    ((isCompact_closedBall _ _).inter_right (isClosed_iInter fun i => isClosed_le continuous_const
      (by fun_prop))).inter_right ScaledHalfPlane.isClosed_upperHalf, fun z hz => ?_,
    fun j z hz hzK => ?_⟩
  · rw [hX.sdiff_eq]
    refine ⟨hz.2, fun i hi => hη.not_ge ?_⟩
    simpa [hi] using mem_iInter.1 hz.1.2 i
  · simp only [mem_inter_iff, hz, and_true, mem_closedBall_zero_iff, mem_iInter, mem_ofPred_eq,
      not_and_or, not_le, not_forall] at hzK
    rcases hzK with hzK | ⟨i, hi⟩
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hzK] with w hw
      refine h j w (.inl ?_)
      rw [← div_le_iff₀' hη, one_div]
      exact le_of_lt hw
    · have h₁ : Continuous fun w : ℂ => ‖w - P.puncture i‖ := by fun_prop
      filter_upwards [(isOpen_lt h₁ continuous_const).mem_nhds hi] with w hw
      exact h j w (.inr ⟨i, le_of_lt hw⟩)

/-- A compact set without marked points is bounded and away from the punctures, and so are the other
marked points. -/
theorem IsMarkedBy.exists_le_norm_sub (hX : P.IsMarkedBy X) {K : Set ℂ} (hK : IsCompact K)
    (hKX : K ⊆ upperHalf \ X) : ∃ d > 0, ∀ z ∈ K ∪ X, ‖z‖ ≤ d⁻¹ ∧
      ∀ i, z ≠ P.puncture i → d ≤ ‖z - P.puncture i‖ := by
  have hKX' : IsCompact (K ∪ X) := hK.union X.finite_toSet.isCompact
  obtain ⟨B, hB⟩ := hKX'.isBounded.exists_norm_le
  have h₁ (i : Fin P.arity) : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ z ∈ K ∪ X, z ≠ P.puncture i →
      d ≤ ‖z - P.puncture i‖ := by
    have h₂ : IsClosed (K ∪ (X \ {(P.puncture i : ℂ)} : Set ℂ)) :=
      hK.isClosed.union (X.finite_toSet.subset sdiff_subset).isClosed
    have h₃ : (P.puncture i : ℂ) ∈ (K ∪ (X \ {(P.puncture i : ℂ)} : Set ℂ))ᶜ := by
      simpa using fun h => (hKX h).2 ((hX.2 _).2 ⟨i, rfl⟩)
    obtain ⟨d, hd, h₄⟩ := Metric.isOpen_iff.1 h₂.isOpen_compl _ h₃
    filter_upwards [Ioo_mem_nhdsGT hd] with r hr z hz hzi
    by_contra! h₅
    refine h₄ (mem_ball_iff_norm.2 (h₅.trans hr.2)) ?_
    exact hz.imp id fun h => ⟨h, hzi⟩
  obtain ⟨d, hd, hd', hdB⟩ := ((eventually_all.2 h₁).and (eventually_mem_nhdsWithin.and
    (tendsto_inv_nhdsGT_zero.eventually_ge_atTop B))).exists
  exact ⟨d, hd', fun z hz => ⟨(hB z hz).trans hdB, fun i hi => hd i z hz hi⟩⟩

end DiscProblem

end KnotContact
end
