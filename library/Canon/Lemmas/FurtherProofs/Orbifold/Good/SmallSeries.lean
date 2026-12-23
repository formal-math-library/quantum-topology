/-
Series of perturbations with regular instantons and a small constant over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceCoefficients
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmallMultiple
import Canon.Lemmas.FurtherProofs.Orbifold.Good.GenericSeries

/-!
# Generic series with a small constant

The critical connections of a perturbation of the Chern-Simons function may be non-degenerate, and
countably many terms may vanish near them.  Then there is a series of these terms which makes all
instantons regular at which the linearised equation is onto together with the terms.  The constant
in the estimates of the series is as small as one likes.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_isSeries_bound_le`
-/

open scoped Quaternion NNReal
open Set

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N] [ConnectedSpace N]
  [IsNearlyDouble I N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {R : ℕ → SliceTerm F}

/-- **A generic series with a small constant.** -/
theorem IsRegular.exists_isSeries_bound_le (hS : S.IsRegular) (hS' : S.IsSmoothTerm)
    (hR : ∀ i, S.IsDirection (R i)) {η : ℝ≥0} (hη : 0 < η) :
    ∃ (c : ℕ → ℝ) (W : SliceTerm F), W.IsSmoothTerm ∧ W.bound ≤ η ∧ IsSeries R c W ∧
      (S + W).IsRegular ∧ (∀ X, (S + W).IsCritical X ↔ S.IsCritical X) ∧
        ∀ A, (S + W).IsInstanton A → (S + W).IsRegularWith (range R) A →
          (S + W).IsRegularWith ∅ A := by
  obtain ⟨B, hB⟩ := hS.exists_forall_isRegularWith_empty hS' hR
  obtain ⟨v, M, hv, hvB, hM⟩ := exists_forall_tsum (fun i => (hR i).isSmoothTerm) B
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := exists_forall_smul_bound_le (F := F) (M 0) hη
  have hκ' : (κ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hκ0.ne'
  have h1 (c : ℕ → ℝ) (hc : ∀ i, |c i| ≤ (κ * v i : ℝ≥0)) :
      ∃ W : SliceTerm F, (W.IsSmoothTerm ∧ IsSeries R c W) ∧ W.bound ≤ η := by
    obtain ⟨Q, hQ, hQM, -, h⟩ := hM (fun i => (κ : ℝ)⁻¹ * c i) fun i => by
      rw [nnnorm_mul, nnnorm_inv, NNReal.nnnorm_eq, inv_mul_le_iff₀ hκ0]
      exact hc i
    obtain ⟨W, hW, hWη, h2, h3, h4⟩ := hκ Q hQ (hQM 0)
    refine ⟨W, ⟨hW, fun {A} hA => ?_, fun {A} x hA => ?_, fun {A a} x hA ha => ?_⟩, hWη⟩
    · rw [h2]
      refine ((h A hA).1.mul_left (κ : ℝ)).congr_fun fun i => ?_
      rw [← mul_assoc, mul_inv_cancel_left₀ hκ']
    · rw [h3]
      refine (((h A hA).2.1 x).const_smul (κ : ℝ)).congr_fun fun i => ?_
      rw [smul_smul, mul_inv_cancel_left₀ hκ']
    · rw [h4]
      refine (((h A hA).2.2 a ha x).const_smul (κ : ℝ)).congr_fun fun i => ?_
      rw [smul_smul, mul_inv_cancel_left₀ hκ']
  have h2 (c : lp (fun _ : ℕ => ℝ) 1) : ∃ W : SliceTerm F,
      (W.IsSmoothTerm ∧ IsSeries R (fun i => c i * (κ * v i : ℝ≥0)) W) ∧
        (‖c‖ ≤ 1 → W.bound ≤ η) := by
    by_cases hc : ‖c‖ ≤ 1
    · refine (h1 _ fun i => ?_).imp fun W hW => ⟨hW.1, fun _ => hW.2⟩
      rw [abs_mul, NNReal.abs_eq]
      exact mul_le_of_le_one_left (NNReal.coe_nonneg _)
        ((lp.norm_apply_le_norm one_ne_zero c i).trans hc)
    · obtain ⟨W, hW⟩ := exists_forall_isSeries_mul fun c hc => (h1 c hc).imp fun _ h => h.1
      exact ⟨W c, hW c, fun h => (hc h).elim⟩
  choose W hW hWη using h2
  obtain ⟨δ, hδ, h3, Z, hZ, h4⟩ := hB (fun i => κ * v i) (fun i => mul_pos hκ0 (hv i))
    (NNReal.summable_of_le (fun i => mul_le_mul' (mul_le_of_le_one_left' hκ1) le_rfl) hvB) W
    (fun c => (hW c).1) fun c => (hW c).2
  obtain ⟨c, hc, hcZ⟩ := (dense_of_mem_residual hZ).inter_open_nonempty _ Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self (lt_min hδ one_pos)⟩
  rw [mem_ball_zero_iff, lt_min_iff] at hc
  exact ⟨_, W c, (hW c).1, hWη c hc.2.le, (hW c).2, (h3 c hc.1).1, (h3 c hc.1).2, h4 c hcZ hc.1⟩

end FurtherProofs.Orbifold.SliceTerm
