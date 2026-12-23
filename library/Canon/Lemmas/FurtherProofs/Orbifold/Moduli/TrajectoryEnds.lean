/-
Trajectories as connections with non-degenerate ends over the cylinder of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.NondegenerateEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Basic

/-!
# The ends of trajectories over orbifolds

A trajectory of a regular perturbation of the Chern-Simons function is a connection over the
cylinder with bounded derivatives which tends to non-degenerate connections at both ends.  Forms
which decay exponentially with their derivatives do not change this.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.hasNondegenerateEnds`: trajectories.
* `FurtherProofs.Orbifold.SliceTerm.HasNondegenerateEnds.add`: small changes.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (headForm norm_headForm pathForm tendsto_mul_exp)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Functions which decay exponentially at one end are small there. -/
private theorem exists_norm_le {N V : Type*} [NormedAddCommGroup V] {f : ℝ × N → V} {σ δ : ℝ}
    {C : ℝ≥0} (hσ : |σ| = 1) (hδ : 0 < δ) (h : ∀ p : ℝ × N, 0 ≤ σ * p.1 →
      ‖f p‖ₑ ≤ C * ENNReal.ofReal (Real.exp (-δ * |p.1|))) {η : ℝ} (hη : 0 < η) :
    ∃ R, ∀ p : ℝ × N, R < σ * p.1 → ‖f p‖ ≤ η := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((tendsto_mul_exp hδ C).eventually_le_const hη)
  refine ⟨max R 0, fun p hp => ?_⟩
  have h0 : 0 ≤ σ * p.1 := (le_max_right R 0).trans hp.le
  have h1 := h p h0
  rw [← one_mul |p.1|, ← hσ, ← abs_mul, abs_of_nonneg h0, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact h1.trans (hR _ ((le_max_left R 0).trans hp.le))

private theorem ofReal_exp_le_one {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    ENNReal.ofReal (Real.exp (-δ * s)) ≤ 1 := by
  rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_mul, neg_nonpos]
  positivity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace SliceTerm

/-- **Trajectories have non-degenerate ends.** -/
theorem IsTrajectory.hasNondegenerateEnds [T2Space N] [I.Boundaryless]
    {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hE : finrank ℝ E = 3) (hS : S.IsRegular)
    (hA : S.IsTrajectory X Y A) : S.HasNondegenerateEnds (pathForm A) := by
  obtain ⟨hX, δ, hδ, h1⟩ := hA.exists_orderSize_left_le hE
  obtain ⟨hY, δ', hδ', h2⟩ := hA.exists_orderSize_right_le hE
  obtain ⟨ε, hε, h3⟩ := hA.exists_orderSize_sub_left_le hE
  have hs := hA.isFlowLine.isConnectionPath
  refine ⟨hs.isConnection_pathForm, fun m => ?_, fun σ hσ => ?_⟩
  · obtain ⟨C, hC⟩ := h3 m
    obtain ⟨D, hD⟩ := hX.1.1.exists_orderSize_le m
    refine ⟨C + D, fun p => ?_⟩
    have h4 := MetricBundle.orderSize_add_le m (hs.isSmooth.sub hX.1.1.comp_snd)
      hX.1.1.comp_snd p
    simp only [sub_add_cancel] at h4
    refine (F.toMetricBundle.isParallel_headForm.orderSize_le (fun v => (norm_headForm v).le) m
      hs.isSmooth p).trans (h4.trans ?_)
    rw [ENNReal.coe_add]
    exact add_le_add
      ((hC p).trans (mul_le_of_le_one_right zero_le (ofReal_exp_le_one hε (le_max_right _ _))))
      ((F.forms.orderSize_cylinder m hX.1.1 p).trans_le (hD p.2))
  · have h4 {Z : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {δ : ℝ} (hδ : 0 < δ) (h : ∃ C : ℝ≥0,
        ∀ p : ℝ × N, 0 ≤ σ * p.1 → F.forms.cylinder.orderSize 0 (fun p => A p.1 p.2 - Z p.2) p ≤
          C * ENNReal.ofReal (Real.exp (-δ * |p.1|))) (η : ℝ) (hη : 0 < η) :
        ∃ R, ∀ p : ℝ × N, R < σ * p.1 → ‖pathForm A p - headForm 3 ℍ[ℝ] (Z p.2)‖ ≤ η := by
      obtain ⟨C, hC⟩ := h
      obtain ⟨R, hR⟩ := exists_norm_le hσ hδ (fun p hp =>
        (MetricBundle.orderSize_zero ..).symm.trans_le (hC p hp)) hη
      exact ⟨R, fun p hp => ((congrArg norm (map_sub (headForm 3 ℍ[ℝ]) _ _).symm).trans
        (norm_headForm _)).trans_le (hR p hp)⟩
    rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
    · exact ⟨Y, hY.1, hS Y hY, h4 hδ' (by simpa using h2 0)⟩
    · exact ⟨X, hX.1, hS X hX, h4 hδ (by simpa using h1 0)⟩

/-- **Exponentially small changes** keep non-degenerate ends. -/
theorem HasNondegenerateEnds.add [I.Boundaryless] {A a : ℝ × N → FormSpace}
    (hA : S.HasNondegenerateEnds A) (ha : F.cylinder.IsConnection a)
    (h : ∀ m, ∃ δ > 0, ∃ C : ℝ≥0, ∀ p, F.cylinder.forms.orderSize m a p ≤ C * ENNReal.ofReal
      (Real.exp (-δ * |p.1|))) : S.HasNondegenerateEnds (A + a) where
  isConnection := hA.isConnection.add ha
  orderSize_le m := by
    obtain ⟨K, hK⟩ := hA.orderSize_le m
    obtain ⟨δ, hδ, C, hC⟩ := h m
    refine ⟨K + C, fun p => (MetricBundle.orderSize_add_le m hA.isConnection.1 ha.1 p).trans ?_⟩
    rw [ENNReal.coe_add]
    exact add_le_add (hK p)
      ((hC p).trans (mul_le_of_le_one_right zero_le (ofReal_exp_le_one hδ (abs_nonneg _))))
  exists_end σ hσ := by
    obtain ⟨X, hX, hk, hX'⟩ := hA.exists_end σ hσ
    refine ⟨X, hX, hk, fun η hη => ?_⟩
    obtain ⟨δ, hδ, C, hC⟩ := h 0
    obtain ⟨R, hR⟩ := hX' (η / 2) (half_pos hη)
    obtain ⟨R', hR'⟩ := exists_norm_le hσ hδ (fun p _ =>
      (MetricBundle.orderSize_zero ..).symm.trans_le (hC p)) (half_pos hη)
    refine ⟨max R R', fun p hp => ?_⟩
    rw [Pi.add_apply, add_sub_right_comm]
    exact (norm_add_le_of_le (hR p ((le_max_left _ _).trans_lt hp))
      (hR' p ((le_max_right _ _).trans_lt hp))).trans_eq (add_halves η)

end SliceTerm

end FurtherProofs.Orbifold
