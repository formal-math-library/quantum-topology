/-
The derivatives of the velocity of a gradient line decay.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.StripGain
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Decay of the velocity with all derivatives

If the velocity of a gradient line decays exponentially, then so do its derivatives of all orders.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.expDecays_velocity`.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ExpDecays expDecays_zero_iff isClosed_strip isCompact_strip
  mem_strip pathVelocity strip strip_subset_strip)

/-- The distance from the start of a path whose velocity decays exponentially. -/
private theorem norm_sub_le_of_exp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B B' : ℝ → V} {C δ s s₀ : ℝ} (hδ : 0 < δ) (hB : ∀ r, s₀ ≤ r → HasDerivAt B (B' r) r)
    (h : ∀ r, s₀ ≤ r → ‖B' r‖ ≤ C * Real.exp (-δ * r)) (hs : s₀ ≤ s) :
    ‖B s - B s₀‖ ≤ C / δ * (Real.exp (-δ * s₀) - Real.exp (-δ * s)) := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun r => B r - B s₀) (f' := B')
    (B := fun r => C / δ * (Real.exp (-δ * s₀) - Real.exp (-δ * r)))
    (B' := fun r => C * Real.exp (-δ * r)) (a := s₀) (b := s) ?_ ?_ (by simp) (fun r => ?_)
    (fun r hr => h r hr.1) ⟨hs, le_rfl⟩
  · exact fun r hr => ((hB r hr.1).continuousAt.sub continuousAt_const).continuousWithinAt
  · exact fun r hr => ((hB r hr.1).sub_const _).hasDerivWithinAt
  · have h1 := (((hasDerivAt_id r).const_mul (-δ)).exp.const_sub (Real.exp (-δ * s₀))).const_mul
      (C / δ)
    refine h1.congr_deriv ?_
    field_simp
    simp

/-- The times in a late strip are late. -/
private theorem sub_le_of_mem_strip {N : Type*} {r s ε : ℝ} (hε : |ε| = 1) {p : ℝ × N}
    (hp : p ∈ strip N r (ε * s)) : s - r ≤ ε * p.1 := by
  rw [mem_strip, abs_le] at hp
  rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> linarith

/-- Bounds on late strips. -/
private theorem exists_enorm_le_exp {V N : Type*} [NormedAddCommGroup V] {v : ℝ → N → V}
    {a C δ ε : ℝ} (hδ : 0 < δ) (hε : |ε| = 1)
    (hv : ∀ t, a < ε * t → ∀ x, ‖v t x‖ ≤ C * Real.exp (-δ * (ε * t))) :
    ∃ Λ : ℝ≥0, ∀ᶠ s in atTop, ∀ p ∈ strip N 2 (ε * s),
      ‖v p.1 p.2‖ₑ ≤ Λ * ENNReal.ofReal (Real.exp (-δ * s)) := by
  refine ⟨(|C| * Real.exp (δ * 2)).toNNReal, (eventually_gt_atTop (a + 2)).mono fun s hs p hp => ?_⟩
  have h1 := sub_le_of_mem_strip hε hp
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (hv p.1 ((lt_sub_iff_add_lt.2 hs).trans_le h1) p.2)).trans ?_
  rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_)
    (Real.exp_pos _).le (abs_nonneg C))
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} [CompactSpace N] [T2Space N]

namespace SliceTerm.IsFlowLine

variable {S : SliceTerm F} {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a C δ ε : ℝ}

omit [T2Space N] [I.Boundaryless] in
/-- The connections are bounded at late times. -/
private theorem exists_enorm_le (hδ : 0 < δ) (hε : |ε| = 1) (h : S.IsFlowLine {t | a < ε * t} A)
    (hv : ∀ t, a < ε * t → ∀ x, ‖pathVelocity A t x‖ ≤ C * Real.exp (-δ * (ε * t))) :
    ∃ Λ : ℝ≥0, ∀ᶠ s in atTop, ∀ p ∈ strip N 2 (ε * s), ‖A p.1 p.2‖ₑ ≤ Λ := by
  have hε2 : ε * ε = 1 := by rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> norm_num
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (h.isConnectionPath.isConnection (ε * (a + 1))).1.continuous_norm.continuousOn
  refine ⟨(B + C / δ * Real.exp (-δ * (a + 1))).toNNReal,
    (eventually_gt_atTop (a + 3)).mono fun s hs p hp => ?_⟩
  have h1 := sub_le_of_mem_strip hε hp
  have h2 := norm_sub_le_of_exp (B := fun r => A (ε * r) p.2) (C := C) (s := ε * p.1)
    (s₀ := a + 1) (B' := fun r => ε • pathVelocity A (ε * r) p.2) hδ (fun r hr => ?_)
    (fun r hr => ?_) (by linarith)
  · have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
      (hv p.1 (by linarith) p.2)) (Real.exp_pos _)
    simp only [← mul_assoc, hε2, one_mul] at h2
    have h3 : C / δ * Real.exp (-δ * ε * p.1) ≥ 0 := by positivity
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_le_norm_add_norm_sub' _ _).trans
      (add_le_add ((le_abs_self _).trans (hB p.2 (mem_univ _))) (h2.trans ?_)))
    rw [mul_sub]
    linarith
  · have hr' : a < ε * (ε * r) := by rw [← mul_assoc, hε2]; linarith
    have h3 := h.hasDerivAt (ε * r) hr' p.2
    rw [← h.velocity_eq hr'] at h3
    exact h3.scomp r (hasDerivAt_const_mul ε)
  · have h3 := hv (ε * r) (by rw [← mul_assoc, hε2]; linarith) p.2
    rw [← mul_assoc ε, hε2, one_mul] at h3
    rwa [norm_smul, Real.norm_eq_abs, hε, one_mul]

/-- **The velocity on late strips** is small with its derivatives. -/
theorem expDecays_stripSize_velocity (hE : finrank ℝ E = 3) (hδ : 0 < δ) (hε : |ε| = 1)
    (h : S.IsFlowLine {t | a < ε * t} A)
    (hv : ∀ t, a < ε * t → ∀ x, ‖pathVelocity A t x‖ ≤ C * Real.exp (-δ * (ε * t))) (m : ℕ) :
    ExpDecays δ fun s => F.forms.stripSize m (fun p => pathVelocity A p.1 p.2) 1 (ε * s) := by
  have : SecondCountableTopology N := OrbifoldSpace.secondCountableTopology_quotient I N
  have hs := h.isConnectionPath.isSmooth
  have hs' := h.isConnectionPath.velocity.isSmooth
  obtain ⟨Λ₀, h0⟩ := exists_enorm_le hδ hε h hv
  obtain ⟨Q₀, h1⟩ := exists_enorm_le_exp hδ hε hv
  induction m with
  | zero =>
    refine ⟨Q₀ * (T.cylinder.volume (strip N 1 0) ^ (1 / 2 : ℝ)).toNNReal, h1.mono fun s hs => ?_⟩
    refine (eLpNorm_mono_enorm_ae (g := fun _ : ℝ × N => Q₀ * ENNReal.ofReal (Real.exp (-δ * s)))
      ((ae_restrict_iff' isClosed_strip.measurableSet).2 (ae_of_all _ fun p hp =>
        hs p (strip_subset_strip (by norm_num) hp)))).trans ?_
    have h2 := T.eLpNorm_strip_add (fun _ => Q₀ * ENNReal.ofReal (Real.exp (-δ * s))) 2 1 0 (ε * s)
    rw [zero_add] at h2
    rw [← h2, eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top, Measure.restrict_apply_univ,
      ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg one_half_pos.le
        isCompact_strip.measure_ne_top), enorm_eq_self, ENNReal.toReal_ofNat, mul_right_comm]
  | succ m ih =>
    have h2 := MetricBundle.expDecays_stripSize_three hε hs' ih
    have h3 : ExpDecays δ fun s =>
        F.forms.stripSize m (fun p => pathVelocity A p.1 p.2) 2 (ε * s) :=
      h2.mono (Eventually.of_forall fun s => MetricBundle.stripSize_mono (by norm_num))
    have h4 := MetricBundle.expDecays_stripSize_three hε hs
      (MetricBundle.expDecays_zero_stripSize hs hδ hε h3)
    obtain ⟨Λ, h5⟩ := expDecays_zero_iff.1 h4
    obtain ⟨Q, h6⟩ := h2
    obtain ⟨D, hD⟩ := S.exists_eLpNorm_velocity_succ_le hE m (max Λ₀ Λ)
    refine ⟨D * (1 + max Q₀ Q), ?_⟩
    filter_upwards [h0, h1, h5, h6, eventually_gt_atTop (a + 3)] with s h0 h1 h5 h6 hs
    have h7 := hD A (ε * s) ((1 + max Q₀ Q) * (Real.exp (-δ * s)).toNNReal) (h.mono fun t ht => ?_)
      ?_ (fun p hp => ⟨(h0 p hp).trans ?_, (h1 p hp).trans ?_⟩) (h5.trans ?_) (h6.trans ?_)
    · rw [ENNReal.coe_mul, mul_assoc]
      exact h7
    · change a < ε * t
      rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> linarith [ht.1, ht.2]
    · exact mul_ne_zero (by positivity) (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'
    · exact ENNReal.coe_le_coe.2 (le_max_left _ _)
    · rw [ENNReal.coe_mul]
      exact mul_le_mul' (ENNReal.coe_le_coe.2 ((le_max_left _ _).trans le_add_self)) le_rfl
    · exact ENNReal.coe_le_coe.2 (le_max_right _ _)
    · rw [ENNReal.coe_mul]
      exact mul_le_mul' (ENNReal.coe_le_coe.2 ((le_max_right _ _).trans le_add_self)) le_rfl

/-- **The velocity decays exponentially with all derivatives.** -/
theorem expDecays_velocity (hE : finrank ℝ E = 3) (hδ : 0 < δ) (hε : |ε| = 1)
    (h : S.IsFlowLine {t | a < ε * t} A)
    (hv : ∀ t, a < ε * t → ∀ x, ‖pathVelocity A t x‖ ≤ C * Real.exp (-δ * (ε * t))) (m : ℕ) :
    ExpDecays δ fun s => ⨆ x, F.forms.cylinder.orderSize m (fun p => pathVelocity A p.1 p.2)
      (ε * s, x) := by
  have : SecondCountableTopology N := OrbifoldSpace.secondCountableTopology_quotient I N
  obtain ⟨D, hD⟩ := F.forms.exists_orderSize_le_stripSize m
  exact ((h.expDecays_stripSize_velocity hE hδ hε hv (m + finrank ℝ (ℝ × E))).const_mul D).mono
    (Eventually.of_forall fun s => iSup_le fun x =>
      hD _ h.isConnectionPath.velocity.isSmooth (ε * s, x))

end SliceTerm.IsFlowLine

end FurtherProofs.Orbifold
