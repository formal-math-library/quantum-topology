/-
Times near which connections with bounded energy on a four-orbifold with ends have little energy.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Loud
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.BoundedEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Energy
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.QuietEnds

/-!
# Quiet times

Connections on a four-orbifold with cylindrical ends have bounded energy up to times which tend to
infinity.  Then there are earlier such times near which they have little energy.

## Main results

* `FurtherProofs.Orbifold.exists_quiet_of_measure`: quiet times for measures.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_quiet`: quiet times for connections.
* `FurtherProofs.Orbifold.IsEndSystem.tendsto_charge_before`: the charge before these times.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (exists_window)

/-- **Quiet times** of measures which are bounded before the times `ρ n`. -/
theorem exists_quiet_of_measure {M ι : Type*} [MeasurableSpace M] {l : Ultrafilter ι} {τ : M → ℝ}
    (hτ : Measurable τ) {μ : ι → Measure M} (hμ : ∀ n R, μ n {x | τ x ≤ R} ≠ ⊤) {ρ : ι → ℝ}
    (hρ : Tendsto ρ l atTop) (hC : ∃ C : ℝ≥0, ∀ᶠ n in l, μ n {x | τ x < ρ n} ≤ C) :
    ∃ t : ι → ℝ, Tendsto t l atTop ∧ (∀ r, ∀ᶠ n in l, t n + r ≤ ρ n) ∧ ∀ δ > 0, ∃ R, ∀ r,
      ∀ᶠ n in l, μ n {x | R < τ x ∧ τ x < t n + r} ≤ ENNReal.ofReal δ := by
  obtain ⟨C, hC⟩ := hC
  set f : ι → ℝ → ℝ≥0∞ := fun n R => μ n {x | τ x ≤ R ∧ τ x < ρ n}
  have hf (n : ι) (R : ℝ) : f n R ≠ ⊤ :=
    ne_top_of_le_ne_top (hμ n R) (measure_mono fun x hx => hx.1)
  have hm (n : ι) : Monotone (f n) := fun R R' h => measure_mono fun x hx => ⟨hx.1.trans h, hx.2⟩
  obtain ⟨t, ht, htρ, h⟩ := exists_window l (G := fun n R => (f n R).toReal)
    (fun n R R' h => ENNReal.toReal_mono (hf n R') (hm n h)) (C := C) (fun R => by
      filter_upwards [hC] with n hn
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_coe_of_le_coe ((measure_mono fun x hx => hx.2).trans hn)) hρ
  refine ⟨t, ht, htρ, fun δ hδ => ?_⟩
  obtain ⟨R, hR⟩ := h δ hδ
  refine ⟨R, fun r => ?_⟩
  filter_upwards [hR r, htρ r, ht.eventually_ge_atTop (R - r)] with n h1 h2 h3
  have hS : MeasurableSet {x | R < τ x ∧ τ x < t n + r} :=
    (measurableSet_lt measurable_const hτ).inter (measurableSet_lt hτ measurable_const)
  have h4 : f n R + μ n {x | R < τ x ∧ τ x < t n + r} ≤ f n (t n + r) := by
    rw [← measure_union (disjoint_left.2 fun x hx hx' => hx.1.not_gt hx'.1) hS]
    refine measure_mono (union_subset (fun x hx => ⟨?_, hx.2⟩) fun x hx => ⟨hx.2.le, ?_⟩)
    · exact hx.1.trans (by linarith)
    · exact hx.2.trans_le h2
  have h5 := ne_top_of_le_ne_top (hf n _) (le_add_self.trans h4)
  have h6 := ENNReal.toReal_mono (hf n _) h4
  rw [ENNReal.toReal_add (hf n R) h5] at h6
  rw [ENNReal.le_ofReal_iff_toReal_le h5 hδ.le]
  linarith

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ ι : Type*}
  {A : ι → M → FormSpace} {t : ι → ℝ}

namespace QuaternionBundle.Ends

variable {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

omit [I.Boundaryless] in
/-- Near quiet times there is little energy. -/
theorem tendsto_lintegral_of_quiet {l : Filter ι} (ht : Tendsto t l atTop)
    (hq : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r},
      F.endDensity W.time (A n) x ∂T.volume ≤ ENNReal.ofReal δ) (r : ℝ) :
    Tendsto (fun n => ∫⁻ x in {x | |W.time x - t n| ≤ r}, F.endDensity W.time (A n) x ∂T.volume) l
      (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨δ', hδ'0, hδ'⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
  obtain ⟨R, hR⟩ := hq δ' (ENNReal.ofReal_pos.1 hδ'.1)
  filter_upwards [hR (r + 1), ht.eventually_gt_atTop (R + r)] with n h1 h2
  refine (lintegral_mono_set fun x hx => ?_).trans (h1.trans hδ'.2.le)
  obtain ⟨h3, h4⟩ := abs_le.1 (show |W.time x - t n| ≤ r from hx)
  exact ⟨by linarith, by linarith⟩

variable [T2Space M]

/-- The energy up to a given time is finite. -/
theorem withDensity_endDensity_ne_top {A : M → FormSpace} (hA : F.IsConnection A) (R : ℝ) :
    T.volume.withDensity (F.endDensity W.time A) {x | W.time x ≤ R} ≠ ⊤ := by
  rw [withDensity_apply _
    (measurableSet_le W.isEndSystem.contMDiff.continuous.measurable measurable_const)]
  exact ((lintegral_mono fun x => (F.isEnergyPart_endDensity W.time).le A x).trans_lt
    ((continuous_energyDensity hA).continuousOn.integrableOn_compact
      (W.isEndSystem.isCompact_le R)).lintegral_lt_top).ne

/-- **Quiet times** of connections with bounded energy before the times `ρ n`. -/
theorem exists_quiet {l : Ultrafilter ι} {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop)
    (hA : ∀ n, F.IsConnection (A n)) (hE : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x in {x | W.time x < ρ n}, F.endDensity W.time (A n) x ∂T.volume ≤ C) :
    ∃ t : ι → ℝ, Tendsto t l atTop ∧ (∀ r, ∀ᶠ n in l, t n + r ≤ ρ n) ∧
      ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r},
        F.endDensity W.time (A n) x ∂T.volume ≤ ENNReal.ofReal δ := by
  have hτ : Measurable W.time := W.isEndSystem.contMDiff.continuous.measurable
  have hm (R r : ℝ) : MeasurableSet {x | R < W.time x ∧ W.time x < r} :=
    (measurableSet_lt measurable_const hτ).inter (measurableSet_lt hτ measurable_const)
  have h := exists_quiet_of_measure (l := l) hτ
    (fun n R => W.withDensity_endDensity_ne_top (hA n) R) hρ (hE.imp fun C hC => hC.mono fun n hn =>
      (withDensity_apply _ (measurableSet_lt hτ measurable_const)).trans_le hn)
  simpa only [withDensity_apply _ (hm _ _)] using h

end QuaternionBundle.Ends

variable [T2Space M] [J.Boundaryless] [Finite κ] {τ : M → ℝ} {Φ : κ → T.End J} {l : Filter ι}

/-- **The charge before given times** of connections `B n`, if other connections `A n` agree with
them there and have little charge later. -/
theorem IsEndSystem.tendsto_charge_before (hΦ : IsEndSystem τ Φ) {B : ι → M → FormSpace}
    (ht : Tendsto t l atTop) (hA : ∀ n, F.IsConnection (A n))
    (hAB : ∀ n x, τ x ≤ t n → A n x = B n x) {c : ℝ}
    (hc : Tendsto (fun n => F.charge (A n)) l (𝓝 c))
    (h : Tendsto (fun n => ∫⁻ x in {x | t n ≤ τ x}, ‖F.chargeDensity (A n) x‖ₑ ∂T.volume) l (𝓝 0)) :
    Tendsto (fun n => (Real.pi ^ 2)⁻¹ * ∫ x in {x | τ x ≤ t n}, F.chargeDensity (B n) x
      ∂T.volume) l (𝓝 c) := by
  have hτ : Continuous τ := hΦ.contMDiff.continuous
  obtain ⟨C, hC⟩ := hΦ.exists_volume_Icc_le
  have h1 : Tendsto (fun n => ∫ x in {x | t n ≤ τ x}, F.chargeDensity (A n) x ∂T.volume) l
      (𝓝 0) := by
    refine squeeze_zero_norm (fun n => norm_integral_le_lintegral_norm _) ?_
    simp only [ofReal_norm]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have h2 := hc.sub (h1.const_mul (Real.pi ^ 2)⁻¹)
  rw [mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0, h.eventually_lt_const ENNReal.zero_lt_top] with n h0 hn
  have hm : MeasurableSet {x | τ x ≤ t n} := measurableSet_le hτ.measurable measurable_const
  have hnull : T.volume {x | τ x = t n} = 0 := by
    refine measure_mono_null (fun x (hx : τ x = t n) => ?_) (nonpos_iff_eq_zero.1
      ((hC (t n) (t n)).trans_eq (by simp)))
    exact ⟨hx ▸ h0, hx.ge, hx.le⟩
  have hf := QuaternionBundle.continuous_chargeDensity (hA n)
  have hi : Integrable (F.chargeDensity (A n)) T.volume := by
    rw [← integrableOn_univ, ← show {x | τ x ≤ t n} ∪ {x | t n ≤ τ x} = univ from
      eq_univ_of_forall fun x => le_total (τ x) (t n)]
    exact (hf.continuousOn.integrableOn_compact (hΦ.isCompact_le (t n))).union
      ⟨hf.aestronglyMeasurable, hn⟩
  have h3 : ∫ x in {x | τ x ≤ t n}ᶜ, F.chargeDensity (A n) x ∂T.volume =
      ∫ x in {x | t n ≤ τ x}, F.chargeDensity (A n) x ∂T.volume := by
    refine setIntegral_congr_set ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    exact propext ⟨fun h => (not_le.1 (show ¬τ x ≤ t n from h)).le, fun h =>
      not_le.2 (lt_of_le_of_ne h (Ne.symm hx))⟩
  have h4 : ∫ x in {x | τ x ≤ t n}, F.chargeDensity (A n) x ∂T.volume =
      ∫ x in {x | τ x ≤ t n}, F.chargeDensity (B n) x ∂T.volume := by
    refine setIntegral_congr_ae hm ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hx'
    have h5 : A n =ᶠ[𝓝 x] B n := (hτ.continuousAt.eventually_lt continuousAt_const
      (lt_of_le_of_ne hx' hx)).mono fun y hy => hAB n y hy.le
    simp only [QuaternionBundle.chargeDensity, QuaternionBundle.curvature_congr h5]
  rw [QuaternionBundle.charge, ← integral_add_compl hm hi, h3, h4]
  ring

end FurtherProofs.Orbifold
