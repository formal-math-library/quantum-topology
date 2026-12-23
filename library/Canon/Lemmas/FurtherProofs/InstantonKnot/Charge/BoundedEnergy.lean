/-
The volume of the ends of a four-manifold between two times, and the energy of connections there.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.CutLimit

/-!
# Energy between two times

On the ends of a four-manifold the time has a bounded density: the volume between two times is at
most a multiple of the difference of the times.  So connections have bounded energy between
successive integral times if they solve a perturbed equation of anti-self-duality up to a
square-integrable error and the energy which counts on the ends is finite.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_map_restrict_le`: the density of the time.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_volume_Icc_le`: the volume between two times.
* `FurtherProofs.InstantonKnot.Perturbation.hasBoundedEnergy`: the energy of connections.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}

/-- **The time has a bounded density** on the ends. -/
theorem IsEndSystem.exists_map_restrict_le {n : ℕ} {T : MetricFrame I M (n + 1)}
    {Φ : κ → T.End J} (h : IsEndSystem τ Φ) :
    ∃ V : ℝ≥0, (T.volume.restrict {x | 0 < τ x}).map τ ≤ V • volume := by
  have := Fintype.ofFinite κ
  have hτ : Measurable τ := h.contMDiff.continuous.measurable
  have hfin (k : κ) : (Φ k).frame.volume univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  have hk (k : κ) {s : Set ℝ} (hs : MeasurableSet s) :
      T.volume (τ ⁻¹' s ∩ (Φ k).map.target) ≤ (Φ k).frame.volume univ * volume s := by
    have h1 : MeasurableSet (τ ⁻¹' s) := hτ hs
    rw [← Measure.restrict_apply h1, ← (Φ k).isIdentification.map_restrict,
      Measure.map_apply_of_aemeasurable (Φ k).isIdentification.aemeasurable h1,
      Measure.restrict_apply' (Φ k).map.open_source.measurableSet, MetricFrame.volume_cylinder]
    have h2 : (Φ k).map ⁻¹' (τ ⁻¹' s) ∩ (Φ k).map.source ⊆
        ((fun t => (Φ k).sign * t) ⁻¹' s) ×ˢ univ := fun p hp => by
      refine ⟨?_, mem_univ _⟩
      rw [mem_preimage, ← h.apply_map k p hp.2]
      exact hp.1
    refine (measure_mono h2).trans_eq ?_
    rw [Measure.prod_prod, mul_comm]
    congr 1
    rcases mul_self_eq_one_iff.1 (Φ k).sign_mul_self with h3 | h3 <;> rw [h3]
    · simp
    · simp
  refine ⟨∑ k, ((Φ k).frame.volume univ).toNNReal, Measure.le_iff.2 fun s hs => ?_⟩
  rw [Measure.map_apply hτ hs, Measure.restrict_apply (hτ hs), ← h.iUnion_target, inter_iUnion,
    Measure.smul_apply, ENNReal.smul_def, ENNReal.ofNNReal_finsetSum, smul_eq_mul, Finset.sum_mul]
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [ENNReal.coe_toNNReal (hfin k)]
  exact hk k hs

/-- **The volume of the ends between two times.** -/
theorem IsEndSystem.exists_volume_Icc_le {n : ℕ} {T : MetricFrame I M (n + 1)} {Φ : κ → T.End J}
    (h : IsEndSystem τ Φ) : ∃ C : ℝ≥0, ∀ a b : ℝ,
      T.volume {x | 0 < τ x ∧ τ x ∈ Icc a b} ≤ C * ENNReal.ofReal (b - a) := by
  obtain ⟨V, hV⟩ := h.exists_map_restrict_le
  have hτ : Measurable τ := h.contMDiff.continuous.measurable
  refine ⟨V, fun a b => ?_⟩
  have h1 := hV (Icc a b)
  rw [Measure.map_apply hτ measurableSet_Icc, Measure.restrict_apply (hτ measurableSet_Icc),
    inter_comm, Measure.smul_apply, Real.volume_Icc] at h1
  exact h1

variable [I.Boundaryless]
  {T : MetricFrame I M (3 + 1)} {F : QuaternionBundle T} {Φ : κ → T.End J} {A : M → FormSpace}

/-- **The energy of connections between two times.** -/
theorem Perturbation.hasBoundedEnergy (P : Perturbation F) (hΦ : IsEndSystem τ Φ)
    (hA : F.IsConnection A) (h : ∫⁻ x, F.endDensity τ A x ∂T.volume ≠ ⊤)
    (hP : eLpNorm (P.equation A) 2 T.volume ≠ ⊤) : F.HasBoundedEnergy τ A := by
  obtain ⟨C, hC⟩ := hΦ.exists_volume_Icc_le
  set K : ℝ≥0∞ := 3 * ∫⁻ x, F.endDensity τ A x ∂T.volume +
    (4 * eLpNorm (P.equation A) 2 T.volume ^ 2 + 4 * P.bound ^ 2 * C)
  have hK : K ≠ ⊤ := by finiteness
  refine ⟨K.toReal, (eventually_ge_atTop 1).mono fun n hn => ?_⟩
  have h1 := P.setLIntegral_energyDensity_le hA τ {x | τ x ∈ Icc (n : ℝ) (n + 1)}
  have h2 : T.volume {x | τ x ∈ Icc (n : ℝ) (n + 1)} ≤ C := by
    refine (measure_mono fun x hx => ?_).trans ((hC n (n + 1)).trans_eq (by simp))
    exact ⟨(Nat.cast_pos.2 hn).trans_le hx.1, hx⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (F.energyDensity_nonneg A))
    (QuaternionBundle.continuous_energyDensity hA).aestronglyMeasurable]
  refine ENNReal.toReal_mono hK (h1.trans (add_le_add ?_ (add_le_add ?_ ?_)))
  · exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
  · exact mul_le_mul' le_rfl (pow_le_pow_left' (eLpNorm_mono_measure _ Measure.restrict_le_self) 2)
  · exact mul_le_mul' le_rfl h2

end FurtherProofs.InstantonKnot
