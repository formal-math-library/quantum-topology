/-
Imaginary sections with small covariant derivatives on closed manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Morrey

/-!
# Nearly parallel sections

Let a connection on a closed manifold have a gap, that is, no parallel imaginary sections.  Then
the supremum of an imaginary section is bounded by its covariant derivative.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap.exists_enorm_le`: the bound by a norm in
  a Lebesgue space.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap.exists_norm_le`: the bound by the supremum.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N]
  [CompactSpace N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
  {X : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Imaginary sections are bounded by their covariant derivatives**, if the connection has a
gap. -/
theorem HasGap.exists_enorm_le {c : ℝ≥0} (hc : F.HasGap X c) (hX : F.forms.IsSmooth X) {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp : n < p) (hp' : p ≠ ⊤) : ∃ C : ℝ≥0, ∀ φ, F.IsTest φ →
      ∀ y, ‖φ y‖ₑ ≤ C * eLpNorm (F.covForm X φ) p T.volume := by
  by_contra! h
  -- sections of norm one with small derivatives
  have hg (m : ℕ) : ∃ g, F.IsTest g ∧ (∀ y, ‖g y‖ ≤ 1) ∧ (∃ y, ‖g y‖ = 1) ∧
      eLpNorm (F.covForm X g) p T.volume ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    obtain ⟨φ, hφ, x, hx⟩ := h (m + 1 : ℕ)
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩
      hφ.isSmooth.continuous_norm.continuousOn
    have hmax (z : N) : ‖φ z‖ ≤ ‖φ y‖ := hy (mem_univ z)
    have h1 : ((m + 1 : ℕ) : ℝ≥0∞) * eLpNorm (F.covForm X φ) p T.volume ≤ ‖φ y‖ₑ :=
      hx.le.trans (enorm_le_iff_norm_le.2 (hmax x))
    have h0 : 0 < ‖φ y‖ := (norm_pos_iff.2 (enorm_pos.1 (pos_of_gt hx))).trans_le (hmax x)
    refine ⟨‖φ y‖⁻¹ • φ, hφ.smul _, fun z => ?_, ⟨y, ?_⟩, ?_⟩
    · rw [Pi.smul_apply, norm_smul, norm_inv, norm_norm, inv_mul_le_one₀ h0]
      exact hmax z
    · rw [Pi.smul_apply, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · rw [covForm_smul _ hφ.isSmooth, eLpNorm_const_smul, enorm_inv h0.ne', enorm_norm]
      have h2 : ‖φ y‖ₑ ≠ 0 := by simpa using h0.ne'
      rw [ENNReal.le_inv_iff_mul_le, mul_assoc, mul_comm (eLpNorm _ _ _)]
      exact (mul_le_mul' le_rfl h1).trans_eq (ENNReal.inv_mul_cancel h2 enorm_ne_top)
  choose g hg h1 hy hd using hg
  choose y hy using hy
  -- they are large near a point
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := y)
    (by simp)
  obtain ⟨W, hW, hgW⟩ := (F.recentre hX).exists_nhds_enorm_read_sub_le x (p := p)
    (ENNReal.one_lt_two.trans_le hp2) hp hp' univ_mem ENNReal.one_ne_top
    (ε := ENNReal.ofReal (1 / 4)) (by simp)
  have hle (m : ℕ) (hm : y m ∈ W) (z : N) (hz : z ∈ W) : 1 / 2 ≤ ‖g m z‖ := by
    have h2 (z : N) (hz : z ∈ W) : |‖g m z‖ - ‖g m x‖| ≤ 1 / 4 := by
      have h3 : ‖(F.recentre hX).read (T.index x) (g m) z -
          (F.recentre hX).read (T.index x) (g m) x‖ₑ ≤ ENNReal.ofReal (1 / 4) := by
        refine hgW (g m) (fun w _ => ⟨(hg m).isSmooth.isSmoothAt w, ?_⟩) ?_ z hz
        · exact (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_one.2 (h1 m w))
        · rw [gradient_recentre, Measure.restrict_univ]
          exact (hd m).trans (ENNReal.inv_le_one.2 (by simp))
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h3
      have h4 (w : N) : ‖(F.recentre hX).read (T.index x) (g m) w‖ = ‖g m w‖ :=
        LinearIsometryEquiv.norm_map _ _
      rw [← h4, ← h4 x]
      exact (abs_norm_sub_norm_le _ _).trans h3
    have h3 := abs_le.1 (h2 _ hm)
    have h4 := abs_le.1 (h2 z hz)
    rw [hy] at h3
    linarith
  -- but they are small in the mean
  obtain ⟨O, hOW, hO, hxO⟩ := mem_nhds_iff.1 hW
  have hδ : 0 < eLpNorm (O.indicator fun _ => (1 / 2 : ℝ)) 2 T.volume := by
    rw [eLpNorm_indicator_const hO.measurableSet two_ne_zero ENNReal.ofNat_ne_top]
    exact ENNReal.mul_pos (by simp) (ENNReal.rpow_pos (hO.measure_pos _ ⟨x, hxO⟩)
      (measure_ne_top _ _)).ne'
  set V : ℝ≥0∞ := T.volume univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hV : V ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 ?_) (measure_ne_top _ _)
    exact one_div_le_one_div_of_le (by norm_num) (ENNReal.toReal_mono hp' hp2)
  have hlim : Tendsto (fun m => eLpNorm (g m) 2 T.volume) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ => (c : ℝ≥0∞) * (((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * V)) atTop (𝓝 0) := by
      have h3 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) (Or.inr hV))
        (Or.inr (ENNReal.coe_ne_top (r := c)))
      rwa [zero_mul, mul_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun m => (hc _ (hg m)).trans (mul_le_mul' le_rfl ?_)
    have h3 : StronglyMeasurable (F.covForm X (g m)) := by
      rw [← gradient_recentre hX]
      exact MetricBundle.IsSmooth.stronglyMeasurable_gradient (hg m).isSmooth
    exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp2 h3.aestronglyMeasurable).trans
      (mul_le_mul' (hd m) le_rfl)
  obtain ⟨m, hm, hmδ⟩ := ((hx.frequently hW).and_eventually (hlim.eventually_lt_const hδ)).exists
  refine hmδ.not_ge (eLpNorm_mono fun z => ?_)
  by_cases hz : z ∈ O
  · rw [indicator_of_mem hz, Real.norm_of_nonneg (by norm_num)]
    exact hle m hm z (hOW hz)
  · rw [indicator_of_notMem hz, norm_zero]
    exact norm_nonneg _

/-- **Imaginary sections are bounded by the supremum of their covariant derivatives**, if the
connection has a gap. -/
theorem HasGap.exists_norm_le {c : ℝ≥0} (hc : F.HasGap X c) (hX : F.forms.IsSmooth X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, F.IsTest φ → ∀ B : ℝ, (∀ y, ‖F.covForm X φ y‖ ≤ B) →
      ∀ y, ‖φ y‖ ≤ C * B := by
  obtain ⟨C, hC⟩ := hc.exists_enorm_le hX (p := (n + 2 : ℕ)) (by simp) (Nat.cast_lt.2 (by omega))
    (ENNReal.natCast_ne_top _)
  have hV : eLpNorm (fun _ : N => (1 : ℝ)) (n + 2 : ℕ) T.volume ≠ ⊤ :=
    (memLp_const 1).eLpNorm_ne_top
  refine ⟨C * (eLpNorm (fun _ : N => (1 : ℝ)) (n + 2 : ℕ) T.volume).toReal, by positivity,
    fun φ hφ B hB y => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y)
  have h1 : ‖φ y‖ₑ ≤
      C * (ENNReal.ofReal B * eLpNorm (fun _ : N => (1 : ℝ)) (n + 2 : ℕ) T.volume) := by
    refine (hC φ hφ y).trans (mul_le_mul' le_rfl ?_)
    rw [← Real.enorm_of_nonneg hB0, ← eLpNorm_const_smul]
    exact eLpNorm_mono_real fun z => (hB z).trans_eq (by simp)
  rw [← toReal_enorm]
  refine (ENNReal.toReal_mono (by finiteness) h1).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0, ENNReal.coe_toReal]
  ring

end FurtherProofs.InstantonKnot.QuaternionBundle
