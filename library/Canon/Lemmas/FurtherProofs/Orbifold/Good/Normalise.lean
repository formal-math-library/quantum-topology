/-
Translates and multiples of sections over a cylinder which have most of their mass near the time zero.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume

/-!
# Normalised sections

A square-integrable section over the cylinder which does not vanish has a translate whose mass in
the first unit of time is at least half as large as in any other one.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.exists_translate`: a multiple of this translate.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (translate)

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [I.Boundaryless] [SecondCountableTopology N] {n : ℕ}
  (T : MetricFrame I N n)

/-- Translations preserve the volume. -/
theorem measurePreserving_translate (c : ℝ) :
    MeasurePreserving (translate N c) T.cylinder.volume T.cylinder.volume := by
  rw [T.volume_cylinder]
  exact (measurePreserving_add_right (MeasureSpace.volume : Measure ℝ) c).prod (.id _)

/-- The mass of a translate in an interval of time. -/
theorem setLIntegral_comp_translate {f : ℝ × N → ℝ≥0∞} (hf : Measurable f) (s c : ℝ) :
    ∫⁻ p in Icc s (s + 1) ×ˢ univ, f (translate N c p) ∂T.cylinder.volume =
      ∫⁻ p in Icc (s + c) (s + c + 1) ×ˢ univ, f p ∂T.cylinder.volume := by
  rw [← (T.measurePreserving_translate c).setLIntegral_comp_preimage
    (measurableSet_Icc.prod .univ) hf]
  congr 2
  ext p
  simp only [mem_prod, mem_univ, and_true, mem_preimage, mem_Icc]
  show s ≤ p.1 ∧ p.1 ≤ s + 1 ↔ s + c ≤ p.1 + c ∧ p.1 + c ≤ s + c + 1
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- **A translate with most of its mass near the time zero.** -/
theorem exists_translate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ψ : ℝ × N → V}
    (hψ : Continuous fun p => ‖ψ p‖) (h2 : MemLp ψ 2 T.cylinder.volume) (h0 : ψ ≠ 0) :
    ∃ t r : ℝ, 0 < r ∧ (∀ s, ∫⁻ p in Icc s (s + 1) ×ˢ univ, ‖r • ψ (translate N t p)‖ₑ ^ 2
      ∂T.cylinder.volume ≤ 1) ∧
        2⁻¹ ≤ ∫⁻ p in Icc 0 1 ×ˢ univ, ‖r • ψ (translate N t p)‖ₑ ^ 2 ∂T.cylinder.volume := by
  have hc : Continuous fun p => ‖ψ p‖ₑ ^ 2 := by
    refine (ENNReal.continuous_ofReal.comp (hψ.pow 2)).congr fun p => ?_
    rw [Function.comp_apply, Pi.pow_apply, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  set m : ℝ → ℝ≥0∞ := fun s => ∫⁻ p in Icc s (s + 1) ×ˢ univ, ‖ψ p‖ₑ ^ 2 ∂T.cylinder.volume
    with hm
  have hM : ⨆ s, m s ≠ ⊤ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top h2.2
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
    exact ne_top_of_le_ne_top h.ne (iSup_le fun s => setLIntegral_le_lintegral _ _)
  have hM0 : 0 < ⨆ s, m s := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 h0
    refine lt_of_lt_of_le ?_ (le_iSup m (p.1 - 1 / 2))
    refine pos_iff_ne_zero.2 fun h => hp ?_
    have h1 := (setLIntegral_eq_zero_iff (measurableSet_Icc.prod .univ) hc.measurable).1 h
    have h3 : ∀ᵐ q ∂T.cylinder.volume.restrict (Ioo (p.1 - 1 / 2) (p.1 - 1 / 2 + 1) ×ˢ univ),
        ‖ψ q‖ₑ ^ 2 = 0 := (ae_restrict_iff' (measurableSet_Ioo.prod .univ)).2
      (h1.mono fun q hq hq' => hq ⟨Ioo_subset_Icc_self hq'.1, hq'.2⟩)
    have h4 := Measure.eqOn_open_of_ae_eq h3 (isOpen_Ioo.prod isOpen_univ) hc.continuousOn
      continuousOn_const
    simpa using h4 (show p ∈ Ioo (p.1 - 1 / 2) (p.1 - 1 / 2 + 1) ×ˢ univ from
      ⟨⟨by linarith, by linarith⟩, mem_univ _⟩)
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 (ENNReal.half_lt_self hM0.ne' hM)
  set K := ⨆ s, m s
  set r : ℝ := √(K⁻¹).toReal
  have hK : 0 < (K⁻¹).toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hM)
    (ENNReal.inv_ne_top.2 hM0.ne')
  have hr : ‖r‖ₑ ^ 2 = K⁻¹ := by
    rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt hK.le, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hM0.ne')]
  have key (s : ℝ) : ∫⁻ p in Icc s (s + 1) ×ˢ univ, ‖r • ψ (translate N t p)‖ₑ ^ 2
      ∂T.cylinder.volume = K⁻¹ * m (s + t) := by
    simp only [enorm_smul, mul_pow, hr]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hM0.ne'),
      T.setLIntegral_comp_translate hc.measurable]
  refine ⟨t, r, Real.sqrt_pos.2 hK, fun s => ?_, ?_⟩
  · rw [key, ← ENNReal.inv_mul_cancel hM0.ne' hM]
    gcongr
    exact le_iSup m _
  · have h := key 0
    rw [zero_add, zero_add] at h
    rw [h, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hM0.ne') (.inl hM),
      ← ENNReal.div_eq_inv_mul]
    exact ht.le

end FurtherProofs.Orbifold.MetricFrame
