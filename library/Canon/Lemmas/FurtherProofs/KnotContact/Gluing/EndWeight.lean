/-
Maps that decay at the marked points and at infinity lie in the weighted spaces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Piece
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Estimate
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# Decay and the weighted spaces

The scale is comparable to the distance from a marked point near it, and to the absolute value near
infinity.  So a map that decays faster than the weight allows lies in the weighted space.

## Main results

* `KnotContact.Gluing.isWeight_endWeight`, `KnotContact.Gluing.le_endWeight`: the weights have
  bounded slopes, and lower bounds.
* `KnotContact.Gluing.memLp_endWeight`: maps that decay lie in the weighted spaces.
-/

open MeasureTheory Set Filter Topology Bornology Asymptotics
open scoped ENNReal

namespace KnotContact.Gluing

open ScaledHalfPlane (IsMarking IsWeight area density scale)

variable {X : Finset ℂ} {a : ℂ} {δ δ' : ℝ}

/-- Near a marked point the scale is comparable to the distance from it. -/
theorem isTheta_scale (ha : a ∈ X) : scale X =Θ[𝓝[(X : Set ℂ)ᶜ] a] fun z => ‖z - a‖ := by
  have hX : X.Nonempty := ⟨a, ha⟩
  refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound √X.card ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [norm_norm, one_mul, Real.norm_of_nonneg (ScaledHalfPlane.scale_pos hX hz).le]
    exact ScaledHalfPlane.scale_le ha fun h => hz (h ▸ ha)
  · have h1 : ∀ᶠ z in 𝓝[(X : Set ℂ)ᶜ] a, ∀ b ∈ X, ‖z - a‖ ≤ ‖z - b‖ :=
      (eventually_all_finset X).2 fun b hb => by
        by_cases hab : b = a
        · exact Eventually.of_forall fun z => by rw [hab]
        · refine eventually_nhdsWithin_of_eventually_nhds ?_
          have h2 : Tendsto (fun z : ℂ => ‖z - a‖) (𝓝 a) (𝓝 0) :=
            (by fun_prop : Continuous fun z : ℂ => ‖z - a‖).tendsto' a 0 (by simp)
          have h3 : Tendsto (fun z : ℂ => ‖z - b‖) (𝓝 a) (𝓝 ‖a - b‖) :=
            (by fun_prop : Continuous fun z : ℂ => ‖z - b‖).tendsto' a _ rfl
          exact (h2.eventually_lt h3 (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hab)))).mono
            fun z hz => hz.le
    filter_upwards [h1, self_mem_nhdsWithin] with z hz hzX
    obtain ⟨b, hb, h⟩ := ScaledHalfPlane.exists_norm_sub_le hX hzX
    rw [norm_norm, Real.norm_of_nonneg (ScaledHalfPlane.scale_pos hX hzX).le]
    exact (hz b hb).trans h

/-- Near infinity the scale is comparable to the absolute value. -/
theorem isTheta_scale_cobounded (hX : X.Nonempty) : scale X =Θ[cobounded ℂ] fun z => ‖z‖ := by
  have hXc : ∀ᶠ z in cobounded ℂ, z ∉ (X : Set ℂ) := isBounded_def.1 X.finite_toSet.isBounded
  have h1 : ∀ᶠ z in cobounded ℂ, ∀ b ∈ X, 2 * ‖b‖ ≤ ‖z‖ := (eventually_all_finset X).2 fun b _ =>
    tendsto_norm_cobounded_atTop.eventually_ge_atTop _
  refine ⟨IsBigO.of_bound 2 ?_, IsBigO.of_bound (2 * √X.card) ?_⟩
  · filter_upwards [h1, hXc] with z hz hzX
    obtain ⟨a, ha⟩ := hX
    rw [norm_norm, Real.norm_of_nonneg (ScaledHalfPlane.scale_pos ⟨a, ha⟩ hzX).le]
    refine (ScaledHalfPlane.scale_le ha (by rintro rfl; exact hzX ha)).trans
      ((norm_sub_le z a).trans ?_)
    linarith [hz a ha, norm_nonneg a]
  · filter_upwards [h1, hXc] with z hz hzX
    obtain ⟨b, hb, h⟩ := ScaledHalfPlane.exists_norm_sub_le hX hzX
    rw [norm_norm, Real.norm_of_nonneg (ScaledHalfPlane.scale_pos hX hzX).le]
    linarith [hz b hb, norm_sub_norm_le z b]

/-- The weights are weights, with a bound that depends on the distance of a marked point from the
origin. -/
theorem isWeight_endWeight_of_mem (hX : IsMarking X) (ha : a ∈ X) (δ δ' : ℝ) :
    IsWeight X (|-δ| * 1 + |δ'| * (2 + ‖a‖)) (endWeight X δ δ') := by
  refine ((ScaledHalfPlane.isWeight_scale hX).rpow (-δ)).mul hX (IsWeight.rpow ?_ δ')
  refine ⟨(contDiff_const.add (contDiff_norm_sq ℝ)).contDiffOn, fun z _ => by positivity,
    fun z hz => ?_⟩
  have h₁ : HasFDerivAt (fun z : ℂ => 1 + ‖z‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1
  rw [h₁.hasFDerivWithinAt.fderivWithin (ScaledHalfPlane.uniqueDiffOn_upperHalf z hz.1),
    ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm]
  have h₂ : scale X z ≤ ‖z‖ + ‖a‖ :=
    (ScaledHalfPlane.scale_le ha (ne_of_mem_of_not_mem ha hz.2).symm).trans (norm_sub_le _ _)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg z)
  norm_num
  nlinarith [mul_nonneg (norm_nonneg a) (sq_nonneg (‖z‖ - 1)), norm_nonneg a]

/-- The weights have bounded slopes. -/
theorem isWeight_endWeight (hX : IsMarking X) (δ δ' : ℝ) :
    ∃ C, IsWeight X C (endWeight X δ δ') :=
  let ⟨_, ha⟩ := hX.1
  ⟨_, isWeight_endWeight_of_mem hX ha δ δ'⟩

/-- The weights that decay at all ends are bounded below, in terms of one marked point. -/
theorem le_endWeight (ha : a ∈ X) (hδ : 0 ≤ δ) {z : ℂ} (hz : z ∉ X) :
    (2 * (1 + ‖a‖))⁻¹ ^ δ ≤ endWeight X δ δ z := by
  have h0 := ScaledHalfPlane.scale_pos ⟨a, ha⟩ hz
  have h1 : scale X z ≤ ‖z‖ + ‖a‖ :=
    (ScaledHalfPlane.scale_le ha (ne_of_mem_of_not_mem ha hz).symm).trans (norm_sub_le z a)
  have h2 : (2 * (1 + ‖a‖))⁻¹ ≤ (scale X z)⁻¹ * (1 + ‖z‖ ^ 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ h0, inv_mul_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg z, norm_nonneg a, sq_nonneg (‖z‖ - 1), mul_nonneg (norm_nonneg a)
      (sq_nonneg ‖z‖)]
  rw [endWeight, Real.rpow_neg h0.le, ← Real.inv_rpow h0.le, ← Real.mul_rpow (by positivity)
    (by positivity)]
  exact Real.rpow_le_rpow (by positivity) h2 hδ

/-- The weights that decay at all ends are bounded below. -/
theorem exists_le_endWeight (hX : X.Nonempty) (hδ : 0 ≤ δ) :
    ∃ κ > 0, ∀ z ∈ upperHalf \ X, κ ≤ endWeight X δ δ z :=
  let ⟨_, ha⟩ := hX
  ⟨_, by positivity, fun _ hz => le_endWeight ha hδ hz.2⟩

/-- Powers of the distance from a point are integrable near it. -/
theorem integrableAtFilter_norm_sub_rpow (a : ℂ) {s : ℝ} (hs : -2 < s) :
    IntegrableAtFilter (fun z : ℂ => ‖z - a‖ ^ s) (𝓝 a) := by
  have h1 : IntegrableOn (fun z : ℂ => ‖z‖ ^ s) (Metric.ball 0 1) := by
    refine (integrableOn_fun_norm_addHaar (f := fun y : ℝ => y ^ s) volume).2 ?_
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := s + 1) one_pos).2
      (by linarith)).congr_fun (fun y hy => ?_) measurableSet_Ioo
    rw [Complex.finrank_real_complex, smul_eq_mul, pow_one, mul_comm, ← Real.rpow_add_one hy.1.ne']
  refine ⟨Metric.ball a 1, Metric.ball_mem_nhds a one_pos, ?_⟩
  have h2 := (measurePreserving_sub_right (volume : Measure ℂ) a).integrableOn_comp_preimage
    (Homeomorph.subRight a).measurableEmbedding (f := fun z : ℂ => ‖z‖ ^ s) (s := Metric.ball 0 1)
  refine (h2.2 h1).mono_set fun z hz => ?_
  rw [mem_preimage, mem_ball_zero_iff]
  exact mem_ball_iff_norm.1 hz

/-- Negative powers of the absolute value are integrable near infinity. -/
theorem integrableAtFilter_norm_rpow {s : ℝ} (hs : s < -2) :
    IntegrableAtFilter (fun z : ℂ => ‖z‖ ^ s) (cocompact ℂ) := by
  have h1 : Integrable fun z : ℂ => (1 + ‖z‖) ^ s := by
    simpa using integrable_one_add_norm (E := ℂ) (r := -s) (μ := volume)
      (by rw [Complex.finrank_real_complex]; push_cast; linarith)
  have h2 : (fun z : ℂ => ‖z‖) =Θ[cocompact ℂ] fun z => 1 + ‖z‖ := by
    refine ⟨IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_), IsBigO.of_bound 2 ?_⟩
    · rw [norm_norm, one_mul, Real.norm_of_nonneg (by positivity)]
      linarith
    · filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop 1] with z hz
      rw [norm_norm, Real.norm_of_nonneg (by positivity)]
      linarith
  exact (h2.rpow (r := s) (Eventually.of_forall fun z => norm_nonneg z)
    (Eventually.of_forall fun z => by positivity)).1.integrableAtFilter
      (measurable_norm.pow_const s).aestronglyMeasurable.stronglyMeasurableAtFilter
        (h1.integrableAtFilter _)

/-- A function that is extended by zero is integrable where it has an integrable bound. -/
theorem integrableAtFilter_indicator {S : Set ℂ} {l : Filter ℂ} [l.IsMeasurablyGenerated]
    {f h : ℂ → ℝ} (hf : AEStronglyMeasurable (S.indicator f)) (hfh : f =O[l ⊓ 𝓟 S] h)
    (hh : IntegrableAtFilter h l) : IntegrableAtFilter (S.indicator f) l := by
  obtain ⟨C, hC, hfC⟩ := hfh.exists_nonneg
  refine IsBigO.integrableAtFilter (IsBigO.of_bound C ?_) hf.stronglyMeasurableAtFilter hh
  filter_upwards [eventually_inf_principal.1 hfC.bound] with z hz
  by_cases hzS : z ∈ S
  · rw [indicator_of_mem hzS]
    exact hz hzS
  · rw [indicator_of_notMem hzS, norm_zero]
    positivity

variable {E : Type*} [NormedAddCommGroup E]

/-- The density of the fourth power of a map, where the scale is comparable to `r`. -/
private theorem isBigO_density (hX : X.Nonempty) {l : Filter ℂ} {r : ℂ → ℝ} {κ ε : ℝ} {g : ℂ → E}
    (hr : ∀ᶠ z in l, 0 < r z) (hlX : ∀ᶠ z in l, z ∉ (X : Set ℂ)) (hs : scale X =Θ[l] r)
    (hκ : (fun z => (1 + ‖z‖ ^ 2) ^ δ') =O[l] fun z => r z ^ κ)
    (hg : g =O[l] fun z => r z ^ ε) :
    (fun z => endWeight X δ δ' z ^ 4 * density X z * ‖g z‖ ^ (4 : ℝ)) =O[l]
      fun z => r z ^ (4 * (κ - δ + ε) - 2) := by
  have hr0 : 0 ≤ᶠ[l] r := hr.mono fun z hz => hz.le
  have h1 : (fun z => scale X z ^ (-δ)) =O[l] fun z => r z ^ (-δ) :=
    (hs.rpow (Eventually.of_forall fun z => inv_nonneg.2 (Real.sqrt_nonneg _)) hr0).1
  have h2 : density X =O[l] fun z => (r z ^ 2)⁻¹ :=
    ((hs.pow 2).inv.1).congr' (hlX.mono fun z hz => (ScaledHalfPlane.density_eq hX hz).symm)
      EventuallyEq.rfl
  have h3 : (fun z => ‖g z‖ ^ (4 : ℝ)) =O[l] fun z => (r z ^ ε) ^ (4 : ℝ) :=
    hg.norm_left.rpow (by norm_num) (hr.mono fun z hz => Real.rpow_nonneg hz.le ε)
  refine ((((h1.mul hκ).pow 4).mul h2).mul h3).congr' EventuallyEq.rfl (hr.mono fun z hz => ?_)
  show (r z ^ (-δ) * r z ^ κ) ^ 4 * (r z ^ 2)⁻¹ * (r z ^ ε) ^ (4 : ℝ) = _
  rw [← Real.rpow_add hz, ← Real.rpow_mul hz.le, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hz.le,
    ← Real.rpow_natCast _ 2, ← Real.rpow_neg hz.le, ← Real.rpow_add hz, ← Real.rpow_add hz]
  congr 1
  push_cast
  ring

/-- **Decay.**  A map of the half plane without the marked points which decays at the real ones and
at infinity faster than the weight grows lies in the weighted space. -/
theorem memLp_endWeight (hX : IsMarking X) {g : ℂ → E} (hg : ContinuousOn g (upperHalf \ X))
    (ha : ∀ a : ℝ, (a : ℂ) ∈ X → ∃ ε > δ, g =O[𝓝[upperHalf \ X] (a : ℂ)] fun z => ‖z - a‖ ^ ε)
    (htop : ∃ ε > 2 * δ' - δ, g =O[cobounded ℂ ⊓ 𝓟 upperHalf] fun z => ‖z‖ ^ (-ε)) :
    MemLp g 4 (area X (endWeight X δ δ')) := by
  have hsp := fun {z : ℂ} (hz : z ∈ upperHalf \ (X : Set ℂ)) => ScaledHalfPlane.scale_pos hX.1 hz.2
  have hsc := ScaledHalfPlane.continuousOn_scale hX
  have hwc : ContinuousOn (endWeight X δ δ') (upperHalf \ X) :=
    (hsc.rpow_const fun z hz => Or.inl (hsp hz).ne').mul
      ((by fun_prop : Continuous fun z : ℂ => 1 + ‖z‖ ^ 2).continuousOn.rpow_const
        fun z _ => Or.inl (by positivity))
  have hdc : ContinuousOn (density X) (upperHalf \ X) :=
    ((hsc.pow 2).inv₀ fun z hz => (pow_pos (hsp hz) 2).ne').congr fun z hz =>
      ScaledHalfPlane.density_eq hX.1 hz.2
  have hm : AEStronglyMeasurable (fun z => endWeight X δ δ' z ^ 4 * density X z)
      (volume.restrict upperHalf) :=
    ScaledHalfPlane.aestronglyMeasurable_of_continuousOn ((hwc.pow 4).mul hdc)
  have hgm : AEStronglyMeasurable g (area X (endWeight X δ δ')) :=
    (ScaledHalfPlane.aestronglyMeasurable_of_continuousOn hg).mono_ac
      (ScaledHalfPlane.area_absolutelyContinuous _ _)
  rw [← integrable_norm_rpow_iff hgm (by norm_num) (by norm_num), area,
    integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  set F : ℂ → ℝ := fun z => endWeight X δ δ' z ^ 4 * density X z * ‖g z‖ ^ (4 : ℝ) with hF
  have hFc : ContinuousOn F (upperHalf \ X) := ((hwc.pow 4).mul hdc).mul
    (hg.norm.rpow_const fun _ _ => Or.inr (by norm_num))
  have hS : MeasurableSet (upperHalf \ (X : Set ℂ)) :=
    ScaledHalfPlane.measurableSet_upperHalf.diff X.finite_toSet.measurableSet
  have hFm : AEStronglyMeasurable ((upperHalf \ (X : Set ℂ)).indicator F) :=
    (aestronglyMeasurable_indicator_iff hS).2 (hFc.aestronglyMeasurable hS)
  suffices h : Integrable ((upperHalf \ (X : Set ℂ)).indicator F) by
    have h1 := (integrable_indicator_iff hS).1 h
    rw [IntegrableOn, ScaledHalfPlane.restrict_upperHalf_diff] at h1
    refine h1.congr ?_
    filter_upwards [ScaledHalfPlane.ae_restrict_mem_diff X] with z hz
    have h2 : 0 ≤ endWeight X δ δ' z ^ 4 * density X z := mul_nonneg (by positivity)
      (ScaledHalfPlane.density_pos hX.1 hz.2).le
    rw [ENNReal.toReal_ofReal h2, smul_eq_mul]
    norm_num [hF]
  refine integrable_iff_integrableAtFilter_cocompact.2 ⟨?_, fun a => ?_⟩
  · obtain ⟨ε, hε, hgε⟩ := htop
    refine integrableAtFilter_indicator hFm (h := fun z => ‖z‖ ^ (4 * (2 * δ' - δ + -ε) - 2)) ?_
      (integrableAtFilter_norm_rpow (by linarith))
    rw [← Metric.cobounded_eq_cocompact]
    have h0 : ∀ᶠ z : ℂ in cobounded ℂ, 1 ≤ ‖z‖ := tendsto_norm_cobounded_atTop.eventually_ge_atTop 1
    have h1 : (fun z : ℂ => 1 + ‖z‖ ^ 2) =Θ[cobounded ℂ] fun z => ‖z‖ ^ 2 := by
      refine ⟨IsBigO.of_bound 2 (h0.mono fun z hz => ?_),
        IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)⟩ <;>
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] <;> nlinarith
    have h2 := (h1.rpow (r := δ') (Eventually.of_forall fun z => by positivity)
      (Eventually.of_forall fun z => by positivity)).1
    refine isBigO_density hX.1 (mem_inf_of_left (h0.mono fun z hz => one_pos.trans_le hz))
      (mem_inf_of_right (mem_principal.2 fun z hz => hz.2))
      ((isTheta_scale_cobounded hX.1).mono inf_le_left)
      ((h2.mono inf_le_left).congr_right fun z => ?_)
      (hgε.mono (inf_le_inf_left _ (principal_mono.2 sdiff_subset)))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat]
  by_cases haS : a ∈ upperHalf
  · by_cases haX : a ∈ X
    · obtain ⟨b, rfl⟩ : ∃ b : ℝ, (b : ℂ) = a :=
        ⟨a.re, Complex.ext rfl (le_antisymm haS (hX.2 a haX))⟩
      obtain ⟨ε, hε, hgε⟩ := ha b haX
      refine integrableAtFilter_indicator hFm (h := fun z => ‖z - b‖ ^ (4 * (0 - δ + ε) - 2)) ?_
        (integrableAtFilter_norm_sub_rpow b (by linarith))
      refine isBigO_density hX.1 (eventually_of_mem self_mem_nhdsWithin fun z hz => ?_)
        (eventually_of_mem self_mem_nhdsWithin fun z hz => hz.2)
        ((isTheta_scale haX).mono (nhdsWithin_mono _ fun z hz => hz.2)) ?_ hgε
      · exact norm_pos_iff.2 (sub_ne_zero.2 fun h => hz.2 (h ▸ haX))
      · simp only [Real.rpow_zero]
        have h1 : Continuous fun z : ℂ => (1 + ‖z‖ ^ 2) ^ δ' :=
          (by fun_prop : Continuous fun z : ℂ => 1 + ‖z‖ ^ 2).rpow_const
            fun z => Or.inl (by positivity)
        exact (h1.continuousWithinAt (x := (b : ℂ))).isBigO_one ℝ
    · exact integrableAtFilter_indicator hFm (h := fun _ => 1) ((hFc a ⟨haS, haX⟩).isBigO_one ℝ)
        (locallyIntegrable_const 1 a)
  · refine integrableAtFilter_indicator hFm (h := fun _ => 1) ?_ (locallyIntegrable_const 1 a)
    have h1 : 𝓝[upperHalf] a = ⊥ := notMem_closure_iff_nhdsWithin_eq_bot.1 fun h =>
      haS (ScaledHalfPlane.isClosed_upperHalf.closure_eq ▸ h)
    exact (h1 ▸ isBigO_bot _ _ : F =O[𝓝[upperHalf] a] fun _ => (1 : ℝ)).mono
      (nhdsWithin_mono a sdiff_subset)

end KnotContact.Gluing
