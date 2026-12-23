/-
A decay estimate for measures on the line.
-/
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# A decay estimate for measures on the line

A finite measure on the line whose tails are bounded by the square of its density vanishes beyond
a point that is near when its total mass is small.

## Main results

* `FurtherProofs.OoguriVafa.measure_Ici_eq_zero_of_lt`
-/

open Filter MeasureTheory Set
open scoped Topology

namespace FurtherProofs.OoguriVafa

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- The tails of a finite measure decrease. -/
private theorem antitone_real_Ioi : Antitone fun r => ν.real (Ioi r) := fun _ _ h =>
  measureReal_mono (Ioi_subset_Ioi h)

/-- The mass of a half-open interval is a difference of tails. -/
private theorem real_Ioc (s t : ℝ) (h : s ≤ t) :
    ν.real (Ioc s t) = ν.real (Ioi s) - ν.real (Ioi t) := by
  rw [← Ioi_sdiff_Ioi, measureReal_sdiff (Ioi_subset_Ioi h) measurableSet_Ioi]

/-- Where the tails have a derivative, a function whose integrals are bounded by the masses of
intervals is bounded by the density. -/
private theorem le_neg_deriv {h : ℝ → ℝ} {a b C x : ℝ} (hC : 0 < C) (h0 : ∀ r, 0 ≤ h r)
    (hi : IntervalIntegrable h volume a b) (hx : x ∈ Ioo a b)
    (h1 : ∀ y ∈ Ioo x b, ∫⁻ r in Ioo x y, ENNReal.ofReal (h r) ≤ ENNReal.ofReal C * ν (Ioo x y))
    (hd : HasDerivAt (fun y => ∫ t in a..y, h t) (h x) x)
    (hT : DifferentiableAt ℝ (fun r => ν.real (Ioi r)) x) :
    h x ≤ C * -deriv (fun r => ν.real (Ioi r)) x := by
  have hne : 𝓝[>] x ≤ 𝓝[≠] x := nhdsWithin_mono x fun y hy => ne_of_gt hy
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left hne
  have ht := ((hasDerivAt_iff_tendsto_slope.1 hT.hasDerivAt).mono_left hne).neg.const_mul C
  refine le_of_tendsto_of_tendsto hs ht ?_
  filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
  have hab : a ≤ b := (hx.1.trans hx.2).le
  have hsub : IntervalIntegrable h volume a x :=
    hi.mono_set (by rw [uIcc_of_le hx.1.le, uIcc_of_le hab]; exact Icc_subset_Icc_right hx.2.le)
  have hxy : IntervalIntegrable h volume x y :=
    hi.mono_set (by
      rw [uIcc_of_le hy.1.le, uIcc_of_le hab]; exact Icc_subset_Icc hx.1.le hy.2.le)
  have hle : ∫ t in x..y, h t ≤ C * (ν.real (Ioi x) - ν.real (Ioi y)) := by
    rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0)
        ((hxy.1.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable), ← real_Ioc x y hy.1.le]
    refine (ENNReal.toReal_mono (by finiteness) (h1 y hy)).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le]
    exact mul_le_mul_of_nonneg_left (measureReal_mono Ioo_subset_Ioc_self) hC.le
  have hpos : 0 < y - x := sub_pos.2 hy.1
  rw [slope_def_field, slope_def_field, ← intervalIntegral.integral_add_adjacent_intervals hsub hxy,
    add_sub_cancel_left, ← neg_div, mul_div_assoc', div_le_div_iff_of_pos_right hpos]
  linarith

/-- Where the tails have a derivative, a bound of the tails by mean densities is one by the
density. -/
private theorem le_mul_neg_deriv {C d x : ℝ}
    (h2 : ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      ν.real (Ici (x + δ)) ≤ C * d / δ * ν.real (Icc (x - δ) (x + δ))) (hC : 0 ≤ C * d)
    (hT : DifferentiableAt ℝ (fun r => ν.real (Ioi r)) x) :
    ν.real (Ioi x) ≤ C * d * (3 * -deriv (fun r => ν.real (Ioi r)) x) := by
  obtain ⟨δ₀, hδ₀, h2⟩ := h2
  set T : ℝ → ℝ := fun r => ν.real (Ioi r) with hTdef
  have hr : HasDerivAt (fun δ : ℝ => T (x + δ)) (deriv T x) 0 := by
    have : HasDerivAt T (deriv T x) (x + 0) := by simpa using hT.hasDerivAt
    exact HasDerivAt.comp_const_add x 0 this
  have hl : HasDerivAt (fun δ : ℝ => T (x - 2 * δ)) (-2 * deriv T x) 0 := by
    have : HasDerivAt T (deriv T x) (x - 2 * 0) := by simpa using hT.hasDerivAt
    have h := this.comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub x)
    simpa [mul_comm, Function.comp_def] using h
  have hd := hl.sub hr
  have hne : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun y hy => ne_of_gt hy
  have hs := ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left hne).const_mul (C * d)
  have hc : Tendsto (fun δ => T (x + δ)) (𝓝[>] 0) (𝓝 (T x)) := by
    simpa using hr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto hc hs (by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have h4 : ν.real (Icc (x - δ) (x + δ)) ≤ T (x - 2 * δ) - T (x + δ) := by
      rw [hTdef, ← real_Ioc _ _ (by linarith)]
      exact measureReal_mono fun y hy => ⟨by linarith [hy.1], hy.2⟩
    calc T (x + δ) ≤ ν.real (Ici (x + δ)) := measureReal_mono Ioi_subset_Ici_self
      _ ≤ C * d / δ * ν.real (Icc (x - δ) (x + δ)) := h2 δ hδ
      _ ≤ C * d / δ * (T (x - 2 * δ) - T (x + δ)) :=
        mul_le_mul_of_nonneg_left h4 (div_nonneg hC hδ0.le)
      _ = C * d * slope (fun δ => T (x - 2 * δ) - T (x + δ)) 0 δ := by
        rw [slope_def_field]; simp; ring)
  linarith

/-- A finite measure on the line whose tails are bounded by the square of its density is zero
beyond a point that is near when the total mass is small. -/
theorem measure_Ici_eq_zero_of_lt {h : ℝ → ℝ}
    {a b C : ℝ} (hC : 0 < C) (hab : a < b) (h0 : ∀ r, 0 ≤ h r)
    (hm : AEStronglyMeasurable h (volume.restrict (Ioo a b)))
    (h1 : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s ≤ t →
      ∫⁻ r in Ioo s t, ENNReal.ofReal (h r) ≤ ENNReal.ofReal C * ν (Ioo s t))
    (h2 : ∀ r ∈ Ioo a b, ∀ d > h r, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      ν.real (Ici (r + δ)) ≤ C * d / δ * ν.real (Icc (r - δ) (r + δ)))
    (h3 : 100 * C ^ 2 * ν.real (Ioi a) < (b - a) ^ 2) : ν (Ici b) = 0 := by
  by_contra hb
  set T : ℝ → ℝ := fun r => ν.real (Ioi r) with hTdef
  have hanti : Antitone T := antitone_real_Ioi
  have hpos : ∀ r < b, 0 < T r := fun r hr =>
    (ENNReal.toReal_pos hb (measure_ne_top _ _)).trans_le
      (measureReal_mono fun y (hy : b ≤ y) => hr.trans_le hy)
  obtain ⟨a', ha'⟩ : ∃ a', a' = a + (b - a) / 4 := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = b - (b - a) / 4 := ⟨_, rfl⟩
  have hab' : a' < b' := by linarith
  have haa : a' ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hbb : b' ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hsub : ∀ {x}, x ∈ Icc a' b' → x ∈ Ioo a b := fun hx =>
    ⟨haa.1.trans_le hx.1, hx.2.trans_lt hbb.2⟩
  have hi : IntervalIntegrable h volume a' b' := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab'.le]
    refine ⟨hm.mono_set fun x hx => hsub (Ioo_subset_Icc_self hx), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact (h1 a' haa b' hbb hab'.le).trans_lt (by finiteness)
  set f : ℝ → ℝ := fun r => -√(T r) with hf
  have hmono : Monotone f := fun r s hrs => neg_le_neg (Real.sqrt_le_sqrt (hanti hrs))
  have hae : ∀ᵐ x, x ∈ Ioo a' b' → 1 / (4 * C) ≤ deriv f x := by
    have hT := (Monotone.ae_differentiableAt (f := fun r => -T r) fun r s hrs =>
      neg_le_neg (hanti hrs))
    filter_upwards [hi.ae_hasDerivAt_integral, hT] with x hx hTx hxab
    replace hTx : DifferentiableAt ℝ T x := by simpa using hTx.neg
    have hxI : x ∈ Icc a' b' := Ioo_subset_Icc_self hxab
    have hxb := hsub hxI
    set D := -deriv T x with hD
    have hhD : h x ≤ C * D := le_neg_deriv hC h0 hi hxab
      (fun y hy => h1 x hxb y (hsub ⟨hxab.1.le.trans hy.1.le, hy.2.le⟩) hy.1.le)
      (hx (by rwa [uIcc_of_le hab'.le]) a' left_mem_uIcc) hTx
    have hD0 : 0 ≤ D := by
      by_contra hneg
      exact absurd ((h0 x).trans hhD) (not_le.2 (mul_neg_of_pos_of_neg hC (not_le.1 hneg)))
    have hTle : T x ≤ C * h x * (3 * D) := by
      refine ge_of_tendsto (f := fun d => C * d * (3 * D)) (x := 𝓝[>] h x)
        ((Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with d hd
      exact le_mul_neg_deriv (h2 x hxb d hd) (mul_nonneg hC.le ((h0 x).trans hd.le)) hTx
    have hTle' : T x ≤ (2 * C * D) ^ 2 := by
      have : C * h x * (3 * D) ≤ C * (C * D) * (3 * D) := by gcongr
      nlinarith [sq_nonneg (C * D)]
    have hsq : √(T x) ≤ 2 * C * D := Real.sqrt_le_iff.2 ⟨by positivity, hTle'⟩
    have hTpos := hpos x hxb.2
    have hder : HasDerivAt f (D / (2 * √(T x))) x := by
      simpa [hf, hD, neg_div] using (hTx.hasDerivAt.sqrt hTpos.ne').fun_neg
    rw [hder.deriv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hle : (b' - a') * (1 / (4 * C)) ≤ ∫ x in a'..b', deriv f x := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_ae_restrict hab'.le intervalIntegrable_const
      (hmono.monotoneOn _).intervalIntegrable_deriv ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact (ae_restrict_iff' measurableSet_Ioo).2 hae
  have hint := (hmono.monotoneOn (uIcc a' b')).intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.2 (hmono hab'.le))] at hint
  have hfin : (b - a) / 2 * (1 / (4 * C)) ≤ √(T a) := by
    have h4 : √(T a') ≤ √(T a) := Real.sqrt_le_sqrt (hanti haa.1.le)
    have h5 : f b' - f a' ≤ √(T a') := by
      simp only [hf]; linarith [Real.sqrt_nonneg (T b')]
    calc (b - a) / 2 * (1 / (4 * C)) = (b' - a') * (1 / (4 * C)) := by rw [ha', hb']; ring
      _ ≤ _ := hle.trans (hint.2.trans (h5.trans h4))
  have h6 : (b - a) / 2 ≤ √(T a) * (4 * C) := by
    rwa [mul_one_div, div_le_iff₀ (by positivity)] at hfin
  have h7 : ((b - a) / 2) ^ 2 ≤ T a * (4 * C) ^ 2 := by
    calc ((b - a) / 2) ^ 2 ≤ (√(T a) * (4 * C)) ^ 2 := pow_le_pow_left₀ (by linarith) h6 2
      _ = T a * (4 * C) ^ 2 := by rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
  nlinarith [mul_nonneg (measureReal_nonneg : 0 ≤ T a) (sq_nonneg C)]

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
