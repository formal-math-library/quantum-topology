/-
The kernel element on `T³ × [0, 1]` is not polyhomogeneous.
-/
import Canon.Lemmas.Gauge.NahmPole.Slab.Kernel
import Canon.Lemmas.FurtherNotions.NahmPole.PolyhomogeneousAt

/-!
# The kernel element is rough

Polyhomogeneous functions grow at most like a power of `1/y`, with all their derivatives.  The
second derivative of the kernel element on the slab grows faster along a sequence of points.

## Main results

* `KapustinWitten.NahmSlab.not_isPolyhomogeneousIn_kernel`: it is not polyhomogeneous.
-/

open Set Filter MeasureTheory Real FurtherTheory.IntervalProduct FurtherNotions.NahmPole
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.NahmSlab

/-- A polyhomogeneous function grows at most like a power of `1/y`. -/
theorem exists_pow_mul_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Coord → E} {z₀ : Coord} (h0 : z₀ 3 = 0) (hf : IsPolyhomogeneousAt f z₀) :
    ∃ (k : ℕ) (C : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), s ^ k * ‖f (z₀ + Pi.single 3 s)‖ ≤ C := by
  obtain ⟨V, hV, hz₀, -, -, I, c, hI, -, h⟩ := hf
  obtain ⟨m, hm⟩ := ((hI 0).image fun q => q.1.re).bddBelow
  set M := min m 0 - 1
  have hM : {q ∈ I | q.1.re ≤ M} = ∅ := eq_empty_of_forall_notMem fun q hq => by
    have h1 := hm ⟨q, ⟨hq.1, hq.2.trans (by linarith [min_le_right m 0])⟩, rfl⟩
    linarith [hq.2, min_le_left m 0]
  obtain ⟨C, hC⟩ := h M [] z₀ ⟨hz₀, h0.ge⟩ h0
  rw [hM] at hC
  obtain ⟨k, hk⟩ := exists_nat_ge (-M)
  have hc : Tendsto (fun s : ℝ => z₀ + Pi.single 3 s) (𝓝[>] 0)
      (𝓝[V ∩ closedUpperPart ∩ {z | 0 < z 3}] z₀) := by
    have h : Continuous fun s : ℝ => z₀ + Pi.single 3 s :=
      continuous_const.add (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 3).continuous
    have hl : Tendsto (fun s : ℝ => z₀ + Pi.single 3 s) (𝓝[>] 0) (𝓝 z₀) :=
      (h.tendsto' 0 z₀ (by simp)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.2 ⟨hl, ?_⟩
    filter_upwards [hl.eventually (hV.mem_nhds hz₀), self_mem_nhdsWithin] with s hs h0s
    have h3 : 0 < (z₀ + Pi.single 3 s : Coord) 3 := by simpa [h0] using h0s
    exact ⟨⟨hs, h3.le⟩, h3⟩
  refine ⟨k, |C|, ?_⟩
  filter_upwards [hc.eventually hC, Ioo_mem_nhdsGT one_pos] with s hs h1
  have e3 : (z₀ + Pi.single 3 s : Coord) 3 = s := by simp [h0]
  rw [e3] at hs
  replace hs : ‖f (z₀ + Pi.single 3 s)‖ ≤ C * s ^ M := by simpa [conormalDeriv] using hs
  calc s ^ k * ‖f (z₀ + Pi.single 3 s)‖ ≤ s ^ k * (|C| * s ^ M) := by
        have := h1.1
        gcongr
        exact hs.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (rpow_nonneg h1.1.le M))
    _ = |C| * s ^ (k + M) := by rw [rpow_add h1.1, rpow_natCast]; ring
    _ ≤ |C| := mul_le_of_le_one_right (abs_nonneg C) (rpow_le_one h1.1.le h1.2.le (by linarith))

/-- The derivatives of the kernel element in the direction of `dx¹`. -/
theorem hasDerivAt_kernel_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (t : Fin 3 → 𝔸)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => kernel t s 1)
      ((π * cos (π * s)) • turn t s 1 + (sin (π * s) * angleRate s) • turn t s 2) s := by
  refine ((hasDerivAt_fields t hs).2.2 1).congr_deriv ?_
  have := (sin_pos hs).ne'
  simp only [Matrix.cons_val]
  congr 2
  field_simp

/-- The second derivative where the angle is stationary. -/
theorem hasDerivAt_deriv_kernel_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (t : Fin 3 → 𝔸) {s a : ℝ} (h0 : angleRate s = 0) (ha : HasDerivAt angleRate a s) :
    HasDerivAt (fun s => (π * cos (π * s)) • turn t s 1 + (sin (π * s) * angleRate s) • turn t s 2)
      (-(π ^ 2 * sin (π * s)) • turn t s 1 + (sin (π * s) * a) • turn t s 2) s := by
  have dr : HasDerivAt (fun s => sin (π * s)) (cos (π * s) * π) s := by
    simpa using ((hasDerivAt_id s).const_mul π).sin
  have dc : HasDerivAt (fun s => π * cos (π * s)) (π * (-sin (π * s) * π)) s := by
    simpa using ((hasDerivAt_id s).const_mul π).cos.const_mul π
  obtain ⟨d1, d2⟩ := hasDerivAt_turn t s
  refine ((dc.smul d1).add ((dr.mul ha).smul d2)).congr_deriv ?_
  rw [h0]
  module

/-- The derivative in the normal direction of a function of the normal coordinate. -/
theorem fderiv_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {g' : E}
    {z : Coord} (h : HasDerivAt g g' (z 3)) :
    fderiv ℝ (fun z : Coord => g (z 3)) z (Pi.single 3 1) = g' := by
  have h3 : HasFDerivAt (fun z : Coord => z 3)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt
  exact (congrArg (fun L : Coord →L[ℝ] E => L (Pi.single 3 1))
    (h.hasFDerivAt.comp z h3).fderiv).trans (by simp)

/-- **The kernel element is not polyhomogeneous** near boundary points. -/
theorem not_isPolyhomogeneousAt_kernel {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] {t : Fin 3 → 𝔸} (ht : t 2 ≠ 0) {z₀ : Coord} (h0 : z₀ 3 = 0) :
    ¬ IsPolyhomogeneousAt (fun z => kernel t (z 3)) z₀ := fun h => by
  obtain ⟨k, C, hC⟩ := exists_pow_mul_norm_le h0
    (((h.clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) 1)).fderiv 3).fderiv 3)
  have hn2 : 0 < ‖t 2‖ := norm_pos_iff.2 ht
  -- near the boundary the turned triple is close to the triple
  have hT : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖turn t s 1‖ < ‖t 1‖ + 1 ∧ ‖t 2‖ / 2 < ‖turn t s 2‖ ∧
      1 / 2 < cos (π * s) ^ 2 := by
    have ha : angle 0 = 0 := by simp [angle, waveIntegral]
    have c1 : ContinuousAt (fun s => ‖turn t s 1‖) 0 := (hasDerivAt_turn t 0).1.continuousAt.norm
    have c2 : ContinuousAt (fun s => ‖turn t s 2‖) 0 := (hasDerivAt_turn t 0).2.continuousAt.norm
    have c3 : ContinuousAt (fun s : ℝ => cos (π * s) ^ 2) 0 := by fun_prop
    refine nhdsWithin_le_nhds ?_
    filter_upwards [c1.tendsto.eventually_lt_const (u := ‖t 1‖ + 1) (by simp [turn, ha]),
      c2.tendsto.eventually_const_lt (u := ‖t 2‖ / 2) (by simp [turn, ha, hn2]),
      c3.tendsto.eventually_const_lt (u := 1 / 2) (by norm_num)] with s h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hC.and hT)
  -- logarithms grow slowly
  have ho : ∀ᶠ x : ℝ in atTop, |C| * π ^ k * log x ^ k + π ^ 2 * (‖t 1‖ + 1) <
      π ^ 2 * ‖t 2‖ / 4 * x := by
    have h := ((isLittleO_pow_log_id_atTop (n := k)).const_mul_left (|C| * π ^ k)).add
      (Asymptotics.isLittleO_const_id_atTop (π ^ 2 * (‖t 1‖ + 1)))
    filter_upwards [h.def (show 0 < π ^ 2 * ‖t 2‖ / 8 by positivity), eventually_gt_atTop 0]
      with x hx h0
    rw [id, norm_of_nonneg h0.le] at hx
    have := (le_abs_self _).trans hx
    have : 0 < π ^ 2 * ‖t 2‖ / 8 * x := by positivity
    linarith
  have hx : Tendsto (fun n : ℕ => 2 * π * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  obtain ⟨n, hn, hlog, hn1⟩ := ((hx.eventually ho).and
    (((tendsto_log_atTop.comp hx).eventually_gt_atTop (max 1 δ⁻¹)).and
      (eventually_ge_atTop 1))).exists
  replace hlog : max 1 δ⁻¹ < log (2 * π * n) := hlog
  obtain ⟨s, hs, hsin, hs0, hd⟩ := exists_angleRate hn1 ((le_max_left _ _).trans_lt hlog)
  set x := 2 * π * n
  set L := log x
  have hL : 0 < L := one_pos.trans ((le_max_left _ _).trans_lt hlog)
  have hs2 : 2 * s ≤ L⁻¹ := by
    have h := mul_le_sin (x := π * s) (by have := hs.1; positivity) (by nlinarith [hs.2, pi_pos])
    rwa [hsin, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at h
  have hsδ : s ∈ Ioo 0 δ := ⟨hs.1, by
    have := inv_lt_of_inv_lt₀ hδ ((le_max_right _ _).trans_lt hlog)
    linarith [hs.1]⟩
  obtain ⟨e1, e2, e3, e4⟩ := hδs hsδ
  have hz : (z₀ + Pi.single 3 s : Coord) 3 = s := by simp [h0]
  have hG := hasDerivAt_deriv_kernel_one t hs0 hd
  set G := -(π ^ 2 * sin (π * s)) • turn t s 1 +
    (sin (π * s) * (-(π * cos (π * s)) ^ 2 * (L * x))) • turn t s 2
  have hval : fderiv ℝ (fun w : Coord => fderiv ℝ (fun w : Coord => kernel t (w 3) 1) w
      (Pi.single 3 1)) (z₀ + Pi.single 3 s) (Pi.single 3 1) = G := by
    have hev : (fun w : Coord => fderiv ℝ (fun w : Coord => kernel t (w 3) 1) w (Pi.single 3 1))
        =ᶠ[𝓝 (z₀ + Pi.single 3 s)] fun w => (fun s => (π * cos (π * s)) • turn t s 1 +
          (sin (π * s) * angleRate s) • turn t s 2) (w 3) := by
      have h1 : (z₀ + Pi.single 3 s : Coord) 3 ∈ Ioo (0 : ℝ) 1 := by
        rw [hz]
        exact ⟨hs.1, hs.2.trans (by norm_num)⟩
      filter_upwards [(continuous_apply 3).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds h1)] with w hw
      exact fderiv_height (hasDerivAt_kernel_one t hw)
    rw [hev.fderiv_eq]
    exact fderiv_height (hz.symm ▸ hG)
  replace e1 : s ^ k * ‖G‖ ≤ C := hval ▸ e1
  have h1 : 1 ≤ π * L * s := by
    have h := sin_le (x := π * s) (by have := hs.1; positivity)
    rw [hsin, inv_le_iff_one_le_mul₀ hL] at h
    linarith
  have h2 : ‖G‖ ≤ |C| * π ^ k * L ^ k := by
    calc ‖G‖ ≤ (π * L * s) ^ k * ‖G‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h1)
      _ = (π * L) ^ k * (s ^ k * ‖G‖) := by ring
      _ ≤ (π * L) ^ k * |C| := by gcongr; exact e1.trans (le_abs_self C)
      _ = _ := by ring
  have hx0 : 0 ≤ x := show 0 ≤ 2 * π * n by positivity
  have h3 : (π * cos (π * s)) ^ 2 * x * ‖turn t s 2‖ ≤ ‖G‖ + π ^ 2 * (‖t 1‖ + 1) := by
    have hB : sin (π * s) * (-(π * cos (π * s)) ^ 2 * (L * x)) = -((π * cos (π * s)) ^ 2 * x) := by
      rw [hsin]
      field_simp
    calc _ = ‖G + (π ^ 2 * sin (π * s)) • turn t s 1‖ := by
          rw [show G + (π ^ 2 * sin (π * s)) • turn t s 1 =
            -(((π * cos (π * s)) ^ 2 * x) • turn t s 2) by simp only [G, hB]; module, norm_neg,
            norm_smul, norm_of_nonneg (by positivity)]
      _ ≤ ‖G‖ + ‖(π ^ 2 * sin (π * s)) • turn t s 1‖ := norm_add_le _ _
      _ ≤ _ := by
          have h := (sin_pos ⟨hs.1, hs.2.trans (by norm_num)⟩).le
          rw [norm_smul, norm_of_nonneg (by positivity)]
          gcongr
          exact mul_le_of_le_one_right (by positivity) (sin_le_one _)
  have h4 : π ^ 2 * ‖t 2‖ / 4 * x ≤ (π * cos (π * s)) ^ 2 * x * ‖turn t s 2‖ := by
    calc _ = π ^ 2 * (1 / 2) * x * (‖t 2‖ / 2) := by ring
      _ ≤ π ^ 2 * cos (π * s) ^ 2 * x * ‖turn t s 2‖ := by gcongr
      _ = _ := by ring
  linarith

/-- **The kernel element is not polyhomogeneous** in the charts that meet the boundary. -/
theorem not_isPolyhomogeneousIn_kernel {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸} {t : Fin 3 → 𝔸} (ht : t 2 ≠ 0)
    {𝒰 : Atlas (bundle G) orientation} (h𝒰 : ∀ c, ∃ σ, IsFlatChart σ (𝒰.chart c))
    {c : Fin 𝒰.size} {x : Slab} (hx : x ∈ 𝒰.core c) (hb : x ∈ (𝓡∂ 4).boundary Slab) :
    ¬ 𝒰.IsPolyhomogeneousIn c fun z => (0, kernel t (z 3)) := by
  rintro ⟨f, hf, hS⟩
  obtain ⟨σ, hσ⟩ := h𝒰 c
  have hxs := 𝒰.mem_source_of_mem_core hx
  have h01 : ∀ z ∈ 𝒰.region c, z 3 ∈ Ioo (0 : ℝ) 1 := fun z hz => hσ.mem_Ioo hz.1.1 hz.2
  have he : EqOn (fun z => (0, kernel t (z 3))) f (𝒰.region c) :=
    Measure.eqOn_open_of_ae_eq hf (𝒰.isOpen_region c)
      (continuousOn_const.prodMk ((contDiffOn_profiles t).2.2.continuousOn.comp
        (continuous_apply 3).continuousOn h01)) hS.2.1.continuousOn
  obtain ⟨U, hU, hSU⟩ := hS.1
  have hz₀ : coords (𝒰.chart c) x ∈ 𝒰.coreDomain c :=
    ⟨coords_mem_domain hxs, by rwa [mem_preimage, param_coords hxs]⟩
  have h0 : coords (𝒰.chart c) x 3 = 0 :=
    FurtherTheory.NahmPole.coords_normal_eq_zero hσ.mem hxs hb
  have hz₀U : coords (𝒰.chart c) x ∈ U := (hSU ▸ hz₀ : _ ∈ U ∩ _).1
  have h : IsPolyhomogeneousAt f (coords (𝒰.chart c) x) := ⟨U, hU, hz₀U, hSU ▸ hS⟩
  refine not_isPolyhomogeneousAt_kernel ht h0 ((h.clm (ContinuousLinearMap.snd ℝ _ _)).congr hU hz₀U
    fun z hz => ?_)
  have hz' : z ∈ 𝒰.region c := ⟨hSU.ge ⟨hz.1, (show 0 < z 3 from hz.2).le⟩, hz.2⟩
  exact congrArg Prod.snd (he hz').symm

end KapustinWitten.NahmSlab

end
