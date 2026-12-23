/-
The slices of connections with little energy are irreducible.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.HorizontalMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SliceGauge

/-!
# Irreducible slices from little energy

Let a bundle over a closed manifold be odd over the tori of a band.  Connections with a parallel
section have much energy along the tori.  So a connection on a long neck whose energy is small
compared with the length of the neck has irreducible slices.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnection.pi_sq_mul_le`: the energy of
  connections with a parallel section.
* `FurtherProofs.InstantonKnot.exists_Ioo_subset_irreducibles`: irreducible slices.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Real
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasureSpace W]
  [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)] {Φ : W × (ℝ × ℝ) → N} {D : Set W}
  {a b : ℝ} {c : ℝ≥0}

/-- **The energy of a connection with a parallel section** along a band of odd tori: their circles
are at most `a` and `b` long, and the measure of the band is at most `c` times the volume.  The
function `e` bounds the density of the energy. -/
theorem QuaternionBundle.IsConnection.pi_sq_mul_le {n : ℕ} {T : MetricFrame I N n}
    {F : QuaternionBundle T} {A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A)
    (hirr : ¬F.IsIrreducible A) (hΦ : ContMDiff 𝓘(ℝ, W × (ℝ × ℝ)) I ∞ Φ) (hD : IsCompact D)
    (hF : ∀ w ∈ D, F.IsOddTorus fun z => Φ (w, z))
    (hc : (volume.restrict (D ×ˢ Icc 0 1)).map Φ ≤ (c : ℝ≥0∞) • T.volume)
    (ha : ∀ p ∈ D ×ˢ Icc 0 1, ∑ i, T.coeff i (Φ p)
      (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p (0, (1, 0))) ^ 2 ≤ a ^ 2)
    (hb : ∀ p ∈ D ×ˢ Icc 0 1, ∑ i, T.coeff i (Φ p)
      (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p (0, (0, 1))) ^ 2 ≤ b ^ 2) {e : N → ℝ} (he : Continuous e)
    (heA : ∀ x, ∑ i, ∑ j, ‖F.curvature A i j x‖ ^ 2 ≤ 2 * e x) :
    π ^ 2 * volume.real D ≤ a ^ 2 * b ^ 2 * (c * ∫ x, e x ∂T.volume) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod _ _).IsAddHaarMeasure
  have : (volume : Measure (W × (ℝ × ℝ))).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod _ _).IsAddHaarMeasure
  have hDQ : IsCompact (D ×ˢ Icc (0 : ℝ × ℝ) 1) := hD.prod isCompact_Icc
  simp only [QuaternionBundle.IsIrreducible, not_forall] at hirr
  obtain ⟨f, hf, hf0, h0, hne⟩ := hirr
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
  have h1 (x : N) : f x ≠ 0 := by
    refine norm_ne_zero_iff.1 ?_
    rw [MetricBundle.norm_eq_of_deriv_eq_zero (F := (F.recentre hA.1).toMetricBundle) isOpen_univ
      isPreconnected_univ (y := y) (fun x _ => ?_) (fun x _ i => ?_) trivial trivial]
    · exact norm_ne_zero_iff.2 hy
    · exact hf.isDiffAt x
    · exact congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i)
        (congrFun ((QuaternionBundle.gradient_recentre hA.1 f).trans h0) x)
  -- the curvature along each torus
  set K := fun p => ‖F.curvatureAlong A Φ p (0, (1, 0)) (0, (0, 1))‖
  have hK : Continuous K := F.continuous_norm_curvatureAlong hA hΦ _ _
  have h2 (w : W) (hw : w ∈ D) : π ≤ ∫ z in Icc 0 1, K (w, z) := by
    refine ((hF w hw).pi_le_integral_norm_curvatureAlong hA hf hf0 h0 (z := 0) (h1 _)).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun z => congrArg norm ?_)
    have h3 : HasFDerivAt (fun z => (w, z)) (.inr ℝ W (ℝ × ℝ)) z := hasFDerivAt_prodMk_right w z
    refine (F.curvatureAlong_comp (hΦ.mdifferentiableAt (by simp)) h3.differentiableAt _ _).trans ?_
    rw [h3.fderiv]
    rfl
  have h3 : π * volume.real D ≤ ∫ p in D ×ˢ Icc 0 1, K p := by
    have h4 := setIntegral_prod (μ := (volume : Measure W)) (ν := (volume : Measure (ℝ × ℝ))) K
      (hK.continuousOn.integrableOn_compact hDQ)
    refine le_of_le_of_eq ?_ h4.symm
    have h5 := setIntegral_mono_on (μ := volume) (s := D) (f := fun _ => π)
      (continuousOn_const.integrableOn_compact hD)
      ((continuous_parametric_integral_of_continuous (f := fun w z => K (w, z)) hK
        isCompact_Icc).continuousOn.integrableOn_compact hD) hD.measurableSet h2
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h5
  have h4 := QuaternionBundle.sq_setIntegral_norm_curvatureAlong_le hA hΦ hDQ hc ha hb he heA
  have h5 : volume.real (D ×ˢ Icc (0 : ℝ × ℝ) 1) = volume.real D := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare, mul_one,
      measureReal_def]
  rw [h5] at h4
  have h6 := (pow_le_pow_left₀ (by positivity) h3 2).trans h4
  rcases (measureReal_nonneg (μ := volume) (s := D)).eq_or_lt with h7 | h7
  · have h8 : 0 ≤ ∫ x, e x ∂T.volume := integral_nonneg fun x => by
      have h9 : 0 ≤ ∑ i, ∑ j, ‖F.curvature A i j x‖ ^ 2 := by positivity
      exact nonneg_of_mul_nonneg_right (h9.trans (heA x)) two_pos
    rw [← h7, mul_zero]
    positivity
  · exact le_of_mul_le_mul_left (by linarith) h7

variable [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [BoundarylessManifold I' M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T' : MetricFrame I' M 4} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph (ℝ × N) M}
  {O : Set ℝ} {A : M → FormSpace} {s t : ℝ}

/-- **Slices of connections with little energy are irreducible**: the energy on a piece of a neck is
small compared with its length and with a band of odd tori in the slices. -/
theorem exists_Ioo_subset_irreducibles (hA : F'.IsConnection A)
    (hj : F.toMetricBundle.cylinder.IsIdentification F'.toMetricBundle j)
    (hO : j.source = O ×ˢ univ) (hst : Icc s t ⊆ O) (hΦ : ContMDiff 𝓘(ℝ, W × (ℝ × ℝ)) I ∞ Φ)
    (hD : IsCompact D) (hF : ∀ w ∈ D, F.IsOddTorus fun z => Φ (w, z))
    (hc : (volume.restrict (D ×ˢ Icc 0 1)).map Φ ≤ (c : ℝ≥0∞) • T.volume)
    (ha : ∀ p ∈ D ×ˢ Icc 0 1, ∑ i, T.coeff i (Φ p)
      (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p (0, (1, 0))) ^ 2 ≤ a ^ 2)
    (hb : ∀ p ∈ D ×ˢ Icc 0 1, ∑ i, T.coeff i (Φ p)
      (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p (0, (0, 1))) ^ 2 ≤ b ^ 2)
    (h : a ^ 2 * b ^ 2 * (c * ∫ x in j '' (Icc s t ×ˢ univ), F'.energyDensity A x ∂T'.volume) <
      π ^ 2 * ((t - s) * volume.real D)) :
    ∃ u v, u < v ∧ Ioo u v ⊆ Ioo s t ∧
      ∀ r ∈ Ioo u v, QuaternionBundle.sliceForm j r A ∈ F.irreducibles := by
  obtain ⟨B, hB, hBA⟩ := QuaternionBundle.exists_isConnection_cylinder hj hO hA isClosed_Icc hst
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  have he := F.cylinder.continuous_energyDensity hB
  -- the energy in the slices
  set e : ℝ → ℝ := fun r => ∫ y, F.cylinder.energyDensity B (r, y) ∂T.volume
  have hec : Continuous e := by
    simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
      (f := fun r y => F.cylinder.energyDensity B (r, y)) he isCompact_univ
  have hK : Icc s t ×ˢ univ ⊆ j.source := hO ▸ prod_mono_left hst
  have hKm : MeasurableSet (Icc s t ×ˢ univ : Set (ℝ × N)) := measurableSet_Icc.prod .univ
  have h1 : ∫ x in j '' (Icc s t ×ˢ univ), F'.energyDensity A x ∂T'.volume =
      ∫ r in Icc s t, e r := by
    have h2 : MeasurableSet (j '' (Icc s t ×ˢ univ)) := ((isCompact_Icc.prod
      isCompact_univ).image_of_continuousOn (j.continuousOn.mono hK)).measurableSet
    have h3 := hj.integral_comp (f := (j '' (Icc s t ×ˢ univ)).indicator (F'.energyDensity A))
      ((F'.continuous_energyDensity hA).aestronglyMeasurable.indicator h2)
    have h4 : EqOn (fun p => (j '' (Icc s t ×ˢ univ)).indicator (F'.energyDensity A) (j p))
        ((Icc s t ×ˢ univ).indicator (F.cylinder.energyDensity B)) j.source := fun p hp => by
      by_cases hp' : p ∈ Icc s t ×ˢ univ
      · simp only [indicator_of_mem (mem_image_of_mem j hp'), indicator_of_mem hp',
          QuaternionBundle.energyDensity, QuaternionBundle.curvature_congr (hBA p hp'.1),
          QuaternionBundle.curvature_comp (F' := F.cylinder) hj hp (hA.1.isDiffAt _)]
      · simp only [indicator_of_notMem hp', indicator_of_notMem fun h => hp' <|
          (j.injOn.mem_image_iff hK hp).1 h]
    rw [setIntegral_indicator h2, inter_eq_right.2 (j.mapsTo.mono_left hK).image_subset,
      setIntegral_congr_fun j.open_source.measurableSet h4, setIntegral_indicator hKm,
      inter_eq_right.2 hK, MetricFrame.volume_cylinder, setIntegral_prod] at h3
    · simpa using h3.symm
    · rw [← MetricFrame.volume_cylinder]
      exact he.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have h2 (r : ℝ) (hr : r ∈ Ioo s t) (hr' : QuaternionBundle.sliceForm j r A ∉ F.irreducibles) :
      π ^ 2 * volume.real D ≤ a ^ 2 * b ^ 2 * (c * e r) := by
    have h3 : QuaternionBundle.sliceForm j r A = timeSlice B r := funext fun y => by
      rw [timeSlice, (hBA (r, y) (Ioo_subset_Icc_self hr)).eq_of_nhds]
      rfl
    have h4 := hB.isConnectionPath_timeSlice.isConnection r
    refine h4.pi_sq_mul_le (fun h5 => hr' (h3 ▸ ⟨h4, h5⟩)) hΦ hD hF hc ha hb
      (he.comp (Continuous.prodMk_right r)) fun y => ?_
    have h5 (i k : Fin 3) := QuaternionBundle.curvature_cylinder_succ (hB.1.isDiffAt (r, y)) i k
    have h6 (q : Fin 4 → ℝ) (hq : ∀ i, 0 ≤ q i) : ∑ i : Fin 3, q i.succ ≤ ∑ i, q i :=
      (le_add_of_nonneg_left (hq 0)).trans_eq (Fin.sum_univ_succ q).symm
    refine le_of_le_of_eq ?_ (F.cylinder.two_mul_energyDensity B (r, y)).symm
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h6 _ fun i => by positivity)
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (h6 _ fun i => by positivity)
    rw [h5]
    rfl
  have h3 : (Ioo s t ∩ {r | a ^ 2 * b ^ 2 * (c * e r) < π ^ 2 * volume.real D}).Nonempty := by
    have h0 : 0 ≤ ∫ r in Icc s t, e r :=
      integral_nonneg fun r => integral_nonneg fun y => F.cylinder.energyDensity_nonneg B (r, y)
    rw [h1] at h
    have hlt : 0 < t - s := pos_of_mul_pos_left (pos_of_mul_pos_right
      (lt_of_le_of_lt (by positivity) h) (sq_nonneg π)) measureReal_nonneg
    by_contra h3
    have h4 (r : ℝ) (hr : r ∈ Ioo s t) : π ^ 2 * volume.real D ≤ a ^ 2 * b ^ 2 * (c * e r) :=
      not_lt.1 fun h => h3 ⟨r, hr, h⟩
    have h5 := setIntegral_mono_on (μ := volume) (s := Ioo s t)
      (integrableOn_const measure_Ioo_lt_top.ne)
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo h4
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (sub_pos.1 hlt).le, integral_const_mul,
      integral_const_mul, ← integral_Icc_eq_integral_Ioo, smul_eq_mul] at h5
    linarith
  obtain ⟨u, v, huv, hsub⟩ := (isOpen_Ioo.inter (isOpen_lt (by fun_prop)
    continuous_const)).exists_Ioo_subset h3
  exact ⟨u, v, huv, fun r hr => (hsub hr).1, fun r hr => by_contra fun hr' =>
    (h2 r (hsub hr).1 hr').not_gt (hsub hr).2⟩

end FurtherProofs.InstantonKnot
