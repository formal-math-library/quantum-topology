/-
The slices of solutions with given limits at cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Breaks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Critical
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Separation

/-!
# The slices of solutions tend to the limits

Let a connection have given limits at the ends of a four-manifold, in the mean, and solve the
equation of anti-self-duality with the slice terms far out.  Then its slices also tend to these
limits uniformly, after gauge transformations.  For the energy is finite, so the slices are nearly
critical far out, and their limit is determined in the mean.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.HasLimit.exists_norm_gaugeTransform_sub_le`: the slices
  on one half of a cylinder.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isNearAfter`: the slices on the ends.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {ε r C δ : ℝ}
  {A : ℝ × N → FormSpace} {B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Times near each other. -/
private theorem sub_le_mul {s t c : ℝ} (hε : ε * ε = 1) (h : |s - t| ≤ c) :
    ε * t - c ≤ ε * s := by
  have h1 := abs_le.1 h
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> linarith [h1.1, h1.2]

/-- Integrals over unit intervals far out. -/
private theorem tendsto_integral_far {f : ℝ → ℝ} (hf : Continuous f) (hε : ε * ε = 1)
    (h : IntegrableOn f {t | r ≤ ε * t}) {t : ℕ → ℝ} (ht : ∀ n : ℕ, n ≤ ε * t n) :
    Tendsto (fun n => ∫ s in Ioo (t n - 1) (t n + 1), f s) atTop (𝓝 0) := by
  have hb (s t : ℝ) (hs : s ∈ Ioo (t - 1) (t + 1)) : ε * t - 1 ≤ ε * s :=
    sub_le_mul hε (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have h1 : Tendsto (fun n => ∫ s in {t | r ≤ ε * t}, (Ioo (t n - 1) (t n + 1)).indicator f s)
      atTop (𝓝 (∫ s in {t | r ≤ ε * t}, 0)) := by
    refine tendsto_integral_of_dominated_convergence (fun s => ‖f s‖)
      (fun n => hf.aestronglyMeasurable.indicator measurableSet_Ioo) h.norm
      (fun n => .of_forall fun s => norm_indicator_le_norm_self _ _) (.of_forall fun s => ?_)
    obtain ⟨m, hm⟩ := exists_nat_gt (|s| + 1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    refine (indicator_of_notMem (fun hs => ?_) _).symm
    have h3 : ε * s - |s| ≤ ε * 0 := sub_le_mul hε (by simp)
    linarith [hb s (t n) hs, ht n, (Nat.cast_le (α := ℝ)).2 hn]
  rw [integral_zero] at h1
  obtain ⟨m, hm⟩ := exists_nat_gt (r + 1)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right fun s hs => ?_]
  exact (by linarith [hb s (t n) hs, ht n, (Nat.cast_le (α := ℝ)).2 hn] : r ≤ ε * s)

/-- Connections whose transforms come arbitrarily near are gauge equivalent. -/
theorem QuaternionBundle.isGaugeEquivalent_of_forall_exists
    {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hX : F.forms.IsSmooth X) (hB : F.forms.IsSmooth B)
    (h : ∀ η : ℝ≥0, 0 < η → ∃ w ∈ F.gaugeGroup,
      eLpNorm (fun x => F.gaugeTransform w X x - B x) 2 T.volume ≤ η) :
    F.IsGaugeEquivalent X B := by
  by_contra hXB
  obtain ⟨K, η, -, hη, h'⟩ := exists_le_eLpNorm_gaugeTransform_sub hX hB hXB
  obtain ⟨w, hw, hwη⟩ := h (η / 2) (half_pos hη)
  have h1 := (h' w fun x _ => ⟨hw.1.isSmoothAt x, hw.2 x⟩).trans
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hwη)
  exact (half_lt_self hη).not_ge (ENNReal.coe_le_coe.1 h1)

/-- **The slices of a solution tend to its limit.** -/
theorem SliceTerm.HasLimit.exists_norm_gaugeTransform_sub_le [ConnectedSpace N]
    (h : S.HasLimit ε r A B) (hδ : 0 < δ) : ∃ R, ∀ t, R ≤ ε * t → ∃ g ∈ F.gaugeGroup, ∀ y,
      ‖F.gaugeTransform g (timeSlice A t) y - B y‖ ≤ δ := by
  have hA := h.toIsSolutionOn
  have hB := h.isConnection_limit
  have hε := h.mul_self
  have hE := h.integrableOn_sliceEnergy
  obtain ⟨P, hP, hPA⟩ := hA.exists_isFlowLine
  by_contra! hR
  choose t ht hδt using fun n : ℕ => hR n
  -- the solution is slow far out
  have hP2 (s : ℝ) (hs : r ≤ ε * s) : F.sliceEnergy A s =
      ∫ x, ‖S.gradient (P s) x‖ ^ 2 ∂T.volume := by
    obtain ⟨g, hg, hgA⟩ := hPA s
    rw [hA.sliceEnergy_eq hs, hgA]
    simp only [S.norm_gradient_gaugeTransform
      (hA.isConnection.isConnectionPath_timeSlice.isConnection s) hg]
  have hslow (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ∀ s, |s - t n| ≤ 1 / 2 → r ≤ ε * s ∧
      ∀ x, ‖S.gradient (P s) x‖ ≤ η := by
    obtain ⟨e₀, he₀, c, hc, h⟩ := S.exists_velocity_le
    have he : 0 < min e₀ (η / c) := lt_min he₀ (div_pos hη hc)
    obtain ⟨m, hm⟩ := exists_nat_gt (r + 1)
    filter_upwards [(tendsto_integral_far hA.isConnection.continuous_sliceEnergy hε hE
      ht).eventually_le_const (pow_pos he 2), eventually_ge_atTop m] with n hn hmn s hs
    have h1 (s : ℝ) (hs : |s - t n| ≤ 1) : r ≤ ε * s := by
      linarith [sub_le_mul hε hs, ht n, (Nat.cast_le (α := ℝ)).2 hmn]
    have h2 (s : ℝ) (hs : s ∈ Ioo (t n - 1) (t n + 1)) : r ≤ ε * s :=
      h1 s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs => hP2 s (h2 s hs)] at hn
    refine ⟨h1 s (by linarith), fun x => (h P (t n) _ (hP.mono h2) he.le (min_le_left _ _) hn s hs
      x).trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')
  have hmove (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ∀ s, |s - t n| ≤ 1 / 2 →
      ∀ y, ‖P s y - P (t n) y‖ ≤ η := by
    filter_upwards [hslow η hη] with n hn s hs y
    have h1 := (convex_closedBall (t n) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => P s y) (f' := fun s => -S.gradient (P s) y) (C := η)
      (fun s hs => (hP.hasDerivAt s (hn s hs).1 y).hasDerivWithinAt)
      (fun s hs => by rw [norm_neg]; exact (hn s hs).2 y)
      (Metric.mem_closedBall_self (by norm_num)) hs
    refine h1.trans (mul_le_of_le_one_right hη.le ?_)
    rw [Real.norm_eq_abs]
    linarith
  -- some slices are near `B` in the mean
  have hmean (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ∃ s, |s - t n| ≤ 1 / 2 ∧
      ∫ y, ‖A (s, y) - pathForm (fun _ => B) (s, y)‖ ^ 2 ∂T.volume ≤ η := by
    filter_upwards [(tendsto_integral_far h.continuous_integral hε h.integrableOn
      ht).eventually_le_const hη] with n hn
    have h1 : volume (Ioo (t n - 1 / 2) (t n + 1 / 2)) = 1 := by
      rw [Real.volume_Ioo, add_sub_sub_cancel, add_halves, ENNReal.ofReal_one]
    have h2 := h.continuous_integral.integrableOn_Icc (μ := volume) (a := t n - 1) (b := t n + 1)
    obtain ⟨s, hs, hsη⟩ := exists_le_setAverage (h1 ▸ one_ne_zero) (h1 ▸ ENNReal.one_ne_top)
      (h2.mono_set fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    refine ⟨s, abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, hsη.trans (le_trans ?_ hn)⟩
    rw [setAverage_eq, measureReal_def, h1, ENNReal.toReal_one, inv_one, one_smul]
    exact setIntegral_mono_set (h2.mono_set Ioo_subset_Icc_self)
      (.of_forall fun s => integral_nonneg fun _ => sq_nonneg _)
      (.of_forall fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  -- the limit
  obtain ⟨X, hX, hXP⟩ := S.exists_isCritical (l := hyperfilter ℕ) (B := fun n => P (t n))
    (fun n => hP.isConnectionPath.isConnection (t n)) fun η hη =>
      ((hslow η hη).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn =>
        (hn (t n) (by simp)).2
  have hXB : F.IsGaugeEquivalent X B := by
    refine QuaternionBundle.isGaugeEquivalent_of_forall_exists hX.1.1 hB.1 fun η hη => ?_
    obtain ⟨ζ, hζη, hζ⟩ : ∃ ζ : ℝ, T.volume univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (ζ + ζ) +
        ENNReal.ofReal ζ ≤ η ∧ 0 < ζ := by
      have h1 : Tendsto (fun ζ : ℝ => ENNReal.ofReal (ζ + ζ)) (𝓝[>] 0) (𝓝 0) :=
        ((ENNReal.continuous_ofReal.comp (continuous_id.add continuous_id)).tendsto' 0 0
          (by simp)).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) :=
        (ENNReal.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      have h3 := (ENNReal.Tendsto.const_mul (a := T.volume univ ^ (2 : ℝ≥0∞).toReal⁻¹) h1
        (.inr (by finiteness))).add h2
      rw [mul_zero, add_zero] at h3
      exact ((h3.eventually (ge_mem_nhds (ENNReal.coe_pos.2 hη))).and self_mem_nhdsWithin).exists
    obtain ⟨n, ⟨g, hg, hgX⟩, hn, s, hs, hsb⟩ := ((hXP ζ hζ).and
      (((hmove ζ hζ).and (hmean (ζ ^ 2) (by positivity))).filter_mono
        Nat.hyperfilter_le_atTop)).exists
    obtain ⟨k, hk, hkP⟩ := hPA s
    obtain ⟨w, hw, hwA⟩ := QuaternionBundle.IsGaugeEquivalent.symm
      ⟨k * g, mul_mem hk hg, QuaternionBundle.gaugeTransform_mul hk hg (timeSlice A s)⟩
    rw [← hkP] at hwA
    have h1 (y : N) : ‖F.gaugeTransform w X y - timeSlice A s y‖ ≤ ζ + ζ := by
      rw [← hwA, QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hw.2 y)]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (F.gaugeTransform g (P (t n)) y) _).trans
        (add_le_add ?_ ?_)
      · rw [norm_sub_rev]
        exact hgX y
      · rw [QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hg.2 y), norm_sub_rev]
        exact hn s hs y
    have hAs := hA.isConnection.isConnectionPath_timeSlice.isConnection s
    have h2 : eLpNorm (fun y => timeSlice A s y - B y) 2 T.volume ≤ ENNReal.ofReal ζ := by
      have hm := (hAs.1.sub hB.1).memLp_restrict 2 isCompact_univ
      rw [Measure.restrict_univ] at hm
      rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      refine ENNReal.ofReal_le_ofReal ((Real.rpow_inv_le_iff_of_pos (integral_nonneg fun y => by
        positivity) hζ.le (by simp)).2 ?_)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      refine (integral_mono (hm.integrable_norm_pow two_ne_zero) ?_ fun y => ?_).trans hsb
      · have h3 : Continuous fun p => ‖A p - pathForm (fun _ => B) p‖ ^ 2 :=
          (hA.isConnection.1.sub hB.path.isConnection_pathForm.1).continuous_norm.pow 2
        exact (h3.comp (Continuous.prodMk_right s)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      · beta_reduce
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3)]
        exact le_add_of_nonneg_left (sq_nonneg _)
    refine ⟨w, hw, le_trans ?_ hζη⟩
    have h3 : (fun y => F.gaugeTransform w X y - B y) =
        (fun y => F.gaugeTransform w X y - timeSlice A s y) + fun y => timeSlice A s y - B y := by
      funext y
      exact (sub_add_sub_cancel _ _ _).symm
    rw [h3]
    refine (eLpNorm_add_le
      (((hX.1.gaugeTransform hw).1.sub hAs.1).stronglyMeasurable.aestronglyMeasurable)
      ((hAs.1.sub hB.1).stronglyMeasurable.aestronglyMeasurable) one_le_two).trans
        (add_le_add (eLpNorm_le_of_ae_bound (.of_forall h1)) h2)
  obtain ⟨v, hv, hvX⟩ := hXB
  obtain ⟨n, g, hg, hgX⟩ := (hXP δ hδ).exists
  obtain ⟨k, hk, hkP⟩ := hPA (t n)
  obtain ⟨y, hy⟩ := hδt n (k * g * v) (mul_mem (mul_mem hk hg) hv)
  rw [QuaternionBundle.gaugeTransform_mul (mul_mem hk hg) hv, QuaternionBundle.gaugeTransform_mul hk
    hg, ← hkP, ← hvX, QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hv.2 y)] at hy
  exact hy.not_ge (hgX y)

section Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ}
  {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass}

/-- **The slices of solutions tend to the limits.** -/
theorem QuaternionBundle.Ends.exists_isNearAfter (hA : F.IsConnection A) (hx : A ∈ W.withLimits x)
    (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, ∀ k, W.IsNearAfter A k (x k) δ R := by
  obtain ⟨A₀, R₀, -, hn, hx⟩ := hx
  have key (k : κ) : ∃ R, W.IsNearAfter A k (x k) δ R := by
    obtain ⟨R, hR⟩ := h k
    set r := max (max R R₀) 0 + 1
    obtain ⟨u, hu, D, B, hB, hD, hDA⟩ := hR.exists_hasLimit (r := r) hA hn (hx k)
      (by linarith [le_max_left R R₀, le_max_left (max R R₀) 0])
      (by linarith [le_max_right R R₀, le_max_left (max R R₀) 0])
      (by linarith [le_max_right (max R R₀) 0])
    have : ConnectedSpace (W.toEnd k).toEnd.Slice := inferInstanceAs (ConnectedSpace (N k).Slice)
    obtain ⟨R', hR'⟩ := hD.exists_norm_gaugeTransform_sub_le hδ
    refine ⟨max r R', fun t ht => ?_⟩
    have ht' : r ≤ (W.toEnd k).toEnd.sign * t := (le_max_left _ _).trans ht
    have h0 : 0 < (W.toEnd k).toEnd.sign * t := by linarith [le_max_right (max R R₀) 0]
    obtain ⟨g, hg, hgB⟩ := hR' t ((le_max_right _ _).trans ht)
    have h1 : timeSlice D t = (W.toEnd k).slice (F.gaugeTransform u A) t := funext fun y => by
      rw [timeSlice, (hDA (t, y) ht').eq_of_nhds]
      rfl
    rw [h1, (W.toEnd k).slice_gaugeTransform hu.1 A h0, ← gaugeTransform_mul
      ((W.toEnd k).slice_mem_gaugeGroup hu h0) hg] at hgB
    exact ⟨B, hB, _, mul_mem ((W.toEnd k).slice_mem_gaugeGroup hu h0) hg, hgB⟩
  choose R hR using key
  obtain ⟨r, hr⟩ := (finite_range R).bddAbove
  exact ⟨r, fun k t ht => hR k t ((hr (mem_range_self k)).trans ht)⟩

end Ends

end FurtherProofs.InstantonKnot
