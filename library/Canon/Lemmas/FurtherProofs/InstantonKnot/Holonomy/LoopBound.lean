/-
Averages over loops of sections with two derivatives in the square mean.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.FloerAnalysis.LP.Morrey
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopGain

/-!
# Bounds for averages over loops

The average over the loops of an immersed solid torus of the size of a section on the cylinder
`ℝ × N` is a function on `ℝ × D²`, of dimension three.  If the section and its covariant derivatives
up to the second order are square integrable, this function and its derivative belong to `L⁶`, so it
is bounded by the inequality of Morrey.

## Main results

* `FurtherProofs.InstantonKnot.exists_loop_section_le`: the loops of one torus.
* `FurtherProofs.InstantonKnot.average_le`: the loops of finitely many tori.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]

variable [MeasurableSpace N] [BorelSpace N]

/-- The integral over the loops through a point of a smooth function, by the integrability of
bounds for the function and for its derivatives. -/
theorem exists_enorm_loop_le (T : MetricFrame I N 3) {c : ℝ} (hc : 0 ≤ c) :
    ∃ S : ℝ≥0, ∀ {q : ℝ × EuclideanSpace ℝ (Fin 2) → N} {C : ℝ≥0} {r : ℝ},
      HasLoopBound T q c C → 1 / 2 ≤ r → r ≤ 1 → ∀ {f w v : ℝ × N → ℝ},
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ f → (∀ p, |f p| ≤ w p) →
      (∀ i p, |frameDeriv T.cylinder.frame i f p| ≤ v p) →
      ∀ y : ℝ × EuclideanSpace ℝ (Fin 2), ‖y.2‖ ≤ r →
        ‖∫ s in (0 : ℝ)..c, f (y.1, q (s, y.2))‖ₑ ≤
          (S * C : ℝ≥0) * (eLpNorm (fun y : ℝ × EuclideanSpace ℝ (Fin 2) =>
              ∫⁻ s in Icc 0 c, ‖w (y.1, q (s, y.2))‖ₑ) 6
              (volume.restrict (univ ×ˢ Metric.closedBall 0 r)) +
            eLpNorm (fun y : ℝ × EuclideanSpace ℝ (Fin 2) =>
              ∫⁻ s in Icc 0 c, ‖v (y.1, q (s, y.2))‖ₑ) 6
              (volume.restrict (univ ×ˢ Metric.closedBall 0 r))) := by
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  set V₀ : ℝ≥0∞ := volume (Metric.closedBall (0 : ℝ) 1) *
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))
  have hV₀ : V₀ ≠ 0 := mul_ne_zero (Metric.measure_closedBall_pos _ _ one_pos).ne'
    (Metric.measure_closedBall_pos _ _ one_half_pos).ne'
  have hV₀t : V₀ ≠ ⊤ := ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
    (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨(V₀ ^ (-(1 / 6) : ℝ) * 16).toNNReal, fun {q C r} hq hr0 hr {f w v} hf hfw hfv y hy => ?_⟩
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r
  have hB : IsCompact B := isCompact_closedBall 0 r
  set V : ℝ≥0∞ := volume (Metric.closedBall (0 : ℝ) 1) * volume B
  have hV0V : V₀ ≤ V := mul_le_mul_right (measure_mono (Metric.closedBall_subset_closedBall hr0)) _
  have hV0 : V ≠ 0 := fun h => hV₀ (le_antisymm (hV0V.trans_eq h) zero_le)
  set K : ℝ := 1 + 3 * C
  have hK : 0 ≤ K := by positivity
  set g : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ → ℝ := fun z => f (z.1.1, q (z.2, z.1.2))
  have hg : ContDiff ℝ ∞ g := by
    refine (hf.comp ((contDiff_fst.comp contDiff_fst).contMDiff.prodMk (hq.contMDiff.comp
      (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contMDiff))).contDiff
  set U : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun y => ∫ s in (0 : ℝ)..c, g (y, s)
  have hU : ContDiff ℝ ∞ U := contDiffOn_univ.1
    (ParametricInterval.contDiffOn_integral isOpen_univ hg.contDiffOn)
  have hUd (y : ℝ × EuclideanSpace ℝ (Fin 2)) (hy : y.2 ∈ B) :
      ‖fderiv ℝ U y‖ₑ ≤ ENNReal.ofReal K * ∫⁻ s in Icc 0 c, ‖v (y.1, q (s, y.2))‖ₑ := by
    rw [(ParametricInterval.hasFDerivAt_integral isOpen_univ (hg.of_le (by simp)).contDiffOn
      (mem_univ y)).fderiv, intervalIntegral.integral_of_le hc,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono_set Ioc_subset_Icc_self).trans
        (setLIntegral_mono' measurableSet_Icc fun s hs => ?_))
    have h1 : (fderiv ℝ g (y, s)).comp (ContinuousLinearMap.inl ℝ _ ℝ) =
        fderiv ℝ (fun y : ℝ × EuclideanSpace ℝ (Fin 2) => f (y.1, q (s, y.2))) y := by
      have h0 : HasFDerivAt g (fderiv ℝ g (y, s)) (y, s) :=
        (hg.differentiable (by simp) _).hasFDerivAt
      exact (h0.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y s)).fderiv.symm
    have h2 := norm_fderiv_slice_le T hq.contMDiff (s := s) (y := y)
      (hf.mdifferentiable (by simp) _) (fun i => hfv i _) C.2 fun v =>
        hq.exists_mfderiv_eq (s, y.2) ⟨hs, Metric.closedBall_subset_closedBall hr hy⟩ v
    have h3 : 0 ≤ v (y.1, q (s, y.2)) := (abs_nonneg _).trans (hfv 0 _)
    rw [h1, Real.enorm_of_nonneg h3, ← ENNReal.ofReal_mul hK, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h2
  have hUw (y : ℝ × EuclideanSpace ℝ (Fin 2)) :
      ‖U y‖ₑ ≤ ∫⁻ s in Icc 0 c, ‖w (y.1, q (s, y.2))‖ₑ := by
    rw [show U y = _ from intervalIntegral.integral_of_le hc]
    refine (enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono_set Ioc_subset_Icc_self).trans (lintegral_mono fun s => ?_))
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hfw _).trans (le_abs_self _))
  set D := Metric.closedBall y.1 1 ×ˢ B
  have hD : volume D = V := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall]
    simp [V]
  have key := FloerAnalysis.enorm_le_morrey (μ := volume) (D := D) (u := U) (u' := fderiv ℝ U)
    (p := 6) (R := 2) ((convex_closedBall _ _).prod (convex_closedBall _ _))
    (Metric.isClosed_closedBall.measurableSet.prod hB.measurableSet) ?_ (by norm_num)
    (by simp; norm_num) (hD ▸ hV0)
    (fun z _ => (hU.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (hU.continuous_fderiv (by simp)).continuousOn (x := y)
    ⟨Metric.mem_closedBall_self zero_le_one, mem_closedBall_zero_iff.2 hy⟩
  · have hint (u G : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (k : ℝ≥0)
        (h : ∀ y, y.2 ∈ B → u y ≤ k * G y) : (∫⁻ z in D, u z ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
          k * eLpNorm G 6 (volume.restrict (univ ×ˢ B)) := by
      have h1 : (∫⁻ z in D, u z ^ (6 : ℝ)) ^ (1 / 6 : ℝ) = eLpNorm u 6 (volume.restrict D) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp
      rw [h1]
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' ?_ 6).trans
        (mul_le_mul_right (eLpNorm_mono_measure G (Measure.restrict_mono
          (prod_mono_left (subset_univ _)) le_rfl)) _)
      filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall.measurableSet.prod
        hB.measurableSet)] with z hz
      exact h z hz.2
    rw [hD] at key
    have h1 := hint _ _ 1 fun y _ => (hUw y).trans_eq (one_mul _).symm
    have h2 := hint _ _ K.toNNReal hUd
    have h3 : 2 * (6 / (6 - (finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ))) = 4 := by
      simp
      norm_num
    rw [h3] at key
    have h4 : V ^ (-(1 / 6) : ℝ) ≤ V₀ ^ (-(1 / 6) : ℝ) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
      gcongr
    have h5 : (1 : ℝ≥0∞) ≤ 16 * C := one_le_mul (by norm_num) (ENNReal.one_le_coe_iff.2 hq.one_le)
    have h6 : ENNReal.ofReal 4 * K.toNNReal ≤ 16 * C := by
      rw [ENNReal.ofReal_ofNat, ← ENNReal.coe_ofNat, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul,
        ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      have : (1 : ℝ) ≤ C := hq.one_le
      push_cast
      rw [Real.coe_toNNReal _ hK]
      linarith
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (by finiteness), mul_assoc, mul_assoc]
    refine key.trans (mul_le_mul' h4 ?_)
    rw [← mul_assoc, mul_add]
    refine add_le_add (h1.trans (mul_le_mul_left h5 _)) ((mul_le_mul_right h2 _).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_left h6 _
  · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
    rw [← dist_eq_norm, dist_comm]
    refine (dist_triangle_right _ _ (y.1, 0)).trans ?_
    have h1 : dist (x₁, x₂) (y.1, 0) ≤ 1 := max_le hx₁ (hx₂.trans hr)
    have h2 : dist (z₁, z₂) (y.1, 0) ≤ 1 := max_le hz₁ (hz₂.trans hr)
    linarith

/-- The derivatives of first order in the square mean. -/
theorem eLpNorm_add_sum_deriv_le {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) (f : N → V) (p : ℝ≥0∞) :
    eLpNorm f p T.volume + ∑ i, eLpNorm (F.deriv i f) p T.volume ≤
      (n + 1) * eLpNorm (F.orderSize 1 f) p T.volume := by
  have h (i : Fin n) : eLpNorm (F.deriv i f) p T.volume ≤ eLpNorm (F.orderSize 1 f) p T.volume := by
    refine eLpNorm_mono_enorm fun x => le_trans ?_ (le_add_self.trans_eq (enorm_eq_self _).symm)
    rw [MetricBundle.orderSize_zero, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (F.gradient f x) i)
  rw [add_mul, one_mul, add_comm]
  refine add_le_add ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp))
    (eLpNorm_mono_enorm fun x => (F.enorm_le_orderSize 1 f x).trans_eq (enorm_eq_self _).symm)

/-- **The loops of one torus**: the averages of a section over them are bounded by the derivatives
up to the second order in the square mean. -/
theorem exists_loop_section_le [T2Space N] [BoundarylessManifold I N] [SigmaCompactSpace N]
    [SecondCountableTopology N] {T : MetricFrame I N 3} (c : ℝ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T.cylinder V) :
    ∃ S : ℝ≥0, ∀ {q : ℝ × EuclideanSpace ℝ (Fin 2) → N} {B C : ℝ≥0} {r : ℝ},
      HasLoopBound T q c C → 1 / 2 ≤ r → 1 ≤ B * (1 - r) → ∀ {a : ℝ × N → V}, F.IsSmooth a →
        ∀ y : ℝ × EuclideanSpace ℝ (Fin 2), ‖y.2‖ ≤ r →
          ∫⁻ s in Icc 0 c, ‖a (y.1, q (s, y.2))‖ₑ ≤
            (S * (B + C) * C ^ 2 : ℝ≥0) * eLpNorm (F.orderSize 2 a) 2 T.cylinder.volume := by
  rcases lt_or_ge c 0 with hc | hc
  · exact ⟨0, fun _ _ _ {a} _ y _ => by simp [Icc_eq_empty (not_le.2 hc)]⟩
  obtain ⟨S, hS⟩ := exists_enorm_loop_le T hc
  obtain ⟨A, hA⟩ := exists_eLpNorm_six_section_le c F
  obtain ⟨A', hA'⟩ := exists_eLpNorm_six_section_le c F.forms
  refine ⟨S * (A + A') * 5, fun {q B C r} hq hr hB {a} ha y hy => ?_⟩
  have hr0 : 0 ≤ r := one_half_pos.le.trans hr
  have hr1 : r ≤ 1 := by
    by_contra! h
    exact absurd (hB.trans (mul_nonpos_of_nonneg_of_nonpos B.2 (sub_nonpos.2 h.le))) (by norm_num)
  obtain ⟨f, hf, hfa, hfd, hfl⟩ := ha.exists_seq_tendsto_norm
    (g := fun i x => ‖F.deriv i a x‖) fun i x => by
      rw [abs_norm]
      exact abs_real_inner_le_norm _ _
  have h1 (m : ℕ) := hS (w := fun p => ‖a p‖) (v := fun p => ‖F.gradient a p‖) hq hr hr1 (hf m)
    (hfa m) (fun i p => ((hfd m i p).trans_eq (abs_norm _)).trans
      (PiLp.norm_apply_le (F.gradient a p) i)) y hy
  simp only [enorm_norm] at h1
  have hq0 : Continuous fun s : ℝ => (y.1, q (s, y.2)) :=
    continuous_const.prodMk (hq.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))
  have h2 : Tendsto (fun m => ‖∫ s in (0 : ℝ)..c, f m (y.1, q (s, y.2))‖ₑ) atTop
      (𝓝 (∫⁻ s in Icc 0 c, ‖a (y.1, q (s, y.2))‖ₑ)) := by
    have h3 : Continuous fun s : ℝ => ‖a (y.1, q (s, y.2))‖ := ha.continuous_norm.comp hq0
    have h4 : ∫⁻ s in Icc 0 c, ‖a (y.1, q (s, y.2))‖ₑ =
        ‖∫ s in (0 : ℝ)..c, ‖a (y.1, q (s, y.2))‖‖ₑ := by
      rw [intervalIntegral.integral_of_le hc, ← integral_Icc_eq_integral_Ioc,
        Real.enorm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        ofReal_integral_eq_lintegral_ofReal h3.continuousOn.integrableOn_Icc
          (ae_of_all _ fun _ => norm_nonneg _)]
      simp only [ofReal_norm]
    rw [h4]
    refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖a (y.1, q (s, y.2))‖) (Eventually.of_forall fun m =>
        ((hf m).continuous.comp hq0).aestronglyMeasurable)
      (Eventually.of_forall fun m => ae_of_all _ fun s _ => hfa m _) (h3.intervalIntegrable _ _)
      (ae_of_all _ fun s _ => hfl _)).enorm
  refine (le_of_tendsto' h2 h1).trans ?_
  set O := eLpNorm (F.orderSize 2 a) 2 T.cylinder.volume
  have h5 : eLpNorm (F.orderSize 1 a) 2 T.cylinder.volume ≤ O := eLpNorm_mono_enorm fun x =>
    F.orderSize_le_orderSize (by norm_num)
  have h6 : eLpNorm (F.forms.orderSize 1 (F.gradient a)) 2 T.cylinder.volume ≤ O :=
    eLpNorm_mono_enorm fun x => le_add_self
  have h7 := (hA hq hr0 hB ha).trans (mul_le_mul_right ((eLpNorm_add_sum_deriv_le F a 2).trans
    (mul_le_mul_right h5 _)) _)
  have h8 := (hA' hq hr0 hB (MetricBundle.isSmooth_gradient ha)).trans (mul_le_mul_right
    ((eLpNorm_add_sum_deriv_le F.forms (F.gradient a) 2).trans (mul_le_mul_right h6 _)) _)
  refine (mul_le_mul_right (add_le_add h7 h8) _).trans_eq ?_
  push_cast
  ring

variable {ι : Type*} [Fintype ι]

/-- From the discs of parameters to a part of one of the tori. -/
theorem average_le {T : MetricFrame I N 3} {V : Type*} [NormedAddCommGroup V]
    {q : ι → ℝ × EuclideanSpace ℝ (Fin 2) → N} {k : ι} (b : Box T (q k))
    {K : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hKb : K ⊆ b.map.source) {r : ℝ}
    (hKr : ∀ p ∈ K, ‖p.2‖ ≤ r) {c : ℝ} {a : ℝ × N → V} {X : ℝ≥0∞}
    (hX : ∀ (j) (y : ℝ × EuclideanSpace ℝ (Fin 2)), ‖y.2‖ ≤ r →
      ∫⁻ s in Icc 0 c, ‖a (y.1, q j (s, y.2))‖ₑ ≤ X) (p : ℝ × N) :
    (q k '' K).indicator
      (fun x => ∑ j, ∫⁻ s in Icc 0 c, ‖a (p.1, q j (s, (b.map.invFun x).2))‖ₑ) p.2 ≤
        Fintype.card ι * X := by
  refine indicator_apply_le' (fun hx => ?_) fun _ => zero_le
  obtain ⟨z, hz, hzp⟩ := hx
  have h1 : b.map.invFun (q k z) = z := by
    rw [← b.eqOn (hKb hz)]
    exact b.map.left_inv (hKb hz)
  rw [← hzp, h1]
  refine (Finset.sum_le_card_nsmul _ _ X fun j _ => hX j (p.1, z.2) (hKr z hz)).trans_eq ?_
  rw [Finset.card_univ, nsmul_eq_mul]

end FurtherProofs.InstantonKnot
