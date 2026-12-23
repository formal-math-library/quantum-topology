/-
Fifth powers of functions on Euclidean four-space whose energy on small balls grows linearly.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.BallSobolev
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Kernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Fifth powers

A function on Euclidean four-space with derivatives in `L²` is in `L⁴`.  If the energy on a ball of
radius `s` is at most a multiple of `s`, it is in `L⁵`.

## Main results

* `FurtherProofs.PropertyP.lintegral_rpow_le_of_growth`: negative powers of the distance.
* `FurtherProofs.PropertyP.exists_lintegral_pow_five_le`: fifth powers.
-/

open MeasureTheory Set Metric
open scoped ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Negative powers of the distance** to a point have finite integral for a measure which grows
faster at the point. -/
theorem lintegral_rpow_le_of_growth {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {x : X} {p d : ℝ} {Q : ℝ≥0∞} (hp : 0 < p)
    (hpd : p < d) (hQ : μ univ ≤ Q)
    (hg : ∀ s ∈ Ioo (0 : ℝ) 1, μ (ball x s) ≤ Q * ENNReal.ofReal (s ^ d)) :
    ∫⁻ y, ENNReal.ofReal ((dist y x)⁻¹ ^ p) ∂μ ≤ ENNReal.ofReal (d / (d - p)) * Q := by
  have hd : 0 < d - p := sub_pos.2 hpd
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ fun y => by positivity)
    (by fun_prop) hp, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have h1 : ∫⁻ t in Ioc (0 : ℝ) 1, μ {y | t < (dist y x)⁻¹} * ENNReal.ofReal (t ^ (p - 1)) ≤
      Q * ENNReal.ofReal p⁻¹ := by
    have h2 : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal p⁻¹ := by
      rw [← ofReal_integral_eq_lintegral_ofReal,
        ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
        Real.zero_rpow hp.ne', sub_zero, one_div]
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact Real.rpow_nonneg ht.1.le _
    rw [← h2, ← lintegral_const_mul _ (by fun_prop)]
    gcongr
    exact (measure_mono (subset_univ _)).trans hQ
  have h2 : ∫⁻ t in Ioi (1 : ℝ), μ {y | t < (dist y x)⁻¹} * ENNReal.ofReal (t ^ (p - 1)) ≤
      Q * ENNReal.ofReal (d - p)⁻¹ := by
    have h3 : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (p - d - 1)) =
        ENNReal.ofReal (d - p)⁻¹ := by
      rw [← ofReal_integral_eq_lintegral_ofReal, integral_Ioi_rpow_of_lt (by linarith) one_pos,
        Real.one_rpow, sub_add_cancel, ← neg_sub d p, neg_div_neg_eq, one_div]
      · exact integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _
    rw [← h3, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    have h4 : {y | t < (dist y x)⁻¹} ⊆ ball x t⁻¹ := fun y hy => by
      rw [mem_ball, lt_inv_comm₀ _ ht0]
      · exact hy
      · exact inv_pos.1 (ht0.trans hy)
    calc μ {y | t < (dist y x)⁻¹} * ENNReal.ofReal (t ^ (p - 1))
        ≤ Q * ENNReal.ofReal (t⁻¹ ^ d) * ENNReal.ofReal (t ^ (p - 1)) := by
          gcongr
          exact (measure_mono h4).trans (hg _ ⟨inv_pos.2 ht0, inv_lt_one_of_one_lt₀ ht⟩)
      _ = _ := by
          rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.inv_rpow ht0.le,
            ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
          ring_nf
  refine (mul_le_mul' le_rfl (add_le_add h1 h2)).trans_eq ?_
  rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity), mul_left_comm,
    ← ENNReal.ofReal_mul hp.le, mul_comm]
  congr 2
  field_simp
  ring

/-- Negative powers of the distance have finite integral over balls. -/
theorem exists_setLIntegral_rpow_le (R : ℝ) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
    ∀ c x : EuclideanSpace ℝ (Fin 4),
      ∫⁻ y in ball c R, ENNReal.ofReal ((dist y x)⁻¹ ^ (39 / 10 : ℝ)) ≤ M := by
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨ENNReal.ofReal (4 / (4 - 39 / 10)) * (V + volume (ball (0 : EuclideanSpace ℝ (Fin 4)) R)),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hV, measure_ball_lt_top.ne⟩),
    fun c x => lintegral_rpow_le_of_growth (by norm_num) (by norm_num) ?_ fun s hs => ?_⟩
  · rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center]
    exact le_add_self
  · refine (Measure.restrict_apply_le _ _).trans ?_
    rw [Measure.addHaar_ball _ _ hs.1.le, finrank_euclideanSpace_fin, mul_comm]
    norm_cast
    gcongr
    exact le_self_add

/-- **Fifth powers of potentials** of functions whose square grows linearly on small balls. -/
theorem exists_lintegral_potential_pow_five_le (R : ℝ) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
    ∀ {G : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞} {c : EuclideanSpace ℝ (Fin 4)} {D : Set _} {Q : ℝ≥0∞},
      Measurable G → (∀ x ∉ ball c R, G x = 0) → D ⊆ ball c R → MeasurableSet D →
      ∫⁻ x, G x ≤ Q → (∀ x ∈ D, ∀ s ∈ Ioo (0 : ℝ) 1, ∫⁻ y in ball x s, G y ≤ Q * ENNReal.ofReal s) →
      ∫⁻ x in D, (∫⁻ y, ‖y - x‖ₑ ^ (-3 : ℝ) * G y ^ (1 / 2 : ℝ)) ^ 5 ≤ M * Q ^ (5 / 2 : ℝ) := by
  obtain ⟨M, hM, hMle⟩ := exists_setLIntegral_rpow_le R
  set w : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ≥0∞ := fun p x y =>
    ENNReal.ofReal ((dist y x)⁻¹ ^ p) with hw
  have hwm (p : ℝ) : Measurable fun z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) =>
      w p z.1 z.2 := by fun_prop
  refine ⟨10 ^ (3 / 2 : ℝ) * M ^ (7 / 2 : ℝ), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM), ?_⟩
  intro G c D Q hG hG0 hD hDm hQ hg
  have key (x) (hx : x ∈ D) : (∫⁻ y, ‖y - x‖ₑ ^ (-3 : ℝ) * G y ^ (1 / 2 : ℝ)) ^ 5 ≤
      (∫⁻ y, G y * w (39 / 10) x y) * (10 * Q) ^ (3 / 2 : ℝ) * M ^ (5 / 2 : ℝ) := by
    have hwx (p : ℝ) : Measurable (w p x) := by fun_prop
    have h1 := ENNReal.lintegral_prod_norm_pow_le (μ := volume) Finset.univ
      (f := ![fun y => G y * w (39 / 10) x y, fun y => G y * w (9 / 10) x y,
        (ball c R).indicator (w (39 / 10) x)]) (p := ![1 / 5, 3 / 10, 1 / 2]) (fun i _ => ?_)
      (by simp [Fin.sum_univ_three]; norm_num) (fun i _ => by fin_cases i <;> norm_num)
    · simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        lintegral_indicator measurableSet_ball] at h1
      have h2 : ∫⁻ y, G y * w (9 / 10) x y ≤ 10 * Q := by
        have h3 := lintegral_rpow_le_of_growth (μ := volume.withDensity G) (x := x) (Q := Q)
          (p := 9 / 10) (d := 1) (by norm_num) (by norm_num)
          (by rwa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ])
          fun s hs => by
            rw [withDensity_apply _ measurableSet_ball, Real.rpow_one]
            exact hg x hx s hs
        rw [lintegral_withDensity_eq_lintegral_mul _ hG (hwx _)] at h3
        exact h3.trans_eq (by norm_num)
      have h3 : ∫⁻ y, ‖y - x‖ₑ ^ (-3 : ℝ) * G y ^ (1 / 2 : ℝ) ≤
          ∫⁻ y, (G y * w (39 / 10) x y) ^ (1 / 5 : ℝ) * (G y * w (9 / 10) x y) ^ (3 / 10 : ℝ) *
            (ball c R).indicator (w (39 / 10) x) y ^ (1 / 2 : ℝ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton x)] with y hy
        by_cases h : y ∈ ball c R
        · have ht : 0 < dist y x := dist_pos.2 hy
          have h4 (p : ℝ) : w p x y = ENNReal.ofReal (dist y x) ^ (-p) := by
            show ENNReal.ofReal ((dist y x)⁻¹ ^ p) = _
            rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ENNReal.ofReal_rpow_of_pos ht]
          have h5 : ENNReal.ofReal (dist y x) ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
          have h6 (p q : ℝ) := ENNReal.rpow_add p q h5 ENNReal.ofReal_ne_top
          rw [indicator_of_mem h, h4, h4, ← ofReal_norm, ← dist_eq_norm,
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, show (1 / 2 : ℝ) = 1 / 5 + 3 / 10 by norm_num,
            ENNReal.rpow_add_of_nonneg (x := G y) _ _ (by norm_num) (by norm_num),
            show (-3 : ℝ) = -(39 / 10) * (1 / 5) + -(9 / 10) * (3 / 10) +
              -(39 / 10) * (1 / 5 + 3 / 10) by norm_num, h6, h6]
          exact le_of_eq (by ring)
        · rw [hG0 y h, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
          exact zero_le
      have h4 := pow_le_pow_left₀ zero_le (h3.trans h1) 5
      refine h4.trans ?_
      rw [mul_pow, mul_pow]
      have h5 (X : ℝ≥0∞) (p : ℝ) : (X ^ p) ^ 5 = X ^ (p * 5) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_cast
      rw [h5, h5, h5, show (1 / 5 : ℝ) * 5 = 1 by norm_num, ENNReal.rpow_one,
        show (3 / 10 : ℝ) * 5 = 3 / 2 by norm_num, show (1 / 2 : ℝ) * 5 = 5 / 2 by norm_num]
      gcongr
      exact hMle c x
    · fin_cases i
      · exact (hG.mul (hwx _)).aemeasurable
      · exact (hG.mul (hwx _)).aemeasurable
      · exact ((hwx _).indicator measurableSet_ball).aemeasurable
  calc ∫⁻ x in D, (∫⁻ y, ‖y - x‖ₑ ^ (-3 : ℝ) * G y ^ (1 / 2 : ℝ)) ^ 5
      ≤ ∫⁻ x in D, (∫⁻ y, G y * w (39 / 10) x y) * ((10 * Q) ^ (3 / 2 : ℝ) * M ^ (5 / 2 : ℝ)) :=
        setLIntegral_mono' hDm fun x hx => (key x hx).trans_eq (mul_assoc _ _ _)
    _ = (∫⁻ y, G y * ∫⁻ x in D, w (39 / 10) x y) *
          ((10 * Q) ^ (3 / 2 : ℝ) * M ^ (5 / 2 : ℝ)) := by
        have h1 : Measurable fun z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) =>
            G z.2 * w (39 / 10) z.1 z.2 := (hG.comp measurable_snd).mul (hwm _)
        rw [lintegral_mul_const _ h1.lintegral_prod_right',
          lintegral_lintegral_swap h1.aemeasurable]
        congr 2 with y
        exact lintegral_const_mul (G y) (by fun_prop : Measurable fun x => w (39 / 10) x y)
    _ ≤ (Q * M) * ((10 * Q) ^ (3 / 2 : ℝ) * M ^ (5 / 2 : ℝ)) := by
        gcongr
        refine (lintegral_mono fun y => mul_le_mul' le_rfl (?_ : _ ≤ M)).trans ?_
        · refine (lintegral_mono_set hD).trans ((lintegral_mono fun x => ?_).trans (hMle c y))
          rw [hw, dist_comm]
        · rw [lintegral_mul_const _ hG]
          gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show (7 / 2 : ℝ) = 1 + 5 / 2 by norm_num,
          ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num,
          ENNReal.rpow_add_of_nonneg (x := Q) _ _ (by norm_num) (by norm_num), ENNReal.rpow_one,
          ENNReal.rpow_one]
        ring

/-- **Fifth powers** of a function on a ball whose energy on small balls grows linearly. -/
theorem exists_lintegral_pow_five_le {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {γ : Fin 4 → V →L[ℝ] W} (hγ : IsDiracSymbol γ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : EuclideanSpace ℝ (Fin 4) → V} {c : EuclideanSpace ℝ (Fin 4)} {Q : ℝ},
      ContDiffOn ℝ 1 f (ball c R) → 0 ≤ Q →
      IntegrableOn (fun x => ‖f x‖ ^ 2 + ∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2)
        (ball c R) →
      ∫ x in ball c R, (‖f x‖ ^ 2 + ∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2) ≤ Q →
      (∀ x ∈ ball c r, ∀ s ∈ Ioo (0 : ℝ) 1, ∫ y in ball c R ∩ ball x s,
        (‖f y‖ ^ 2 + ∑ i, ‖fderiv ℝ f y (EuclideanSpace.single i 1)‖ ^ 2) ≤ Q * s) →
      ∫⁻ x in ball c r, ‖f x‖ₑ ^ 5 ≤ ENNReal.ofReal (C * Q ^ (5 / 2 : ℝ)) := by
  obtain ⟨K, hK⟩ := hγ.exists_enorm_le_lintegral
  obtain ⟨M, hM, hcut⟩ := exists_eqOn_ball V hr hrR
  obtain ⟨N, hN, hpot⟩ := exists_lintegral_potential_pow_five_le R
  refine ⟨K ^ 5 * N.toReal * (4 * M) ^ (5 / 2 : ℝ), by positivity, ?_⟩
  intro f c Q hf hQ hfi hfQ hg
  obtain ⟨v, hv, hvc, hvf, hpt⟩ := hcut hf
  set w : EuclideanSpace ℝ (Fin 4) → ℝ := fun x =>
    ‖f x‖ ^ 2 + ∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2 with hw
  set G : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞ := fun y =>
    ‖∑ j, γ j (fderiv ℝ v y (EuclideanSpace.single j 1))‖ₑ ^ 2 with hG
  have hw0 (x) : 0 ≤ w x := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hGm : Measurable G := by
    have h1 : Continuous fun y => ∑ j, γ j (fderiv ℝ v y (EuclideanSpace.single j 1)) :=
      continuous_finsetSum _ fun j _ => (γ j).continuous.comp
        ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact h1.enorm.measurable.pow_const 2
  have hGw (x) : G x ≤ (ball c R).indicator (fun x => ENNReal.ofReal (4 * M * w x)) x := by
    have h1 : ‖∑ j, γ j (fderiv ℝ v x (EuclideanSpace.single j 1))‖ ^ 2 ≤
        4 * ∑ j, ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      simp only [hγ.norm_map]
      exact sq_sum_le_card_mul_sum_sq.trans_eq (by simp)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (hpt x) four_pos.le)
    simp only [hG]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
    by_cases hx : x ∈ ball c R
    · rw [indicator_of_mem hx, indicator_of_mem hx, mul_assoc]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, ENNReal.ofReal_zero]
  have hGS (S : Set (EuclideanSpace ℝ (Fin 4))) :
      ∫⁻ x in S, G x ≤ ENNReal.ofReal (4 * M * ∫ x in ball c R ∩ S, w x) := by
    refine (lintegral_mono hGw).trans_eq ?_
    rw [setLIntegral_indicator measurableSet_ball, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal ((hfi.mono_set inter_subset_left).const_mul _)
        (ae_of_all _ fun x => mul_nonneg (by positivity) (hw0 x))]
  have h1 := hpot (G := G) (c := c) (D := ball c r) (Q := ENNReal.ofReal (4 * M * Q)) hGm
    (fun x hx => le_antisymm ((hGw x).trans_eq (indicator_of_notMem hx _)) zero_le)
    (ball_subset_ball hrR.le) measurableSet_ball ?_ fun x hx s hs => ?_
  · calc ∫⁻ x in ball c r, ‖f x‖ₑ ^ 5
        ≤ ∫⁻ x in ball c r, K ^ 5 * (∫⁻ y, ‖y - x‖ₑ ^ (-3 : ℝ) * G y ^ (1 / 2 : ℝ)) ^ 5 := by
          refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
          rw [← hvf hx, ← mul_pow]
          refine pow_le_pow_left₀ zero_le ((hK v hv hvc x).trans_eq ?_) 5
          congr 2 with y
          simp only [hG]
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
      _ ≤ K ^ 5 * (N * ENNReal.ofReal (4 * M * Q) ^ (5 / 2 : ℝ)) := by
          rw [lintegral_const_mul' _ _ (by finiteness)]
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            Real.mul_rpow (by positivity) hQ, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hN,
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal]
          ring
  · rw [← setLIntegral_univ]
    refine (hGS univ).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [inter_univ]
    gcongr
  · refine (hGS _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc (4 * M)]
    gcongr
    exact hg x hx s hs

end FurtherProofs.PropertyP
