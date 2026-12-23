/-
Fifth powers of functions on Euclidean four-space whose energy on small balls grows slowly.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.FifthPower

/-!
# Fifth powers and slow growth

A function on Euclidean four-space is in `L⁵` if its energy on a ball of radius `s` is at most a
multiple of `s ^ d` for an exponent `d > 2 / 3`.  The case `d = 1` is in `Puncture/FifthPower.lean`.

## Main results

* `FurtherProofs.PropertyP.exists_lintegral_pow_five_le_of_growth`: fifth powers.
-/

open MeasureTheory Set Metric
open scoped ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- Negative powers of the distance, up to the dimension, have finite integral over balls. -/
theorem exists_setLIntegral_inv_dist_rpow_le {p : ℝ} (hp : 0 < p) (hp4 : p < 4) (R : ℝ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ c x : E₄,
      ∫⁻ y in ball c R, ENNReal.ofReal ((dist y x)⁻¹ ^ p) ≤ M := by
  set V := volume (ball (0 : E₄) 1)
  refine ⟨ENNReal.ofReal (4 / (4 - p)) * (V + volume (ball (0 : E₄) R)),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨measure_ball_lt_top.ne, measure_ball_lt_top.ne⟩),
    fun c x => lintegral_rpow_le_of_growth hp hp4 ?_ fun s hs => ?_⟩
  · rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center]
    exact le_add_self
  · refine (Measure.restrict_apply_le _ _).trans ?_
    rw [Measure.addHaar_ball _ _ hs.1.le, finrank_euclideanSpace_fin, mul_comm]
    norm_cast
    gcongr
    exact le_self_add

/-- **Fifth powers of potentials** of functions whose square has a growth exponent above `2 / 3` on
small balls. -/
theorem exists_lintegral_potential_pow_five_le_of_growth {d : ℝ} (hd : 2 / 3 < d) (hd1 : d ≤ 1)
    (R : ℝ) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ {G : E₄ → ℝ≥0∞} {c : E₄} {D : Set E₄} {Q : ℝ≥0∞},
      Measurable G → (∀ x ∉ ball c R, G x = 0) → D ⊆ ball c R → MeasurableSet D → ∫⁻ x, G x ≤ Q →
      (∀ x ∈ D, ∀ s ∈ Ioo (0 : ℝ) 1, ∫⁻ y in ball x s, G y ≤ Q * ENNReal.ofReal (s ^ d)) →
      ∫⁻ x in D, (∫⁻ y, ‖y - x‖ₑ ^ (-3 : ℝ) * G y ^ (1 / 2 : ℝ)) ^ 5 ≤ M * Q ^ (5 / 2 : ℝ) := by
  set δ := (3 * d - 2) / 10 with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨M, hM, hMle⟩ := exists_setLIntegral_inv_dist_rpow_le (p := 4 - δ) (by linarith)
    (by linarith) R
  set L := ENNReal.ofReal (d / δ)
  set w : ℝ → E₄ → E₄ → ℝ≥0∞ := fun p x y => ENNReal.ofReal ((dist y x)⁻¹ ^ p) with hw
  have hwm (p : ℝ) : Measurable fun z : E₄ × E₄ => w p z.1 z.2 := by fun_prop
  refine ⟨L ^ (3 / 2 : ℝ) * M ^ (7 / 2 : ℝ), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM), ?_⟩
  intro G c D Q hG hG0 hD hDm hQ hg
  have hmul (X : ℝ≥0∞) (p : ℝ) : (X ^ p) ^ 5 = X ^ (p * 5) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_cast
  have key (x) (hx : x ∈ D) : (∫⁻ y, ‖y - x‖ₑ ^ (-3 : ℝ) * G y ^ (1 / 2 : ℝ)) ^ 5 ≤
      (∫⁻ y, G y * w (4 - δ) x y) * ((L * Q) ^ (3 / 2 : ℝ) * M ^ (5 / 2 : ℝ)) := by
    have hwx (p : ℝ) : Measurable (w p x) := by fun_prop
    have h1 := ENNReal.lintegral_prod_norm_pow_le (μ := volume) Finset.univ
      (f := ![fun y => G y * w (4 - δ) x y, fun y => G y * w (d - δ) x y,
        (ball c R).indicator (w (4 - δ) x)]) (p := ![1 / 5, 3 / 10, 1 / 2]) (fun i _ => ?_)
      (by simp [Fin.sum_univ_three]; norm_num) (fun i _ => by fin_cases i <;> norm_num)
    · simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        lintegral_indicator measurableSet_ball] at h1
      have h2 : ∫⁻ y, G y * w (d - δ) x y ≤ L * Q := by
        have h3 := lintegral_rpow_le_of_growth (μ := volume.withDensity G) (x := x) (Q := Q)
          (p := d - δ) (d := d) (by linarith) (by linarith)
          (by rwa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ])
          fun s hs => (withDensity_apply _ measurableSet_ball).trans_le (hg x hx s hs)
        rw [lintegral_withDensity_eq_lintegral_mul _ hG (hwx _), sub_sub_cancel] at h3
        exact h3
      have h3 : ∫⁻ y, ‖y - x‖ₑ ^ (-3 : ℝ) * G y ^ (1 / 2 : ℝ) ≤
          ∫⁻ y, (G y * w (4 - δ) x y) ^ (1 / 5 : ℝ) * (G y * w (d - δ) x y) ^ (3 / 10 : ℝ) *
            (ball c R).indicator (w (4 - δ) x) y ^ (1 / 2 : ℝ) := by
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
            show (-3 : ℝ) = -(4 - δ) * (1 / 5) + -(d - δ) * (3 / 10) +
              -(4 - δ) * (1 / 5 + 3 / 10) by linarith, h6, h6]
          exact le_of_eq (by ring)
        · rw [hG0 y h, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
          exact zero_le
      refine (pow_le_pow_left₀ zero_le (h3.trans h1) 5).trans ?_
      rw [mul_pow, mul_pow, hmul, hmul, hmul, show (1 / 5 : ℝ) * 5 = 1 by norm_num,
        ENNReal.rpow_one, show (3 / 10 : ℝ) * 5 = 3 / 2 by norm_num,
        show (1 / 2 : ℝ) * 5 = 5 / 2 by norm_num, mul_assoc]
      gcongr
      exact hMle c x
    · fin_cases i
      · exact (hG.mul (hwx _)).aemeasurable
      · exact (hG.mul (hwx _)).aemeasurable
      · exact ((hwx _).indicator measurableSet_ball).aemeasurable
  have h1 : Measurable fun z : E₄ × E₄ => G z.2 * w (4 - δ) z.1 z.2 :=
    (hG.comp measurable_snd).mul (hwm _)
  calc ∫⁻ x in D, (∫⁻ y, ‖y - x‖ₑ ^ (-3 : ℝ) * G y ^ (1 / 2 : ℝ)) ^ 5
      ≤ ∫⁻ x in D, (∫⁻ y, G y * w (4 - δ) x y) * ((L * Q) ^ (3 / 2 : ℝ) * M ^ (5 / 2 : ℝ)) :=
        setLIntegral_mono' hDm key
    _ = (∫⁻ y, G y * ∫⁻ x in D, w (4 - δ) x y) * ((L * Q) ^ (3 / 2 : ℝ) * M ^ (5 / 2 : ℝ)) := by
        rw [lintegral_mul_const _ h1.lintegral_prod_right',
          lintegral_lintegral_swap h1.aemeasurable]
        congr 2 with y
        exact lintegral_const_mul (G y) (by fun_prop : Measurable fun x => w (4 - δ) x y)
    _ ≤ (Q * M) * ((L * Q) ^ (3 / 2 : ℝ) * M ^ (5 / 2 : ℝ)) := by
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

/-- **Fifth powers** of a function on a ball whose energy has a growth exponent above `2 / 3` on
small balls. -/
theorem exists_lintegral_pow_five_le_of_growth {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {γ : Fin 4 → V →L[ℝ] W} (hγ : IsDiracSymbol γ) {d r R : ℝ}
    (hd : 2 / 3 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E₄ → V} {c : E₄} {Q : ℝ}, ContDiffOn ℝ 1 f (ball c R) → 0 ≤ Q →
      IntegrableOn (fun x => ‖f x‖ ^ 2 + ∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2)
        (ball c R) →
      ∫ x in ball c R, (‖f x‖ ^ 2 + ∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2) ≤ Q →
      (∀ x ∈ ball c r, ∀ s ∈ Ioo (0 : ℝ) 1, ∫ y in ball c R ∩ ball x s,
        (‖f y‖ ^ 2 + ∑ i, ‖fderiv ℝ f y (EuclideanSpace.single i 1)‖ ^ 2) ≤ Q * s ^ d) →
      ∫⁻ x in ball c r, ‖f x‖ₑ ^ 5 ≤ ENNReal.ofReal (C * Q ^ (5 / 2 : ℝ)) := by
  obtain ⟨K, hK⟩ := hγ.exists_enorm_le_lintegral
  obtain ⟨M, hM, hcut⟩ := exists_eqOn_ball V hr hrR
  obtain ⟨N, hN, hpot⟩ := exists_lintegral_potential_pow_five_le_of_growth hd hd1 R
  refine ⟨K ^ 5 * N.toReal * (4 * M) ^ (5 / 2 : ℝ), by positivity, ?_⟩
  intro f c Q hf hQ hfi hfQ hg
  obtain ⟨v, hv, hvc, hvf, hpt⟩ := hcut hf
  set w : E₄ → ℝ := fun x => ‖f x‖ ^ 2 + ∑ i, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2 with hw
  set G : E₄ → ℝ≥0∞ := fun y =>
    ‖∑ j, γ j (fderiv ℝ v y (EuclideanSpace.single j 1))‖ₑ ^ 2 with hG
  have hw0 (x) : 0 ≤ w x := by positivity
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
  have hGS (S : Set E₄) : ∫⁻ x in S, G x ≤ ENNReal.ofReal (4 * M * ∫ x in ball c R ∩ S, w x) := by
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
