/-
Sums over the geodesics near a point of the upper half-plane.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.Killing
import Canon.Lemmas.Teichmuller.Moebius
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Sums of the weights of geodesics

For a generator `A` of the translations along a geodesic, `axisWeight A z` is `1 / cosh² d` for the
distance `d` of `z` from the geodesic.  If there is a bound for the number of geodesics of a family
that come near a point, the same for all points, then the sum of the weights of the family is
bounded on the upper half-plane: it is compared with the integral of `1 / cosh² d(z, w)` over `w`,
which is finite and does not depend on `z`.

## Main statements

* `FurtherNotions.WeilPetersson.exists_lintegral_nearness`: the integral.
* `FurtherNotions.WeilPetersson.axisWeight_le`: how the weight changes with the point.
* `FurtherNotions.WeilPetersson.exists_sum_axisWeight_le`: the sums are bounded.
-/

open UpperHalfPlane Matrix MeasureTheory
open scoped MatrixGroups ENNReal

noncomputable section

namespace FurtherNotions.WeilPetersson

/-- The square of `1 / cosh d`, where `d` is the distance of two points. -/
def nearness (z w : ℍ) : ℝ :=
  1 / Real.cosh (dist z w) ^ 2

/-- The nearness in coordinates. -/
theorem nearness_eq (z w : ℍ) :
    nearness z w = (2 * z.im * w.im / (dist (z : ℂ) w ^ 2 + 2 * z.im * w.im)) ^ 2 := by
  have hz := z.im_pos
  have hw := w.im_pos
  rw [nearness, cosh_dist]
  field_simp
  ring

/-- The nearness is invariant. -/
theorem nearness_smul (g : SL(2, ℝ)) (z w : ℍ) : nearness (g • z) (g • w) = nearness z w := by
  rw [nearness, nearness, dist_smul]

/-- The nearness is measurable. -/
@[fun_prop]
theorem measurable_nearness (z : ℍ) : Measurable (nearness z) := by
  unfold nearness
  fun_prop

/-- The integral of the nearness to a point is finite and does not depend on the point. -/
theorem exists_lintegral_nearness :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z, ∫⁻ w, ENNReal.ofReal (nearness z w) = C := by
  refine ⟨∫⁻ w, ENNReal.ofReal (nearness I w), ?_, fun z => ?_⟩
  · set F : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (4 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2)) with hF
    have hfin : ∫⁻ x : ℂ, F x < ⊤ := by
      have h := (integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4)
        (by rw [Complex.finrank_real_complex]; norm_num)).const_mul 4
      exact h.lintegral_lt_top
    refine ne_top_of_le_ne_top hfin.ne ?_
    have hm : Measurable fun w : ℍ => ENNReal.ofReal (nearness I w) :=
      (measurable_nearness I).ennreal_ofReal
    rw [volume_def, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
    calc _ = ∫⁻ w : ℍ, F w ∂(volume.comap UpperHalfPlane.coe) := by
          refine lintegral_congr fun w => ?_
          have hw := w.im_pos
          simp only [Pi.mul_apply, hF]
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have e : dist (I : ℂ) w ^ 2 + 2 * I.im * w.im = 1 + ‖(w : ℂ)‖ ^ 2 := by
            rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
              Complex.normSq_apply, Complex.normSq_apply]
            simp
            ring
          rw [nearness_eq, e, show (-(4 : ℝ) / 2) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
          have : 0 < 1 + ‖(w : ℂ)‖ ^ 2 := by positivity
          simp
          field_simp
          ring
      _ ≤ ∫⁻ x : ℂ, F x := by
          rw [← measurableEmbedding_coe.lintegral_map, measurableEmbedding_coe.map_comap]
          exact setLIntegral_le_lintegral _ _
  · obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℝ), g • I = z := MulAction.exists_smul_eq _ _ _
    have h := (measurePreserving_smul (g : GL (Fin 2) ℝ) (volume : Measure ℍ)).lintegral_comp
      (measurable_nearness (g • I)).ennreal_ofReal
    rw [← h]
    exact lintegral_congr fun w => congrArg _ (nearness_smul g I w)

/-- The hyperbolic cosine grows at most like the exponential function. -/
theorem cosh_le_exp_mul_cosh {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ b + c) :
    Real.cosh a ≤ Real.exp c * Real.cosh b := by
  have h1 : Real.cosh a ≤ Real.cosh (b + c) :=
    Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg ha, abs_of_nonneg (add_nonneg hb hc)])
  rw [Real.cosh_add] at h1
  rw [← Real.cosh_add_sinh c]
  linarith [mul_le_mul_of_nonneg_right (Real.sinh_lt_cosh b).le (Real.sinh_nonneg_iff.2 hc)]

/-- Moving a point by `r` changes the nearness at most by the factor `exp (2 r)`. -/
theorem nearness_le (z w w' : ℍ) :
    nearness z w ≤ Real.exp (2 * dist w w') * nearness z w' := by
  have h1 : Real.cosh (dist z w') ≤ Real.exp (dist w w') * Real.cosh (dist z w) :=
    cosh_le_exp_mul_cosh dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _)
  have c1 := Real.cosh_pos (dist z w')
  have c2 := Real.cosh_pos (dist z w)
  rw [nearness, nearness, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc Real.cosh (dist z w') ^ 2 ≤ (Real.exp (dist w w') * Real.cosh (dist z w)) ^ 2 :=
        pow_le_pow_left₀ c1.le h1 2
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rfl

/-- The field of the dilations. -/
theorem killing_dilation (z : ℂ) : killing dilation z = z := by
  simp [killing, dilation]
  norm_num

/-- The weight of a point for an axis is its nearness to a point of the axis. -/
theorem exists_foot {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1)
    (z : ℍ) : ∃ w, axisWeight A w = 1 ∧ axisWeight A z = nearness z w := by
  obtain ⟨m, rfl⟩ := exists_conj_eq hA hA2
  have key : ∀ z : ℍ, ∃ w, axisWeight dilation w = 1 ∧ axisWeight dilation z = nearness z w := by
    intro z
    have hz := norm_pos_iff.2 z.ne_zero
    have hy := z.im_pos
    obtain ⟨w, hw⟩ : ∃ w : ℍ, (w : ℂ) = ‖(z : ℂ)‖ * Complex.I :=
      ⟨⟨‖(z : ℂ)‖ * Complex.I, by simpa using hz⟩, rfl⟩
    have hwi : w.im = ‖(z : ℂ)‖ := by rw [← coe_im, hw]; simp
    refine ⟨w, ?_, ?_⟩
    · rw [axisWeight, killing_dilation, hwi, hw]
      simp [hz.ne']
    · have e : dist (z : ℂ) w ^ 2 + 2 * z.im * ‖(z : ℂ)‖ = 2 * ‖(z : ℂ)‖ ^ 2 := by
        have h2 : ‖(z : ℂ)‖ ^ 2 = z.re * z.re + z.im * z.im := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp
        rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw]
        simp
        linear_combination -h2
      rw [axisWeight, killing_dilation, nearness_eq, hwi, e]
      field_simp
  obtain ⟨w, h1, h2⟩ := key (m⁻¹ • z)
  refine ⟨m • w, by rw [axisWeight_conj, h1], ?_⟩
  rw [← smul_inv_smul m z, axisWeight_conj, h2, nearness_smul]

/-- The weight changes at most by the factor `exp (2 r)` when the point moves by `r`. -/
theorem axisWeight_le {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A 0 0 + A 1 1 = 0)
    (hA2 : 4 * A.det = -1) (w w' : ℍ) :
    axisWeight A w ≤ Real.exp (2 * dist w w') * axisWeight A w' := by
  obtain ⟨m, rfl⟩ := exists_conj_eq hA hA2
  rw [← smul_inv_smul m w, ← smul_inv_smul m w', axisWeight_conj, axisWeight_conj, dist_smul]
  generalize m⁻¹ • w = z
  generalize m⁻¹ • w' = z'
  let J : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩
  have key : ∀ z : ℍ, axisWeight dilation z = z.im * (J • z).im := fun z => by
    rw [axisWeight, killing_dilation, Teichmuller.sl2_smul_im, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp [J]
    ring
  have h2 : Real.exp (2 * dist z z') = Real.exp (dist z z') * Real.exp (dist (J • z) (J • z')) := by
    rw [dist_smul, ← Real.exp_add, two_mul]
  rw [key, key, h2]
  calc z.im * (J • z).im ≤ (z'.im * Real.exp (dist z z')) *
        ((J • z').im * Real.exp (dist (J • z) (J • z'))) :=
        mul_le_mul (im_le_im_mul_exp_dist _ _) (im_le_im_mul_exp_dist _ _) (J • z).im_pos.le
          (mul_nonneg z'.im_pos.le (Real.exp_pos _).le)
    _ = _ := by ring

/-- Balls of the same radius have the same area. -/
theorem volume_ball_eq (z : ℍ) (r : ℝ) :
    volume (Metric.ball z r) = volume (Metric.ball I r) := by
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℝ), g • I = z := MulAction.exists_smul_eq _ _ _
  have h := (measurePreserving_smul (g : GL (Fin 2) ℝ) (volume : Measure ℍ)).measure_preimage
    (s := Metric.ball (g • I) r) measurableSet_ball.nullMeasurableSet
  rw [← h]
  congr 1
  ext w
  have : ((g : GL (Fin 2) ℝ) • w) = g • w := rfl
  simp [this, dist_smul]

/-- Open sets have a positive area. -/
instance : (volume : Measure ℍ).IsOpenPosMeasure := by
  have : (volume.comap UpperHalfPlane.coe).IsOpenPosMeasure := .comap volume isOpenEmbedding_coe
  have h0 : ∀ z : ℍ, NNReal.mk z.im z.im_pos.le ≠ 0 := fun z => NNReal.ne_iff.mp z.im_ne_zero
  have hc : Continuous fun z : ℍ => NNReal.mk z.im z.im_pos.le := continuous_im.subtype_mk _
  refine (withDensity_absolutelyContinuous' ?_ (.of_forall fun z => ?_)).isOpenPosMeasure
  · exact ((continuous_const.div₀ hc h0).pow 2).measurable.coe_nnreal_ennreal.aemeasurable
  · exact ENNReal.coe_ne_zero.2 (pow_ne_zero 2 (one_div_ne_zero (h0 z)))

/-- If boundedly many of the axes come near a point, then the sums of their weights are bounded. -/
theorem exists_sum_axisWeight_le {P : Type*} {A : P → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ k, A k 0 0 + A k 1 1 = 0) (hA2 : ∀ k, 4 * (A k).det = -1) {M : ℕ}
    (hM : ∀ (w : ℍ) (F : Finset P), (∀ k ∈ F, Real.exp (-2) ≤ axisWeight (A k) w) → F.card ≤ M) :
    ∃ C : ℝ, ∀ (z : ℍ) (F : Finset P), ∑ k ∈ F, axisWeight (A k) z ≤ C := by
  classical
  obtain ⟨C, hC, hint⟩ := exists_lintegral_nearness
  set b := volume (Metric.ball I 1)
  have hb : b ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hb' : b ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨(ENNReal.ofReal (Real.exp 2) * (M * C) / b).toReal, fun z F => ?_⟩
  have hn : ∀ k, 0 ≤ axisWeight (A k) z := fun k => by unfold axisWeight; positivity
  rw [← ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top (by finiteness) hb),
    ENNReal.ofReal_sum_of_nonneg fun k _ => hn k, ENNReal.le_div_iff_mul_le (.inl hb) (.inl hb'),
    Finset.sum_mul]
  choose w hw1 hw using fun k => exists_foot (hA k) (hA2 k) z
  calc ∑ k ∈ F, ENNReal.ofReal (axisWeight (A k) z) * b
      ≤ ∑ k ∈ F, ∫⁻ x, (Metric.ball (w k) 1).indicator
          (fun x => ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (nearness z x)) x := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [show b = volume (Metric.ball (w k) 1) from (volume_ball_eq _ _).symm,
          lintegral_indicator measurableSet_ball, ← setLIntegral_const]
        refine setLIntegral_mono (by fun_prop) fun x hx => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hw]
        refine ENNReal.ofReal_le_ofReal ((nearness_le z (w k) x).trans ?_)
        rw [Metric.mem_ball, dist_comm] at hx
        gcongr
        · unfold nearness; positivity
        · linarith
    _ = ∫⁻ x, ∑ k ∈ F, (Metric.ball (w k) 1).indicator
          (fun x => ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (nearness z x)) x := by
        refine (lintegral_finsetSum _ fun k _ => ?_).symm
        exact Measurable.indicator (by fun_prop) measurableSet_ball
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp 2) * (M * ENNReal.ofReal (nearness z x)) := by
        refine lintegral_mono fun x => ?_
        simp only [Set.indicator_apply]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_left_comm]
        gcongr
        refine hM x _ fun k hk => ?_
        have hk := (Finset.mem_filter.1 hk).2
        rw [Metric.mem_ball, dist_comm] at hk
        have h := axisWeight_le (hA k) (hA2 k) (w k) x
        rw [hw1] at h
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
        refine h.trans ?_
        gcongr
        · unfold axisWeight; positivity
        · linarith
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), hint]

end FurtherNotions.WeilPetersson
