/-
A linearised operator over one point that one parameter makes bijective.
-/
import Canon.Lemmas.InstantonFloer.PointHalfLine

/-!
# The half-line over one point with one parameter

On the times `t > 0` the equation `f′ - (2 - t⁻¹) f + p exp (-t) = g` has, for every decaying `g`,
exactly one pair of a number `p` and a decaying `f`: the homogeneous equation has no decaying
solution and its cokernel, of dimension one, is met by `exp (-t)`.

So over the point `1` at the times `t > 0`, with the perturbation term `t⁻¹` on the component
`e₁ ⊗ i`, the operator of the zero connection is not onto and its range is completed by the one
vector `exp (-t) e₁ ⊗ i`.
-/

open scoped Quaternion ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

namespace SingularInstanton

namespace PointFamily

/-- `t ≤ (2 / d) exp (d t / 2)`. -/
theorem le_exp_half {d : ℝ} (hd : 0 < d) (t : ℝ) : t ≤ 2 / d * Real.exp (d / 2 * t) := by
  have h := Real.add_one_le_exp (d / 2 * t)
  calc t = 2 / d * (d / 2 * t) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The weight `t exp (-3 t)` has the primitive `-(t / 3 + 1 / 9) exp (-3 t)`. -/
theorem hasDerivAt_weightPrimitive (t : ℝ) :
    HasDerivAt (fun s : ℝ => -((s / 3 + 1 / 9) * Real.exp (-3 * s))) (t * Real.exp (-3 * t)) t := by
  have h := (((hasDerivAt_id t).div_const 3).add_const (1 / 9 : ℝ)).mul
    (((hasDerivAt_id t).const_mul (-3 : ℝ)).exp)
  refine h.neg.congr_deriv ?_
  simp only [id]
  ring

/-- The primitive tends to zero at infinity. -/
theorem tendsto_weightPrimitive :
    Tendsto (fun s : ℝ => -((s / 3 + 1 / 9) * Real.exp (-3 * s))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun s => 3 * Real.exp (-2 * s)) ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    have hs' : (0 : ℝ) < s := hs
    have h1 := le_exp_half (d := 2) two_pos s
    have he : Real.exp (-3 * s) * Real.exp (2 / 2 * s) = Real.exp (-2 * s) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-3 * s) ≤ Real.exp (-2 * s) := Real.exp_le_exp.2 (by linarith)
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [Real.exp_pos (-3 * s), mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-3 * s)).le]
  · simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).const_mul (3 : ℝ)

variable {C δ p : ℝ}

/-- The bound of a weighted decaying function. -/
theorem abs_weighted_le {g : ℝ → ℝ} (hδ : 0 < δ)
    (hb : ∀ s ∈ Ioi (0 : ℝ), |g s| ≤ C * Real.exp (-δ * s)) :
    ∀ s ∈ Ioi (0 : ℝ), |s * Real.exp (-2 * s) * g s| ≤
      2 / δ * |C| * Real.exp (-(2 + δ / 2) * s) := by
  intro s hs
  have hs' : (0 : ℝ) < s := hs
  rw [abs_mul, abs_mul, abs_of_pos hs', Real.abs_exp]
  calc s * Real.exp (-2 * s) * |g s|
      ≤ (2 / δ * Real.exp (δ / 2 * s)) * Real.exp (-2 * s) * (|C| * Real.exp (-δ * s)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_exp_half hδ s) (Real.exp_pos _).le)
          ((hb s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le))
          (abs_nonneg _) (by positivity)
    _ = 2 / δ * |C| * (Real.exp (δ / 2 * s) * Real.exp (-2 * s) * Real.exp (-δ * s)) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-- A weighted decaying function is integrable over the positive times. -/
theorem integrableOn_weighted {g : ℝ → ℝ} (hδ : 0 < δ) (hg : ContinuousOn g (Ioi 0))
    (hb : ∀ s ∈ Ioi (0 : ℝ), |g s| ≤ C * Real.exp (-δ * s)) :
    IntegrableOn (fun s => s * Real.exp (-2 * s) * g s) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (a := -(2 + δ / 2)) (by linarith) 0).const_mul
    (2 / δ * |C|)).mono' ?_
    (ae_restrict_of_forall_mem measurableSet_Ioi (abs_weighted_le hδ hb))
  exact (((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    ).continuousOn).mul hg).aestronglyMeasurable measurableSet_Ioi

/-- **Solutions.**  For a decaying right-hand side there are a number `p` and a decaying solution
of `f′ - (2 - t⁻¹) f + p exp (-t) = g` on the positive times. -/
theorem exists_solution {g : ℝ → ℝ} (hδ : 0 < δ) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (hb : ∀ s ∈ Ioi (0 : ℝ), |g s| ≤ C * Real.exp (-δ * s)) :
    ∃ (p : ℝ) (f : ℝ → ℝ) (C' δ' : ℝ), 0 < δ' ∧ ContDiffOn ℝ ∞ f (Ioi 0) ∧
      (∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt f ((2 - t⁻¹) * f t + (g t - p * Real.exp (-t))) t) ∧
      ∀ t ∈ Ioi (0 : ℝ), |f t| ≤ C' * Real.exp (-δ' * t) := by
  set p := 9 * ∫ s in Ioi (0 : ℝ), s * Real.exp (-2 * s) * g s with hp
  set d := min δ 1 with hd'
  have hd : 0 < d := lt_min hδ one_pos
  set g' : ℝ → ℝ := fun s => g s - p * Real.exp (-s) with hg'
  have hg's : ContDiffOn ℝ ∞ g' (Ioi 0) :=
    hg.sub (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
  set K := |C| + |p| with hK
  have hb' : ∀ s ∈ Ioi (0 : ℝ), |g' s| ≤ K * Real.exp (-d * s) := by
    intro s hs
    have hs' : (0 : ℝ) < s := hs
    have e1 : Real.exp (-δ * s) ≤ Real.exp (-d * s) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left δ 1])
    have e2 : Real.exp (-s) ≤ Real.exp (-d * s) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_right δ 1])
    calc |g' s| ≤ |g s| + |p * Real.exp (-s)| := abs_sub _ _
      _ ≤ |C| * Real.exp (-d * s) + |p| * Real.exp (-d * s) := by
          refine add_le_add ((hb s hs).trans ?_) ?_
          · exact mul_le_mul (le_abs_self C) e1 (Real.exp_pos _).le (abs_nonneg _)
          · rw [abs_mul, Real.abs_exp]
            exact mul_le_mul_of_nonneg_left e2 (abs_nonneg p)
      _ = _ := by ring
  set h : ℝ → ℝ := fun s => s * Real.exp (-2 * s) * g' s with hh
  have hint : IntegrableOn h (Ioi 0) := integrableOn_weighted hd hg's.continuousOn hb'
  have hwint : IntegrableOn (fun s : ℝ => s * Real.exp (-3 * s)) (Ioi 0) := by
    refine (integrableOn_weighted (g := fun s => Real.exp (-s)) (C := 1) one_pos
      (Real.continuous_exp.comp continuous_neg).continuousOn (fun s _ => by simp)).congr_fun ?_
      measurableSet_Ioi
    intro s _
    show s * Real.exp (-2 * s) * Real.exp (-s) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hw : ∫ s in Ioi (0 : ℝ), s * Real.exp (-3 * s) = 1 / 9 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hasDerivAt_weightPrimitive t) hwint
      tendsto_weightPrimitive]
    simp
  have htot : ∫ s in Ioi (0 : ℝ), h s = 0 := by
    have e : ∀ s : ℝ, h s = s * Real.exp (-2 * s) * g s - p * (s * Real.exp (-3 * s)) := fun s => by
      simp only [hh, hg']
      rw [show (-3 : ℝ) * s = -2 * s + -s by ring, Real.exp_add]
      ring
    simp only [e]
    rw [integral_sub (integrableOn_weighted hδ hg.continuousOn hb) (hwint.const_mul p),
      integral_const_mul, hw, hp]
    ring
  have hhs : ContDiffOn ℝ ∞ h (Ioi 0) :=
    ((contDiff_id.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffOn).mul
      hg's
  set G : ℝ → ℝ := fun t => (∫ s in (1 : ℝ)..t, h s) - ∫ s in Ioi (1 : ℝ), h s with hG
  have hGd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G (h t) t := fun t ht =>
    ((intervalIntegral.integral_hasDerivAt_right
      ((hhs.continuousOn.mono (ordConnected_Ioi.uIcc_subset (mem_Ioi.2 one_pos) ht)).intervalIntegrable)
      (hhs.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hhs.continuousOn.continuousAt (isOpen_Ioi.mem_nhds ht))).sub_const _)
  have hGtail : ∀ t, 0 < t → G t = -∫ s in Ioi t, h s := fun t ht => by
    simp only [hG]
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hint.mono_set (Ioi_subset_Ioi zero_le_one))
      (hint.mono_set (Ioi_subset_Ioi ht.le))]
    ring
  have hGhead : ∀ t, 0 < t → G t = ∫ s in Ioc 0 t, h s := fun t ht => by
    have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ht.le))
    rw [Ioc_union_Ioi_eq_Ioi ht.le, htot] at hsplit
    rw [hGtail t ht]
    linarith
  have hcd : ContDiffOn ℝ ∞ (fun t : ℝ => Real.exp (2 * t) * t⁻¹) (Ioi 0) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.mul
      ((contDiffOn_inv ℝ).mono fun t (ht : 0 < t) => ht.ne')
  refine ⟨p, fun t => Real.exp (2 * t) * t⁻¹ * G t, K * (Real.exp 3 + 2 / d), d / 2, half_pos hd,
    hcd.mul ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun t ht => (hGd t ht).differentiableAt.differentiableWithinAt,
      hhs.congr fun t ht => (hGd t ht).deriv⟩
  · have ht' : t ≠ 0 := (mem_Ioi.1 ht).ne'
    have h1 := ((((hasDerivAt_id t).const_mul (2 : ℝ)).exp).mul (hasDerivAt_inv ht')).mul (hGd t ht)
    refine h1.congr_deriv ?_
    have he : Real.exp (2 * t) * t⁻¹ * h t = g' t := by
      simp only [hh]
      rw [show Real.exp (2 * t) * t⁻¹ * (t * Real.exp (-2 * t) * g' t) =
        (Real.exp (2 * t) * Real.exp (-2 * t)) * (t⁻¹ * t) * g' t by ring, ← Real.exp_add,
        inv_mul_cancel₀ ht', show 2 * t + -2 * t = 0 by ring, Real.exp_zero, one_mul, one_mul]
    simp only [id, Pi.mul_apply, he, hg']
    field_simp
    ring
  · have ht' : (0 : ℝ) < t := ht
    rw [abs_mul, abs_mul, Real.abs_exp, abs_inv, abs_of_pos ht']
    have hK0 : 0 ≤ K := by positivity
    rcases le_total t 1 with h1 | h1
    · have hbd : |G t| ≤ K * t * t := by
        rw [hGhead t ht', ← Real.norm_eq_abs]
        refine (norm_setIntegral_le_of_norm_le_const (C := K * t) measure_Ioc_lt_top fun s hs => ?_).trans_eq ?_
        · have hs0 : (0 : ℝ) < s := hs.1
          simp only [hh, Real.norm_eq_abs, abs_mul, abs_of_pos hs0, Real.abs_exp]
          have e1 : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have e2 : |g' s| ≤ K := (hb' s hs0).trans
            (mul_le_of_le_one_right hK0 (Real.exp_le_one_iff.2 (by nlinarith)))
          calc s * Real.exp (-2 * s) * |g' s| ≤ t * 1 * K :=
                mul_le_mul (mul_le_mul hs.2 e1 (Real.exp_pos _).le ht'.le) e2 (abs_nonneg _)
                  (by positivity)
            _ = K * t := by ring
        · simp [ht'.le]
      calc Real.exp (2 * t) * t⁻¹ * |G t| ≤ Real.exp (2 * t) * t⁻¹ * (K * t * t) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = K * t * Real.exp (2 * t) := by field_simp
        _ ≤ K * 1 * Real.exp (2 * t) := by gcongr
        _ ≤ K * (Real.exp 3 * Real.exp (-(d / 2) * t)) := by
            rw [mul_one, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
              (by nlinarith [min_le_right δ 1])) hK0
        _ ≤ _ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (by positivity)) hK0) (Real.exp_pos _).le
    · have hbd : |G t| ≤ 2 / d * K * Real.exp (-(2 + d / 2) * t) := by
        rw [hGtail t ht', abs_neg, ← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le
          ((integrableOn_exp_mul_Ioi (a := -(2 + d / 2)) (by linarith) t).const_mul (2 / d * K))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)).trans ?_
        · exact (abs_weighted_le hd hb' s (ht'.trans hs)).trans_eq (by rw [abs_of_nonneg hK0])
        · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [neg_div_neg_eq]
          exact div_le_self (Real.exp_pos _).le (by linarith)
      have hti : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      calc Real.exp (2 * t) * t⁻¹ * |G t|
          ≤ Real.exp (2 * t) * 1 * (2 / d * K * Real.exp (-(2 + d / 2) * t)) := by gcongr
        _ = K * (2 / d) * (Real.exp (2 * t) * Real.exp (-(2 + d / 2) * t)) := by ring
        _ = K * (2 / d) * Real.exp (-(d / 2) * t) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (Real.exp_pos _).le) hK0) (Real.exp_pos _).le

/-- **Uniqueness.**  A decaying solution of `f′ - (2 - t⁻¹) f + p exp (-t) = 0` on the positive
times is zero, and so is `p`. -/
theorem eq_zero_of_solution {f : ℝ → ℝ} (hδ : 0 < δ)
    (hf : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f ((2 - t⁻¹) * f t - p * Real.exp (-t)) t)
    (hb : ∀ t ∈ Ioi (0 : ℝ), |f t| ≤ C * Real.exp (-δ * t)) :
    p = 0 ∧ ∀ t ∈ Ioi (0 : ℝ), f t = 0 := by
  set H : ℝ → ℝ := fun t =>
    t * Real.exp (-2 * t) * f t + p * -((t / 3 + 1 / 9) * Real.exp (-3 * t)) with hH
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt H 0 t := fun t ht => by
    have ht' : t ≠ 0 := (mem_Ioi.1 ht).ne'
    refine ((((hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp)).mul
      (hf t ht)).add ((hasDerivAt_weightPrimitive t).const_mul p)).congr_deriv ?_
    simp only [id, Pi.mul_apply]
    rw [show (-3 : ℝ) * t = -2 * t + -t by ring, Real.exp_add]
    field_simp
    ring
  have hbd : ∀ t ∈ Ioi (0 : ℝ), |t * Real.exp (-2 * t) * f t| ≤
      2 / δ * |C| * Real.exp (-(2 + δ / 2) * t) ∧ |t * Real.exp (-2 * t) * f t| ≤ |C| * t := by
    intro t ht
    refine ⟨abs_weighted_le hδ hb t ht, ?_⟩
    have ht' : (0 : ℝ) < t := ht
    rw [abs_mul, abs_mul, abs_of_pos ht', Real.abs_exp, mul_comm |C| t, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht'.le
    calc Real.exp (-2 * t) * |f t| ≤ 1 * (|C| * 1) :=
          mul_le_mul (Real.exp_le_one_iff.2 (by linarith)) ((hb t ht).trans
            (mul_le_mul (le_abs_self C) (Real.exp_le_one_iff.2 (by nlinarith))
              (Real.exp_pos _).le (abs_nonneg _))) (abs_nonneg _) zero_le_one
      _ = |C| := by ring
  have htop : Tendsto H atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => t * Real.exp (-2 * t) * f t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t => 2 / δ * |C| * Real.exp (-(2 + δ / 2) * t)) ?_ ?_
      · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht using (hbd t ht).1
      · simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by linarith : -(2 + δ / 2) < 0))).const_mul
            (2 / δ * |C|)
    simpa [hH] using h1.add (tendsto_weightPrimitive.const_mul p)
  have hconst : ∀ t ∈ Ioi (0 : ℝ), ∀ s ∈ Ioi (0 : ℝ), H t = H s := fun t ht s hs =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd r hr).deriv) ht hs
  have hzero : ∀ t ∈ Ioi (0 : ℝ), H t = 0 := fun t ht => tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_of_mem (Ioi_mem_atTop (0 : ℝ)) fun s hs =>
      hconst t ht s hs)) htop
  have hbot : Tendsto H (𝓝[>] 0) (𝓝 (p * -(1 / 9))) := by
    have h1 : Tendsto (fun t => t * Real.exp (-2 * t) * f t) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t => |C| * t) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht using (hbd t ht).2
      · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul |C|).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => p * -((t / 3 + 1 / 9) * Real.exp (-3 * t))) (𝓝[>] 0)
        (𝓝 (p * -(1 / 9))) := by
      refine (Continuous.tendsto' (by fun_prop) 0 _ ?_).mono_left nhdsWithin_le_nhds
      simp
    simpa [hH] using h1.add h2
  have hp : p = 0 := by
    have := tendsto_nhds_unique hbot (tendsto_const_nhds.congr'
      (eventually_of_mem self_mem_nhdsWithin fun t ht => (hzero t ht).symm))
    linarith
  refine ⟨hp, fun t ht => ?_⟩
  have h := hzero t ht
  simp only [hH, hp, zero_mul, add_zero] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (mul_ne_zero (mem_Ioi.1 ht).ne' (Real.exp_pos _).ne')
  · exact h

/-- The positive times over the point `1`. -/
abbrev line : ℝ → Set ℍ[ℝ] := fun t => {x | x = 1 ∧ t ∈ Ioi (0 : ℝ)}

/-- The perturbation term `t⁻¹` on the component `e₁ ⊗ i`. -/
def potential : ℝ → Form → Form := fun t B k x =>
  if k = 0 then (t⁻¹ * (B 0 x).imI) • imUnit 0 else 0

/-- The vector `exp (-t) e₁ ⊗ i` over the positive times. -/
def field : PairPath := fun t =>
  restrict (line t) (0, fun k _ => if k = 0 then Real.exp (-t) • imUnit 0 else 0)

/-- The `i`-coordinate, as a continuous linear form. -/
def coordI : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => q.imI, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The coordinate is bounded by the norm. -/
theorem abs_imI_le (q : ℍ[ℝ]) : |q.imI| ≤ ‖q‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg q)
  rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  nlinarith [sq_nonneg q.re, sq_nonneg q.imJ, sq_nonneg q.imK]

/-- The coordinate of `i` is one. -/
theorem imI_imUnit_zero : (imUnit 0).imI = 1 := rfl

/-- A decaying right-hand side over the line is given by smooth imaginary components with bounds. -/
theorem mem_targets {w : PairPath} (hoff : ∀ t x, x ∉ line t → (w t).1 x = 0 ∧ ∀ a, (w t).2 a x = 0)
    (hre : ∀ t ∈ Ioi (0 : ℝ), ((w t).1 1).re = 0 ∧ ∀ a, ((w t).2 a 1).re = 0)
    (h1 : ContDiffOn ℝ ∞ (fun t => (w t).1 1) (Ioi 0))
    (h2 : ∀ a, ContDiffOn ℝ ∞ (fun t => (w t).2 a 1) (Ioi 0)) (hδ : 0 < δ)
    (hb : ∀ t ∈ Ioi (0 : ℝ), ‖(w t).1 1‖ ≤ C * Real.exp (-δ * t) ∧
      ∀ a, ‖(w t).2 a 1‖ ≤ C * Real.exp (-δ * t)) :
    w ∈ cobordismTargets line fun _ _ => 1 := by
  refine ⟨⟨?_, fun a => ?_, fun t x => ?_⟩, δ, hδ, 7 * C, fun t x hx => ?_⟩
  · exact (h1.comp contDiff_fst.contDiffOn fun p hp => hp.2).congr fun p hp =>
      congrArg (w p.1).1 hp.1
  · exact ((h2 a).comp contDiff_fst.contDiffOn fun p hp => hp.2).congr fun p hp =>
      congrArg ((w p.1).2 a) hp.1
  · by_cases hx : x ∈ line t
    · obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ Ioi (0 : ℝ) := hx
      exact ⟨(hre t ht).1, fun h => absurd ⟨rfl, ht⟩ h,
        fun a => ⟨(hre t ht).2 a, fun h => absurd ⟨rfl, ht⟩ h⟩⟩
    · obtain ⟨e1, e2⟩ := hoff t x hx
      exact ⟨by rw [e1]; rfl, fun _ => e1, fun a => ⟨by rw [e2 a]; rfl, fun _ => e2 a⟩⟩
  · obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ Ioi (0 : ℝ) := hx
    rw [abs_of_pos (mem_Ioi.1 ht)]
    obtain ⟨e1, e2⟩ := hb t ht
    have h : selfDualNorm (fun _ _ => 1) w t 1 =
        Real.sqrt (‖(w t).1 1‖ ^ 2 + 2 * ∑ k : Fin 3, ‖(w t).2 k 1‖ ^ 2) := by
      simp [selfDualNorm, Matrix.one_apply, Finset.sum_ite_eq, Fin.succ_inj]
    rw [h, Real.sqrt_le_iff]
    have e0 : 0 ≤ C * Real.exp (-δ * t) := (norm_nonneg _).trans e1
    refine ⟨by linarith, ?_⟩
    simp only [Fin.sum_univ_three]
    nlinarith [norm_nonneg ((w t).1 1), norm_nonneg ((w t).2 0 1), norm_nonneg ((w t).2 1 1),
      norm_nonneg ((w t).2 2 1), e2 0, e2 1, e2 2]

/-- The vector is a right-hand side. -/
theorem field_mem : field ∈ cobordismTargets line fun _ _ => 1 := by
  refine mem_targets (fun t x hx => ⟨Set.indicator_of_notMem hx _, fun a =>
    Set.indicator_of_notMem hx _⟩) (fun t ht => ?_) ?_ (fun a => ?_) (C := 1) (δ := 1) one_pos
    fun t ht => ?_
  · have hm : (1 : ℍ[ℝ]) ∈ line t := ⟨rfl, ht⟩
    refine ⟨by simp [field, restrict], fun a => ?_⟩
    simp only [field, restrict, Set.indicator_of_mem hm]
    split_ifs
    · exact (Quaternion.re_smul _ _).trans (mul_zero _)
    · rfl
  · exact (contDiffOn_const (c := (0 : ℍ[ℝ]))).congr fun t _ => by simp [field, restrict]
  · refine ContDiffOn.congr (f := fun t : ℝ => if a = 0 then Real.exp (-t) • imUnit 0 else 0) ?_
      fun t ht => Set.indicator_of_mem (show (1 : ℍ[ℝ]) ∈ line t from ⟨rfl, ht⟩) _
    split_ifs
    · exact ((Real.contDiff_exp.comp contDiff_neg).smul contDiff_const).contDiffOn
    · exact contDiffOn_const
  · have hm : (1 : ℍ[ℝ]) ∈ line t := ⟨rfl, ht⟩
    refine ⟨by simp [field, restrict, (Real.exp_pos _).le], fun a => ?_⟩
    simp only [field, restrict, Set.indicator_of_mem hm]
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, norm_imUnit, mul_one, one_mul, neg_one_mul]
    · simp [(Real.exp_pos _).le]

/-- The components of the operator with the potential on a section supported over the point. -/
theorem operator_apply {u : PairPath}
    (hu : ∀ t x, x ≠ 1 → (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    (cobordismOperator line (fun _ _ => 1) potential 0 u t).1 1 =
        deriv (fun s => (u s).1 1) t ∧
      ∀ k, (cobordismOperator line (fun _ _ => 1) potential 0 u t).2 k 1 =
        deriv (fun s => (u s).2 k 1) t - (2 : ℝ) • (u t).2 k 1 +
          if k = 0 then (t⁻¹ * coordI ((u t).2 0 1)) • imUnit 0 else 0 := by
  have hm : (1 : ℍ[ℝ]) ∈ line t := ⟨rfl, ht⟩
  refine ⟨?_, fun k => ?_⟩
  · show (cobordismOperator line (fun _ _ => 1) 0 0 u t).1 1 = _
    exact PointHalfLine.cobordismOperator_point_fst hu hm
  · rw [← PointCylinder.cobordismOperator_point_snd (W := line) hu hm k]
    have hd : deriv (fun s : ℝ => potential t (((0 : PairPath) t).2 + s • (u t).2) k 1) 0 =
        if k = 0 then (t⁻¹ * coordI ((u t).2 0 1)) • imUnit 0 else 0 := by
      by_cases hk : k = 0
      · have h : (fun s : ℝ => potential t (((0 : PairPath) t).2 + s • (u t).2) k 1) =
            fun s => s • ((t⁻¹ * coordI ((u t).2 0 1)) • imUnit 0) := funext fun s => by
          simp only [potential, hk, if_true, Pi.zero_apply, Prod.snd_zero, zero_add, Pi.smul_apply]
          rw [show (s • (u t).2 0 (1 : ℍ[ℝ])).imI = s * coordI ((u t).2 0 1) from rfl, smul_smul]
          ring_nf
        rw [h, (hasDerivAt_id' (0 : ℝ)).smul_const _ |>.deriv, one_smul, if_pos hk]
      · simp [potential, hk]
    simp only [Pi.zero_apply] at hd
    simp only [cobordismOperator, restrict, Set.indicator_of_mem hm, hd, Pi.zero_apply,
      deriv_const, add_zero]

/-- **One parameter completes the operator.**  For every decaying right-hand side there is exactly
one pair of a decaying section `u` and a number `p` with `D u + p exp (-t) e₁ ⊗ i` equal to it. -/
theorem existsUnique_preimage {w : PairPath}
    (hw : w ∈ cobordismTargets line fun _ _ => 1) :
    ∃! z : PairPath × ℝ, z.1 ∈ cobordismSections line (fun _ _ => 1) potential 0 ∧
      cobordismOperator line (fun _ _ => 1) potential 0 z.1 + z.2 • field = w := by
  have hfield : ∀ t ∈ Ioi (0 : ℝ), (field t).1 1 = 0 ∧
      ∀ k, (field t).2 k 1 = if k = 0 then Real.exp (-t) • imUnit 0 else 0 := fun t ht =>
    ⟨by simp [field, restrict],
      fun k => Set.indicator_of_mem (show (1 : ℍ[ℝ]) ∈ line t from ⟨rfl, ht⟩) _⟩
  have hsupp : ∀ {z : PairPath}, IsSmoothSection line z →
      ∀ t x, x ≠ 1 → (z t).1 x = 0 ∧ ∀ a, (z t).2 a x = 0 := fun hz t x hx =>
    ⟨(hz.2.2 t x).2.1 fun h => hx h.1, fun a => ((hz.2.2 t x).2.2 a).2 fun h => hx h.1⟩
  have hda : ∀ {F : ℝ → ℍ[ℝ]}, ContDiffOn ℝ ∞ F (Ioi 0) → ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt F (deriv F t) t := fun hF t ht =>
    ((hF.differentiableOn (by norm_num) t ht).differentiableAt
      (isOpen_Ioi.mem_nhds ht)).hasDerivAt
  obtain ⟨u₀, ⟨hu₀, he₀⟩, -⟩ := PointHalfLine.existsUnique_preimage_halfLine hw
  obtain ⟨hu1, hu2⟩ := PointHalfLine.contDiffOn_component hu₀.1
  obtain ⟨hw1, hw2⟩ := PointHalfLine.contDiffOn_component hw.1
  obtain ⟨δw, hδw, Cw, hCw⟩ := hw.2
  obtain ⟨δu, hδu, Cu, hCu⟩ := hu₀.2.1
  have hub : ∀ t ∈ Ioi (0 : ℝ), ‖(u₀ t).1 1‖ ≤ Cu * Real.exp (-δu * t) ∧
      ∀ a, ‖(u₀ t).2 a 1‖ ≤ Cu * Real.exp (-δu * t) := fun t ht => by
    have h := hCu t 1 ⟨rfl, ht⟩
    rw [abs_of_pos (mem_Ioi.1 ht)] at h
    obtain ⟨e1, e2, -⟩ := PointHalfLine.formNorm_bounds u₀ t
    exact ⟨e1.trans h, fun a => (e2 a).trans h⟩
  have hwb : ∀ t ∈ Ioi (0 : ℝ), ‖(w t).1 1‖ ≤ Cw * Real.exp (-δw * t) ∧
      ∀ a, ‖(w t).2 a 1‖ ≤ Cw * Real.exp (-δw * t) := fun t ht => by
    have h := hCw t 1 ⟨rfl, ht⟩
    rw [abs_of_pos (mem_Ioi.1 ht)] at h
    obtain ⟨e1, e2⟩ := PointHalfLine.le_selfDualNorm w t
    exact ⟨e1.trans h, fun a => (e2 a).trans h⟩
  obtain ⟨p, f, Cf, δf, hδf, hf, hfd, hfb⟩ := exists_solution (g := fun s => coordI ((w s).2 0 1))
    hδw (coordI.contDiff.comp_contDiffOn (hw2 0))
    fun s hs => (abs_imI_le _).trans ((hwb s hs).2 0)
  classical
  let corr : ℝ → Fin 3 → ℍ[ℝ] := fun t k =>
    if k = 0 then (f t - coordI ((u₀ t).2 0 1)) • imUnit 0 else 0
  let u : PairPath := fun t =>
    ((u₀ t).1, fun k x => (u₀ t).2 k x + if x ∈ line t then corr t k else 0)
  have hu : ∀ t ∈ Ioi (0 : ℝ), ∀ k, (u t).2 k 1 = (u₀ t).2 k 1 + corr t k := fun t ht k => by
    simp [u, ht]
  have hoff : ∀ t x, x ∉ line t → (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0 := fun t x hx =>
    ⟨(hu₀.1.2.2 t x).2.1 hx, fun a => by simp [u, hx, ((hu₀.1.2.2 t x).2.2 a).2 hx]⟩
  have hus : ∀ t x, x ≠ 1 → (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0 := fun t x hx =>
    hoff t x fun h => hx h.1
  have hucd : ∀ k, ContDiffOn ℝ ∞ (fun t => (u t).2 k 1) (Ioi 0) := fun k => by
    refine ((hu2 k).add ?_).congr fun t ht => hu t ht k
    by_cases hk : k = 0
    · simp only [corr, hk, if_true]
      exact (hf.sub (coordI.contDiff.comp_contDiffOn (hu2 0))).smul contDiffOn_const
    · simp only [corr, hk, if_false]
      exact contDiffOn_const
  have hop : cobordismOperator line (fun _ _ => 1) potential 0 u + p • field = w := by
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
      by_cases hx : x ∈ line t
    · obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ Ioi (0 : ℝ) := hx
      show (cobordismOperator line (fun _ _ => 1) potential 0 u t).1 1 + p • (field t).1 1 = _
      rw [(operator_apply hus ht).1, (hfield t ht).1, smul_zero, add_zero, ← he₀,
        PointHalfLine.cobordismOperator_point_fst (hsupp hu₀.1) (show (1 : ℍ[ℝ]) ∈ line t from ⟨rfl, ht⟩)]
    · show (cobordismOperator line (fun _ _ => 1) potential 0 u t).1 x + p • (field t).1 x = _
      rw [show (cobordismOperator line (fun _ _ => 1) potential 0 u t).1 x = 0 from
          Set.indicator_of_notMem hx _, show (field t).1 x = 0 from Set.indicator_of_notMem hx _,
        smul_zero, add_zero, (hw.1.2.2 t x).2.1 hx]
    · obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ Ioi (0 : ℝ) := hx
      show (cobordismOperator line (fun _ _ => 1) potential 0 u t).2 k 1 + p • (field t).2 k 1 = _
      rw [(operator_apply hus ht).2 k, (hfield t ht).2 k, hu t ht 0]
      have hwk : (w t).2 k 1 =
          deriv (fun s => (u₀ s).2 k 1) t - (2 : ℝ) • (u₀ t).2 k 1 := by
        rw [← he₀, PointCylinder.cobordismOperator_point_snd (hsupp hu₀.1) (show (1 : ℍ[ℝ]) ∈ line t from ⟨rfl, ht⟩) k]
      have he : (fun s => (u s).2 k 1) =ᶠ[𝓝 t] fun s => (u₀ s).2 k 1 + corr s k := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using hu s hs k
      rw [he.deriv_eq, hu t ht k]
      by_cases hk : k = 0
      · subst hk
        have hd := coordI.hasFDerivAt.comp_hasDerivAt t (hda (hu2 0) t ht)
        have hc : HasDerivAt (fun s => corr s 0)
            (((2 - t⁻¹) * f t + (coordI ((w t).2 0 1) - p * Real.exp (-t)) -
              coordI (deriv (fun s => (u₀ s).2 0 1) t)) • imUnit 0) t := by
          simpa [corr] using ((hfd t ht).sub hd).smul_const (imUnit 0)
        have hder : deriv (fun s => (u₀ s).2 0 1 + corr s 0) t = _ :=
          ((hda (hu2 0) t ht).add hc).deriv
        rw [hder]
        simp only [corr, if_true]
        rw [show coordI ((u₀ t).2 0 1 + (f t - coordI ((u₀ t).2 0 1)) • imUnit 0) = f t from by
          rw [map_add, map_smul, show coordI (imUnit 0) = 1 from rfl, smul_eq_mul]; ring,
          hwk, map_sub, map_smul, smul_eq_mul]
        module
      · rw [show (fun s => (u₀ s).2 k 1 + corr s k) = fun s => (u₀ s).2 k 1 from
          funext fun s => by simp [corr, hk], hwk]
        simp [corr, hk]
    · show (cobordismOperator line (fun _ _ => 1) potential 0 u t).2 k x + p • (field t).2 k x = _
      rw [show (cobordismOperator line (fun _ _ => 1) potential 0 u t).2 k x = 0 from
          Set.indicator_of_notMem hx _, show (field t).2 k x = 0 from Set.indicator_of_notMem hx _,
        smul_zero, add_zero, ((hw.1.2.2 t x).2.2 k).2 hx]
  have hdw : cobordismOperator line (fun _ _ => 1) potential 0 u ∈
      cobordismTargets line fun _ _ => 1 := by
    rw [eq_sub_of_add_eq hop]
    obtain ⟨δ₁, hδ₁, e1, e2⟩ : ∃ d > 0, d ≤ δw ∧ d ≤ 1 :=
      ⟨min δw 1, lt_min hδw one_pos, min_le_left _ _, min_le_right _ _⟩
    refine mem_targets (fun t x hx => ?_) (fun t ht => ?_) ?_ (fun a => ?_)
      (C := |Cw| + |p|) hδ₁ fun t ht => ?_
    · refine ⟨?_, fun a => ?_⟩
      · show (w t).1 x - p • (field t).1 x = 0
        rw [(hw.1.2.2 t x).2.1 hx, show (field t).1 x = 0 from Set.indicator_of_notMem hx _]
        simp
      · show (w t).2 a x - p • (field t).2 a x = 0
        rw [((hw.1.2.2 t x).2.2 a).2 hx, show (field t).2 a x = 0 from
          Set.indicator_of_notMem hx _]
        simp
    · refine ⟨?_, fun a => ?_⟩
      · show ((w t).1 1 - p • (field t).1 1).re = 0
        rw [(hfield t ht).1, smul_zero, sub_zero]
        exact (hw.1.2.2 t 1).1
      · show ((w t).2 a 1 - p • (field t).2 a 1).re = 0
        rw [Quaternion.re_sub, ((hw.1.2.2 t 1).2.2 a).1, Quaternion.re_smul,
          ((field_mem.1.2.2 t 1).2.2 a).1]
        simp
    · exact hw1.congr fun t ht => by
        show (w t).1 1 - p • (field t).1 1 = _
        rw [(hfield t ht).1, smul_zero, sub_zero]
    · exact (hw2 a).sub ((PointHalfLine.contDiffOn_component field_mem.1).2 a |>.const_smul p)
    · have hm : ∀ (K d : ℝ), δ₁ ≤ d → K * Real.exp (-d * t) ≤ |K| * Real.exp (-δ₁ * t) :=
        fun K d hd => mul_le_mul (le_abs_self K)
          (Real.exp_le_exp.2 (by nlinarith [mem_Ioi.1 ht])) (Real.exp_pos _).le (abs_nonneg _)
      refine ⟨?_, fun a => ?_⟩
      · show ‖(w t).1 1 - p • (field t).1 1‖ ≤ _
        rw [(hfield t ht).1, smul_zero, sub_zero]
        exact ((hwb t ht).1.trans (hm _ _ e1)).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (abs_nonneg p)) (Real.exp_pos _).le)
      · show ‖(w t).2 a 1 - p • (field t).2 a 1‖ ≤ _
        refine (norm_sub_le _ _).trans ?_
        rw [add_mul, norm_smul, Real.norm_eq_abs]
        refine add_le_add (((hwb t ht).2 a).trans (hm _ _ e1))
          (mul_le_mul_of_nonneg_left ?_ (abs_nonneg p))
        rw [(hfield t ht).2 a]
        split_ifs
        · rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, norm_imUnit, mul_one]
          exact Real.exp_le_exp.2 (by nlinarith [mem_Ioi.1 ht])
        · simpa using (Real.exp_pos _).le
  have huS : u ∈ cobordismSections line (fun _ _ => 1) potential 0 := by
    refine ⟨⟨?_, fun a => ?_, fun t x => ?_⟩, ?_, hdw⟩
    · exact (hu1.comp contDiff_fst.contDiffOn fun p hp => hp.2).congr fun p hp =>
        congrArg (u₀ p.1).1 hp.1
    · exact ((hucd a).comp contDiff_fst.contDiffOn fun p hp => hp.2).congr fun p hp =>
        congrArg ((u p.1).2 a) hp.1
    · refine ⟨(hu₀.1.2.2 t x).1, fun h => (hoff t x h).1, fun a => ⟨?_, fun h => (hoff t x h).2 a⟩⟩
      simp only [u, corr]
      rw [Quaternion.re_add, ((hu₀.1.2.2 t x).2.2 a).1, zero_add]
      split_ifs
      exacts [(Quaternion.re_smul _ _).trans (mul_zero _), rfl, rfl]
    · obtain ⟨δ₂, hδ₂, e1, e2⟩ : ∃ d > 0, d ≤ δu ∧ d ≤ δf :=
        ⟨min δu δf, lt_min hδu hδf, min_le_left _ _, min_le_right _ _⟩
      refine ⟨δ₂, hδ₂, 10 * (|Cu| + |Cf|), fun t x hx => ?_⟩
      obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ Ioi (0 : ℝ) := hx
      rw [abs_of_pos (mem_Ioi.1 ht)]
      have hm : ∀ (K d : ℝ), δ₂ ≤ d → K * Real.exp (-d * t) ≤ |K| * Real.exp (-δ₂ * t) :=
        fun K d hd => mul_le_mul (le_abs_self K)
          (Real.exp_le_exp.2 (by nlinarith [mem_Ioi.1 ht])) (Real.exp_pos _).le (abs_nonneg _)
      refine (PointHalfLine.formNorm_bounds u t).2.2.trans ?_
      have b1 : ‖(u t).1 1‖ ≤ (|Cu| + |Cf|) * Real.exp (-δ₂ * t) :=
        ((hub t ht).1.trans (hm _ _ e1)).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (abs_nonneg _)) (Real.exp_pos _).le)
      have b2 : ∀ a, ‖(u t).2 a 1‖ ≤ 3 * (|Cu| + |Cf|) * Real.exp (-δ₂ * t) := fun a => by
        rw [hu t ht a]
        refine (norm_add_le _ _).trans ?_
        have c1 := ((hub t ht).2 a).trans (hm _ _ e1)
        have c2 : ‖corr t a‖ ≤ |f t| + ‖(u₀ t).2 0 1‖ := by
          simp only [corr]
          split_ifs
          · rw [norm_smul, norm_imUnit, mul_one, Real.norm_eq_abs]
            exact (abs_sub _ _).trans (add_le_add le_rfl (abs_imI_le _))
          · simp only [norm_zero]; positivity
        have c3 := ((hub t ht).2 0).trans (hm _ _ e1)
        have c4 := (hfb t ht).trans (hm _ _ e2)
        nlinarith [abs_nonneg Cu, abs_nonneg Cf, Real.exp_pos (-δ₂ * t)]
      simp only [Fin.sum_univ_three]
      linarith [b2 0, b2 1, b2 2]
  refine ⟨(u, p), ⟨huS, hop⟩, ?_⟩
  rintro ⟨v, q⟩ ⟨hv, hqv⟩
  obtain ⟨hv1, hv2⟩ := PointHalfLine.contDiffOn_component hv.1
  obtain ⟨δv, hδv, Cv, hCv⟩ := hv.2.1
  obtain ⟨δ', hδ', C', hC'⟩ := huS.2.1
  obtain ⟨d, hd, d1, d2⟩ : ∃ d > 0, d ≤ δv ∧ d ≤ δ' :=
    ⟨min δv δ', lt_min hδv hδ', min_le_left _ _, min_le_right _ _⟩
  have hdiff : ∀ t ∈ Ioi (0 : ℝ), ‖(v t).1 1 - (u t).1 1‖ ≤ (|Cv| + |C'|) * Real.exp (-d * t) ∧
      ∀ a, ‖(v t).2 a 1 - (u t).2 a 1‖ ≤ (|Cv| + |C'|) * Real.exp (-d * t) := by
    intro t ht
    have hm : ∀ (K e : ℝ), d ≤ e → K * Real.exp (-e * t) ≤ |K| * Real.exp (-d * t) :=
      fun K e he => mul_le_mul (le_abs_self K)
        (Real.exp_le_exp.2 (by nlinarith [mem_Ioi.1 ht])) (Real.exp_pos _).le (abs_nonneg _)
    have hv' := hCv t 1 ⟨rfl, ht⟩
    have hu' := hC' t 1 ⟨rfl, ht⟩
    rw [abs_of_pos (mem_Ioi.1 ht)] at hv' hu'
    obtain ⟨a1, a2, -⟩ := PointHalfLine.formNorm_bounds v t
    obtain ⟨b1, b2, -⟩ := PointHalfLine.formNorm_bounds u t
    rw [add_mul]
    exact ⟨(norm_sub_le _ _).trans (add_le_add ((a1.trans hv').trans (hm _ _ d1))
      ((b1.trans hu').trans (hm _ _ d2))), fun a => (norm_sub_le _ _).trans
        (add_le_add (((a2 a).trans hv').trans (hm _ _ d1))
          (((b2 a).trans hu').trans (hm _ _ d2)))⟩
  have hvs := hsupp hv.1
  have heq := hqv.trans hop.symm
  have hfst : ∀ t ∈ Ioi (0 : ℝ), deriv (fun s => (v s).1 1) t = deriv (fun s => (u s).1 1) t := by
    intro t ht
    have h := congrFun (congrArg Prod.fst (congrFun heq t)) (1 : ℍ[ℝ])
    simpa [(operator_apply hvs ht).1, (operator_apply hus ht).1, (hfield t ht).1] using h
  have hsnd : ∀ t ∈ Ioi (0 : ℝ), ∀ k,
      deriv (fun s => (v s).2 k 1) t - deriv (fun s => (u s).2 k 1) t =
        (2 : ℝ) • ((v t).2 k 1 - (u t).2 k 1) - if k = 0 then
          (t⁻¹ * coordI ((v t).2 0 1 - (u t).2 0 1) + (q - p) * Real.exp (-t)) • imUnit 0
        else 0 := by
    intro t ht k
    have h : (cobordismOperator line (fun _ _ => 1) potential 0 v t).2 k 1 + q • (field t).2 k 1 =
        (cobordismOperator line (fun _ _ => 1) potential 0 u t).2 k 1 + p • (field t).2 k 1 :=
      congrFun (congrFun (congrArg Prod.snd (congrFun heq t)) k) (1 : ℍ[ℝ])
    rw [(operator_apply hvs ht).2 k, (operator_apply hus ht).2 k, (hfield t ht).2 k] at h
    rw [map_sub]
    by_cases hk : k = 0
    · simp only [hk, if_true] at h ⊢
      rw [eq_sub_iff_add_eq, ← sub_eq_zero]
      rw [← sub_eq_zero] at h
      rw [← h]
      module
    · simp only [hk, if_false, smul_zero, add_zero] at h ⊢
      rw [sub_zero, ← sub_eq_zero]
      rw [← sub_eq_zero] at h
      rw [← h]
      module
  obtain ⟨hqp, hI⟩ := eq_zero_of_solution (p := q - p)
    (f := fun t => coordI ((v t).2 0 1 - (u t).2 0 1)) hd (fun t ht => by
      have hder := coordI.hasFDerivAt.comp_hasDerivAt t
        ((hda (hv2 0) t ht).sub (hda (hucd 0) t ht))
      rw [hsnd t ht 0, if_pos rfl, map_sub, map_smul, map_smul,
        show coordI (imUnit 0) = 1 from rfl] at hder
      refine hder.congr_deriv ?_
      simp only [smul_eq_mul, map_sub]
      ring)
    (fun t ht => (abs_imI_le _).trans ((hdiff t ht).2 0))
  have hq : q = p := sub_eq_zero.1 hqp
  refine Prod.ext (funext fun t => Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_))
    hq <;> by_cases hx : x ∈ line t
  · obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ Ioi (0 : ℝ) := hx
    refine sub_eq_zero.1 (PointHalfLine.eq_zero_of_halfLine (c := 0) le_rfl hd
      (f := fun s => (v s).1 1 - (u s).1 1) (fun s hs => ?_) (fun s hs => (hdiff s hs).1) ht)
    refine ((hda hv1 s hs).sub (hda hu1 s hs)).congr_deriv ?_
    rw [hfst s hs, zero_smul]
    exact sub_self _
  · exact ((hv.1.2.2 t x).2.1 hx).trans (hoff t x hx).1.symm
  · obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ Ioi (0 : ℝ) := hx
    refine sub_eq_zero.1 (PointHalfLine.eq_zero_of_halfLine (c := 2) two_pos.le hd
      (f := fun s => (v s).2 k 1 - (u s).2 k 1) (fun s hs => ?_) (fun s hs => (hdiff s hs).2 k) ht)
    refine ((hda (hv2 k) s hs).sub (hda (hucd k) s hs)).congr_deriv ?_
    rw [hsnd s hs k, hq, sub_self, zero_mul, add_zero, hI s hs]
    simp
  · exact (((hv.1.2.2 t x).2.2 k).2 hx).trans ((hoff t x hx).2 k).symm

end PointFamily

end SingularInstanton

end
