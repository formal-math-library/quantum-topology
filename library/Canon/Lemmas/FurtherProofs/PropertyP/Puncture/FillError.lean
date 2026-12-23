/-
Filling a puncture in the unit scale: the error of the curvature.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.VertexGauge
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The curvature of a filling

## Main results

* `FurtherProofs.PropertyP.exists_filling_of_curvature`: the puncture of a form with small
  curvature and bounded self-dual part is filled, in a fixed scale; the curvature is that of the
  form, cut off, up to an error which is small in `L^p` for `p ≤ 5 / 2`.
-/

open MeasureTheory Set Metric
open scoped ContDiff ENNReal Quaternion Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

section Exponents

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem eLpNorm_mono_exponent {F : Type*} [NormedAddCommGroup F] {f : X → F} {p q : ℝ≥0∞}
    (hμ : μ univ ≤ 1) (hp : p ≠ 0) (hpq : p ≤ q) (hq : q ≠ ⊤) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ≤ eLpNorm f q μ := by
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hf).trans (mul_le_of_le_one_right' ?_)
  refine ENNReal.rpow_le_one hμ (sub_nonneg.2 (one_div_le_one_div_of_le ?_ ?_))
  · exact ENNReal.toReal_pos hp (ne_top_of_le_ne_top hq hpq)
  · exact ENNReal.toReal_mono hq hpq

/-- A function in `L⁵` plus its square. -/
theorem eLpNorm_add_sq_le {g : X → ℝ} {p : ℝ≥0∞} (hμ : μ univ ≤ 1) (h1 : 1 ≤ p) (hp : p ≤ 5 / 2)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => g x + g x ^ 2) p μ ≤ eLpNorm g 5 μ + eLpNorm g 5 μ ^ 2 := by
  have h0 : p ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have h5 : (5 / 2 : ℝ≥0∞) * 2 = 5 := ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have h2 : eLpNorm (fun x => g x ^ 2) (5 / 2) μ = eLpNorm g 5 μ ^ 2 := by
    have h3 := eLpNorm_norm_rpow (p := 5 / 2) (μ := μ) g (q := 2) zero_lt_two
    rw [ENNReal.ofReal_ofNat, h5, ENNReal.rpow_ofNat] at h3
    simpa only [Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using h3
  refine (eLpNorm_add_le hg (hg.pow 2) h1).trans (add_le_add ?_ ?_)
  · exact eLpNorm_mono_exponent hμ h0 (hp.trans ENNReal.half_le_self) ENNReal.ofNat_ne_top hg
  · exact (eLpNorm_mono_exponent hμ h0 hp (by finiteness) (hg.pow 2)).trans_eq h2

end Exponents

theorem volume_thinShell_le : volume thinShell ≤ 1 := by
  have h1 : thinShell ⊆ ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 4) := fun x hx =>
    mem_ball_zero_iff.2 (by linarith [hx.2])
  refine (measure_mono h1).trans ?_
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp), finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_one]
  have h2 := pow_le_pow_left₀ Real.pi_nonneg Real.pi_le_four 2
  norm_num [Nat.factorial]
  linarith

/-- **Filling a puncture** in a fixed scale. -/
theorem exists_filling_of_curvature : ∃ (ε C : ℝ) (χ : EuclideanSpace ℝ (Fin 4) → ℝ),
    0 < ε ∧ 0 < C ∧ IsHoleCutoff 0 (1 / 4) χ ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
      {W : Set (EuclideanSpace ℝ (Fin 4))} {Λ E : ℝ}, ball 0 2 ⊆ W →
    (∀ x ∈ W, 1 / 1000 < ‖x‖ → ContDiffAt ℝ ∞ A x ∧ ∀ w, (A x w).re = 0) →
    0 ≤ E → E ≤ ε → Λ ^ 2 ≤ ε →
    ∫⁻ x in {x | 1 / 1000 < ‖x‖ ∧ ‖x‖ < 2}, ENNReal.ofReal (curvatureSq A x) ≤ ENNReal.ofReal E →
    (∀ x, 1 / 1000 < ‖x‖ → ‖x‖ < 2 → selfDualSq A x ≤ Λ ^ 2 + ε * curvatureSq A x) →
    ∃ v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ], (∀ x ≠ 0, ContDiffAt ℝ ∞ v x ∧ ‖v x‖ = 1) ∧
      (∀ x ∈ W, ContDiffAt ℝ ∞ (filledForm χ v A) x ∧ ∀ w, (filledForm χ v A x w).re = 0) ∧
      ∀ w w', ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → ∀ p : ℝ≥0∞, 1 ≤ p → p ≤ 5 / 2 →
        eLpNorm (fillingError χ v A w w') p (volume.restrict (ball 0 (1 / 4))) ≤
          ENNReal.ofReal (C * √(E + Λ ^ 2)) := by
  obtain ⟨C₁, κ, χ, hC₁, hκ, hχ, hfill⟩ := exists_filling_of_gauges
  obtain ⟨ε₁, C₂, hε₁, hC₂, hgauge⟩ := exists_vertexGauge
  set D := C₂ + 5 * C₂ ^ (1 / 5 : ℝ) with hD
  have hD0 : 0 < D := by positivity
  set ε := min ε₁ (min (κ ^ 2 / (2 * C₂ ^ 2)) (1 / 2)) with hε
  refine ⟨ε, C₁ * (D * (1 + D)), χ, by positivity, by positivity, hχ, ?_⟩
  intro A W Λ E hW hA hE0 hE hΛ hcurv hsd
  set Q := E + Λ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hQε : Q ≤ 2 * ε := by linarith
  have hQ1 : √Q ≤ 1 := Real.sqrt_le_one.2 (by
    linarith [(min_le_right ε₁ (min (κ ^ 2 / (2 * C₂ ^ 2)) (1 / 2))).trans (min_le_right _ _)])
  have hK : C₂ * √Q ≤ κ := by
    rw [← abs_of_pos hκ, ← abs_of_nonneg (a := C₂ * √Q) (by positivity), ← sq_le_sq, mul_pow,
      Real.sq_sqrt hQ0]
    have h1 : ε ≤ κ ^ 2 / (2 * C₂ ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [sq_nonneg C₂]
  have hA' (x : EuclideanSpace ℝ (Fin 4)) (h1 : 1 / 1000 < ‖x‖) (h2 : ‖x‖ < 2) :=
    hA x (hW (mem_ball_zero_iff.2 h2)) h1
  choose u hu hu5 using hgauge hA' hE0 (hE.trans (min_le_left _ _)) hcurv fun x h1 h2 =>
    (hsd x h1 h2).trans (by
      gcongr
      · exact curvatureSq_nonneg A x
      · exact min_le_left _ _)
  obtain ⟨v, hv, hv'⟩ := hfill hW hA (by positivity) hK hu
  refine ⟨v, hv, fun x hx => (hv' x hx).1, fun w w' hw hw' p h1 hp => ?_⟩
  set μ : Measure (EuclideanSpace ℝ (Fin 4)) := volume.restrict thinShell with hμ
  have hμ1 : μ univ ≤ 1 := by
    rw [hμ, Measure.restrict_apply_univ]
    exact volume_thinShell_le
  have hcont (i) : ContinuousOn (Local.gaugeForm (u i) A) (vertexBall i) := fun x hx => by
    have h1 := norm_of_mem_vertexBall hx
    have h2 := (hu i).contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx)
    exact (Local.contDiffAt_gaugeForm (n := ∞) (h2.of_le (by simp)) (norm_pos_iff.1 (by
      rw [(hu i).norm_eq_one x hx]
      exact one_pos)) (hA x (hW h1.1) h1.2).1).continuousAt.continuousWithinAt
  set s : Option (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ := fun i =>
    (vertexBall i).indicator fun x => ‖Local.gaugeForm (u i) A x‖ with hs
  have hsm (i) : AEStronglyMeasurable (s i) μ := by
    have h2 : AEStronglyMeasurable (s i) volume := (aestronglyMeasurable_indicator_iff
      measurableSet_ball).2 ((hcont i).norm.aestronglyMeasurable measurableSet_ball)
    exact h2.restrict
  have hs5 (i) : eLpNorm (s i) 5 μ ≤ ENNReal.ofReal (C₂ ^ (1 / 5 : ℝ) * √Q) := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    simp only [hs]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (s := vertexBall i) measurableSet_ball, eLpNorm_norm,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat]
    simp only [ENNReal.rpow_ofNat]
    refine (ENNReal.rpow_le_rpow (hu5 i) (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow hC₂.le (by positivity), ← Real.rpow_mul hQ0, Real.sqrt_eq_rpow]
    norm_num
  set g : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => C₂ * √Q + vertexSize A u x with hg
  have hgs : g = (fun _ => C₂ * √Q) + ∑ i, s i := by
    ext x
    simp [hg, hs, vertexSize]
  have hgm : AEStronglyMeasurable g μ := by
    rw [hgs]
    exact aestronglyMeasurable_const.add (Finset.aestronglyMeasurable_sum _ fun i _ => hsm i)
  have hg5 : eLpNorm g 5 μ ≤ ENNReal.ofReal (D * √Q) := by
    rw [hgs]
    refine (eLpNorm_add_le aestronglyMeasurable_const
      (Finset.aestronglyMeasurable_sum _ fun i _ => hsm i) (by norm_num)).trans ?_
    rw [hD, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ((eLpNorm_sum_le (fun i _ => hsm i) (by norm_num)).trans
      ((Finset.sum_le_sum fun i _ => hs5 i).trans_eq ?_))
    · rw [eLpNorm_const' _ (by norm_num) ENNReal.ofNat_ne_top, Real.enorm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right' (ENNReal.rpow_le_one hμ1 (by positivity))
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
        ENNReal.ofReal_mul (p := 5) (by norm_num)]
      simp
  have hpt (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 4)) :
      ‖fillingError χ v A w w' x‖ ≤ C₁ * ‖thinShell.indicator (fun x => g x + g x ^ 2) x‖ := by
    refine ((hv' x (hW (ball_subset_ball (by norm_num) hx))).2 w w').trans ?_
    have h2 := mul_nonneg hC₁.le (norm_nonneg (thinShell.indicator (fun x => g x + g x ^ 2) x))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hC₁.le) (norm_nonneg _))
      (norm_nonneg _)).trans ?_
    exact (mul_le_of_le_one_right (by positivity) hw').trans (mul_le_of_le_one_right h2 hw)
  calc _ ≤ ENNReal.ofReal C₁ * eLpNorm (thinShell.indicator fun x => g x + g x ^ 2) p
          (volume.restrict (ball 0 (1 / 4))) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_restrict_of_forall_mem measurableSet_ball hpt) p
    _ ≤ ENNReal.ofReal C₁ * eLpNorm (fun x => g x + g x ^ 2) p μ := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict isOpen_thinShell.measurableSet]
        gcongr
        exact Measure.restrict_le_self
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (D * √Q) + ENNReal.ofReal (D * √Q) ^ 2) := by
        gcongr
        exact (eLpNorm_add_sq_le hμ1 h1 hp hgm).trans (by gcongr)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_mul hC₁.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : √Q ^ 2 ≤ √Q := by
          rw [sq]
          exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hQ1
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C₁ * D ^ 2)
        linarith


end FurtherProofs.PropertyP
