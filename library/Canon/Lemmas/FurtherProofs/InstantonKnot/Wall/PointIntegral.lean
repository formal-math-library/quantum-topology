/-
The integral of the four-form of a connection over the product of a torus and a sphere.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointFormBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneConnection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The integral of the four-form over the product of a torus and a sphere

A connection over the product of a torus and a sphere is given in the plane by a one-form with
periods up to gauge that extends over the infinite points.  Its four-form is compared with that of
the standard connection by the theorem of Stokes.

## Main result

* `FurtherProofs.InstantonKnot.setIntegral_pointForm`: the integral of the four-form.
-/

open scoped ContDiff Quaternion Topology ENNReal
open Set MeasureTheory Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-! ### Integrals of functions of the last two coordinates -/

/-- The splitting of the space into two coordinates and the complex one preserves the volume. -/
theorem measurePreserving_planePart : MeasurePreserving
    fun p : EuclideanSpace ℝ (Fin 4) => (p 0, p 1, planePart p) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have h3 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h4 : MeasurePreserving fun f : Fin 2 → ℝ => (⟨f 0, f 1⟩ : ℂ) := by
    convert Complex.volume_preserving_equiv_pi.symm Complex.measurableEquivPi using 1
    funext f
    apply Complex.ext <;> simp [Complex.measurableEquivPi]
  have h5 := ((MeasurePreserving.id _).prod (((MeasurePreserving.id _).prod h4).comp h3)).comp
    (h2.comp h1)
  rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at h5
  exact h5

/-- The strip over a fundamental domain of the torus. -/
theorem map_planePart_restrict : Measure.map planePart
    (volume.restrict {p : EuclideanSpace ℝ (Fin 4) | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2}) =
      (4 : ℝ≥0∞) • volume := by
  have h := (measurePreserving_planePart.restrict_preimage
    (s := Ioo (0 : ℝ) 2 ×ˢ (Ioo (0 : ℝ) 2 ×ˢ (univ : Set ℂ)))
    (measurableSet_Ioo.prod (measurableSet_Ioo.prod MeasurableSet.univ)))
  have h1 := congrArg (Measure.map fun q : ℝ × ℝ × ℂ => q.2.2) h.map_eq
  rw [Measure.map_map (by fun_prop) h.measurable] at h1
  have e : (fun p : EuclideanSpace ℝ (Fin 4) => (p 0, p 1, planePart p)) ⁻¹'
      (Ioo (0 : ℝ) 2 ×ˢ (Ioo (0 : ℝ) 2 ×ˢ univ)) = {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2} := by
    ext p
    simp
  rw [e] at h1
  refine h1.trans ?_
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← Measure.prod_restrict, Measure.restrict_univ]
  have h2 : (fun q : ℝ × ℝ × ℂ => q.2.2) = Prod.snd ∘ Prod.snd := rfl
  rw [h2, ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, Measure.map_smul,
    Measure.map_snd_prod, smul_smul]
  congr 1
  simp
  norm_num

/-- The integral of the density of the sphere over the plane. -/
theorem integral_density : ∫ z : ℂ, (1 + ‖z‖ ^ 2)⁻¹ ^ 2 = π := by
  have h1 (y : ℝ) : HasDerivAt (fun y : ℝ => -(1 + y ^ 2)⁻¹ / 2) (y * (1 + y ^ 2)⁻¹ ^ 2) y := by
    have h := ((((hasDerivAt_pow 2 y).const_add 1).inv (by positivity)).neg.div_const 2)
    refine h.congr_deriv ?_
    field_simp
    ring
  have h2 : Filter.Tendsto (fun y : ℝ => -(1 + y ^ 2)⁻¹ / 2) Filter.atTop (𝓝 (-0 / 2)) :=
    ((Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_pow_atTop
      two_ne_zero)).inv_tendsto_atTop.neg).div_const 2
  have h3 := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun y _ => h1 y)
    (fun y (hy : 0 < y) => by positivity) h2
  rw [integral_fun_norm_addHaar volume fun r => (1 + r ^ 2)⁻¹ ^ 2, Complex.finrank_real_complex]
  simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul, h3, measureReal_def, Complex.volume_ball]
  simp
  ring

/-- The density of the sphere is integrable over the plane. -/
theorem integrable_density : Integrable fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹ ^ 2 := by
  refine (integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4)
    (by simp [Complex.finrank_real_complex]; norm_num)).congr
      (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [show (-4 / 2 : ℝ) = -(2 : ℕ) by norm_num, rpow_neg (by positivity), rpow_natCast, inv_pow]

/-- The density of the sphere over the strip. -/
theorem integrableOn_density : IntegrableOn
    (fun p : EuclideanSpace ℝ (Fin 4) => (1 + ‖planePart p‖ ^ 2)⁻¹ ^ 2)
    {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2} ∧
    ∫ p in {p : EuclideanSpace ℝ (Fin 4) | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2},
      (1 + ‖planePart p‖ ^ 2)⁻¹ ^ 2 = 4 * π := by
  have hm : Measurable planePart := contDiff_planePart.continuous.measurable
  have h : Integrable (fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹ ^ 2) ((4 : ℝ≥0∞) • volume) :=
    integrable_density.smul_measure (by simp)
  have e : ∫ z, (1 + ‖z‖ ^ 2)⁻¹ ^ 2 ∂((4 : ℝ≥0∞) • volume : Measure ℂ) = 4 * π := by
    rw [integral_smul_measure, integral_density]
    simp
  rw [← map_planePart_restrict] at h e
  exact ⟨h.comp_measurable hm, by rw [← e, integral_map hm.aemeasurable h.aestronglyMeasurable]⟩

/-! ### The decay of the forms -/

variable {θ θ' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
  {p : EuclideanSpace ℝ (Fin 4)}

private theorem norm_sq_eq (p : EuclideanSpace ℝ (Fin 4)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + ‖planePart p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp [planePart]
  ring

private theorem mem_closedBall_of_norm_planePart_le (h0 : p 0 ∈ Icc 0 2) (h1 : p 1 ∈ Icc 0 2)
    (hp : ‖planePart p‖ ≤ 1) : p ∈ Metric.closedBall 0 3 := by
  have h2 : ‖p‖ ^ 2 ≤ 3 ^ 2 := by
    rw [norm_sq_eq]
    nlinarith [h0.1, h0.2, h1.1, h1.2, norm_nonneg (planePart p)]
  simpa using abs_le_of_sq_le_sq h2 (by norm_num)

private theorem planeInversion_mem_closedBall (h0 : p 0 ∈ Icc 0 2) (h1 : p 1 ∈ Icc 0 2)
    (hp : 1 ≤ ‖planePart p‖) : planeInversion p ∈ Metric.closedBall 0 3 :=
  mem_closedBall_of_norm_planePart_le h0 h1 ((norm_inv _).trans_le (inv_le_one_of_one_le₀ hp))

private theorem norm_fderiv_planeInversion (hp : planePart p ≠ 0) :
    ‖fderiv ℝ planeInversion p (EuclideanSpace.single 0 1)‖ = 1 ∧
    ‖fderiv ℝ planeInversion p (EuclideanSpace.single 1 1)‖ = 1 ∧
    ‖fderiv ℝ planeInversion p (EuclideanSpace.single 2 1)‖ = ‖planePart p‖⁻¹ ^ 2 ∧
    ‖fderiv ℝ planeInversion p (EuclideanSpace.single 3 1)‖ = ‖planePart p‖⁻¹ ^ 2 := by
  have e (a b : ℝ) (c : ℂ) : planePart (WithLp.toLp 2 ![a, b, c.re, c.im]) = c := rfl
  have h (w : EuclideanSpace ℝ (Fin 4)) : ‖fderiv ℝ planeInversion p w‖ ^ 2 =
      w 0 ^ 2 + w 1 ^ 2 + (‖planePart w‖ * ‖planePart p‖⁻¹ ^ 2) ^ 2 := by
    rw [fderiv_planeInversion hp, norm_sq_eq, e, norm_neg, norm_div, norm_pow, inv_pow,
      ← div_eq_mul_inv]
    rfl
  have h1 : planePart (EuclideanSpace.single 0 1) = 0 := by simp [planePart, Complex.ext_iff]
  have h2 : planePart (EuclideanSpace.single 1 1) = 0 := by simp [planePart, Complex.ext_iff]
  have h3 : planePart (EuclideanSpace.single 2 1) = 1 := by simp [planePart, Complex.ext_iff]
  have h4 : planePart (EuclideanSpace.single 3 1) = Complex.I := by
    simp [planePart, Complex.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), h] <;>
    simp [h1, h2, h3, h4]

/-- **The four-form decays** at infinity. -/
theorem exists_abs_pointForm_strip_le (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ')
    (h : ∀ p, planePart p ≠ 0 → ∃ g : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ], IsGaugeAt g
      (fun q => (θ' (planeInversion q)).comp (fderiv ℝ planeInversion q)) θ p) :
    ∃ M, ∀ p : EuclideanSpace ℝ (Fin 4), p 0 ∈ Icc 0 2 → p 1 ∈ Icc 0 2 →
      |pointForm θ p (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1) (EuclideanSpace.single 3 1)| ≤
          M * (1 + ‖planePart p‖ ^ 2)⁻¹ ^ 2 := by
  obtain ⟨N, hN, b⟩ := exists_abs_pointForm_le (hθ.of_le (by simp) : ContDiff ℝ 1 θ)
  obtain ⟨N', hN', b'⟩ := exists_abs_pointForm_le (hθ'.of_le (by simp) : ContDiff ℝ 1 θ')
  have hK := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 3
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hN.continuousOn
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn hN'.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have hC0' : 0 ≤ C' := (norm_nonneg _).trans (hC' 0 (by simp))
  refine ⟨4 * (C + C'), fun p h0 h1 => ?_⟩
  rcases le_total 1 ‖planePart p‖ with hp | hp
  · have hp0 : planePart p ≠ 0 := fun h => by simp [h] at hp; linarith
    obtain ⟨g, hg⟩ := h p hp0
    obtain ⟨e1, e2, e3, e4⟩ := norm_fderiv_planeInversion hp0
    rw [pointForm_gauge hg, pointForm_pullback
      ((contDiffAt_planeInversion hp0).of_le (WithTop.coe_le_coe.2 le_top))
      (hθ'.differentiable (by simp) _)]
    refine (b' _ _ _ _ _).trans ?_
    rw [e1, e2, e3, e4]
    have h2 := (le_abs_self _).trans (hC' _ (planeInversion_mem_closedBall h0 h1 hp))
    have h3 : ‖planePart p‖⁻¹ ^ 2 ≤ 2 * (1 + ‖planePart p‖ ^ 2)⁻¹ := by
      rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc _ ≤ C' * (‖planePart p‖⁻¹ ^ 2) ^ 2 := by
          rw [one_mul, one_mul, ← pow_two]
          gcongr
      _ ≤ (C + C') * (2 * (1 + ‖planePart p‖ ^ 2)⁻¹) ^ 2 := by
          gcongr
          linarith
      _ = _ := by ring
  · refine (b _ _ _ _ _).trans ?_
    have h2 := (le_abs_self _).trans (hC _ (mem_closedBall_of_norm_planePart_le h0 h1 hp))
    have h3 : 1 ≤ 2 * (1 + ‖planePart p‖ ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      nlinarith [norm_nonneg (planePart p)]
    calc _ ≤ C * 1 ^ 2 := by simpa using h2
      _ ≤ (C + C') * (2 * (1 + ‖planePart p‖ ^ 2)⁻¹) ^ 2 := by
          gcongr
          linarith
      _ = _ := by ring

/-- **The three-form decays** at infinity. -/
theorem exists_abs_pointTransgression_strip_le (hθ' : ContDiff ℝ ∞ θ')
    (h : ∀ p, planePart p ≠ 0 → ∃ g : EuclideanSpace ℝ (Fin 4) → ℂ,
      (∀ᶠ q in 𝓝 p, g q ^ 2 * planePart q = ‖planePart q‖) ∧ IsGaugeAt (fun q => (g q : ℍ[ℝ]))
        (fun q => (θ' (planeInversion q)).comp (fderiv ℝ planeInversion q)) θ p) :
    ∃ M, 0 ≤ M ∧ ∀ p : EuclideanSpace ℝ (Fin 4), p 0 ∈ Icc 0 2 → p 1 ∈ Icc 0 2 →
      1 ≤ ‖planePart p‖ → ∀ j : Fin 4, 2 ≤ j →
        |pointTransgression planeConnection θ p (EuclideanSpace.single 0 1)
          (EuclideanSpace.single 1 1) (EuclideanSpace.single j 1)| ≤ M * ‖planePart p‖⁻¹ ^ 2 := by
  obtain ⟨N, hN, b⟩ := exists_abs_pointTransgression_le
    (contDiff_planeConnection.of_le (by simp) : ContDiff ℝ 1 planeConnection)
    (hθ'.of_le (by simp) : ContDiff ℝ 1 θ')
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4))
    3).exists_bound_of_continuousOn hN.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 (by simp)), fun p h0 h1 hp j hj => ?_⟩
  have hp0 : planePart p ≠ 0 := fun h => by simp [h] at hp; linarith
  obtain ⟨g, h2, hg⟩ := h p hp0
  obtain ⟨e1, e2, e3, e4⟩ := norm_fderiv_planeInversion hp0
  have e5 : ‖fderiv ℝ planeInversion p (EuclideanSpace.single j 1)‖ = ‖planePart p‖⁻¹ ^ 2 := by
    obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
    exacts [e3, e4]
  rw [pointTransgression_gauge (isGaugeAt_planeConnection hp0 h2 hg.contDiffAt) hg,
    pointTransgression_pullback
      ((contDiffAt_planeInversion hp0).of_le (WithTop.coe_le_coe.2 le_top))
      (contDiff_planeConnection.differentiable (by simp) _) (hθ'.differentiable (by simp) _)]
  refine (b _ _ _ _).trans ?_
  rw [e1, e2, e5, one_mul, one_mul]
  gcongr
  exact (le_abs_self _).trans (hC _ (planeInversion_mem_closedBall h0 h1 hp))

/-! ### The theorem of Stokes -/

/-- The three-form has periods. -/
theorem pointTransgression_add_single {c : Fin 2 → ℝ}
    (h0 : ∀ p, IsGaugeAt (fun q => ((Circle.exp (c 0 - 2 * π * q 1) : ℂ) : ℍ[ℝ])) θ
      (fun q => θ (q + EuclideanSpace.single 0 2)) p)
    (h1 : ∀ p, IsGaugeAt (fun _ => ((Circle.exp (c 1) : ℂ) : ℍ[ℝ])) θ
      (fun q => θ (q + EuclideanSpace.single 1 2)) p) (p s t u : EuclideanSpace ℝ (Fin 4)) :
    pointTransgression planeConnection θ (p + EuclideanSpace.single 0 2) s t u =
      pointTransgression planeConnection θ p s t u ∧
    pointTransgression planeConnection θ (p + EuclideanSpace.single 1 2) s t u =
      pointTransgression planeConnection θ p s t u := by
  constructor
  · rw [← pointTransgression_comp_add_right]
    exact pointTransgression_gauge (isGaugeAt_planeConnection_zero (c 0) p) (h0 p) s t u
  · rw [← pointTransgression_comp_add_right]
    exact pointTransgression_gauge (isGaugeAt_planeConnection_one (c 1) p) (h1 p) s t u

/-- **The divergence theorem** for a long box, with periods in two directions and decay in the
others. -/
theorem abs_integral_box_le {u : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ}
    (hu : ∀ i, Differentiable ℝ (u i)) {D : EuclideanSpace ℝ (Fin 4) → ℝ} (hD : Continuous D)
    (h : ∀ p, D p = ∑ i, fderiv ℝ (u i) p (EuclideanSpace.single i 1))
    (h0 : ∀ p, u 0 (p + EuclideanSpace.single 0 2) = u 0 p)
    (h1 : ∀ p, u 1 (p + EuclideanSpace.single 1 2) = u 1 p) {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R)
    (h2 : ∀ p : EuclideanSpace ℝ (Fin 4), p 0 ∈ Icc 0 2 → p 1 ∈ Icc 0 2 → 1 ≤ ‖planePart p‖ →
      ∀ j, 2 ≤ j → |u j p| ≤ M * ‖planePart p‖⁻¹ ^ 2) :
    |∫ x in Icc ![0, 0, -R, -R] ![2, 2, R, R], D (WithLp.toLp 2 x)| ≤ 32 * M / R := by
  let L : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  have hle : (![0, 0, -R, -R] : Fin 4 → ℝ) ≤ ![2, 2, R, R] := fun i => by
    fin_cases i <;> simp <;> linarith
  have hf (i : Fin 4) (x : Fin 4 → ℝ) : HasFDerivAt (fun x => u i (L x))
      ((fderiv ℝ (u i) (L x)).comp (L : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4))) x :=
    (hu i (L x)).hasFDerivAt.comp x L.hasFDerivAt
  have e (x : Fin 4 → ℝ) : ∑ i, ((fderiv ℝ (u i) (L x)).comp
      (L : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (Pi.single i 1) = D (L x) := by
    rw [h]
    rfl
  have hs := integral_divergence_of_hasFDerivAt_off_countable' (![0, 0, -R, -R] : Fin 4 → ℝ)
    ![2, 2, R, R] hle (fun i x => u i (L x)) (fun i x => (fderiv ℝ (u i) (L x)).comp
      (L : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4))) ∅ countable_empty
    (fun i => ((hu i).continuous.comp L.continuous).continuousOn) (fun x _ i => hf i x) (by
      simp only [e]
      exact (hD.comp L.continuous).continuousOn.integrableOn_compact isCompact_Icc)
  simp only [e] at hs
  refine (congrArg abs hs).trans_le ?_
  have hp (i : Fin 4) (t : ℝ) (x : Fin 3 → ℝ) :
      L (i.insertNth t x) = L (i.insertNth 0 x) + EuclideanSpace.single i t := by
    ext k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩ <;> simp [L]
  have hb (j : Fin 4) (hj : 2 ≤ j) (s : ℝ) (hs : |s| = R) :
      |∫ x in Icc ((![0, 0, -R, -R] : Fin 4 → ℝ) ∘ j.succAbove) (![2, 2, R, R] ∘ j.succAbove),
        u j (L (j.insertNth s x))| ≤ 8 * M / R := by
    have h3 : volume.real (Icc ((![0, 0, -R, -R] : Fin 4 → ℝ) ∘ j.succAbove)
        (![2, 2, R, R] ∘ j.succAbove)) = 8 * R := by
      refine (volume_Icc_pi_toReal fun k => hle (j.succAbove k)).trans ?_
      rw [Fin.prod_univ_three]
      obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
      all_goals
        simp [Fin.succAbove]
        ring
    rw [← norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := M * R⁻¹ ^ 2)
      isCompact_Icc.measure_lt_top fun x hx => ?_).trans_eq ?_
    · have h4 : R ≤ ‖planePart (L (j.insertNth s x))‖ := by
        rw [← hs]
        obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
        · exact Complex.abs_re_le_norm (planePart (L ((2 : Fin 4).insertNth s x)))
        · exact Complex.abs_im_le_norm (planePart (L ((3 : Fin 4).insertNth s x)))
      have h5 : L (j.insertNth s x) 0 ∈ Icc 0 2 ∧ L (j.insertNth s x) 1 ∈ Icc 0 2 := by
        obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
        exacts [⟨⟨hx.1 0, hx.2 0⟩, ⟨hx.1 1, hx.2 1⟩⟩, ⟨⟨hx.1 0, hx.2 0⟩, ⟨hx.1 1, hx.2 1⟩⟩]
      refine (h2 _ h5.1 h5.2 (hR.trans h4) j hj).trans ?_
      gcongr
    · rw [h3]
      field_simp
  have e0 (x : Fin 3 → ℝ) : u 0 (L ((0 : Fin 4).insertNth 2 x)) =
      u 0 (L ((0 : Fin 4).insertNth 0 x)) := (congrArg (u 0) (hp 0 2 x)).trans (h0 _)
  have e1 (x : Fin 3 → ℝ) : u 1 (L ((1 : Fin 4).insertNth 2 x)) =
      u 1 (L ((1 : Fin 4).insertNth 0 x)) := (congrArg (u 1) (hp 1 2 x)).trans (h1 _)
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e0, e1, sub_self, zero_add]
  have b1 := abs_le.1 (hb 2 le_rfl R (abs_of_pos (by linarith)))
  have b2 := abs_le.1 (hb 2 le_rfl (-R) (by rw [abs_neg, abs_of_pos (by linarith)]))
  have b3 := abs_le.1 (hb 3 (by decide) R (abs_of_pos (by linarith)))
  have b4 := abs_le.1 (hb 3 (by decide) (-R) (by rw [abs_neg, abs_of_pos (by linarith)]))
  rw [show 32 * M / R = 4 * (8 * M / R) by ring, abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- A function on the strip whose integrals over long boxes tend to zero. -/
theorem setIntegral_strip_eq_zero {D : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hD : IntegrableOn D {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2}) {M : ℝ}
    (h : ∀ R : ℝ, 1 ≤ R →
      |∫ x in Icc ![0, 0, -R, -R] ![2, 2, R, R], D (WithLp.toLp 2 x)| ≤ M / R) :
    ∫ p in {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2}, D p = 0 := by
  let R (n : ℕ) : ℝ := n + 1
  let B (n : ℕ) : Set (Fin 4 → ℝ) := univ.pi fun i =>
    Ioo ((![0, 0, -R n, -R n] : Fin 4 → ℝ) i) ((![2, 2, R n, R n] : Fin 4 → ℝ) i)
  let S (n : ℕ) : Set (EuclideanSpace ℝ (Fin 4)) :=
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm ⁻¹' B n
  have hmem (n : ℕ) (p : EuclideanSpace ℝ (Fin 4)) : p ∈ S n ↔
      (p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2) ∧ |p 2| < R n ∧ |p 3| < R n := by
    simp [S, B, Fin.forall_fin_succ, abs_lt, and_assoc]
  have hS : ⋃ n, S n = {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2} := by
    ext p
    simp only [mem_iUnion, hmem, exists_and_left, mem_ofPred_eq, and_iff_left_iff_imp]
    intro _
    obtain ⟨n, hn⟩ := exists_nat_gt (max |p 2| |p 3|)
    exact ⟨n, by simp only [R]; linarith [le_max_left |p 2| |p 3|],
      by simp only [R]; linarith [le_max_right |p 2| |p 3|]⟩
  have hm : Monotone S := fun m n hmn p hp => by
    rw [hmem] at hp ⊢
    have : R m ≤ R n := by simpa [R] using hmn
    exact ⟨hp.1, hp.2.1.trans_le this, hp.2.2.trans_le this⟩
  have hms (n : ℕ) : MeasurableSet (S n) :=
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurable
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  have e (n : ℕ) : ∫ p in S n, D p =
      ∫ x in Icc ![0, 0, -R n, -R n] ![2, 2, R n, R n], D (WithLp.toLp 2 x) := by
    have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 4)).setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
        (fun x => D (WithLp.toLp 2 x)) (B n)
    exact h1.trans (setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc)
  have h1 := tendsto_setIntegral_of_monotone (μ := volume) (f := D) hms hm (hS ▸ hD)
  rw [hS] at h1
  refine tendsto_nhds_unique h1 (squeeze_zero_norm (a := fun n => M / R n) (fun n => ?_) ?_)
  · rw [norm_eq_abs, e]
    exact h _ (by simp [R])
  · exact tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)

/-- **The integral of the four-form** of a connection over the product of a torus and a sphere.  The
connection `θ` is given in the plane, where it has periods in the first two coordinates up to gauge;
it extends over the infinite points of the last two, up to gauge, to the connection `θ'`. -/
theorem setIntegral_pointForm
    {θ θ' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ') (c : Fin 2 → ℝ)
    (h0 : ∀ p, IsGaugeAt (fun q => ((Circle.exp (c 0 - 2 * π * q 1) : ℂ) : ℍ[ℝ])) θ
      (fun q => θ (q + EuclideanSpace.single 0 2)) p)
    (h1 : ∀ p, IsGaugeAt (fun _ => ((Circle.exp (c 1) : ℂ) : ℍ[ℝ])) θ
      (fun q => θ (q + EuclideanSpace.single 1 2)) p)
    (h2 : ∀ p, planePart p ≠ 0 → ∃ g : EuclideanSpace ℝ (Fin 4) → ℂ,
      (∀ᶠ q in 𝓝 p, g q ^ 2 * planePart q = ‖planePart q‖) ∧ IsGaugeAt (fun q => (g q : ℍ[ℝ]))
        (fun q => (θ' (planeInversion q)).comp (fderiv ℝ planeInversion q)) θ p) :
    IntegrableOn (fun p => pointForm θ p (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) (EuclideanSpace.single 3 1))
        {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2} ∧
    ∫ p in {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2}, pointForm θ p (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) (EuclideanSpace.single 3 1) =
        4 * π ^ 2 := by
  let e (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single i 1
  obtain ⟨M, hM⟩ := exists_abs_pointForm_strip_le hθ hθ' fun p hp =>
    (h2 p hp).imp' (fun g q => (g q : ℍ[ℝ])) fun g hg => hg.2
  have hc : Continuous fun p => pointForm θ p (e 0) (e 1) (e 2) (e 3) :=
    continuous_pointForm (hθ.of_le (by simp)) _ _ _ _
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin 4) | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2} := by
    measurability
  have hi : IntegrableOn (fun p => pointForm θ p (e 0) (e 1) (e 2) (e 3))
      {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2} :=
    (integrableOn_density.1.const_mul M).mono' hc.aestronglyMeasurable
      (ae_restrict_of_forall_mem hS fun p hp => hM p (Ioo_subset_Icc_self hp.1)
        (Ioo_subset_Icc_self hp.2))
  refine ⟨hi, ?_⟩
  have hi0 : IntegrableOn (fun p => pointForm planeConnection p (e 0) (e 1) (e 2) (e 3))
      {p | p 0 ∈ Ioo 0 2 ∧ p 1 ∈ Ioo 0 2} := by
    simp only [e, pointForm_planeConnection]
    exact integrableOn_density.1.const_mul π
  obtain ⟨C, hC, hη⟩ := exists_abs_pointTransgression_strip_le hθ' h2
  let u : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ :=
    ![fun p => pointTransgression planeConnection θ p (e 1) (e 2) (e 3),
      fun p => -pointTransgression planeConnection θ p (e 0) (e 2) (e 3),
      fun p => pointTransgression planeConnection θ p (e 0) (e 1) (e 3),
      fun p => -pointTransgression planeConnection θ p (e 0) (e 1) (e 2)]
  have hη2 : ContDiff ℝ 2 θ := hθ.of_le (WithTop.coe_le_coe.2 le_top)
  have hη0 : ContDiff ℝ 2 planeConnection :=
    contDiff_planeConnection.of_le (WithTop.coe_le_coe.2 le_top)
  have hu := differentiable_pointTransgression hη0 hη2
  have hs := setIntegral_strip_eq_zero (hi.sub hi0) (M := 32 * C) fun R hR =>
    abs_integral_box_le (u := u) (fun i => ?_) (hc.sub (continuous_pointForm
      (contDiff_planeConnection.of_le (by simp)) _ _ _ _)) (fun p => ?_)
      (fun p => (pointTransgression_add_single h0 h1 p _ _ _).1)
      (fun p => congrArg Neg.neg (pointTransgression_add_single h0 h1 p _ _ _).2) hC hR
      fun p p0 p1 hp j hj => ?_
  · rw [integral_sub' hi hi0, sub_eq_zero] at hs
    refine hs.trans ?_
    simp only [e, pointForm_planeConnection]
    rw [integral_const_mul, integrableOn_density.2]
    ring
  · fin_cases i
    exacts [hu _ _ _, (hu _ _ _).neg, hu _ _ _, (hu _ _ _).neg]
  · have h := sum_fderiv_pointTransgression (p := p) hη0.contDiffAt hη2.contDiffAt (e 0) (e 1) (e 2)
      (e 3)
    rw [Fin.sum_univ_four]
    refine h.symm.trans ?_
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, fderiv_fun_neg,
      neg_apply]
    rfl
  · obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
    · exact hη p p0 p1 hp 3 (by decide)
    · exact (abs_neg _).trans_le (hη p p0 p1 hp 2 le_rfl)

end FurtherProofs.InstantonKnot
