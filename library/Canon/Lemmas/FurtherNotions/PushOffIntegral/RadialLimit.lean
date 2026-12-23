/-
The part of degree two of `Z(K, K_ε)` for the round unknot with its radial framing stays away from
the framed Kontsevich integral.
-/
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.Kontsevich.FramedLift
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.FurtherNotions.PushOffIntegral.RadialCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The limit of `Z(K, K_ε)` for the radial framing of the round unknot

Let `K` be the round unknot with its radial framing.  The coefficient of the diagram of two crossing
chords in the part of degree two of `Z(K, K_ε)` is `-(16 π²)⁻¹` times the integral of a function that
is not negative.  This integral does not become small with `ε`: the heights at a distance of the
order of `ε` below the top of the circle contribute at least `9 / 2048`.  In the framed Kontsevich
integral of `K` the same coefficient is zero, for every framing number.  So `Z(K, K_ε)` does not
tend to the framed Kontsevich integral.

## Main results

* `Kontsevich.PushOff.coefficient_radialRound_two`: the coefficients in degree two.
* `Kontsevich.PushOff.le_integral_cross`: the lower bound.
* `Kontsevich.PushOff.exists_linearMap_le_norm`: a linear form on the chord diagrams that
  separates `Z(K, K_ε)` from the framed Kontsevich integral, uniformly in `ε`.
-/

open ChordDiagram MeasureTheory

noncomputable section

namespace Kontsevich.PushOff

/-! ### The coefficients of degree two -/

/-- The decreasing pairs of heights of the round circle. -/
def circleLevels : Set (Fin 2 → ℝ) :=
  {τ | τ 1 < τ 0 ∧ ∀ j, |τ j| < 1}

/-- Membership in `circleLevels`. -/
theorem mem_circleLevels {τ : Fin 2 → ℝ} : τ ∈ circleLevels ↔ τ 1 < τ 0 ∧ ∀ j, |τ j| < 1 :=
  Iff.of_eq Set.mem_ofPred_eq

/-- The decreasing pairs of heights of the round circle form a measurable set. -/
theorem measurableSet_circleLevels : MeasurableSet circleLevels := by
  unfold circleLevels
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
    (MeasurableSet.iInter fun j => measurableSet_lt (measurable_pi_apply j).norm measurable_const)

/-- The levels of degree two of the circle and its copy. -/
theorem mem_levels_radialRound_two {ε : ℝ} (hε : 0 < ε) (τ : Fin 2 → ℝ) :
    τ ∈ preliminaryFramedIntegral.levels radialRound ε 2 ↔
      τ 1 < τ 0 ∧ ∀ j, |τ j| < 1 + ε ∧ |τ j| ≠ 1 := by
  have hτ : StrictAnti τ ↔ τ 1 < τ 0 := by
    rw [Fin.strictAnti_iff_succ_lt, Fin.forall_fin_one]
    rfl
  unfold preliminaryFramedIntegral.levels
  simp only [Set.mem_ofPred_eq, isRegularLevel_radialRound_iff hε, hτ]

/-- The levels of degree two form a measurable set. -/
theorem measurableSet_levels_radialRound {ε : ℝ} (hε : 0 < ε) :
    MeasurableSet (preliminaryFramedIntegral.levels radialRound ε 2) := by
  have h : preliminaryFramedIntegral.levels radialRound ε 2 =
      {τ | τ 1 < τ 0} ∩ ⋂ j : Fin 2, ({τ | |τ j| < 1 + ε} ∩ {τ | |τ j| = 1}ᶜ) := by
    ext τ
    simp only [mem_levels_radialRound_two hε, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Set.mem_compl_iff, ne_eq]
  rw [h]
  have hj : ∀ j : Fin 2, Measurable fun τ : Fin 2 → ℝ => |τ j| := fun j =>
    (measurable_pi_apply j).norm
  exact (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
    (MeasurableSet.iInter fun j => (measurableSet_lt (hj j) measurable_const).inter
      (measurableSet_eq_fun (hj j) measurable_const).compl)

/-- The coefficient of a chord diagram in the part of degree two is a real integral over the
decreasing pairs of heights of the circle. -/
theorem coefficient_radialRound_two {ε : ℝ} (hε : 0 < ε) (D : OnCircles 1) :
    preliminaryFramedIntegral.coefficient radialRound ε 2 D =
      ((-(16 * Real.pi ^ 2)⁻¹ * ∫ τ in circleLevels,
        pairingCount ε D τ * (levelForm ε (τ 0) * levelForm ε (τ 1)) : ℝ) : ℂ) := by
  have hsub : circleLevels ⊆ preliminaryFramedIntegral.levels radialRound ε 2 := by
    intro τ hτ
    rw [mem_circleLevels] at hτ
    rw [mem_levels_radialRound_two hε]
    exact ⟨hτ.1, fun j => ⟨(hτ.2 j).trans (by linarith), (hτ.2 j).ne⟩⟩
  unfold preliminaryFramedIntegral.coefficient
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_levels_radialRound hε) hsub,
    setIntegral_congr_fun measurableSet_circleLevels
      fun τ hτ => finsum_pairings hε D (mem_circleLevels.1 hτ).2, integral_complex_ofReal]
  · push_cast
    rw [inv_pow, mul_pow, Complex.I_sq]
    ring
  · rintro τ ⟨hτ, hτ'⟩
    rw [mem_levels_radialRound_two hε] at hτ
    have hj : ∃ j, 1 < |τ j| := by
      by_contra hj
      push Not at hj
      exact hτ' (mem_circleLevels.2 ⟨hτ.1, fun j => lt_of_le_of_ne (hj j) (hτ.2 j).2⟩)
    obtain ⟨j, hj⟩ := hj
    have hempty : {P : Fin 2 → ℝ × ℝ |
        (∀ j, preliminaryFramedIntegral.IsPair radialRound ε (τ j) (P j)) ∧
          preliminaryFramedIntegral.diagram P = D} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun P hP => ?_
      rw [Set.mem_ofPred_eq] at hP
      obtain ⟨-, -, h, -⟩ := hP.1 j
      rw [height_radialRound] at h
      rw [← h] at hj
      exact absurd (Real.abs_sin_le_one _) (not_le.2 hj)
    rw [hempty, finsum_mem_empty]

/-! ### Integrability -/

/-- The weight of a level is integrable over the heights of the circle. -/
theorem integrableOn_levelForm {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (levelForm ε) (Set.Ioo (-1 : ℝ) 1) := by
  have hc : ContinuousOn (fun t : ℝ => t / √((1 + ε) ^ 2 - t ^ 2)) (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    refine continuousOn_id.div (by fun_prop) fun t ht => (Real.sqrt_pos.2 ?_).ne'
    nlinarith [ht.1, ht.2]
  have h := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul hc
  rw [intervalIntegrable_iff, Set.uIoc_of_le (by norm_num)] at h
  refine (h.mono_set Set.Ioo_subset_Ioc_self).congr_fun (fun t _ => ?_) measurableSet_Ioo
  show t / √((1 + ε) ^ 2 - t ^ 2) * √(1 - t ^ 2)⁻¹ = levelForm ε t
  unfold levelForm
  rw [Real.sqrt_inv, ← div_eq_mul_inv, div_div, mul_comm]

/-- The weight of a level depends measurably on the level. -/
theorem measurable_levelForm (ε : ℝ) : Measurable (levelForm ε) := by
  unfold levelForm
  fun_prop

/-- The coordinates of the points of a level depend measurably on the level. -/
theorem measurable_foot (b : Bool) : Measurable (foot b) := by
  cases b
  · exact measurable_const.sub Real.measurable_arcsin
  · exact Measurable.ite measurableSet_Ici Real.measurable_arcsin
      (measurable_const.add Real.measurable_arcsin)

/-- The number of pairings with a given diagram depends measurably on the levels. -/
theorem measurable_pairingCount (ε : ℝ) (D : OnCircles 1) : Measurable (pairingCount ε D) := by
  classical
  unfold pairingCount
  refine Finset.measurable_sum _ fun b _ => Measurable.ite ?_ measurable_const measurable_const
  refine measurableSet_ofEndpoints_eq (e := fun (τ : Fin 2 → ℝ) j s =>
    bif s then (levelPair ε (τ j) (b j)).2 else (levelPair ε (τ j) (b j)).1) (fun j s => ?_) D
  cases s
  · exact (measurable_foot _).comp (measurable_pi_apply j)
  · exact (measurable_foot _).comp ((measurable_pi_apply j).div_const _)

/-- The number of pairings is at most sixteen. -/
theorem abs_pairingCount_le (ε : ℝ) (D : OnCircles 1) (τ : Fin 2 → ℝ) :
    |pairingCount ε D τ| ≤ 16 := by
  classical
  have hcard : (Finset.univ : Finset (Fin 2 → Bool × Bool)).card = 16 := by simp
  unfold pairingCount
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ 1 fun x _ => ?_).trans (by rw [hcard]; norm_num))
  split_ifs <;> norm_num

/-- The integrand of degree two is integrable. -/
theorem integrableOn_pairingCount {ε : ℝ} (hε : 0 < ε) (D : OnCircles 1) :
    IntegrableOn (fun τ => pairingCount ε D τ * (levelForm ε (τ 0) * levelForm ε (τ 1)))
      circleLevels := by
  have h : Integrable fun τ : Fin 2 → ℝ =>
      ∏ j, (Set.Ioo (-1 : ℝ) 1).indicator (levelForm ε) (τ j) :=
    Integrable.fintype_prod fun _ =>
      (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_levelForm hε)
  have hm : Measurable fun τ : Fin 2 → ℝ =>
      pairingCount ε D τ * (levelForm ε (τ 0) * levelForm ε (τ 1)) :=
    (measurable_pairingCount ε D).mul (((measurable_levelForm ε).comp (measurable_pi_apply 0)).mul
      ((measurable_levelForm ε).comp (measurable_pi_apply 1)))
  refine Integrable.mono' (h.norm.const_mul 16).integrableOn hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_circleLevels).2 (ae_of_all _ fun τ hτ => ?_))
  have hτ' : ∀ j, τ j ∈ Set.Ioo (-1 : ℝ) 1 := fun j => abs_lt.1 ((mem_circleLevels.1 hτ).2 j)
  rw [Fin.prod_univ_two, Set.indicator_of_mem (hτ' 0), Set.indicator_of_mem (hτ' 1), norm_mul]
  gcongr
  exact abs_pairingCount_le ε D τ

/-! ### The lower bound -/

/-- The number of pairings is not negative. -/
theorem pairingCount_nonneg (ε : ℝ) (D : OnCircles 1) (τ : Fin 2 → ℝ) :
    0 ≤ pairingCount ε D τ :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- The integrand of the diagram of two crossing chords is not negative. -/
theorem cross_integrand_nonneg {ε : ℝ} (hε : 0 < ε) {τ : Fin 2 → ℝ} (hτ : τ ∈ circleLevels) :
    0 ≤ pairingCount ε cross τ * (levelForm ε (τ 0) * levelForm ε (τ 1)) := by
  rw [mem_circleLevels] at hτ
  have hpos : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ levelForm ε t := fun h =>
    div_nonneg h (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hneg : ∀ {t : ℝ}, t ≤ 0 → levelForm ε t ≤ 0 := fun h =>
    div_nonpos_of_nonpos_of_nonneg h (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rcases le_or_gt 0 (τ 1) with h1 | h1
  · exact mul_nonneg (pairingCount_nonneg ..) (mul_nonneg (hpos (h1.trans hτ.1.le)) (hpos h1))
  · rcases le_or_gt (τ 0) 0 with h0 | h0
    · exact mul_nonneg (pairingCount_nonneg ..)
        (mul_nonneg_of_nonpos_of_nonpos (hneg h0) (hneg h1.le))
    · rw [pairingCount_eq_zero hε hτ.2 h0 h1, zero_mul]

/-- The weight of a level at a distance between `ε / 2` and `5 ε / 4` below the top of the circle
is at least `3 / (16 ε)`. -/
theorem le_levelForm {ε t : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 5) (h1 : 1 - 5 / 4 * ε < t)
    (h2 : t < 1 - ε / 2) : 3 / (16 * ε) ≤ levelForm ε t := by
  have c1 : 1 - t ^ 2 ≤ 5 / 2 * ε := by nlinarith
  have c2 : (1 + ε) ^ 2 - t ^ 2 ≤ 5 * ε := by nlinarith
  have c3 : 0 < 1 - t ^ 2 := by nlinarith
  have c4 : 0 < (1 + ε) ^ 2 - t ^ 2 := by nlinarith
  have hP : √(1 - t ^ 2) * √((1 + ε) ^ 2 - t ^ 2) ≤ 4 * ε := by
    rw [← Real.sqrt_mul c3.le]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc (1 - t ^ 2) * ((1 + ε) ^ 2 - t ^ 2) ≤ (5 / 2 * ε) * (5 * ε) := by gcongr
      _ ≤ (4 * ε) ^ 2 := by nlinarith [sq_nonneg ε]
  unfold levelForm
  rw [div_le_div_iff₀ (by positivity) (mul_pos (Real.sqrt_pos.2 c3) (Real.sqrt_pos.2 c4))]
  nlinarith

/-- The integral of the diagram of two crossing chords does not become small with `ε`. -/
theorem le_integral_cross {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 5) :
    9 / 2048 ≤ ∫ τ in circleLevels,
      pairingCount ε cross τ * (levelForm ε (τ 0) * levelForm ε (τ 1)) := by
  set a : Fin 2 → ℝ := ![1 - ε, 1 - 5 / 4 * ε]
  set b : Fin 2 → ℝ := ![1 - ε / 2, 1 - ε]
  have hab : a ≤ b := Fin.forall_fin_two.2
    ⟨by show 1 - ε ≤ 1 - ε / 2; linarith, by show 1 - 5 / 4 * ε ≤ 1 - ε; linarith⟩
  have hR : ∀ τ ∈ Set.univ.pi fun j => Set.Ioo (a j) (b j), τ ∈ circleLevels ∧
      (3 / (16 * ε)) ^ 2 ≤ pairingCount ε cross τ * (levelForm ε (τ 0) * levelForm ε (τ 1)) := by
    intro τ hτ
    have h0 : 1 - ε < τ 0 ∧ τ 0 < 1 - ε / 2 := hτ 0 (Set.mem_univ _)
    have h1 : 1 - 5 / 4 * ε < τ 1 ∧ τ 1 < 1 - ε := hτ 1 (Set.mem_univ _)
    have hL : τ ∈ circleLevels := mem_circleLevels.2 ⟨h1.2.trans h0.1, Fin.forall_fin_two.2
      ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩⟩
    have w0 := le_levelForm hε hε' (by linarith : 1 - 5 / 4 * ε < τ 0) h0.2
    have w1 := le_levelForm hε hε' h1.1 (by linarith : τ 1 < 1 - ε / 2)
    have hn := one_le_pairingCount hε (mem_circleLevels.1 hL).2 (by linarith) (h1.2.trans h0.1)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
    have w : (3 / (16 * ε)) ^ 2 ≤ levelForm ε (τ 0) * levelForm ε (τ 1) := by
      rw [sq]
      exact mul_le_mul w0 w1 (by positivity) (le_trans (by positivity) w0)
    exact ⟨hL, w.trans (le_mul_of_one_le_left (le_trans (by positivity) w) hn)⟩
  have hsub : (Set.univ.pi fun j => Set.Ioo (a j) (b j)) ⊆ circleLevels := fun τ hτ => (hR τ hτ).1
  have hint := integrableOn_pairingCount hε cross
  have hmeas : MeasurableSet (Set.univ.pi fun j => Set.Ioo (a j) (b j)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hvol : (volume : Measure (Fin 2 → ℝ)).real (Set.univ.pi fun j => Set.Ioo (a j) (b j)) =
      ε ^ 2 / 8 := by
    rw [Measure.real, Real.volume_pi_Ioo_toReal hab, Fin.prod_univ_two]
    show (1 - ε / 2 - (1 - ε)) * (1 - ε - (1 - 5 / 4 * ε)) = _
    ring
  calc (9 / 2048 : ℝ) = (3 / (16 * ε)) ^ 2 * (ε ^ 2 / 8) := by
        field_simp
        norm_num
    _ ≤ ∫ τ in Set.univ.pi fun j => Set.Ioo (a j) (b j),
          pairingCount ε cross τ * (levelForm ε (τ 0) * levelForm ε (τ 1)) := by
        rw [← hvol]
        exact setIntegral_ge_of_const_le_real hmeas
          (by rw [Real.volume_pi_Ioo]; exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
          (fun τ hτ => (hR τ hτ).2) (hint.mono_set hsub)
    _ ≤ _ := setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_circleLevels).2
          (ae_of_all _ fun τ hτ => cross_integrand_nonneg hε hτ)) hsub.eventuallyLE

/-! ### The linear form that separates the two series -/

/-- The framed Kontsevich integral of the round unknot is `exp (w Θ / 2)`. -/
theorem framedIntegral_roundUnknot (w : Fin 1 → ℤ) :
    framedIntegral roundUnknot w = framedIntegral.expTheta ((w 0 : ℂ) / 2) := by
  rw [framedIntegral_eq_mul, Invariance.integral_roundUnknot, framedIntegral.toFramed_one, one_mul]

/-- The linear form that reads off the coefficient of two crossing chords separates the part of
degree two of `Z(K, K_ε)`, for the radial framing of the round unknot, from that of the framed
Kontsevich integral, uniformly in `ε` and whatever the framing number. -/
theorem exists_linearMap_le_norm :
    ∃ φ : Space ℂ 1 →ₗ[ℂ] ℂ, (∀ w, φ (framedIntegral roundUnknot w 2) = 0) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 5 →
        9 / (32768 * Real.pi ^ 2) ≤ ‖φ (preliminaryFramedIntegral radialRound ε 2)‖ := by
  obtain ⟨ψ, hψ⟩ := ReducedSpace.exists_linearMap_cross ℂ (0 : Fin 1)
  set φ : Space ℂ 1 →ₗ[ℂ] ℂ := ψ ∘ₗ Space.toReduced ℂ 1 with hφ'
  have hφ : ∀ (w : Fin 1 → List ℕ) (h : IsCode w), φ (Space.of ℂ (OnCircles.mk w h)) =
      if (∀ c', c' ≠ 0 → w c' = []) ∧ isCross (w 0) = true then 1 else 0 := fun w h => by
    rw [hφ', LinearMap.comp_apply, Space.toReduced_of, hψ]
  have hc : φ (Space.of ℂ cross) = 1 := (hφ _ _).trans (if_pos (by decide))
  have hp : ∀ D : OnCircles 1, D.order = 2 → D ≠ cross → φ (Space.of ℂ D) = 0 := by
    have key : ∀ D ∈ OnCircles.ofOrder 1 2,
        D = cross ∨ D = OnCircles.mk ![[0, 0, 1, 1]] (by decide) := by decide
    intro D hD hne
    rcases key D (OnCircles.mem_ofOrder.2 hD) with h | h
    · exact absurd h hne
    · rw [h]
      exact (hφ _ _).trans (if_neg (by decide))
  refine ⟨φ, fun w => ?_, fun ε hε hε' => ?_⟩
  · rw [framedIntegral_roundUnknot]
    change φ (_ • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ 2) = 0
    rw [map_smul, hφ', LinearMap.comp_apply, Space.toReduced_theta_pow ℂ two_ne_zero, map_zero,
      smul_zero]
  · have h := le_integral_cross hε hε'
    have hterm : φ (preliminaryFramedIntegral radialRound ε 2) =
        preliminaryFramedIntegral.coefficient radialRound ε 2 cross := by
      change φ (preliminaryFramedIntegral.term radialRound ε 2) = _
      have hs : preliminaryFramedIntegral.term radialRound ε 2 = ∑ D ∈ OnCircles.ofOrder 1 2,
          preliminaryFramedIntegral.coefficient radialRound ε 2 D • Space.of ℂ D := by
        rw [← finsum_mem_coe_finset]
        unfold preliminaryFramedIntegral.term
        simp only [Finset.mem_coe, OnCircles.mem_ofOrder]
      rw [hs, map_sum, Finset.sum_eq_single cross, map_smul, hc, smul_eq_mul, mul_one]
      · intro D hD hne
        rw [map_smul, hp D (OnCircles.mem_ofOrder.1 hD) hne, smul_zero]
      · intro h
        exact absurd (OnCircles.mem_ofOrder.2 (by decide)) h
    rw [hterm, coefficient_radialRound_two hε, Complex.norm_real, norm_mul, norm_neg, norm_inv,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 16 * Real.pi ^ 2),
      Real.norm_of_nonneg (by linarith)]
    calc 9 / (32768 * Real.pi ^ 2) = (16 * Real.pi ^ 2)⁻¹ * (9 / 2048) := by
          field_simp
          norm_num
      _ ≤ _ := by gcongr

end Kontsevich.PushOff

end
