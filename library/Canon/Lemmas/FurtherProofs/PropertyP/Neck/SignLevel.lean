/-
The levels of the flat connections with given signs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.TwistedDegree
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TrivialDegree
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckRotation
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SheetVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedDecay

/-!
# Levels of flat connections with given signs

On the product of a circle and a surface of genus two the level of the Chern-Simons functional at a
flat connection is a multiple of half the order of the group, and an odd one exactly if the third
sign is negative.

## Main results

* `FurtherProofs.PropertyP.IsNeckFrame.exists_chernSimons_eq`
-/

open scoped ContDiff ENNReal Manifold Quaternion Topology RealInnerProductSpace
open Set Manifold Real MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

section Model

variable {s : Fin 3 → ℤˣ} (T V : ℍ[ℝ])

/-- The density of the area which the axis of the lower turn sweeps. -/
def axisDensity (x : ℝ × ℂ) : ℝ :=
  ‖torusVector T V x‖⁻¹ ^ 3 * (π ^ 2 * (1 - (cos (π * x.1) * cos (π * x.2.im)) ^ 2))

variable {T V}

theorem axisDensity_mem (hT : ‖T‖ = 1) (hV : ‖V‖ = 1) (h : T * V = -(V * T)) (x : ℝ × ℂ) :
    axisDensity T V x ∈ Icc 0 (π ^ 2) := by
  have h1 := norm_torusVector_sq (x := x) hT hV h
  have h0 := sq_nonneg (cos (π * x.1) * cos (π * x.2.im))
  have h2 : 1 ≤ ‖torusVector T V x‖ := by nlinarith [norm_nonneg (torusVector T V x)]
  have h3 : (cos (π * x.1) * cos (π * x.2.im)) ^ 2 ≤ 1 := by
    rw [mul_pow]
    exact mul_le_one₀ (cos_sq_le_one _) (sq_nonneg _) (cos_sq_le_one _)
  have h4 : ‖torusVector T V x‖⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h2)
  have h5 : 0 ≤ π ^ 2 * (1 - (cos (π * x.1) * cos (π * x.2.im)) ^ 2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  refine ⟨mul_nonneg (by positivity) h5, (mul_le_of_le_one_left h5 h4).trans ?_⟩
  exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)

/-- The triple product of the lower turn. -/
theorem inner_lowerTurn_eq (hT : ‖T‖ = 1) (hV : ‖V‖ = 1) (h : T * V = -(V * T)) (x : ℝ × ℂ) :
    ⟪frameForm (lowerTurn T V s) x (1, 0),
      frameForm (lowerTurn T V s) x (0, 1) * frameForm (lowerTurn T V s) x (0, Complex.I)⟫ =
      -(signAngle (s 2) * turnDensity x.2.re * axisDensity T V x) := by
  rw [inner_frameForm_lowerTurn hT hV h, turnDensity, axisDensity]
  rcases Int.units_eq_one_or (s 2) with h1 | h1
  · simp [signAngle, h1]
  · rw [signAngle, if_neg (by rw [h1]; decide), one_mul, one_mul, one_mul]

end Model

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {G : Type*} [CommGroup G] [MulAction G N] {d d' : Fin 3 → G}
  {up low : ℝ × ℂ → N} {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x} {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {A : Fin 3 → N → ℍ[ℝ]}
  {s : Fin 3 → ℤˣ} {y : EuclideanSpace ℝ (Fin 3)}

section Integral

variable (ht : IsTwist e q) (h : IsNeckFrame he q d d' up low A s
  (fun x => upperTurn (q (d 0)) s x *
    ringTransfer (conjAction ht) d 1 (lowerTurn (q (d' 0)) (q (d' 2)) s) x)
  (fun x => ringTransfer (conjAction ht) d' 1 (upperTurn (q (d 0)) s) x *
    lowerTurn (q (d' 0)) (q (d' 2)) s x))
  (hN : IsGenusTwoNeck (𝓡 3) d d' up low) (hq : IsNeckTwist q d d')
  (hA : IsConnection (𝓡 3) q A)
include ht h hN hq hA

/-- The triple product vanishes off the translates of the box. -/
theorem exists_turnBox {z : N} (hz : tripleProduct A z ≠ 0) :
    ∃ γ : G, ∃ y ∈ turnBox, γ • low (sheetEquiv y) = z := by
  obtain ⟨γ, x, h1, h2, h3, h4⟩ := exists_smul_low_eq ht h hN hq hA hz
  refine ⟨γ, sheetEquiv.symm x, fun i => ?_, by rw [sheetEquiv.apply_symm_apply, h1]⟩
  fin_cases i
  exacts [h2, h3, h4]

omit hN hA in
/-- The form in the box. -/
theorem inner_turnBox (hy : y ∈ turnBox) : ⟪formPullback he low A (sheetEquiv y) (1, 0),
    formPullback he low A (sheetEquiv y) (0, 1) *
      formPullback he low A (sheetEquiv y) (0, Complex.I)⟫ =
    -(signAngle (s 2) * turnDensity (y 1) * axisDensity (q (d' 0)) (q (d' 2)) (sheetEquiv y)) := by
  rw [formPullback_eq_lowerTurn ht h (sheetEquiv_mem_sheet hy) fun m => ?_,
    inner_lowerTurn_eq (ht.norm_eq_one _) (ht.norm_eq_one _) hq.anticommute]
  · rfl
  · have h2 : y 1 ∈ Icc (3 / 8 : ℝ) (5 / 8) := hy 1
    show 3 / 8 ≤ |y 1 - m|
    rcases le_or_gt m 0 with h3 | h3
    · have h4 : (m : ℝ) ≤ 0 := by exact_mod_cast h3
      exact le_abs.2 (Or.inl (by linarith [h2.1]))
    · have h4 : (1 : ℝ) ≤ m := by exact_mod_cast h3
      exact le_abs.2 (Or.inr (by linarith [h2.2]))

/-- The triple product vanishes if the third sign is positive. -/
theorem tripleProduct_eq_zero (hs : s 2 = 1) (z : N) : tripleProduct A z = 0 := by
  by_contra hz
  obtain ⟨γ, y, hy, h1⟩ := exists_turnBox ht h hN hq hA hz
  refine hz ?_
  rw [← h1]
  rw [tripleProduct_smul ht hA, hN.isSheet_low.tripleProduct_eq (he := he) (fun i => (hA i).2.1)
    (sheetEquiv_mem_sheet hy), inner_turnBox ht h hq hy, hs]
  simp [signAngle]

variable [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [Fintype G]

/-- **The bound** for the integral. -/
theorem abs_integral_tripleProduct_le : |∫ z, tripleProduct A z ∂frameVolume e| ≤
    Fintype.card G * (π ^ 2 * (π / 2)) := by
  have h1 := hN.isSheet_low.lintegral_tripleProduct_le (he := he) ht hA isCompact_turnBox
    (fun y hy => sheetEquiv_mem_sheet hy) fun z hz => exists_turnBox ht h hN hq hA hz
  have h2 : ∀ y ∈ turnBox, ENNReal.ofReal |⟪formPullback he low A (sheetEquiv y) (1, 0),
      formPullback he low A (sheetEquiv y) (0, 1) *
        formPullback he low A (sheetEquiv y) (0, Complex.I)⟫| ≤
      ENNReal.ofReal (π ^ 2) * ENNReal.ofReal (turnDensity (y 1)) := fun y hy => by
    have h3 := axisDensity_mem (ht.norm_eq_one _) (ht.norm_eq_one _) hq.anticommute (sheetEquiv y)
    have h4 : y 1 ∈ Icc (3 / 8 : ℝ) (5 / 8) := hy 1
    have h5 := turnDensity_nonneg (r := y 1) ⟨by linarith [h4.1], by linarith [h4.2]⟩
    have h6 : |signAngle (s 2)| ≤ 1 := by
      unfold signAngle
      split_ifs <;> simp
    rw [← ENNReal.ofReal_mul (sq_nonneg _), inner_turnBox ht h hq hy, abs_neg, abs_mul,
      abs_mul, abs_of_nonneg h5, abs_of_nonneg h3.1, mul_comm (π ^ 2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (mul_le_of_le_one_left h5 h6) h3.2 h3.1 h5)
  have h3 : ∫⁻ y in turnBox, ENNReal.ofReal (π ^ 2) * ENNReal.ofReal (turnDensity (y 1)) =
      ENNReal.ofReal (π ^ 2) * ENNReal.ofReal (π / 2) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_turnBox (φ := fun r => ENNReal.ofReal (turnDensity r))
        continuous_turnDensity.measurable.ennreal_ofReal, lintegral_turnDensity]
  have h4 := h1.trans (mul_le_mul_right ((setLIntegral_mono'
    isCompact_turnBox.isClosed.measurableSet h2).trans_eq h3) _)
  have h5 := (enorm_integral_le_lintegral_enorm (μ := frameVolume e) (tripleProduct A)).trans_eq
    (lintegral_congr fun z => Real.enorm_eq_ofReal_abs _)
  have h6 := h5.trans h4
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)] at h6
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6

omit [Fintype G] in
/-- **The integral does not vanish** if the third sign is negative. -/
theorem integral_tripleProduct_ne_zero (hs : s 2 = -1) :
    ∫ z, tripleProduct A z ∂frameVolume e ≠ 0 := by
  have hsa : signAngle (s 2) = 1 := by rw [signAngle, if_neg (by rw [hs]; decide)]
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Icc (3 / 8 : ℝ) (5 / 8), turnDensity r ≠ 0 := by
    by_contra! h1
    have h2 := lintegral_turnDensity
    rw [setLIntegral_congr_fun measurableSet_Icc fun r hr => by rw [h1 r hr, ENNReal.ofReal_zero],
      lintegral_zero, eq_comm, ENNReal.ofReal_eq_zero] at h2
    linarith [pi_pos]
  set D : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
    coordinateBasis.det fun i => coordinateField low e i y
  set y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, r, 1 / 2]
  have hy₀ : y₀ ∈ turnBox := fun i => by
    fin_cases i
    exacts [by norm_num [y₀], hr, by norm_num [y₀]]
  have hD : ∀ y ∈ turnBox, D y ≠ 0 := fun y hy =>
    hN.isSheet_low.det_coordinateField_ne_zero he (sheetEquiv_mem_sheet hy)
  have hpos : ∀ y ∈ turnBox, 0 < D y₀ * D y := fun y hy => by
    by_contra! h1
    obtain ⟨z, hz, h2⟩ := convex_turnBox.isPreconnected.intermediate_value hy hy₀
      (f := fun y => D y₀ * D y) (continuousOn_const.mul ((continuousOn_det _
        fun i => hN.isSheet_low.continuousOn_coordinateField he i).mono
          fun y hy => sheetEquiv_mem_sheet hy)) ⟨h1, mul_self_nonneg _⟩
    exact mul_ne_zero (hD y₀ hy₀) (hD z hz) h2
  have hval : ∀ y ∈ turnBox, -D y₀ * tripleProduct A (low (sheetEquiv y)) = D y₀ * D y *
      (turnDensity (y 1) * axisDensity (q (d' 0)) (q (d' 2)) (sheetEquiv y)) := fun y hy => by
    rw [hN.isSheet_low.tripleProduct_eq (he := he) (fun i => (hA i).2.1) (sheetEquiv_mem_sheet hy),
      inner_turnBox ht h hq hy, hsa]
    ring
  have hnn : ∀ y ∈ turnBox, 0 ≤ turnDensity (y 1) *
      axisDensity (q (d' 0)) (q (d' 2)) (sheetEquiv y) := fun y hy => by
    have h4 : y 1 ∈ Icc (3 / 8 : ℝ) (5 / 8) := hy 1
    exact mul_nonneg (turnDensity_nonneg ⟨by linarith [h4.1], by linarith [h4.2]⟩)
      (axisDensity_mem (ht.norm_eq_one _) (ht.norm_eq_one _) hq.anticommute _).1
  have hc : Continuous fun z => -D y₀ * tripleProduct A z := by
    have h1 := fun i => (hA i).1.continuous
    exact continuous_const.mul ((h1 0).inner ((h1 1).mul (h1 2)))
  have := isOpenPosMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he
  have h1 := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := frameVolume e)
    (x := low (sheetEquiv y₀)) (HasCompactSupport.of_compactSpace _) (fun z => ?_) ?_
  · rw [integral_const_mul] at h1
    exact right_ne_zero_of_mul h1.ne'
  · by_cases hz : tripleProduct A z = 0
    · simp [hz]
    · obtain ⟨γ, y, hy, rfl⟩ := exists_turnBox ht h hN hq hA hz
      rw [tripleProduct_smul ht hA, hval y hy]
      exact mul_nonneg (hpos y hy).le (hnn y hy)
  · rw [hval y₀ hy₀]
    have h2 := torusVector_ne_zero (x := sheetEquiv y₀) (ht.norm_eq_one (d' 0))
      (ht.norm_eq_one (d' 2)) hq.anticommute
    have h3 : cos (π * (sheetEquiv y₀).1) = 0 := by
      rw [show (sheetEquiv y₀).1 = 1 / 2 from rfl, mul_one_div, cos_pi_div_two]
    refine mul_ne_zero (hpos y₀ hy₀).ne' (mul_ne_zero hr0 ?_)
    simp [axisDensity, h3, h2, pi_ne_zero]

end Integral

open InstantonFloer.Closed (OrientedFrame chernSimons gaugeDegree chernSimons_gaugeTransform)

variable [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [Finite G]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {g g' : ℝ × ℂ → ℍ[ℝ]}

/-- The level of a flat connection is a multiple of half the order of the group. -/
theorem IsTrivialisation.exists_chernSimons_eq {T : N → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (h : IsTrivialisation (𝓡 3) f.toFun q A univ T) (ht : IsTwist f.toFun q)
    (hA : IsConnection (𝓡 3) q A) : 2 * chernSimons f A = (π ^ 2)⁻¹ *
      ∫ z, tripleProduct A z ∂frameVolume f.toFun ∧
        ∃ k : ℤ, 2 * chernSimons f A = Nat.card G * k := by
  obtain ⟨u, hu, hut, -, huA⟩ := h.exists_mem_gaugeGroup (fun i => (hA i).2.1) ht.ne_zero
  have h1 := h.gaugeDegree_eq hA.closed hu huA
  have h2 := chernSimons_eq_of_starCurvature_eq_zero (f := f) (fun i => (hA i).2.1)
    (funext fun a => funext fun x => h.curvature_eq_zero f.isFrame (fun i => (hA i).1)
      (fun i => (hA i).2.1) (a + 1) (a + 2) x)
  obtain ⟨k, hk⟩ := exists_gaugeDegree_eq_card_mul ht (u := u) ⟨hu.1, hu.2, hut⟩
  refine ⟨?_, k, ?_⟩
  · rw [h2]
    simp only [tripleProduct]
    ring
  · rw [h2, ← hk, h1]

/-- **The levels of flat connections** with given signs. -/
theorem IsNeckFrame.exists_chernSimons_eq (hN : IsGenusTwoNeck (𝓡 3) d d' up low)
    (ht : IsTwist f.toFun q) (hq : IsNeckTwist q d d') (hA : IsConnection (𝓡 3) q A)
    (h : IsNeckFrame f.isFrame q d d' up low A s g g') :
    ∃ k : ℤ, 2 * chernSimons f A = Nat.card G * k ∧ (Odd k ↔ s 2 = -1) := by
  have := Fintype.ofFinite G
  obtain ⟨B, hB, h'⟩ := hN.exists_isNeckFrame_sign (he := f.isFrame) ht hq s
  obtain ⟨u, hu, huA⟩ := h.isGaugeEquivalent hN ht hA hB h'
  obtain ⟨T, hT, -, -⟩ := h'.exists_isTrivialisation hN ht hB
  obtain ⟨h1, k, hk⟩ := hT.exists_chernSimons_eq ht hB
  obtain ⟨m, hm⟩ := exists_gaugeDegree_eq_card_mul ht hu
  have h2 : chernSimons f B = chernSimons f A + Nat.card G * m := by
    rw [← huA, ← hm]
    exact chernSimons_gaugeTransform f hA.closed (mem_closed_gaugeGroup hu)
  have hc : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  refine ⟨k - 2 * m, by push_cast; linear_combination hk - 2 * h2, ?_⟩
  have h3 : Odd (k - 2 * m) ↔ Odd k := by
    rw [Int.odd_sub]
    simp
  rw [h3]
  rcases Int.units_eq_one_or (s 2) with hs | hs
  · have h4 : k = 0 := by
      have h5 : ∀ z, tripleProduct B z = 0 := tripleProduct_eq_zero ht h' hN hq hB hs
      simp only [h5, integral_zero, mul_zero] at h1
      rw [h1, eq_comm, mul_eq_zero] at hk
      exact_mod_cast hk.resolve_left hc.ne'
    simp [h4, hs]
  · have h4 := integral_tripleProduct_ne_zero ht h' hN hq hB hs
    have h5 := abs_integral_tripleProduct_le ht h' hN hq hB
    have h6 : k ≠ 0 := fun h => by
      rw [h1, h] at hk
      simp [h4, pi_ne_zero] at hk
    have h7 : |(k : ℝ)| < 2 := by
      have h8 : |(Nat.card G : ℝ) * k| ≤ Nat.card G * (π / 2) := by
        rw [← hk, h1, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity),
          Nat.card_eq_fintype_card]
        exact h5.trans_eq (by ring)
      rw [abs_mul, abs_of_pos hc] at h8
      linarith [le_of_mul_le_mul_left h8 hc, pi_lt_four]
    have h8 : |k| = 1 := by
      have h9 : |k| < 2 := by exact_mod_cast h7
      have := abs_pos.2 h6
      omega
    refine ⟨fun _ => hs, fun _ => ?_⟩
    rcases eq_or_eq_neg_of_abs_eq h8 with h9 | h9 <;> rw [h9] <;> decide

end FurtherProofs.PropertyP
