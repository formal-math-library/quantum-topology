/-
Right-hand sides inserted at an end and carried by the turn.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Flip
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceTarget
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.EndNear
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Potential
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndBlocks

/-!
# The turn on right-hand sides inserted at an end

A right-hand side of the strip, inserted late in the lower end of the dual height at the time
`k - 2 T` and carried by the turn, is nearly the half turned one, with the opposite sign, inserted
in the upper end of the height `k` at the time `2 T`.

## Main results

* `FloerTheory.RectangleSigns.exists_norm_turned_cutE_sub_le`: for all right-hand sides.
* `FloerTheory.RectangleSigns.exists_norm_turned_cutE_flip_le`: for the decaying ones.
-/

open Complex Set MeasureTheory Filter
open HeegaardFloer (strip)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs
open FloerAnalysis.StripTurn (turn negTurnValue)
open scoped Real ENNReal Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {k : ℝ}

/-- The action of a complex number near `-1` for `i` is nearly the opposite. -/
theorem norm_conjAction_add_le (c : ℂ) (v v' : Fin d → ℂ) :
    ‖conjAction (Gauge.mulI d) c v + v'‖ ≤
      ‖c + 1‖ * (1 + ‖Gauge.mulI d‖) * ‖v‖ + ‖v' - v‖ := by
  have h : conjAction (Gauge.mulI d) c v + v' =
      conjAction (Gauge.mulI d) (c + 1) v + (v' - v) := by
    simp only [conjAction_apply, add_re, add_im, one_re, one_im, add_zero]
    module
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (((conjAction (Gauge.mulI d) (c + 1)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_conjAction_le _ _) (norm_nonneg _))) le_rfl)

/-- At a point the turned insertion of a function late in the lower end and that of the half
turned one late in the upper end cancel up to a window. -/
theorem norm_turned_insert_le {φ : ℝ × ℝ → Fin d → ℂ} {r B b ε L T : ℝ} (hk : 0 < k)
    (hr : 0 ≤ r) (hzero : ∀ q : ℝ × ℝ, r < |q.2| → φ q = 0) (hB : ∀ q, ‖φ q‖ ≤ B) (hε : 0 ≤ ε)
    (hmod : ∀ q q' : ℝ × ℝ, ‖q - q'‖ ≤ b → ‖φ q' - φ q‖ ≤ ε / 2) (hb : b ≤ 1)
    (hbB : b * (1 + ‖Gauge.mulI d‖) * B ≤ ε / 2) {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip ({0, k} : Finset ℝ))
    (hnear : L ≤ x.2 → ‖holoMap (turnStrip k) x - (1 - x.1, k - x.2)‖ ≤ b ∧
      ‖turnDeriv k (equivRealProdCLM.symm x) + 1‖ ≤ b)
    (hT : 4 ≤ T) (hT' : 4 ≤ T - k / 2) (hTL : 2 * |L| + 3 * r + 3 * k + 12 ≤ T) :
    ‖conjAction (Gauge.mulI d) (turnDeriv k (equivRealProdCLM.symm x))
        (sideCut (-1) (T - k / 2) (T - k / 2) true (holoMap (turnStrip k) x).2 •
          φ (moveTime (sideShift (-1) (T - k / 2)) (holoMap (turnStrip k) x))) +
      sideCut 1 T T true x.2 • φ (turn (moveTime (sideShift 1 T) x))‖ ≤
      ε * ‖sideCut 1 T T true x.2 • (Icc (0 : ℝ) 1 ×ˢ Icc (-(r + 2)) (r + 2)).indicator
        (fun _ (_ : Fin d) => (1 : ℂ)) (moveTime (sideShift 1 T) x)‖ := by
  set y := holoMap (turnStrip k) x
  set c := turnDeriv k (equivRealProdCLM.symm x)
  set q := moveTime (sideShift (-1) (T - k / 2)) y with hq
  have hq₀ : turn (moveTime (sideShift 1 T) x) = (1 - x.1, 2 * T - x.2) := by
    simp [StripTurn.turn_apply, moveTime, sideShift]
  have hq2 : q.2 = y.2 + 2 * T - k := by
    simp [q, moveTime, sideShift]
    ring
  rw [hq₀]
  have hr0 := mul_nonneg hε (norm_nonneg (sideCut 1 T T true x.2 •
    (Icc (0 : ℝ) 1 ×ˢ Icc (-(r + 2)) (r + 2)).indicator (fun _ (_ : Fin d) => (1 : ℂ))
      (moveTime (sideShift 1 T) x)))
  have hy₂ := sub_one_le_turnStrip_snd hx
  have hL := le_abs_self L
  have hL₀ := abs_nonneg L
  rcases lt_or_ge x.2 L with hxL | hxL
  · have e₁ : sideCut (-1) (T - k / 2) (T - k / 2) true y.2 • φ q = 0 := by
      by_cases hP : sideCut (-1) (T - k / 2) (T - k / 2) true y.2 = 0
      · rw [hP, zero_smul]
      have h' := (side_support (σ := -1) hT').2.1 hP
      rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h'
      rcases le_total 0 (k - x.2) with hs | hs
      · rw [min_eq_left hs] at hy₂; linarith
      · rw [min_eq_right hs] at hy₂; linarith
    have e₂ : φ (1 - x.1, 2 * T - x.2) = 0 :=
      hzero _ (lt_of_lt_of_le (by linarith) (le_abs_self _))
    rw [e₁, e₂, map_zero, smul_zero, add_zero, norm_zero]
    exact hr0
  obtain ⟨hy, hc⟩ := hnear hxL
  have hy2 : |y.2 - (k - x.2)| ≤ b := le_trans (norm_snd_le (y - (1 - x.1, k - x.2))) hy
  by_cases hwin : r + 2 < |2 * T - x.2|
  · have e₁ : φ q = 0 := hzero _ (by
      rw [hq2]
      have h := abs_sub_abs_le_abs_sub (2 * T - x.2) (y.2 + 2 * T - k)
      rw [show 2 * T - x.2 - (y.2 + 2 * T - k) = -(y.2 - (k - x.2)) by ring, abs_neg] at h
      linarith)
    have e₂ : φ (1 - x.1, 2 * T - x.2) = 0 := hzero _ (by dsimp only; linarith)
    rw [e₁, e₂, smul_zero, smul_zero, map_zero, add_zero, norm_zero]
    exact hr0
  rw [not_lt, abs_le] at hwin
  rw [abs_le] at hy2
  have hP : sideCut (-1) (T - k / 2) (T - k / 2) true y.2 = 1 :=
    (side_of_gt (σ := -1) hT' (by push_cast; linarith)).2.1
  have hQ : sideCut 1 T T true x.2 = 1 := (side_of_gt (σ := 1) hT (by push_cast; linarith)).2.1
  have hmem : moveTime (sideShift 1 T) x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(r + 2)) (r + 2) := by
    refine ⟨by simpa [moveTime] using hx.1.1, ?_⟩
    simp only [moveTime, sideShift, Units.val_one, Int.cast_one, one_mul, mem_Icc]
    constructor <;> linarith
  rw [indicator_of_mem hmem, hP, hQ, one_smul, one_smul, one_smul]
  suffices hn : ‖conjAction (Gauge.mulI d) c (φ q) + φ (1 - x.1, 2 * T - x.2)‖ ≤ ε by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine ((norm_le_pi_norm _ i).trans hn).trans (le_mul_of_one_le_right hε ?_)
    exact le_of_eq_of_le norm_one.symm (norm_le_pi_norm (fun _ : Fin d => (1 : ℂ)) i)
  refine (norm_conjAction_add_le c (φ q) _).trans ?_
  have hd : ‖q - (1 - x.1, 2 * T - x.2)‖ ≤ b := by
    rw [show q - (1 - x.1, 2 * T - x.2) = y - (1 - x.1, k - x.2) by
      refine Prod.ext (by simp [q, moveTime]) ?_
      simp only [Prod.snd_sub, hq2]
      ring]
    exact hy
  have h1 : ‖c + 1‖ * (1 + ‖Gauge.mulI d‖) * ‖φ q‖ ≤ b * (1 + ‖Gauge.mulI d‖) * B :=
    mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) (hB _) (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans hc) (by positivity))
  linarith [hmod _ _ hd]

/-- **Continuous compactly supported right-hand sides under the turn.** -/
theorem exists_norm_turned_cutE_sub_le_of_compact (hk : 1 / 5 ≤ k)
    (hk' : 1 / 5 ≤ dualHeight k) {φ : ℝ × ℝ → Fin d → ℂ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) {v : Lp (Fin d → ℂ) 4 (volume.restrict strip)}
    (hv : v =ᵐ[volume.restrict strip] φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, ∀ T ≥ L, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, k} : Finset ℝ) T) (hT' : 4 ≤ T - k / 2)
      (hF' : IsFarBelow ({0, dualHeight k} : Finset ℝ) (T - k / 2)),
      ‖turnTarget (pos_of_fifth_le hk)
          ((endPatching d 4 (-1) (isSpaced_pair hk') le_rfl hT' hF').cutE' (stripTargetEquiv v)) -
        (endPatching d 4 1 (isSpaced_pair hk) le_rfl hT hF).cutE'
          (stripTargetEquiv (negTurnValue d 4 v))‖ ≤ δ := by
  have hk0 := pos_of_fifth_le hk
  obtain ⟨ρ, hρ⟩ := hφs.isCompact.isBounded.subset_closedBall 0
  have hzero : ∀ q : ℝ × ℝ, max ρ 0 < |q.2| → φ q = 0 := fun q hq => by
    refine image_eq_zero_of_notMem_tsupport fun hm => ?_
    have := hρ hm
    rw [mem_closedBall_zero_iff] at this
    linarith [le_max_left ρ 0, (Real.norm_eq_abs q.2).symm.trans_le (norm_snd_le q)]
  set r := max ρ 0
  have hr : (0 : ℝ) ≤ r := le_max_right _ _
  obtain ⟨B, hB⟩ := hφ.bounded_above_of_compact_support hφs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set W : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(r + 2)) (r + 2)
  have hWf : puncturedMeasure (∅ : Finset ℝ) W ≠ ⊤ := by
    rw [puncturedMeasure_empty]
    exact ((Measure.restrict_apply_le _ _).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  set Θ : Lp (Fin d → ℂ) 4 (puncturedMeasure (∅ : Finset ℝ)) := indicatorConstLp 4
    (measurableSet_Icc.prod measurableSet_Icc) hWf (fun _ : Fin d => (1 : ℂ))
  set N : ℝ := (1 + 9 * ((({0, k} : Finset ℝ).card : ℕ) : ℝ)) ^ 2
  set ε := δ / (N * ‖Θ‖ + 1)
  have hN : 0 ≤ N := sq_nonneg _
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨a, ha, hau⟩ := Metric.uniformContinuous_iff.1
    (hφ.uniformContinuous_of_tendsto_cocompact (x := 0) hφs.is_zero_at_infty) (ε / 2)
    (half_pos hε)
  set b := min (min 1 (a / 2)) (ε / (2 * ((1 + ‖Gauge.mulI d‖) * B + 1)))
  have hb : 0 < b := lt_min (lt_min one_pos (half_pos ha)) (by positivity)
  have hb1 : b ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hba : b < a := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self ha)
  have hbB : b * (1 + ‖Gauge.mulI d‖) * B ≤ ε / 2 := by
    have h := min_le_right (min 1 (a / 2)) (ε / (2 * ((1 + ‖Gauge.mulI d‖) * B + 1)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith [hb.le]
  obtain ⟨L, hL⟩ := exists_turnStrip_near hk0 hb
  refine ⟨2 * |L| + 3 * r + 3 * k + 12, fun T hTL hT hF hT' hF' => ?_⟩
  have hL' := le_abs_self L
  have hTT := isWeightChange_turnStrip hk0
  have hτd : sideShift (-1) (T - k / 2) = k - 2 * T := by simp [sideShift]; ring
  have hτk : sideShift 1 T = 2 * T := by simp [sideShift]
  show ‖turnTarget hk0 (shiftValue (isShiftCut_endCut_strip (σ := -1) le_rfl hT' hF')
    (stripTargetEquiv v)) - shiftValue (isShiftCut_endCut_strip (σ := 1) le_rfl hT hF)
      (stripTargetEquiv (negTurnValue d 4 v))‖ ≤ δ
  set hd := isShiftCut_endCut_strip (σ := -1) le_rfl hT' hF'
  set hu := isShiftCut_endCut_strip (σ := 1) le_rfl hT hF
  refine le_trans (Lp.norm_le_mul_norm_of_ae_le_mul (c := ε) (g := shiftValue hu Θ) ?_) ?_
  swap
  · calc ε * ‖shiftValue hu Θ‖ ≤ ε * (N * ‖Θ‖) :=
        mul_le_mul_of_nonneg_left (norm_endShift_le hu (by simp) le_rfl Θ) hε.le
      _ ≤ ε * (N * ‖Θ‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = δ := div_mul_cancel₀ _ (by positivity)
  have hv' : stripTargetEquiv v =ᵐ[puncturedMeasure (∅ : Finset ℝ)] φ :=
    (coeFn_stripTargetEquiv v).trans (ae_empty_iff.2 hv)
  have hw : stripTargetEquiv (negTurnValue d 4 v) =ᵐ[puncturedMeasure (∅ : Finset ℝ)]
      fun q => -φ (turn q) := by
    refine (coeFn_stripTargetEquiv _).trans (ae_empty_iff.2 ?_)
    exact (StripTurn.negTurnValue_ae_eq v).trans
      ((StripTurn.measurePreserving_turn.quasiMeasurePreserving.ae_eq_comp hv).fun_comp Neg.neg)
  filter_upwards [Lp.coeFn_sub (turnTarget hk0 (shiftValue hd (stripTargetEquiv v)))
      (shiftValue hu (stripTargetEquiv (negTurnValue d 4 v))),
    coeFn_changeFields hTT (A := fun _ => Gauge.mulI d) (mulI_field_props d).1
      (shiftValue hd (stripTargetEquiv v)),
    hTT.ae_comp (coeFn_shiftValue_smul hd (stripTargetEquiv v)),
    hTT.ae_comp (ae_moveTime hv' ({0, dualHeight k} : Finset ℝ) (sideShift (-1) (T - k / 2))),
    coeFn_shiftValue_smul hu (stripTargetEquiv (negTurnValue d 4 v)),
    ae_moveTime hw ({0, k} : Finset ℝ) (sideShift 1 T),
    coeFn_shiftValue_smul hu Θ,
    ae_moveTime (indicatorConstLp_coeFn (p := 4)
      (hs := measurableSet_Icc.prod measurableSet_Icc) (hμs := hWf)
      (c := fun _ : Fin d => (1 : ℂ)))
      ({0, k} : Finset ℝ) (sideShift 1 T),
    ae_mem_puncturedStrip ({0, k} : Finset ℝ)] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hx
  rw [h₁, Pi.sub_apply, turnTarget, turnFields, ContinuousLinearEquiv.equivOfInverse_apply, h₂, h₃,
    h₄, h₅, h₆, h₇, h₈]
  have key := norm_turned_insert_le hk0 hr hzero hB hε.le
    (fun q q' h => by
      rw [← dist_eq_norm]
      exact (hau (by rw [dist_comm, dist_eq_norm]; linarith)).le)
    hb1 hbB hx (fun h => hL x hx h) hT hT' hTL
  set y := holoMap (turnStrip k) x
  set c := turnDeriv k (equivRealProdCLM.symm x)
  set P := sideCut (-1) (T - k / 2) (T - k / 2) true y.2
  set Q := sideCut 1 T T true x.2
  set u := φ (moveTime (sideShift (-1) (T - k / 2)) y)
  set u₀ := φ (turn (moveTime (sideShift 1 T) x))
  have hσ : unscale ({0, dualHeight k} : Finset ℝ) y * scale ({0, dualHeight k} : Finset ℝ) y = 1 :=
    (mul_comm _ _).trans (scale_spec _ _).2.2
  have hr₀ : ∀ (C : Finset ℝ) (τ : ℝ) (z : ℝ × ℝ),
      Punctured.scaleRatio (∅ : Finset ℝ) C τ z = scale C z := fun C τ z => by
    simp [Punctured.scaleRatio, unscale, puncturedDensity]
  simp only [hr₀]
  rw [show conjAction (Gauge.mulI d)
      (changeFactor ({0, k} : Finset ℝ) {0, dualHeight k} (turnStrip k) (turnDeriv k) x)
      (P • scale ({0, dualHeight k} : Finset ℝ) y • u) -
      Q • scale ({0, k} : Finset ℝ) x • -u₀ =
      scale ({0, k} : Finset ℝ) x • (conjAction (Gauge.mulI d) c (P • u) + Q • u₀) by
    simp only [changeFactor, conjAction_apply, map_smul, mul_re, mul_im, ofReal_re, ofReal_im,
      mul_zero, sub_zero, zero_add]
    match_scalars <;>
      first
      | ring1
      | linear_combination (scale ({0, k} : Finset ℝ) x * c.re * P) * hσ
      | linear_combination (-(scale ({0, k} : Finset ℝ) x * c.im * P)) * hσ]
  have hsc := (scale_spec ({0, k} : Finset ℝ) x).1
  rw [norm_smul, smul_comm Q, norm_smul, Real.norm_of_nonneg hsc.le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left key hsc.le

/-- **Right-hand sides of the strip under the turn.** -/
theorem exists_norm_turned_cutE_sub_le (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k)
    (v : Lp (Fin d → ℂ) 4 (volume.restrict strip)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, ∀ T ≥ L, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, k} : Finset ℝ) T) (hT' : 4 ≤ T - k / 2)
      (hF' : IsFarBelow ({0, dualHeight k} : Finset ℝ) (T - k / 2)),
      ‖turnTarget (pos_of_fifth_le hk)
          ((endPatching d 4 (-1) (isSpaced_pair hk') le_rfl hT' hF').cutE' (stripTargetEquiv v)) -
        (endPatching d 4 1 (isSpaced_pair hk) le_rfl hT hF).cutE'
          (stripTargetEquiv (negTurnValue d 4 v))‖ ≤ δ := by
  set N : ℝ := (1 + 9 * ((({0, k} : Finset ℝ).card : ℕ) : ℝ)) ^ 2
  set N' : ℝ := (1 + 9 * ((({0, dualHeight k} : Finset ℝ).card : ℕ) : ℝ)) ^ 2
  have hN : 0 ≤ N := sq_nonneg _
  have hN' : 0 ≤ N' := sq_nonneg _
  set M₁ : ℝ := ‖(turnTarget (d := d) (pos_of_fifth_le hk)).toContinuousLinearMap‖
  set M₂ : ℝ := ‖(stripTargetEquiv (d := d) (p := 4)).toContinuousLinearMap‖
  set M₃ : ℝ := ‖negTurnValue d 4‖
  set e := δ / (2 * (M₁ * N' * M₂ + N * M₂ * M₃ + 1)) with he_def
  have he : 0 < e := by positivity
  obtain ⟨φ, hφs, hφe, hφ, hφp⟩ :=
    (Lp.memLp v).exists_hasCompactSupport_eLpNorm_sub_le four_ne_top (ε := ENNReal.ofReal e)
      (by simpa using he)
  set v₀ := hφp.toLp φ with hv₀
  have hvv : ‖v - v₀‖ ≤ e := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal he.le ((eLpNorm_congr_ae ?_).trans_le hφe)
    exact (Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub hφp.coeFn_toLp)
  obtain ⟨L, hL⟩ := exists_norm_turned_cutE_sub_le_of_compact hk hk' hφ hφs hφp.coeFn_toLp
    (half_pos hδ)
  refine ⟨L, fun T hTL hT hF hT' hF' => ?_⟩
  have h₀ := hL T hTL hT hF hT' hF'
  set Ad := (endPatching d 4 (-1) (isSpaced_pair hk') le_rfl hT' hF').cutE'
  set Au := (endPatching d 4 1 (isSpaced_pair hk) le_rfl hT hF).cutE'
  have h₁ : ∀ w : Lp (Fin d → ℂ) 4 (volume.restrict strip),
      ‖turnTarget (pos_of_fifth_le hk) (Ad (stripTargetEquiv w))‖ ≤
      M₁ * N' * M₂ * ‖w‖ := fun w => by
    refine ((turnTarget (pos_of_fifth_le hk)).toContinuousLinearMap.le_opNorm _).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_endShift_le
      (isShiftCut_endCut_strip (σ := -1) le_rfl hT' hF') (by simp) le_rfl _).trans ?_)
      (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left
      ((stripTargetEquiv (d := d) (p := 4)).toContinuousLinearMap.le_opNorm _) hN'
  have h₂ : ∀ w, ‖Au (stripTargetEquiv (negTurnValue d 4 w))‖ ≤ N * M₂ * M₃ * ‖w‖ := fun w => by
    refine (norm_endShift_le (isShiftCut_endCut_strip (σ := 1) le_rfl hT hF) (by simp) le_rfl
      _).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left
      (((stripTargetEquiv (d := d) (p := 4)).toContinuousLinearMap.le_opNorm _).trans ?_) hN
    exact mul_le_mul_of_nonneg_left ((negTurnValue d 4).le_opNorm _) (norm_nonneg _)
  let A₁ : Lp (Fin d → ℂ) 4 (volume.restrict strip) →L[ℝ] RectangleE d k :=
    (turnTarget (pos_of_fifth_le hk)).toContinuousLinearMap.comp
      (Ad.comp (stripTargetEquiv (d := d) (p := 4)).toContinuousLinearMap)
  let A₂ : Lp (Fin d → ℂ) 4 (volume.restrict strip) →L[ℝ] RectangleE d k :=
    Au.comp ((stripTargetEquiv (d := d) (p := 4)).toContinuousLinearMap.comp (negTurnValue d 4))
  show ‖(A₁ - A₂) v‖ ≤ δ
  rw [show (A₁ - A₂) v = (A₁ - A₂) (v - v₀) + (A₁ - A₂) v₀ by rw [← map_add, sub_add_cancel]]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h₁ _) (h₂ _))) h₀).trans ?_)
  have hM : (M₁ * N' * M₂ + N * M₂ * M₃) * ‖v - v₀‖ ≤ δ / 2 := by
    refine (mul_le_mul_of_nonneg_left hvv (by positivity)).trans ?_
    rw [he_def, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith [add_mul (M₁ * N' * M₂) (N * M₂ * M₃) ‖v - v₀‖]

/-- **Decaying right-hand sides of the strip under the turn**, read on the half turned strip. -/
theorem exists_norm_turned_cutE_flip_le (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k)
    (f f' : targetSubmodule d) (hff' : (f' : ℝ × ℝ → Fin d → ℂ) = flipOut d f) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ L, ∀ T ≥ L, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, k} : Finset ℝ) T) (hT' : 4 ≤ T - k / 2)
      (hF' : IsFarBelow ({0, dualHeight k} : Finset ℝ) (T - k / 2)),
      ‖turnTarget (pos_of_fifth_le hk)
          ((endPatching d 4 (-1) (isSpaced_pair hk') le_rfl hT' hF').cutE'
            ((spacedStripRealisation two_lt_four four_ne_top).tgt f)) -
        (endPatching d 4 1 (isSpaced_pair hk) le_rfl hT hF).cutE'
          ((spacedStripRealisation two_lt_four four_ne_top).tgt f')‖ ≤ δ := by
  have h : (stripRealisation (d := d) two_lt_four four_ne_top).tgt f' =
      negTurnValue d 4 ((stripRealisation (d := d) two_lt_four four_ne_top).tgt f) := by
    refine Lp.ext ?_
    filter_upwards [targetEmb_ae_eq four_ne_top f', StripTurn.negTurnValue_ae_eq
        ((stripRealisation (d := d) two_lt_four four_ne_top).tgt f),
      StripTurn.measurePreserving_turn.quasiMeasurePreserving.ae_eq_comp
        (targetEmb_ae_eq four_ne_top f)] with x h₁ h₂ h₃
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [hff']
    exact congrArg Neg.neg h₃.symm
  obtain ⟨L, hL⟩ := exists_norm_turned_cutE_sub_le hk hk'
    ((stripRealisation (d := d) two_lt_four four_ne_top).tgt f) hδ
  refine ⟨L, fun T hTL hT hF hT' hF' => ?_⟩
  have := hL T hTL hT hF hT' hF'
  rw [← h] at this
  exact this

end FloerTheory.RectangleSigns

end
