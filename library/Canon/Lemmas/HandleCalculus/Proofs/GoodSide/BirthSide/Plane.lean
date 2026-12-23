/-
The pit dug into the lower side of a birth.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Profile
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Germ

/-!
# The model with the pit

In the coordinates `(u, v, t)` the height of the lower side of a birth is
`coreHeight = u³/3 - u - v² + t²`.  `pitHeight κ` lowers it, where `t` is small, by the pit in the
variable `u³/3 - u - v²`, with an amplitude which decreases in `u` and is zero from `u = 3/2` on.
For small `κ` its critical points where the height is negative lie near the oval
`{u < 1/2, u³/3 - u - v² = -1/25, t = 0}` or are low.

## Main definitions and results

* `HandleCalculus.BirthSide.coreHeight`, `HandleCalculus.BirthSide.pitHeight κ`;
* `HandleCalculus.BirthSide.exists_pit_critical`: the critical points.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace HandleCalculus.BirthSide

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The height in the first two coordinates. -/
def planeHeight (y : E3) : ℝ := y 0 ^ 3 / 3 - y 0 - y 1 ^ 2

/-- The height of the lower side of the birth. -/
def coreHeight (y : E3) : ℝ := planeHeight y + y 2 ^ 2

/-- The amplitude of the pit. -/
def pitAmp (κ u : ℝ) : ℝ := (1 + κ * (2 - u)) * smoothTransition (3 / 2 - u)

/-- One near zero, zero outside `(-1/16, 1/16)`. -/
def pitCut (t : ℝ) : ℝ := smoothTransition (1024 / 3 * (1 / 256 - t ^ 2))

/-- The change of the height. -/
def pitChange (κ : ℝ) (y : E3) : ℝ := pitCut (y 2) * (pitAmp κ (y 0) * birthPit (planeHeight y))

/-- The height with the pit. -/
def pitHeight (κ : ℝ) (y : E3) : ℝ := coreHeight y + pitChange κ y

theorem contDiff_planeHeight : ContDiff ℝ ∞ planeHeight := by unfold planeHeight; fun_prop

theorem contDiff_coreHeight : ContDiff ℝ ∞ coreHeight := by
  unfold coreHeight; exact contDiff_planeHeight.add (by fun_prop)

theorem contDiff_pitChange (κ : ℝ) : ContDiff ℝ ∞ (pitChange κ) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun y : E3 => y i := fun i => by fun_prop
  exact (smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub ((hp 2).pow 2)))).mul
    (((contDiff_const.add (contDiff_const.mul (contDiff_const.sub (hp 0)))).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub (hp 0)))).mul
      (contDiff_birthPit.comp contDiff_planeHeight))

theorem contDiff_pitHeight (κ : ℝ) : ContDiff ℝ ∞ (pitHeight κ) :=
  contDiff_coreHeight.add (contDiff_pitChange κ)

/-- The amplitude is not negative. -/
theorem pitAmp_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (u : ℝ) : 0 ≤ pitAmp κ u := by
  rcases le_or_gt u (3 / 2) with h | h
  · exact mul_nonneg (by nlinarith) (smoothTransition.nonneg _)
  · rw [pitAmp, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The pit only lowers the height. -/
theorem pitChange_nonpos {κ : ℝ} (hκ : 0 ≤ κ) (y : E3) : pitChange κ y ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _)
    (mul_nonpos_of_nonneg_of_nonpos (pitAmp_nonneg hκ _) (birthPit_nonpos _))

theorem pitCut_eq_one {t : ℝ} (ht : t ^ 2 ≤ 1 / 1024) : pitCut t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The pit lies in a small part of the side. -/
theorem pitChange_support {κ : ℝ} {y : E3} (h : pitChange κ y ≠ 0) :
    y 2 ^ 2 < 1 / 256 ∧ y 0 < 3 / 2 ∧ -3 < y 0 ∧ -7 / 4 < planeHeight y ∧
      planeHeight y < -1 / 100 ∧ y 1 ^ 2 < 3 := by
  have h1 : y 2 ^ 2 < 1 / 256 := by
    by_contra! hh
    exact h (by rw [pitChange, pitCut, smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  have h2 : y 0 < 3 / 2 := by
    by_contra! hh
    exact h (by rw [pitChange, pitAmp, smoothTransition.zero_of_nonpos (x := 3 / 2 - y 0)
      (by linarith), mul_zero, zero_mul, mul_zero])
  obtain ⟨h3, h4⟩ : planeHeight y ∈ Ioo (-7 / 4 : ℝ) (-1 / 100) := by
    by_contra hh
    exact h (by rw [pitChange, birthPit_eq_zero hh, mul_zero, mul_zero])
  have h3' := h3
  unfold planeHeight at h3'
  have h5 : -3 < y 0 := by
    by_contra! hh
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hh) (sub_nonneg.2 hh))
      (show (0 : ℝ) ≤ -y 0 by linarith), sq_nonneg (y 1)]
  refine ⟨h1, h2, h5, h3, h4, ?_⟩
  rcases le_or_gt (y 0) 0 with h0 | h0
  · nlinarith [mul_nonneg (sq_nonneg (y 0 + 1)) (show (0 : ℝ) ≤ 2 - y 0 by linarith)]
  · nlinarith [pow_pos h0 3, mul_nonneg (sq_nonneg (y 0)) (show (0 : ℝ) ≤ 3 / 2 - y 0 by linarith)]

/-- The slope of the smooth transition inside its interval. -/
theorem le_deriv_smoothTransition {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    8 * (smoothTransition t * (1 - smoothTransition t)) ≤ deriv smoothTransition t := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · simpa using smoothTransition.monotone.deriv_nonneg
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · simpa using smoothTransition.monotone.deriv_nonneg
  have key : ∀ z : ℝ, 0 < z → HasDerivAt expNegInvGlue (expNegInvGlue z / z ^ 2) z := fun z hz => by
    have h : HasDerivAt (fun w : ℝ ↦ exp (-w⁻¹)) (exp (-z⁻¹) * (z ^ 2)⁻¹) z := by
      simpa using (hasDerivAt_inv hz.ne').neg.exp
    rw [show expNegInvGlue z = exp (-z⁻¹) by simp [expNegInvGlue, not_le.2 hz], div_eq_mul_inv]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hz] with w hw
    simp [expNegInvGlue, not_le.2 hw]
  have hd : HasDerivAt smoothTransition _ t :=
    (key t h0).div ((key t h0).add
      (HasDerivAt.comp t (key (1 - t) (by linarith)) ((hasDerivAt_id' t).const_sub 1)))
      (smoothTransition.pos_denom t).ne'
  rw [hd.deriv]
  have ha := expNegInvGlue.pos_of_pos h0
  have hb := expNegInvGlue.pos_of_pos (show 0 < 1 - t by linarith)
  unfold smoothTransition
  set a := expNegInvGlue t
  set b := expNegInvGlue (1 - t)
  have hab : 0 < a + b := by linarith
  have h8 : 8 ≤ 1 / t ^ 2 + 1 / (1 - t) ^ 2 := by
    have h1' : 0 < 1 - t := by linarith
    rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (t - (1 - t)), mul_pos h0 h1', sq_nonneg (t * (1 - t) - 1 / 4)]
  calc 8 * (a / (a + b) * (1 - a / (a + b))) = 8 * (a * b / (a + b) ^ 2) := by field_simp; ring
    _ ≤ (1 / t ^ 2 + 1 / (1 - t) ^ 2) * (a * b / (a + b) ^ 2) :=
      mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = _ := by
      field_simp
      ring

/-- The derivative of the amplitude. -/
theorem hasDerivAt_pitAmp (κ u : ℝ) : HasDerivAt (pitAmp κ)
    (-κ * smoothTransition (3 / 2 - u) -
      (1 + κ * (2 - u)) * deriv smoothTransition (3 / 2 - u)) u := by
  have h1 := (((hasDerivAt_id u).const_sub (2 : ℝ)).const_mul κ).const_add 1
  have h2 := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (3 / 2 - u)).hasDerivAt.comp u ((hasDerivAt_id u).const_sub (3 / 2 : ℝ))
  exact (h1.mul h2).congr_deriv (by simp only [Function.comp_apply, id]; ring)

/-- The derivative along the coordinates. -/
theorem hasFDerivAt_pitHeight (κ : ℝ) (y : E3) : HasFDerivAt (pitHeight κ)
    (∑ l, ![(y 0 ^ 2 - 1) *
          (1 + pitCut (y 2) * (pitAmp κ (y 0) * deriv birthPit (planeHeight y))) +
        pitCut (y 2) * (deriv (pitAmp κ) (y 0) * birthPit (planeHeight y)),
      -2 * y 1 * (1 + pitCut (y 2) * (pitAmp κ (y 0) * deriv birthPit (planeHeight y))),
      2 * y 2 * (1 - 1024 / 3 * deriv smoothTransition (1024 / 3 * (1 / 256 - y 2 ^ 2)) *
        (pitAmp κ (y 0) * birthPit (planeHeight y)))] l •
      (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)) y := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun z : E3 => z i)
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) y := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have hh : HasFDerivAt planeHeight _ y :=
    ((((hp 0).pow 3).mul_const (3 : ℝ)⁻¹).sub (hp 0)).sub ((hp 1).pow 2)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun z => by
        simp [planeHeight, div_eq_mul_inv])
  have hA := (hasDerivAt_pitAmp κ (y 0)).differentiableAt.hasDerivAt.comp_hasFDerivAt y (hp 0)
  have hP := ((contDiff_birthPit.differentiable (by simp)) (planeHeight y)).hasDerivAt.comp_hasFDerivAt
    y hh
  have hc := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (1024 / 3 * (1 / 256 - y 2 ^ 2))).hasDerivAt.comp_hasFDerivAt y
      ((((hp 2).pow 2).const_sub (1 / 256 : ℝ)).const_mul (1024 / 3))
  have hd := (hh.add ((hp 2).pow 2)).add (hc.mul (hA.mul hP))
  refine hd.congr_fderiv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
  ext v
  simp [Fin.sum_univ_three, pitCut]
  ring

/-- Away from both zeros the slope of the raised pit is bounded below. -/
theorem exists_slope_bound {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ h ∈ Icc (-7 / 4 : ℝ) (-1 / 100), η ≤ |h + 3 / 4| → η ≤ |h + 1 / 25| →
      δ ≤ |1 + deriv birthPit h| := by
  set K := Icc (-7 / 4 : ℝ) (-1 / 100) ∩ {h | η ≤ |h + 3 / 4| ∧ η ≤ |h + 1 / 25|}
  have hKc : IsCompact K := isCompact_Icc.inter_right
    ((isClosed_le continuous_const (show Continuous fun h : ℝ => |h + 3 / 4| by fun_prop)).inter
      (isClosed_le continuous_const (show Continuous fun h : ℝ => |h + 1 / 25| by fun_prop)))
  rcases K.eq_empty_or_nonempty with hK | hK
  · exact ⟨1, one_pos, fun h h1 h2 h3 => (hK.subset (show h ∈ K from ⟨h1, h2, h3⟩)).elim⟩
  obtain ⟨m, hm, hmin⟩ := hKc.exists_isMinOn hK
    (f := fun h => |1 + deriv birthPit h|)
    ((continuous_const.add (contDiff_birthPit.continuous_deriv (by simp))).abs).continuousOn
  refine ⟨_, abs_pos.2 fun e => ?_, fun h h1 h2 h3 => hmin ⟨h1, h2, h3⟩⟩
  rcases eq_of_deriv_birthPit_eq_neg_one (h := m) (by linarith) with rfl | rfl
  · have := hm.2.1; norm_num at this; linarith
  · have := hm.2.2; norm_num at this; linarith

/-- The pit is bounded with its first derivative. -/
theorem exists_pit_bound : ∃ B, 1 ≤ B ∧ ∀ h, |birthPit h| ≤ B ∧ |deriv birthPit h| ≤ B := by
  have hc : ∀ u : ℝ → ℝ, Continuous u → (∀ h ∉ Ioo (-7 / 4 : ℝ) (-1 / 100), u h = 0) →
      ∃ B, ∀ h, |u h| ≤ B := fun u hu h0 => by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-7 / 4 : ℝ)) (b := -1 / 100)).exists_bound_of_continuousOn
      hu.continuousOn
    refine ⟨max B 0, fun h => ?_⟩
    by_cases hh : h ∈ Ioo (-7 / 4 : ℝ) (-1 / 100)
    · exact (hB h (Ioo_subset_Icc_self hh)).trans (le_max_left _ _)
    · simp [h0 h hh]
  obtain ⟨B₀, h0⟩ := hc _ contDiff_birthPit.continuous fun h hh => birthPit_eq_zero hh
  obtain ⟨B₁, h1⟩ := hc _ (contDiff_birthPit.continuous_deriv (by simp))
    fun h hh => deriv_birthPit_eq_zero (birthPit_eq_zero hh)
  exact ⟨max 1 (max B₀ B₁), le_max_left _ _, fun h => ⟨(h0 h).trans ((le_max_left _ _).trans
    (le_max_right _ _)), (h1 h).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- On the axis inside the transition the height with the pit rises. -/
theorem slope_pos_middle {κ u : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 10))
    (hu : u ∈ Ico (1 / 2 : ℝ) (3 / 2)) :
    0 < (u ^ 2 - 1) * (1 + pitAmp κ u * deriv birthPit (u ^ 3 / 3 - u)) +
      deriv (pitAmp κ) u * birthPit (u ^ 3 / 3 - u) := by
  obtain ⟨hu2, hu3⟩ := hu
  obtain ⟨hκ0, hκ1⟩ := hκ
  have hm : u ^ 3 / 3 - u ∈ Icc (-2 / 3 : ℝ) (-3 / 8) := by
    constructor
    · nlinarith [mul_nonneg (sq_nonneg (u - 1)) (show (0 : ℝ) ≤ u + 2 by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hu2) (sub_nonneg.2 hu3.le),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hu2) (sub_nonneg.2 hu3.le))
          (show (0 : ℝ) ≤ u + 2 by linarith)]
  obtain ⟨hp, hp1, hp2⟩ := birthPit_middle hm
  set p := birthPit (u ^ 3 / 3 - u)
  set p' := deriv birthPit (u ^ 3 / 3 - u)
  rw [(hasDerivAt_pitAmp κ u).deriv, pitAmp]
  set σ := smoothTransition (3 / 2 - u)
  set σ' := deriv smoothTransition (3 / 2 - u)
  have hσ0 : 0 < σ := smoothTransition.pos_of_pos (by linarith)
  have hσ1 : σ ≤ 1 := smoothTransition.le_one _
  have hd : 0 ≤ σ' := smoothTransition.monotone.deriv_nonneg
  have hτ : 0 ≤ κ * (2 - u) := mul_nonneg hκ0.le (by linarith)
  have hprod : 0 ≤ κ * (2 - u) * σ' := mul_nonneg hτ hd
  -- the part of the amplitude
  have hAp : (κ * σ + σ') * (1 / 2) ≤ (-κ * σ - (1 + κ * (2 - u)) * σ') * p := by
    have e : (-κ * σ - (1 + κ * (2 - u)) * σ') * p = (κ * σ + (1 + κ * (2 - u)) * σ') * -p := by
      ring
    rw [e]
    refine mul_le_mul ?_ (by linarith) (by norm_num) ?_ <;> nlinarith [mul_pos hκ0 hσ0]
  rcases le_or_gt u 1 with hu1 | hu1
  · have hhalf : 1 / 2 ≤ σ := Real.smoothTransition_half.ge.trans
      (smoothTransition.monotone (by linarith))
    have hσ' : 4 * (1 - σ) ≤ σ' :=
      le_trans (by nlinarith [mul_nonneg (sub_nonneg.2 hhalf) (sub_nonneg.2 hσ1)])
        (le_deriv_smoothTransition (t := 3 / 2 - u) ⟨by linarith, by linarith⟩)
    have hb : 1 + (1 + κ * (2 - u)) * σ * p' ≤ 1 - σ := by
      nlinarith [mul_nonneg hτ hσ0.le, mul_le_mul_of_nonneg_left hp2
        (show 0 ≤ (1 + κ * (2 - u)) * σ by positivity)]
    have h1 : (u ^ 2 - 1) * (1 - σ) ≤ (u ^ 2 - 1) * (1 + (1 + κ * (2 - u)) * σ * p') :=
      mul_le_mul_of_nonpos_left hb (by nlinarith)
    have h2 : -(3 / 4) * (1 - σ) ≤ (u ^ 2 - 1) * (1 - σ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.2 hσ1)
    nlinarith [mul_pos hκ0 hσ0]
  · have hhalf : σ ≤ 1 / 2 := (smoothTransition.monotone (by linarith)).trans
      Real.smoothTransition_half.le
    have hτ1 : κ * (2 - u) ≤ 1 / 10 := by nlinarith
    have h0 : (1 + κ * (2 - u)) * σ ≤ 11 / 20 := by nlinarith
    have hb : 0 ≤ 1 + (1 + κ * (2 - u)) * σ * p' := by
      nlinarith [mul_le_mul_of_nonneg_left hp1
        (show 0 ≤ (1 + κ * (2 - u)) * σ by positivity)]
    have h1 : 0 ≤ (u ^ 2 - 1) * (1 + (1 + κ * (2 - u)) * σ * p') :=
      mul_nonneg (by nlinarith) hb
    nlinarith [mul_pos hκ0 hσ0]

/-- The second derivative on the axis left of the transition. -/
theorem fderiv_fderiv_pitHeight_axis {κ : ℝ} {y : E3} (hu : y 0 < 1 / 2) (hv : y 1 = 0)
    (ht : y 2 = 0) (v w : E3) :
    fderiv ℝ (fderiv ℝ (pitHeight κ)) y v w = ∑ l,
      ![2 * y 0 * (1 + (1 + κ * (2 - y 0)) * deriv birthPit (planeHeight y)) +
          (y 0 ^ 2 - 1) ^ 2 * ((1 + κ * (2 - y 0)) * deriv (deriv birthPit) (planeHeight y)) -
          2 * κ * (y 0 ^ 2 - 1) * deriv birthPit (planeHeight y),
        -2 * (1 + (1 + κ * (2 - y 0)) * deriv birthPit (planeHeight y)), 2] l * v l * w l := by
  set G : Fin 3 → E3 → ℝ := fun l z =>
    ![(z 0 ^ 2 - 1) * (1 + (1 + κ * (2 - z 0)) * deriv birthPit (planeHeight z)) -
        κ * birthPit (planeHeight z),
      -2 * z 1 * (1 + (1 + κ * (2 - z 0)) * deriv birthPit (planeHeight z)), 2 * z 2] l
  have hev : ∀ᶠ z in 𝓝 y, HasFDerivAt (pitHeight κ)
      (∑ l, G l z • (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)) z := by
    have hc0 : ContinuousAt (fun z : E3 => z 0) y := by fun_prop
    have hc2 : ContinuousAt (fun z : E3 => z 2 ^ 2) y := by fun_prop
    filter_upwards [hc0.eventually (eventually_lt_nhds hu),
      hc2.eventually (eventually_lt_nhds (show y 2 ^ 2 < 1 / 2048 by rw [ht]; norm_num))]
      with z hz0 hz2
    refine (hasFDerivAt_pitHeight κ z).congr_fderiv (Finset.sum_congr rfl fun l _ => ?_)
    have e1 : smoothTransition (3 / 2 - z 0) = 1 := smoothTransition.one_of_one_le (by linarith)
    have e2 : deriv smoothTransition (3 / 2 - z 0) = 0 := IsLocalMax.deriv_eq_zero
      (Eventually.of_forall fun q => by rw [e1]; exact smoothTransition.le_one q)
    have e3 : deriv smoothTransition (1024 / 3 * (1 / 256 - z 2 ^ 2)) = 0 :=
      IsLocalMax.deriv_eq_zero (Eventually.of_forall fun q => by
        rw [show smoothTransition (1024 / 3 * (1 / 256 - z 2 ^ 2)) = 1 from
          pitCut_eq_one (t := z 2) (by linarith)]
        exact smoothTransition.le_one q)
    rw [pitCut_eq_one (t := z 2) (by linarith), (hasDerivAt_pitAmp κ (z 0)).deriv, e1, e2, e3,
      show pitAmp κ (z 0) = 1 + κ * (2 - z 0) by rw [pitAmp, e1, mul_one]]
    congr 1
    fin_cases l <;> simp [G]
    ring
  have hp : ∀ i : Fin 3, HasFDerivAt (fun z : E3 => z i)
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) y := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  set h := planeHeight y
  have hh' : HasFDerivAt planeHeight
      ((y 0 ^ 2 - 1) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)) y := by
    refine (((((hp 0).pow 3).mul_const (3 : ℝ)⁻¹).sub (hp 0)).sub ((hp 1).pow 2)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun z => by
        simp [planeHeight, div_eq_mul_inv])).congr_fderiv ?_
    ext q
    simp [hv]
    ring
  have hdp := (contDiff_birthPit.differentiable (by simp) h).hasDerivAt.comp_hasFDerivAt y hh'
  have hddp := ((contDiff_infty_iff_deriv.1 contDiff_birthPit).2.differentiable (by simp)
    h).hasDerivAt.comp_hasFDerivAt y hh'
  have hbr := ((((hp 0).const_sub (2 : ℝ)).const_mul κ).const_add (1 : ℝ)).mul hddp |>.const_add 1
  rw [fderiv_fderiv_eq_of_coordinates (G := G)
    (G' := fun l => ![2 * y 0 * (1 + (1 + κ * (2 - y 0)) * deriv birthPit h) +
        (y 0 ^ 2 - 1) ^ 2 * ((1 + κ * (2 - y 0)) * deriv (deriv birthPit) h) -
        2 * κ * (y 0 ^ 2 - 1) * deriv birthPit h,
      -2 * (1 + (1 + κ * (2 - y 0)) * deriv birthPit h), 2] l •
      (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)) hev fun l => ?_]
  · simp
  fin_cases l
  · refine ((((hp 0).pow 2).sub_const 1).mul hbr |>.sub (hdp.const_mul κ)).congr_fderiv ?_
    ext q
    simp [h]
    ring
  · refine (((hp 1).const_mul (-2 : ℝ)).mul hbr).congr_fderiv ?_
    ext q
    simp [h, hv]
    ring
  · simpa [G] using (hp 2).const_mul (2 : ℝ)

/-- Near the ridge the second derivative along the axis is negative. -/
theorem ridge_second_neg {κ B u h S : ℝ} (hκ0 : 0 < κ) (hκB : κ * (50 * B) < 1)
    (hu : u ∈ Ioo (-3 : ℝ) 0) (hP : 2 ≤ u ^ 2 - 1) (hh : |h + 3 / 4| < 1 / 40)
    (hS : |S| ≤ 4 / 3 * (κ * B)) (hSneg : S < 0) (hB : |deriv birthPit h| ≤ B) :
    2 * u * S + (u ^ 2 - 1) ^ 2 * ((1 + κ * (2 - u)) * deriv (deriv birthPit) h) -
      2 * κ * (u ^ 2 - 1) * deriv birthPit h < 0 := by
  obtain ⟨hu3, hu0⟩ := hu
  rw [abs_lt] at hh
  have hp2 : deriv (deriv birthPit) h ≤ -1 / 3 := by
    rw [(deriv_birthPit ⟨by linarith [hh.1], by linarith [hh.2]⟩).2]; linarith [hh.2]
  have e1 : 2 * u * S ≤ 8 * (κ * B) := by
    nlinarith [(abs_le.1 hS).1, mul_nonneg (show (0 : ℝ) ≤ u + 3 by linarith) (neg_pos.2 hSneg).le]
  have hu9 : u ^ 2 - 1 ≤ 8 := by nlinarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have e3 : -(2 * κ * (u ^ 2 - 1) * deriv birthPit h) ≤ 16 * (κ * B) := by
    have h1 : (u ^ 2 - 1) * -deriv birthPit h ≤ 8 * B :=
      (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hB) (by linarith)).trans
        (mul_le_mul_of_nonneg_right hu9 hB0)
    nlinarith [mul_le_mul_of_nonneg_left h1 hκ0.le]
  have e2 : (u ^ 2 - 1) ^ 2 * ((1 + κ * (2 - u)) * deriv (deriv birthPit) h) ≤ -4 / 3 := by
    have h4 : 4 ≤ (u ^ 2 - 1) ^ 2 := by nlinarith
    have h5 : (1 + κ * (2 - u)) * deriv (deriv birthPit) h ≤ -1 / 3 := by
      nlinarith [mul_nonneg hκ0.le (show (0 : ℝ) ≤ 2 - u by linarith)]
    nlinarith
  nlinarith

/-- A critical point on the axis left of the transition is near the oval or on the ridge. -/
theorem near_oval_or_ridge {κ B δ η u h : ℝ} (hκ0 : 0 < κ) (hκ : κ * (8 * B) < δ)
    (hκB : κ * (50 * B) < 1) (hB : ∀ h, |birthPit h| ≤ B ∧ |deriv birthPit h| ≤ B)
    (hslope : ∀ h ∈ Icc (-7 / 4 : ℝ) (-1 / 100), min η (1 / 40) ≤ |h + 3 / 4| →
      min η (1 / 40) ≤ |h + 1 / 25| → δ ≤ |1 + deriv birthPit h|)
    (hh : h = u ^ 3 / 3 - u) (hu : u < 1 / 2) (hH : h < 0)
    (h0 : (u ^ 2 - 1) * (1 + (1 + κ * (2 - u)) * deriv birthPit h) - κ * birthPit h = 0) :
    |h + 1 / 25| < η ∨ 1 + (1 + κ * (2 - u)) * deriv birthPit h < 0 ∧
      2 * u * (1 + (1 + κ * (2 - u)) * deriv birthPit h) +
        (u ^ 2 - 1) ^ 2 * ((1 + κ * (2 - u)) * deriv (deriv birthPit) h) -
        2 * κ * (u ^ 2 - 1) * deriv birthPit h < 0 := by
  have hneg : u < 0 → 2 ≤ u ^ 2 - 1 := fun hu0 => by
    by_contra! hlt
    nlinarith [mul_nonneg (neg_nonneg.2 hu0.le) (sub_nonneg.2 hlt.le)]
  have hpos : 0 ≤ u → -11 / 24 ≤ h := fun hu0 => by
    rw [hh]; nlinarith [mul_nonneg hu0 (sub_nonneg.2 hu.le)]
  have hP : 3 / 4 ≤ |u ^ 2 - 1| := by
    rcases lt_or_ge u 0 with h' | h'
    · rw [abs_of_nonneg (by linarith [hneg h'])]; linarith [hneg h']
    · rw [abs_of_nonpos (by nlinarith)]; nlinarith
  by_cases hin : h ∈ Ioo (-7 / 4 : ℝ) (-1 / 100)
  swap
  · rw [birthPit_eq_zero hin, deriv_birthPit_eq_zero (birthPit_eq_zero hin)] at h0
    simp at h0
    rw [h0] at hP
    norm_num at hP
  have hu4 : -3 < u := by
    by_contra! hlt
    have := hin.1
    rw [hh] at this
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hlt) (sub_nonneg.2 hlt))
      (show (0 : ℝ) ≤ -u by linarith)]
  set S := 1 + (1 + κ * (2 - u)) * deriv birthPit h with hSdef
  have hS : |u ^ 2 - 1| * |S| ≤ κ * B := by
    rw [← abs_mul, show (u ^ 2 - 1) * S = κ * birthPit h by linarith, abs_mul, abs_of_pos hκ0]
    exact mul_le_mul_of_nonneg_left (hB h).1 hκ0.le
  have hS' : |S| ≤ 4 / 3 * (κ * B) := by
    have := mul_le_mul_of_nonneg_right hP (abs_nonneg S)
    linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB h).1
  have hsm : |1 + deriv birthPit h| < δ := by
    have e : 1 + deriv birthPit h = S - κ * (2 - u) * deriv birthPit h := by rw [hSdef]; ring
    have h5 : |κ * (2 - u) * deriv birthPit h| ≤ 5 * (κ * B) := by
      rw [abs_mul, abs_mul, abs_of_pos hκ0, abs_of_pos (show 0 < 2 - u by linarith)]
      calc κ * (2 - u) * |deriv birthPit h| ≤ κ * 5 * B := by
            gcongr
            · linarith
            · exact (hB h).2
        _ = 5 * (κ * B) := by ring
    rw [e]
    linarith [abs_sub S (κ * (2 - u) * deriv birthPit h), mul_nonneg hκ0.le hB0]
  by_cases hnear : |h + 1 / 25| < min η (1 / 40)
  · exact .inl (hnear.trans_le (min_le_left _ _))
  have hridge : |h + 3 / 4| < 1 / 40 := by
    by_contra! hge
    exact hsm.not_ge (hslope h (Ioo_subset_Icc_self hin) ((min_le_right _ _).trans hge)
      (not_lt.1 hnear))
  have hridge' := abs_lt.1 hridge
  have hu0 : u < 0 := not_le.1 fun h' => by linarith [hpos h', hridge'.2]
  have hm : h ∈ Ioo (-13 / 8 : ℝ) (-2 / 75) :=
    ⟨by linarith [hridge'.1], by linarith [hridge'.2]⟩
  have hpneg : birthPit h < 0 := (birthPit_nonpos h).lt_of_ne fun e => by
    have := deriv_birthPit_eq_zero e
    rw [(deriv_birthPit hm).1, pitSlope] at this
    nlinarith [hridge'.1, hridge'.2]
  have hSneg : S < 0 := by
    by_contra! hge
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ u ^ 2 - 1 by linarith [hneg hu0]) hge,
      mul_pos hκ0 (neg_pos.2 hpneg)]
  exact .inr ⟨hSneg, ridge_second_neg hκ0 hκB ⟨hu4, hu0⟩ (hneg hu0) hridge hS' hSneg (hB h).2⟩

/-- **The critical points of the height with the pit** on the negative side: near the oval, or
low. -/
theorem exists_pit_critical {η : ℝ} (hη : 0 < η) :
    ∃ κ₀ > 0, ∀ κ ∈ Ioo 0 κ₀, ∀ y : E3, coreHeight y < 0 → fderiv ℝ (pitHeight κ) y = 0 →
      y 2 = 0 ∧ ((y 0 < 1 / 2 ∧ |planeHeight y + 1 / 25| < η) ∨
        ∃ d : Fin 3 → ℝ, d 0 ≠ 0 ∧ 0 < d 1 ∧ 0 < d 2 ∧
          ∀ u v, fderiv ℝ (fderiv ℝ (pitHeight κ)) y u v = ∑ l, d l * u l * v l) := by
  obtain ⟨B, hB1, hB⟩ := exists_pit_bound
  obtain ⟨δ, hδ, hslope⟩ := exists_slope_bound (lt_min hη (show (0 : ℝ) < 1 / 40 by norm_num))
  refine ⟨min (1 / 10) (min (δ / (8 * B)) (1 / (50 * B))), by positivity,
    fun κ ⟨hκ0, hκ⟩ y hy hcr => ?_⟩
  simp only [lt_min_iff, lt_div_iff₀ (show (0 : ℝ) < 8 * B by positivity),
    lt_div_iff₀ (show (0 : ℝ) < 50 * B by positivity)] at hκ
  obtain ⟨hκ1, hκ2, hκ3⟩ := hκ
  rw [(hasFDerivAt_pitHeight κ y).fderiv] at hcr
  have hc : ∀ l : Fin 3, ∀ G : Fin 3 → ℝ,
      ∑ m, G m • (EuclideanSpace.proj m : E3 →L[ℝ] ℝ) = 0 → G l = 0 := fun l G e => by
    have := DFunLike.congr_fun e (EuclideanSpace.single l 1)
    fin_cases l <;> simpa [Fin.sum_univ_three] using this
  have h0 := hc 0 _ hcr
  have h1 := hc 1 _ hcr
  have h2 := hc 2 _ hcr
  simp only [Fin.isValue, Matrix.cons_val] at h0 h1 h2
  clear hcr hc
  set u := y 0 with hu
  set h := planeHeight y with hhdef
  have hA := pitAmp_nonneg hκ0.le u
  have ht : y 2 = 0 := by
    have : (1 : ℝ) ≤ 1 - 1024 / 3 * deriv smoothTransition (1024 / 3 * (1 / 256 - y 2 ^ 2)) *
        (pitAmp κ u * birthPit h) := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (show (0 : ℝ) ≤ 1024 / 3 by norm_num) (smoothTransition.monotone.deriv_nonneg
          (x := 1024 / 3 * (1 / 256 - y 2 ^ 2))))
        (mul_nonpos_of_nonneg_of_nonpos hA (birthPit_nonpos h))]
    rcases mul_eq_zero.1 h2 with e | e <;> linarith
  refine ⟨ht, ?_⟩
  rw [pitCut_eq_one (by rw [ht]; norm_num), one_mul, one_mul] at h0
  rw [pitCut_eq_one (by rw [ht]; norm_num), one_mul] at h1
  have hH : h < 0 := by simpa [coreHeight, ht] using hy
  have hAd := (hasDerivAt_pitAmp κ u).deriv
  -- off the axis there is none
  have hv : y 1 = 0 := by
    by_contra hv
    have e := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (by norm_num) hv)
    have hApos : 0 < pitAmp κ u := hA.lt_of_ne fun h' => by
      rw [← h'] at e; norm_num at e
    have hu : u < 3 / 2 := by
      by_contra! hh
      rw [pitAmp, smoothTransition.zero_of_nonpos (by linarith), mul_zero] at hApos
      exact lt_irrefl _ hApos
    have hA' : deriv (pitAmp κ) u < 0 := by
      rw [hAd]
      have hs := smoothTransition.pos_of_pos (show (0 : ℝ) < 3 / 2 - u by linarith)
      have h' : 0 ≤ (1 + κ * (2 - u)) * deriv smoothTransition (3 / 2 - u) :=
        mul_nonneg (by nlinarith) smoothTransition.monotone.deriv_nonneg
      nlinarith [mul_pos hκ0 hs]
    rw [e, mul_zero, zero_add] at h0
    rw [deriv_birthPit_eq_zero ((mul_eq_zero.1 h0).resolve_left hA'.ne), mul_zero] at e
    norm_num at e
  have hh : h = u ^ 3 / 3 - u := by simp [hhdef, planeHeight, hu, hv]
  rcases le_or_gt (3 / 2) u with hu3 | hu3
  · exfalso
    have hs : smoothTransition (3 / 2 - u) = 0 := smoothTransition.zero_of_nonpos (by linarith)
    have hd : deriv smoothTransition (3 / 2 - u) = 0 := IsLocalMin.deriv_eq_zero
      (Eventually.of_forall fun z => by rw [hs]; exact smoothTransition.nonneg z)
    rw [hAd, hs, hd, show pitAmp κ u = 0 by rw [pitAmp, hs, mul_zero]] at h0
    simp at h0
    nlinarith
  rcases le_or_gt (1 / 2) u with hu2 | hu2
  · exact absurd (hh ▸ h0) (slope_pos_middle ⟨hκ0, hκ1⟩ ⟨hu2, hu3⟩).ne'
  -- left of the transition
  have hs1 : smoothTransition (3 / 2 - u) = 1 := smoothTransition.one_of_one_le (by linarith)
  have hs1' : deriv smoothTransition (3 / 2 - u) = 0 := IsLocalMax.deriv_eq_zero
    (Eventually.of_forall fun z => by rw [hs1]; exact smoothTransition.le_one z)
  rw [show pitAmp κ u = 1 + κ * (2 - u) by rw [pitAmp, hs1, mul_one], hAd, hs1, hs1'] at h0
  simp only [mul_one, mul_zero, sub_zero] at h0
  rcases near_oval_or_ridge hκ0 hκ2 hκ3 hB hslope hh hu2 hH (by linarith [h0]) with
    hn | ⟨hS, hd⟩
  · exact .inl ⟨hu2, hn⟩
  · exact .inr ⟨_, hd.ne,
      show 0 < -2 * (1 + (1 + κ * (2 - u)) * deriv birthPit h) by linarith, by simp, fderiv_fderiv_pitHeight_axis hu2 hv ht⟩

end HandleCalculus.BirthSide

end
