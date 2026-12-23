/-
A zigzag on a line, the local model of a stabilisation of a Legendrian curve.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The zigzag

`fold` is a smooth map of the line which is the identity outside `(-1, 1)` and turns back exactly
twice, at two simple critical points.  With `height 1` it gives the front `s ↦ (fold s, height 1 s)`
of a zigzag: an embedded front with two semicubical cusps, whose slope `slope` is smooth and
vanishes outside `[-1, 1]`.  The fronts `s ↦ (blend u s, height u s)` are injective for `0 ≤ u ≤ 1`
and lead from the straight line at `u = 0` to the zigzag at `u = 1`.
-/

namespace FurtherTheory.Legendrian

open Real Set
open scoped ContDiff Topology

noncomputable section

/-- The bump which folds the line. -/
def bump (s : ℝ) : ℝ := 3 * expNegInvGlue (1 - s ^ 2)

/-- The folded line, a back-and-forth walk equal to the identity outside `(-1, 1)`. -/
def fold (s : ℝ) : ℝ := s * (1 - bump s)

/-- The velocity of the folded line. -/
def dFold (s : ℝ) : ℝ := deriv fold s

/-- The bump is smooth. -/
@[fun_prop]
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))

/-- The folded line is smooth. -/
@[fun_prop]
theorem contDiff_fold : ContDiff ℝ ∞ fold := contDiff_id.mul (contDiff_const.sub contDiff_bump)

/-- The velocity of the folded line is smooth. -/
@[fun_prop]
theorem contDiff_dFold : ContDiff ℝ ∞ dFold := (contDiff_infty_iff_deriv.1 contDiff_fold).2

/-- The velocity is the derivative of the folded line. -/
theorem hasDerivAt_fold (s : ℝ) : HasDerivAt fold (dFold s) s :=
  (contDiff_fold.differentiable (by simp) s).hasDerivAt

/-- The folded line is the identity outside `(-1, 1)`. -/
theorem fold_of_one_le {s : ℝ} (h : 1 ≤ |s|) : fold s = s := by
  have : 1 - s ^ 2 ≤ 0 := by nlinarith [abs_nonneg s, sq_abs s]
  simp [fold, bump, expNegInvGlue.zero_of_nonpos this]

/-- The bump lies between `0` and `2`. -/
theorem bump_mem (s : ℝ) : bump s ∈ Icc (0 : ℝ) 2 := by
  refine ⟨mul_nonneg (by norm_num) (expNegInvGlue.nonneg _), ?_⟩
  have h1 : expNegInvGlue (1 - s ^ 2) ≤ expNegInvGlue 1 :=
    expNegInvGlue.monotone (by nlinarith [sq_nonneg s])
  have h2 : expNegInvGlue 1 ≤ 1 / 2 := by
    rw [expNegInvGlue, if_neg (by norm_num), inv_one, exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])
  unfold bump
  linarith

/-- Folding does not move a point away from `0`. -/
theorem abs_fold_le (s : ℝ) : |fold s| ≤ |s| := by
  rw [fold, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg s) (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [(bump_mem s).1, (bump_mem s).2]

/-- Outside `(-1, 1)` the velocity of the folded line is `1`. -/
theorem dFold_of_one_le {s : ℝ} (h : 1 ≤ |s|) : dFold s = 1 := by
  have hout : ∀ x : ℝ, 1 < |x| → dFold x = 1 := fun x hx => by
    have : fold =ᶠ[𝓝 x] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      exact fold_of_one_le (le_of_lt hy)
    rw [dFold, this.deriv_eq, deriv_id]
  have hcl : IsClosed {x : ℝ | dFold x = 1} :=
    isClosed_eq contDiff_dFold.continuous continuous_const
  rcases le_or_gt 0 s with hs | hs
  · refine closure_minimal (fun x hx => hout x ?_) hcl
      (closure_Ioi (1 : ℝ) ▸ (abs_of_nonneg hs ▸ h : (1 : ℝ) ≤ s) : s ∈ closure (Ioi 1))
    exact lt_of_lt_of_le hx (le_abs_self x)
  · refine closure_minimal (fun x hx => hout x ?_) hcl
      (closure_Iio (-1 : ℝ) ▸ (by rw [abs_of_neg hs] at h; linarith : s ≤ -1) :
        s ∈ closure (Iio (-1)))
    have : x < -1 := hx
    linarith [neg_le_abs x]

/-- The velocity in the variable `v = 1 / (1 - s²)`, subtracted from `1`. -/
def dip (v : ℝ) : ℝ := 3 * exp (-v) * (1 + 2 * v - 2 * v ^ 2)

/-- The derivative of `dip`. -/
theorem hasDerivAt_dip (v : ℝ) :
    HasDerivAt dip (3 * exp (-v) * (1 - 6 * v + 2 * v ^ 2)) v := by
  have h1 : HasDerivAt (fun v => 3 * exp (-v)) (3 * (exp (-v) * -1)) v :=
    ((hasDerivAt_id v).neg.exp).const_mul 3
  have h2 : HasDerivAt (fun v : ℝ => 1 + 2 * v - 2 * v ^ 2) (2 * 1 - 2 * (2 * v ^ 1)) v := by
    exact ((((hasDerivAt_id v).const_mul 2).const_add 1).sub
      ((hasDerivAt_pow 2 v).const_mul 2)).congr_deriv (by norm_num)
  exact (h1.mul h2).congr_deriv (by ring)

/-- On `(-1, 1)` the velocity is `1 - dip (1 / (1 - s²))`. -/
theorem dFold_of_sq_lt_one {s : ℝ} (hs : s ^ 2 < 1) : dFold s = 1 - dip (1 - s ^ 2)⁻¹ := by
  have hu : (0 : ℝ) < 1 - s ^ 2 := by linarith
  have heq : fold =ᶠ[𝓝 s] fun x => x * (1 - 3 * exp (-(1 - x ^ 2)⁻¹)) := by
    filter_upwards [(isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds hs] with x hx
    have hx' : ¬ 1 - x ^ 2 ≤ 0 := not_le.2 (by simpa using hx)
    simp [fold, bump, expNegInvGlue, hx']
  have hinv : HasDerivAt (fun x : ℝ => (1 - x ^ 2)⁻¹)
      (-(-(2 * s ^ 1)) / (1 - s ^ 2) ^ 2) s :=
    (((hasDerivAt_pow 2 s).const_sub 1).inv hu.ne').congr_deriv (by norm_num)
  have h : HasDerivAt (fun x => x * (1 - 3 * exp (-(1 - x ^ 2)⁻¹)))
      (1 * (1 - 3 * exp (-(1 - s ^ 2)⁻¹)) +
        s * -(3 * (exp (-(1 - s ^ 2)⁻¹) * -(-(-(2 * s ^ 1)) / (1 - s ^ 2) ^ 2)))) s :=
    (hasDerivAt_id s).mul ((hinv.neg.exp.const_mul 3).const_sub 1)
  rw [dFold, heq.deriv_eq, h.deriv, dip]
  field_simp
  ring

/-- `dip` decreases on `[1, 3/2]`. -/
theorem strictAntiOn_dip : StrictAntiOn dip (Icc 1 (3 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun v _ => (hasDerivAt_dip v).continuousAt.continuousWithinAt) fun v hv => ?_
  rw [interior_Icc] at hv
  rw [(hasDerivAt_dip v).deriv]
  exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith [hv.1, hv.2])

/-- `dip` takes the value `1` at exactly one point of `[1, ∞)`, which lies in `(1, 3/2)`. -/
theorem exists_dip_eq_one :
    ∃ v : ℝ, 1 < v ∧ v < 3 / 2 ∧ dip v = 1 ∧ ∀ w, 1 ≤ w → dip w = 1 → w = v := by
  have h1 : 1 < dip 1 := by
    rw [dip, exp_neg]
    have := exp_one_lt_three
    field_simp
    linarith [exp_pos (1 : ℝ)]
  have h2 : dip (3 / 2) < 0 := by
    unfold dip
    nlinarith [exp_pos (-(3 / 2 : ℝ))]
  obtain ⟨v, hv, hv1⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 3 / 2)
    (fun x _ => (hasDerivAt_dip x).continuousAt.continuousWithinAt)
    (show (1 : ℝ) ∈ Icc (dip (3 / 2)) (dip 1) from ⟨by linarith, h1.le⟩)
  refine ⟨v, lt_of_le_of_ne hv.1 fun e => ?_, lt_of_le_of_ne hv.2 fun e => ?_, hv1,
    fun w hw e => ?_⟩
  · rw [← e] at hv1; linarith
  · rw [e] at hv1; linarith
  · refine strictAntiOn_dip.injOn ⟨hw, ?_⟩ hv (e.trans hv1.symm)
    by_contra hlt
    have : dip w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
    linarith

/-- The folded line has exactly two critical points, `±a` with `0 < a < 1`, both simple. -/
theorem exists_dFold_eq_zero_iff :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ (∀ s, dFold s = 0 ↔ s = a ∨ s = -a) ∧
      ∀ s, dFold s = 0 → deriv dFold s ≠ 0 := by
  obtain ⟨v, h1, h2, hv, huniq⟩ := exists_dip_eq_one
  have hv0 : (0 : ℝ) < v := by linarith
  have hinv : v⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hinv0 : (0 : ℝ) < v⁻¹ := inv_pos.2 hv0
  have hsq : √(1 - v⁻¹) ^ 2 = 1 - v⁻¹ := sq_sqrt (by linarith)
  have hiff : ∀ s, dFold s = 0 ↔ s = √(1 - v⁻¹) ∨ s = -√(1 - v⁻¹) := fun s => by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, hsq]
    constructor
    · intro h
      have hs : |s| < 1 := by
        by_contra hs
        rw [dFold_of_one_le (not_lt.1 hs)] at h
        norm_num at h
      have hs2 : s ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
      rw [dFold_of_sq_lt_one hs2, sub_eq_zero] at h
      have hw : 1 ≤ (1 - s ^ 2)⁻¹ :=
        one_le_inv_iff₀.2 ⟨by linarith, by linarith [sq_nonneg s]⟩
      rw [← huniq _ hw h.symm, inv_inv]
      ring
    · intro h
      rw [dFold_of_sq_lt_one (by rw [h]; linarith), h]
      simp [hv]
  refine ⟨√(1 - v⁻¹), sqrt_pos.2 (by linarith), by rw [sqrt_lt' one_pos]; linarith, hiff,
    fun s hs => ?_⟩
  have hs2 : s ^ 2 = 1 - v⁻¹ := by
    rcases (hiff s).1 hs with rfl | rfl <;> simp [hsq]
  have hs1 : s ^ 2 < 1 := by linarith
  have heq : dFold =ᶠ[𝓝 s] fun x => 1 - dip (1 - x ^ 2)⁻¹ := by
    filter_upwards [(isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds hs1] with x hx
    exact dFold_of_sq_lt_one (by simpa using hx)
  have h0 : (1 - s ^ 2)⁻¹ = v := by rw [hs2]; simp
  have hi : HasDerivAt (fun x : ℝ => (1 - x ^ 2)⁻¹)
      (-(-(2 * s ^ 1)) / (1 - s ^ 2) ^ 2) s :=
    (((hasDerivAt_pow 2 s).const_sub 1).inv (by linarith : (1 - s ^ 2) ≠ 0)).congr_deriv
      (by norm_num)
  have h := (((hasDerivAt_dip _).comp s hi).const_sub 1).deriv
  rw [heq.deriv_eq]
  refine h.trans_ne ?_
  rw [h0, neg_ne_zero]
  refine mul_ne_zero (mul_ne_zero (by positivity) (by nlinarith)) (div_ne_zero ?_ ?_)
  · have : s ≠ 0 := fun e => by rw [e] at hs2; simp at hs2; linarith
    simpa using this
  · exact pow_ne_zero 2 (by linarith)

/-- The area function of the zigzag. -/
def area (s : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, dFold x ^ 2

/-- The derivative of the area function. -/
theorem hasDerivAt_area (s : ℝ) : HasDerivAt area (dFold s ^ 2) s :=
  ((contDiff_dFold.continuous.pow 2).integral_hasStrictDerivAt 0 s).hasDerivAt

/-- The area function is smooth. -/
@[fun_prop]
theorem contDiff_area : ContDiff ℝ ∞ area :=
  contDiff_infty_iff_deriv.2 ⟨fun s => (hasDerivAt_area s).differentiableAt, by
    rw [show deriv area = fun s => dFold s ^ 2 from funext fun s => (hasDerivAt_area s).deriv]
    exact contDiff_dFold.pow 2⟩

/-- The area function is strictly increasing. -/
theorem strictMono_area : StrictMono area := by
  intro a b hab
  obtain ⟨c, -, -, hc, -⟩ := exists_dFold_eq_zero_iff
  have hcont : Continuous fun x => dFold x ^ 2 := contDiff_dFold.continuous.pow 2
  have hex : ∃ x ∈ Icc a b, 0 < dFold x ^ 2 := by
    by_contra hno
    push Not at hno
    have hsub : Icc a b ⊆ ({c, -c} : Set ℝ) := fun x hx =>
      (hc x).1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (hno x hx) (sq_nonneg _)))
    exact Icc_infinite hab ((toFinite _).subset hsub)
  have h := intervalIntegral.integral_pos hab hcont.continuousOn (fun x _ => sq_nonneg _) hex
  have hsplit : area a + (∫ x in a..b, dFold x ^ 2) = area b :=
    intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)
  linarith

/-- The area beyond the ends of the fold. -/
theorem area_of_one_le {s : ℝ} :
    (1 ≤ s → area s = area 1 + (s - 1)) ∧ (s ≤ -1 → area s = area (-1) + (s + 1)) := by
  have hcont : Continuous fun x => dFold x ^ 2 := contDiff_dFold.continuous.pow 2
  have key : ∀ a b : ℝ, (∀ x ∈ uIcc a b, 1 ≤ |x|) → area b = area a + (b - a) := fun a b h => by
    have hi : (∫ x in a..b, dFold x ^ 2) = b - a := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun x hx => by
        simp [dFold_of_one_le (h x hx)]]
      simp
    rw [← hi]
    exact (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)).symm
  refine ⟨fun h => key 1 s fun x hx => ?_, fun h => (key (-1) s fun x hx => ?_).trans (by ring)⟩
  · rw [uIcc_of_le h] at hx
    exact hx.1.trans (le_abs_self x)
  · rw [uIcc_of_ge h] at hx
    linarith [neg_le_abs x, hx.2]

/-- The function of `x` which brings the zigzag back to the line at both ends. -/
def levelling (x : ℝ) : ℝ :=
  x + (area (-1) + 1) + (area 1 - area (-1) - 2) * smoothTransition ((x + 1) / 2)

/-- The levelling function is smooth. -/
@[fun_prop]
theorem contDiff_levelling : ContDiff ℝ ∞ levelling :=
  (contDiff_id.add contDiff_const).add
    (contDiff_const.mul
      (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)))

/-- Outside `(-1, 1)` the levelling function is the area. -/
theorem levelling_of_one_le {x : ℝ} (h : 1 ≤ |x|) : levelling x = area x := by
  rcases le_abs'.1 h with h' | h'
  · rw [area_of_one_le.2 h', levelling, smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rw [area_of_one_le.1 h', levelling, smoothTransition.one_of_one_le (by linarith)]
    ring

/-- The folded line at stage `u`. -/
def blend (u s : ℝ) : ℝ := s + u * (fold s - s)

/-- The height of the zigzag at stage `u`. -/
def height (u s : ℝ) : ℝ := u * (area s - levelling (blend u s))

/-- The slope of the zigzag. -/
def slope (s : ℝ) : ℝ := dFold s - deriv levelling (fold s)

/-- Stage `0` is the line and stage `1` the fold. -/
theorem blend_ends (s : ℝ) : blend 0 s = s ∧ blend 1 s = fold s := by simp [blend]

/-- The stages are smooth. -/
@[fun_prop]
theorem contDiff_blend : ContDiff ℝ ∞ fun p : ℝ × ℝ => blend p.1 p.2 :=
  contDiff_snd.add (contDiff_fst.mul ((contDiff_fold.comp contDiff_snd).sub contDiff_snd))

/-- The heights are smooth. -/
@[fun_prop]
theorem contDiff_height : ContDiff ℝ ∞ fun p : ℝ × ℝ => height p.1 p.2 :=
  contDiff_fst.mul ((contDiff_area.comp contDiff_snd).sub (contDiff_levelling.comp contDiff_blend))

/-- The slope is smooth. -/
@[fun_prop]
theorem contDiff_slope : ContDiff ℝ ∞ slope :=
  contDiff_dFold.sub ((contDiff_infty_iff_deriv.1 contDiff_levelling).2.comp contDiff_fold)

/-- The velocity of stage `u`. -/
theorem hasDerivAt_blend (u s : ℝ) : HasDerivAt (blend u) (1 + u * (dFold s - 1)) s :=
  (hasDerivAt_id s).add (((hasDerivAt_fold s).sub (hasDerivAt_id s)).const_mul u)

/-- The derivative of the height of stage `u`. -/
theorem hasDerivAt_height (u s : ℝ) :
    HasDerivAt (height u)
      (u * (dFold s ^ 2 - deriv levelling (blend u s) * (1 + u * (dFold s - 1)))) s :=
  ((hasDerivAt_area s).sub
    ((contDiff_levelling.differentiable (by simp) _).hasDerivAt.comp s
      (hasDerivAt_blend u s))).const_mul u

/-- The front of the zigzag has slope `slope`. -/
theorem hasDerivAt_height_one (s : ℝ) : HasDerivAt (height 1) (slope s * dFold s) s := by
  refine (hasDerivAt_height 1 s).congr_deriv ?_
  rw [(blend_ends s).2, slope]
  ring

/-- Outside `(-1, 1)` every stage is the line. -/
theorem blend_of_one_le (u : ℝ) {s : ℝ} (h : 1 ≤ |s|) : blend u s = s ∧ height u s = 0 := by
  have e : blend u s = s := by simp [blend, fold_of_one_le h]
  exact ⟨e, by simp [height, e, levelling_of_one_le h]⟩

/-- Outside `[-1, 1]` the slope vanishes. -/
theorem slope_of_one_lt {s : ℝ} (h : 1 < |s|) : slope s = 0 := by
  have he : height 1 =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with x hx
    exact (blend_of_one_le 1 (le_of_lt hx)).2
  have := (hasDerivAt_height_one s).deriv.symm.trans (he.deriv_eq.trans (deriv_const s 0))
  rwa [dFold_of_one_le h.le, mul_one] at this

/-- A stage between `0` and `1` does not move a point away from `0`. -/
theorem abs_blend_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) : |blend u s| ≤ |s| := by
  have h := abs_fold_le s
  have e : blend u s = (1 - u) * s + u * fold s := by unfold blend; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u), abs_of_nonneg hu.1]
  nlinarith [hu.1]

/-- The front of a stage passes no point twice. -/
theorem eq_of_blend_eq {u a b : ℝ} (h : blend u a = blend u b) (h' : height u a = height u b) :
    a = b := by
  rcases eq_or_ne u 0 with rfl | hu
  · simpa [blend] using h
  · have := mul_left_cancel₀ hu h'
    rw [h] at this
    exact strictMono_area.injective (sub_left_inj.1 this)

/-- Where a stage turns back its height moves on, unless it is the full zigzag. -/
theorem height_deriv_ne_zero {u s : ℝ} (h : 1 + u * (dFold s - 1) = 0) (hu : u ≠ 1) :
    u * (dFold s ^ 2 - deriv levelling (blend u s) * (1 + u * (dFold s - 1))) ≠ 0 := by
  have hu0 : u ≠ 0 := fun e => by simp [e] at h
  have hd : dFold s ≠ 0 := fun e => by rw [e] at h; exact hu (by linarith)
  rw [h, mul_zero, sub_zero]
  exact mul_ne_zero hu0 (pow_ne_zero 2 hd)

/-- At a cusp of the zigzag the slope changes at the rate of the fold. -/
theorem deriv_slope_of_dFold_eq_zero {s : ℝ} (h : dFold s = 0) :
    deriv slope s = deriv dFold s := by
  have hl : DifferentiableAt ℝ (deriv levelling) (fold s) :=
    (contDiff_infty_iff_deriv.1 contDiff_levelling).2.differentiable (by simp) _
  have := ((contDiff_dFold.differentiable (by simp) s).hasDerivAt.sub
    (hl.hasDerivAt.comp s (hasDerivAt_fold s))).deriv
  rw [show slope = fun x => dFold x - deriv levelling (fold x) from rfl]
  refine this.trans ?_
  simp [h]

end

end FurtherTheory.Legendrian
