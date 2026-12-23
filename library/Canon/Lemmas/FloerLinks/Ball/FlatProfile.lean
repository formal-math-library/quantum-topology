/-
A profile of the line that is very flat at the origin, and the radial map that it gives.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Monotone.Union

/-!
# Flat profiles

For `0 < δ` there is an increasing smooth bijection `θ` of the line which is
`r ↦ exp (-exp (1 / r))` for small positive `r`, odd, and the identity where `δ ≤ |r|`.  Its
inverse is smooth away from the origin.  Conjugation by `θ` makes every change of variable which
fixes the origin flat to the identity there.

## Main definitions and results

* `FloerLinks.LinkedBall.Flatten.doubleExp`: the function `r ↦ exp (-exp (1 / r))` for
  positive `r`, zero elsewhere.
* `FloerLinks.LinkedBall.Flatten.IsProfile`, `FloerLinks.LinkedBall.Flatten.exists_profile`.
* `FloerLinks.LinkedBall.Flatten.radial`: the radial map of a profile about the unit sphere.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace FloerLinks.LinkedBall.Flatten

/-- The function `exp (-exp (1 / r))` of positive `r`, continued by zero. -/
def doubleExp (r : ℝ) : ℝ := expNegInvGlue (expNegInvGlue r)

/-- The function `doubleExp` is smooth. -/
theorem contDiff_doubleExp : ContDiff ℝ ∞ doubleExp :=
  expNegInvGlue.contDiff.comp expNegInvGlue.contDiff

/-- It vanishes for nonpositive arguments. -/
theorem doubleExp_of_nonpos {r : ℝ} (hr : r ≤ 0) : doubleExp r = 0 := by
  simp [doubleExp, expNegInvGlue.zero_of_nonpos hr]

/-- It is positive for positive arguments. -/
theorem doubleExp_pos {r : ℝ} (hr : 0 < r) : 0 < doubleExp r :=
  expNegInvGlue.pos_of_pos (expNegInvGlue.pos_of_pos hr)

/-- For positive `r` it is `exp (-exp (1 / r))`. -/
theorem doubleExp_eq {r : ℝ} (hr : 0 < r) : doubleExp r = Real.exp (-Real.exp r⁻¹) := by
  have h : expNegInvGlue r = Real.exp (-r⁻¹) := by simp [expNegInvGlue, not_le.2 hr]
  rw [doubleExp, h]
  simp [expNegInvGlue, not_le.2 (Real.exp_pos _), ← Real.exp_neg]

/-- The function `exp (-1 / r)` is below the identity for positive `r`. -/
theorem expNegInvGlue_lt {r : ℝ} (hr : 0 < r) : expNegInvGlue r < r := by
  have h : expNegInvGlue r = Real.exp (-r⁻¹) := by simp [expNegInvGlue, not_le.2 hr]
  rw [h, Real.exp_neg]
  refine inv_lt_of_inv_lt₀ hr ?_
  linarith [Real.add_one_le_exp r⁻¹]

/-- So is `doubleExp`. -/
theorem doubleExp_lt {r : ℝ} (hr : 0 < r) : doubleExp r < r :=
  (expNegInvGlue_lt (expNegInvGlue.pos_of_pos hr)).trans (expNegInvGlue_lt hr)

/-- The derivative of `exp (-1 / r)` at positive `r`. -/
theorem exists_hasDerivAt_expNegInvGlue {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, HasDerivAt expNegInvGlue c r := by
  refine ⟨Real.exp (-r⁻¹) * (r ^ 2)⁻¹, by positivity, ?_⟩
  have h : HasDerivAt (fun x : ℝ => Real.exp (-x⁻¹)) (Real.exp (-r⁻¹) * (r ^ 2)⁻¹) r := by
    simpa using (hasDerivAt_inv hr.ne').neg.exp
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with x hx
  simp [expNegInvGlue, not_le.2 (mem_Ioi.1 hx)]

/-- `θ` is a profile of width `δ` with inverse `θ'`. -/
structure IsProfile (δ : ℝ) (θ θ' : ℝ → ℝ) : Prop where
  /-- The profile is smooth. -/
  contDiff : ContDiff ℝ ∞ θ
  /-- It is increasing. -/
  strictMono : StrictMono θ
  /-- The second function undoes it. -/
  left_inv : ∀ r, θ' (θ r) = r
  /-- The second function is undone by it. -/
  right_inv : ∀ r, θ (θ' r) = r
  /-- The inverse is smooth away from the origin. -/
  contDiffAt_inv : ∀ r ≠ 0, ContDiffAt ℝ ∞ θ' r
  /-- Near the origin, on the positive side, it is `doubleExp`. -/
  eq_doubleExp : ∀ r, 0 < r → r < δ / 2 → θ r = doubleExp r
  /-- It is odd. -/
  odd : ∀ r, θ (-r) = -θ r
  /-- It is the identity far out. -/
  eq_self : ∀ r, δ ≤ |r| → θ r = r

namespace IsProfile

variable {δ : ℝ} {θ θ' : ℝ → ℝ}

/-- A profile fixes the origin. -/
theorem map_zero (h : IsProfile δ θ θ') : θ 0 = 0 := by
  have := h.odd 0
  simp only [neg_zero] at this
  linarith

/-- Its inverse is the identity far out. -/
theorem inv_eq_self (h : IsProfile δ θ θ') {r : ℝ} (hr : δ ≤ |r|) : θ' r = r := by
  conv_lhs => rw [← h.eq_self r hr]
  exact h.left_inv r

/-- A profile keeps the inside of its width. -/
theorem abs_lt (h : IsProfile δ θ θ') {r : ℝ} (hδ : 0 < δ) (hr : |r| < δ) : |θ r| < δ := by
  have h1 := h.strictMono (_root_.abs_lt.1 hr).2
  have h2 := h.strictMono (_root_.abs_lt.1 hr).1
  rw [h.eq_self δ (by rw [abs_of_pos hδ])] at h1
  rw [h.eq_self (-δ) (by rw [abs_neg, abs_of_pos hδ])] at h2
  exact _root_.abs_lt.2 ⟨h2, h1⟩

/-- A profile keeps the sign. -/
theorem pos_iff (h : IsProfile δ θ θ') {r : ℝ} : 0 < θ r ↔ 0 < r := by
  conv_lhs => rw [← h.map_zero]
  exact h.strictMono.lt_iff_lt

/-- A profile keeps the sign. -/
theorem neg_iff (h : IsProfile δ θ θ') {r : ℝ} : θ r < 0 ↔ r < 0 := by
  conv_lhs => rw [← h.map_zero]
  exact h.strictMono.lt_iff_lt

/-- Its inverse is increasing. -/
theorem strictMono_inv (h : IsProfile δ θ θ') : StrictMono θ' := fun a b hab =>
  h.strictMono.lt_iff_lt.1 (by rwa [h.right_inv, h.right_inv])

end IsProfile

/-- The half profile: `doubleExp` near the origin, the identity beyond `δ`. -/
def halfProfile (δ r : ℝ) : ℝ :=
  doubleExp r + Real.smoothTransition ((2 * r - δ) / δ) * (r - doubleExp r)

/-- **Profiles exist.** -/
theorem exists_profile {δ : ℝ} (hδ : 0 < δ) : ∃ θ θ', IsProfile δ θ θ' := by
  set κ : ℝ → ℝ := fun r => Real.smoothTransition ((2 * r - δ) / δ) with hκdef
  have hκ : ContDiff ℝ ∞ κ :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const δ)
  have hκ0 : ∀ r, r ≤ δ / 2 → κ r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hκ1 : ∀ r, δ ≤ r → κ r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  have hκm : Monotone κ := fun a b hab => Real.smoothTransition.monotone (by gcongr)
  have hH : ∀ r, halfProfile δ r = doubleExp r + κ r * (r - doubleExp r) := fun r => rfl
  have hHs : ContDiff ℝ ∞ (halfProfile δ) :=
    contDiff_doubleExp.add (hκ.mul (contDiff_id.sub contDiff_doubleExp))
  have hH0 : ∀ r, r ≤ 0 → halfProfile δ r = 0 := fun r hr => by
    rw [hH, hκ0 r (by linarith), doubleExp_of_nonpos hr]; simp
  have hHd : ∀ r, 0 < r → 0 < deriv (halfProfile δ) r := by
    intro r hr
    obtain ⟨c₁, hc₁, h₁⟩ := exists_hasDerivAt_expNegInvGlue hr
    obtain ⟨c₂, hc₂, h₂⟩ := exists_hasDerivAt_expNegInvGlue (expNegInvGlue.pos_of_pos hr)
    have hd : HasDerivAt doubleExp (c₂ * c₁) r := h₂.comp r h₁
    have hk : HasDerivAt κ (deriv κ r) r := (hκ.differentiable (by simp) r).hasDerivAt
    have h := hd.add (hk.mul ((hasDerivAt_id r).sub hd))
    rw [show halfProfile δ = doubleExp + κ * (id - doubleExp) from rfl, h.deriv]
    have hk0 : 0 ≤ deriv κ r := hκm.deriv_nonneg
    have hk1 : κ r ≤ 1 := Real.smoothTransition.le_one _
    have hk2 : 0 ≤ κ r := Real.smoothTransition.nonneg _
    have hle : 0 ≤ id r - doubleExp r := by simpa using (doubleExp_lt hr).le
    have hm : 0 ≤ deriv κ r * (id r - doubleExp r) := mul_nonneg hk0 hle
    rcases eq_or_lt_of_le hk1 with h1 | h1
    · simp only [Pi.sub_apply] at *
      rw [h1]; linarith
    · have hp : 0 < (1 - κ r) * (c₂ * c₁) := mul_pos (by linarith) (mul_pos hc₂ hc₁)
      simp only [Pi.sub_apply] at *
      nlinarith
  set θ : ℝ → ℝ := fun r => halfProfile δ r - halfProfile δ (-r) with hθdef
  have hθs : ContDiff ℝ ∞ θ := hHs.sub (hHs.comp contDiff_neg)
  have hodd : ∀ r, θ (-r) = -θ r := fun r => by simp [hθdef]
  have hpos : ∀ r, 0 < r → 0 < deriv θ r := fun r hr => by
    have he : θ =ᶠ[𝓝 r] halfProfile δ := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      simp only [hθdef, hH0 (-x) (by linarith [mem_Ioi.1 hx]), sub_zero]
    rw [he.deriv_eq]; exact hHd r hr
  have hneg : ∀ r, r < 0 → 0 < deriv θ r := fun r hr => by
    have h := hpos (-r) (by linarith)
    have he : deriv (fun x => θ (-x)) r = -deriv θ (-r) := deriv_comp_neg (f := θ) r
    have he' : deriv (fun x => θ (-x)) r = -deriv θ r := by
      rw [show (fun x => θ (-x)) = fun x => -θ x from funext hodd]
      exact deriv.neg
    linarith
  have hmono : StrictMono θ :=
    StrictMonoOn.Iic_union_Ici (a := 0)
      (strictMonoOn_of_deriv_pos (convex_Iic 0) hθs.continuous.continuousOn fun x hx =>
        hneg x (by simpa using hx))
      (strictMonoOn_of_deriv_pos (convex_Ici 0) hθs.continuous.continuousOn fun x hx =>
        hpos x (by simpa using hx))
  have hself : ∀ r, δ ≤ |r| → θ r = r := by
    intro r hr
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h] at hr
      show halfProfile δ r - halfProfile δ (-r) = r
      rw [hH0 (-r) (by linarith), hH, hκ1 r hr]
      ring
    · rw [abs_of_nonpos h] at hr
      show halfProfile δ r - halfProfile δ (-r) = r
      rw [hH0 r h, hH, hκ1 (-r) hr]
      ring
  have hsurj : Surjective θ := by
    refine hθs.continuous.surjective ?_ ?_
    · refine tendsto_atTop_atTop.2 fun b => ⟨max b δ, fun r hr => ?_⟩
      rw [hself r ((le_max_right b δ).trans (hr.trans (le_abs_self r)))]
      exact (le_max_left b δ).trans hr
    · refine tendsto_atBot_atBot.2 fun b => ⟨min b (-δ), fun r hr => ?_⟩
      rw [hself r (by linarith [neg_le_abs r, min_le_right b (-δ)])]
      exact hr.trans (min_le_left b _)
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective θ hsurj
  refine ⟨θ, e.symm, hθs, hmono, fun r => e.symm_apply_apply r, fun r => e.apply_symm_apply r,
    fun r hr => ?_, fun r hr hr' => ?_, hodd, hself⟩
  · have hne : (e.symm r : ℝ) ≠ 0 := fun h => hr (by
      rw [← e.apply_symm_apply r, h]
      show θ 0 = 0
      simp [hθdef])
    have hd : deriv θ (e.symm r) ≠ 0 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hneg _ h).ne'
      · exact (hpos _ h).ne'
    exact e.toHomeomorph.toOpenPartialHomeomorph.contDiffAt_symm_deriv (f₀' := deriv θ (e.symm r))
      hd trivial (hθs.differentiable (by simp) _).hasDerivAt hθs.contDiffAt
  · show halfProfile δ r - halfProfile δ (-r) = doubleExp r
    rw [hH0 (-r) (by linarith), hH, hκ0 r hr'.le]
    ring

/-! ## Radial maps -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The map that moves each point along its ray, changing its signed distance to the unit sphere
by `θ`. -/
def radial (θ : ℝ → ℝ) (x : E) : E := (1 + θ (‖x‖ - 1)) • ‖x‖⁻¹ • x

/-- On the ray of a unit vector. -/
theorem radial_smul (θ : ℝ → ℝ) {u : E} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c) :
    radial θ (c • u) = (1 + θ (c - 1)) • u := by
  simp [radial, norm_smul, hu, abs_of_pos hc, smul_smul, hc.ne']

/-- Where the signed distance is fixed the point is fixed. -/
theorem radial_eq_self {θ : ℝ → ℝ} {x : E} (h : θ (‖x‖ - 1) = ‖x‖ - 1) : radial θ x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radial]
  · simp [radial, h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- The norm of the image, for a profile whose values there exceed `-1`. -/
theorem norm_radial {θ : ℝ → ℝ} {x : E} (hx : x ≠ 0) (h : -1 < θ (‖x‖ - 1)) :
    ‖radial θ x‖ = 1 + θ (‖x‖ - 1) := by
  simp [radial, norm_smul, hx, abs_of_pos (by linarith : 0 < 1 + θ (‖x‖ - 1))]

/-- The radial map of a smooth function is smooth away from the origin. -/
theorem contDiffAt_radial {θ : ℝ → ℝ} {x : E} (hx : x ≠ 0)
    (h : ContDiffAt ℝ ∞ θ (‖x‖ - 1)) : ContDiffAt ℝ ∞ (radial θ) x := by
  have hn : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) x := contDiffAt_norm ℝ hx
  exact (contDiffAt_const.add (h.comp x (hn.sub contDiffAt_const))).smul
    ((hn.inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id)

namespace IsProfile

variable {δ : ℝ} {θ θ' : ℝ → ℝ}

/-- A profile of width less than one keeps `(-1, ∞)`. -/
theorem neg_one_lt (h : IsProfile δ θ θ') (hδ : δ ≤ 1) {r : ℝ} (hr : -1 < r) : -1 < θ r := by
  have := h.strictMono hr
  rwa [h.eq_self (-1) (by simpa using hδ)] at this

/-- So does its inverse. -/
theorem neg_one_lt_inv (h : IsProfile δ θ θ') (hδ : δ ≤ 1) {r : ℝ} (hr : -1 < r) : -1 < θ' r := by
  have := h.strictMono_inv hr
  rwa [h.inv_eq_self (by simpa using hδ)] at this

/-- The radial map of the inverse undoes that of the profile. -/
theorem radial_inv_radial (h : IsProfile δ θ θ') (hδ : δ ≤ 1) (x : E) :
    radial θ' (radial θ x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radial]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hn.ne']
  have h1 := h.neg_one_lt hδ (by linarith : -1 < ‖x‖ - 1)
  rw [show radial θ x = (1 + θ (‖x‖ - 1)) • ‖x‖⁻¹ • x from rfl,
    radial_smul θ' hu (by linarith), add_sub_cancel_left, h.left_inv, add_sub_cancel,
    smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- The radial map of the profile undoes that of the inverse. -/
theorem radial_radial_inv (h : IsProfile δ θ θ') (hδ : δ ≤ 1) (x : E) :
    radial θ (radial θ' x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radial]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hn.ne']
  have h1 := h.neg_one_lt_inv hδ (by linarith : -1 < ‖x‖ - 1)
  rw [show radial θ' x = (1 + θ' (‖x‖ - 1)) • ‖x‖⁻¹ • x from rfl,
    radial_smul θ hu (by linarith), add_sub_cancel_left, h.right_inv, add_sub_cancel,
    smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- Outside the shell of its width a profile fixes every point. -/
theorem radial_eq (h : IsProfile δ θ θ') {x : E} (hx : δ ≤ |‖x‖ - 1|) : radial θ x = x :=
  radial_eq_self (h.eq_self _ hx)

/-- So does its inverse. -/
theorem radial_inv_eq (h : IsProfile δ θ θ') {x : E} (hx : δ ≤ |‖x‖ - 1|) : radial θ' x = x :=
  radial_eq_self (h.inv_eq_self hx)

/-- The radial map of a profile is smooth. -/
theorem contDiff_radial (h : IsProfile δ θ θ') (hδ : δ < 1) :
    ContDiff ℝ ∞ (radial θ : E → E) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E) (sub_pos.2 hδ)] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    refine h.radial_eq ?_
    linarith [neg_le_abs (‖y‖ - 1)]
  · exact contDiffAt_radial hx h.contDiff.contDiffAt

/-- The radial map of the inverse is smooth off the unit sphere. -/
theorem contDiffAt_radial_inv (h : IsProfile δ θ θ') (hδ : δ < 1) {x : E} (hx : ‖x‖ ≠ 1) :
    ContDiffAt ℝ ∞ (radial θ' : E → E) x := by
  rcases eq_or_ne x 0 with rfl | h0
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E) (sub_pos.2 hδ)] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    refine h.radial_inv_eq ?_
    linarith [neg_le_abs (‖y‖ - 1)]
  · exact contDiffAt_radial h0 (h.contDiffAt_inv _ (sub_ne_zero.2 hx))

end IsProfile

end FloerLinks.LinkedBall.Flatten

end
