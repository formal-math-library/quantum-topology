/-
A smooth convex maximum.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth maximum

`HandleCalculus.softAbs ε` is a smooth convex function which is `|u|` for `ε ≤ |u|` and has slope
in `[-1, 1]`; `HandleCalculus.softMax ε x y` is the smooth maximum made from it, equal to
`max x y` where `2 ε ≤ |x - y|` and increasing, with total slope one, in both arguments.

* `HandleCalculus.softAbs_eq_abs`, `HandleCalculus.abs_le_softAbs`: comparison with `|u|`.
* `HandleCalculus.softMax_eq_max`, `HandleCalculus.hasFDerivAt_softMax`: the smooth maximum.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HandleCalculus

/-- A smooth odd increasing step from `-1` at `-ε` to `1` at `ε`. -/
def softSign (ε u : ℝ) : ℝ :=
  Real.smoothTransition ((u + ε) / (2 * ε)) - Real.smoothTransition ((-u + ε) / (2 * ε))

/-- The smooth convex absolute value. -/
def softAbs (ε u : ℝ) : ℝ := ε + ∫ x in (-ε)..u, softSign ε x

variable {ε : ℝ}

theorem contDiff_softSign (ε : ℝ) : ContDiff ℝ ∞ (softSign ε) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_neg.add contDiff_const).div_const _))

theorem softSign_neg (ε u : ℝ) : softSign ε (-u) = -softSign ε u := by
  simp [softSign]

theorem abs_softSign_le_one (ε u : ℝ) : |softSign ε u| ≤ 1 := by
  rw [softSign, abs_le]
  constructor <;>
    linarith [Real.smoothTransition.le_one ((u + ε) / (2 * ε)),
      Real.smoothTransition.le_one ((-u + ε) / (2 * ε)),
      Real.smoothTransition.nonneg ((u + ε) / (2 * ε)),
      Real.smoothTransition.nonneg ((-u + ε) / (2 * ε))]

theorem softSign_eq_one (hε : 0 < ε) {u : ℝ} (hu : ε ≤ u) : softSign ε u = 1 := by
  rw [softSign, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith),
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), sub_zero]

theorem softSign_eq_neg_one (hε : 0 < ε) {u : ℝ} (hu : u ≤ -ε) : softSign ε u = -1 := by
  have h := softSign_eq_one hε (u := -u) (by linarith)
  rw [softSign_neg] at h
  linarith

theorem hasDerivAt_softAbs (ε u : ℝ) : HasDerivAt (softAbs ε) (softSign ε u) u :=
  (intervalIntegral.integral_hasDerivAt_right
    ((contDiff_softSign ε).continuous.intervalIntegrable _ _)
    ((contDiff_softSign ε).continuous.stronglyMeasurableAtFilter _ _)
    (contDiff_softSign ε).continuous.continuousAt).const_add ε

theorem contDiff_softAbs (ε : ℝ) : ContDiff ℝ ∞ (softAbs ε) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun u => (hasDerivAt_softAbs ε u).differentiableAt, ?_⟩
  rw [show deriv (softAbs ε) = softSign ε from funext fun u => (hasDerivAt_softAbs ε u).deriv]
  exact contDiff_softSign ε

theorem softAbs_neg_self (ε : ℝ) : softAbs ε (-ε) = ε := by simp [softAbs]

/-- The smooth absolute value is even. -/
theorem softAbs_neg (ε u : ℝ) : softAbs ε (-u) = softAbs ε u := by
  have h : ∀ x, HasDerivAt (fun x => softAbs ε (-x) - softAbs ε x) 0 x := fun x => by
    have h1 := (hasDerivAt_softAbs ε (-x)).comp x (hasDerivAt_neg x)
    exact (h1.sub (hasDerivAt_softAbs ε x)).congr_deriv (by rw [softSign_neg]; ring)
  have := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) u 0
  simpa [sub_eq_zero] using this

theorem softAbs_of_le (hε : 0 < ε) {u : ℝ} (hu : u ≤ -ε) : softAbs ε u = -u := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [softAbs_neg_self]
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (softAbs ε) (softSign ε) hu
    (contDiff_softAbs ε).continuous.continuousOn fun x _ => hasDerivAt_softAbs ε x
  rw [softSign_eq_neg_one hε hx.2.le, softAbs_neg_self, eq_div_iff (by linarith)] at he
  linarith

/-- Away from zero it is the absolute value. -/
theorem softAbs_eq_abs (hε : 0 < ε) {u : ℝ} (hu : ε ≤ |u|) : softAbs ε u = |u| := by
  rcases le_abs.1 hu with h | h
  · rw [← softAbs_neg, softAbs_of_le hε (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [softAbs_of_le hε (by linarith), abs_of_nonpos (by linarith)]

/-- It is at least the absolute value. -/
theorem abs_le_softAbs (hε : 0 < ε) (u : ℝ) : |u| ≤ softAbs ε u := by
  have h₀ : ∀ x ≤ (0 : ℝ), -x ≤ softAbs ε x := fun x _ => by
    rcases le_or_gt x (-ε) with h | h
    · rw [softAbs_of_le hε h]
    obtain ⟨y, -, he⟩ := exists_hasDerivAt_eq_slope (softAbs ε) (softSign ε) h
      (contDiff_softAbs ε).continuous.continuousOn fun x _ => hasDerivAt_softAbs ε x
    rw [softAbs_neg_self, eq_div_iff (by linarith)] at he
    nlinarith [(abs_le.1 (abs_softSign_le_one ε y)).1]
  rcases le_or_gt u 0 with h | h
  · rw [abs_of_nonpos h]; exact h₀ u h
  · rw [abs_of_pos h, ← softAbs_neg]; linarith [h₀ (-u) (by linarith)]

/-- The smooth maximum. -/
def softMax (ε x y : ℝ) : ℝ := (x + y) / 2 + softAbs ε ((x - y) / 2)

theorem contDiff_softMax (ε : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => softMax ε p.1 p.2 :=
  ((contDiff_fst.add contDiff_snd).div_const 2).add
    ((contDiff_softAbs ε).comp ((contDiff_fst.sub contDiff_snd).div_const 2))

theorem max_le_softMax (hε : 0 < ε) (x y : ℝ) : max x y ≤ softMax ε x y := by
  have := abs_le.1 (abs_le_softAbs hε ((x - y) / 2))
  rw [softMax, max_le_iff]
  constructor <;> linarith

theorem softMax_eq_max (hε : 0 < ε) {x y : ℝ} (h : 2 * ε ≤ |x - y|) :
    softMax ε x y = max x y := by
  rw [softMax, softAbs_eq_abs hε (by rw [abs_div, abs_two]; linarith), abs_div, abs_two]
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonpos (by linarith), max_eq_right hxy]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left hxy]; ring

/-- The slopes of the smooth maximum are convex weights, each `0` or `1` far from the diagonal. -/
theorem hasFDerivAt_softMax (ε : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => softMax ε p.1 p.2)
      (((1 + softSign ε ((p.1 - p.2) / 2)) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 - softSign ε ((p.1 - p.2) / 2)) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 + q.2) / 2)
      ((2 : ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    simpa [div_eq_inv_mul] using
      ((hasFDerivAt_fst (p := p)).add (hasFDerivAt_snd (p := p))).const_mul (2 : ℝ)⁻¹
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 - q.2) / 2)
      ((2 : ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    simpa [div_eq_inv_mul] using
      ((hasFDerivAt_fst (p := p)).sub (hasFDerivAt_snd (p := p))).const_mul (2 : ℝ)⁻¹
  refine (h1.add ((hasDerivAt_softAbs ε _).comp_hasFDerivAt p h2)).congr_fderiv ?_
  ext <;> simp <;> ring

end HandleCalculus

end
