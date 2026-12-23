/-
A clock on the unit interval which is flat of doubly exponential order at both ends.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Canon.Lemmas.GaugeAnalysis.FoamIsotopy.StackLaws

/-!
# A flat clock

The function `exp (-exp (1/t))` turns multiplication by a positive number into a change of `t`
of infinite order at `0`: when `A` is a number, the time whose value is `exp A` times that at `t`
is `t / (1 + t log (1 - exp (-1/t) A))`.  The clock of width `ε` equals this function near `0`,
is symmetric about `1/2`, and is the identity on `[ε, 1 - ε]`.

## Main results

* `GaugeAnalysis.FoamIsotopy.doubleExp_div`: the formula for the changed time.
* `GaugeAnalysis.FoamIsotopy.clock`, `clockInv`: the clock and its inverse, smooth on `(0, 1)`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis.FoamIsotopy

open InstantonWeb

/-- The function `exp (-exp (1/t))`, zero at non-positive numbers. -/
def doubleExp (t : ℝ) : ℝ :=
  expNegInvGlue (expNegInvGlue t)

/-- The function `exp (-exp (1/t))` is smooth. -/
theorem contDiff_doubleExp : ContDiff ℝ ∞ doubleExp :=
  expNegInvGlue.contDiff.comp expNegInvGlue.contDiff

/-- The function `exp (-exp (1/t))` is zero at non-positive numbers. -/
theorem doubleExp_of_nonpos {t : ℝ} (ht : t ≤ 0) : doubleExp t = 0 := by
  rw [doubleExp, expNegInvGlue.zero_of_nonpos ht, expNegInvGlue.zero]

/-- The function `exp (-1/t)` at a positive number. -/
theorem expNegInvGlue_of_pos {t : ℝ} (ht : 0 < t) : expNegInvGlue t = Real.exp (-t⁻¹) := by
  simp [expNegInvGlue, not_le.2 ht]

/-- The function `exp (-1/t)` is below the identity at positive numbers. -/
theorem expNegInvGlue_lt {t : ℝ} (ht : 0 < t) : expNegInvGlue t < t := by
  rw [expNegInvGlue_of_pos ht, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) ht]
  linarith [Real.add_one_le_exp t⁻¹]

/-- The function `exp (-exp (1/t))` is below the identity at positive numbers. -/
theorem doubleExp_lt {t : ℝ} (ht : 0 < t) : doubleExp t < t :=
  (expNegInvGlue_lt (expNegInvGlue.pos_of_pos ht)).trans (expNegInvGlue_lt ht)

/-- The derivative of `exp (-1/t)` is positive at positive numbers. -/
theorem deriv_expNegInvGlue_pos {t : ℝ} (ht : 0 < t) : 0 < deriv expNegInvGlue t := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (-x⁻¹)) (Real.exp (-t⁻¹) * -(-(t ^ 2)⁻¹)) t :=
    (hasDerivAt_inv ht.ne').neg.exp
  have h' : expNegInvGlue =ᶠ[𝓝 t] fun x => Real.exp (-x⁻¹) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx using expNegInvGlue_of_pos hx
  rw [(h.congr_of_eventuallyEq h').deriv]
  have := Real.exp_pos (-t⁻¹)
  have : 0 < (t ^ 2)⁻¹ := by positivity
  rw [neg_neg]
  positivity

/-- The derivative of `exp (-exp (1/t))` is positive at positive numbers. -/
theorem deriv_doubleExp_pos {t : ℝ} (ht : 0 < t) : 0 < deriv doubleExp t := by
  have hd : Differentiable ℝ expNegInvGlue :=
    (expNegInvGlue.contDiff (n := ⊤)).differentiable (by simp)
  have h : HasDerivAt doubleExp
      (deriv expNegInvGlue (expNegInvGlue t) * deriv expNegInvGlue t) t :=
    (hd _).hasDerivAt.comp t (hd t).hasDerivAt
  rw [h.deriv]
  exact mul_pos (deriv_expNegInvGlue_pos (expNegInvGlue.pos_of_pos ht))
    (deriv_expNegInvGlue_pos ht)

/-- Multiplying `exp (-exp (1/t))` by `exp A` changes the time to
`t / (1 + t log (1 - exp (-1/t) A))`. -/
theorem doubleExp_div {t A : ℝ} (ht : 0 < t) (h1 : 0 < 1 - expNegInvGlue t * A)
    (h2 : 0 < 1 + t * Real.log (1 - expNegInvGlue t * A)) :
    doubleExp (t / (1 + t * Real.log (1 - expNegInvGlue t * A))) =
      doubleExp t * Real.exp A := by
  have hG : 0 < expNegInvGlue t := expNegInvGlue.pos_of_pos ht
  set L := Real.log (1 - expNegInvGlue t * A) with hL
  have e1 : expNegInvGlue (t / (1 + t * L)) = expNegInvGlue t / (1 - expNegInvGlue t * A) := by
    rw [expNegInvGlue_of_pos (div_pos ht h2), inv_div, expNegInvGlue_of_pos ht,
      show -((1 + t * L) / t) = -t⁻¹ - L by field_simp; ring, Real.exp_sub, hL,
      Real.exp_log h1, expNegInvGlue_of_pos ht]
  rw [doubleExp, doubleExp, e1, expNegInvGlue_of_pos (div_pos hG h1), inv_div,
    expNegInvGlue_of_pos hG, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- The amount by which the clock falls behind near `0`. -/
def clockCut (ε t : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((t - ε / 2) / (ε / 2))) * (t - doubleExp t)

/-- The clock of width `ε`. -/
def clock (ε t : ℝ) : ℝ :=
  t - clockCut ε t + clockCut ε (1 - t)

/-- The clock is symmetric about `1/2`. -/
theorem clock_one_sub (ε t : ℝ) : clock ε (1 - t) = 1 - clock ε t := by
  simp only [clock, sub_sub_cancel]
  ring

variable {ε : ℝ}

/-- The amount by which the clock falls behind is smooth. -/
theorem contDiff_clockCut (ε : ℝ) : ContDiff ℝ ∞ (clockCut ε) :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))).mul (contDiff_id.sub contDiff_doubleExp)

/-- The clock is smooth. -/
theorem contDiff_clock (ε : ℝ) : ContDiff ℝ ∞ (clock ε) :=
  (contDiff_id.sub (contDiff_clockCut ε)).add
    ((contDiff_clockCut ε).comp (contDiff_const.sub contDiff_id))

/-- The clock is not behind beyond `ε`. -/
theorem clockCut_of_le (hε : 0 < ε) {t : ℝ} (ht : ε ≤ t) : clockCut ε t = 0 := by
  rw [clockCut, Real.smoothTransition.one_of_one_le
    ((one_le_div (half_pos hε)).2 (by linarith)), sub_self, zero_mul]

/-- Near `0` the clock is `exp (-exp (1/t))`. -/
theorem clock_of_le (hε : 0 < ε) (hε' : ε < 1 / 2) {t : ℝ} (ht : t ≤ ε / 2) :
    clock ε t = doubleExp t := by
  rw [clock, clockCut, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hε).le),
    clockCut_of_le hε (by linarith)]
  ring

/-- The clock is the identity on `[ε, 1 - ε]`. -/
theorem clock_of_mem (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc ε (1 - ε)) : clock ε t = t := by
  rw [clock, clockCut_of_le hε ht.1, clockCut_of_le hε (by linarith [ht.2])]
  ring

/-- The clock stands at zero at non-positive times. -/
theorem clock_of_nonpos (hε : 0 < ε) (hε' : ε < 1 / 2) {t : ℝ} (ht : t ≤ 0) : clock ε t = 0 := by
  rw [clock_of_le hε hε' (by linarith), doubleExp_of_nonpos ht]

/-- The clock stands at one from time one on. -/
theorem clock_of_one_le (hε : 0 < ε) (hε' : ε < 1 / 2) {t : ℝ} (ht : 1 ≤ t) :
    clock ε t = 1 := by
  have h := clock_one_sub ε t
  rw [clock_of_nonpos hε hε' (by linarith)] at h
  linarith

/-- The amount by which the clock falls behind grows slower than the time. -/
theorem deriv_clockCut_lt (hε : 0 < ε) {u : ℝ} (hu : 0 < u) : deriv (clockCut ε) u < 1 := by
  have hS : HasDerivAt (fun v => 1 - Real.smoothTransition ((v - ε / 2) / (ε / 2)))
      (-(deriv Real.smoothTransition ((u - ε / 2) / (ε / 2)) * (1 / (ε / 2)))) u :=
    (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp u
      (((hasDerivAt_id u).sub_const _).div_const _)).const_sub 1
  have hE : HasDerivAt (fun v => v - doubleExp v) (1 - deriv doubleExp u) u :=
    (hasDerivAt_id u).sub (contDiff_doubleExp.differentiable (by simp) u).hasDerivAt
  have h : HasDerivAt (clockCut ε) _ u := hS.mul hE
  rw [h.deriv]
  set χ := Real.smoothTransition ((u - ε / 2) / (ε / 2))
  have h0 := mul_nonneg
    (mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg (x := (u - ε / 2) / (ε / 2)))
      (by positivity : (0 : ℝ) ≤ 1 / (ε / 2))) (sub_pos.2 (doubleExp_lt hu)).le
  have h1 : χ ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 ≤ χ := Real.smoothTransition.nonneg _
  have h3 := deriv_doubleExp_pos hu
  rcases eq_or_lt_of_le h2 with h4 | h4
  · nlinarith
  · nlinarith

/-- The amount by which the clock falls behind is constant beyond `ε`. -/
theorem deriv_clockCut_eq_zero (hε : 0 < ε) {u : ℝ} (hu : ε < u) : deriv (clockCut ε) u = 0 := by
  have h : clockCut ε =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hu] with v hv using clockCut_of_le hε (le_of_lt hv)
  rw [h.deriv_eq, deriv_const]

/-- The clock runs forward on `(0, 1)`. -/
theorem deriv_clock_pos (hε : 0 < ε) (hε' : ε < 1 / 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (clock ε) t := by
  have hd : Differentiable ℝ (clockCut ε) := (contDiff_clockCut ε).differentiable (by simp)
  have h : HasDerivAt (clock ε) (1 - deriv (clockCut ε) t + deriv (clockCut ε) (1 - t) * -1) t :=
    ((hasDerivAt_id t).sub (hd t).hasDerivAt).add
      ((hd (1 - t)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub 1))
  rw [h.deriv]
  rcases lt_or_ge ε t with h' | h'
  · rw [deriv_clockCut_eq_zero hε h']
    linarith [deriv_clockCut_lt hε (u := 1 - t) (by linarith [ht.2])]
  · rw [deriv_clockCut_eq_zero hε (u := 1 - t) (by linarith)]
    linarith [deriv_clockCut_lt hε ht.1]

/-- The clock is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_clock (hε : 0 < ε) (hε' : ε < 1 / 2) :
    StrictMonoOn (clock ε) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (contDiff_clock ε).continuous.continuousOn
    fun t ht => deriv_clock_pos hε hε' (by simpa using ht)

/-- The clock always stands in `[0, 1]`. -/
theorem clock_mem_Icc (hε : 0 < ε) (hε' : ε < 1 / 2) (t : ℝ) : clock ε t ∈ Icc (0 : ℝ) 1 := by
  rcases le_total t 0 with h | h
  · simp [clock_of_nonpos hε hε' h]
  rcases le_total 1 t with h' | h'
  · simp [clock_of_one_le hε hε' h']
  have hm := (strictMonoOn_clock hε hε').monotoneOn
  exact ⟨clock_of_nonpos hε hε' le_rfl ▸ hm (left_mem_Icc.2 zero_le_one) ⟨h, h'⟩ h,
    clock_of_one_le hε hε' le_rfl ▸ hm ⟨h, h'⟩ (right_mem_Icc.2 zero_le_one) h'⟩

/-- The inverse of the clock on `[0, 1]`. -/
def clockInv (ε y : ℝ) : ℝ :=
  Function.invFunOn (clock ε) (Icc 0 1) y

/-- The inverse of the clock undoes the clock. -/
theorem clockInv_clock (hε : 0 < ε) (hε' : ε < 1 / 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    clockInv ε (clock ε t) = t :=
  (strictMonoOn_clock hε hε').injOn.leftInvOn_invFunOn ht

/-- Every time of `[0, 1]` is shown by the clock, at the time given by its inverse. -/
theorem clock_clockInv (hε : 0 < ε) (hε' : ε < 1 / 2) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    clockInv ε y ∈ Icc (0 : ℝ) 1 ∧ clock ε (clockInv ε y) = y := by
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (f := clock ε) zero_le_one
    (contDiff_clock ε).continuous.continuousOn
    (by rwa [clock_of_nonpos hε hε' le_rfl, clock_of_one_le hε hε' le_rfl])
  rw [clockInv_clock hε hε' ht]
  exact ⟨ht, rfl⟩

/-- The inverse of the clock is symmetric about `1/2`. -/
theorem clockInv_one_sub (hε : 0 < ε) (hε' : ε < 1 / 2) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    clockInv ε (1 - y) = 1 - clockInv ε y := by
  obtain ⟨h1, h2⟩ := clock_clockInv hε hε' hy
  conv_lhs => rw [← h2, ← clock_one_sub]
  exact clockInv_clock hε hε' ⟨by linarith [h1.2], by linarith [h1.1]⟩

/-- The inverse of the clock is smooth inside `[0, 1]`. -/
theorem contDiffAt_clockInv (hε : 0 < ε) (hε' : ε < 1 / 2) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (clockInv ε) y := by
  obtain ⟨h1, h2⟩ := clock_clockInv hε hε' (Ioo_subset_Icc_self hy)
  set t := clockInv ε y
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨h1.1.lt_of_ne fun e => ?_, h1.2.lt_of_ne fun e => ?_⟩
    · rw [← e, clock_of_nonpos hε hε' le_rfl] at h2
      linarith [hy.1]
    · rw [e, clock_of_one_le hε hε' le_rfl] at h2
      linarith [hy.2]
  have hd : HasDerivAt (clock ε) (deriv (clock ε) t) t :=
    ((contDiff_clock ε).differentiable (by simp) t).hasDerivAt
  have hinj : Function.Injective (ContinuousLinearMap.toSpanSingleton ℝ (deriv (clock ε) t)) :=
    fun a b hab => mul_right_cancel₀ (deriv_clock_pos hε hε' ht).ne'
      (by simpa using hab)
  have h := contDiffAt_of_leftInverse (ι := clockInv ε) (contDiff_clock ε).contDiffAt
    hd.hasFDerivAt hinj (Ioo_mem_nhds ht.1 ht.2)
    (fun z hz => clockInv_clock hε hε' (Ioo_subset_Icc_self hz))
  rwa [h2] at h

variable {K₀ K₁ : Web}

/-- A foam which is a product within `ε` of its ends is not changed by the clock. -/
theorem mem_clock_iff (F : Foam K₀ K₁) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (h0 : ∀ (t : ℝ) (x : Space), 0 ≤ t → t ≤ ε → ((t, x) ∈ F.carrier ↔ x ∈ K₀.carrier))
    (h1 : ∀ (t : ℝ) (x : Space), 1 - ε ≤ t → t ≤ 1 → ((t, x) ∈ F.carrier ↔ x ∈ K₁.carrier))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Space) :
    (clock ε t, x) ∈ F.carrier ↔ (t, x) ∈ F.carrier := by
  have hm := (strictMonoOn_clock hε hε').monotoneOn
  have hc := clock_mem_Icc hε hε' t
  rcases le_or_gt t ε with h | h
  · rw [h0 t x ht.1 h, h0 _ x hc.1 ?_]
    calc clock ε t ≤ clock ε ε := hm ht ⟨hε.le, by linarith⟩ h
      _ = ε := clock_of_mem hε ⟨le_rfl, by linarith⟩
  rcases le_or_gt (1 - ε) t with h' | h'
  · rw [h1 t x h' ht.2, h1 _ x ?_ hc.2]
    calc 1 - ε = clock ε (1 - ε) := (clock_of_mem hε ⟨by linarith, le_rfl⟩).symm
      _ ≤ clock ε t := hm ⟨by linarith, by linarith⟩ ht h'
  · rw [clock_of_mem hε ⟨h.le, h'.le⟩]

end GaugeAnalysis.FoamIsotopy

end
