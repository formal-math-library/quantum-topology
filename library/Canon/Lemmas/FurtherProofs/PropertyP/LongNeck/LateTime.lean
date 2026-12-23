/-
The time on a neck starts later.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TimeChange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A later start of the time

The time on a neck or on an end is changed near its start, so that it is constant before.

## Main definitions

* `FurtherProofs.PropertyP.lateTime`: the new time, which is constant for negative times.
* `FurtherProofs.PropertyP.lateNeckTime`: the same at both sides of a neck.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A time which is constant before `0` and runs from `2` on. -/
def lateTime (t : ℝ) : ℝ := (∫ s in (0 : ℝ)..t, Real.smoothTransition (s / 2)) - 1

theorem hasDerivAt_lateTime (t : ℝ) : HasDerivAt lateTime (Real.smoothTransition (t / 2)) t :=
  ((Real.smoothTransition.continuous.comp (continuous_id.div_const 2)).integral_hasStrictDerivAt 0
    t).hasDerivAt.sub_const 1

theorem contDiff_lateTime : ContDiff ℝ ∞ lateTime := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_lateTime t).differentiableAt, ?_⟩
  rw [show deriv lateTime = fun t => Real.smoothTransition (t / 2) from
    funext fun t => (hasDerivAt_lateTime t).deriv]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const 2)

theorem monotone_lateTime : Monotone lateTime :=
  monotone_of_hasDerivAt_nonneg hasDerivAt_lateTime fun _ => Real.smoothTransition.nonneg _

theorem lateTime_of_nonpos {t : ℝ} (h : t ≤ 0) : lateTime t = -1 := by
  have h1 : ∀ s ∈ uIcc 0 t, Real.smoothTransition (s / 2) = 0 := fun s hs => by
    rw [uIcc_of_ge h] at hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith [hs.2])
  rw [lateTime, intervalIntegral.integral_congr h1, intervalIntegral.integral_zero, zero_sub]

/-- The new time is symmetric about the point `(1, 1 / 2)`. -/
theorem lateTime_sub (t : ℝ) : lateTime t - lateTime (2 - t) = t - 1 := by
  have h1 : ∀ t, HasDerivAt (fun t => lateTime t - lateTime (2 - t) - t) 0 t := fun t => by
    have h2 := ((hasDerivAt_lateTime t).sub ((hasDerivAt_lateTime (2 - t)).comp t
      ((hasDerivAt_id t).const_sub 2))).sub (hasDerivAt_id t)
    have h3 := neckTime_neg 1 (t / 2 - 1 / 2)
    rw [neckTime, neckTime, sub_add_cancel, show -(t / 2 - 1 / 2) + 1 / 2 = (2 - t) / 2 by ring]
      at h3
    have h4 : Real.smoothTransition (t / 2) - Real.smoothTransition ((2 - t) / 2) * -1 - 1 = 0 := by
      linarith
    rwa [h4] at h2
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t
    1
  norm_num at h2
  linarith

theorem lateTime_of_ge {t : ℝ} (h : 2 ≤ t) : lateTime t = t - 2 := by
  have h1 := lateTime_sub t
  rw [lateTime_of_nonpos (t := 2 - t) (by linarith)] at h1
  linarith

theorem lateTime_nonpos {t : ℝ} (h : t ≤ 2) : lateTime t ≤ 0 :=
  (monotone_lateTime h).trans_eq (by rw [lateTime_of_ge le_rfl, sub_self])

theorem lateTime_pos_iff {t : ℝ} : 0 < lateTime t ↔ 2 < t := by
  rcases le_or_gt t 2 with h | h
  · exact iff_of_false (lateTime_nonpos h).not_gt h.not_gt
  · rw [lateTime_of_ge h.le, sub_pos]

theorem lateTime_lt_iff {c t : ℝ} (hc : 0 < c) : lateTime t < c ↔ t < c + 2 := by
  rcases le_total t 2 with h | h
  · exact iff_of_true ((lateTime_nonpos h).trans_lt hc) (by linarith)
  · rw [lateTime_of_ge h, sub_lt_iff_lt_add]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {σ : M → ℝ}

/-- Functions of the time with slope at most one. -/
theorem IsNeckTimeFunction.comp_real (hσ : IsNeckTimeFunction G e σ) {b b' : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hb' : ∀ t, HasDerivAt b (b' t) t) (hb1 : ∀ t, |b' t| ≤ 1) :
    IsNeckTimeFunction G e fun x => b (σ x) where
  contMDiff := hb.comp_contMDiff hσ.contMDiff
  smul g x := by rw [hσ.smul]
  abs_frameDeriv_le m x := by
    rw [frameDeriv_comp_real (hb' _).differentiableAt (hσ.contMDiff.mdifferentiableAt (by simp)),
      (hb' _).deriv, abs_mul]
    exact mul_le_one₀ (hb1 _) (abs_nonneg _) (hσ.abs_frameDeriv_le m x)

/-- The new time of a neck. -/
theorem IsNeckTimeFunction.late (hσ : IsNeckTimeFunction G e σ) (b c : ℝ) :
    IsNeckTimeFunction G e fun x => lateTime (σ x + b) - c := by
  refine hσ.comp_real (b := fun t => lateTime (t + b) - c)
    (b' := fun t => Real.smoothTransition ((t + b) / 2))
    ((contDiff_lateTime.comp (contDiff_id.add contDiff_const)).sub contDiff_const) (fun t => ?_)
    fun t => ?_
  · simpa using ((hasDerivAt_lateTime (t + b)).comp t ((hasDerivAt_id t).add_const b)).sub_const c
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _

/-- The new time on the neck of length `2 T`. -/
def lateNeckTime (T t : ℝ) : ℝ := lateTime (t + T + 2) - lateTime (t - T) - T - 1

theorem lateNeckTime_neg (T t : ℝ) : lateNeckTime T (-t) = -lateNeckTime T t := by
  have h1 := lateTime_sub (t + T + 2)
  have h2 := lateTime_sub (t - T)
  rw [show 2 - (t + T + 2) = -t - T by ring] at h1
  rw [show 2 - (t - T) = -t + T + 2 by ring] at h2
  rw [lateNeckTime, lateNeckTime]
  linarith

theorem lateNeckTime_of_lt {T t : ℝ} (h : t < T) : lateNeckTime T t = lateTime (t + T + 2) - T := by
  rw [lateNeckTime, lateTime_of_nonpos (t := t - T) (by linarith)]
  ring

theorem lateNeckTime_lt_iff {T t : ℝ} (hT : 0 < T) : lateNeckTime T t < T ↔ t < T := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! h1
    have h2 := lateTime_sub (t - T)
    have h3 := lateTime_nonpos (t := 2 - (t - T)) (by linarith)
    rw [lateNeckTime, lateTime_of_ge (by linarith)] at h
    linarith
  · rw [lateNeckTime_of_lt h]
    linarith [(lateTime_lt_iff (t := t + T + 2) (mul_pos two_pos hT)).2 (by linarith)]

/-- The new time at both sides of a neck. -/
theorem IsNeckTimeFunction.late_neck (hσ : IsNeckTimeFunction G e σ) {T : ℝ} (hT : 0 ≤ T) :
    IsNeckTimeFunction G e fun x => lateNeckTime T (σ x) := by
  refine hσ.comp_real (b := lateNeckTime T) (b' := fun t =>
    Real.smoothTransition ((t + T + 2) / 2) - Real.smoothTransition ((t - T) / 2)) ?_ (fun t => ?_)
    fun t => ?_
  · exact (((contDiff_lateTime.comp ((contDiff_id.add contDiff_const).add contDiff_const)).sub
      (contDiff_lateTime.comp (contDiff_id.sub contDiff_const))).sub contDiff_const).sub
        contDiff_const
  · have h2 := (hasDerivAt_lateTime (t + T + 2)).comp t
      (((hasDerivAt_id t).add_const T).add_const 2)
    have h3 := (hasDerivAt_lateTime (t - T)).comp t ((hasDerivAt_id t).sub_const T)
    rw [mul_one] at h2 h3
    exact ((h2.sub h3).sub_const T).sub_const 1
  · have h2 := Real.smoothTransition.monotone (show (t - T) / 2 ≤ (t + T + 2) / 2 by linarith)
    rw [abs_of_nonneg (sub_nonneg.2 h2)]
    linarith [Real.smoothTransition.le_one ((t + T + 2) / 2),
      Real.smoothTransition.nonneg ((t - T) / 2)]

/-- A half of a neck with the new time at both sides. -/
theorem IsNeckHalf.late_neck {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [MulAction G L]
    {e' : ι → (x : L) → TangentSpace I x} {i : OpenPartialHomeomorph L M} {s : L → ℝ} {T : ℝ}
    (h : IsNeckHalf G e' e i s (fun x => lateTime (σ x + (T + 2)) - T) T) (hT : 0 < T) :
    IsNeckHalf G e' e i s (fun x => lateNeckTime T (σ x)) T := by
  have h1 : ∀ x, lateTime (σ x + (T + 2)) - T < T ↔ σ x < T := fun x => by
    rw [sub_lt_iff_lt_add, ← two_mul, lateTime_lt_iff (by linarith)]
    constructor <;> intro h1 <;> linarith
  refine ⟨h.identification, h.source_eq, ?_, fun x hx => ?_, h.map_smul⟩
  · rw [h.target_eq]
    exact Set.ext fun x => (h1 x).trans (lateNeckTime_lt_iff hT).symm
  · have h2 := h.apply_eq x hx
    have h3 := (h1 (i x)).1 (by linarith)
    rw [lateNeckTime_of_lt h3, ← h2, add_assoc]

end FurtherProofs.PropertyP
