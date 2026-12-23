/-
A smooth increasing change of time from a given one to the identity.
-/
import Canon.Lemmas.Analysis.SmoothWave
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Blending times

An increasing time `τ` of a variable `t` is turned into an increasing time which still is `τ`
while `τ` is below a negative value `a` and is `t` itself for `t` near zero, provided `τ` has
passed `a + η` there, where `a + η < 0`.  Nothing else about `τ` enters.

## Main definitions

* `HandleCalculus.boundedTime`: increasing, above `-1`, the identity from `-1/4` on.
* `HandleCalculus.retime a η τ t`: the blend.

## Main results

* `HandleCalculus.retime_of_le`, `HandleCalculus.retime_eq_self`.
* `HandleCalculus.exists_hasDerivAt_retime`: it increases.
-/

noncomputable section

open Set
open scoped ContDiff Topology

namespace HandleCalculus

/-- An increasing function above `-1` which is the identity from `-1/4` on. -/
def boundedTime (x : ℝ) : ℝ :=
  (1 - Real.smoothTransition (4 * x + 2)) * (Real.exp x / 2 - 1) +
    Real.smoothTransition (4 * x + 2) * x

/-- The bounded time is smooth. -/
theorem contDiff_boundedTime : ContDiff ℝ ∞ boundedTime := by
  unfold boundedTime
  fun_prop

/-- From `-1/4` on the bounded time is the identity. -/
theorem boundedTime_of_le {x : ℝ} (hx : -1 / 4 ≤ x) : boundedTime x = x := by
  simp [boundedTime, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 * x + 2 by linarith)]

/-- The bounded time is above `-1`. -/
theorem neg_one_lt_boundedTime (x : ℝ) : -1 < boundedTime x := by
  unfold boundedTime
  have h0 := Real.smoothTransition.nonneg (4 * x + 2)
  have h1 := Real.smoothTransition.le_one (4 * x + 2)
  have he := Real.exp_pos x
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    linarith
  · have hx : -1 < x := by
      by_contra hx
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)] at h
      exact lt_irrefl _ h
    nlinarith [mul_pos h (show 0 < x + 1 by linarith),
      mul_nonneg (sub_nonneg.2 h1) he.le]

/-- The bounded time increases. -/
theorem exists_hasDerivAt_boundedTime (x : ℝ) : ∃ d > 0, HasDerivAt boundedTime d x := by
  have hs : HasDerivAt (fun y => Real.smoothTransition (4 * y + 2))
      (deriv Real.smoothTransition (4 * x + 2) * 4) x :=
    (Real.hasDerivAt_smoothTransition _).comp x
      (by simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).add_const 2)
  refine ⟨_, ?_, (((hasDerivAt_const x (1 : ℝ)).sub hs).mul
    (((Real.hasDerivAt_exp x).div_const 2).sub_const 1)).add (hs.mul (hasDerivAt_id x))⟩
  have h0 := Real.smoothTransition.nonneg (4 * x + 2)
  have h1 := Real.smoothTransition.le_one (4 * x + 2)
  have he := Real.exp_pos x
  have hd := Real.deriv_smoothTransition_nonneg (4 * x + 2)
  -- where the transition happens the upper function is below the identity
  have hgap : 0 ≤ deriv Real.smoothTransition (4 * x + 2) * (x - (Real.exp x / 2 - 1)) := by
    rcases le_or_gt x (-1 / 2) with hx | hx
    · have : deriv Real.smoothTransition (4 * x + 2) = 0 :=
        IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
          rw [Real.smoothTransition.zero_of_nonpos (show 4 * x + 2 ≤ 0 by linarith)]
          exact Real.smoothTransition.nonneg y)
      simp [this]
    · rcases le_or_gt x (-1 / 4) with hx1 | hx1
      · refine mul_nonneg hd ?_
        linarith [Real.exp_le_one_iff.2 (show x ≤ 0 by linarith)]
      · have : deriv Real.smoothTransition (4 * x + 2) = 0 :=
          IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
            rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 * x + 2 by linarith)]
            exact Real.smoothTransition.le_one y)
        simp [this]
  simp only [Pi.sub_apply]
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) he.le]

/-- The blend of the time `τ` at `t` with the identity: it is `τ` while `τ ≤ a`. -/
def retime (a η τ t : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((τ - a) / (η / 2))) * τ +
    Real.smoothTransition ((τ - a) / (η / 2)) *
      (-(a + η / 2) * boundedTime (t / -(a + η / 2)))

variable {a η : ℝ}

/-- Below `a` the blend is the given time. -/
theorem retime_of_le (hη : 0 < η) {τ : ℝ} (h : τ ≤ a) (t : ℝ) : retime a η τ t = τ := by
  simp [retime, Real.smoothTransition.zero_of_nonpos
    (show (τ - a) / (η / 2) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]

/-- Once the given time has passed `a + η`, the blend is the identity near zero. -/
theorem retime_eq_self (hη : 0 < η) (ha : a + η < 0) {τ t : ℝ} (h : a + η / 2 ≤ τ)
    (ht : (a + η / 2) / 4 ≤ t) : retime a η τ t = t := by
  have hw : 0 < -(a + η / 2) := by linarith
  rw [retime, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith),
    boundedTime_of_le (by rw [le_div_iff₀ hw]; linarith), mul_div_cancel₀ _ hw.ne']
  ring

/-- Once the given time has passed `a`, so has the blend. -/
theorem lt_retime (hη : 0 < η) (ha : a + η < 0) {τ : ℝ} (h : a < τ) (t : ℝ) :
    a < retime a η τ t := by
  have hw : 0 < -(a + η / 2) := by linarith
  have h0 := Real.smoothTransition.nonneg ((τ - a) / (η / 2))
  have h1 := Real.smoothTransition.le_one ((τ - a) / (η / 2))
  have hG : a < -(a + η / 2) * boundedTime (t / -(a + η / 2)) := by
    nlinarith [mul_lt_mul_of_pos_left (neg_one_lt_boundedTime (t / -(a + η / 2))) hw]
  unfold retime
  rcases h0.eq_or_lt with h' | h'
  · rw [← h']
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h.le), mul_pos h' (sub_pos.2 hG)]

/-- The blend is smooth in all its arguments. -/
theorem contDiffAt_retime (hη : 0 < η) (ha : a + η < 0) (τ t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => retime p.1 p.2.1 p.2.2.1 p.2.2.2) (a, η, τ, t) := by
  have hw : -(a + η / 2) ≠ 0 := by linarith
  have hη' : η / 2 ≠ 0 := by positivity
  unfold retime
  have hB := contDiff_boundedTime
  fun_prop (disch := assumption)

/-- The blend increases where the given time does. -/
theorem exists_hasDerivAt_retime (hη : 0 < η) (ha : a + η < 0) {τ : ℝ → ℝ} {t d : ℝ}
    (hd : 0 < d) (hτ : HasDerivAt τ d t) :
    ∃ e > 0, HasDerivAt (fun s => retime a η (τ s) s) e t := by
  have hw : 0 < -(a + η / 2) := by linarith
  obtain ⟨g, hg, hgd⟩ := exists_hasDerivAt_boundedTime (t / -(a + η / 2))
  set χ := fun s => Real.smoothTransition ((τ s - a) / (η / 2))
  have hχ : HasDerivAt χ (deriv Real.smoothTransition ((τ t - a) / (η / 2)) * (d / (η / 2))) t :=
    (Real.hasDerivAt_smoothTransition _).comp t ((hτ.sub_const a).div_const _)
  have hG : HasDerivAt (fun s => -(a + η / 2) * boundedTime (s / -(a + η / 2))) g t := by
    have := (hgd.comp t ((hasDerivAt_id t).div_const (-(a + η / 2)))).const_mul (-(a + η / 2))
    refine this.congr_deriv ?_
    rw [mul_left_comm, mul_one_div_cancel hw.ne', mul_one]
  refine ⟨_, ?_, (((hasDerivAt_const t (1 : ℝ)).sub hχ).mul hτ).add (hχ.mul hG)⟩
  have h0 : 0 ≤ χ t := Real.smoothTransition.nonneg _
  have h1 : χ t ≤ 1 := Real.smoothTransition.le_one _
  have hgap : 0 ≤ deriv Real.smoothTransition ((τ t - a) / (η / 2)) * (d / (η / 2)) *
      (-(a + η / 2) * boundedTime (t / -(a + η / 2)) - τ t) := by
    rcases lt_or_ge (τ t) (a + η / 2) with h | h
    · refine mul_nonneg (mul_nonneg (Real.deriv_smoothTransition_nonneg _) (by positivity)) ?_
      nlinarith [mul_lt_mul_of_pos_left (neg_one_lt_boundedTime (t / -(a + η / 2))) hw]
    · have : deriv Real.smoothTransition ((τ t - a) / (η / 2)) = 0 :=
        IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
          rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ (τ t - a) / (η / 2) by
            rw [le_div_iff₀ (by linarith)]; linarith)]
          exact Real.smoothTransition.le_one y)
      simp [this]
  simp only [Pi.sub_apply]
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) hd.le, mul_pos h hg]

end HandleCalculus

end
