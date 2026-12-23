/-
Manifolds with a long neck, and the halves of which they consist.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Cut

/-!
# Long necks

An orbifold `M` with a long neck is the union of two halves, which overlap in the neck.  Each half
is a part of an orbifold with an infinite end.  Nothing is assumed about the slices of the neck,
which may have several components.  So two ends of one orbifold are joined in the same way: the
second half is a cylinder, and the neck has two components.

Functions of the time on the neck, divided by its length, are cut-offs which vary slowly.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.IsNeckTime T s`: the time, extended to the orbifold.
* `FurtherProofs.Orbifold.MetricFrame.IsNeckHalf T' T j s σ r`: one half.
* `FurtherProofs.Orbifold.LongNeck T₁ s₁ T₂ s₂ T r`: a neck of length `2 r` and its halves.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsNeckHalf.isSharedCutoff`: functions of the time as
  cut-offs.
* `FurtherProofs.Orbifold.LongNeck.isSharedCutoff`: the cut-off on a half.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold
open FurtherProofs.InstantonKnot (abs_deriv_neckLeft_le neckRight_eq neckSlope)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' L n} {j : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {r D : ℝ}

namespace MetricFrame

/-- The function `s` is the time on a neck or an end, extended to the orbifold. -/
structure IsNeckTime (T : MetricFrame I M n) (s : M → ℝ) : Prop where
  contMDiff : IsSmoothFunction I s
  sum_sq_frameDeriv_le (x : M) : ∑ i, T.frameDeriv i s x ^ 2 ≤ 1

/-- The time in the other direction. -/
theorem IsNeckTime.neg (h : T.IsNeckTime σ) : T.IsNeckTime fun x => -σ x where
  contMDiff := h.contMDiff.neg
  sum_sq_frameDeriv_le x := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (h.sum_sq_frameDeriv_le x)
    have h1 := T.frameDeriv_clm_apply i (-ContinuousLinearMap.id ℝ ℝ)
      (h.contMDiff.isDiffFunctionAt x)
    exact (congrArg (· ^ 2) h1).trans (neg_sq _)

/-- The gradient of a function of the time. -/
theorem IsNeckTime.sum_sq_frameDeriv_comp_le (h : T.IsNeckTime σ) (hr : 0 < r) {p : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hD : ∀ t, |deriv p t| ≤ D) (x : M) :
    ∑ i, T.frameDeriv i (fun y => p (σ y / r)) x ^ 2 ≤ (D / r) ^ 2 := by
  have h3 : HasDerivAt (fun t => p (t / r)) (deriv p (σ x / r) * (1 / r)) (σ x) :=
    ((hp.differentiable (by simp)).differentiableAt.hasDerivAt).comp (σ x)
      ((hasDerivAt_id (σ x)).div_const r)
  have h4 (i : Fin n) : T.frameDeriv i (fun y => p (σ y / r)) x ^ 2 =
      (deriv p (σ x / r) / r) ^ 2 * T.frameDeriv i σ x ^ 2 := by
    rw [T.frameDeriv_comp_real i (p := fun t => p (t / r)) h3.differentiableAt
      (h.contMDiff.isDiffFunctionAt _), h3.deriv, mul_pow, mul_one_div]
  simp only [h4, ← Finset.mul_sum]
  refine (mul_le_of_le_one_right (sq_nonneg _) (h.sum_sq_frameDeriv_le x)).trans ?_
  rw [div_pow, div_pow, ← sq_abs (deriv p _)]
  gcongr
  exact hD _

/-- The part `σ < r` of the orbifold `M` is identified with the part `s < 2 r` of the orbifold `L`
with an infinite end. -/
structure IsNeckHalf (T' : MetricFrame I' L n) (T : MetricFrame I M n)
    (j : OpenPartialHomeomorph L M) (s : L → ℝ) (σ : M → ℝ) (r : ℝ) : Prop where
  toIsIdentification : T'.IsIdentification T j
  source_eq : j.source = {x | s x < 2 * r}
  target_eq : j.target = {y | σ y < r}
  apply_eq (x : L) : s x < 2 * r → σ (j x) = s x - r

/-- **Functions of the time** on a half as cut-offs. -/
theorem IsNeckHalf.isSharedCutoff (h : T'.IsNeckHalf T j s σ r) (hs : T'.IsNeckTime s)
    (hσ : T.IsNeckTime σ) (hr : 0 < r) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hp1 : ∀ t, |p t| ≤ 1)
    {q : ℝ} (hq : q < 1) (hp0 : ∀ t, q ≤ t → p t = 0) (hD : ∀ t, |deriv p t| ≤ D) :
    T'.IsSharedCutoff T j (D / r) (fun x => p (s x / r - 1)) fun y => p (σ y / r) := by
  have hc : Continuous s := hs.contMDiff.continuous
  have hc' : Continuous σ := hσ.contMDiff.continuous
  refine ⟨h.toIsIdentification, ?_, ?_, ?_, ?_, fun x hx => ?_, fun y => hp1 _, ?_, fun y => ?_⟩
  · exact hp.comp_contMDiff (((contDiff_id.div_const r).sub contDiff_const).comp_contMDiff
      hs.contMDiff)
  · exact hp.comp_contMDiff ((contDiff_id.div_const r).comp_contMDiff hσ.contMDiff)
  · refine (closure_minimal (t := {x | s x / r ≤ q + 1}) (fun x hx => ?_)
      (isClosed_le (hc.div_const r) continuous_const)).trans fun x hx => ?_
    · by_contra h1
      have h2 : q + 1 < s x / r := not_le.1 h1
      exact hx (hp0 _ (by linarith))
    · rw [h.source_eq]
      exact (div_lt_iff₀ hr).1 ((show s x / r ≤ q + 1 from hx).trans_lt (by linarith))
  · refine (closure_minimal (t := {y | σ y / r ≤ q}) (fun y hy => ?_)
      (isClosed_le (hc'.div_const r) continuous_const)).trans fun y hy => ?_
    · by_contra h2
      exact hy (hp0 _ (not_le.1 h2).le)
    · rw [h.target_eq]
      exact (div_lt_one hr).1 ((show σ y / r ≤ q from hy).trans_lt hq)
  · rw [h.source_eq] at hx
    show p (σ (j x) / r) = _
    rw [h.apply_eq x hx, sub_div, div_self hr.ne']
  · exact div_nonneg ((abs_nonneg _).trans (hD 0)) hr.le
  · exact hσ.sum_sq_frameDeriv_comp_le hr hp hD y

end MetricFrame

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I'' R] {T'' : MetricFrame I'' R n} {s' : R → ℝ}

/-- The orbifold with the frame `T` has a neck of length `2 r`.  Its halves are parts of orbifolds
with infinite ends, whose times are `s` and `s'`. -/
structure LongNeck (T' : MetricFrame I' L n) (s : L → ℝ) (T'' : MetricFrame I'' R n) (s' : R → ℝ)
    (T : MetricFrame I M n) (r : ℝ) where
  /-- The identification of the left half. -/
  left : OpenPartialHomeomorph L M
  /-- The identification of the right half. -/
  right : OpenPartialHomeomorph R M
  /-- The time on the neck, from `-r` to `r`. -/
  time : M → ℝ
  pos : 0 < r
  isNeckTime : T.IsNeckTime time
  isNeckTime_left : T'.IsNeckTime s
  isNeckTime_right : T''.IsNeckTime s'
  isNeckHalf_left : T'.IsNeckHalf T left s time r
  isNeckHalf_right : T''.IsNeckHalf T right s' (fun y => -time y) r

namespace LongNeck

/-- The neck seen from the other side. -/
@[simps]
def swap (X : LongNeck T' s T'' s' T r) : LongNeck T'' s' T' s T r where
  left := X.right
  right := X.left
  time y := -X.time y
  pos := X.pos
  isNeckTime := X.isNeckTime.neg
  isNeckTime_left := X.isNeckTime_right
  isNeckTime_right := X.isNeckTime_left
  isNeckHalf_left := X.isNeckHalf_right
  isNeckHalf_right := by simpa using X.isNeckHalf_left

/-- The neck seen from the left again. -/
theorem swap_swap (X : LongNeck T' s T'' s' T r) : X.swap.swap = X := by
  cases X
  simp [swap]

/-- The cut-off on the left half. -/
theorem isSharedCutoff (X : LongNeck T' s T'' s' T r) :
    T'.IsSharedCutoff T X.left (neckSlope / r) (fun x => neckLeft (s x / r - 1))
      fun y => neckLeft (X.time y / r) :=
  X.isNeckHalf_left.isSharedCutoff X.isNeckTime_left X.isNeckTime X.pos contDiff_neckLeft
    (fun _ => Real.abs_cos_le_one _) one_half_lt_one (fun _ => neckLeft_eq_zero)
    abs_deriv_neckLeft_le

/-- The squares of the cut-offs on both halves have the sum one. -/
theorem neckLeft_sq_add (X : LongNeck T' s T'' s' T r) (y : M) :
    neckLeft (X.time y / r) ^ 2 + neckLeft (X.swap.time y / r) ^ 2 = 1 := by
  rw [swap_time, neg_div, ← neckRight_eq, sq, sq]
  exact neckLeft_mul_self_add _

end LongNeck

end FurtherProofs.Orbifold
