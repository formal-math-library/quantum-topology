/-
Framed manifolds with a long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.TwistedCut
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.NeckTime
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic.Basic

/-!
# Long necks

A framed manifold `M` with a long neck is the union of a left and a right half, which overlap in the
neck.  Each half is a part of a manifold with an infinite end.  Both are given by identifications,
so that `M` may be a fixed manifold with stretched frames or may be glued from pieces.  Functions
of the time on the neck, divided by its length, are cut-offs which vary slowly.

## Main results

* `FurtherProofs.PropertyP.IsNeckHalf.isTwistedCutoff`: functions of the time as cut-offs.
* `FurtherProofs.PropertyP.IsLongNeck.isTwistedCutoff_left`,
  `FurtherProofs.PropertyP.IsLongNeck.isTwistedCutoff_right`: the cut-offs of the halves.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : N) → TangentSpace I x}
  {e'' : ι → (x : K) → TangentSpace I x} {j : OpenPartialHomeomorph M N}
  {k : OpenPartialHomeomorph N K}

/-- Identifications compose. -/
theorem IsFrameIdentification.trans (hj : IsFrameIdentification e e' j)
    (hk : IsFrameIdentification e' e'' k) : IsFrameIdentification e e'' (j.trans k) where
  contMDiffOn := hk.contMDiffOn.comp (hj.contMDiffOn.mono fun x hx => hx.1) fun x hx => hx.2
  contMDiffOn_symm := hj.contMDiffOn_symm.comp (hk.contMDiffOn_symm.mono fun x hx => hx.1)
    fun x hx => hx.2
  mfderiv_eq x hx i := by
    have h := mfderiv_comp x (hk.mdifferentiableAt hx.2) (hj.mdifferentiableAt hx.1)
    refine (congrArg (fun L => L (e i x)) h).trans ?_
    refine (congrArg (mfderiv I I k (j x)) (hj.mfderiv_eq x hx.1 i)).trans ?_
    exact hk.mfderiv_eq _ hx.2 i

end Manifold

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : L) → TangentSpace I x}
  {j : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {T : ℝ}

/-- The time in the other direction. -/
theorem IsNeckTimeFunction.neg (h : IsNeckTimeFunction G e σ) :
    IsNeckTimeFunction G e fun x => -σ x where
  contMDiff := h.contMDiff.neg
  smul g x := by rw [h.smul]
  abs_frameDeriv_le i x := by
    have h1 := frameDeriv_clm_apply e i (-ContinuousLinearMap.id ℝ ℝ)
      (h.contMDiff.mdifferentiableAt (x := x) (by simp))
    refine (congrArg abs h1).trans_le ?_
    rw [neg_apply, abs_neg]
    exact h.abs_frameDeriv_le i x

/-- **Functions of the time** on a half as cut-offs. -/
theorem IsNeckHalf.isTwistedCutoff (h : IsNeckHalf G e' e j s σ T)
    (hs : IsNeckTimeFunction G e' s) (hσ : IsNeckTimeFunction G e σ) (hT : 0 < T) {p : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hp1 : ∀ t, |p t| ≤ 1) (hp0 : ∀ t, 1 / 2 ≤ t → p t = 0) {D : ℝ}
    (hD : ∀ t, |deriv p t| ≤ D) :
    IsTwistedCutoff G e' e j (D / T) (fun x => p (s x / T - 1)) fun y => p (σ y / T) := by
  have hc : Continuous s := hs.contMDiff.continuous
  have hc' : Continuous σ := hσ.contMDiff.continuous
  have h1 : ∀ x, p (s x / T - 1) ≠ 0 → s x / T ≤ 3 / 2 := fun x hx => by
    by_contra h1
    exact hx (hp0 _ (by linarith [not_le.1 h1]))
  have h2 : ∀ y, p (σ y / T) ≠ 0 → σ y / T ≤ 1 / 2 := fun y hy => by
    by_contra h2
    exact hy (hp0 _ (le_of_lt (not_le.1 h2)))
  refine ⟨h.identification, ⟨?_, ?_, ?_, ?_, fun x hx => ?_, fun y => hp1 _, ?_, fun i y => ?_⟩,
    fun g x hx => ?_, fun g x hx => ?_, fun g y => ?_⟩
  · exact hp.comp_contMDiff (((contDiff_id.div_const T).sub contDiff_const).comp_contMDiff
      hs.contMDiff)
  · exact hp.comp_contMDiff ((contDiff_id.div_const T).comp_contMDiff hσ.contMDiff)
  · refine (closure_minimal (t := {x | s x / T ≤ 3 / 2}) (fun x hx => h1 x hx)
      (isClosed_le (hc.div_const T) continuous_const)).trans fun x hx => ?_
    rw [h.source_eq]
    have h3 : s x / T ≤ 3 / 2 := hx
    rw [div_le_iff₀ hT] at h3
    show s x < 2 * T
    linarith
  · refine (closure_minimal (t := {y | σ y / T ≤ 1 / 2}) (fun y hy => h2 y hy)
      (isClosed_le (hc'.div_const T) continuous_const)).trans fun y hy => ?_
    rw [h.target_eq]
    have h3 : σ y / T ≤ 1 / 2 := hy
    rw [div_le_iff₀ hT] at h3
    show σ y < T
    linarith
  · rw [h.source_eq] at hx
    show p (σ (j x) / T) = _
    rw [h.apply_eq x hx, sub_div, div_self hT.ne']
  · exact div_nonneg ((abs_nonneg _).trans (hD 0)) hT.le
  · have h3 : HasDerivAt (fun t => p (t / T)) (deriv p (σ y / T) * (1 / T)) (σ y) :=
      ((hp.differentiable (by simp)).differentiableAt.hasDerivAt).comp (σ y)
        ((hasDerivAt_id (σ y)).div_const T)
    rw [frameDeriv_comp_real (p := fun t => p (t / T)) h3.differentiableAt
      (hσ.contMDiff.mdifferentiableAt (by simp)), h3.deriv, abs_mul, abs_mul,
      abs_of_pos (one_div_pos.2 hT)]
    calc |deriv p (σ y / T)| * (1 / T) * |frameDeriv e i σ y| ≤ |deriv p (σ y / T)| * (1 / T) :=
          mul_le_of_le_one_right (by positivity) (hσ.abs_frameDeriv_le i y)
      _ ≤ D * (1 / T) := mul_le_mul_of_nonneg_right (hD _) (by positivity)
      _ = D / T := (div_eq_mul_one_div D T).symm
  · rw [h.source_eq] at hx ⊢
    show s (g • x) < 2 * T
    rw [hs.smul]
    exact hx
  · rw [h.source_eq] at hx
    exact h.map_smul g x hx
  · rw [hσ.smul]

namespace IsLongNeck

variable {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [MulAction G R]
  {e'' : ι → (x : R) → TangentSpace I x} {k : OpenPartialHomeomorph R M} {s' : R → ℝ}
  (h : IsLongNeck G e' e'' e j k s s' σ T) (hT : 0 < T) {D : ℝ}
  (hD : ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D)
include h hT hD

/-- The cut-off on the left half. -/
theorem isTwistedCutoff_left :
    IsTwistedCutoff G e' e j (D / T) (fun x => neckLeft (s x / T - 1))
      fun y => neckLeft (σ y / T) :=
  h.left.isTwistedCutoff h.time_left h.time hT contDiff_neckLeft (fun _ => Real.abs_cos_le_one _)
    (fun _ => neckLeft_eq_zero) fun t => (hD t).1

/-- The cut-off on the right half. -/
theorem isTwistedCutoff_right :
    IsTwistedCutoff G e'' e k (D / T) (fun x => neckRight (-(s' x / T - 1)))
      fun y => neckRight (σ y / T) := by
  have h1 := h.right.isTwistedCutoff h.time_right h.time.neg hT (p := fun t => neckRight (-t))
    (D := D) (contDiff_neckRight.comp contDiff_neg) (fun t => Real.abs_sin_le_one _)
    (fun t ht => neckRight_eq_zero (by linarith)) fun t => by
      rw [deriv_comp_neg, abs_neg]
      exact (hD _).2
  simpa only [neg_div, neg_neg] using h1

end IsLongNeck

end FurtherProofs.PropertyP
