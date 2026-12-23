/-
Paths of smooth vectors with bounded derivatives in every order.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Completion
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Paths with bounded derivatives

Let the derivatives of all orders of a path in the space of a solvable operator be bounded, near
each time, in every order of the scale of the operator.  Then the path is smooth in every order.

## Main results

* `FurtherProofs.InstantonKnot.hasDerivAt_of_inner`: derivatives against test vectors.
* `FurtherProofs.InstantonKnot.contDiff_embed_of_bound`: the theorem.
-/

open Set Module Filter Topology UniformSpace
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

section Inner

variable {a b : ℝ → X} (h : ∀ φ t, HasDerivAt (fun s => ⟪a s, φ⟫) ⟪b t, φ⟫ t)
include h

/-- The mean value inequality for derivatives against test vectors. -/
theorem norm_sub_le_of_inner {s t C : ℝ} (hC : ∀ r ∈ uIcc s t, ‖b r‖ ≤ C) :
    ‖a t - a s‖ ≤ C * |t - s| := by
  have h1 := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => ⟪a r, a t - a s⟫) (C := C * ‖a t - a s‖) (fun r _ => (h _ r).hasDerivWithinAt)
    (fun r hr => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hC r hr) (norm_nonneg _))) left_mem_uIcc right_mem_uIcc
  rw [← inner_sub_left, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), pow_two,
    mul_right_comm, Real.norm_eq_abs] at h1
  rcases (norm_nonneg (a t - a s)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg ((norm_nonneg _).trans (hC s left_mem_uIcc)) (abs_nonneg _)
  · exact le_of_mul_le_mul_right h1 h0

/-- **A path with a continuous derivative against test vectors** is differentiable. -/
theorem hasDerivAt_of_inner (hb : Continuous b) (t : ℝ) : HasDerivAt a (b t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.1 hb.continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  have h1 := norm_sub_le_of_inner (a := fun r => a r - r • b t) (b := fun r => b r - b t) (s := t)
    (t := s) (C := ε) (fun φ r => ?_) fun r hr => ?_
  · refine le_of_eq_of_le (congrArg norm ?_) h1
    rw [sub_smul]
    abel
  · simp only [inner_sub_left]
    refine (h φ r).sub ?_
    simpa using ((hasDerivAt_id r).smul_const (b t)).inner ℝ (hasDerivAt_const r φ)
  · have h2 : r ∈ Metric.ball t δ := (convex_ball t δ).ordConnected.uIcc_subset
      (Metric.mem_ball_self hδ) hs hr
    exact (dist_eq_norm (b r) (b t)).symm.trans_le (hδs h2).le

end Inner

variable {D : End ℝ X} (hD : SolvableOperator D) {q : ℕ → ℝ → X}

/-- **Paths with bounded derivatives in every order** are smooth in every order. -/
theorem contDiff_embed_of_bound (hq : ∀ j t, HasDerivAt (q j) (q (j + 1) t) t)
    (hb : ∀ m j K, ∃ C : ℝ, ∀ t ∈ Icc (-K) K, ‖hD.embed m (q j t)‖ ≤ C) (m j : ℕ) :
    ContDiff ℝ ∞ fun t => hD.embed m (q j t) := by
  have hw (j : ℕ) (φ : X) (t : ℝ) : HasDerivAt (fun s => ⟪(hD.shiftEquiv ^ m) (q j s), φ⟫)
      ⟪(hD.shiftEquiv ^ m) (q (j + 1) t), φ⟫ t := by
    have h := (hq j t).inner ℝ (hasDerivAt_const t ((hD.shiftEquiv ^ m) φ))
    simpa only [inner_zero_right, zero_add, hD.inner_shiftEquiv_pow] using h
  have hc (j : ℕ) : Continuous fun t => (hD.shiftEquiv ^ m) (q j t) := by
    refine continuous_iff_continuousAt.2 fun t => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    obtain ⟨C, hC⟩ := hb m (j + 1) (|t| + 1)
    have h1 : Tendsto (fun s : ℝ => C * |s - t|) (𝓝 t) (𝓝 0) := by
      have h2 : Continuous fun s : ℝ => C * |s - t| := by fun_prop
      simpa using h2.tendsto t
    refine squeeze_zero' (.of_forall fun s => norm_nonneg _) ?_ h1
    filter_upwards [Metric.ball_mem_nhds t one_pos] with s hs
    refine norm_sub_le_of_inner (hw j) fun r hr => ?_
    rw [← hD.norm_embed]
    refine hC r (abs_le.1 ?_)
    have h2 : r ∈ Metric.ball t 1 := (convex_ball t 1).ordConnected.uIcc_subset
      (Metric.mem_ball_self one_pos) hs hr
    have h3 := abs_sub_abs_le_abs_sub r t
    rw [Metric.mem_ball, Real.dist_eq] at h2
    linarith
  have hd (j : ℕ) (t : ℝ) : HasDerivAt (fun s => hD.embed m (q j s)) (hD.embed m (q (j + 1) t)) t :=
    (Completion.toComplL (𝕜 := ℝ) (E := X)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_of_inner (hw j) (hc (j + 1)) t)
  refine contDiff_infty.2 fun k => ?_
  induction k generalizing j with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hd j t).continuousAt)
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hd j t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun s => hD.embed m (q j s)) = fun t => hD.embed m (q (j + 1) t) from
      funext fun t => (hd j t).deriv]
    exact ih (j + 1)

end FurtherProofs.InstantonKnot
