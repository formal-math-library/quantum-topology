/-
The linear second order equation with holomorphic coefficient on a disc.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Solutions of `η'' = c η` on a disc

For `c` holomorphic on a disc about the origin and any initial values, iterated primitives give a
series whose sum solves `η'' = c η` on every smaller disc.  The `n`-th term is bounded by
`Mⁿ |z|²ⁿ / (2n)!`, as one sees by integrating along radii.

## Main results

* `Kleinian.Schwarzian.norm_primitive_le`: a power bound is integrated along a radius.
* `Kleinian.Schwarzian.exists_solution`: existence.
-/

open Metric Set
open scoped Topology

noncomputable section

namespace Kleinian.Schwarzian

variable {c f F : ℂ → ℂ} {r R : ℝ}

/-- A primitive vanishing at the origin of a function bounded by `C |z| ^ n` is bounded by
`C |z| ^ (n + 1) / (n + 1)`. -/
theorem norm_primitive_le {C : ℝ} {n : ℕ} (h0 : F 0 = 0)
    (hF : ∀ w ∈ ball (0 : ℂ) r, HasDerivAt F (f w) w)
    (hf : ∀ w ∈ ball (0 : ℂ) r, ‖f w‖ ≤ C * ‖w‖ ^ n) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    ‖F z‖ ≤ C * ‖z‖ ^ (n + 1) / (n + 1) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) r := fun t ht => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => F ((t : ℂ) * z)) (f (t * z) * z) t := fun t ht =>
    ((hF _ (hmem t ht)).comp (t : ℂ)
      (show HasDerivAt (fun x : ℂ => x * z) z t by
        simpa using (hasDerivAt_id (t : ℂ)).mul_const z)).comp_ofReal
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (B := fun t => C * ‖z‖ ^ (n + 1) / (n + 1) * t ^ (n + 1))
    (B' := fun t => C * ‖z‖ ^ (n + 1) * t ^ n) (by simp [h0])
    (fun t => ((hasDerivAt_pow (n + 1) t).const_mul _).congr_deriv (by push_cast; field_simp))
    (fun t ht => ?_) (right_mem_Icc.2 zero_le_one)
  · simpa using h
  · rw [norm_mul]
    calc ‖f (t * z)‖ * ‖z‖ ≤ C * ‖(t : ℂ) * z‖ ^ n * ‖z‖ :=
          mul_le_mul_of_nonneg_right (hf _ (hmem t (Ico_subset_Icc_self ht))) (norm_nonneg _)
      _ = C * ‖z‖ ^ (n + 1) * t ^ n := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, mul_pow, pow_succ]
          ring

/-- The primitive vanishing at the origin, chosen once. -/
theorem exists_primitive (hf : DifferentiableOn ℂ f (ball 0 r)) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ ∀ w ∈ ball (0 : ℂ) r, HasDerivAt F (f w) w :=
  hf.isExactOn_ball.with_val_at 0 0

/-- One step of the iteration: the double primitive of `c u`, with the same bound two degrees
higher. -/
theorem exists_step (hc : DifferentiableOn ℂ c (ball 0 r)) {M A : ℝ} (hM : 0 ≤ M)
    (hcM : ∀ w ∈ ball (0 : ℂ) r, ‖c w‖ ≤ M) {u : ℂ → ℂ} {n : ℕ}
    (hu : DifferentiableOn ℂ u (ball 0 r))
    (hub : ∀ w ∈ ball (0 : ℂ) r, ‖u w‖ ≤ A * ‖w‖ ^ n / n.factorial) :
    ∃ v w : ℂ → ℂ, v 0 = 0 ∧ w 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt v (w z) z ∧ HasDerivAt w (c z * u z) z ∧
        ‖w z‖ ≤ M * A * ‖z‖ ^ (n + 1) / (n + 1).factorial ∧
        ‖v z‖ ≤ M * A * ‖z‖ ^ (n + 2) / (n + 2).factorial) := by
  obtain ⟨w, hw0, hw⟩ := exists_primitive (hc.fun_mul hu)
  obtain ⟨v, hv0, hv⟩ := exists_primitive
    (fun z hz => (hw z hz).differentiableAt.differentiableWithinAt : DifferentiableOn ℂ w (ball 0 r))
  have hwb : ∀ z ∈ ball (0 : ℂ) r,
      ‖w z‖ ≤ M * A / (n + 1).factorial * ‖z‖ ^ (n + 1) := fun z hz => by
    refine (norm_primitive_le (C := M * A / n.factorial) (n := n) hw0 hw (fun y hy => ?_) hz).trans
      (le_of_eq ?_)
    · rw [norm_mul]
      exact (mul_le_mul (hcM y hy) (hub y hy) (norm_nonneg _) hM).trans (le_of_eq (by ring))
    · rw [Nat.factorial_succ]
      push_cast
      field_simp
  refine ⟨v, w, hv0, hw0, fun z hz => ⟨hv z hz, hw z hz, (hwb z hz).trans (le_of_eq (by ring)), ?_⟩⟩
  refine (norm_primitive_le (C := M * A / (n + 1).factorial) (n := n + 1) hv0 hv hwb hz).trans
    (le_of_eq ?_)
  rw [Nat.factorial_succ (n + 1)]
  push_cast
  field_simp

/-- **Existence for `η'' = c η`.**  A function holomorphic on a disc about the origin gives, on
every smaller disc, a solution with any initial values. -/
theorem exists_solution (hc : DifferentiableOn ℂ c (ball 0 R)) (hr : r < R) (hr0 : 0 < r)
    (a b : ℂ) :
    ∃ η : ℂ → ℂ, η 0 = a ∧ deriv η 0 = b ∧ DifferentiableOn ℂ η (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, deriv (deriv η) z = c z * η z := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hc.continuousOn.mono (closedBall_subset_ball hr))
  set M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hcM : ∀ w ∈ ball (0 : ℂ) r, ‖c w‖ ≤ M := fun w hw =>
    (hM₀ w (ball_subset_closedBall hw)).trans (le_max_left _ _)
  have hc' := hc.mono (ball_subset_ball hr.le)
  set A := ‖a‖ + ‖b‖ * r
  have hA : 0 ≤ A := by positivity
  let P : ℕ → (ℂ → ℂ) → Prop := fun n u => DifferentiableOn ℂ u (ball 0 r) ∧
    ∀ w ∈ ball (0 : ℂ) r, ‖u w‖ ≤ M ^ n * A * ‖w‖ ^ (2 * n) / (2 * n).factorial
  have hstep : ∀ n (u : ℂ → ℂ), P n u → ∃ v w : ℂ → ℂ, v 0 = 0 ∧ w 0 = 0 ∧ P (n + 1) v ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt v (w z) z ∧ HasDerivAt w (c z * u z) z ∧
        ‖w z‖ ≤ M * (M ^ n * A) * ‖z‖ ^ (2 * n + 1) / (2 * n + 1).factorial := fun n u hu => by
    obtain ⟨v, w, hv0, hw0, h⟩ := exists_step hc' (A := M ^ n * A) hM hcM
      hu.1 hu.2
    exact ⟨v, w, hv0, hw0, ⟨fun z hz => (h z hz).1.differentiableAt.differentiableWithinAt,
      fun z hz => (h z hz).2.2.2.trans (le_of_eq (by
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_succ]; ring))⟩,
      fun z hz => ⟨(h z hz).1, (h z hz).2.1, (h z hz).2.2.1⟩⟩
  have hP0 : P 0 fun z => a + b * z := by
    refine ⟨(by fun_prop : Differentiable ℂ fun z => a + b * z).differentiableOn, fun w hw => ?_⟩
    rw [mem_ball_zero_iff] at hw
    simp only [pow_zero, one_mul, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hw.le (norm_nonneg _)
  let u : (n : ℕ) → {u : ℂ → ℂ // P n u} := Nat.rec ⟨_, hP0⟩ fun n u =>
    ⟨(hstep n u.1 u.2).choose, (hstep n u.1 u.2).choose_spec.choose_spec.2.2.1⟩
  choose w hv0 hw0 hw using fun n =>
    (show ∃ w : ℂ → ℂ, (u (n + 1)).1 0 = 0 ∧ w 0 = 0 ∧ ∀ z ∈ ball (0 : ℂ) r,
        HasDerivAt (u (n + 1)).1 (w z) z ∧ HasDerivAt w (c z * (u n).1 z) z ∧
          ‖w z‖ ≤ M * (M ^ n * A) * ‖z‖ ^ (2 * n + 1) / (2 * n + 1).factorial from
      let h := (hstep n (u n).1 (u n).2).choose_spec.choose_spec
      ⟨_, h.1, h.2.1, h.2.2.2⟩)
  set s := Real.sqrt M * r
  have hs : s ^ 2 = M * r ^ 2 := by rw [mul_pow, Real.sq_sqrt hM]
  have hu_le : ∀ n z, z ∈ ball (0 : ℂ) r → ‖(u n).1 z‖ ≤ A * (s ^ (2 * n) / (2 * n).factorial) :=
    fun n z hz => ((u n).2.2 z hz).trans (by
      rw [pow_mul s, hs, mul_pow, ← pow_mul, ← mul_div_assoc, ← mul_assoc, mul_comm A]
      gcongr
      exact (mem_ball_zero_iff.1 hz).le)
  have hw_le : ∀ n z, z ∈ ball (0 : ℂ) r →
      ‖w n z‖ ≤ M * A * r * (s ^ (2 * n) / (2 * n).factorial) := fun n z hz =>
    (hw n z hz).2.2.trans (by
      rw [pow_mul s, hs, mul_pow, ← pow_mul, show M * A * r * (M ^ n * r ^ (2 * n) /
        ((2 * n).factorial : ℝ)) = M * (M ^ n * A) * r ^ (2 * n + 1) / (2 * n).factorial by ring]
      gcongr
      · exact (mem_ball_zero_iff.1 hz).le
      · omega)
  have hsum : Summable fun n => s ^ (2 * n) / ((2 * n).factorial : ℝ) :=
    (Real.summable_pow_div_factorial s).comp_injective
      (mul_right_injective₀ two_ne_zero)
  have hdw : ∀ n, DifferentiableOn ℂ (w n) (ball 0 r) := fun n z hz =>
    (hw n z hz).2.1.differentiableAt.differentiableWithinAt
  set η := fun z => ∑' n, (u n).1 z
  have hη : DifferentiableOn ℂ η (ball 0 r) :=
    Complex.differentiableOn_tsum_of_summable_norm (hsum.mul_left A) (fun n => (u n).2.1) isOpen_ball hu_le
  have hη' : ∀ z ∈ ball (0 : ℂ) r, deriv η z = b + ∑' n, w n z := fun z hz => by
    have h := Complex.hasSum_deriv_of_summable_norm (hsum.mul_left A) (fun n => (u n).2.1) isOpen_ball
      hu_le hz
    have h0 : deriv (u 0).1 z = b :=
      (((hasDerivAt_id z).const_mul b).const_add a).deriv.trans (by simp)
    have h1 : ∀ n, deriv (u (n + 1)).1 z = w n z := fun n => (hw n z hz).1.deriv
    rw [← h.tsum_eq, h.summable.tsum_eq_zero_add, h0]
    simp only [h1]
  have hη'' : ∀ z ∈ ball (0 : ℂ) r, deriv (deriv η) z = c z * η z := fun z hz => by
    have he : deriv η =ᶠ[𝓝 z] fun y => b + ∑' n, w n y :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hη'
    rw [he.deriv_eq, deriv_const_add, ← (Complex.hasSum_deriv_of_summable_norm
      (hsum.mul_left (M * A * r)) hdw isOpen_ball hw_le hz).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun n => (hw n z hz).2.1.deriv
  refine ⟨η, ?_, ?_, hη, hη''⟩
  · show ∑' n, (u n).1 0 = a
    rw [tsum_eq_single 0 fun n hn => ?_]
    · show a + b * 0 = a
      simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact hv0 m
  · rw [hη' 0 (mem_ball_self hr0)]
    simp [hw0]

end Kleinian.Schwarzian
