/-
A curve that is a rounded corner near every integer and a smooth curve elsewhere is smooth.
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Smoothness of a curve with rounded corners

Let `γ : ℝ → E` be a curve in an inner product space which near every integer `k` is the
rounded corner `x ↦ V k + x • A k + ρ k x • B k`, for `|x| ≤ 1/3`, where `ρ k` is a smooth
function and `A k ≠ 0` is orthogonal to `B k`; and which coincides with a curve `p` at the
parameters at distance at least `r < 1/3` from the integers, `p` being smooth with nonvanishing
velocity outside the integers.  Then `γ` is smooth and its velocity vanishes nowhere.

* `Knot.contDiff_and_deriv_ne_zero_of_rounded`: this statement.
-/

open scoped ContDiff

namespace Knot

/-- A curve `γ` that is the rounded corner `x ↦ V k + x • A k + ρ k x • B k` on `|x| ≤ 1/3`
around every integer `k`, with `ρ k` smooth, `A k ≠ 0` orthogonal to `B k`, and that coincides
at distance at least `r < 1/3` from the integers with a curve `p` that is smooth with
nonvanishing velocity outside the integers, is smooth with nowhere vanishing velocity. -/
theorem contDiff_and_deriv_ne_zero_of_rounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ p : ℝ → E} {r : ℝ} (hr : r < 1 / 3) (V A B : ℤ → E)
    (ρ : ℤ → ℝ → ℝ) (hρ : ∀ k, ContDiff ℝ ∞ (ρ k)) (hAB : ∀ k, inner ℝ (A k) (B k) = 0)
    (hA : ∀ k, A k ≠ 0)
    (h1 : ∀ (k : ℤ) (x : ℝ), |x| ≤ 1 / 3 → γ (k + x) = V k + x • A k + ρ k x • B k)
    (h2 : ∀ s : ℝ, (∀ k : ℤ, r ≤ |s - k|) → γ s = p s)
    (hp : ∀ t : ℝ, (∀ k : ℤ, t ≠ k) → ContDiffAt ℝ ∞ p t ∧ deriv p t ≠ 0) :
    ContDiff ℝ ∞ γ ∧ ∀ t, deriv γ t ≠ 0 := by
  have key : ∀ t : ℝ, ContDiffAt ℝ ∞ γ t ∧ deriv γ t ≠ 0 := by
    intro t
    set m : ℤ := round t
    by_cases hx : |t - m| < 1 / 3
    · have hev : γ =ᶠ[nhds t] fun s => V m + (s - m) • A m + ρ m (s - m) • B m := by
        have hopen : {s : ℝ | |s - m| < 1 / 3} ∈ nhds t :=
          (isOpen_lt (by fun_prop) continuous_const).mem_nhds hx
        filter_upwards [hopen] with s hs
        have hs' := h1 m (s - m) (le_of_lt hs)
        rwa [add_sub_cancel] at hs'
      have hsub : ContDiff ℝ ∞ (fun s : ℝ => s - (m : ℝ)) := contDiff_id.sub contDiff_const
      have hG : ContDiff ℝ ∞ (fun s : ℝ => V m + (s - m) • A m + ρ m (s - m) • B m) :=
        (contDiff_const.add (hsub.smul contDiff_const)).add
          (((hρ m).comp hsub).smul contDiff_const)
      refine ⟨hG.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
      have hd : HasDerivAt (fun s : ℝ => V m + (s - m) • A m + ρ m (s - m) • B m)
          (A m + deriv (ρ m) (t - m) • B m) t := by
        have ha : HasDerivAt (fun s : ℝ => s - (m : ℝ)) 1 t := (hasDerivAt_id t).sub_const _
        have hb : HasDerivAt (fun s : ℝ => (s - (m : ℝ)) • A m) ((1 : ℝ) • A m) t :=
          ha.smul_const _
        have hρd : HasDerivAt (ρ m) (deriv (ρ m) (t - m)) (t - m) :=
          ((hρ m).differentiable (by simp)).differentiableAt.hasDerivAt
        have hc : HasDerivAt (fun s : ℝ => ρ m (s - m)) (deriv (ρ m) (t - m) * 1) t :=
          hρd.comp t ha
        have hd' : HasDerivAt (fun s : ℝ => V m + (s - m) • A m + ρ m (s - m) • B m)
            ((1 : ℝ) • A m + (deriv (ρ m) (t - m) * 1) • B m) t :=
          (hb.const_add (V m)).add (hc.smul_const (B m))
        rwa [one_smul, mul_one] at hd'
      rw [hev.deriv_eq, hd.deriv]
      intro h0
      have hin : inner ℝ (A m) (A m + deriv (ρ m) (t - m) • B m) = 0 := by
        rw [h0, inner_zero_right]
      rw [inner_add_right, inner_smul_right, hAB, mul_zero, add_zero,
        real_inner_self_eq_norm_sq] at hin
      exact hA m (by simpa using hin)
    · have hx' : 1 / 3 ≤ |t - m| := not_lt.1 hx
      have hfar : ∀ k : ℤ, 1 / 3 ≤ |t - k| := fun k => hx'.trans (round_le t k)
      have hint : ∀ k : ℤ, t ≠ k := by
        intro k hk
        have h3 := hfar k
        rw [hk, sub_self, abs_zero] at h3
        norm_num at h3
      have hev : γ =ᶠ[nhds t] p := by
        have hball : Metric.ball t (1 / 3 - r) ∈ nhds t :=
          Metric.ball_mem_nhds t (by linarith)
        filter_upwards [hball] with s hs
        refine h2 s fun k => ?_
        have h3 := hfar k
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have h4 : |t - k| ≤ |s - t| + |s - k| := by
          have h5 := abs_sub_le t s k
          rwa [abs_sub_comm t s] at h5
        linarith
      obtain ⟨hp1, hp2⟩ := hp t hint
      exact ⟨hp1.congr_of_eventuallyEq hev, by rwa [hev.deriv_eq]⟩
  exact ⟨contDiff_iff_contDiffAt.2 fun t => (key t).1, fun t => (key t).2⟩

end Knot
