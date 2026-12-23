/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parameters adapted to a periodic change of parameter of the circle

A change of parameter `φ` of the circle whose `p`-th iterate is a shift by `m` periods becomes a
shift by `m` periods in the parameter `ψ = ∑ j < p, φ^[j]`, in which the circle has length `p`
periods.

## Main results

* `Knot.exists_sum_parameter`: the parameter `ψ`.
* `Knot.exists_apply_eq_add_of_iterate`: if moreover `p` divides `m`, then `φ` is a shift.
-/

open scoped ContDiff

namespace Knot

/-- The iterates of a map commuting with the period shift commute with it. -/
theorem iterate_add_period {f : ℝ → ℝ} (h : ∀ t, f (t + 2 * Real.pi) = f t + 2 * Real.pi) (j : ℕ)
    (t : ℝ) : f^[j] (t + 2 * Real.pi) = f^[j] t + 2 * Real.pi := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, h, ih, Function.iterate_succ_apply]

/-- The iterates of a map commuting with the period shift commute with all period shifts. -/
theorem apply_add_int_period {f : ℝ → ℝ} {n : ℤ}
    (h : ∀ t, f (t + 2 * Real.pi) = f t + n * (2 * Real.pi)) (e : ℤ) (t : ℝ) :
    f (t + e * (2 * Real.pi)) = f t + (e * n : ℤ) * (2 * Real.pi) := by
  induction e using Int.induction_on generalizing t with
  | zero => simp
  | succ a ih =>
    push_cast at ih ⊢
    rw [add_mul, one_mul, ← add_assoc, h, ih]
    ring
  | pred a ih =>
    have h' := h (t + ((-a : ℤ) - 1 : ℤ) * (2 * Real.pi))
    push_cast at ih h' ⊢
    rw [show t + (-(a : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = t + -(a : ℝ) * (2 * Real.pi) by
      ring, ih] at h'
    linarith

/-- The iterates of a smooth increasing map are smooth and increasing. -/
theorem iterate_smooth_increasing {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ t, 0 < deriv f t)
    (j : ℕ) : ContDiff ℝ ∞ f^[j] ∧ ∀ t, 0 < deriv f^[j] t := by
  induction j with
  | zero => exact ⟨contDiff_id, fun t => by simp⟩
  | succ j ih =>
    rw [Function.iterate_succ']
    refine ⟨hf.comp ih.1, fun t => ?_⟩
    rw [deriv_comp t (hf.differentiable (by simp) _) (ih.1.differentiable (by simp) _)]
    exact mul_pos (hpos _) (ih.2 t)

/-- A continuous map that turns the period shift into a shift by `p ≠ 0` periods is onto. -/
theorem surjective_of_add_period {f : ℝ → ℝ} (hf : Continuous f) {p : ℕ} (hp : p ≠ 0)
    (h : ∀ t, f (t + 2 * Real.pi) = f t + p * (2 * Real.pi)) : Function.Surjective f := by
  intro y
  obtain ⟨b, hb⟩ := exists_nat_gt (|y - f 0| / (p * (2 * Real.pi)))
  rw [div_lt_iff₀ (by positivity)] at hb
  have hz := apply_add_int_period (n := p) (by exact_mod_cast h)
  have h1 := hz b 0
  have h2 := hz (-b) 0
  push_cast at h1 h2
  rw [zero_add] at h1 h2
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc
    (show -(b : ℝ) * (2 * Real.pi) ≤ b * (2 * Real.pi) by
      nlinarith [Real.pi_pos, b.cast_nonneg (α := ℝ)])
    hf.continuousOn (show y ∈ Set.Icc _ _ from
      ⟨by rw [h2]; linarith [neg_abs_le (y - f 0)], by rw [h1]; linarith [le_abs_self (y - f 0)]⟩)
  exact ⟨t, ht⟩

/-- **The parameter of a periodic change of parameter.** -/
theorem exists_sum_parameter {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ t, 0 < deriv φ t)
    (hper : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) {p : ℕ} (hp : p ≠ 0) {m : ℤ}
    (hpm : ∀ t, φ^[p] t = t + m * (2 * Real.pi)) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ Function.Surjective ψ ∧
      (∀ t, ψ (t + 2 * Real.pi) = ψ t + p * (2 * Real.pi)) ∧
      ∀ t, ψ (φ t) = ψ t + m * (2 * Real.pi) := by
  have hj := iterate_smooth_increasing hφ hpos
  have hsm : ContDiff ℝ ∞ fun t => ∑ j ∈ Finset.range p, φ^[j] t :=
    ContDiff.sum fun j _ => (hj j).1
  have hshift : ∀ t, ∑ j ∈ Finset.range p, φ^[j] (t + 2 * Real.pi) =
      (∑ j ∈ Finset.range p, φ^[j] t) + p * (2 * Real.pi) := fun t => by
    simp [iterate_add_period hper, Finset.sum_add_distrib]
  refine ⟨fun t => ∑ j ∈ Finset.range p, φ^[j] t, hsm, fun t => ?_,
    surjective_of_add_period hsm.continuous hp hshift, hshift, fun t => ?_⟩
  · rw [deriv_fun_sum fun j _ => (hj j).1.differentiable (by simp) t]
    exact Finset.sum_pos (fun j _ => (hj j).2 t) (Finset.nonempty_range_iff.2 hp)
  · have h := Finset.sum_range_sub (fun j => φ^[j] t) p
    simp only [Function.iterate_succ_apply, Finset.sum_sub_distrib, Function.iterate_zero_apply,
      hpm] at h
    linarith

/-- An increasing map of the circle of finite order is a shift. -/
theorem exists_apply_eq_add_of_iterate {φ : ℝ → ℝ} (hmono : StrictMono φ)
    (hper : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) {p : ℕ} (hp : p ≠ 0) {b : ℤ}
    (hpm : ∀ t, φ^[p] t = t + ((p : ℤ) * b : ℤ) * (2 * Real.pi)) (t : ℝ) :
    φ t = t + b * (2 * Real.pi) := by
  set g : ℝ → ℝ := fun x => φ x - b * (2 * Real.pi) with hg
  have hg' : ∀ (j : ℕ) x, g^[j] x = φ^[j] x - ((j : ℤ) * b : ℤ) * (2 * Real.pi) := by
    intro j x
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', hg]
      simp only
      rw [show φ^[j] x - (((j : ℤ) * b : ℤ) : ℝ) * (2 * Real.pi) =
          φ^[j] x + ((-((j : ℤ) * b) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        apply_add_int_period (f := φ) (n := 1) (by simpa using hper)]
      push_cast
      ring
  have hgp : g^[p] t = t := by rw [hg', hpm]; ring
  have hgm : StrictMono g := fun x y h => by simp only [hg]; linarith [hmono h]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rcases lt_trichotomy t (g t) with h | h | h
  · exact absurd hgp (hgm.strictMono_iterate_of_lt_map h (Nat.succ_pos q)).ne'
  · simp only [hg] at h
    linarith
  · exact absurd hgp (hgm.strictAnti_iterate_of_map_lt h (Nat.succ_pos q)).ne

end Knot
