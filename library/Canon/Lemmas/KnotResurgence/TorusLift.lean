/-
Lifts of paths on the boundary torus of a tube to tube coordinates.
-/
import Canon.Knot.Tube
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lifts of paths on a boundary torus

A path on the boundary torus of a tube lifts to a pair of real functions, the tube coordinates;
two lifts of one path grow by the same amounts.

## Main results

* `Real.eq_of_forall_exists_int_mul`: a continuous function on the unit interval with values in
  `c ℤ` takes equal values at the ends.
* `Knot.Tube.sub_eq_sub_of_lift`: two lifts of one path grow by the same amounts.
-/

open scoped Manifold unitInterval

namespace Real

/-- A continuous function on the unit interval with values in `c ℤ` takes equal values at the
ends. -/
theorem eq_of_forall_exists_int_mul {c : ℝ} (hc : 0 < c) (f : C(I, ℝ))
    (h : ∀ s, ∃ k : ℤ, f s = k * c) : f 0 = f 1 := by
  by_contra hne
  wlog hlt : f 0 < f 1 generalizing f
  · refine this ⟨fun s => f (unitInterval.symm s), by fun_prop⟩ (fun s => h _) ?_ ?_
    · simpa using Ne.symm hne
    · simpa using lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
  obtain ⟨m, hm⟩ := h 0
  obtain ⟨n, hn⟩ := h 1
  have hmn : (m : ℝ) + 1 ≤ n := by
    rw [hm, hn, mul_lt_mul_iff_of_pos_right hc, Int.cast_lt] at hlt
    exact_mod_cast hlt
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 f.continuous
    (show (m + 1 / 2 : ℝ) * c ∈ Set.Icc (f 0) (f 1) by
      rw [hm, hn]; constructor <;> nlinarith)
  obtain ⟨k, hk⟩ := h s
  have h1 : (2 * (k - m) : ℝ) = 1 := by
    linarith [mul_right_cancel₀ hc.ne' (hk.symm.trans hs)]
  have h2 : (2 * (k - m) : ℤ) = 1 := by exact_mod_cast h1
  omega

end Real

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- Two lifts of one path on a boundary torus grow by the same amounts. -/
theorem sub_eq_sub_of_lift (N : Tube L) (i : Fin n) (a b a' b' : C(I, ℝ))
    (h : ∀ s, N i (a s, Complex.exp (b s * Complex.I)) =
      N i (a' s, Complex.exp (b' s * Complex.I))) :
    a 1 - a 0 = a' 1 - a' 0 ∧ b 1 - b 0 = b' 1 - b' 0 := by
  have hb : ∀ s, ∃ k : ℤ, (b - b') s = k * (2 * Real.pi) := fun s => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (N.injective (h s)).2.1
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    simp
    linarith
  have hp : 0 < 2 * Real.pi := by positivity
  have A := Real.eq_of_forall_exists_int_mul hp (a - a') fun s => (N.injective (h s)).2.2
  have B := Real.eq_of_forall_exists_int_mul hp (b - b') hb
  simp at A B
  constructor <;> linarith

end Knot.Tube
