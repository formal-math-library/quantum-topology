/-
The class of a simple loop of the torus is not a proper multiple.
-/
import Canon.Lemmas.Jordan.PeriodicLines
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Simple loops of the torus

A path of the plane from `0` to a multiple of a nonzero vector of the lattice that meets its
lattice translates only at its ends is once that vector or its opposite.

Route: read along the vector, the periodic extension is a line with that multiple of `2 π I` as
period which is injective modulo `2 π I`.

## Main results

* `Jordan.eq_one_or_neg_one_of_simple_loop`
-/

open Set Function
open scoped Real

namespace Jordan

/-- **A simple loop runs once along its vector.** -/
theorem eq_one_or_neg_one_of_simple_loop {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1)) {p q j : ℤ}
    {μ : ℂ} (hμ : μ = p + q * Complex.I) (hμ0 : μ ≠ 0) (hj : j ≠ 0) (hc1 : c 1 = c 0 + j * μ)
    (hsimple : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, ∀ m n : ℤ,
      c s = c t + (m + n * Complex.I) → s = t) : j = 1 ∨ j = -1 := by
  obtain ⟨e, he1, hjN⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (j.natAbs : ℤ) = e * j := by
    rcases le_total 0 j with h' | h'
    · exact ⟨1, Or.inl rfl, by simp [Int.natAbs_of_nonneg h']⟩
    · exact ⟨-1, Or.inr rfl, by simp [Int.ofNat_natAbs_of_nonpos h']⟩
  have hjc : (j.natAbs : ℂ) = e * j := by
    rw [← Int.cast_natCast, hjN, Int.cast_mul]
  have he2 : (e : ℂ) * e = 1 := by rcases he1 with rfl | rfl <;> norm_num
  set f : ℝ → ℂ := fun s => (e : ℂ) * (2 * π * Complex.I) * (c s - c 0) / μ
  set K : ℂ := (j.natAbs : ℂ) * (2 * π * Complex.I)
  have hf1 : f 1 = f 0 + K := by
    simp only [f, K, hc1, hjc]
    field_simp
    ring
  set G : ℝ → ℂ := fun t => f (Int.fract t) + ⌊t⌋ * K
  have hG : Continuous G := by
    have hH : Continuous fun t => (fun s : ℝ => f s - s * K) (Int.fract t) :=
      (((continuousOn_const.mul (hc.sub continuousOn_const)).div_const _).sub
        (Complex.continuous_ofReal.mul continuous_const).continuousOn).comp_fract''
        (by
          show f 0 - ((0 : ℝ) : ℂ) * K = f 1 - ((1 : ℝ) : ℂ) * K
          rw [hf1]
          push_cast
          ring)
    refine (hH.add (Complex.continuous_ofReal.mul (continuous_const (y := K)))).congr fun t => ?_
    simp only [G, Pi.add_apply, Pi.mul_apply, Int.fract]
    push_cast
    ring
  have hN := period_eq_one hG (Int.natAbs_pos.2 hj) (fun t => by
    simp only [G, K, Int.fract_add_one, Int.floor_add_one]
    push_cast
    ring) fun s t hst => ?_
  · exact Int.natAbs_eq_iff.1 hN
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hst
  set d : ℤ := e * (k + (⌊t⌋ - ⌊s⌋) * j.natAbs)
  have hcc : c (Int.fract s) = c (Int.fract t) + d * μ := by
    simp only [G, K, f] at hk
    field_simp at hk
    refine mul_left_cancel₀ (show (e : ℂ) ≠ 0 from left_ne_zero_of_mul_eq_one he2) ?_
    simp only [d, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    linear_combination hk - μ * ((k : ℂ) + ((⌊t⌋ : ℂ) - ⌊s⌋) * j.natAbs) * he2
  have hfr := hsimple _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ _
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ (d * p) (d * q)
    (by rw [hcc, hμ]; push_cast; ring)
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hfr.symm
  exact ⟨z, by linarith⟩

end Jordan
