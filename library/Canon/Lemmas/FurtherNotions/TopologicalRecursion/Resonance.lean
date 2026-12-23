/-
The resonances of the coloured Jones polynomials near the complete structure.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Transcendental.Liouville.Basic

/-!
# Resonances

In the regime `ħ = u / N` the number `exp (2ħ)` is the root of unity `exp (2πi/M)` when
`iπ/ħ = M`.  For which `N` does `iπ/ħ` keep away from the integers?  For `u` off the imaginary axis
these are all large `N`, and for `u = iπ a/b` in lowest terms the `N` that are no multiples of `a`.
For `u = iπ/x` with an irrational `x` that is no Liouville number the distance is at least a power
of `1/N` for all `N`.

## Main results

* `FurtherNotions.Resonance.eventually_one_le`: off the imaginary axis.
* `FurtherNotions.Resonance.inv_le_iff`: the rational multiples of `iπ`.
* `FurtherNotions.Resonance.exists_inv_pow_le`: the irrational multiples of `iπ`.
-/

open Filter Complex
open scoped Real Topology

namespace FurtherNotions.Resonance

/-- Off the imaginary axis every large `N` keeps away from the resonances. -/
theorem eventually_one_le {u : ℂ} (hu : u.re ≠ 0) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℤ, 1 ≤ ‖π * I / (u / N) - M‖ := by
  have hpos : 0 < π * |u.re| / normSq u := by
    have : u ≠ 0 := fun h => hu (by rw [h, zero_re])
    have := normSq_pos.2 this
    positivity
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_ge_atTop 1]
    with N hN M
  refine hN.trans (le_trans (le_of_eq ?_) (abs_im_le_norm _))
  rw [show π * I / (u / N) - M = ((N * π : ℝ) : ℂ) * (I / u) - ((M : ℝ) : ℂ) by
    push_cast; rw [div_div_eq_mul_div]; ring, sub_im, im_ofReal_mul, ofReal_im, sub_zero, div_im]
  simp only [I_im, I_re, one_mul, zero_mul, zero_div, sub_zero, abs_mul, abs_div,
    abs_of_pos Real.pi_pos, Nat.abs_cast, abs_of_nonneg (normSq_nonneg u)]
  ring

/-- For `u = iπ a/b` in lowest terms, other than `iπ`, exactly the `N` that are no multiples of `a`
keep away from the resonances. -/
theorem inv_le_iff {a b N : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hne : a ≠ b)
    (hN : 0 < N) :
    (∀ M : ℤ, M ≠ N → (a : ℝ)⁻¹ ≤ ‖π * I / (π * I * a / b / N) - M‖) ↔ ¬a ∣ N := by
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have key : ∀ M : ℤ, ‖π * I / (π * I * a / b / N) - M‖ = |((N * b - M * a : ℤ) : ℝ)| / a := by
    intro M
    rw [show π * I / (π * I * a / b / N) - M = (((N * b - M * a : ℤ) : ℝ) / a : ℝ) by
      push_cast; field_simp, norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  have hle : ∀ M : ℤ, (a : ℝ)⁻¹ ≤ ‖π * I / (π * I * a / b / N) - M‖ ↔ (N * b - M * a : ℤ) ≠ 0 := by
    intro M
    rw [key, inv_eq_one_div, div_le_div_iff_of_pos_right (Nat.cast_pos.2 ha), ← Int.cast_abs,
      ← Int.cast_one, Int.cast_le]
    exact ⟨fun h h0 => by simp [h0] at h, Int.one_le_abs⟩
  simp only [hle]
  constructor
  · rintro h ⟨k, rfl⟩
    refine h (k * b) (fun h0 => hne ?_) (by push_cast; ring)
    have h1 : k * b = k * a := by rw [mul_comm k a]; exact_mod_cast h0
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_left hN) h1).symm
  · intro h M _ h0
    refine h (hab.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 ⟨M, ?_⟩))
    push_cast
    linarith

/-- For `u = iπ/x` with an irrational `x` that is no Liouville number, the distance from the
resonances is at least a power of `1/N`. -/
theorem exists_inv_pow_le {x : ℝ} (hx : Irrational x) (hL : ¬Liouville x) :
    ∃ k : ℕ, ∀ N : ℕ, 1 < N → ∀ M : ℤ, ((N : ℝ) ^ k)⁻¹ ≤ ‖π * I / (π * I / x / N) - M‖ := by
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne_zero
  simp only [Liouville, not_forall, not_exists, not_and, not_lt] at hL
  obtain ⟨k, hk⟩ := hL
  refine ⟨k, fun N hN M => ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h := hk M N (by exact_mod_cast hN) fun h => hx ⟨M / N, by rw [h]; push_cast; rfl⟩
  rw [show π * I / (π * I / x / N) - M = ((N * (x - M / N) : ℝ) : ℂ) by
    have := ofReal_ne_zero.2 hN0.ne'
    push_cast at this ⊢
    field_simp, norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  rw [Int.cast_natCast, one_div] at h
  exact h.trans (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hN.le))

end FurtherNotions.Resonance
