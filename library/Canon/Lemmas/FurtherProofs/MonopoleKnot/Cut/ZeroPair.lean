/-
Real conditions on two complex numbers which say that the first one vanishes.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Zeros of sections as conditions

Two sections of a complex line bundle without common zeros have no values at a point, but the
product of one of them with the conjugate of the other one has, and so do their absolute values.  So
the zeros of the first section are given by conditions with one more parameter `r`: the products
`a * conj b` and `|a|² + r |b|²` vanish.  Then `r` vanishes, too.

## Main definition

* `FurtherProofs.MonopoleKnot.zeroPair a b r`: the conditions.

## Main results

* `FurtherProofs.MonopoleKnot.zeroPair_eq_zero_iff`: they say that `a` and `r` vanish.
* `FurtherProofs.MonopoleKnot.zeroPair_mul`: they do not depend on a common factor of modulus one.
-/

open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The conditions which say that `a` vanishes, if `b` does not vanish then. -/
def zeroPair (a b : ℂ) (r : ℝ) : ℂ × ℝ := (a * conj b, ‖a‖ ^ 2 + r * ‖b‖ ^ 2)

variable {a b : ℂ} {r : ℝ}

theorem zeroPair_eq_zero_iff (h : a = 0 → b ≠ 0) : zeroPair a b r = 0 ↔ a = 0 ∧ r = 0 := by
  refine ⟨fun h0 => ?_, fun ⟨ha, hr⟩ => by simp [zeroPair, ha, hr]⟩
  have h1 : a * conj b = 0 := congrArg Prod.fst h0
  have h2 : ‖a‖ ^ 2 + r * ‖b‖ ^ 2 = 0 := congrArg Prod.snd h0
  rcases mul_eq_zero.1 h1 with rfl | hb
  · simpa [h rfl] using h2
  · obtain rfl : b = 0 := by simpa using hb
    exact absurd rfl (h (by simpa using h2))

/-- The conditions do not depend on a common factor of modulus one. -/
theorem zeroPair_mul {c : ℂ} (hc : ‖c‖ = 1) : zeroPair (c * a) (c * b) r = zeroPair a b r := by
  have h1 : c * conj c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  refine Prod.ext ?_ (by simp [zeroPair, hc])
  simp only [zeroPair, map_mul]
  linear_combination a * conj b * h1

theorem contDiff_zeroPair : ContDiff ℝ ∞ fun q : (ℂ × ℂ) × ℝ => zeroPair q.1.1 q.1.2 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : (ℂ × ℂ) × ℝ => q.1.1 := contDiff_fst.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : (ℂ × ℂ) × ℝ => q.1.2 := contDiff_snd.comp contDiff_fst
  exact (h1.mul (Complex.conjCLE.contDiff.comp h2)).prodMk
    ((h1.norm_sq ℝ).add (contDiff_snd.mul (h2.norm_sq ℝ)))

end FurtherProofs.MonopoleKnot
