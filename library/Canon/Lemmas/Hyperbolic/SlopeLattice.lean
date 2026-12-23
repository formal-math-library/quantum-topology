/-
The lattice of a cusp and its slopes.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# The lattice of a cusp and its slopes

Let `a`, `b` be two complex numbers that are linearly independent over `ℝ`: the translation
vectors of a meridian and a longitude of a cusp, in a coordinate of the cusp. The slope `(p, q)`
has the translation vector `p a + q b`. (That only finitely many slopes are shorter than a given
length is in `Canon.Lemmas.Hyperbolic.ShortSlopes`.)

## Main results

* `Hyperbolic.linearIndependent_int_combination`: if `p s - q r = 1`, the vectors `p a + q b` and
  `r a + s b` are linearly independent over `ℝ`, as `a` and `b` are.
-/

namespace Hyperbolic

/-- If `p s - q r = 1` and `a`, `b` are linearly independent over `ℝ`, so are `p a + q b` and
`r a + s b`. -/
theorem linearIndependent_int_combination {a b : ℂ} (hab : LinearIndependent ℝ ![a, b])
    {p q r s : ℤ} (h : p * s - q * r = 1) :
    LinearIndependent ℝ ![(p : ℂ) * a + q * b, (r : ℂ) * a + s * b] := by
  have hr : (p : ℝ) * s - q * r = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h
  rw [LinearIndependent.pair_iff] at hab ⊢
  intro x y hxy
  have h1 : (x * p + y * r) • a + (x * q + y * s) • b = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast] at hxy ⊢
    linear_combination hxy
  obtain ⟨h2, h3⟩ := hab _ _ h1
  constructor
  · linear_combination (s : ℝ) * h2 - (r : ℝ) * h3 - x * hr
  · linear_combination (p : ℝ) * h3 - (q : ℝ) * h2 - y * hr

end Hyperbolic
