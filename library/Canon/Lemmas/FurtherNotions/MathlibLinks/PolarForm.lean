import Canon.Algebra.QuadraticForm.MetricGroup

/-!
# Non-degenerate polar forms and Mathlib's non-degenerate forms

A quadratic form with values in a commutative group has a non-degenerate polar form in the sense of
`QuadraticMap.PolarNondegenerate` exactly when Mathlib calls that form non-degenerate.  Mathlib's
`QuadraticMap.Nondegenerate`, which allows a quadratic form to be degenerate at `2`, is weaker.
-/

namespace QuadraticMap

universe u v

variable {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]
  {Q : QuadraticMap ℤ G (Additive M)}

/-- Agreement with Mathlib. The polar form has trivial kernel exactly when it is non-degenerate as
a bilinear map. -/
theorem polarNondegenerate_iff_nondegenerate_polarBilin :
    Q.PolarNondegenerate ↔ Q.polarBilin.Nondegenerate := by
  rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft fun x y => (polar_comm Q y x).trans,
    LinearMap.separatingLeft_iff_ker_eq_bot, LinearMap.ker_eq_bot, PolarNondegenerate]

/-- A form whose polar form has trivial kernel is non-degenerate in Mathlib's sense. -/
theorem PolarNondegenerate.nondegenerate (h : Q.PolarNondegenerate) : Q.Nondegenerate := by
  have h' : Q.polarBilin.ker = ⊥ := LinearMap.ker_eq_bot.mpr h
  exact ⟨le_bot_iff.mp (Q.radical_le_ker_polarBilin.trans h'.le), by
    rw [h', rank_bot]; exact zero_le_one⟩

end QuadraticMap
