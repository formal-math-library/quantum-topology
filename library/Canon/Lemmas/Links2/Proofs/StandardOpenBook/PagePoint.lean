import Canon.Lemmas.Kirby.DualHandles.PagePoint
import Canon.Published2.StandardOpenBook

/-!
# The parametrisation of the pages around the unit circle

The pages of the Kirby calculus proofs, given by a real angle, are the pages of the standard open
book of `ℝ³ ∪ {∞}`, given by a point of the circle.
-/

namespace Published2.Links.StandardOpenBook

open Published2.StandardOpenBook (page pagePoint)

/-- The point of the page of angle `τ` over the point `h` of the flat disc, as the proofs of Kirby
calculus define it, is the value at `h` of the parametrisation of the page of angle `exp (iτ)` of
the standard open book, for all `τ` and `h` for which its denominator is not zero, and only for
these: else the parametrisation has the value infinity. -/
theorem pagePoint_eq_iff (τ : ℝ) (h : ℂ) :
    pagePoint (Circle.exp τ) h = ↑(Kirby.DualHandles.pagePoint τ h) ↔
      Kirby.DualHandles.pageDen τ (‖h‖ ^ 2) ≠ 0 := by
  have hs : 1 + ‖h‖ ^ 2 + (Circle.exp τ : ℂ).re * (1 - ‖h‖ ^ 2) =
      Kirby.DualHandles.pageDen τ (‖h‖ ^ 2) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Kirby.DualHandles.pageDen, mul_comm]
  rw [pagePoint, hs]
  split_ifs with h0
  · simp [h0]
  · refine iff_of_true (congrArg _ ?_) h0
    ext i
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    fin_cases i <;> simp [Kirby.DualHandles.pagePoint] <;> ring

end Published2.Links.StandardOpenBook
