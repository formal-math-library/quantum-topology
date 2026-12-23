import Canon.Algebra.BigOperators.QPochhammer
import Canon.Lemmas.Fishburn.Series

/-!
# The terms of the Fishburn series

The terms `(1 - v) (1 - v²) ⋯ (1 - vᵐ)` of the Fishburn series of the proofs, where `v = 1 - t`, are
the official q-Pochhammer symbols `qPochhammerSelf` of the power series `1 - t`.
-/

open PowerSeries

namespace Published2.Links.QSeries

/-- The term of number `m` of the Fishburn series is the official q-Pochhammer symbol of length `m`
of the power series `1 - t` with integer coefficients. -/
theorem fishburnProd_eq (m : ℕ) : Fishburn.fishburnProd m = qPochhammerSelf (1 - X : ℤ⟦X⟧) m := by
  rw [Fishburn.fishburnProd, Finset.range_eq_Ico, Finset.prod_Ico_add' (fun i => 1 - (1 - X) ^ i)]
  rfl

end Published2.Links.QSeries
