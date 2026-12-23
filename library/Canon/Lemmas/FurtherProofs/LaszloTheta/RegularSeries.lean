/-
Vectors of Laurent series without terms of low degree.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.LaurentSeries

/-!
# Vectors of Laurent series of bounded order

## Main definitions

* `LaszloTheta.regularSeries`: the vectors of Laurent series without terms below a degree; in
  degree zero, the vectors of power series.
-/

noncomputable section

namespace LaszloTheta

/-- The vectors of Laurent series without terms below the degree `n`. -/
def regularSeries (ι : Type*) (n : ℤ) : Submodule ℂ (ι → LaurentSeries ℂ) where
  carrier := {v | ∀ i, ∀ k < n, (v i).coeff k = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hv hv' i k hk := by simp [hv i k hk, hv' i k hk]
  smul_mem' c v hv i k hk := by simp [hv i k hk]

end LaszloTheta

end
