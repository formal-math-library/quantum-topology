/-
The product orientation of two bases indexed by initial segments of the natural numbers.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Mathlib.Data.Real.Basic

/-!
# The product of the orientations of two bases

* `Orientation.prod_reindex_orientation`: the product of the orientations of two bases is the
  orientation of the first basis followed by the second.
-/

open Module

noncomputable section

namespace Orientation

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

/-- The product of the orientations of two bases, indexed by `Fin m` and `Fin n`, is the
orientation of the first basis followed by the second, indexed by `Fin (m + n)`. -/
theorem prod_reindex_orientation {m n : ℕ} (hE : finrank ℝ E = m) (hF : finrank ℝ F = n)
    (b : Basis (Fin m) ℝ E) (c : Basis (Fin n) ℝ F)
    (h : m + n = finrank ℝ (E × F)) :
    Orientation.prod (b.reindex (finCongr hE.symm)).orientation
        (c.reindex (finCongr hF.symm)).orientation =
      (((b.prod c).reindex finSumFinEquiv).reindex (finCongr h)).orientation := by
  subst hE
  subst hF
  rw [prod_basis_orientation]
  rfl

end Orientation
