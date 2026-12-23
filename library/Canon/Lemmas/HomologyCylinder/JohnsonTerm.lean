/-
The terms of the Johnson filtration as kernels.
-/
import Canon.HomologyCylinder.NilpotentAut

/-!
# The terms of the Johnson filtration as kernels

## Main results

* `HomologyCylinder.inJohnsonTerm_iff_nilpotentAut`: the term `H[n]` is the kernel of `σ_n`.
-/

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S)

/-- A homology cylinder lies in the term `H[n]` of the Johnson filtration exactly if its
automorphism `σ_n` of `π ⧸ Γ_n π` is the identity. -/
theorem inJohnsonTerm_iff_nilpotentAut (n : ℕ) : M.InJohnsonTerm n ↔ M.nilpotentAut n = 1 :=
  ⟨fun h => M.nilpotentAut_eq fun x => (DFunLike.congr_fun h x).symm,
    fun h => MonoidHom.ext fun x =>
      (M.piMinus_nilpotentAut n x).symm.trans (congrArg _ (DFunLike.congr_fun h x))⟩

end HomologyCylinder
