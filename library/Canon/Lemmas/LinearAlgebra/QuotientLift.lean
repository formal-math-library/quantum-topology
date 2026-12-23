/-
Linear maps on quotient modules, without a proof obligation.
-/
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Linear maps induced on a quotient

`LinearMap.liftQOrZero p F` is the linear map that a linear map `F` induces on the quotient by
the submodule `p`, when `F` vanishes on `p`.  No proof of this is asked for: for an `F` that does
not vanish on `p` the result is the zero map (`LinearMap.liftQOrZero_of_not_le`), and
`LinearMap.liftQOrZero_mk` gives the values once vanishing is known.
-/

namespace LinearMap

variable {R M P : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]

open Classical in
/-- The linear map induced on the quotient `M ⧸ p` by a linear map `F` on `M` that vanishes on
the submodule `p`.  When `F` does not vanish on `p`, this is the zero map. -/
noncomputable def liftQOrZero (p : Submodule R M) (F : M →ₗ[R] P) : M ⧸ p →ₗ[R] P :=
  if h : p ≤ LinearMap.ker F then p.liftQ F h else 0

/-- The induced map takes the value `F m` at the class of `m`, when `F` vanishes on the
submodule divided out. -/
theorem liftQOrZero_mk {p : Submodule R M} {F : M →ₗ[R] P} (hp : p ≤ LinearMap.ker F) (m : M) :
    liftQOrZero p F (Submodule.Quotient.mk m) = F m := by
  unfold liftQOrZero
  rw [dif_pos hp]
  rfl

/-- The induced map is zero when `F` does not vanish on the submodule divided out. -/
theorem liftQOrZero_of_not_le {p : Submodule R M} {F : M →ₗ[R] P}
    (hp : ¬ p ≤ LinearMap.ker F) : liftQOrZero p F = 0 := by
  unfold liftQOrZero
  rw [dif_neg hp]

end LinearMap
