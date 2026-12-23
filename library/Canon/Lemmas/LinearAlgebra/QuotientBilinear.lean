/-
Bilinear maps on quotient modules, without a proof obligation.
-/
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Bilinear maps induced on quotients

`LinearMap.liftQ₂OrZero p q F` is the bilinear map that a bilinear map `F` induces on the quotients
by the submodules `p` and `q`, when `F` vanishes as soon as one argument lies in the submodule
divided out.  No proof of this is asked for: for an `F` that does not vanish there the result is
the zero map, and `LinearMap.liftQ₂OrZero_mk` gives the values once vanishing is known.
-/

namespace LinearMap

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup P] [Module R P]

open Classical in
/-- The bilinear map induced on the quotients `M ⧸ p` and `N ⧸ q` by a bilinear map `F` on `M`
and `N` that vanishes whenever its first argument lies in `p` or its second in `q`.  When `F`
does not vanish there, this is the zero map. -/
noncomputable def liftQ₂OrZero (p : Submodule R M) (q : Submodule R N) (F : M →ₗ[R] N →ₗ[R] P) :
    M ⧸ p →ₗ[R] N ⧸ q →ₗ[R] P :=
  if h : p ≤ LinearMap.ker F ∧ q ≤ LinearMap.ker F.flip then F.liftQ₂ p q h.1 h.2 else 0

/-- The induced bilinear map takes the value `F m n` at the classes of `m` and `n`, when `F`
vanishes on the submodules divided out. -/
theorem liftQ₂OrZero_mk {p : Submodule R M} {q : Submodule R N} {F : M →ₗ[R] N →ₗ[R] P}
    (hp : p ≤ LinearMap.ker F) (hq : q ≤ LinearMap.ker F.flip) (m : M) (n : N) :
    liftQ₂OrZero p q F (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) = F m n := by
  unfold liftQ₂OrZero
  rw [dif_pos ⟨hp, hq⟩]
  rfl

end LinearMap
