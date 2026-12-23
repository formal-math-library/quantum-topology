/-
Bilinear maps with values in the ring of scalars pass to the quotients by the torsion submodules.
-/
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Bilinear maps modulo torsion

A bilinear map `β : M → N → R` with values in the commutative ring of scalars vanishes as soon as
one of its arguments is a torsion element, so it induces a bilinear map
`LinearMap.torsionQuotient₂ β` on the quotients of `M` and `N` by their torsion submodules.
-/

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A bilinear map with values in the ring of scalars vanishes when its first argument is a
torsion element. -/
theorem torsion_le_ker (β : M →ₗ[R] N →ₗ[R] R) : Submodule.torsion R M ≤ LinearMap.ker β := by
  intro a ha
  obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff a).1 ha
  refine LinearMap.mem_ker.2 (LinearMap.ext fun b => ?_)
  have h0 : (r : R) * β a b = 0 := by
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul]
    rw [show (r : R) • a = 0 from hr, map_zero, LinearMap.zero_apply]
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff r.2).1 h0

/-- The bilinear map that a bilinear map `β` with values in the ring of scalars induces on the
quotients by the torsion submodules. -/
noncomputable def torsionQuotient₂ (β : M →ₗ[R] N →ₗ[R] R) :
    (M ⧸ Submodule.torsion R M) →ₗ[R] (N ⧸ Submodule.torsion R N) →ₗ[R] R :=
  β.liftQ₂ _ _ (torsion_le_ker β) (torsion_le_ker β.flip)

/-- The induced map takes the value `β a b` on the classes of `a` and `b`. -/
@[simp]
theorem torsionQuotient₂_mk (β : M →ₗ[R] N →ₗ[R] R) (a : M) (b : N) :
    torsionQuotient₂ β (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) = β a b :=
  rfl

end LinearMap
