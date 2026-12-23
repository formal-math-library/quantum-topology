import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Homfly.SkeinHeckeValue
import Canon.Lemmas.LMOV.Congruence.Basic

/-!
# The Hecke algebras with parameter `s²`

For a unit `s` the proofs about skeins write `Homfly.SqHecke s n`, and those about the integrality
theorem of Labastida, Mariño, Ooguri and Vafa `LMOV.Congruence.Hk s n`, for the algebra with the
quadratic relation `(T - s²) (T + 1) = 0`.  Both are the official Hecke algebra `H_n(t)` at
`t = s²`, that is `HeckeAlgebraB R (t - 1) t n`.  The official algebra with the skein relation
`T - T⁻¹ = s - s⁻¹` is isomorphic to them.

## Main results

* `Published2.Links.HeckeAlgebra.sqHecke_eq`, `Published2.Links.HeckeAlgebra.hk_eq`: the algebras
  agree.
* `Published2.Links.HeckeAlgebra.skeinEquiv`: the isomorphism with the algebra of the skein
  relation.
-/

open HeckeAlgebraB

namespace Published2.Links.HeckeAlgebra

variable {R : Type*} [CommRing R] (s : Rˣ) (n : ℕ)

/-- **The Hecke algebra of the proofs about skeins is the official one** with quadratic relation
`T² = (t - 1) T + t` at `t = s²`, for every unit `s` of a field and every number of strands. -/
theorem sqHecke_eq {K : Type*} [Field K] (s : Kˣ) (n : ℕ) :
    Homfly.SqHecke s n = HeckeAlgebraB K ((s : K) ^ 2 - 1) ((s : K) ^ 2) n :=
  rfl

/-- **The Hecke algebra of the integrality proof is the official one** with quadratic relation
`T² = (t - 1) T + t` at `t = s²`, for every unit `s` of a commutative ring and every number of
strands. -/
theorem hk_eq : LMOV.Congruence.Hk s n = HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n :=
  rfl

/-- The official Hecke algebra with the relation `T² = (s - s⁻¹) T + 1` of the skein is isomorphic
to the algebra of the integrality proof. -/
noncomputable def skeinEquiv :
    HeckeAlgebraB R ((s : R) - ((s⁻¹ : Rˣ) : R)) 1 n ≃ₐ[R] LMOV.Congruence.Hk s n :=
  (rescale n s _ 1).trans (congrParam n
    (by rw [mul_sub, Units.mul_inv, Units.val_pow_eq_pow_val, pow_two])
    (by rw [mul_one, Units.val_pow_eq_pow_val]))

/-- The isomorphism takes the generator `T i` to the crossing `s⁻¹ T i`. -/
theorem skeinEquiv_T (i : Fin (n - 1)) : skeinEquiv s n (T _ _ i) = ((s⁻¹ : Rˣ) : R) • T _ _ i := by
  have h : ∀ {a a' b b' : R} (ha : a = a') (hb : b = b') (r : R),
      congrParam n ha hb (r • T a b i) = r • T a' b' i := by
    rintro a _ b _ rfl rfl r
    rfl
  rw [skeinEquiv, AlgEquiv.trans_apply]
  exact (congrArg _ (rescaleHom_T n s _ 1 i)).trans (h _ _ _)

end Published2.Links.HeckeAlgebra
