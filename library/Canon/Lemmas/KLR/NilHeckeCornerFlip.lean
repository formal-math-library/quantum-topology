/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KLR.Flip
import Canon.Lemmas.KLR.NilHeckeCorner

/-!
# The flipped idempotent of the nilHecke ring `R(n j)`

The flip `KLRAlgebra.psi` of diagrams about a horizontal axis reverses products, so it carries
the two-sided ideal of the idempotent `e_{j,n}` of `R(n j)` onto that of `ψ(e_{j,n})`.

* `KLRAlgebra.exists_sum_mul_psi_nilIdem_mul_eq_one`: the two-sided ideal of `ψ(e_{j,n})` is all
  of `R(n j)`, in the form `1 = ∑ t, u t * ψ(e_{j,n}) * v t`.
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The identity of `R(n j)` lies in the two-sided ideal of the flipped idempotent `ψ(e_{j,n})`:
it is a finite sum of products `u ψ(e_{j,n}) v`. -/
theorem exists_sum_mul_psi_nilIdem_mul_eq_one (j : I) (n : ℕ) :
    ∃ (m : ℕ) (u v : Fin m → KLRAlgebra Q (n • ({j} : Multiset I))),
      ∑ t, u t * psi Q _ (nilIdem Q j n) * v t = 1 := by
  obtain ⟨ι, _, a, b, h⟩ := exists_sum_mul_nilIdem_mul_eq_one Q j n
  refine ⟨Fintype.card ι, fun t => psi Q _ (b ((Fintype.equivFin ι).symm t)),
    fun t => psi Q _ (a ((Fintype.equivFin ι).symm t)), ?_⟩
  have h1 := congrArg (psi Q _) h
  rw [map_sum, psi_one] at h1
  rw [← h1, Equiv.sum_comp (Fintype.equivFin ι).symm
    fun i => psi Q _ (b i) * psi Q _ (nilIdem Q j n) * psi Q _ (a i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [psi_mul, psi_mul, mul_assoc]

end KLRAlgebra
