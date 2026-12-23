import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistFunctional

/-!
# Products over a root and the `q`-Pochhammer symbol

The product `∏ (q ^ j e^β - 1)`, `j = 0, …, M - 1`, in the group ring of the root lattice is, up to
the sign `(-1) ^ M`, the `q`-Pochhammer symbol `(e^β; q)_M`.

## Main result

* `rootPochhammer_eq`: `Canon.CartanDatum.rootPochhammer` in terms of `Ring.qPochhammer`.
-/

namespace Published2.Links.RootPochhammer

/-- **The product over a root is the `q`-Pochhammer symbol** `(e^β; q)_M` times `(-1) ^ M`, for
every element `β` of the root lattice, every unit `q` and every length `M`. -/
theorem rootPochhammer_eq {I R : Type*} [CommRing R] (q : Rˣ) (β : I →₀ ℤ) (M : ℕ) :
    Canon.CartanDatum.rootPochhammer q β M =
      (-1) ^ M * Ring.qPochhammer (AddMonoidAlgebra.single β 1)
        (algebraMap R (AddMonoidAlgebra R (I →₀ ℤ)) q) M := by
  rw [Canon.CartanDatum.rootPochhammer, Ring.qPochhammer]
  conv_rhs => rw [← Finset.card_range M, ← Finset.prod_const, Finset.card_range,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← map_pow, ← Algebra.commutes, ← Algebra.smul_def, AddMonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]
  ring

end Published2.Links.RootPochhammer
