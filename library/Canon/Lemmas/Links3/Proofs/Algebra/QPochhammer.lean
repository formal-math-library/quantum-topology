import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Lemmas.EichlerIntegral.KontsevichSeries

/-!
# The q-Pochhammer symbol of a variable

The product `(1 - x) (1 - q x) ⋯ (1 - q ^ (n - 1) x)` of the proofs, a power series in `x` for an
element `q` of a commutative ring, is the official q-Pochhammer symbol `(x; q)_n` in the ring of
power series.

## Main result

* `Published3.Links.qProd_eq_qPochhammer`
-/

namespace Published3.Links

open PowerSeries

/-- The product of the proofs is the q-Pochhammer symbol `(x; q)_n` of the variable `x`. -/
theorem qProd_eq_qPochhammer {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    EichlerIntegral.qProd q n = Ring.qPochhammer (X : R⟦X⟧) (C q) n :=
  Finset.prod_congr rfl fun i _ => by rw [map_pow, mul_comm]

end Published3.Links
