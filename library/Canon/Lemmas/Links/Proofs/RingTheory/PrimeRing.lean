import Canon.Other.Proofs.Algebra.PrimeRing
import Canon.RingTheory.PrimeRing
import Canon.RingTheory.PrimeRingForm

/-!
# Prime rings

A ring with `1 ≠ 0` in which `a R b = 0` forces `a = 0` or `b = 0` is a prime ring. The library
says this as the class `Canon.IsPrimeRing` and as the propositions `Ring.IsPrimeRing` and
`IsPrimeRingB`. The three are equivalent.

## Main results

* `Published.Links.PrimeRing.isPrimeRing_iff`: `Canon.IsPrimeRing` is `Ring.IsPrimeRing`.
* `Published.Links.PrimeRing.isPrimeRing_iff_isPrimeRingB`: `Canon.IsPrimeRing` is `IsPrimeRingB`.
-/

namespace Published.Links.PrimeRing

variable (R : Type*) [Ring R]

/-- **The two notions of prime ring agree**: a ring is prime in the sense of `Canon.IsPrimeRing`
exactly when it is prime in the sense of `Ring.IsPrimeRing`. -/
theorem isPrimeRing_iff : Canon.IsPrimeRing R ↔ Ring.IsPrimeRing R :=
  ⟨fun h => ⟨one_ne_zero, fun _ _ => h.eq_zero_or_eq_zero_of_forall_mul_eq_zero⟩,
    fun h => { toNontrivial := ⟨1, 0, h.1⟩
               eq_zero_or_eq_zero_of_forall_mul_eq_zero := fun {a b} => h.2 a b }⟩

/-- A ring is prime in the sense of `Canon.IsPrimeRing` exactly when it is prime in the sense of
`IsPrimeRingB`. -/
theorem isPrimeRing_iff_isPrimeRingB : Canon.IsPrimeRing R ↔ IsPrimeRingB R :=
  ⟨fun h => ⟨h.toNontrivial, fun _ _ => h.eq_zero_or_eq_zero_of_forall_mul_eq_zero⟩,
    fun h => { toNontrivial := h.1
               eq_zero_or_eq_zero_of_forall_mul_eq_zero := fun {a b} => h.2 a b }⟩

end Published.Links.PrimeRing
