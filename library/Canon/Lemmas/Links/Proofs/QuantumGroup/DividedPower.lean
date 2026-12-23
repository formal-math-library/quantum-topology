import Canon.Bridge.Proofs.QuantumGroup.Generic

/-!
# Divided powers of the generators of a quantum group

`QuantumGroup.dividedPowerB v x n` is the quantum divided power `xⁿ / [n]_v!` of an element `x` of
an algebra. `Canon.QuantumGroup.dividedE i n` and `Canon.QuantumGroup.dividedF i n` are the divided
powers of the generators `E_i` and `F_i` of the quantum group over `ℚ(q)`. The latter are the values
of the former at `v = q ^ d_i`, where the `d_i` symmetrize the Cartan matrix.

## Main results

* `Published.Links.DividedPower.dividedE_eq`, `Published.Links.DividedPower.dividedF_eq`: the
  divided powers agree in the quantum group of every root datum.
* `Published.Links.DividedPower.genericEquiv_dividedE`,
  `Published.Links.DividedPower.genericEquiv_dividedF`: they correspond under the isomorphism with
  the quantum group `QuantumGroup.Uq`.
-/

namespace Published.Links.DividedPower

variable {I : Type*}

section

variable {D : Canon.CartanDatum I} {X : Type*} [AddCommGroup X] {R : Canon.RootDatum D X}

/-- The divided power `Canon.QuantumGroup.dividedE` is the divided power
`QuantumGroup.dividedPowerB` of the generator `E_i`, taken at `q ^ d_i`: the two are the same element
of the quantum group over `ℚ(q)` of every root datum. -/
theorem dividedE_eq (i : I) (n : ℕ) :
    (Canon.QuantumGroup.dividedE i n : Canon.QuantumGroup R Canon.qVar) =
      QuantumGroup.dividedPowerB (Canon.qVar ^ D.d i) (Canon.QuantumGroup.E i) n := by
  rw [Canon.QuantumGroup.dividedE, QuantumGroup.dividedPowerB, Ring.inverse_eq_inv',
    QuantumGroup.otherQFactorial_eq]

/-- The divided power `Canon.QuantumGroup.dividedF` is the divided power
`QuantumGroup.dividedPowerB` of the generator `F_i`, taken at `q ^ d_i`. -/
theorem dividedF_eq (i : I) (n : ℕ) :
    (Canon.QuantumGroup.dividedF i n : Canon.QuantumGroup R Canon.qVar) =
      QuantumGroup.dividedPowerB (Canon.qVar ^ D.d i) (Canon.QuantumGroup.F i) n := by
  rw [Canon.QuantumGroup.dividedF, QuantumGroup.dividedPowerB, Ring.inverse_eq_inv',
    QuantumGroup.otherQFactorial_eq]

end

section

variable (C : QuantumGroup.CartanDatum I)

open QuantumGroup (genericParameter dividedPowerB)
open QuantumGroup.Uq (E F genericEquiv)

/-- The isomorphism of the two quantum groups of a root lattice over `ℚ(q)` carries the divided
power `QuantumGroup.dividedPowerB` of `E_i` to `Canon.QuantumGroup.dividedE`. -/
theorem genericEquiv_dividedE (i : I) (n : ℕ) :
    genericEquiv C (dividedPowerB (genericParameter ℚ ^ C.d i)
      (E (RatFunc ℚ) (genericParameter ℚ) (QuantumGroup.RootDatum.rootLattice C) i) n) =
      Canon.QuantumGroup.dividedE i n :=
  QuantumGroup.Uq.genericEquiv_dividedPower_E C i n

/-- The isomorphism of the two quantum groups of a root lattice over `ℚ(q)` carries the divided
power `QuantumGroup.dividedPowerB` of `F_i` to `Canon.QuantumGroup.dividedF`. -/
theorem genericEquiv_dividedF (i : I) (n : ℕ) :
    genericEquiv C (dividedPowerB (genericParameter ℚ ^ C.d i)
      (F (RatFunc ℚ) (genericParameter ℚ) (QuantumGroup.RootDatum.rootLattice C) i) n) =
      Canon.QuantumGroup.dividedF i n :=
  QuantumGroup.Uq.genericEquiv_dividedPower_F C i n

end

end Published.Links.DividedPower
