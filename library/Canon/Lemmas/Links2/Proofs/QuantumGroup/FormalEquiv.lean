/-
The quantum group over formal power series of the proofs is the official h-adic quantum group.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalParameter

/-!
# The quantum group over formal power series and the `h`-adic quantum group

`Canon.FormalQuantumGroup` of a Cartan datum, with its symmetrisers as scalings, is the official
`QuantumGroup.UhB` at `v = e^{h/2}`.

## Main definitions

* `Published2.Links.FormalUh.equiv`: the isomorphism.

## Main statements

* `Published2.Links.FormalUh.equiv_E`, `equiv_F`, `equiv_H`, `equiv_K`: the generators agree.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (halfParameter)

namespace Published2.Links.FormalUh

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}
  (hd : ∀ i, (d i : k) = C.d i)
include hd

/-- A multiple of the parameter `1 / 2` by a symmetriser. -/
theorem d_smul_halfParameter (i : I) : C.d i • halfParameter k = PowerSeries.C (half d i) := by
  rw [halfParameter, half, ← map_nsmul, hd, nsmul_eq_mul, mul_comm]

/-- The parameters `q_i` agree. -/
theorem q_pow_eq (i : I) : QuantumGroup.UhB.q k (halfParameter k) ^ C.d i = q d i :=
  q_pow_eq_of (d_smul_halfParameter hd) i

/-- The quantum group over formal power series of the proofs is the `h`-adic quantum group at
`v = e^{h/2}`. -/
def equiv : Canon.FormalQuantumGroup C.toOther.a d ≃ₐ[k⟦X⟧] UhB k C (halfParameter k) :=
  parameterEquiv (d_smul_halfParameter hd)

/-- The value of the isomorphism on the class of a series. -/
theorem equiv_mk (u : PowerSeries (Free I k)) :
    equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u) =
      UhB.mk k C (halfParameter k) (series I k u) :=
  rfl

/-- `E i` is `E i`. -/
@[simp]
theorem equiv_E (i : I) : equiv hd (E C.toOther.a d i) = UhB.E k C (halfParameter k) i :=
  parameterEquiv_E _ i

/-- `F i` is `F i`. -/
@[simp]
theorem equiv_F (i : I) : equiv hd (F C.toOther.a d i) = UhB.F k C (halfParameter k) i :=
  parameterEquiv_F _ i

/-- `H i` is `H i`. -/
@[simp]
theorem equiv_H (i : I) : equiv hd (H C.toOther.a d i) = UhB.H k C (halfParameter k) i :=
  parameterEquiv_H _ i

/-- The class of the exponential of `H i` is `K i`. -/
theorem equiv_K (i : I) :
    equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d (kSeries d i (freeH i))) =
      (UhB.K k C (halfParameter k) i : UhB k C (halfParameter k)) :=
  parameterEquiv_K _ i

/-- The class of the exponential of `-H i` is the inverse of `K i`. -/
theorem equiv_K_inv (i : I) :
    equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d (kSeries d i (-freeH i))) =
      (((UhB.K k C (halfParameter k) i)⁻¹ : (UhB k C (halfParameter k))ˣ) :
        UhB k C (halfParameter k)) :=
  parameterEquiv_K_inv _ i

end Published2.Links.FormalUh
