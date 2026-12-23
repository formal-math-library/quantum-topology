/-
The quantum dimension as a trace and as a product over the positive roots.
-/
import Canon.Hopf.FRT.Classical.Datum
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Links2.Proofs.RootSystem.QuantumDimension
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.Tilting.LowRank.CartanData
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LevelDictionary
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ModelValue

/-!
# The quantum dimension as a trace

`Canon.CartanDatum.quantumDimension v V` is the trace of `K_{2ρ}` on a module `V` over the
specialisation of Lusztig's form at `v`.  This is the official quantum dimension `Hopf.quantumDim`
of the representation at the element `K_{2ρ}`.  On the Weyl module of highest weight `λ` of the
quantum group of a simple Lie algebra it is the value at `v` of the official quantum dimension
`QuantumGroup.CartanDatum.quantumDimension λ`, an element of `ℚ(v)`; this holds at every `v ≠ 0` in
every field of characteristic zero, roots of unity included.

`Canon.CartanDatum.suQuantumDimension n k` is the case of `sl_n` and `v = exp (πi / (k + n))`.

## Main results

* `Published2.Links.TraceDimension.quantumDimension_eq_quantumDim`: any finite-dimensional module.
* `Published2.Links.TraceDimension.quantumDimension_weylModule`: the Weyl modules.
* `Published2.Links.TraceDimension.suQuantumDimension_eq`: the level `k` of `SU(n)`.
-/

open QuantumGroup QuantumGroup.CartanDatum
open scoped LaurentPolynomial

noncomputable section

namespace Published2.Links.TraceDimension

/-- The quantum dimension of a finite-dimensional module over the specialisation at `v` is the
official quantum dimension of the representation at the element `K_{2ρ}`. -/
theorem quantumDimension_eq_quantumDim {I k : Type*} [Field k] [CharZero k]
    (D : Canon.CartanDatum I) (v : kˣ) (V : Type*) [AddCommGroup V] [Module k V]
    [Module (Canon.LusztigSpecialisation D v) V]
    [IsScalarTower k (Canon.LusztigSpecialisation D v) V] [Module.Finite k V] :
    D.quantumDimension v V = Hopf.quantumDim (Algebra.lsmul k k V)
      (Canon.LusztigSpecialisation.pivotalElement D v) := rfl

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- **The quantum dimension of a Weyl module.** For the Cartan datum of a simple Lie algebra, a
field `k` of characteristic zero and a non-zero `v : k`, the trace of `K_{2ρ}` on the Weyl module
of highest weight `n` is the value at `v` of the official quantum dimension. -/
theorem quantumDimension_weylModule (hC : C.IsSimple) {k : Type} [Field k] [CharZero k] (v : kˣ)
    (n : I → ℕ) :
    C.toOther.quantumDimension v (Canon.LusztigSpecialisation.WeylModule C.toOther v n) =
      RatFunc.eval (algebraMap ℚ k) v (C.quantumDimension fun i => (n i : ℤ)) := by
  have h := LinkPoly.eval_toRatFunc_div v (C.toOther.dimensionLaurent n) 1 (by simp)
  rw [map_one, map_one, div_one, div_one,
    (C.isSimple_toOther hC).1.eval₂_dimensionLaurent v n, LinkPoly.toRatFunc,
    RingHom.ext_int (algebraMap ℤ (RatFunc ℚ)) (Int.castRingHom _)] at h
  rw [← QuantumDimension.eval₂_dimensionLaurent hC]
  exact h.symm

/-- The quantum parameter at the level `k` of `SU(n)` is `exp (πi / (k + n))`. -/
theorem quantumParameter_suLevelRoot {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (((Canon.CartanDatum.typeA (n - 1)).quantumParameter
      (Canon.CartanDatum.suLevelRoot n k) : ℂˣ) : ℂ) =
        Complex.exp (Real.pi * Complex.I / (k + n)) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have hL : ((Canon.CartanDatum.typeA (n - 1)).weightDenominator : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Canon.CartanDatum.weightDenominator_pos.ne'
  rw [Canon.CartanDatum.quantumParameter,
    ← Canon.CartanDatum.TypeA.weightDenominator_eq_connectionIndex, Canon.CartanDatum.suLevelRoot,
    Units.val_pow_eq_pow_val, Canon.CartanDatum.levelRoot, Units.val_mk0, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [← div_div, mul_div_cancel₀ _ hL]

/-- **The quantum dimension at a level of `SU(n)`.** For `n ≥ 2`, every level `k` and every dominant
weight `a`, `Canon.CartanDatum.suQuantumDimension n k a` is the value at `v = exp (πi / (k + n))` of
the official quantum dimension of the simple module of `U_q(sl_n)` of highest weight `a`. -/
theorem suQuantumDimension_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (a : Fin (n - 1) → ℕ) :
    Canon.CartanDatum.suQuantumDimension n k a =
      RatFunc.eval (algebraMap ℚ ℂ) (Complex.exp (Real.pi * Complex.I / (k + n)))
        ((ClassicalSeries.cartanDatum .A n).quantumDimension fun i => (a i : ℤ)) := by
  rw [← quantumParameter_suLevelRoot hn]
  exact quantumDimension_weylModule (C := CartanDatum.typeA (n - 1))
    (CartanDatum.isSimple_typeA (by omega)) _ a

end Published2.Links.TraceDimension
