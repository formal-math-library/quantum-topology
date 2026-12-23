/-
The Ocneanu trace as a polynomial in its parameter.
-/
import Canon.Lemmas.Hecke.OcneanuTrace
import Canon.Lemmas.Hecke.TowerBaseChange
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# The Ocneanu trace as a polynomial in its parameter

The trace of a fixed element of the Hecke algebra with `m` generators depends on the parameter
polynomially, with degree at most `m`, and the polynomial specialises along every map of ground
rings.

## Main results

* `HeckeAlgebraB.Induced.exists_tracePolynomial`: the polynomial of an element.
-/

universe u

namespace HeckeAlgebraB

namespace Induced

open Polynomial

variable {P : Type u} [CommRing P] (a b : P)

/-- **The trace as a polynomial in the parameter.**  For an element `x` of the Hecke algebra with
`m` generators there is a polynomial of degree at most `m` over the ground ring whose value at
`τ`, after any change of rings, is the trace with parameter `τ` of the image of `x`. -/
theorem exists_tracePolynomial (m : ℕ) (x : HeckeAlgebraB P a b (m + 1)) :
    ∃ p : P[X], p.natDegree ≤ m ∧ ∀ (K : Type u) [CommRing K] (φ : P →+* K) (τ : K),
      trGen τ m (mapRingHom φ a b (m + 1) x) = p.eval₂ φ τ := by
  induction m with
  | zero =>
    obtain ⟨r, rfl⟩ := eq_algebraMap_of_one_strand x
    refine ⟨C r, (natDegree_C r).le, fun K _ φ τ => ?_⟩
    rw [eval₂_C, Algebra.algebraMap_eq_smul_one, mapRingHom_smul, map_one, map_smul, trGen_one,
      smul_eq_mul, mul_one]
  | succ m ih =>
    induction x using induction_up with
    | hup y =>
      obtain ⟨p, hp, hev⟩ := ih y
      refine ⟨p, hp.trans m.le_succ, fun K _ φ τ => ?_⟩
      rw [mapRingHom_up, trGen_up, hev K φ τ]
    | hmid y y' =>
      obtain ⟨p, hp, hev⟩ := ih (y * y')
      refine ⟨X * p, natDegree_mul_le.trans (by have := natDegree_X_le (R := P); omega),
        fun K _ φ τ => ?_⟩
      rw [map_mul (mapRingHom φ a b _), map_mul (mapRingHom φ a b _), mapRingHom_up, mapRingHom_up,
        mapRingHom_gen φ (Nat.lt_succ_self m),
        trGen_mid, ← map_mul, hev K φ τ, eval₂_mul, eval₂_X]
    | hadd y y' hy hy' =>
      obtain ⟨p, hp, hev⟩ := hy
      obtain ⟨p', hp', hev'⟩ := hy'
      refine ⟨p + p', (natDegree_add_le p p').trans (max_le hp hp'), fun K _ φ τ => ?_⟩
      rw [map_add, map_add, hev K φ τ, hev' K φ τ, eval₂_add]

end Induced

end HeckeAlgebraB
