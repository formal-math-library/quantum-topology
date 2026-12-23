import Canon.Bridge.Proofs.Export.Invariant.LevelColour
import Canon.Bridge.Proofs.QuantumLie.TypeA
import Canon.Bridge.Proofs.WRT.StarSurgery.LevelColour
import Canon.Export.Invariant.AlcoveColour
import Canon.Export.TQFT.LevelConstants
import Canon.Lemmas.Export.Invariant.QuantumDimensionEval
import Canon.Lemmas.Links2.Proofs.RootSystem.QuantumDimension
import Canon.Lemmas.Tilting.LowRank.CartanData

/-!
# The colour of a level of `SU(n)`

The official colour `Export.alcoveColour` of a level has rational functions of `v ^ (1 / D)` as
coefficients, the quantum dimensions of the weights of the level.  Their values at the root of the
level are the coefficients of `Canon.CartanDatum.alcoveColour`, and for the Cartan datum of type
`A_{n - 1}` those of the colour `Canon.CartanDatum.levelColour` of `SU(n)`.

For `n = 2` the colour is also the official Kirby colour of the skein module of the solid torus,
with the `i`-th Chebyshev polynomial in the place of the module of highest weight `i`.

## Main results

* `eval_alcoveColour`: the colours of a level of a simple Lie algebra.
* `levelColour_eq_eval_alcoveColour`: the colour of a level of `SU(n)`.
* `levelKirbyColour_eq_sum_levelColour`: the colour of a level of `SU(2)` in the solid torus.
-/

open QuantumGroup QuantumInvariant WRT.Lie
open scoped LaurentPolynomial

noncomputable section

namespace Published2.Links.LevelColour

/-- A rational function with rational coefficients, evaluated at an element `a` of a field of
rational functions, is its image under the homomorphism of fields that carries the variable to
`a`. -/
theorem eval_eq_ringHom {φ : RatFunc ℚ →+* RatFunc ℂ} {a : RatFunc ℂ} (hφ : φ RatFunc.X = a)
    (x : RatFunc ℚ) : RatFunc.eval (algebraMap ℚ (RatFunc ℂ)) a x = φ x := by
  have key : ∀ p : Polynomial ℚ,
      Polynomial.eval₂ (algebraMap ℚ (RatFunc ℂ)) a p = φ (algebraMap _ _ p) := fun p => by
    rw [← RingHom.comp_apply, ← Polynomial.coe_eval₂RingHom]
    congr 1
    exact Polynomial.ringHom_ext' (RingHom.ext_rat _ _) (by simp [RatFunc.algebraMap_X, hφ])
  rw [RatFunc.eval, key, key, ← map_div₀, RatFunc.num_div_denom]

/-- A substitution `v ↦ X ^ n` carries the value of an integral Laurent polynomial at `v` to its
value at `X ^ n`. -/
theorem map_eval₂_var {φ : RatFunc ℚ →+* RatFunc ℂ} {n : ℕ}
    (hφ : φ RatFunc.X = ((ratParam ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ)) (P : ℤ[T;T⁻¹]) :
    φ (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) QuantumDimension.var P) =
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℂ)) (ratParam ^ n) P := by
  induction P using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T k a =>
    simp only [map_mul, LaurentPolynomial.eval₂_T, eq_intCast, map_intCast,
      Units.val_zpow_eq_zpow_val, map_zpow₀]
    rw [← hφ]
    rfl

section Simple

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The colour of a level of a simple Lie algebra.**  The coefficients of the official colour of
the level `k`, evaluated at the root of the level, are those of the colour of the fundamental
alcove. -/
theorem eval_alcoveColour (hC : C.IsSimple) (k : ℕ) (w : I → ℕ) :
    RatFunc.eval (RingHom.id ℂ) (C.toOther.shiftedLevelRoot k : ℂ)
        (Export.alcoveColour C k fun i => (w i : ℤ)) =
      C.toOther.alcoveColour k w := by
  have hD := C.isNormalisedSimple_toOther hC
  have hmem : w ∈ C.toOther.alcoveWeights k ↔ (fun i => (w i : ℤ)) ∈ C.levelWeights k := by
    rw [hD.mem_alcoveWeights_iff, Canon.CartanDatum.shiftedLevel,
      CartanDatum.lacingNumber_toOther_eq_rootLengthRatio hC,
      CartanDatum.dualCoxeterNumber_toOther hC, CartanDatum.fundamentalAlcove_toOther hC]
  by_cases hw : w ∈ C.toOther.alcoveWeights k
  · have hidx := C.natCast_connectionIndex_toOther hC.1
    obtain ⟨φ, hφ⟩ := Export.exists_ringHom_X_zpow (d := C.toOther.connectionIndex) (by
      have := C.index_pos hC.1
      omega)
    have hX : φ RatFunc.X = ((ratParam ^ C.index : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
      rw [hφ, ← hidx, Units.val_zpow_eq_zpow_val]
      rfl
    rw [Export.alcoveColour, if_pos (hmem.1 hw), eval_eq_ringHom hX,
      Canon.CartanDatum.alcoveColour_apply hw, ← hD.1.1.eval₂_dimensionLaurent,
      ← QuantumDimension.eval₂_dimensionLaurent hC,
      map_eval₂_var (n := C.toOther.connectionIndex) (by rw [hφ, zpow_natCast]; rfl)]
    exact (eval_eval₂_ratParam_pow _ _ _).2
  · rw [Export.alcoveColour, if_neg (hmem.not.1 hw), RatFunc.eval_zero,
      Canon.CartanDatum.alcoveColour_apply_of_notMem hw]

end Simple

open Canon.CartanDatum

/-- **The colour of a level of `SU(n)`**, for `n ≥ 2`, is the official colour of the level for the
Cartan datum of type `A_{n - 1}`, evaluated at the root of the level. -/
theorem levelColour_eq_eval_alcoveColour {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (w : Fin (n - 1) → ℕ) :
    levelColour n k w =
      RatFunc.eval (RingHom.id ℂ) (suLevelRoot n k : ℂ)
        (Export.alcoveColour (CartanDatum.typeA (n - 1)) k fun i => (w i : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := Nat.le_of_succ_le_succ hn
  have : NeZero m := ⟨by omega⟩
  rw [← alcoveColour_typeA, ← shiftedLevelRoot_typeA]
  exact (eval_alcoveColour (CartanDatum.isSimple_typeA hm) k w).symm

open Polynomial in
/-- **The colour of a level of `SU(2)`**, with the `i`-th Chebyshev polynomial in the core of the
solid torus in the place of the module of highest weight `i`, is the official Kirby colour of index
`2 (k + 2)`, at each unit `A` for which `-A²` is the square of the root of the level. -/
theorem levelKirbyColour_eq_sum_levelColour (k : ℕ) {A : ℂˣ}
    (hA : A ^ 2 = -suLevelRoot 2 k ^ 2) :
    Export.levelKirbyColour (2 * (k + 2)) A =
      (levelColour 2 k).sum fun (w : Fin 1 → ℕ) c => C c * Chebyshev.S ℂ (w 0) := by
  have h : levelColour 2 k =
      ∑ v ∈ levelWeights 2 k, Finsupp.single v (suQuantumDimension 2 k v) := rfl
  rw [h, ← Finsupp.sum_finsetSum_index (by simp) (by intros; simp [add_mul])]
  simp only [Finsupp.sum_single_index, zero_mul, map_zero]
  rw [sum_levelWeights_two, Export.levelKirbyColour, WRT.twistedColor, WRT.levelColours,
    if_pos (even_two_mul _), Nat.mul_div_cancel_left _ two_pos]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hS : (Chebyshev.S ℂ i).eval (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) =
      Canon.qNat (suLevelRoot 2 k ^ 2) (i + 1) := by
    rw [hA, inv_neg, Units.val_neg, Units.val_neg, neg_neg, sub_neg_eq_add,
      Canon.chebyshevS_eval_eq_qInt, Canon.qInt_natCast]
  rw [suQuantumDimension_two, hS, zpow_zero, Units.val_one, mul_one]

end Published2.Links.LevelColour

end
