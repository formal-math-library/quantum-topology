/-
The polynomial of a two-bridge knot in the proofs and its Riley polynomial.
-/
import Canon.Lemmas.Links3.CharacterVariety.RileyForm
import Canon.Lemmas.Links3.Proofs.Knot.TwoBridgeSymmetry
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Characters
import Canon.Published3.CharacterVariety.RileyPolynomial

/-!
# The relation polynomial of a two-bridge knot and the Riley polynomial

The proofs describe the characters of the group of a two-bridge knot by a polynomial in the trace
`y` of the product of two meridians, for each trace `x` of a meridian.  It comes from the continued
fraction of the knot and vanishes on the reducible characters as well.  Riley's matrices have the
parameter `τ`, and for them the polynomial is `-τ` times the square of the Riley polynomial: the
factor `τ` belongs to the reducible characters, and the roots of the Riley polynomial give the
others.

## Main results

* `Published3.Links.RileyRelation.exists_relationPolynomial_comp`
-/

universe u v

open Canon Canon.UnorientedVirtualTangleDiagram Canon.CharacterVariety
open Matrix Polynomial
open FreeGroup (of)
open Published2.RileyForm
open Published3.Links.TwoBridgeSymmetry

namespace Published3.Links.RileyRelation

variable {R : Type*} [CommRing R]

/-- The matrix of a word that stays the same when it is read from right to left with the letters
exchanged is symmetric up to the factor `τ`. -/
theorem wordMatrix_apply_one_zero {w : FreeGroup (Fin 2)}
    (hw : (FreeGroup.lift ![(of 1)⁻¹, (of 0)⁻¹] w)⁻¹ = w) (μ : Rˣ) (τ : R) :
    (wordMatrix μ τ w).1 1 0 = τ * (wordMatrix μ τ w).1 0 1 := by
  have hμ : (μ : R) * ↑μ⁻¹ = 1 := μ.mul_inv
  have key (v : FreeGroup (Fin 2)) : (wordMatrix μ τ v).1ᵀ * !![τ, 0; 0, 1] *
      (wordMatrix μ τ (FreeGroup.lift ![(of 1)⁻¹, (of 0)⁻¹] v)).1 = !![τ, 0; 0, 1] := by
    induction v using FreeGroup.induction_on with
    | C1 => simp
    | of i =>
      fin_cases i
      · simp only [Fin.zero_eta, FreeGroup.lift_apply_of, cons_val_zero, map_inv, 
          SpecialLinearGroup.coe_inv, coe_wordMatrix_zero, coe_wordMatrix_one, adjugate_fin_two_of]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind
      · simp only [Fin.mk_one, FreeGroup.lift_apply_of, cons_val_one, cons_val_fin_one, map_inv, 
          SpecialLinearGroup.coe_inv, coe_wordMatrix_zero, coe_wordMatrix_one, adjugate_fin_two_of]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind
    | inv_of i h =>
      have h1 (M : SpecialLinearGroup (Fin 2) R) : M.1 * M⁻¹.1 = 1 := by
        rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
      rw [map_inv, map_inv, map_inv]
      refine (congrArg (fun Z => _ * Z * _) h.symm).trans ?_
      rw [← mul_assoc, ← mul_assoc, ← transpose_mul, h1, transpose_one, one_mul, mul_assoc, h1,
        mul_one]
    | mul v w hv hw' =>
      rw [map_mul, map_mul, map_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
        transpose_mul, mul_assoc, ← mul_assoc _ (wordMatrix μ τ _).1, mul_assoc,
        ← mul_assoc (wordMatrix μ τ v).1ᵀ, ← mul_assoc (wordMatrix μ τ v).1ᵀ, hv, ← mul_assoc, hw']
  have h1 := congrArg (· * (wordMatrix μ τ w).1) (key w)
  rw [inv_eq_iff_eq_inv] at hw
  simp only [hw, map_inv, mul_assoc] at h1
  rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, mul_one] at h1
  have h2 := congrFun (congrFun h1 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h2
  rw [← h2, mul_comm]

/-- The trace at the left ends of a rational tangle, for Riley's matrices. -/
theorem trace_pairEnds {l : List ℤ} {w : FreeGroup (Fin 2)} {ε : ℤˣ}
    (hw : (FreeGroup.lift ![(of 1)⁻¹, (of 0)⁻¹] w)⁻¹ = w)
    (h : pairEnds true l (of (0 : Fin 2), of (1 : Fin 2)) 3 =
      FreeGroup.lift ![of 1 ^ (ε : ℤ), of 0] w * (of 1 ^ (ε : ℤ))⁻¹ *
        (FreeGroup.lift ![of 1 ^ (ε : ℤ), of 0] w)⁻¹) (μ : Rˣ) (τ : R) :
    (endTraces ((μ + ↑μ⁻¹ : R) * (μ + ↑μ⁻¹))
      (if ε = 1 then τ + ((μ : R) ^ 2 + (↑μ⁻¹ : R) ^ 2) else 2 - τ) true l).1 - 2 =
      -τ * ((wordMatrix μ τ w).1 0 0 + ((↑μ⁻¹ : R) - μ) * (wordMatrix μ τ w).1 0 1) ^ 2 := by
  have hμ : (μ : R) * ↑μ⁻¹ = 1 := μ.mul_inv
  set A := wordMatrix μ τ (of 0) with hA
  set B := wordMatrix μ τ (of 1) with hB
  set W := wordMatrix μ τ w with hW
  have hεε : (ε : ℤ) * ε = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have htA : A.1.trace = μ + ↑μ⁻¹ := by rw [hA, coe_wordMatrix_zero, trace_fin_two_of]
  have htB : B.1.trace = μ + ↑μ⁻¹ := by rw [hB, coe_wordMatrix_one, trace_fin_two_of]
  have htA' : (A ^ (ε : ℤ)).1.trace = μ + ↑μ⁻¹ := by
    obtain rfl | rfl := Int.units_eq_one_or ε
    · simpa using htA
    · simpa using (trace_inv_sl A).trans htA
  have hy : (B * A ^ (ε : ℤ)).1.trace =
      if ε = 1 then τ + ((μ : R) ^ 2 + (↑μ⁻¹ : R) ^ 2) else 2 - τ := by
    obtain rfl | rfl := Int.units_eq_one_or ε
    · rw [if_pos rfl, Units.val_one, zpow_one, SpecialLinearGroup.coe_mul, hA, hB,
        coe_wordMatrix_zero, coe_wordMatrix_one, mul_fin_two, trace_fin_two_of]
      ring
    · rw [if_neg (by decide), Units.val_neg, Units.val_one, zpow_neg_one,
        SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, hA, hB, coe_wordMatrix_zero,
        coe_wordMatrix_one, adjugate_fin_two_of, mul_fin_two, trace_fin_two_of]
      linear_combination 2 * hμ
  rw [← hy, ← (traces_pairEnds htB htA' true l).2, endsTrace, TwoBridge.pairEnds_zero]
  have h3 : pairEnds true l (B, A ^ (ε : ℤ)) 3 = W * A⁻¹ * W⁻¹ := by
    have h' := congrFun (map_pairEnds (FreeGroup.lift ![B, A ^ (ε : ℤ)]) true l (of 0, of 1)) 3
    have hcomp : FreeGroup.lift ![B, A ^ (ε : ℤ)] (FreeGroup.lift ![of 1 ^ (ε : ℤ), of 0] w) =
        W := by
      refine DFunLike.congr_fun (f := (FreeGroup.lift ![B, A ^ (ε : ℤ)]).comp
        (FreeGroup.lift ![of 1 ^ (ε : ℤ), of 0])) (FreeGroup.ext_hom _ _ fun i => ?_) w
      fin_cases i <;> simp [← zpow_mul, hεε, hA, hB]
    rw [Function.comp_apply, h, map_mul, map_mul, map_inv, map_inv, hcomp] at h'
    simpa [← zpow_mul, hεε] using h'.symm
  rw [h3]
  obtain ⟨a, b, c, hWe⟩ : ∃ a b c, W.1 = !![a, b; τ * b, c] :=
    ⟨_, _, _, (eta_fin_two W.1).trans (by rw [wordMatrix_apply_one_zero hw μ τ])⟩
  have hdet := W.2
  rw [hWe, det_fin_two_of] at hdet
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_inv, hWe, hA, hB, coe_wordMatrix_zero,
    coe_wordMatrix_one, adjugate_fin_two_of, adjugate_fin_two_of, mul_fin_two, mul_fin_two,
    mul_fin_two, trace_fin_two_of]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  linear_combination 2 * (μ : R) * ↑μ⁻¹ * hdet + 2 * hμ

/-- **The relation polynomial and the Riley polynomial.** Let a knot diagram with a crossing close
up the rational tangle with the continued fraction `l`. There is a word `w` for which the relation
of the proofs for `x` and `y` is the official relation for `y` or its inverse and `x`. When the
eigenvalue of a meridian is `μ`, the polynomial of the proofs, in the trace of `x y` for Riley's
matrices, is `-τ` times the square of the official Riley polynomial of `w`. -/
theorem exists_relationPolynomial_comp {D : LinkDiagram} (hD : D.IsKnotDiagram)
    (x₀ : Fin D.numCrossings × Fin 4) {l : List ℤ}
    (hl : D.toUnorientedDiagram.IsIso (denominatorClosure (rationalTangle l))) :
    ∃ (w : FreeGroup (Fin 2)) (ε : ℤˣ),
      (∀ (G : Type u) [Group G] (x y : G),
        UnorientedVirtualTangleDiagram.TwoBridgeRelation l (x, y) ↔
          Published3.TwoBridgeRelation w (y ^ (ε : ℤ)) x) ∧
      ∀ (R : Type v) [CommRing R] (μ : Rˣ),
        (relationPolynomial l ((μ : R) + ↑μ⁻¹)).comp
            (if ε = 1 then X + C ((μ : R) ^ 2 + (↑μ⁻¹ : R) ^ 2) else 2 - X) =
          -X * rileyPolynomial w μ ^ 2 := by
  obtain ⟨w, ε, hw, h⟩ := exists_symmetric_word hD x₀ hl
  refine ⟨w, ε, fun G _ x y => twoBridgeRelation_iff_of_word h x y, fun R _ μ => ?_⟩
  have h1 := trace_pairEnds hw h (Units.map (C : R →+* R[X]).toMonoidHom μ) X
  have h2 := eval_relationPolynomial l (C ((μ : R) + ↑μ⁻¹))
    (if ε = 1 then X + C ((μ : R) ^ 2 + (↑μ⁻¹ : R) ^ 2) else 2 - X)
  rw [← map_relationPolynomial, eval_map] at h2
  refine h2.trans (Eq.trans ?_ (h1.trans ?_))
  · simp
  · simp [rileyPolynomial, wordMatrix]

end Published3.Links.RileyRelation
