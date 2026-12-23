/-
Quadratic exponential sums in several variables.
-/
import Canon.Lemmas.WRT.OhtsukiCongruence.BoxSum
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# Quadratic exponential sums of a form

The exponential sum of a nondegenerate quadratic form over the residues modulo an odd prime does not
vanish, and it gets the Legendre symbol of `f` to the rank when the form is scaled by `f`.

## Main results

* `FurtherNotions.LensSeries.sum_character_mul_quadraticForm`
-/

noncomputable section

open Finset OhtsukiGauss

namespace FurtherNotions.LensSeries

/-- Scaled by `f`, the exponential sum of a nondegenerate quadratic form over the residues gets the
Legendre symbol of `f` to the rank; it does not vanish. -/
theorem sum_character_mul_quadraticForm {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2) [Invertible (2 : ZMod p)] {I : Type*} [Fintype I]
    [DecidableEq I] (Q : QuadraticForm (ZMod p) (I → ZMod p))
    (hQ : (QuadraticMap.associated (R := ZMod p) Q).SeparatingLeft) {f : ZMod p} (hf : f ≠ 0) :
    ∑ b, character hζ (f * Q b) = legendre p f ^ Fintype.card I * ∑ b, character hζ (Q b) ∧
      ∑ b, character hζ (Q b) ≠ 0 := by
  obtain ⟨w, ⟨e⟩⟩ := QuadraticForm.equivalent_weightedSumSquares_units_of_nondegenerate' Q hQ
  have key : ∀ f : ZMod p, ∑ b, character hζ (f * Q b) =
      ∏ i, ∑ x, character hζ (f * w i * x ^ 2) := fun f => by
    rw [prod_univ_sum, Fintype.piFinset_univ, ← e.toLinearEquiv.toEquiv.sum_comp]
    refine sum_congr rfl fun b _ => ?_
    have hb : Q b = ∑ i, (w i : ZMod p) * (e b i) ^ 2 := by
      rw [← e.map_app b, QuadraticMap.weightedSumSquares_apply]
      exact sum_congr rfl fun i _ => by rw [Units.smul_def, smul_eq_mul, sq]
    rw [hb, mul_sum, ← CyclotomicAdic.map_prod_eq_prod_of_addChar]
    exact prod_congr rfl fun i _ => congrArg (character hζ) (mul_assoc ..).symm
  have h1 := key 1
  simp only [one_mul] at h1
  have hne : ∀ i, ∑ x, character hζ ((w i : ZMod p) * x ^ 2) ≠ 0 := fun i =>
    sum_addChar_sq_ne_zero hζ hp2 (w i).ne_zero
  refine ⟨?_, h1 ▸ prod_ne_zero_iff.2 fun i _ => hne i⟩
  have hr : Fintype.card I = Fintype.card (Fin (Module.finrank (ZMod p) (I → ZMod p))) := by
    rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card]
  rw [key, h1, hr, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [sum_addChar_sq hζ hp2 (mul_ne_zero hf (w i).ne_zero), sum_addChar_sq hζ hp2 (w i).ne_zero,
    map_mul, mul_assoc]

end FurtherNotions.LensSeries

end
