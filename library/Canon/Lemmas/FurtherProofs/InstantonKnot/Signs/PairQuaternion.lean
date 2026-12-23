/-
The product with a one-form on pairs is a multiplication of quaternions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FieldMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairProduct

/-!
# The product with a one-form as a multiplication

## Main results

* `FurtherProofs.InstantonKnot.coe_pairProduct`: the product with a one-form on pairs is the left
  multiplication by a quaternion.
-/

open scoped ContDiff Quaternion
open Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The product with a one-form on pairs is the left multiplication by a quaternion. -/
theorem coe_pairProduct (w : PiLp 2 fun _ : Fin 3 => ℝ)
    (p : pairsIn imaginary (valuesIn 3 imaginary)) : (pairProduct w p).1 = fieldMap w p.1 := by
  obtain ⟨a, rfl⟩ := imaginaryPair.surjective p
  have h (i : Fin 4) : toForm (imaginaryProduct (fieldForm w) a) i =
      ∑ k, productMatrix (fieldForm w) i k • toForm a k :=
    congrArg (fun b : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => b i) (toForm_imaginaryProduct _ _)
  have h0 : fieldForm w 0 = 0 := rfl
  have h1 : fieldForm w 1 = w 0 := rfl
  have h2 : fieldForm w 2 = w 1 := rfl
  have h3 : fieldForm w 3 = w 2 := rfl
  have e : pairProduct w (imaginaryPair a) = imaginaryPair (imaginaryProduct (fieldForm w) a) :=
    congrArg (fun a => imaginaryPair (imaginaryProduct (fieldForm w) a))
      (imaginaryPair.symm_apply_apply a)
  rw [e]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · change toForm (imaginaryProduct (fieldForm w) a) 0 = -∑ j, w j • toForm a j.succ
    rw [h]
    simp [productMatrix, symbolMatrix, Fin.sum_univ_succ, h0, h1, h2, h3]
    abel
  · change toForm (imaginaryProduct (fieldForm w) a) i.succ = w i • toForm a 0 +
      (w (i + 1) • toForm a (i + 2).succ - w (i + 2) • toForm a (i + 1).succ)
    rw [h]
    fin_cases i <;> simp [productMatrix, symbolMatrix, Fin.sum_univ_four, h0, h1, h2, h3] <;> abel

end FurtherProofs.InstantonKnot
