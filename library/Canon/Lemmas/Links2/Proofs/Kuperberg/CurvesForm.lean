/-
The multilinear form of a family of curves in the proofs and iterated comultiplications.
-/
import Canon.Agreement.Hopf.Integral
import Canon.Lemmas.HandleCalculus.TripletBracket.Contraction
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-!
# The multilinear form of a family of curves

The proofs on handle calculus attach to a family of curves with crossings and an element of a
coalgebra a multilinear form in the linear forms at the crossings.  Each curve gives the iterated
comultiplication of the element, with one leg for every crossing on it in their order, and the form
at the crossing is applied to the leg.  So the form is expressed by the official notion
`RefAgreement.iterComul`.

## Main statement

* `Published2.Links.Kuperberg.curvesForm_eq`
-/

open Coalgebra WithConv PiTensorProduct
open scoped TensorProduct

namespace Published2.Links.Kuperberg

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]

omit [Coalgebra k A] in
/-- Linear forms on the legs of a tensor with one leg appended. -/
theorem dualDistrib_mulEquiv {n : ℕ} (f : Fin (n + 1) → Module.Dual k A) (x : ⨂[k]^n A) (b : A) :
    dualDistrib (⨂ₜ[k] i, f i) (TensorPower.mulEquiv (x ⊗ₜ[k]
      (subsingletonEquiv (R := k) (s := fun _ : Fin 1 => A) 0).symm b)) =
        dualDistrib (⨂ₜ[k] i : Fin n, f i.castSucc) x * f (Fin.last n) b := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    simp only [← TensorProduct.smul_tmul', map_smul, smul_mul_assoc]
    congr 1
    rw [subsingletonEquiv_symm_apply', ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
    simp only [dualDistrib_apply, Fin.prod_univ_castSucc, Fin.append_right_eq_snoc,
      Fin.snoc_castSucc, Fin.snoc_last]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, add_mul]

/-- Linear forms on the legs of an iterated comultiplication give their convolution product. -/
theorem dualDistrib_iterComul (n : ℕ) (f : Fin n → Module.Dual k A) (a : A) :
    dualDistrib (⨂ₜ[k] i, f i) (RefAgreement.iterComul k A n a) =
      (List.ofFn fun i => toConv (f i)).prod a := by
  induction n generalizing a with
  | zero => simp [RefAgreement.iterComul, LinearMap.convOne_apply]
  | succ n ih =>
    simp only [List.ofFn_succ', List.prod_concat, RefAgreement.iterComul, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    rw [(ℛ k a).convMul_apply, ← (ℛ k a).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearEquiv.coe_coe, dualDistrib_mulEquiv, ih]

/-- **The form of a family of curves** applies to each curve the linear forms at its crossings, in
their order, to the legs of the iterated comultiplication of the given element. -/
theorem curvesForm_eq {g : ℕ} {X : Type*} [Fintype X] [DecidableEq X] (L : Fin g → List X)
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) (Λ : A)
    (f : X → Module.Dual k A) :
    HandleCalculus.curvesForm L hL Λ f =
      ∏ j, dualDistrib (⨂ₜ[k] i, f ((L j).get i)) (RefAgreement.iterComul k A (L j).length Λ) := by
  rw [HandleCalculus.curvesForm_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [dualDistrib_iterComul]
  exact congrArg (fun l : List (WithConv (A →ₗ[k] k)) => l.prod Λ)
    (List.ofFn_getElem_eq_map (L j) fun x => toConv (f x)).symm

end Published2.Links.Kuperberg
