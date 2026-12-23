/-
The value of a family of curves as a multilinear form in the forms at its crossings.
-/
import Canon.Lemmas.Kuperberg.CircleProduct
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Families of curves as multilinear forms

When every crossing lies exactly once on a family of curves, the value of the family depends
linearly on the form at each crossing.

## Main definitions and results

* `HandleCalculus.curvesForm`: the value of a family of curves as a multilinear form.
-/

open Coalgebra WithConv Function

noncomputable section

namespace HandleCalculus

variable {k : Type*} [Field k] {A : Type*} [AddCommGroup A] [Module k A] [Coalgebra k A]
  {g : ℕ} {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- A crossing of a family of lists without repetitions that contains every crossing occurs
once. -/
theorem count_curves (L : Fin g → List X)
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) (x : X) :
    (((List.ofFn L).map fun c => ((), c)).map Prod.snd).flatten.count x = 1 := by
  simpa [Function.comp_def] using List.count_eq_one_of_mem hL.1 (hL.2 x)

/-- The value at `Λ` of a family of curves, as a multilinear form in the forms at the
crossings: on each curve the convolution product of its forms is evaluated at `Λ`. -/
def curvesForm (L : Fin g → List X)
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) (Λ : A) :
    MultilinearMap k (fun _ : X => Module.Dual k A) k :=
  Kuperberg.circleForm (A := WithConv (A →ₗ[k] k)) (fun (_ : Unit) f => f Λ)
    (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) ((List.ofFn L).map fun c => ((), c))
    (count_curves L hL) fun _ => (WithConv.linearEquiv k (A →ₗ[k] k)).symm.toLinearMap

omit [Fintype X] in
/-- The value of `curvesForm`. -/
theorem curvesForm_apply (L : Fin g → List X)
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) (Λ : A)
    (h : X → Module.Dual k A) :
    curvesForm L hL Λ h = ∏ i, ((L i).map fun x => toConv (h x)).prod Λ := by
  rw [curvesForm, Kuperberg.circleForm_apply, List.map_map, List.map_ofFn, List.prod_ofFn]
  rfl

end HandleCalculus

end
