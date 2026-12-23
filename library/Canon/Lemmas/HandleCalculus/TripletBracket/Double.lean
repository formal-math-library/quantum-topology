/-
Convolution products of evaluations in the dual of a Hopf algebra.
-/
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Colour
import Canon.Lemmas.HandleCalculus.TripletBracket.Cotraces
import Canon.Lemmas.Hopf.Antipode

/-!
# Products of evaluations

In the bead reading of the bracket every `κ`-curve contributes a form on `K` at the ordered
product of the elements that it carries.

## Main results

* `HandleCalculus.prod_eval_apply`: a product of evaluations at a form is its value at a product.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct Module

noncomputable section

namespace HandleCalculus

universe u

variable {k K : Type u} [Field k] [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]

/-- A convolution product of evaluations at elements takes a form to its value at the ordered
product of the elements. -/
theorem prod_eval_apply {X : Type*} (h : X → K) (L : List X) (p : Hopf.Dual k K) :
    (L.map fun x => toConv (Hopf.Dual.eval k K (h x))).prod p = p (L.map h).prod := by
  induction L generalizing p with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    simp [LinearMap.convOne_def]
    rfl
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons, LinearMap.convMul_apply]
    have h1 : (L.map fun x => toConv (Hopf.Dual.eval k K (h x))).prod.ofConv =
        Hopf.Dual.eval k K (L.map h).prod := LinearMap.ext fun q => ih q
    rw [h1]
    exact Hopf.mul'_map_dual_comul (k := k) (K := K) p LinearMap.id LinearMap.id (h x) _

end HandleCalculus

end
