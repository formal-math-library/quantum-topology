/-
Operators and fixed functions of words as operators on tensor powers and invariant forms.
-/
import Canon.Lemmas.BMW.SiteMatrix
import Canon.Lemmas.Hopf.FRT.ClassicalPresented
import Canon.Lemmas.Hopf.FRT.WordForms
import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Canon.Published3.Hopf.InvariantForm
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Functions of words

A function of the words in a basis of `V` is a linear map on the tensor powers of `V`, given by its
values at the basis.  The braidings on such functions are the official operators on two neighbouring
factors, composed with the linear map, and the functions fixed by the matrix of a corepresentation
are its invariant forms.

## Main results

* `Published3.Links.WordForms.siteOp_eq`
* `Published3.Links.WordForms.isFixedForm_iff`
-/

open scoped TensorProduct

open BMW

namespace Published3.Links.WordForms

variable {k : Type*} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The braiding at the positions `i`, `i + 1` of a word, with all its terms. -/
theorem siteOp_apply {M : Type*} [AddCommGroup M] [Module k M] (d : Datum k k ι) :
    ∀ (i : ℕ) (g : List ι → M) (w : List ι) (h : i + 1 < w.length),
      d.siteOp i g w = ∑ a, ∑ b, d.X a b w[i] w[i + 1] • g ((w.set i a).set (i + 1) b)
  | 0, g, u :: v :: w, _ => by simp
  | i + 1, g, u :: w, h => by
    simpa using siteOp_apply d i (fun z => g (u :: z)) w (by simpa using h)

/-- **The braidings on functions of words.**  If `f` is the linear map on the `n`-th tensor power
with the values `g`, then the function with the braiding applied at the positions `i`, `i + 1` has
the values of `f` composed with the official operator on the factors `i`, `i + 1`. -/
theorem siteOp_eq {M : Type*} [AddCommGroup M] [Module k M] (d : Datum k k ι) {n : ℕ}
    (i : Fin (n - 1)) (g : List ι → M) (f : (⨂[k]^n (ι → k)) →ₗ[k] M)
    (hf : ∀ w : Fin n → ι, f (PiTensorProduct.tprod k fun j => Pi.single (w j) 1) = g (List.ofFn w))
    (w : Fin n → ι) :
    d.siteOp i g (List.ofFn w) =
      f (TensorPower.adjacentOperator k (ι → k) n i
        (Matrix.toLin ((Pi.basisFun k ι).tensorProduct (Pi.basisFun k ι))
          ((Pi.basisFun k ι).tensorProduct (Pi.basisFun k ι)) d.matX)
        (PiTensorProduct.tprod k fun j => Pi.single (w j) 1)) := by
  have hi : (i : ℕ) + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  have hset : ∀ (v : Fin n → ι) (j : Fin n) (a : ι),
      List.ofFn (Function.update v j a) = (List.ofFn v).set j a := fun v j a =>
    List.ext_getElem (by simp) fun m h h' => by
      simp only [List.getElem_ofFn, List.getElem_set, Function.update_apply, Fin.ext_iff,
        eq_comm (a := m)]
  have hX : Matrix.toLin ((Pi.basisFun k ι).tensorProduct (Pi.basisFun k ι))
      ((Pi.basisFun k ι).tensorProduct (Pi.basisFun k ι)) d.matX
        (Pi.single (w ⟨i, by omega⟩) 1 ⊗ₜ[k] Pi.single (w ⟨i + 1, hi⟩) 1) =
      ∑ a, ∑ b, d.X a b (w ⟨i, by omega⟩) (w ⟨i + 1, hi⟩) •
        ((Pi.single a 1 : ι → k) ⊗ₜ[k] (Pi.single b 1 : ι → k)) := by
    have := Matrix.toLin_self ((Pi.basisFun k ι).tensorProduct (Pi.basisFun k ι))
      ((Pi.basisFun k ι).tensorProduct (Pi.basisFun k ι)) d.matX (w ⟨i, by omega⟩, w ⟨i + 1, hi⟩)
    simpa [Fintype.sum_prod_type, Module.Basis.tensorProduct_apply, Datum.matX] using this
  rw [siteOp_apply d i g _ (by simpa using hi), TensorPower.adjacentOperator_tprod i
    (a := ⟨i, by omega⟩) (b := ⟨i + 1, hi⟩) (by simp) rfl rfl, hX]
  simp only [map_sum, map_smul, TensorPower.insertTwo_tmul, List.getElem_ofFn]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← hset _ ⟨i, by omega⟩ a, ← hset _ ⟨i + 1, hi⟩ b, ← hf]
  congr 3
  funext j
  simp only [Function.update_apply]
  split_ifs <;> rfl

/-- **The functions fixed by a matrix** on the words of length `m` are its invariant forms, if the
matrix is a corepresentation of a bialgebra. -/
theorem isFixedForm_iff {H : Type*} [Ring H] [Bialgebra k H] {T : Matrix ι ι H}
    (hT : Published.Hopf.IsComatrix k T) (m : ℕ) (g : List ι → k) :
    Datum.IsFixedForm T m g ↔ IsInvariantForm T fun J : Fin m → ι => g (List.ofFn J) := by
  refine ⟨fun h => ⟨hT, fun J => (Datum.formValue_ofFn g J).symm.trans (h _ List.length_ofFn)⟩,
    fun h w hw => ?_⟩
  subst hw
  have := (Datum.formValue_ofFn g fun p => w[p]).trans (h.2 fun p => w[p])
  simpa using this

end Published3.Links.WordForms
