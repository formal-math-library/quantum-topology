/-
Words as tensors of basis vectors.
-/
import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis

/-!
# Words as tensors of basis vectors

Let `V` be the free module on a finite set `ι` of letters.  A word `w` of length `n` in these
letters gives the tensor `e_{w 0} ⊗ ⋯ ⊗ e_{w (n - 1)}` in the tensor power `V^{⊗n}`, and these
tensors are a basis.  This file computes with them when an operator acts on two neighbouring
factors.

## Main definitions

* `Published.Hecke.word`: the tensor of a word.
* `Published.Hecke.wordBasis`: the basis of the tensor power.
* `Published.Hecke.exchanged`: the word with two neighbouring letters exchanged.
-/

namespace Published.Hecke

open TensorProduct

variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ}

/-- The word with the letters at the places `i` and `i + 1` exchanged. -/
def exchanged (w : Fin n → ι) (i : Fin (n - 1)) : Fin n → ι :=
  w ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩

/-- Writing the letters at two neighbouring places in the other order exchanges them. -/
theorem update_exchanged (w : Fin n → ι) (i : Fin (n - 1)) :
    Function.update (Function.update w ⟨i, by omega⟩ (w ⟨i + 1, by omega⟩)) ⟨i + 1, by omega⟩
      (w ⟨i, by omega⟩) = exchanged w i := by
  funext m
  simp only [Function.update_apply, exchanged, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- Exchanging two equal letters changes nothing. -/
theorem exchanged_eq_self {w : Fin n → ι} {i : Fin (n - 1)}
    (h : w ⟨i, by omega⟩ = w ⟨i + 1, by omega⟩) : exchanged w i = w := by
  rw [← update_exchanged, ← h]
  funext m
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-- The exchange of the two letters of a word of length two. -/
theorem exchanged_two (i j : ι) : exchanged ![i, j] (0 : Fin 1) = ![j, i] := by
  funext m
  fin_cases m <;> rfl

variable [Fintype ι]

/-- The tensor `e_{w 0} ⊗ ⋯ ⊗ e_{w (n - 1)}` of the standard basis vectors of a word. -/
noncomputable def word (R : Type*) [CommRing R] (w : Fin n → ι) : ⨂[R]^n (ι → R) :=
  PiTensorProduct.tprod R fun k => Pi.basisFun R ι (w k)

/-- Two basis vectors put at two places of the tensor of a word. -/
theorem insertTwo_word [DecidableEq ι] (w : Fin n → ι) {i j : Fin n} (h : i ≠ j) (k l : ι) :
    TensorPower.insertTwo h (fun k => Pi.basisFun R ι (w k))
      (Pi.basisFun R ι k ⊗ₜ[R] Pi.basisFun R ι l) =
      word R (Function.update (Function.update w i k) j l) := by
  rw [TensorPower.insertTwo_tmul]
  refine congrArg _ (funext fun m => ?_)
  simp only [Function.update_apply]
  split_ifs <;> rfl

/-- The tensors of the words are a basis of the tensor power. -/
noncomputable def wordBasis (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] (n : ℕ) :
    Module.Basis (Fin n → ι) R (⨂[R]^n (ι → R)) :=
  Basis.piTensorProduct fun _ => Pi.basisFun R ι

theorem wordBasis_apply (w : Fin n → ι) : wordBasis R ι n w = word R w :=
  Basis.piTensorProduct_apply _ _

end Published.Hecke
