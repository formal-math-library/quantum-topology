/-
The Hecke algebra of type A on the tensors of words.
-/
import Canon.Lemmas.Links.Hecke.TensorWord
import Canon.Published.Hecke.TensorSpace

/-!
# The Hecke algebra of type A on the tensors of words

A generator of the Hecke algebra acts on the tensor `e_{w 0} ⊗ ⋯ ⊗ e_{w (n - 1)}` of a word `w` by
the exchange of two neighbouring letters, up to terms that depend on their order.

## Main statements

* `Published.Hecke.tensorRep_T_word`: the value of a generator.
-/

namespace Published.Hecke

open TensorProduct

variable {R : Type*} [CommRing R] (q : Rˣ) {N n : ℕ}

/-- The value of the generator `T i` on the tensor of a word. -/
theorem tensorRep_T_word (w : Fin n → Fin N) (i : Fin (n - 1)) :
    tensorRep q N n (HeckeAlgebraB.T _ _ i) (word R w) =
      if w ⟨i, by omega⟩ = w ⟨i + 1, by omega⟩ then (q : R) • word R w
      else word R (exchanged w i) +
        if w ⟨i + 1, by omega⟩ < w ⟨i, by omega⟩ then ((q : R) - (q⁻¹ : Rˣ)) • word R w else 0 := by
  have h0 : Function.update (Function.update w ⟨i, by omega⟩ (w ⟨i, by omega⟩)) ⟨i + 1, by omega⟩
      (w ⟨i + 1, by omega⟩) = w := by simp
  rw [tensorRep, HeckeAlgebraB.lift_T, word, TensorPower.adjacentOperator_tprod i
    (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩) (by simp) rfl rfl, jimboRMatrix_tmul]
  split_ifs with h1 h2
  · rw [map_smul, insertTwo_word, h0]
    rfl
  · rw [map_add, map_smul, insertTwo_word, insertTwo_word, h0, update_exchanged]
    rfl
  · rw [add_zero, add_zero, insertTwo_word, update_exchanged]

end Published.Hecke
