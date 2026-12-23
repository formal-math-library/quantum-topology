/-
The matrix units of the Hecke algebra acting on the word comodules of `O_q(SL_n)`.
-/
import Canon.Lemmas.Hecke.Seminormal.MatUnitTower
import Canon.Lemmas.Hecke.TensorShapes
import Canon.Lemmas.KazhdanWenzl.WordComodule

/-!
# The blocks of the word comodules

Let `q` be a unit of a field `k` with `q ^ 2` admissible. The Hecke algebra with parameter `q ^ 2`
on `m` strands acts on the comodule `W_m` of the words of length `m` in `n` letters over
`O_q(SL_n)` (`QuantumGroup.OqSL.heckeEnd`), and it has the matrix units
`HeckeAlgebraB.ContentRep.matUnit` labelled by the pairs of standard tableaux of the same shape.
This file records how the matrix units act on `W_m`.

* `QuantumGroup.OqSL.heckeEnd_eq_zero_iff`: an element of the Hecke algebra acts by zero on `W_m`
  if and only if its seminormal matrix vanishes on the tableaux with at most `n` rows.
* `QuantumGroup.OqSL.heckeEnd_matUnit_eq_zero_iff`: a matrix unit acts by zero exactly when its
  shape has more than `n` rows.
* `QuantumGroup.OqSL.heckeEnd_matUnit_mul`: the multiplication table of the matrix units on
  `W_m`.
-/

universe u

open CategoryTheory MonoidalCategory HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ) (ht : Admissible (q ^ 2)) {m : ℕ}

/-- **The kernel of the action on the word comodule.** An element of the Hecke algebra with
parameter `q ^ 2` acts by zero on the comodule of the words of length `m` in `n` letters if and
only if its seminormal matrix vanishes on the standard tableaux with at most `n` rows. -/
theorem heckeEnd_eq_zero_iff (x : HeckeAlgebraB k (((q ^ 2 : kˣ) : k) - 1) ((q ^ 2 : kˣ) : k) m) :
    heckeEnd q n m x = 0 ↔
      ∀ U V : Std m, U.shape.colLen 0 ≤ n → seminormalRep ht m x U V = 0 := by
  rw [← rep_eq_zero_iff (n := n) ht (q : k) (sq (q : k)).symm x]
  exact FDComod.hom_ext_iff

/-- A matrix unit of the Hecke algebra acts by zero on the comodule of the words in `n` letters
exactly when its shape has more than `n` rows. -/
theorem heckeEnd_matUnit_eq_zero_iff {U V : Std m} (h : U.shape = V.shape) :
    heckeEnd q n m (matUnit ht U V) = 0 ↔ n < U.shape.colLen 0 := by
  rw [heckeEnd_eq_zero_iff q n ht, seminormalRep_matUnit ht h]
  constructor
  · intro hx
    by_contra hn
    have h1 := hx U V (not_lt.1 hn)
    rw [Matrix.single_apply_same] at h1
    exact one_ne_zero h1
  · intro hn A B hA
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact absurd hA (not_le.2 hn)

/-- The multiplication table of the matrix units on the word comodule. -/
theorem heckeEnd_matUnit_mul {U V V' W : Std m} (h₁ : U.shape = V.shape)
    (h₂ : V'.shape = W.shape) :
    heckeEnd q n m (matUnit ht U V) * heckeEnd q n m (matUnit ht V' W) =
      if V = V' then heckeEnd q n m (matUnit ht U W) else 0 := by
  rw [← map_mul, matUnit_mul_matUnit ht h₁ h₂]
  split_ifs
  · rfl
  · exact map_zero _

end OqSL

end QuantumGroup
