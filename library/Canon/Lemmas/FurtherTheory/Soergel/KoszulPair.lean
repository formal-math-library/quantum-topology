import Canon.Lemmas.Soergel.KoszulWedge

/-!
# Koszul cochains of one variable out of two

For a complex over two strands the Koszul cochains of the second variable are pairs of elements, and
the Koszul differential takes the first to the difference of the two actions of the variable on it.

## Main results

* `FurtherTheory.eq_koszulPair`, `FurtherTheory.koszulOn_koszulPair`.
-/

noncomputable section

open Soergel BimoduleComplex

namespace FurtherTheory

variable {k : Type} [CommRing k]

/-- The cochains of the second of two variables with given values on the empty set and on the
variable. -/
def koszulPair {M : BimoduleComplex k 2} (a b : M.carrier) :
    M.KoszulCochains (Finset.univ.erase 0) :=
  fun I => if I.1 = ∅ then a else b

/-- Every cochain is given by its two values. -/
theorem eq_koszulPair {M : BimoduleComplex k 2} (φ : M.KoszulCochains (Finset.univ.erase 0)) :
    φ = koszulPair (φ ⟨∅, Finset.empty_subset _⟩) (φ ⟨{1}, by decide⟩) := by
  funext I
  obtain ⟨I, hI⟩ := I
  have h : I = ∅ ∨ I = {1} := by
    revert I
    decide
  obtain rfl | rfl := h
  · exact (if_pos rfl).symm
  · exact (if_neg (Finset.singleton_ne_empty _)).symm

/-- The Koszul differential of a pair. -/
theorem koszulOn_koszulPair {M : BimoduleComplex k 2} (a b : M.carrier) :
    M.koszulOn (Finset.univ.erase 0) (koszulPair a b) = koszulPair 0 (M.theta 1 a) := by
  have h1 : (Finset.univ.erase 0 : Finset (Fin 2)) = {1} := by decide
  have h2 : M.koszulOn (Finset.univ.erase 0) =
      M.componentwise _ (M.theta 1) * M.exteriorMul _ 1 := by
    rw [koszulOn]
    exact (Finset.sum_congr h1 fun _ _ => rfl).trans (Finset.sum_singleton _ _)
  rw [eq_koszulPair (M.koszulOn _ _), h2]
  congr 1
  · rw [Module.End.mul_apply, componentwise_apply, exteriorMul_apply, if_neg (by simp), map_zero]
  · rw [Module.End.mul_apply, componentwise_apply, exteriorMul_apply, if_pos (by simp)]
    have hs : koszulSign ({1} : Finset (Fin 2)) 1 = 1 := by
      simp [koszulSign, Finset.filter_singleton]
    rw [hs, one_smul]
    congr 1

end FurtherTheory
