/-
The chord-free equivalence of a structure with a renamed copy.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Gauge
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.BothDirections

/-!
# The identity as a morphism to a renamed copy

The renaming of the generators is a morphism from a structure to its copy, and the chord-free
part of this morphism is an equivalence onto the generators numbered by a bijection.

## Main results

* `FloerTheory.BorderedUniqueness.exists_cycle_of_equiv`: the morphism.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness

open BorderedFloer BorderedFloer.CurveClassification BorderedFloer.CurveUniqueness Matrix
  TorusAlgebra

variable {G G' Y : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] [Fintype Y]
  [DecidableEq Y] {N : TypeD G} {X : TypeD G'} (φ : G ≃ G') (hφi : ∀ x, X.idem (φ x) = N.idem x)
  (hφδ : ∀ x y, X.δ (φ x) (φ y) = N.δ x y) (σ : Y ≃ G')

include hφi hφδ in
/-- **The identity cycle.** -/
theorem exists_cycle_of_equiv :
    ∃ c : Matrix G G' TorusAlgebra, N.IsCompatible X c ∧ N.δ * c = c * X.δ ∧
      IsMatrixEquivalence N.idem (unitMatrix N.idem N.δ) (fun y => X.idem (σ y))
        ((unitMatrix X.idem X.δ).submatrix σ σ) (unitMatrixOn σ c N.idem) := by
  have hidem : ∀ y, X.idem y = N.idem (φ.symm y) := fun y => by rw [← hφi, φ.apply_symm_apply]
  have hδ : X.δ = N.δ.submatrix φ.symm φ.symm := by
    refine Matrix.ext fun x y => ?_
    rw [submatrix_apply, ← hφδ, φ.apply_symm_apply, φ.apply_symm_apply]
  have hunit : (unitMatrix X.idem X.δ).submatrix σ σ =
      (unitMatrix N.idem N.δ).submatrix (σ.trans φ.symm) (σ.trans φ.symm) := by
    ext x y
    simp only [submatrix_apply, unitMatrix, Equiv.trans_apply, hidem, hδ]
    congr
  refine ⟨N.idMatrix.submatrix id φ.symm, fun x y => ?_, ?_, ?_⟩
  · rw [hidem, submatrix_apply, id_eq, TypeD.idMatrix, Matrix.diagonal_apply]
    by_cases hxy : x = φ.symm y
    · rw [if_pos hxy, ← hxy]
      generalize N.idem x = i
      revert i
      decide
    · rw [if_neg hxy, mul_zero, zero_mul]
  · calc N.δ * N.idMatrix.submatrix id φ.symm = (N.δ * N.idMatrix).submatrix id φ.symm :=
          (submatrix_mul N.δ N.idMatrix id id φ.symm Function.bijective_id).symm
      _ = (N.idMatrix * N.δ).submatrix id φ.symm := by
          rw [mul_idMatrix isCompatible_δ, idMatrix_mul isCompatible_δ]
      _ = _ := by
          rw [submatrix_mul N.idMatrix N.δ id φ.symm φ.symm φ.symm.bijective, hδ]
  · rw [hunit]
    exact isMatrixEquivalence_idMatrix (σ.trans φ.symm) (fun _ => rfl) fun y => hidem (σ y)

end FloerTheory.BorderedUniqueness

end
