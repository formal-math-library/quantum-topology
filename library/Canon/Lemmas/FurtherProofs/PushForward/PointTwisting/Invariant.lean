/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Corner

/-!
# Matrices of a unitary representation on an invariant subspace

## Main results

* `KTheory.FiniteInvariant.sum_matrixRep_smul`: the columns are the images of the basis.
* `KTheory.FiniteInvariant.sum_conj_matrixRep_smul`: the rows are the images under the inverse.
-/

open InnerProductSpace

noncomputable section

namespace KTheory

/-- The conjugate of an operator of rank one by a unitary operator. -/
theorem unitary_mul_rankOne_mul_star {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : unitary (H →L[ℂ] H)) (x y : H) :
    (u : H →L[ℂ] H) * rankOne ℂ x y * star (u : H →L[ℂ] H) =
      rankOne ℂ ((u : H →L[ℂ] H) x) ((u : H →L[ℂ] H) y) := by
  ext v
  simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

namespace FiniteInvariant

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : G →* unitary (H →L[ℂ] H)} (V : FiniteInvariant ((unitary (H →L[ℂ] H)).subtype.comp π))

/-- The columns of the matrix are the images of the basis. -/
theorem sum_matrixRep_smul (g : G) (b : Fin V.dim) :
    ∑ k, V.matrixRep g k b • V.vec k = (π g : H →L[ℂ] H) (V.vec b) :=
  V.sum_inner_smul (V.2.2 g _ (V.vec_mem b))

/-- The rows of the matrix are, up to conjugation, the images under the inverse. -/
theorem sum_conj_matrixRep_smul (g : G) (a : Fin V.dim) :
    ∑ k, (starRingEnd ℂ) (V.matrixRep g a k) • V.vec k = star (π g : H →L[ℂ] H) (V.vec a) := by
  have hmem : star (π g : H →L[ℂ] H) (V.vec a) ∈ V.1 := by
    rw [← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv]
    exact V.2.2 g⁻¹ _ (V.vec_mem a)
  exact (Finset.sum_congr rfl fun k _ => congrArg (· • V.vec k) ((inner_conj_symm _ _).trans
    (ContinuousLinearMap.adjoint_inner_right _ _ _).symm)).trans (V.sum_inner_smul hmem)

end FiniteInvariant

end KTheory
