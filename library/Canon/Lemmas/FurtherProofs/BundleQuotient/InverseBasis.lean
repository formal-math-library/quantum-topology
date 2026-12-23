/-
Bases of a self-paired representation.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramFrame
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.FurtherProofs.BundleQuotient.Setting

/-!
# The inverse matrix of a self-paired representation

In the basis given by the pairing the matrix of coefficients of a self-paired representation is the
transposed inverse of the given one.

## Main results

* `BundleQuotient.BlockRepresentation.exists_basis_ofMatrix`
-/

noncomputable section

universe u

open TensorProduct

namespace BundleQuotient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (D : BlockRepresentation k H)

/-- The representation has a basis in which the given matrix is the transposed inverse one. -/
theorem BlockRepresentation.exists_basis_ofMatrix (hdet : (Matrix.of D.c).det = 1) :
    ∃ b : Module.Basis (Fin D.n) k (FDComod.ofMatrix D.c D.isComatrix),
      (∀ i l, D.c i l = HopfAlgebra.antipode k
        (FDComod.coeff (FDComod.ofMatrix D.c D.isComatrix) b l i)) ∧
      (Matrix.of (FDComod.coeff (FDComod.ofMatrix D.c D.isComatrix) b)).det = 1 := by
  let b : Module.Basis (Fin D.n) k (FDComod.ofMatrix D.c D.isComatrix) :=
    (Pi.basisFun k (Fin D.n)).reindex D.σ
  have h : ∀ i l, FDComod.coeff (FDComod.ofMatrix D.c D.isComatrix) b i l =
      D.c (D.σ.symm i) (D.σ.symm l) := fun i l => by
    have hb : ∀ j, b j = Pi.single (D.σ.symm j) (1 : k) := fun j => by
      rw [Module.Basis.reindex_apply, Pi.basisFun_apply]
    have h1 : (FDComod.ofMatrix D.c D.isComatrix).coact (b l) =
        ∑ j, b j ⊗ₜ[k] D.c (D.σ.symm j) (D.σ.symm l) := by
      rw [hb, FDComod.ofMatrix_coact_single, ← D.σ.symm.sum_comp]
      exact Finset.sum_congr rfl fun j _ => by rw [hb]
    rw [FDComod.coeff, h1, map_sum]
    exact (Finset.sum_congr rfl fun j _ => FDComod.coordTensor_basis_tmul b i j _).trans (by simp)
  refine ⟨b, fun i l => ?_, ?_⟩
  · rw [h, D.isSelfPairing.antipode_eq D.isComatrix, D.σ.apply_symm_apply, D.σ.apply_symm_apply]
  · rw [show Matrix.of (FDComod.coeff (FDComod.ofMatrix D.c D.isComatrix) b) =
      (Matrix.of D.c).submatrix D.σ.symm D.σ.symm from Matrix.ext h,
      Matrix.det_submatrix_equiv_self, hdet]

end BundleQuotient
