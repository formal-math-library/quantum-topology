import Canon.Lemmas.Quantum.HallConductance.TorusModel

/-!
# The matrix of an annihilation operator

The fermionic Fock space of a finite ordered set of modes has an orthonormal basis indexed by the
sets of occupied modes. `Quantum.Fermion.annihilationMatrix` gives the entries of a matrix over this
basis, and `Quantum.Fermion.annihilation` is the annihilation operator. The first is the matrix of
the second.

## Main results

* `Published.Links.AnnihilationMatrix.annihilationMatrix_eq`: the matrix is the one of the operator
  under the isomorphism of matrices with operators.
* `Published.Links.AnnihilationMatrix.annihilationMatrix_apply`: its entries are the inner products
  of the basis vectors with the images of the basis vectors.
-/

namespace Published.Links.AnnihilationMatrix

variable {M : Type*} [Fintype M] [LinearOrder M]

/-- The matrix `Quantum.Fermion.annihilationMatrix` of a mode corresponds to the annihilation
operator `Quantum.Fermion.annihilation` under the isomorphism of matrices with operators on the Fock
space. -/
theorem annihilationMatrix_eq (i : M) :
    Quantum.Fermion.annihilationMatrix i =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Quantum.Fermion.annihilation i) :=
  ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm_apply_apply _).symm

/-- The entries of `Quantum.Fermion.annihilationMatrix` are the matrix coefficients of the
annihilation operator `Quantum.Fermion.annihilation` in the basis of the sets of occupied modes. -/
theorem annihilationMatrix_apply (i : M) (T S : Finset M) :
    Quantum.Fermion.annihilationMatrix i T S =
      inner ℂ (EuclideanSpace.single T 1)
        (Quantum.Fermion.annihilation i (EuclideanSpace.single S 1)) := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul,
    ← (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply (Quantum.Fermion.annihilation i),
    ← annihilationMatrix_eq]
  simp [Matrix.ofLp_toEuclideanCLM]

end Published.Links.AnnihilationMatrix
