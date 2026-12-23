import Canon.Lemmas.Links.Proofs.CompactQuantumGroup.RegularCorepresentation
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.RegularBlocks
import Canon.Published.CompactQuantumGroup.RegularMatrix

/-!
# The matrix of the regular corepresentation on a finite-dimensional subspace

The coefficients of the regular corepresentation of a compact quantum group in an orthonormal basis
of a subspace form a matrix over the algebra. It is defined twice, from two definitions of the
coefficients, which agree.

## Main results

* `Published.Links.RegularMatrix.blockMatrix_eq`: the two matrices are equal.
-/

open CStarAlgebra StandardForms.CompactQuantumGroup

universe u

namespace Published.Links.RegularMatrix

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : StrongDual ℂ A} {Λ : A →L[ℂ] H}

/-- For the GNS map `Λ` of the Haar state, `StandardForms.CompactQuantumGroup.blockMatrix` is the
matrix `Published.CompactQuantumGroup.regularMatrix` of the regular corepresentation in an
orthonormal basis of a subspace. -/
theorem blockMatrix_eq (hΔ : IsCompactQuantumGroup Δ) (hG : IsRegularGNS Δ h Λ)
    {K : Submodule ℂ H} {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ K) :
    blockMatrix hG b = CompactQuantumGroup.regularMatrix hΔ
      ((RegularCorepresentation.isRegularGNS_iff hΔ).1 hG) b :=
  Matrix.ext fun i j =>
    congr($(RegularCorepresentation.regCoeff_eq hΔ hG) (b i) (b j))

end Published.Links.RegularMatrix
