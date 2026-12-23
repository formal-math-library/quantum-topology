import Canon.Lemmas.Links.Proofs.CompactQuantumGroup.CoefficientAlgebra
import Canon.Published.CompactQuantumGroup.CounitAntipode

/-!
# The counit of the coefficient algebra, defined twice

The counit of the coefficient algebra of a compact quantum group has the value `δ_ij` on the
coefficient `v_ij` of every finite-dimensional unitary corepresentation `v`. It is the algebra
homomorphism `QuantumHaar.coeffCounit` and the linear map `Published.CompactQuantumGroup.counit`.

## Main results

* `Published.Links.CoefficientCounit.coeffCounit_eq`: the two counits agree.
-/

noncomputable section

open CStarAlgebra QuantumHaar CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup
open Published.CompactQuantumGroup Published.Links.CoefficientAlgebra

universe u

namespace Published.Links.CoefficientCounit

variable {A : Type u} [CStarAlgebra A] [Nontrivial A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
  {h : StrongDual ℂ A} (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
  (hd : Dense (goodSpan Δ : Set A)) (hΔ : IsCompactQuantumGroup Δ)

/-- **The counits agree**: `QuantumHaar.coeffCounit` has the same values as
`Published.CompactQuantumGroup.counit`, under the isomorphism of the coefficient algebras that
leaves every element of `A` as it is. -/
theorem coeffCounit_eq (a : coeffAlgebra hh hl hd) :
    coeffCounit hh hl hd a = counit hΔ (equiv hh hl hd hΔ a) := by
  refine LinearMap.congr_fun ((coeffBasis hh hl hd).ext (f₁ := coeffCounitLin hh hl hd)
    (f₂ := counit hΔ ∘ₗ (equiv hh hl hd hΔ).toAlgEquiv.toLinearMap) fun p => ?_) a
  rw [coeffCounitLin, Module.Basis.constr_basis, coeffBasis_apply]
  exact (counit_coefficient hΔ (isUnitaryCorepMatrix_mat p.1.out) p.2.1 p.2.2).symm

end Published.Links.CoefficientCounit
