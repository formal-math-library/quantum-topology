import Canon.Lemmas.Links.Proofs.CompactQuantumGroup.CoefficientAlgebra
import Canon.Published.CompactQuantumGroup.CoefficientBasis

/-!
# The basis of coefficients of a compact quantum group, defined twice

The coefficients of representatives of the irreducible unitary corepresentations of a compact
quantum group are a basis of its coefficient algebra.
`Published.CompactQuantumGroup.coefficientBasis` is this basis for every choice of representatives.
`QuantumHaar.coeffBasis` takes the element `Quotient.out` of each class.

## Main results

* `Published.Links.CoefficientBasis.isRepresentativeSystem_out`: the elements `Quotient.out` are a
  choice of representatives.
* `Published.Links.CoefficientBasis.map_coeffBasis`: for this choice the two bases agree.
-/

universe u

namespace Published.Links.CoefficientBasis

open CStarAlgebra QuantumHaar CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup
open Published.CompactQuantumGroup Published.QuantumGroup CoefficientAlgebra

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- The two notions of an irreducible matrix agree. -/
theorem isIrred_iff {m : ℕ} {v : Matrix (Fin m) (Fin m) A} : IsIrred v ↔ IsIrreducibleMatrix v :=
  ⟨fun h => ⟨Fin.pos_iff_nonempty.2 h.nonempty, fun T hT => h.eq_smul_one T hT⟩,
    fun h => ⟨⟨⟨0, h.1⟩⟩, fun T hT => h.2 T hT⟩⟩

/-- Two irreducible unitary corepresentations are in the same class exactly if they are unitarily
equivalent. -/
theorem equiv_iff (v w : Irr Δ) : v ≈ w ↔ IsUnitarilyEquivalent v.mat w.mat := by
  refine ⟨fun ⟨T, hT, h⟩ => isUnitarilyEquivalent_of_ne_zero v.mem_unitary w.mem_unitary
    (isIrred_iff.1 v.irred) (isIrred_iff.1 w.irred) hT h, fun ⟨T, h, _, hT⟩ => ⟨T, hT, ?_⟩⟩
  rintro rfl
  have := v.irred.nonempty
  exact one_ne_zero (h.symm.trans (Matrix.mul_zero _))

variable (Δ) in
/-- The chosen elements of the classes of irreducible unitary corepresentations are representatives
of the irreducible corepresentations. -/
theorem isRepresentativeSystem_out :
    IsRepresentativeSystem Δ fun q : Quotient (irrSetoid Δ) => q.out.mat where
  isUnitaryCorepMatrix q := isUnitaryCorepMatrix_mat q.out
  isIrreducibleMatrix q := isIrred_iff.1 q.out.irred
  not_isUnitarilyEquivalent _ _ hne h := hne (Quotient.out_equiv_out.1 ((equiv_iff _ _).2 h))
  exists_isUnitarilyEquivalent {m v} hv hi :=
    let w : Irr Δ := ⟨m, v, hv.comul_apply, hv.mem_unitary, isIrred_iff.2 hi⟩
    ⟨⟦w⟧, (equiv_iff w _).1 (Setoid.symm (Quotient.mk_out w))⟩

variable {h : StrongDual ℂ A} (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
  (hd : Dense (goodSpan Δ : Set A)) (hΔ : IsCompactQuantumGroup Δ)

/-- **The two bases of coefficients agree**: the isomorphism of the two coefficient algebras carries
`QuantumHaar.coeffBasis` to `Published.CompactQuantumGroup.coefficientBasis` for the chosen elements
of the classes of irreducible unitary corepresentations. -/
theorem map_coeffBasis :
    (coeffBasis hh hl hd).map (CoefficientAlgebra.equiv hh hl hd hΔ).toAlgEquiv.toLinearEquiv =
      coefficientBasis hΔ (isRepresentativeSystem_out Δ) :=
  Module.Basis.eq_of_apply_eq fun p => by
    rw [Module.Basis.map_apply, coeffBasis_apply, coefficientBasis, Module.Basis.mk_apply]
    rfl

end Published.Links.CoefficientBasis
