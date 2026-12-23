import Canon.Lemmas.Links.CompactQuantumGroup.Equivalence
import Canon.Lemmas.Links.CompactQuantumGroup.MatrixCoefficients
import Canon.Published.CompactQuantumGroup.RepresentativeSystem

/-!
# Coefficients of representatives of the irreducible corepresentations

The irreducible corepresentations of a compact quantum group have representatives. Their entries are
linearly independent and span the matrix coefficients.
-/

noncomputable section

open Matrix FreeOrth CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup
  Published.QuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {ι : Type*} {d : ι → ℕ}
  {u : ∀ x, Matrix (Fin (d x)) (Fin (d x)) A}

/-- The irreducible corepresentations have representatives. -/
theorem exists_isRepresentativeSystem (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) :
    ∃ (ι : Type u) (d : ι → ℕ) (u : ∀ x, Matrix (Fin (d x)) (Fin (d x)) A),
      IsRepresentativeSystem Δ u := by
  let s : Setoid (Σ m, {v : Matrix (Fin m) (Fin m) A //
      IsUnitaryCorepMatrix Δ v ∧ IsIrreducibleMatrix v}) :=
    ⟨fun v w => IsUnitarilyEquivalent v.2.1 w.2.1, fun v => .refl v.2.1, .symm, .trans⟩
  exact ⟨Quotient s, fun x => x.out.1, fun x => x.out.2.1,
    ⟨fun x => x.out.2.2.1, fun x => x.out.2.2.2, fun x y hne h => hne (Quotient.out_equiv_out.1 h)⟩,
    fun hv hi => ⟨⟦⟨_, _, hv, hi⟩⟧, (Quotient.mk_out (s := s) ⟨_, _, hv, hi⟩).symm⟩⟩

/-- The entries of inequivalent irreducible corepresentations are linearly independent. -/
theorem linearIndependent_entries (hΔ : IsCompactQuantumGroup Δ)
    (hu : IsInequivalentIrreducible Δ u) :
    LinearIndependent ℂ fun p : Σ x, Fin (d x) × Fin (d x) => u p.1 p.2.1 p.2.2 := by
  refine linearIndependent_iff'.2 fun s g hg ⟨x, i, j⟩ hp => ?_
  obtain ⟨ℓ, h₁, h₂⟩ :=
    exists_dual hΔ (hu.isUnitaryCorepMatrix x) (hu.isIrreducibleMatrix x) i j
  have h := congrArg ℓ hg
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem _ hp, map_smul, h₁, if_pos ⟨rfl, rfl⟩,
    smul_eq_mul, mul_one] at h
  · exact h
  · rintro ⟨y, k, l⟩ - hne
    rw [map_smul]
    rcases eq_or_ne y x with rfl | hy
    · rw [h₁, if_neg (by rintro ⟨rfl, rfl⟩; exact hne rfl), smul_zero]
    · rw [h₂ _ _ (hu.isUnitaryCorepMatrix y).comul_apply fun T hT => of_not_not fun h₀ =>
        hu.not_isUnitarilyEquivalent hy (isUnitarilyEquivalent_of_ne_zero
          (hu.isUnitaryCorepMatrix y).mem_unitary (hu.isUnitaryCorepMatrix x).mem_unitary
          (hu.isIrreducibleMatrix y) (hu.isIrreducibleMatrix x) hT h₀), smul_zero]

/-- The entries of representatives of the irreducible corepresentations span the matrix
coefficients. -/
theorem matrixCoefficients_eq_span (hu : IsRepresentativeSystem Δ u) : matrixCoefficients Δ =
    Submodule.span ℂ (Set.range fun p : Σ x, Fin (d x) × Fin (d x) => u p.1 p.2.1 p.2.2) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨m, v, hv, hi, i, j, rfl⟩
    obtain ⟨x, T, h₁, -, h⟩ := hu.exists_isUnitarilyEquivalent hv hi
    have hv' : v = scalarMat A Tᴴ * u x * scalarMat A T := by
      rw [Matrix.mul_assoc, show u x * scalarMat A T = scalarMat A T * v from h.symm,
        ← Matrix.mul_assoc, ← scalarMat_mul, h₁, scalarMat_one, Matrix.one_mul]
    have hx : ∀ k l, u x k l ∈ Submodule.span ℂ (Set.range fun p : Σ x, Fin (d x) × Fin (d x) =>
      u p.1 p.2.1 p.2.2) := fun k l => Submodule.subset_span ⟨⟨x, k, l⟩, rfl⟩
    exact hv' ▸ QuantumHaar.scalarMat_mul_mul_mem hx Tᴴ T i j
  · rintro _ ⟨⟨x, i, j⟩, rfl⟩
    exact apply_mem_matrixCoefficients (hu.isUnitaryCorepMatrix x) i j

end Published.CompactQuantumGroup

end
