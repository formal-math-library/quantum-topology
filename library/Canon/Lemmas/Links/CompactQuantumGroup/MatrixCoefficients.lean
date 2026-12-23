import Canon.Lemmas.StandardForms.CompactQuantumGroup.Haar.Coassociative
import Canon.Lemmas.StandardForms.CompactQuantumGroup.Haar.Existence
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.Coassociativity
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.HopfAlgebra
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.RegularBlocks

/-!
# Matrix coefficients of a compact quantum group

The span of the entries of the irreducible unitary corepresentations of a compact quantum group
is a Hopf `*`-subalgebra and holds the entries of every finite-dimensional unitary
corepresentation. The entries of an irreducible one have dual functionals.
-/

noncomputable section

open CStarAlgebra CStarMinTensor QuantumHaar CompactMatrixQuantumGroup
open StandardForms.CompactQuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- The span of the irreducible coefficients, in the two descriptions of irreducible unitary
corepresentations. -/
theorem matrixCoefficients_eq_irredSpan : matrixCoefficients Δ = irredSpan Δ := by
  unfold matrixCoefficients irredSpan
  congr 1
  ext x
  constructor
  · rintro ⟨m, v, hv, hi, i, j, rfl⟩
    exact ⟨m, v, hv.comul_apply, hv.mem_unitary, ⟨⟨⟨0, hi.1⟩⟩, fun T hT => hi.2 T hT⟩, i, j, rfl⟩
  · rintro ⟨m, v, hv, hvu, hi, i, j, rfl⟩
    exact ⟨m, v, ⟨hvu, hv⟩, ⟨Fin.pos_iff_nonempty.2 hi.nonempty, fun T hT => hi.eq_smul_one T hT⟩,
      i, j, rfl⟩

/-- The entries of a finite-dimensional unitary corepresentation are combinations of entries of
irreducible ones. -/
theorem apply_mem_matrixCoefficients {m : ℕ} {v : Matrix (Fin m) (Fin m) A}
    (hv : IsUnitaryCorepMatrix Δ v) (i j : Fin m) : v i j ∈ matrixCoefficients Δ := by
  rw [matrixCoefficients_eq_irredSpan]
  exact mem_irredSpan hv.comul_apply hv.mem_unitary i j

/-- A compact quantum group has an invariant state, and the entries of the unitary corepresentations
whose rows are linearly independent for this state span a dense subspace. -/
theorem exists_invariantState (hΔ : IsCompactQuantumGroup Δ) : ∃ h : StrongDual ℂ A,
    IsState h.toLinearMap ∧ (∀ a, rightConv Δ h a = h a • 1) ∧ (∀ a, leftConv Δ h a = h a • 1) ∧
      Dense (Submodule.span ℂ {a | ∃ (m : ℕ) (r : Matrix (Fin m) (Fin m) A),
        IsComulMat Δ r ∧ r ∈ unitary (Matrix (Fin m) (Fin m) A) ∧
        (∀ ξ : Fin m → ℂ, (∀ j, h (star (∑ a, ξ a • r a j) * ∑ a, ξ a • r a j) = 0) → ξ = 0) ∧
        ∃ i j, r i j = a} : Set A) := by
  have := hΔ.nontrivial
  obtain ⟨Γ, hΓ, hco⟩ := hΔ.exists_comulTensorId
  have hassoc := fun φ ψ χ => conv_assoc_of_coassoc (Δ := Δ) (L := homCLM Γ) hΓ hco
    (φ := φ) (ψ := ψ) (χ := χ)
  have hL := dense_span_mul_comul_of_comul_mul (inl A A) hΔ.dense_left
  have hR := dense_span_mul_comul_of_comul_mul (inr A A) hΔ.dense_right
  obtain ⟨h, hh, hr, hl⟩ := exists_invariant_of_conv_assoc hassoc hL hR
  exact ⟨h, hh, hr, hl, dense_span_rows_nondegenerate_entries hh hl hΓ hco hL hR⟩

/-- The matrix coefficients of a compact quantum group form a dense Hopf `*`-subalgebra. -/
theorem exists_isHopfStarSubalgebra (hΔ : IsCompactQuantumGroup Δ) :
    ∃ S : StarSubalgebra ℂ A, (S : Set A) = matrixCoefficients Δ ∧ Dense (S : Set A) ∧
      IsHopfStarSubalgebra Δ S := by
  have := hΔ.nontrivial
  obtain ⟨h, hh, hr, hl, hd⟩ := exists_invariantState hΔ
  rw [matrixCoefficients_eq_irredSpan]
  exact exists_hopfStarSubalgebra_of_dense hh hr hl hd

/-- The entries of an irreducible unitary corepresentation have dual functionals, which vanish on
the unitary corepresentations with no intertwiner into it. -/
theorem exists_dual (hΔ : IsCompactQuantumGroup Δ) {m : ℕ} {w : Matrix (Fin m) (Fin m) A}
    (hw : IsUnitaryCorepMatrix Δ w) (hi : IsIrreducibleMatrix w) (b i : Fin m) :
    ∃ ℓ : A →ₗ[ℂ] ℂ, (∀ b' j, ℓ (w b' j) = if b' = b ∧ j = i then 1 else 0) ∧
      ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) A), IsComulMat Δ x →
        (∀ T ∈ FreeOrth.intertwiners x w, T = 0) → ∀ p q, ℓ (x p q) = 0 := by
  obtain ⟨h, hh, hr, hl, hd⟩ := exists_invariantState hΔ
  have hi' : IsIrred w := ⟨⟨⟨0, hi.1⟩⟩, fun T hT => hi.2 T hT⟩
  exact hi'.exists_dual hh hl (hi'.isGood hh hl (dense_goodSpan_of_rows_nondegenerate hh hr hl hd)
    hw.comul_apply hw.mem_unitary) b i

end Published.CompactQuantumGroup

end
