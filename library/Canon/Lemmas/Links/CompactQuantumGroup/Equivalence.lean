import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Intertwiner
import Canon.Published.QuantumGroup.CorepresentationFamily

/-!
# Unitary equivalence of corepresentations

Unitary equivalence is an equivalence relation, and by Schur's lemma two irreducible unitary
corepresentations with a nonzero intertwiner are unitarily equivalent.
-/

noncomputable section

open Matrix FreeOrth CompactMatrixQuantumGroup
open scoped ComplexOrder

universe u

namespace Published.QuantumGroup

variable {A : Type u} [CStarAlgebra A] {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Fintype K] [DecidableEq K]

/-- A matrix is unitarily equivalent to itself. -/
theorem IsUnitarilyEquivalent.refl (v : Matrix I I A) : IsUnitarilyEquivalent v v :=
  ⟨1, by simp, by simp, one_mem_intertwiners v⟩

/-- Unitary equivalence is symmetric. -/
theorem IsUnitarilyEquivalent.symm {v : Matrix I I A} {w : Matrix J J A}
    (h : IsUnitarilyEquivalent v w) : IsUnitarilyEquivalent w v := by
  obtain ⟨T, h₁, h₂, h⟩ := h
  refine ⟨Tᴴ, by rwa [conjTranspose_conjTranspose], by rwa [conjTranspose_conjTranspose], ?_⟩
  change scalarMat A Tᴴ * w = v * scalarMat A Tᴴ
  calc scalarMat A Tᴴ * w = scalarMat A Tᴴ * (w * scalarMat A T) * scalarMat A Tᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc w, ← scalarMat_mul, h₂, scalarMat_one,
          Matrix.mul_one]
    _ = v * scalarMat A Tᴴ := by
        rw [show w * scalarMat A T = scalarMat A T * v from h.symm, ← Matrix.mul_assoc,
          ← scalarMat_mul, h₁, scalarMat_one, Matrix.one_mul]

/-- Unitary equivalence is transitive. -/
theorem IsUnitarilyEquivalent.trans {v : Matrix I I A} {w : Matrix J J A} {x : Matrix K K A}
    (h : IsUnitarilyEquivalent v w) (h' : IsUnitarilyEquivalent w x) :
    IsUnitarilyEquivalent v x := by
  obtain ⟨T, h₁, h₂, h⟩ := h
  obtain ⟨S, k₁, k₂, k⟩ := h'
  refine ⟨S * T, ?_, ?_, mul_mem_intertwiners k h⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, k₁, Matrix.one_mul, h₁]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc T, h₂, Matrix.one_mul, k₂]

/-- Unitarily equivalent matrices have the same size. -/
theorem IsUnitarilyEquivalent.card_eq {v : Matrix I I A} {w : Matrix J J A}
    (h : IsUnitarilyEquivalent v w) : Fintype.card I = Fintype.card J := by
  obtain ⟨T, h₁, h₂, -⟩ := h
  have h := trace_mul_comm Tᴴ T
  rw [h₁, h₂, trace_one, trace_one] at h
  exact_mod_cast h

/-- **Schur's lemma.** A nonzero intertwiner of irreducible unitary corepresentations is a multiple
of a unitary one. -/
theorem isUnitarilyEquivalent_of_ne_zero {m n : ℕ} {v : Matrix (Fin m) (Fin m) A}
    {w : Matrix (Fin n) (Fin n) A} (hv : v ∈ unitary (Matrix (Fin m) (Fin m) A))
    (hw : w ∈ unitary (Matrix (Fin n) (Fin n) A)) (iv : IsIrreducibleMatrix v)
    (iw : IsIrreducibleMatrix w) {T : Matrix (Fin n) (Fin m) ℂ} (hT : T ∈ intertwiners v w)
    (h₀ : T ≠ 0) : IsUnitarilyEquivalent v w := by
  have hT' := conjTranspose_mem_intertwiners hv hw hT
  obtain ⟨a, ha⟩ := iv.2 _ (mul_mem_intertwiners hT' hT)
  obtain ⟨b, hb⟩ := iw.2 _ (mul_mem_intertwiners hT hT')
  have ha₀ : a ≠ 0 := fun h => h₀ (conjTranspose_mul_self_eq_zero.1 (by rw [ha, h, zero_smul]))
  have hab : a = b := smul_left_injective ℂ h₀ <| calc
    a • T = T * (Tᴴ * T) := by rw [ha, Matrix.mul_smul, Matrix.mul_one]
    _ = b • T := by rw [← Matrix.mul_assoc, hb, Matrix.smul_mul, Matrix.one_mul]
  obtain ⟨U, hU, h₁, h₂⟩ := exists_unitary_intertwiner hv hw hT (S := a⁻¹ • Tᴴ)
    (by rw [Matrix.smul_mul, ha, smul_smul, inv_mul_cancel₀ ha₀, one_smul])
    (by rw [Matrix.mul_smul, hb, hab, smul_smul, inv_mul_cancel₀ (hab ▸ ha₀), one_smul])
  exact ⟨U, h₁, h₂, hU⟩

end Published.QuantumGroup

end
