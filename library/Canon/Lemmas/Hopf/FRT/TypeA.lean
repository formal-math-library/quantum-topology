import Canon.Lemmas.Hopf.FRT.Basic
import Canon.Lemmas.QuantumMatrix.Inverse

/-!
# The relations `R T₁ T₂ = T₂ T₁ R` of the standard matrix of type `A`

For the matrix `R = q ∑ Eᵢᵢ ⊗ Eᵢᵢ + ∑_{i ≠ j} Eᵢᵢ ⊗ Eⱼⱼ + (q - q⁻¹) ∑_{i > j} Eᵢⱼ ⊗ Eⱼᵢ` a matrix
satisfies the relations exactly when it is a quantum matrix for the parameter `q⁻¹`.
-/

universe u v

namespace Bialgebra.FRT

open QuantumGroup

variable {k : Type u} [CommRing k] {n : ℕ} {B : Type v} [Ring B] [Algebra k B] {q : kˣ}

/-- Reversing rows and columns of a quantum matrix inverts the parameter. -/
theorem isQMatrix_rev_iff (X : Fin n → Fin n → B) :
    IsQMatrix q⁻¹ X ↔ IsQMatrix q fun a b => X a.rev b.rev := by
  have rev : ∀ (p : kˣ) (Y : Fin n → Fin n → B), IsQMatrix p Y →
      IsQMatrix p⁻¹ fun a b => Y a.rev b.rev := by
    intro p Y h
    have hp : (↑p⁻¹ : k) * (p : k) = 1 := by simp
    refine ⟨fun i a b hab => ?_, fun i j a hij => ?_, fun i j a b hij hab => ?_,
      fun i j a b hij hab => ?_⟩
    · rw [h.row _ (Fin.rev_lt_rev.2 hab), smul_smul, hp, one_smul]
    · rw [h.col (Fin.rev_lt_rev.2 hij), smul_smul, hp, one_smul]
    · exact (h.anti (Fin.rev_lt_rev.2 hij) (Fin.rev_lt_rev.2 hab)).symm
    · simp only
      rw [h.diag (Fin.rev_lt_rev.2 hij) (Fin.rev_lt_rev.2 hab),
        h.anti (Fin.rev_lt_rev.2 hij) (Fin.rev_lt_rev.2 hab), inv_inv]
      module
  exact ⟨fun h => by simpa using rev _ _ h, fun h => by simpa using rev _ _ h⟩

/-- The relations of the standard matrix of type `A` are those of a quantum matrix for `q⁻¹`. -/
theorem isRTT_iff_isQMatrix {R : Matrix (Fin n × Fin n) (Fin n × Fin n) k}
    (hR : ∀ i j a b : Fin n, R (i, j) (a, b) =
      (if a = i ∧ b = j then (if i = j then (q : k) else 1) else 0) +
        (if a = j ∧ b = i then (if j < i then (q : k) - ↑q⁻¹ else 0) else 0))
    (X : Matrix (Fin n) (Fin n) B) :
    IsRTT R X ↔ IsQMatrix q⁻¹ fun a b => X a b := by
  have key : ∀ i j m l : Fin n,
      (∑ a, ∑ b, R (i, j) (a, b) • (X a m * X b l) =
        (if i = j then (q : k) else 1) • (X i m * X j l) +
          (if j < i then (q : k) - ↑q⁻¹ else 0) • (X j m * X i l)) ∧
      (∑ a, ∑ b, R (a, b) (m, l) • (X j b * X i a) =
        (if m = l then (q : k) else 1) • (X j l * X i m) +
          (if m < l then (q : k) - ↑q⁻¹ else 0) • (X j m * X i l)) := by
    intro i j m l
    simp only [hR, add_smul, ite_smul, zero_smul, ite_and, Finset.sum_add_distrib,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, and_self]
  rw [isQMatrix_rev_iff, isQMatrix_iff_forall]
  simp only [IsRTT, key]
  constructor
  · intro h a b c d
    have := h b.rev a.rev c.rev d.rev
    simpa [eq_comm (a := b) (b := a)] using this
  · intro h i j m l
    simpa [eq_comm (a := j) (b := i)] using h j.rev i.rev m.rev l.rev

end Bialgebra.FRT
