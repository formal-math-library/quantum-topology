/-
The product of the two summands of the square of an object has further summands.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.SelfDualSummands

/-!
# The product of the two summands of a square

Let `X ⊗ X` be the sum of the unit object and of two simple objects `A` and `B`, with the
multiplicities in the products with two copies of `X` that the weights `2 ε₁` and `ε₁ + ε₂` of an
orthogonal group have.

* `TubaWenzl.HasThreeSummandSquare.exists_hom_tensor_ne_zero`: `A ⊗ B` has a simple constituent
  outside `X ⊗ X`.
-/

open CategoryTheory MonoidalCategory TensorCat Module

universe w v u

namespace TubaWenzl.HasThreeSummandSquare

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C] [BraidedCategory C]
  {X A B : C}

/-- **The product of the two summands has a constituent outside the square**: otherwise the
dimensions of the morphisms from `A ⊗ A` to `B ⊗ B` and of the endomorphisms of `A ⊗ B`, which are
equal, would be different. -/
theorem exists_hom_tensor_ne_zero (h : HasThreeSummandSquare X A B)
    (hAA : finrank k (A ⟶ (A ⊗ X) ⊗ X) = 3) (hBA : finrank k (B ⟶ (A ⊗ X) ⊗ X) = 2)
    (hAB : finrank k (A ⟶ (B ⊗ X) ⊗ X) = 2) (hBB : 3 ≤ finrank k (B ⟶ (B ⊗ X) ⊗ X)) :
    ∃ T : C, Simple T ∧ IsEmpty (T ≅ 𝟙_ C) ∧ IsEmpty (T ≅ A) ∧ IsEmpty (T ≅ B) ∧
      ∃ f : T ⟶ A ⊗ B, f ≠ 0 := by
  by_contra hno
  have := h.simple_left
  have := h.simple_right
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  have hc : ∀ T : C, finrank k (T ⟶ B ⊗ A) = finrank k (T ⟶ A ⊗ B) := fun T =>
    (Linear.homCongr k (Iso.refl _) (β_ B A)).finrank_eq
  have z' : ∀ {S T : C}, IsEmpty (S ≅ T) → IsEmpty (T ≅ S) := fun he => ⟨fun e => he.false e.symm⟩
  have z1 := finrank_hom_simple_eq_zero k h.left_right
  have z2 := finrank_hom_simple_eq_zero k (z' h.left_right)
  have h1 := h.finrank_hom_leftTensor k A
  have h2 := h.finrank_hom_leftTensor k B
  have h3 := h.swap.finrank_hom_leftTensor k A
  have h4 := h.swap.finrank_hom_leftTensor k B
  rw [finrank_end_simple] at h1 h4
  rw [z1, hc] at h3
  rw [z2] at h2
  rw [hc] at h4
  have : ∀ i, Simple (![𝟙_ C, A, B] i) := fun i => by fin_cases i <;> assumption
  have hS : ∀ i j, Nonempty (![𝟙_ C, A, B] i ≅ ![𝟙_ C, A, B] j) → i = j := by
    intro i j ⟨e⟩
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (h.unit_left.false e).elim
      | exact (h.unit_left.false e.symm).elim
      | exact (h.unit_right.false e).elim
      | exact (h.unit_right.false e.symm).elim
      | exact (h.left_right.false e).elim
      | exact (h.left_right.false e.symm).elim
  have hself := h.finrank_unit_left_self k
  rcases h.selfDual_or_dual k with ⟨-, hBB1, hAB0, hABB, hid⟩ | ⟨hAA0, -, -⟩
  swap
  · omega
  have hend : finrank k (A ⊗ B ⟶ A ⊗ B) = finrank k (𝟙_ C ⟶ A ⊗ B) * finrank k (𝟙_ C ⟶ A ⊗ B) +
      finrank k (A ⟶ A ⊗ B) * finrank k (A ⟶ A ⊗ B) +
      finrank k (B ⟶ A ⊗ B) * finrank k (B ⟶ A ⊗ B) := by
    rw [finrank_hom_eq_sum_mul k hS, Fin.sum_univ_three]
    · rfl
    · intro T _ hT
      left
      by_contra h0
      refine hno ⟨T, ‹_›, hT 0, hT 1, hT 2, ?_⟩
      by_contra hf
      have : Subsingleton (T ⟶ A ⊗ B) :=
        ⟨fun f g => by rw [not_exists_not.mp hf f, not_exists_not.mp hf g]⟩
      exact h0 (finrank_zero_of_subsingleton)
  have hge := sum_mul_le_finrank_hom k hS (A ⊗ A) (B ⊗ B)
  rw [Fin.sum_univ_three] at hge
  replace hge : finrank k (𝟙_ C ⟶ A ⊗ A) * finrank k (𝟙_ C ⟶ B ⊗ B) +
      finrank k (A ⟶ A ⊗ A) * finrank k (A ⟶ B ⊗ B) +
      finrank k (B ⟶ A ⊗ A) * finrank k (B ⟶ B ⊗ B) ≤ finrank k (A ⊗ A ⟶ B ⊗ B) := hge
  rw [hid, hself, hBB1, hend, hAB0] at hge
  have hx : finrank k (A ⟶ A ⊗ B) + finrank k (B ⟶ A ⊗ B) = 2 := by omega
  have hxx : finrank k (A ⟶ A ⊗ A) * finrank k (A ⟶ B ⊗ B) =
      finrank k (B ⟶ A ⊗ B) * finrank k (B ⟶ A ⊗ B) := by
    congr 1
    omega
  have hyy : finrank k (A ⟶ A ⊗ B) * finrank k (A ⟶ A ⊗ B) ≤
      finrank k (B ⟶ A ⊗ A) * finrank k (B ⟶ B ⊗ B) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

end TubaWenzl.HasThreeSummandSquare
