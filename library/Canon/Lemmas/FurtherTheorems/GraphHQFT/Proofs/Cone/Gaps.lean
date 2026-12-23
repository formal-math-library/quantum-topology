/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Behind
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Bubble
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ConeArc

/-!
# The faces on both sides of an arc

An arc is between two faces.  If the same new face is behind both of them, then the sum over all
vectors of the arc is multiplied by the dimension of the new face.

## Main results

* `FurtherTheory.GraphHQFT.sum_gaps`
-/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Front

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {J L L' M M' V : C}

/-- The dual vector of an arc in front of the face `J`. -/
def dualFront (r : M ⟶ M' ⊗ J) (y : V ⊗ M' ⟶ L') (l : L' ⊗ J ⟶ L) : V ⊗ M ⟶ L :=
  V ◁ r ≫ (α_ V M' J).inv ≫ y ▷ J ≫ l

/-- **The sum over all vectors of an arc** in front of a face, in a linear function. -/
theorem sum_dualFront (tr : (L ⟶ L) →ₗ[k] k) {ι : Type*} (Λ Λ' : Finset ι) {S : ι → C} (w : ι → k)
    (N N' : ι → Finset ℕ) (P : ι → ι → Finset ℕ) (l : ∀ i, ℕ → (L ⟶ S i ⊗ J))
    (l' : ∀ i, ℕ → (S i ⊗ J ⟶ L))
    (hl : ∀ i ∈ Λ, ∀ z : S i ⊗ J ⟶ L, ∑ a ∈ N i, tr (l i a ≫ z) • l' i a = z)
    (r : ∀ j, ℕ → (M ⟶ S j ⊗ J)) (r' : ∀ j, ℕ → (S j ⊗ J ⟶ M)) (c : k)
    (hr : ∑ j ∈ Λ', w j • ∑ n ∈ N' j, r j n ≫ r' j n = c • 𝟙 M)
    (y : ∀ i j, ℕ → (S i ⟶ V ⊗ S j)) (y' : ∀ i j, ℕ → (V ⊗ S j ⟶ S i))
    (hy : ∀ j ∈ Λ', ∑ i ∈ Λ, w i • ∑ m ∈ P i j, y' i j m ≫ y i j m = 𝟙 (V ⊗ S j))
    (x : V ⊗ M ⟶ L) (ψ : (V ⊗ M ⟶ L) →ₗ[k] k) :
    ∑ j ∈ Λ', w j * ∑ n ∈ N' j, ∑ i ∈ Λ, w i * ∑ m ∈ P i j, ∑ a ∈ N i,
      tr (frontOf (l i a) (y i j m) (r' j n) ≫ x) * ψ (dualFront (r j n) (y' i j m) (l' i a)) =
        c * ψ x := by
  have h₁ : ∀ i ∈ Λ, ∀ j n m, ∑ a ∈ N i, tr (frontOf (l i a) (y i j m) (r' j n) ≫ x) •
      dualFront (r j n) (y' i j m) (l' i a) = V ◁ r j n ≫ (α_ V (S j) J).inv ≫
        (y' i j m ≫ y i j m) ▷ J ≫ (α_ V (S j) J).hom ≫ V ◁ r' j n ≫ x := fun i hi j n m => by
    have h := congrArg (fun z => V ◁ r j n ≫ (α_ V (S j) J).inv ≫ y' i j m ▷ J ≫ z)
      (hl i hi (y i j m ▷ J ≫ (α_ V (S j) J).hom ≫ V ◁ r' j n ≫ x))
    simp only [Preadditive.comp_sum, Linear.comp_smul] at h
    simp only [frontOf, dualFront, Category.assoc, comp_whiskerRight]
    exact h
  have h₂ : ∀ j ∈ Λ', ∀ n, ∑ i ∈ Λ, w i • ∑ m ∈ P i j, ∑ a ∈ N i,
      tr (frontOf (l i a) (y i j m) (r' j n) ≫ x) • dualFront (r j n) (y' i j m) (l' i a) =
        V ◁ (r j n ≫ r' j n) ≫ x := fun j hj n => by
    rw [Finset.sum_congr rfl fun i hi => congrArg _ (Finset.sum_congr rfl fun m _ => h₁ i hi j n m)]
    have h := congrArg (fun z => V ◁ r j n ≫ (α_ V (S j) J).inv ≫ z ▷ J ≫ (α_ V (S j) J).hom ≫
      V ◁ r' j n ≫ x) (hy j hj)
    simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
      Linear.smul_comp] at h
    simp only [Preadditive.comp_sum, Linear.comp_smul] at h
    refine h.trans ?_
    simp
  have h := congrArg (fun z => V ◁ z ≫ x) hr
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Linear.smul_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  rw [← smul_eq_mul c, ← map_smul, ← h,
    ← Finset.sum_congr rfl fun j hj => congrArg _ (Finset.sum_congr rfl fun n _ => h₂ j hj n)]
  simp only [map_sum, map_smul, smul_eq_mul]

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  (hC : IsNonDegenerate C)

include hC in
/-- A linear function of vectors and one of dual vectors. -/
theorem exists_sum_vec_mul_covec {X Y : C} (ψ : (X ⟶ Y) →ₗ[k] k) :
    ∃ x : Y ⟶ X, (∀ p, ψ p = _root_.StateSum.sphericalTrace k X (p ≫ x)) ∧
      ∀ ψ' : (Y ⟶ X) →ₗ[k] k, ∑ a ∈ Finset.range (Module.finrank k (X ⟶ Y)),
        ψ (vec k X Y a) * ψ' (covec k X Y a) = ψ' x := by
  refine ⟨∑ a ∈ Finset.range (Module.finrank k (X ⟶ Y)), ψ (vec k X Y a) • covec k X Y a,
    fun p => ?_, fun ψ' => ?_⟩
  · conv_lhs => rw [← sum_vec (k := k) hC p]
    simp only [map_sum, map_smul, Preadditive.comp_sum, Linear.comp_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · simp only [map_sum, map_smul, smul_eq_mul]

end Front

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) (hγ : γ.IsGFusion k) {V : C} {e L M : R.Label}

include hγ

/-- **The sum over the labels on both sides of an arc** of the products of linear functions of its
vectors and dual vectors, with a new face behind both sides. -/
theorem sum_gaps {g : G} (hV : γ.component g V) (ψ : (R.obj L ⟶ V ⊗ R.obj M) →ₗ[k] k)
    (ψ' : (V ⊗ R.obj M ⟶ R.obj L) →ₗ[k] k) :
    ∑ M' ∈ R.labelsOfDegree (M.1 * e.1⁻¹), R.weight M' * ∑ t' ∈ Finset.range (R.rank M' M e),
      ∑ L' ∈ R.labelsOfDegree (L.1 * e.1⁻¹), R.weight L' *
        ∑ a ∈ Finset.range (Module.finrank k (R.obj L' ⟶ V ⊗ R.obj M')),
          ∑ t ∈ Finset.range (R.rank L' L e),
            ψ (frontOf (R.B L' L e t) (vec k (R.obj L') (V ⊗ R.obj M') a) (R.B' M' M e t')) *
              ψ' (dualFront (R.B M' M e t') (covec k (R.obj L') (V ⊗ R.obj M') a)
                (R.B' L' L e t)) =
      R.weight e * ∑ a ∈ Finset.range (Module.finrank k (R.obj L ⟶ V ⊗ R.obj M)),
        ψ (vec k (R.obj L) (V ⊗ R.obj M) a) * ψ' (covec k (R.obj L) (V ⊗ R.obj M) a) := by
  by_cases hd : L.1 = g * M.1
  · obtain ⟨x, hx, hx'⟩ := exists_sum_vec_mul_covec (k := k) hγ.isNonDegenerate ψ
    rw [hx']
    simp only [hx]
    refine sum_dualFront (_root_.StateSum.sphericalTrace k (R.obj L))
      (R.labelsOfDegree (L.1 * e.1⁻¹)) (R.labelsOfDegree (M.1 * e.1⁻¹)) (S := R.obj) R.weight
      (fun L' => Finset.range (R.rank L' L e)) (fun M' => Finset.range (R.rank M' M e))
      (fun L' M' => Finset.range (Module.finrank k (R.obj L' ⟶ V ⊗ R.obj M')))
      (fun L' => R.B L' L e) (fun L' => R.B' L' L e) (fun L' _ => R.sum_trace_smul_B' L' L e)
      (fun M' => R.B M' M e) (fun M' => R.B' M' M e) _ (R.sum_smul_sum_bubble hγ e M)
      (fun L' M' => vec k (R.obj L') (V ⊗ R.obj M'))
      (fun L' M' => covec k (R.obj L') (V ⊗ R.obj M')) (fun M' hM' => ?_) x ψ'
    have h := sum_covec_comp_vec R hγ (γ.tensor_mem hV (R.isLabelFamily.mem M'))
    rwa [show g * M'.1 = L.1 * e.1⁻¹ by rw [hd, R.mem_labelsOfDegree.1 hM', mul_assoc]] at h
  · have h₀ : ∀ L' M' : R.Label, L'.1 ≠ g * M'.1 →
        Module.finrank k (R.obj L' ⟶ V ⊗ R.obj M') = 0 := fun L' M' h => by
      have : Subsingleton (R.obj L' ⟶ V ⊗ R.obj M') := ⟨fun p q => by
        have h' := γ.eq_zero_of_ne h (R.isLabelFamily.mem L')
          (γ.tensor_mem hV (R.isLabelFamily.mem M'))
        rw [h' p, h' q]⟩
      exact Module.finrank_zero_of_subsingleton
    rw [h₀ L M hd, Finset.range_zero, Finset.sum_empty, mul_zero]
    refine Finset.sum_eq_zero fun M' hM' => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t' _ =>
      Finset.sum_eq_zero fun L' hL' => mul_eq_zero_of_right _ ?_)
    rw [h₀ L' M', Finset.range_zero, Finset.sum_empty]
    rw [R.mem_labelsOfDegree.1 hM', R.mem_labelsOfDegree.1 hL', ← mul_assoc]
    exact fun h => hd (mul_right_cancel h)

end FurtherTheory.GraphHQFT

end
