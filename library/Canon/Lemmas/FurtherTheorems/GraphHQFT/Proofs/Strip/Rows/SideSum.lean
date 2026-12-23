/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Complete
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StrandFlip

/-!
# Sums over the triangles beside a strand

The vector of a side of a strand whose diagonal falls is a combination of those whose diagonal
rises.  A side of a triangle that is cut in halves is the sum over the labels of the halves.

## Main results

* `FurtherTheory.GraphHQFT.sideVec_false_eq_sum`: the left side, with negative tetrahedra.
* `FurtherTheory.GraphHQFT.sideCovec_false_eq_sum`: the right side, with positive tetrahedra.
* `FurtherTheory.GraphHQFT.sum_sum_vec_comp_covec`: the halves of a side.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork DefectTQFT HQFT.StateSum
open StateSum (tracePairing_apply)

universe w w' v u

noncomputable section

namespace StateSum

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) {J : Type*} (A : Finset J) {b : J → C} {a c d e f : C}
  {κ μ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, Fintype (μ j)]
  (b₁ : ∀ j, κ j → (f ⟶ d ⊗ b j)) (c₁ : ∀ j, κ j → (d ⊗ b j ⟶ f))
  (b₃ : ∀ j, μ j → (b j ⟶ c ⊗ a)) (c₃ : ∀ j, μ j → (c ⊗ a ⟶ b j))

/-- **The dual vectors of the first bracketing in terms of the second**, by positive weights. -/
theorem cotree_eq_sum_posWeight
    (hcompl : ∑ j ∈ A, tr (b j) (𝟙 (b j)) • ∑ i, c₃ j i ≫ b₃ j i = 𝟙 (c ⊗ a))
    (h₁ : ∀ j ∈ A, IsDualPair (tracePairing tr f (d ⊗ b j)) (b₁ j) (c₁ j))
    (y₀ : d ⊗ c ⟶ e) (y₂ : e ⊗ a ⟶ f) :
    (α_ d c a).inv ≫ y₀ ▷ a ≫ y₂ =
      ∑ j ∈ A, tr (b j) (𝟙 (b j)) • ∑ i, ∑ l,
        posWeight tr a (b j) c d e f (b₁ j l) (b₃ j i) y₀ y₂ • (d ◁ c₃ j i ≫ c₁ j l) := by
  conv_lhs => rw [← Category.id_comp ((α_ d c a).inv ≫ y₀ ▷ a ≫ y₂),
    ← MonoidalCategory.whiskerLeft_id, ← hcompl]
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Linear.smul_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine Finset.sum_congr rfl fun j hj => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  conv_lhs => rw [← (h₁ j hj).2 (d ◁ b₃ j i ≫ (α_ d c a).inv ≫ y₀ ▷ a ≫ y₂)]
  simp only [Preadditive.comp_sum, Linear.comp_smul, tracePairing_apply, posWeight]

end StateSum

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} (hR : IsStandardReps R) {g h : G} (a c d e f : R.Label) (s : Bool → ℕ)

include hR

/-- **The left side of a strand** with the other diagonal. -/
theorem sideVec_false_eq_sum (hg : g = c.1 * a.1) :
    sideVec k false (R.obj f) (R.obj e) (R.obj d) (R.obj c) (R.obj a) s =
      ∑ b ∈ R.labelsOfDegree g, R.weight b • ∑ n ∈ Finset.range (R.rank d f b),
        ∑ n' ∈ Finset.range (R.rank c b a), R.gn a b c d e f (s false) n (s true) n' •
          sideVec k true (R.obj f) (R.obj b) (R.obj d) (R.obj c) (R.obj a)
            fun near => bif near then n else n' := by
  refine (StateSum.tree_eq_sum_negWeight (StateSum.sphericalTrace k) (R.labelsOfDegree g)
      (f := R.obj f) _ _ _ _ (hR.sum_smul_sum_comp a c hg) (fun j _ => hR.isDualPair d f j)
      (vec k (R.obj e) (R.obj d ⊗ R.obj c) (s false))
      (vec k (R.obj f) (R.obj e ⊗ R.obj a) (s true))).trans
    (Finset.sum_congr rfl fun b _ => congrArg (R.weight b • ·) ?_)
  rw [Finset.sum_comm]
  simp only [Finset.sum_range, hR.gn_eq]
  rfl

/-- **The right side of a strand** with the other diagonal. -/
theorem sideCovec_false_eq_sum (hg : g = c.1 * a.1) :
    sideCovec k false (R.obj f) (R.obj e) (R.obj d) (R.obj c) (R.obj a) s =
      ∑ b ∈ R.labelsOfDegree g, R.weight b • ∑ n ∈ Finset.range (R.rank d f b),
        ∑ n' ∈ Finset.range (R.rank c b a), R.gp a b c d e f (s false) n (s true) n' •
          sideCovec k true (R.obj f) (R.obj b) (R.obj d) (R.obj c) (R.obj a)
            fun near => bif near then n else n' := by
  refine (StateSum.cotree_eq_sum_posWeight (StateSum.sphericalTrace k) (R.labelsOfDegree g)
      (f := R.obj f) _ _ _ _ (hR.sum_smul_sum_comp a c hg) (fun j _ => hR.isDualPair d f j)
      (covec k (R.obj e) (R.obj d ⊗ R.obj c) (s false))
      (covec k (R.obj f) (R.obj e ⊗ R.obj a) (s true))).trans
    (Finset.sum_congr rfl fun b _ => congrArg (R.weight b • ·) ?_)
  rw [Finset.sum_comm]
  simp only [Finset.sum_range, hR.gp_eq]
  rfl

/-- **The sum over the halves of a side.** -/
theorem sum_sum_vec_comp_covec (hγ : γ.IsGFusion k) (ha : a.1 = h * g) :
    ∑ u ∈ R.labelsOfDegree g, ∑ v ∈ R.labelsOfDegree h, (R.weight u * R.weight v) •
      ∑ t ∈ Finset.range (R.rank v a u), vec k (R.obj a) (R.obj v ⊗ R.obj u) t ≫ covec k _ _ t =
    PivotalCategoryB.categoryDim k (R.S 1) • 𝟙 (R.obj a) := by
  have hw := FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ a
  have h₁ (u v : R.Label) : ∑ t ∈ Finset.range (R.rank v a u),
      vec k (R.obj a) (R.obj v ⊗ R.obj u) t ≫ covec k (R.obj a) (R.obj v ⊗ R.obj u) t =
        ((R.rank v a u : k) * (R.weight a)⁻¹) • 𝟙 (R.obj a) := by
    have h (t : Fin (R.rank v a u)) : vec k (R.obj a) (R.obj v ⊗ R.obj u) t ≫
        covec k (R.obj a) (R.obj v ⊗ R.obj u) t = (R.weight a)⁻¹ • 𝟙 (R.obj a) := by
      have h := FieldTheoryResults.SurgeryHQFT.comp_eq_smul R hγ v a u t t
      rwa [if_pos rfl, hR.B_eq, hR.B'_eq] at h
    rw [Finset.sum_range, Finset.sum_congr rfl fun t _ => h t, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  have h₂ (u) (hu : u ∈ R.labelsOfDegree g) :
      ∑ v ∈ R.labelsOfDegree h, R.weight v * (R.rank v a u : k) = R.weight u * R.weight a :=
    FieldTheoryResults.SurgeryHQFT.sum_weight_mul_rank R hγ a u (by
      rw [ha, R.mem_labelsOfDegree.1 hu, mul_inv_cancel_right])
  rw [← R.sum_weight_sq hγ g, Finset.sum_smul]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [h₁, smul_smul]
  rw [← Finset.sum_smul]
  refine congrArg (· • 𝟙 (R.obj a)) ?_
  calc _ = R.weight u * (∑ v ∈ R.labelsOfDegree h, R.weight v * (R.rank v a u : k)) *
        (R.weight a)⁻¹ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = _ := by
        rw [h₂ u hu]
        field_simp

end FurtherTheory.GraphHQFT

end
