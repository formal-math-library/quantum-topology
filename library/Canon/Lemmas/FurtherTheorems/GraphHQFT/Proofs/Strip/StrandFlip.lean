/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SphereWeights
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Strip.Strand

/-!
# Other diagonals beside a strand

The vector of a side of a strand whose diagonal rises is a combination of those whose diagonal
falls.  The coefficients are the weights of the tetrahedron between both pairs of triangles.

## Main results

* `FurtherTheory.GraphHQFT.sideVec_true_eq_sum`: the left side, with positive tetrahedra.
* `FurtherTheory.GraphHQFT.sideCovec_true_eq_sum`: the right side, with negative tetrahedra.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork DefectTQFT HQFT.StateSum
open StateSum (tracePairing_apply)
open FieldTheoryResults.SurgeryHQFT (sum_smul_sum_comp)

universe w w' v u

noncomputable section

namespace StateSum

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) {J : Type*} (A : Finset J) {e : J → C} {a b c d f : C}
  {κ μ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, Fintype (μ j)]
  (b₀ : ∀ j, κ j → (e j ⟶ d ⊗ c)) (c₀ : ∀ j, κ j → (d ⊗ c ⟶ e j))
  (b₂ : ∀ j, μ j → (f ⟶ e j ⊗ a)) (c₂ : ∀ j, μ j → (e j ⊗ a ⟶ f))

/-- **The dual vectors of the second bracketing in terms of the first**, by negative weights. -/
theorem cotree_eq_sum_negWeight
    (hcompl : ∑ j ∈ A, tr (e j) (𝟙 (e j)) • ∑ i, c₀ j i ≫ b₀ j i = 𝟙 (d ⊗ c))
    (h₂ : ∀ j ∈ A, IsDualPair (tracePairing tr f (e j ⊗ a)) (b₂ j) (c₂ j))
    (y₁ : d ⊗ b ⟶ f) (y₃ : c ⊗ a ⟶ b) :
    (α_ d c a).hom ≫ d ◁ y₃ ≫ y₁ =
      ∑ j ∈ A, tr (e j) (𝟙 (e j)) • ∑ i, ∑ l,
        negWeight tr a b c d (e j) f (b₀ j i) (b₂ j l) y₁ y₃ • (c₀ j i ▷ a ≫ c₂ j l) := by
  conv_lhs => rw [← Category.id_comp ((α_ d c a).hom ≫ d ◁ y₃ ≫ y₁), ← id_whiskerRight, ← hcompl]
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Linear.smul_comp, comp_whiskerRight, Category.assoc]
  refine Finset.sum_congr rfl fun j hj => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  conv_lhs => rw [← (h₂ j hj).2 (b₀ j i ▷ a ≫ (α_ d c a).hom ≫ d ◁ y₃ ≫ y₁)]
  simp only [Preadditive.comp_sum, Linear.comp_smul, tracePairing_apply, negWeight]

end StateSum

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ}

/-- The vectors and covectors of the representatives are the standard ones. -/
structure IsStandardReps (R : Reps k γ) : Prop where
  B_eq : ∀ a b c n, R.B a b c n = vec k _ _ n
  B'_eq : ∀ a b c n, R.B' a b c n = covec k _ _ n

namespace IsStandardReps

variable (hR : IsStandardReps R) (a b c d e f : R.Label)

include hR

theorem isDualPair : IsDualPair (StateSum.tracePairing (StateSum.sphericalTrace k) (R.obj b)
    (R.obj a ⊗ R.obj c)) (fun i : Fin (R.rank a b c) => vec k (R.obj b) (R.obj a ⊗ R.obj c) i)
      fun i => covec k _ _ i := by
  have h := R.isDualPair a b c
  simp only [hR.B_eq, hR.B'_eq] at h
  exact h

theorem sum_smul_sum_comp {g : G} (hg : g = d.1 * c.1) :
    ∑ j ∈ R.labelsOfDegree g, R.weight j • ∑ i : Fin (R.rank d j c),
      covec k (R.obj j) (R.obj d ⊗ R.obj c) i ≫ vec k _ _ i = 𝟙 (R.obj d ⊗ R.obj c) :=
  FieldTheoryResults.SurgeryHQFT.sum_smul_sum_comp R
    (hg ▸ γ.tensor_mem (R.isLabelFamily.mem d) (R.isLabelFamily.mem c)) _ _
      fun j _ => hR.isDualPair d j c

theorem gp_eq (i₀ i₁ i₂ i₃ : ℕ) : R.gp a b c d e f i₀ i₁ i₂ i₃ =
    StateSum.posWeight (StateSum.sphericalTrace k) (R.obj a) (R.obj b) (R.obj c) (R.obj d) (R.obj e)
      (R.obj f) (vec k _ _ i₁) (vec k _ _ i₃) (covec k _ _ i₀) (covec k _ _ i₂) := by
  rw [Reps.gp, hR.B_eq, hR.B_eq, hR.B'_eq, hR.B'_eq]
  exact StateSum.posWeightₗ_apply ..

theorem gn_eq (i₀ i₁ i₂ i₃ : ℕ) : R.gn a b c d e f i₀ i₁ i₂ i₃ =
    StateSum.negWeight (StateSum.sphericalTrace k) (R.obj a) (R.obj b) (R.obj c) (R.obj d) (R.obj e)
      (R.obj f) (vec k _ _ i₀) (vec k _ _ i₂) (covec k _ _ i₁) (covec k _ _ i₃) := by
  rw [Reps.gn, hR.B_eq, hR.B_eq, hR.B'_eq, hR.B'_eq]
  exact StateSum.negWeightₗ_apply ..

end IsStandardReps

variable (hR : IsStandardReps R) {g : G} (a b c d f : R.Label) (hg : g = d.1 * c.1) (s : Bool → ℕ)

include hR hg

/-- **The left side of a strand** with the other diagonal. -/
theorem sideVec_true_eq_sum :
    sideVec k true (R.obj f) (R.obj b) (R.obj d) (R.obj c) (R.obj a) s =
      ∑ e ∈ R.labelsOfDegree g, R.weight e • ∑ n ∈ Finset.range (R.rank d e c),
        ∑ n' ∈ Finset.range (R.rank e f a), R.gp a b c d e f n (s true) n' (s false) •
          sideVec k false (R.obj f) (R.obj e) (R.obj d) (R.obj c) (R.obj a)
            fun near => bif near then n' else n := by
  have key := congrArg (· ≫ (α_ (R.obj d) (R.obj c) (R.obj a)).hom)
    (StateSum.tree_eq_sum_posWeight (StateSum.sphericalTrace k) (R.labelsOfDegree g)
      (f := R.obj f) _ _ _ _ (hR.sum_smul_sum_comp c d hg) (fun j _ => hR.isDualPair j f a)
      (vec k (R.obj f) (R.obj d ⊗ R.obj b) (s true))
      (vec k (R.obj b) (R.obj c ⊗ R.obj a) (s false)))
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Preadditive.sum_comp,
    Linear.smul_comp] at key
  refine key.trans (Finset.sum_congr rfl fun e _ => congrArg (R.weight e • ·) ?_)
  simp only [Finset.sum_range, hR.gp_eq]
  rfl

/-- **The right side of a strand** with the other diagonal. -/
theorem sideCovec_true_eq_sum :
    sideCovec k true (R.obj f) (R.obj b) (R.obj d) (R.obj c) (R.obj a) s =
      ∑ e ∈ R.labelsOfDegree g, R.weight e • ∑ n ∈ Finset.range (R.rank d e c),
        ∑ n' ∈ Finset.range (R.rank e f a), R.gn a b c d e f n (s true) n' (s false) •
          sideCovec k false (R.obj f) (R.obj e) (R.obj d) (R.obj c) (R.obj a)
            fun near => bif near then n' else n := by
  have key := congrArg ((α_ (R.obj d) (R.obj c) (R.obj a)).inv ≫ ·)
    (StateSum.cotree_eq_sum_negWeight (StateSum.sphericalTrace k) (R.labelsOfDegree g)
      (f := R.obj f) _ _ _ _ (hR.sum_smul_sum_comp c d hg) (fun j _ => hR.isDualPair j f a)
      (covec k (R.obj f) (R.obj d ⊗ R.obj b) (s true))
      (covec k (R.obj b) (R.obj c ⊗ R.obj a) (s false)))
  simp only [Iso.inv_hom_id_assoc, Preadditive.comp_sum, Linear.comp_smul] at key
  refine key.trans (Finset.sum_congr rfl fun e _ => congrArg (R.weight e • ·) ?_)
  simp only [Finset.sum_range, hR.gn_eq]
  rfl

end FurtherTheory.GraphHQFT

end
