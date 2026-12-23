/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.PatternIdentities

/-!
# Completeness of the representatives

The product of the objects of two labels is a sum of objects of labels.

## Main results

* `HQFT.StateSum.Reps.sum_smul_sum_comp`: the completeness relation.
* `HQFT.StateSum.Reps.sum_weight_sq`: all degrees have the same dimension.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork

universe w w' v₁ u₁

noncomputable section

namespace HQFT.StateSum.Reps

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

/-- **The completeness relation** on an object of the degree `g`. -/
theorem sum_smul_sum_comp_of_mem {g : G} {X : C} (hX : γ.component g X) {ι : R.Label → Type*}
    [∀ j, Fintype (ι j)] (b : ∀ j, ι j → (R.obj j ⟶ X)) (b' : ∀ j, ι j → (X ⟶ R.obj j))
    (h : ∀ j, IsDualPair (_root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) (R.obj j)
      X) (b j) (b' j)) :
    ∑ j ∈ R.labelsOfDegree g, R.weight j • ∑ i, b' j i ≫ b j i = 𝟙 X := by
  obtain ⟨n, p, hp⟩ := R.covers _ _ hX
  exact _root_.StateSum.sum_tr_id_smul_sum_comp_of_cover (_root_.StateSum.sphericalTrace k)
    (S := R.obj) (R.labelsOfDegree g) (fun j _ => R.isLabelFamily.exists_smul_id_eq j)
    (fun i _ j _ hij => R.isLabelFamily.eq_zero i j hij) X
    ⟨n, fun m => ⟨⟨(p m).1.1, R.mem_labelsOfDegree.2 (p m).1.2⟩, (p m).2⟩, hp⟩ b b' fun j _ => h j

/-- **The completeness relation** on the product of the objects of two labels. -/
theorem sum_smul_sum_comp (a c : R.Label) : (∑ b ∈ R.labelsOfDegree (a.1 * c.1), R.weight b •
    ∑ n ∈ Finset.range (R.rank a b c), R.B' a b c n ≫ R.B a b c n : R.obj a ⊗ R.obj c ⟶ _) =
      𝟙 (R.obj a ⊗ R.obj c) := by
  simp only [Finset.sum_range]
  exact R.sum_smul_sum_comp_of_mem (γ.tensor_mem (R.isLabelFamily.mem a) (R.isLabelFamily.mem c))
    (fun b (i : Fin (R.rank a b c)) => R.B a b c i) (fun b i => R.B' a b c i)
    fun b => R.isDualPair a b c

/-- The dimension of every component is that of the neutral one. -/
theorem sum_weight_sq (hγ : γ.IsGFusion k) (g : G) :
    ∑ e ∈ R.labelsOfDegree g, R.weight e ^ 2 = PivotalCategoryB.categoryDim k (R.S 1) := by
  classical
  have h := _root_.StateSum.Graded.sum_fibre_sq
    (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative {g, 1}) hγ
    (_root_.StateSum.Graded.covers_label R.isRepresentative _ (g := g) (by simp))
    (_root_.StateSum.Graded.covers_label R.isRepresentative _ (by simp))
  rw [_root_.StateSum.Graded.sum_fibre_label_sq hγ R.S (by simp),
    _root_.StateSum.Graded.sum_fibre_label_sq hγ R.S (by simp)] at h
  rw [← h, R.categoryDim_eq_sum]
  simp [labelsOfDegree]

end HQFT.StateSum.Reps

end
