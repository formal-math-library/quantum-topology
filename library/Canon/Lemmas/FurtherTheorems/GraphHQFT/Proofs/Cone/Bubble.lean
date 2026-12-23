/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.PatternIdentities

/-!
# The bubble identity for representatives

A face is split into two parts and joined again, with all labels of the first part.  This multiplies
it by the dimension of the second part.

## Main results

* `HQFT.StateSum.Reps.sum_smul_sum_bubble`
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork

universe w w' v₁ u₁

noncomputable section

namespace HQFT.StateSum.Reps

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

/-- **The bubble identity.** -/
theorem sum_smul_sum_bubble (hγ : γ.IsGFusion k) (a b : R.Label) :
    ∑ c ∈ R.labelsOfDegree (b.1 * a.1⁻¹), R.weight c • ∑ n ∈ Finset.range (R.rank c b a),
      R.B c b a n ≫ R.B' c b a n = R.weight a • 𝟙 (R.obj b) := by
  classical
  let F : Finset G := {a.1, b.1, b.1 * a.1⁻¹}
  have hF := _root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F
  have hb := _root_.StateSum.Graded.tr_id_ne_zero hF hγ ⟨⟨b.1, by simp [F]⟩, b.2⟩
  have key := _root_.StateSum.Graded.sum_fibre_bubble' hF hγ (a := ⟨⟨a.1, by simp [F]⟩, a.2⟩)
    (b := ⟨⟨b.1, by simp [F]⟩, b.2⟩) rfl
    (_root_.StateSum.Graded.covers_label R.isRepresentative F (by simp [F]))
  rw [← _root_.StateSum.sphericalTrace_eq_scalarTraceForm] at hb key
  have hs : ∑ c ∈ R.labelsOfDegree (b.1 * a.1⁻¹), R.weight c * (R.rank c b a : k) =
      R.weight a * R.weight b := by
    refine Eq.trans ?_ key
    refine Finset.sum_bij' (fun c hc => ⟨⟨c.1, by simp [F, R.mem_labelsOfDegree.1 hc]⟩, c.2⟩)
      (fun c _ => ⟨c.1, c.2⟩) ?_ ?_ ?_ ?_ ?_
    · exact fun c hc => _root_.StateSum.Graded.mem_fibre.2 (R.mem_labelsOfDegree.1 hc)
    · intro c hc
      have h := (_root_.StateSum.Graded.mem_fibre (deg := _root_.StateSum.Graded.labelDeg F)).1 hc
      exact R.mem_labelsOfDegree.2 h
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  refine smul_right_injective _ (show R.weight b ≠ 0 from hb) ?_
  have h : ∀ c, R.weight b • ∑ n ∈ Finset.range (R.rank c b a), R.B c b a n ≫ R.B' c b a n =
      (R.rank c b a : k) • 𝟙 (R.obj b) := fun c => by
    rw [Finset.sum_range]
    exact _root_.StateSum.tr_id_smul_sum_comp (_root_.StateSum.sphericalTrace k)
      (hF.exists_smul_id_eq ⟨⟨b.1, by simp [F]⟩, b.2⟩) (R.isDualPair c b a)
  refine (Finset.smul_sum.trans (Finset.sum_congr rfl fun c _ => ?_)).trans
    ((Finset.sum_smul (f := fun c => R.weight c * (R.rank c b a : k)) (x := 𝟙 (R.obj b))).symm.trans
      ?_)
  · exact (smul_comm _ _ _).trans ((congrArg _ (h c)).trans (smul_smul _ _ _))
  · rw [hs, mul_comm]
    exact (smul_smul _ _ _).symm

end HQFT.StateSum.Reps

end
