/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedValue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Comparison
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SpanPositive

/-!
# State sum theories are surgery theories of the constructed centre

The comparison of the state sum and surgery theories gives some crossed structure on the centre.  A
graph HQFT is built over the structure of the anchors, so the surgery theory of this one is needed.

## Main results

* `FurtherTheorems.GraphHQFT.isSurgeryHQFT_of_isStateSumTheory`: every state sum theory of the category
  is the surgery theory of its centre.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.Grading HQFT
open HQFT.StateSum DefectTQFT DefectTQFT.SurgeryHQFT FurtherProofs.HQFTComparison
open FieldTheoryResults.SurgeryHQFT (nonempty_surgeryPresentation)

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {x : X} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C] [HasFiniteBiproducts C]

/-- **Every state sum theory of the category is the surgery theory of its centre**, with `dim C₁` as
the square root of the dimension. -/
theorem isSurgeryHQFT_of_isStateSumTheory (T : PointedEilenbergMacLaneOne G X x) {γ : Grading G C}
    (hγ : γ.IsGFusion k) {n : G → ℕ} {I : ∀ a, Fin (n a) → C}
    (hI : ∀ a, γ.IsRepresentativeSimples k a (I a))
    (hdim : ∑ i, StateSum.sphericalTrace k (I 1 i) (𝟙 _) ^ 2 ≠ 0) {H : HQFT.{0} X x 2 k}
    (hH : IsStateSumTheory (fun a i => ⟨I a i, (hI a).end_scalar i⟩) γ T.fundamentalGroupEquiv H) :
    letI := GCentre.rightRigid γ
    letI := GCentre.pivotal γ
    FieldTheoryResults.SurgeryHQFT.IsSurgeryHQFT
      (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A)
      (∑ i, StateSum.sphericalTrace k (I 1 i) (𝟙 _) ^ 2) T.fundamentalGroupEquiv H := by
  classical
  let _ := GCentre.rightRigid γ
  let _ := GCentre.pivotal γ
  have : PathConnectedSpace X := T.isEilenbergMacLaneOne.1
  have : IsSpherical C := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
  set R := Reps.ofFamily hγ n I hI
  have hc : PivotalCategoryB.categoryDim k (R.S 1) =
      ∑ i, StateSum.sphericalTrace k (I 1 i) (𝟙 _) ^ 2 := R.categoryDim_eq_sum 1
  have hc0 : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0 := hc ▸ hdim
  have : Nonempty R.Label := by
    by_contra h
    exact hdim (Finset.sum_eq_zero fun i _ => absurd ⟨⟨1, i⟩⟩ h)
  let L := transportLaws_ofFamily.{0} T.fundamentalGroupEquiv hγ n I hI fun m J hJ =>
    sum_sphericalTrace_sq_eq (hI 1) hJ ▸ hdim
  let U := unionLaws.{0} T.fundamentalGroupEquiv R
  obtain ⟨f, hf⟩ := hH.exists_hom_kernel (hγ := hγ) (hS := hI) L U
  obtain ⟨dec, hspan⟩ := exists_dec_span_rimRelated x T γ hγ n I hI hdim
  have hrim := isNaturalRim_graphRim hγ R dec (φ := T.fundamentalGroupEquiv)
  have hd := hdim
  simp only [StateSum.sphericalTrace_id] at hc hd ⊢
  rw [← hc]
  refine (HasRelatedVectors.comap f hf (hasRelatedVectors_of_rim L U hrim
    (nonempty_exteriorSystem_graphRim hγ R dec) (hspan L U) (RimRelated.glue hγ hI hrim hc0 L U)
    (RimRelated.union hrim hγ hc0 L U) (RimRelated.split hrim hγ hc0 L U) fun P h hP =>
      ⟨nonempty_surgeryPresentation P h hP, fun E c Q N J hJ =>
        vector_eq_value hc0 E h c Q N J hJ⟩)).isSurgeryHQFT T.isEilenbergMacLaneOne
          (isGModular_gCentre hγ (hI 1) hd _) ?_ fun N J hJ => ?_
  all_goals rw [hc]
  · exact isNeutralRank_gCentre hγ (hI 1) hd _ fun _ _ => Iff.rfl
  · exact ⟨neutralGaussSum_gCentre hγ (hI 1) hd _ hJ true,
      neutralGaussSum_gCentre hγ (hI 1) hd _ hJ false⟩

end FurtherTheorems.GraphHQFT

end
