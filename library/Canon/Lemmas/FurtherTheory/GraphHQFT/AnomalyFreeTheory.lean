/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ForgetWeights
import Canon.Lemmas.FurtherNotions.GraphHQFT.SphereValue
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.ClosedValue

/-!
# The surgery theories that forget the extension data

A surgery theory with gluing anomaly whose maps do not depend on Lagrangian subspaces and weights
has `δ = 1`, and it is the surgery HQFT of an anomaly free category.

## Main results

* `DefectTQFT.isSurgeryExtendedHQFT_ofHQFT_iff`: the surgery theories with gluing anomaly that
  forget the extension data are the surgery HQFTs of anomaly free categories.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT
open FurtherTheory FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {H : HQFT.{0} X x 2 k} [PivotalCategoryB C] {D : k}

/-- A surgery theory, with the extension data forgotten. -/
theorem isSurgeryExtendedHQFT_of_isSurgeryHQFT (hC : S.IsGModular) (hD : IsNeutralRank S D)
    (h0 : D ≠ 0) (hH : IsSurgeryHQFT S D φ H) :
    IsSurgeryExtendedHQFT S D φ (ExtendedHQFT.ofHQFT H) := by
  obtain ⟨hX, hS, rfl, v, hspan, hpush, hunion, hclosed⟩ := hH
  refine ⟨hX, hC, hD, fun P hP => v P.toCobordism hP, fun M => ?_, ?_, ?_, ?_⟩
  · refine le_antisymm le_top ((hspan M.toXManifold).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨⟨P, 0⟩, hP, rfl⟩
  · exact fun W P hP Q hQ h => hpush W.toXCobordism P.toCobordism hP Q.toCobordism hQ h.1
  · rintro M N L U P hP P' hP' Q hQ ⟨⟨U₀, U₁, hi, hj, h⟩, -⟩
    obtain rfl := ColouredSurface.DisjointUnion.eq_ofXManifold hi hj
    exact hunion U.toDisjointUnion P.toCobordism hP P'.toCobordism hP' Q.toCobordism hQ ⟨U₀, h⟩
  · exact fun P hP Q T N J hJ =>
      (hclosed P.toCobordism hP Q T N J hJ).trans (surgeryValue_eq Q T hC hS h0 hD hJ).symm

/-- A surgery theory with anomaly that forgets the weights is one of an anomaly free category, for
its canonical rank. -/
theorem exists_canonicalRank_eq [IsAlgClosed k]
    (hE : IsSurgeryExtendedHQFT S D φ (ExtendedHQFT.ofHQFT H)) :
    ∃ hS : IsAnomalyFree S, hS.canonicalRank = D := by
  obtain ⟨-, hC, hD, v, -, hpush, -, hclosed⟩ := hE
  obtain ⟨N, J, hJ⟩ := hC.isModularGraded.isFusionGraded.exists_representativeSet
  let f : (Model.emptyX X x 2).XHomeomorph (SphereCobordism.xCobordism x).xBase₀ :=
    FieldTheoryResults.SurgeryHQFT.emptyHomeo _ _ inferInstance
      (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
  let P : GraphHQFT.Filling S φ (Model.emptyX X x 2) :=
    .ofXCobordism S φ (SphereCobordism.xCobordism x) f f
  have hP : P.graph.IsUpright := isUpright_ofXCobordism _
  have hval : ∀ n : ℤ, H.unitIso (Model.emptyX X x 2) inferInstance
      (v (M := ExtendedXSurface.empty X x) ⟨P, n⟩ hP) =
        (D / neutralGaussSum S (J 1) (hJ.mem 1) false) ^ n * D⁻¹ := fun n =>
    (hclosed ⟨P, n⟩ hP _ (PlainPresentation.sphere φ).drawing N J hJ).trans
      (surgeryValue_sphere hC hD hJ f n)
  have hI := hJ.isRepresentativeSimples 1
  have := S.grading.monoidalPreadditive
  have := hC.isModularGraded.isFusionGraded.linear
  have hmul := (GModular.sum_mul_sum_curl hC hI).1
  rw [← (isNeutralRank_iff_sum_sq hC.2.1 S D).1 hD _ _ hI] at hmul
  have h0 : D ≠ 0 := hD.ne_zero hC hJ
  have hm : neutralGaussSum S (J 1) hI.mem false = D := by
    have h₁ := (hval 0).symm.trans ((congrArg (H.unitIso (Model.emptyX X x 2) inferInstance)
      (vector_eq hpush P hP _ _ 0 1)).trans (hval 1))
    rw [zpow_zero, zpow_one] at h₁
    have h₂ := mul_right_cancel₀ (inv_ne_zero h0) h₁
    exact ((div_eq_one_iff_eq fun h => by simp [h] at h₂).1 h₂.symm).symm
  have hp : neutralGaussSum S (J 1) hI.mem true = D :=
    mul_right_cancel₀ h0 ((congrArg (_ * ·) hm.symm).trans (hmul.trans (sq D)))
  have hS : IsAnomalyFree S := ⟨hC.isModularGraded, fun hI' => by
    rw [neutralGaussSum_congr hI' hI, neutralGaussSum_congr hI' hI, hm, hp]⟩
  exact ⟨hS, (hS.neutralGaussSum_eq_canonicalRank hI true).symm.trans hp⟩

/-- The canonical rank of an anomaly free category is a square root of the dimension of its neutral
component. -/
theorem isNeutralRank_canonicalRank [IsAlgClosed k] [HasFiniteBiproducts C]
    (hS : IsAnomalyFree S) : IsNeutralRank S hS.canonicalRank := by
  have hC := hS.isModularGraded.isGModular
  have := S.grading.monoidalPreadditive
  have := hS.isModularGraded.isFusionGraded.linear
  exact (isNeutralRank_iff_sum_sq hC.2.1 S _).2 fun _ _ hI => (sq _).trans
    ((congrArg₂ (· * ·) (hS.neutralGaussSum_eq_canonicalRank hI true)
      (hS.neutralGaussSum_eq_canonicalRank hI false)).symm.trans
        (GModular.sum_mul_sum_curl hC hI).1)

/-- The canonical rank of an anomaly free category is not zero. -/
theorem canonicalRank_ne_zero [IsAlgClosed k] [HasFiniteBiproducts C] (hS : IsAnomalyFree S) :
    hS.canonicalRank ≠ 0 := by
  obtain ⟨_, _, hJ⟩ := hS.isModularGraded.isFusionGraded.exists_representativeSet
  exact (isNeutralRank_canonicalRank hS).ne_zero hS.isModularGraded.isGModular hJ

/-- **The surgery theories that forget the extension data are the anomaly free ones.** -/
theorem isSurgeryExtendedHQFT_ofHQFT_iff [IsAlgClosed k] [HasFiniteBiproducts C] :
    IsSurgeryExtendedHQFT S D φ (ExtendedHQFT.ofHQFT H) ↔ IsSurgeryHQFT S D φ H := by
  constructor
  · intro hE
    obtain ⟨hS, rfl⟩ := exists_canonicalRank_eq hE
    exact isSurgeryHQFT_of_isSurgeryExtendedHQFT hS (canonicalRank_ne_zero hS) hE
  · intro hH
    obtain ⟨-, hS, rfl, -⟩ := id hH
    exact isSurgeryExtendedHQFT_of_isSurgeryHQFT hS.isModularGraded.isGModular
      (isNeutralRank_canonicalRank hS) (canonicalRank_ne_zero hS) hH

end DefectTQFT

end
