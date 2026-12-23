/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Theory
import Canon.Lemmas.DefectTQFT.GModular.Anomaly
import Canon.Lemmas.DefectTQFT.HQFT.NeutralRank
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Modular
import Canon.Lemmas.FurtherTheory.GraphHQFT.SpherePresentation

/-!
# The surgery formula with anomaly for the sphere

## Main results

* `DefectTQFT.IsNeutralRank.ne_zero`: a rank of the neutral component is not zero.
* `DefectTQFT.surgeryValue_sphere`: the sphere of weight `n` has the value `δ ^ n D⁻¹`.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT FurtherTheory FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  [PivotalCategoryB C] {D : k} {N : G → ℕ} {J : ∀ a, Fin (N a) → C}

/-- A rank of the neutral component of a `G`-modular category is not zero. -/
theorem IsNeutralRank.ne_zero [IsAlgClosed k] (hC : S.IsGModular) (hD : IsNeutralRank S D)
    (hJ : S.grading.IsRepresentativeSet k N J) : D ≠ 0 := by
  have := S.grading.monoidalPreadditive
  have := hC.isModularGraded.isFusionGraded.linear
  have h := (GModular.sum_mul_sum_curl hC (hJ.isRepresentativeSimples 1)).2
  rw [← (isNeutralRank_iff_sum_sq hC.2.1 S D).1 hD _ _ (hJ.isRepresentativeSimples 1)] at h
  exact pow_ne_zero_iff two_ne_zero |>.1 h

/-- The sphere of weight `n` has the value `δ ^ n D⁻¹`. -/
theorem surgeryValue_sphere (hC : S.IsGModular) (hD : IsNeutralRank S D)
    (hJ : S.grading.IsRepresentativeSet k N J) (f) (n : ℤ) :
    ExtendedColouredXGraph.surgeryValue
      ⟨.ofXCobordism S φ (SphereCobordism.xCobordism x) f f, n⟩ _
      (PlainPresentation.sphere φ).drawing hC ⟨D, hD⟩ hJ =
        (D / neutralGaussSum S (J 1) (hJ.mem 1) false) ^ n * D⁻¹ := by
  have hσ : ExtendedColouredXGraph.signature
      (PlainPresentation.sphere φ (x := x)).toSurgeryPresentation = 0 :=
    have : IsEmpty (Fin (PlainPresentation.sphere φ (x := x)).toSurgeryPresentation.components) :=
      inferInstanceAs (IsEmpty (Fin 0))
    Matrix.signature_of_isEmpty _
  refine congrArg₂ (· * ·) (congrArg (_ ^ ·) ((congrArg (n - ·) hσ).trans (sub_zero n))) ?_
  exact (congrArg₂ (· * ·) (zpow_neg_one D) (colourSum_sphere φ _ hJ)).trans (mul_one _)

end DefectTQFT

end
