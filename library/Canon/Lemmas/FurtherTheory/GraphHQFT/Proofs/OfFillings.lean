/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Modular
import Canon.Lemmas.FurtherTheory.GraphHQFT.ForgetWeights
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.SurgeryTheory

/-!
# The surgery HQFT from its vectors on fillings

A theory with vectors for the fillings in the sense of `FieldTheoryResults.SurgeryHQFT.Filling` has vectors
for coloured `G`-graphs: it is a surgery theory with gluing anomaly that forgets the weights.

## Main results

* `FurtherTheory.GraphHQFT.isSurgeryHQFT_of_fillings`: such a theory is the surgery HQFT.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT ShortProofs.SurgeryHQFT

universe w w' v' v u

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {H : HQFT.{0} X x 2 k} {D : k}

/-- **A theory with vectors for the fillings is the surgery HQFT.** -/
theorem isSurgeryHQFT_of_fillings (hD : D ≠ 0)
    (h : FieldTheoryResults.SurgeryHQFT.IsSurgeryHQFT S D φ H) : DefectTQFT.IsSurgeryHQFT S D φ H := by
  obtain ⟨hX, hmod, hrk, hΔ, v, hspan, hpush, hunion, hclosed⟩ := h
  have hS : IsAnomalyFree S :=
    ⟨hmod.isModularGraded, fun hI => (hΔ _ _ hI).1.trans (hΔ _ _ hI).2.symm⟩
  obtain rfl : hS.canonicalRank = D := by
    obtain ⟨N, J, hJ⟩ := hS.isModularGraded.isFusionGraded.exists_representativeSet
    exact (hS.neutralGaussSum_eq_canonicalRank (hJ.isRepresentativeSimples 1) true).symm.trans
      (hΔ _ _ (hJ.isRepresentativeSimples 1)).1
  refine isSurgeryHQFT_of_isSurgeryExtendedHQFT hS hD (isSurgeryExtendedHQFT_of_byInputs
    ⟨hX, hmod, hrk, fun P => v P.toFilling, fun M => ?_, ?_, ?_, ?_⟩)
  · refine le_antisymm le_top ((hspan M.toXManifold).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, e, rfl⟩
    exact ⟨⟨P, _, isLagrangianB_map e M.isLagrangian, 0⟩, ⟨e, rfl⟩, rfl⟩
  · intro P W Q f g e F he hF hm _
    exact hpush P.toFilling W.toXCobordism Q.toFilling f.toXHomeomorph g e.toXHomeomorph F he hF hm
  · intro P P' Q D₀ D₁ F F' hi hj hc _
    exact hunion P.toFilling P'.toFilling Q.toFilling D₀ D₁.toDisjointUnion F F' hi hj hc
  · intro P h hc Q N R hR
    refine ((hclosed P.toFilling h hc).2 Q N R hR).trans ?_
    rw [ExtendedFilling.presentedValue, (hΔ (N 1) (R 1) (hR 1)).2, div_self hD, one_zpow, one_mul]

end FurtherTheory.GraphHQFT
