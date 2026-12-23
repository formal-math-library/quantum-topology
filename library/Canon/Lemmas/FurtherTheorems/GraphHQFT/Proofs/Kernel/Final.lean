/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.OfFillings
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.Unique
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Extends
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.SurgeryValues
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.SurgeryTheory
import Canon.Lemmas.FurtherTheorems.GraphHQFT.SimpleSum
import Canon.FurtherTheorems.GraphHQFT.NeutralDimension

/-!
# The comparison of the graph HQFTs from one graph HQFT

A state sum theory is a surgery theory of the centre.  So a graph HQFT that extends it extends every
surgery theory, and it can be compared with itself.

## Main results

* `FurtherTheorems.GraphHQFT.exists_extends_iso_of_stateSum`: the comparison, if every state sum theory
  extends to a graph HQFT with the values of the surgery formula.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FurtherTheory

universe w w' v' v u

namespace FurtherTheorems.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- The dimension of the neutral component of a spherical category is the sum of the squares of the
dimensions of representatives of its simple objects. -/
theorem neutralDim_eq_sum {γ : Grading G C} {n : ℕ} {I : Fin n → C}
    (hI : γ.IsRepresentativeSimples k 1 I) :
    neutralDim k γ = ∑ i, StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 := by
  have : IsSpherical C := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
  have hd : ∀ Y : C, endScalar k (PivotalCategoryB.leftTrace (𝟙 Y)) *
      endScalar k (PivotalCategoryB.rightTrace (𝟙 Y)) = PivotalCategoryB.scalarDim k Y ^ 2 :=
    fun Y => by
      rw [← IsSpherical.leftTrace_eq_rightTrace, sq]
      rfl
  simp only [neutralDim, hd, StateSum.sphericalTrace_id]
  exact finsum_simple_eq_sum hI (fun Y => PivotalCategoryB.scalarDim k Y ^ 2) fun Y Z ⟨e⟩ => by
    rw [PivotalCategoryB.scalarDim_eq_of_iso k e]

/-- **The comparison of the graph HQFTs**, if every state sum theory extends to a graph HQFT over the
centre with the values of the surgery formula. -/
theorem exists_extends_iso_of_stateSum [IsAlgClosed k] {X : Type v'} [TopologicalSpace X] (x : X)
    (T : PointedEilenbergMacLaneOne G X x) (γ : Grading G C) (hγ : γ.IsGFusion k) (n : G → ℕ)
    (I : ∀ a, Fin (n a) → C) (hI : ∀ a, γ.IsRepresentativeSimples k a (I a))
    (hdim : neutralDim k γ ≠ 0)
    (hgraph :
      letI := Grading.GCentre.rightRigid γ
      letI := Grading.GCentre.pivotal γ
      haveI := hγ.isIdempotentComplete
      ∀ (hZ : IsAnomalyFree (Grading.Crossing.structure' hγ.anchor fun g A =>
          Grading.Crossing.ofAnchor (hγ.anchor g) A)) (H : HQFT.{0} X x 2 k),
        IsStateSumTheory (fun a i => ⟨I a i, (hI a).end_scalar i⟩) γ T.fundamentalGroupEquiv H →
        ∃ Y : FurtherTheorems.GraphHQFT (Grading.Crossing.structure' hγ.anchor fun g A =>
            Grading.Crossing.ofAnchor (hγ.anchor g) A) T.fundamentalGroupEquiv,
          Y.Extends H ∧ Y.HasSurgeryValues hZ) :
    ∃ (Z : BraidedGCrossed k G γ.GCentre) (_ : RightRigidCategory γ.GCentre)
      (_ : PivotalCategoryB γ.GCentre) (hZ : IsAnomalyFree Z),
      IsPivotalFunctor (Grading.GCentre.forget γ) ∧ IsGCentreConstruction γ Z ∧
      IsNeutralRank Z (neutralDim k γ) ∧
      (∃ H : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨I a i, (hI a).end_scalar i⟩) γ T.fundamentalGroupEquiv H) ∧
      (∃ H' : HQFT.{0} X x 2 k, IsSurgeryHQFT Z (neutralDim k γ) T.fundamentalGroupEquiv H') ∧
      ∀ H H' : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨I a i, (hI a).end_scalar i⟩) γ T.fundamentalGroupEquiv H →
        IsSurgeryHQFT Z (neutralDim k γ) T.fundamentalGroupEquiv H' →
        ∃ Y Y' : FurtherTheorems.GraphHQFT Z T.fundamentalGroupEquiv, Y.Extends H ∧ Y'.Extends H' ∧
          Y'.HasSurgeryValues hZ ∧ Nonempty (Y.Iso Y') := by
  have := hγ.isIdempotentComplete
  have := hγ.hasFiniteBiproducts
  have := T.isEilenbergMacLaneOne.1
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  rw [neutralDim_eq_sum (hI 1)] at hdim ⊢
  have hfill := fun (H : HQFT.{0} X x 2 k) hH =>
    isSurgeryHQFT_of_isStateSumTheory T hγ hI hdim (H := H) hH
  have hsurgery := fun H hH =>
    FurtherTheory.GraphHQFT.isSurgeryHQFT_of_fillings hdim (hfill H hH)
  obtain ⟨H₀, hH₀⟩ := exists_isStateSumTheory x T γ hγ n I hI hdim
  obtain ⟨-, hZ, -⟩ := hsurgery H₀ hH₀
  refine ⟨_, _, _, hZ, Grading.GCentre.isPivotalFunctor_forget γ,
    DefectTQFT.GCentre.isGCentreConstruction hγ.anchor _ hγ.unit_end
      (DefectTQFT.GCentre.nonempty_dimensionedObject hγ),
    (hfill H₀ hH₀).2.2.1, ⟨H₀, hH₀⟩, ⟨H₀, hsurgery H₀ hH₀⟩, fun H H' hH hH' => ?_⟩
  obtain ⟨Y, hY, hvalue⟩ := hgraph hZ H hH
  obtain ⟨f, hf⟩ := FurtherTheory.GraphHQFT.exists_hom_bijective_of_isSurgeryHQFT
    (hsurgery H hH) hH'
  exact ⟨Y, Y, hY, hY.of_hom f hf, hvalue,
    ⟨⟨fun M => .refl k _, fun _ _ => rfl, fun D y => by simp, fun _ _ _ => rfl⟩⟩⟩

end FurtherTheorems.GraphHQFT
