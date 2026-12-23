/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutEntry
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Cuttable
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Matrix

/-!
# The matrix of a composite

The matrix of a composite of coloured cobordisms is the product of the matrices of both parts.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.mat_eq`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {L M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism L M} {P' : ColouredCobordism M N} {Q : ColouredCobordism L N}

/-- **The matrix of a composite** is the product of those of both parts. -/
theorem Composite.mat_eq {hS : IsGCentreConstruction γ S} {R : Reps k γ} [Nonempty R.Label]
    (hR : IsStandard hS R) (D : P.Composite P' Q) (hP : P.graph.IsTied) (hP' : P'.graph.IsTied)
    (a : Frame L) (b : Frame M) (c : Frame N) :
    Q.mat hS R a c = P'.mat hS R b c * P.mat hS R a b := by
  obtain ⟨P₁, P₁', Q₁, D₁, A, A', B, h, h', hQ, ha, hb, hb', hc, ha', hc', hA, hA', hB, hD⟩ :=
    D.exists_isCut a b c
  obtain ⟨d, d', e, he⟩ := hD.exists_entry_eq D₁ hR (h.isTied hP) (h'.isTied hP') ha hb hb' hc ha'
    hc' hA hA' hB
  ext l i
  rw [ColouredCobordism.mat_eq hR (D.isTied hP hP') ⟨Q₁, hQ, ha', hc', e⟩, he, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg₂ _
    (ColouredCobordism.mat_eq hR hP' ⟨P₁', h', hb', hc, d'⟩ l j).symm
    (ColouredCobordism.mat_eq hR hP ⟨P₁, h, ha, hb, d⟩ j i).symm

end FurtherTheory.GraphHQFT.ColouredCobordism

end
