/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Closed
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Theory
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Erase.Independence
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.FrameExists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.ClosedBordism

/-!
# State sums of fillings in closed manifolds

A filling of a surface without points is a coloured graph in a closed manifold. The state sum of the
exterior of this graph, with any splittings of the colours, is the surgery formula.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.exists_value_ofFilling`
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT HQFT
open HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre CenterInduction
open FurtherProofs.HQFTComparison CategoryTheory.PivotalCategoryB FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.ColouredCutGraph

attribute [local instance] leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} [PathConnectedSpace X] {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C]
  [HasFiniteBiproducts C] [IsAlgClosed k]
  {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ} [Nonempty R.Label]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {P : Filling (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A) φ}

/-- **The state sum of a filling without surface is the surgery formula**, for all splittings. -/
theorem exists_value_ofFilling (hc : categoryDim k (R.S 1) ≠ 0) (hM : IsEmpty P.surface.M)
    (Q : SurgeryPresentation P) (N : G → ℕ) (J : ∀ a, Fin (N a) → γ.GCentre)
    (hJ : ∀ a, (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A).grading.IsRepresentativeSimples k a (J a)) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    ∃ (T : Type) (_ : IsEmpty T) (f : T → C(stdSimplex ℝ (Fin 3), P.bare.W))
      (η : ∀ q, Path ((ofFilling P).map q) x) (m : (ofFilling P).CutSlits R),
      (∀ v, (η ⟨(ofFilling P).graph.corner v, (ofFilling P).graph.corner_mem v⟩).Homotopic
        ((ofFilling P).colouring.cornerPath v)) ∧ ((ofFilling P).region f η).IsRegular ∧
      ∀ σ, (ofFilling P).value σ m f η (fun _ _ => 1) =
        Q.value (categoryDim k (R.S 1)) N J fun a => (hJ a).mem := by
  classical
  let M : LabelledSurface (Crossing.structure' hγ.anchor fun g A =>
    Crossing.ofAnchor (hγ.anchor g) A) φ := .ofXManifold _ _ (Model.emptyX X x 2)
  have hM' : IsEmpty M.M := inferInstanceAs (IsEmpty PEmpty)
  obtain ⟨f⟩ := nonempty_frame hc M
  have hf : IsEmpty f.Tri := ⟨fun t => hM'.false (f.tri t stdSimplex.barycenter)⟩
  obtain ⟨D, hD⟩ := exists_matOf_ofFilling hM' hM' hc hM f f Q N J hJ
  let B := CutBordism.ofFilling hM' hM' P hM
  let i : f.State := ⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩,
    fun a => a.elim0⟩
  have key : ∀ E : B.Choice f f, B.matOf E i i = B.value E.split (B.slits i.2 i.2)
      (Sum.elim (B.inTri f) (B.outTri f)) E.path fun _ _ => 1 := fun E => by
    let _ := Fintype.ofFinite f.Tri
    refine (congrArg₂ (· * ·) i.1.norm_of_isEmpty (congrArg (B.value _ _ _ _)
      (funext₂ fun χ s => ?_))).trans (one_mul _)
    exact (congrArg₂ (· * ·) (Region.frozen_of_isEmpty _ _ _ _ _)
      (Region.frozen_of_isEmpty _ _ _ _ _)).trans (one_mul 1)
  refine ⟨f.Tri ⊕ f.Tri, inferInstance, Sum.elim (B.inTri f) (B.outTri f), D.path,
    B.slits i.2 i.2, D.path_corner, B.isRegular_region f f D.path, fun σ => ?_⟩
  let D' : B.Choice f f := ⟨σ, D.path, D.path_inl, D.path_inr, D.path_corner⟩
  exact (key D').symm.trans ((congrFun₂
    (CutBordism.matOf_eq_of_refinement hc (.refl _) (.refl _) D D') i i).trans (hD i i))

end FurtherTheorems.GraphHQFT.ColouredCutGraph

end
