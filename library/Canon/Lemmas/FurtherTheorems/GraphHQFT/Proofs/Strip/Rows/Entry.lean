/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.NeutralDimension
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Paths
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Closed
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.AllRows
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.LabelWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Marks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Natural
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.PairWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Sum

/-!
# The matrix of a graph in a closed manifold is its state sum

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.sum_eq`: the state sum of a plexus is that of the
  exterior of its graph, with two triangles on every sheet.
* `FurtherTheory.GraphHQFT.ColouredXGraph.IsStateSum.exists_entry_eq`: the entry of the matrix.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
open FurtherTheorems.GraphHQFT (Region)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}

/-- **The state sum of a plexus** is that of the exterior of its graph, with two triangles on every
sheet. -/
theorem PlexusPresentation.sum_eq {P : GGraph X x} (Q : PlexusPresentation P)
    {φ : FundamentalGroup.Concat X x ≃* G} (hΓ : ∀ c, ∃ top, P.graph.legs c top ≠ [])
    {η : ∀ q, Path (Q.map.1.1 q) x}
    (hη : ∀ v, (η ⟨Q.T.vertex v, Q.vertex_mem v⟩).Homotopic
      ((Path.refl x).cast (Q.map_vertex v) rfl))
    (hγ : γ.IsGFusion k) {n : G → ℕ} {I : ∀ a, Fin (n a) → C}
    (hI : ∀ a, γ.IsRepresentativeSimples k a (I a)) [Nonempty (Reps.ofFamily hγ n I hI).Label]
    (hc : PivotalCategoryB.categoryDim k (I 1) ≠ 0)
    (hS : IsGCentreConstruction γ S) {U : P.graph.Leg → γ.GCentre}
    {V : Fin P.graph.arcs → γ.GCentre}
    (g : P.graph.Leg → G) (ψ : ∀ l, signed (l.tip.2 != false) (V l.tip.1) ⟶
      (S.action.F (g l)⁻¹).obj (signed (l.tip.2 != false) (U l)))
    (f : ∀ d : Fin P.graph.coupons,
      tensorObj (fun i => signed (((P.graph.legs d false).get i).2 != false) (U ⟨d, false, i⟩)) ⟶
        tensorObj fun i => signed (((P.graph.legs d true).get i).2 != true) (U ⟨d, true, i⟩)) :
    (P.graph.region Q.map.1.1 η fun a : P.graph.Flank × Bool => sheetFace a.1 true a.2).sum φ
      (Reps.ofFamily hγ n I hI) (sheetWeight (Grading.GCentre.forget γ) U V (crossing hS g ψ) f
        (fun _ => true) (Reps.ofFamily hγ n I hI) fun a => sheetFace a.1 true a.2) =
      (PivotalCategoryB.categoryDim k (I 1))⁻¹ ^ Q.T.numVertices *
        ∑ᶠ c : Q.FaceColouring φ I, (∏ᶠ r, StateSum.sphericalTrace k (c.1 r) (𝟙 _)) *
          scalar hS g ψ f c := by
  have hκ : ∀ l (a : G) (A B : C) (h : A ⟶ B), γ.component a A → γ.component a B →
      h ▷ _ ≫ crossing hS g ψ l B = crossing hS g ψ l A ≫ _ ◁ h := fun l _ _ _ h hA hB =>
    FurtherTheorems.GraphHQFT.passBehind_natural hS (ψ l) hA hB h
  have hK : IsRowWeight (Reps.ofFamily hγ n I hI) (labelWeight (Reps.ofFamily hγ n I hI)
      (Grading.GCentre.forget γ) U V (crossing hS g ψ) f) :=
    isRowWeight_labelWeight ⟨fun _ _ _ _ => rfl, ofFamily_B'_eq hγ hI⟩ hγ hc _
      (fun r => (Q.exists_tip (r, true)).imp fun _ => congrArg Prod.fst) hκ f
  have hreg (η : ∀ q, Path (Q.map.1.1 q) x) : (P.graph.pairRegion η).IsRegular :=
    isRegular_region (fun _ => true) hΓ Q.map.1.1 η Q.boundary_eq
  obtain ⟨y, hy⟩ := exists_row (φ := φ) hγ hc hK hreg Q.exists_tip Q.exists_mark_eq
  obtain ⟨η', hη', h⟩ := Q.exists_sum_eq (φ := φ) hΓ hη hγ hI hc hS g ψ f y fun η => (hy η).1
  rw [← h]
  have h₁ : (P.graph.pairRegion η').sum φ (Reps.ofFamily hγ n I hI) (sheetWeight
        (Grading.GCentre.forget γ) U V (crossing hS g ψ) f (fun _ => true)
        (Reps.ofFamily hγ n I hI) fun a => sheetFace a.1 true a.2) =
      (P.graph.pairRegion η).sum φ (Reps.ofFamily hγ n I hI) (sheetWeight
        (Grading.GCentre.forget γ) U V (crossing hS g ψ) f (fun _ => true)
        (Reps.ofFamily hγ n I hI) fun a => sheetFace a.1 true a.2) :=
    Region.sum_withPath (hreg η) hγ hc (η := η') (fun q a l hq => (hη' a.1 _ _ q (hq.trans
      (congrArg (sheet a.1) (vertex_sum_corner true a.2 l)))).symm) (isWeight_sheetWeight ..)
  refine h₁.symm.trans (.trans (congrArg (Region.sum _ _ _) (funext₂ fun χ s =>
    (rowWeight_pairRow (η := η') (Grading.GCentre.forget γ) hκ χ s).symm))
      ((hy η').2.symm.trans (congrArg (Region.sum _ _ _) (funext₂ fun χ s => ?_))))
  exact congrArg (rowWeight _ U V _ f) (funext fun l => List.map_ofFn ..)

variable {T : PointedEilenbergMacLaneOne G X x} {P : ColouredXGraph S T.fundamentalGroupEquiv}

open scoped Manifold in
/-- **The entry of a graph in a closed manifold is its state sum**, for a choice that a presentation
gives. -/
theorem ColouredXGraph.IsStateSum.exists_entry_eq {Q : PlexusPresentation P.toXGraph}
    {hS : IsGCentreConstruction γ S} {n : G → ℕ} {I : ∀ a, Fin (n a) → C} {z : k}
    (h : P.IsStateSum Q hS I z) (hP : P.graph.IsTied)
    (hW : (𝓡∂ (2 + 1)).boundary P.space.W = ∅) {hγ : γ.IsGFusion k}
    {hI : ∀ a, γ.IsRepresentativeSimples k a (I a)} [Nonempty (Reps.ofFamily hγ n I hI).Label]
    (hR : IsStandard hS (Reps.ofFamily hγ n I hI))
    (a b : Frame (ColouredSurface.empty S T.fundamentalGroupEquiv)) :
    ∃ d : (P.toCobordism hW).Choice a b, ∀ j i,
      d.entry hS (Reps.ofFamily hγ n I hI) j i = z := by
  have := T.isEilenbergMacLaneOne.1
  obtain ⟨η, hη⟩ := exists_paths (x := x) Q.map.1.1
  have ht (e) : Path.Homotopic.Quotient.mk (η (P.graph.copy e)) =
      (GGraph.image Q.map (Q.track e)).symm := by
    have aux : ∀ {y y' : X} (α : Path.Homotopic.Quotient y y') (h : x = y) (h' : x = y'),
        α.cast h h' = .refl x →
          Path.Homotopic.Quotient.mk ((Path.refl x).cast h'.symm rfl) = (α.cast h rfl).symm := by
      rintro y y' α rfl rfl e
      rw [e]
      rfl
    obtain ⟨h, he⟩ := Q.track_map e
    rw [hη _ h.symm]
    exact aux _ _ h he
  have hdim : FurtherTheorems.GraphHQFT.neutralDim k γ = PivotalCategoryB.categoryDim k (I 1) :=
    (FurtherTheorems.GraphHQFT.neutralDim_eq_sum_sphericalTrace (hI 1)).trans
      ((Reps.ofFamily hγ n I hI).categoryDim_eq_sum 1).symm
  refine ⟨P.closedChoice hW Q.map ht (fun _ => true) a b, fun j i => ?_⟩
  rw [entry_closedChoice _ _ ht _ a b hS hR hP j i, h.eq_sum, hdim]
  exact Q.sum_eq hP (fun v => by rw [hη _ (Q.map_vertex v)]) hγ hI hR.categoryDim_ne_zero hS _ _ _

end FurtherTheory.GraphHQFT

end
