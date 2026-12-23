/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.RowHom
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.ClosedBordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.ClosedReading
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Cobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Unturned
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Form

/-!
# Coloured graphs in closed manifolds

The state sum of a coloured graph in a closed manifold is the surgery formula.

## Main definitions

* `FurtherTheorems.GraphHQFT.refinementOfFilling`: the filling that is read from a coloured graph in a
  closed manifold refines it.

## Main results

* `FurtherTheorems.GraphHQFT.exists_matOf_eq_value`: the matrix of a refinement is the surgery formula.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT HQFT
open HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre CenterInduction
open FurtherProofs.HQFTComparison FurtherTheory
open FurtherTheory.GraphHQFT hiding tensorObj tensorIso
open CategoryTheory.PivotalCategoryB
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

section Refinement

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface S φ} (hM : IsEmpty M.M) (hN : IsEmpty N.M) {W : GraphCobordism M N}
  (h : ∀ c, IsUprightAt W.graph c) {g : W.Rep} (r : (W.withMap g).Reading)
  (hW : (W.withMap g).IsFilling) (hs : IsEmpty (r.toFilling hW).surface.M)

/-- The filling that is read from a coloured graph in a closed manifold refines the graph. -/
def refinementOfFilling :
    (CutBordism.ofFilling hM hN (r.toFilling hW) hs).upright.Refinement (W.form h r) :=
  have := isEmpty_marks hM hN
  have : IsEmpty (M.M ⊕ N.M) := isEmpty_sum.2 ⟨hM, hN⟩
  { toDiffeomorph := .refl _ _ _
    isPreserving := ManifoldOrientation.isPreserving_id _
    place_eq m := isEmptyElim m
    refines := refinementByInputs hW.2 h
    agree := agree_byInputs r hW h
    colouringIso := colouringIsoByInputs r hW h
    compIso_colourIso i := isEmptyElim i }

end Refinement

attribute [local instance] leftDualPairing summandPairing Grading.GCentre.rightRigid
  Grading.GCentre.pivotal

variable [PathConnectedSpace X] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C]
  [HasFiniteBiproducts C] [IsAlgClosed k]
  {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ} [Nonempty R.Label]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface
    (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A) φ}
  (hM : IsEmpty M.M) (hN : IsEmpty N.M)

include hM hN in
/-- **A coloured graph in a closed manifold** has a refinement whose matrix is the surgery formula.
It refines the graph with turned coupons, which is the same one. -/
theorem exists_matOf_eq_value {W : GraphCobordism M N} (hW : W.graph.IsUpright)
    (Q : FurtherTheory.GraphHQFT.SurgeryPresentation W.toXGraph) (E : Q.Drawing φ)
    (hS : IsAnomalyFree (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A))
    (hc : categoryDim k (R.S 1) ≠ 0) (hr : hS.canonicalRank = categoryDim k (R.S 1))
    {n : G → ℕ} {J : ∀ a, Fin (n a) → γ.GCentre}
    (hJ : (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A).grading.IsRepresentativeSet k n J)
    (f : Frame M R) (g : Frame N R) :
    ∃ (h : W.IsStraight) (e : W.Rep) (r : ((W.straightened e).withMap (W.straightRep e)).Reading)
      (B : CutBordism M N) (D : B.Choice f g),
      Nonempty (B.upright.Refinement ((W.straightened e).form (h.isUprightAt e) r)) ∧
        ∀ j i, B.matOf D j i = Q.value (P := ⟨W.toXGraph, W.colouring⟩) E hS hJ := by
  have h₀ : IsEmpty W.space.base₀.M :=
    ⟨fun m => hM.false (W.source.toDiffeomorph.symm m)⟩
  have h₁ : IsEmpty W.space.base₁.M :=
    ⟨fun m => hN.false (W.target.toDiffeomorph.symm m)⟩
  have h : W.IsStraight := fun c => .inl (isUprightAt_of_isUpright hW c)
  let e : W.Rep := ⟨Q.map, fun m => (h₀.false m.1).elim, fun m => (h₁.false m.1).elim⟩
  have hP : (W.withMap e).IsFilling := ⟨h₀, hW⟩
  obtain ⟨⟨A, hA⟩, T, hT⟩ := MappedGraph.exists_paths (P := (W.withMap e).toMappedGraph)
    (fun r => MappedGraph.image (E.tracks (.inl r)).2)
    fun c => MappedGraph.image (E.tracks (.inr c)).2
  let r : (W.withMap e).Reading := .ofTracks (t := E.tracks) hA hT
  obtain ⟨D, hD⟩ := exists_matOf_ofFilling hM hN (P := r.toFilling hP) hc h₁ f g
    (PlainPresentation.byInputs (P := ⟨W.toXGraph, W.colouring⟩) (E.toPlainPresentation hW)
      hP hA hT) n J hJ.isRepresentativeSimples
  have he : (W.straightened e).withMap (W.straightRep e) = W.withMap e :=
    straighten_eq _ fun c => (isUprightAt_of_isUpright hW c).not_isUpsideDown
  obtain ⟨r', hP', hs, D', hD'⟩ : ∃ (r' : ((W.straightened e).withMap (W.straightRep e)).Reading)
      (hP' : ((W.straightened e).withMap (W.straightRep e)).IsFilling)
      (hs : IsEmpty (r'.toFilling hP').surface.M)
      (D' : (CutBordism.ofFilling hM hN (r'.toFilling hP') hs).Choice f g), ∀ j i,
        (CutBordism.ofFilling hM hN (r'.toFilling hP') hs).matOf D' j i =
          Q.value (P := ⟨W.toXGraph, W.colouring⟩) E hS hJ := by
    rw [he]
    exact ⟨r, hP, h₁, D, fun j i => (hD j i).trans
      ((E.value_byInputs (P := ⟨W.toXGraph, W.colouring⟩) hP hA hT _
        hS.isModularGraded.isGRibbon hJ).trans (by rw [← hr]; rfl))⟩
  exact ⟨h, e, r', _, D', ⟨refinementOfFilling hM hN (h.isUprightAt e) r' hP' hs⟩, hD'⟩

end FurtherTheorems.GraphHQFT

end
