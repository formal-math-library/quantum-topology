/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Cobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Empty
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Form
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.MarkFrame

/-!
# Cobordisms without graph as upright graphs

## Main definitions

* `FurtherTheorems.GraphHQFT.CutBordism.refinementOfXCobordism`: a cobordism without graph as a graph
  with cut arcs refines the upright graph of the coloured cobordism with turned coupons.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT TensorCat.Grading
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} (W : XCobordism.{0} X x 2) {M N : XManifold.{0} X x 2}
  (e₀ : M.XHomeomorph W.xBase₀) (e₁ : N.XHomeomorph W.xBase₁)

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C}

/-- The map of a cobordism without graph. -/
def GraphCobordism.repOfXCobordism :
    (GraphCobordism.ofXCobordism (S := S) (φ := φ) W e₀ e₁).Rep :=
  ⟨⟨⟨W.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩, by
    rintro ⟨p, hp'⟩ ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | hp)
    exacts [W.xBase₀.charMap_basepoint m hm, W.xBase₁.charMap_basepoint m hm, hp.elim]⟩, rfl⟩,
      fun _ => rfl, fun _ => rfl⟩

end

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {S : BraidedGCrossed k G γ.GCentre} [RightRigidCategory γ.GCentre]

/-- **A cobordism without graph** as a graph with cut arcs refines its upright graph with turned
coupons. -/
def CutBordism.refinementOfXCobordism
    (h : ∀ c, IsUprightAt ((GraphCobordism.ofXCobordism (S := S) (φ := φ) W e₀ e₁).straightened
      (GraphCobordism.repOfXCobordism W e₀ e₁)).graph c)
    (r : (((GraphCobordism.ofXCobordism (S := S) (φ := φ) W e₀ e₁).straightened
      (GraphCobordism.repOfXCobordism W e₀ e₁)).withMap (GraphCobordism.straightRep _ _)).Reading) :
    (CutBordism.ofXCobordism φ S W e₀ e₁).upright.Refinement (GraphCobordism.form h r) :=
  have : IsEmpty (CutBordism.ofXCobordism φ S W e₀ e₁).upright.graph.Arc := ⟨fun r => r.1.1.1.elim0⟩
  have : IsEmpty (GraphCobordism.form h r).graph.Arc := ⟨fun r => Fin.elim0 r⟩
  .ofIsEmpty (.refl _ _ _) W.orientation.isPreserving_id (fun m => by rcases m with m | m <;> rfl)
    fun _ _ h => congrArg W.charMap h

end FurtherTheorems.GraphHQFT

end
