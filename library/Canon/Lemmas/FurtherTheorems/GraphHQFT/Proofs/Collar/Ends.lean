/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Collar.Collapse
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Form

/-!
# The surfaces of a graph as its ends

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightCobordism.HasEnds`: the surfaces of an upright graph are ends of
  its manifold.
* `FurtherTheorems.GraphHQFT.CutBordism.inEnd`, `FurtherTheorems.GraphHQFT.CutBordism.outEnd`: the
  incoming and the outgoing surface of a graph with cut arcs as ends.
-/

open Set Function TensorCat HQFT RibbonGraphB CategoryTheory
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}

/-- **The surfaces are ends** of the manifold of an upright graph, the first one incoming and the
second one outgoing. -/
structure UprightCobordism.HasEnds (P : UprightCobordism M N) : Prop where
  isEnd_inl : IsEnd P.space M.toPointedClosedManifold false fun m => P.place (.inl m)
  isEnd_inr : IsEnd P.space N.toPointedClosedManifold true fun m => P.place (.inr m)

theorem LabelledSurface.hasEnds_cylinderGraph : M.cylinderGraph.HasEnds :=
  ⟨isEnd_incl₀, isEnd_incl₁⟩

theorem GraphCobordism.hasEnds_markedForm [RightRigidCategory B] {W : GraphCobordism M N}
    (h : ∀ c, IsUprightAt W.graph c) (g : W.Rep) :
    (markedForm h g).HasEnds where
  isEnd_inl := isEnd_incl₀.comp W.source.toDiffeomorph W.source.isPreserving
  isEnd_inr := isEnd_incl₁.comp W.target.toDiffeomorph W.target.isPreserving

theorem UprightBordism.Refinement.hasEnds {P' P : UprightBordism M N} (F : P'.Refinement P)
    (h : P.HasEnds) : P'.HasEnds where
  isEnd_inl := by
    have := h.isEnd_inl.map F.toDiffeomorph F.isPreserving
    rwa [show (F.toDiffeomorph ∘ fun m => P.place (.inl m)) = fun m => P'.place (.inl m) from
      funext fun m => F.place_eq _] at this
  isEnd_inr := by
    have := h.isEnd_inr.map F.toDiffeomorph F.isPreserving
    rwa [show (F.toDiffeomorph ∘ fun m => P.place (.inr m)) = fun m => P'.place (.inr m) from
      funext fun m => F.place_eq _] at this

namespace CutBordism

variable (P : CutBordism M N)

/-- The incoming surface as an end. -/
def inEnd (h : IsEnd P.space M.toPointedClosedManifold false fun m => P.place (.inl m)) :
    P.graph.MarkedEnd M.toTiledSurface false where
  incl m := P.place (.inl m)
  isEnd := h
  strand a := P.strandAt (.inl a)
  strand_mem a := P.strandAt_mem _
  end_eq a := (P.markEnd_eq (.inl a)).symm.trans (beq_false _).symm
  tile_eq a q hq := by
    have h := P.tile_eq (P.mark.symm (.inl a)) q hq
    rwa [P.mark.apply_symm_apply] at h
  exists_strand a ha e q hq := by
    rintro ⟨m, hm⟩
    have h := P.injective_place ((P.tile_eq (⟨a, ha⟩, e) q hq).trans hm.symm)
    obtain ⟨b, hb⟩ | ⟨b, hb⟩ : (∃ b, P.mark (⟨a, ha⟩, e) = .inl b) ∨
      ∃ b, P.mark (⟨a, ha⟩, e) = .inr b := by cases P.mark (⟨a, ha⟩, e) <;> simp
    · exact ⟨b, hb ▸ congrArg Subtype.val (P.strandAt_mark ⟨(a, e), fun _ => ha⟩ ha)⟩
    · rw [hb] at h
      exact (Sum.inr_ne_inl h).elim

/-- The outgoing surface as an end. -/
def outEnd (h : IsEnd P.space N.toPointedClosedManifold true fun m => P.place (.inr m)) :
    P.graph.MarkedEnd N.toTiledSurface true where
  incl m := P.place (.inr m)
  isEnd := h
  strand a := P.strandAt (.inr a)
  strand_mem a := P.strandAt_mem _
  end_eq a := (P.markEnd_eq (.inr a)).symm.trans (beq_true _).symm
  tile_eq a q hq := by
    have h := P.tile_eq (P.mark.symm (.inr a)) q hq
    rwa [P.mark.apply_symm_apply] at h
  exists_strand a ha e q hq := by
    rintro ⟨m, hm⟩
    have h := P.injective_place ((P.tile_eq (⟨a, ha⟩, e) q hq).trans hm.symm)
    obtain ⟨b, hb⟩ | ⟨b, hb⟩ : (∃ b, P.mark (⟨a, ha⟩, e) = .inl b) ∨
      ∃ b, P.mark (⟨a, ha⟩, e) = .inr b := by cases P.mark (⟨a, ha⟩, e) <;> simp
    · rw [hb] at h
      exact (Sum.inl_ne_inr h).elim
    · exact ⟨b, hb ▸ congrArg Subtype.val (P.strandAt_mark ⟨(a, e), fun _ => ha⟩ ha)⟩

end CutBordism

end FurtherTheorems.GraphHQFT

end
