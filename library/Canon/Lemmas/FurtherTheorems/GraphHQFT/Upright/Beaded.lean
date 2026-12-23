/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refined
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Stubs

/-!
# Graphs between surfaces with inserted coupons

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightCobordism.beaded`: an upright graph between marked surfaces, with
  inserted coupons.
* `FurtherTheorems.GraphHQFT.UprightBordism.withBeads`: a coloured one between coloured surfaces.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace UprightGraph.Beads

variable {W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph W} (B : Γ.Beads)

/-- The map off the graph with the coupons. -/
def map (g : C(↥Γ.supportᶜ, X)) : C(↥B.graph.supportᶜ, X) :=
  g.comp (.inclusion (compl_subset_compl.2 B.support_subset))

theorem agree_map (g : C(↥Γ.supportᶜ, X)) : Refinement.Agree id (B.map g) g := by
  rintro ⟨w', h'⟩ ⟨w, h⟩ (rfl : w' = w)
  rfl

end UprightGraph.Beads

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}

/-- **An upright graph between marked surfaces, with inserted coupons.** -/
def UprightCobordism.beaded (P : UprightCobordism M N) (b : P.graph.Beads) :
    UprightCobordism M N where
  space := P.space
  graph := b.graph
  map := b.map P.map
  place := P.place
  injective_place := P.injective_place
  range_place := P.range_place
  arcAt i := b.tip (P.arcAt i) (markEnd i)
  tile_eq i q hq := (P.tile_eq i q hq).trans
    (congrArg₂ (fun r t => P.graph.arc r (q.1, t, q.2)) (b.base_tip _ _).symm
      (b.pieceHeight_of_none (b.neighbour_tip _ _)).symm)
  exists_arcAt r e hr := by
    have h := not_or.1 (mt b.mem_range_leg.2 hr)
    obtain ⟨i, hi, rfl⟩ := P.exists_arcAt (b.base r) e h.1
    exact ⟨i, (congrArg (b.tip · _) hi).trans (b.tip_base (not_not.1 h.2)), rfl⟩
  map_inl m _ := P.map_inl m _
  map_inr m _ := P.map_inr m _

namespace UprightBordism

variable [PathConnectedSpace X] (P : UprightBordism M N) (b : P.graph.Beads)

/-- **A coloured upright graph with inserted coupons.** -/
def withBeads : UprightBordism M N :=
  P.refined (Q := P.toUprightCobordism.beaded b) (j := .refl _ _ _) b.refinement (fun _ => rfl)
    (b.agree_map P.map) (fun _ => .mk (PathConnectedSpace.somePath _ _))
    (fun _ => .mk (PathConnectedSpace.somePath _ _)) fun _ => Iso.refl _

/-- It refines the coloured graph. -/
def withBeadsRefinement : (P.withBeads b).Refinement P :=
  P.refinedRefinement _ _ _ _ _ _ (P.space.orientation.isPreserving_id)

end UprightBordism

end FurtherTheorems.GraphHQFT

end
