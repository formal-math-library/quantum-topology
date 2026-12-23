/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bisection
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refined

/-!
# Graphs between surfaces with a bead on every arc

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightCobordism.bisected`: an upright graph between marked surfaces, with
  a bead on every arc.
* `FurtherTheorems.GraphHQFT.UprightBordism.bisected`: a coloured one between coloured surfaces.
* `FurtherTheorems.GraphHQFT.UprightBordism.bisectedRefinement`: it refines the coloured graph.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace UprightGraph.Bisection

variable {W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph W} (B : Γ.Bisection)

/-- The map off the graph with the beads. -/
def map (g : C(↥Γ.supportᶜ, X)) : C(↥B.graph.supportᶜ, X) :=
  g.comp (.inclusion (compl_subset_compl.2 B.support_subset))

theorem agree_map (g : C(↥Γ.supportᶜ, X)) : Refinement.Agree id (B.map g) g := by
  rintro ⟨w', h'⟩ ⟨w, h⟩ (rfl : w' = w)
  rfl

end UprightGraph.Bisection

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}

/-- **An upright graph between marked surfaces, with a bead on every arc.** -/
def UprightCobordism.bisected (P : UprightCobordism M N) (b : P.graph.Bisection) :
    UprightCobordism M N where
  space := P.space
  graph := b.graph
  map := b.map P.map
  place := P.place
  injective_place := P.injective_place
  range_place := P.range_place
  arcAt i := (P.arcAt i, markEnd i)
  tile_eq i q hq := (P.tile_eq i q hq).trans
    (congrArg (fun t => P.graph.arc _ (q.1, t, q.2)) (b.heights_level (_, markEnd i) _ _).symm)
  exists_arcAt r e hr := by
    obtain ⟨h, h', -⟩ := b.piece_free hr
    obtain ⟨i, hi, rfl⟩ := P.exists_arcAt r.1 e h'
    exact ⟨i, Prod.ext hi h.symm, rfl⟩
  map_inl m _ := P.map_inl m _
  map_inr m _ := P.map_inr m _

namespace UprightBordism

variable [PathConnectedSpace X] (P : UprightBordism M N) (b : P.graph.Bisection)

/-- **A coloured upright graph with a bead on every arc.** -/
def bisected : UprightBordism M N :=
  P.refined (Q := P.toUprightCobordism.bisected b) (j := .refl _ _ _) b.refinement (fun _ => rfl)
    (b.agree_map P.map) (fun _ => .mk (PathConnectedSpace.somePath _ _))
    (fun _ => .mk (PathConnectedSpace.somePath _ _)) fun _ => Iso.refl _

/-- It refines the coloured graph. -/
def bisectedRefinement : (P.bisected b).Refinement P :=
  P.refinedRefinement _ _ _ _ _ _ (P.space.orientation.isPreserving_id)

end UprightBordism

end FurtherTheorems.GraphHQFT

end
