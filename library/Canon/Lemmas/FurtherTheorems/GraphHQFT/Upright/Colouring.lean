/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Along
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Graph

/-!
# Colourings of upright graphs

An upright graph with a map on its complement is coloured along one track of every arc and coupon.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.degree`, `UprightGraph.elem`: the degree of an arc along a
  track, and the element by which the tracks of a coupon and of one of its arcs differ.
* `FurtherTheorems.GraphHQFT.UprightGraph.Colouring`: colourings.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB FurtherTheory.GraphHQFT
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {W : HQFT.Cobordism.{0} 2} (Γ : UprightGraph W)

/-- The place of an arc on a base of a coupon. -/
def port (a : Γ.Slot) : I :=
  ⟨portPlace (Γ.size a.1) a.2 (1 / 2), RibbonGraph.portPlace_mem a.2 (by norm_num)⟩

theorem couponFront_port (top : Bool) (a : Γ.Slot) :
    Γ.couponFront a.1 (Γ.port a, unitLevel top) = Γ.front (Γ.leg top a) (unitLevel !top) :=
  Subtype.ext (Γ.arc_level top a (by norm_num) (by norm_num)).symm

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {g : C(↥Γ.supportᶜ, X)}

variable (g) in
/-- The class of paths, in the target, from the middle of the parallel copy of a coupon to the start
of the copy of one of its arcs. -/
def legClass (top : Bool) (a : Γ.Slot) :
    Path.Homotopic.Quotient (g (Γ.couponFront a.1 (unitHalf, unitHalf)))
      (g (Γ.front (Γ.leg top a) 1)) :=
  (along (g.comp (Γ.couponFront a.1)) (s := (unitHalf, unitHalf)) (t := (Γ.port a, unitLevel top))
    rfl (congrArg g (Γ.couponFront_port top a))).trans
      (along (g.comp (Γ.front (Γ.leg top a))) (s := unitLevel !top) (t := 1) rfl rfl)

/-- An arc at the bottom of a coupon starts there. -/
theorem legClass_false (a : Γ.Slot) : Γ.legClass g false a = along (g.comp (Γ.couponFront a.1))
    (s := (unitHalf, unitHalf)) (t := (Γ.port a, unitLevel false)) rfl
      (congrArg g (Γ.couponFront_port false a)) :=
  (congrArg (Path.Homotopic.Quotient.trans _) (along_self (κ := g.comp (Γ.front (Γ.leg false a)))
    (s := 1) rfl rfl)).trans (Path.Homotopic.Quotient.trans_refl _)

variable {Γ}

/-- The element by which the track `τ` of a coupon, led to one of its arcs, differs from the track
`ρ` of this arc. -/
def elem {top : Bool} {a : Γ.Slot}
    (τ : Path.Homotopic.Quotient x (g (Γ.couponFront a.1 (unitHalf, unitHalf))))
    (ρ : Path.Homotopic.Quotient x (g (Γ.front (Γ.leg top a) 1))) : G :=
  between φ τ (Γ.legClass g top a) ρ

/-- The degree of an arc along a track. -/
def degree {r : Γ.Arc} (ρ : Path.Homotopic.Quotient x (g (Γ.front r 1))) : G :=
  between φ ρ (((along (g.comp (Γ.front r)) (s := 1) (t := unitHalf) rfl rfl).trans
    ((Path.Homotopic.Quotient.mk (Γ.meridian r)).map g)).trans
      (along (g.comp (Γ.front r)) (s := unitHalf) (t := 1) rfl rfl)) ρ

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- The object of a base of a coupon, for given tracks and colours. -/
def base (ρ : ∀ r, Path.Homotopic.Quotient x (g (Γ.front r 1))) (U : Γ.Arc → C) {c : Γ.Coupon}
    (τ : Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf)))) (top : Bool) : C :=
  tensorObj fun i : Fin (Γ.size c) =>
    (S.action.F (elem φ (a := ⟨c, i⟩) τ (ρ (Γ.leg top ⟨c, i⟩)))).obj (U (Γ.leg top ⟨c, i⟩))

variable (Γ g) in
/-- A **colouring** of an upright graph with the map `g` on its complement: a track in the target
and a colour of every arc, and a track and a morphism of every coupon. -/
structure Colouring where
  /-- The track of an arc. -/
  track : ∀ r, Path.Homotopic.Quotient x (g (Γ.front r 1))
  /-- The track of a coupon. -/
  couponTrack : ∀ c, Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf)))
  /-- The colour of an arc along its track. -/
  colour : Γ.Arc → C
  colour_mem : ∀ r, S.grading.component (degree φ (track r)) (colour r)
  /-- The morphism of a coupon along its track. -/
  hom : ∀ c, base φ S track colour (couponTrack c) false ⟶
    base φ S track colour (couponTrack c) true

end FurtherTheorems.GraphHQFT.UprightGraph

end
