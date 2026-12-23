/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Cobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Mapped
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Straight

/-!
# Coloured cobordisms made upright by turning coupons

## Main definitions

* `FurtherTheorems.GraphHQFT.GraphCobordism.straightened`: the coloured cobordism with the coupons
  that arcs pass upwards turned by half a turn.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Turn

variable {P : MappedGraph X x} {T : Fin P.graph.coupons → Bool}
  {hT : ∀ c, T c = true → ∀ top, (P.graph.legs c top).length = 1}

/-- A track of an end of an arc of the turned graph is one of the graph. -/
def backTip {p : (turnMapped P T hT).Point} {r : Fin P.graph.arcs × Bool}
    (γ : (turnMapped P T hT).TipTrack p r) : P.TipTrack (backPoint p) r :=
  γ.map backMap

theorem track_backTip {p : (turnMapped P T hT).Point} {r : Fin P.graph.arcs × Bool}
    (γ : (turnMapped P T hT).TipTrack p r) : (backTip γ).track = backTrack γ.track :=
  (quotientMap_trans backMap γ (.mk ((turnMapped P T hT).graph.copyPath (.inl r.1)
    (RibbonGraph.endPlace r.2) RibbonGraph.centre))).symm

/-- A map of a surface carries a class of paths to one off the turned graph if it carries it to one
off the graph. -/
theorem carries_backTip {M : Type} [TopologicalSpace M] {A : Set M} {i : M → P.space.W} {a b : A}
    {γ : Path.Homotopic.Quotient a b} {p : (turnMapped P T hT).Point}
    {r : Fin P.graph.arcs × Bool} {γ' : (turnMapped P T hT).TipTrack p r} (h : Carries i γ γ') :
    Carries i γ (backTip γ') := by
  obtain ⟨δ, δ', hδ, rfl, H⟩ := h
  exact ⟨δ, δ'.map backMap.continuous, hδ, rfl, H⟩

end Turn

/-- An identification with an end of a coloured graph is one with an end of the graph with turned
coupons. -/
def LabelledSurface.EndIso.straighten {M : LabelledSurface S φ} {P : ColouredMappedGraph S φ}
    {B : XManifold.{0} PUnit.{1} PUnit.unit 2} {i : B.M → P.space.W}
    {f : {m // i m ∉ P.graph.support} → X} {o : Bool} (E : M.EndIso P.colouring B i f o)
    (f' : {m // i m ∉ (FurtherTheorems.GraphHQFT.straighten P).graph.support} → X)
    (hf : ∀ m h h', f' ⟨m, h'⟩ = f ⟨m, h⟩) :
    M.EndIso (FurtherTheorems.GraphHQFT.straighten P).colouring B i f' o where
  toIso := E.toIso
  tip := E.tip
  tip_snd := E.tip_snd
  tile_eq := E.tile_eq
  map_eq m h := (hf _ (by
    rwa [← support_turn P.graph _ (length_of_upsideDown P.graph)]) h).trans (E.map_eq m _)
  colourIso γ h := eqToIso (congrArg P.colouring.colour (track_backTip γ).symm) ≪≫
    E.colourIso (backTip γ) (carries_backTip h)

namespace GraphCobordism

variable {M N : LabelledSurface S φ} (W : GraphCobordism M N) (g : W.Rep)

/-- The coloured cobordism with the coupons that arcs pass upwards turned by half a turn. -/
def straightened : GraphCobordism M N where
  toExactGraph := (FurtherTheorems.GraphHQFT.straighten (W.withMap g)).toExactGraph
  source := LabelledSurface.EndIso.straighten (P := W.withMap g) W.source _ fun m h _ =>
    g.2.1 ⟨m, h⟩
  target := LabelledSurface.EndIso.straighten (P := W.withMap g) W.target _ fun m h _ =>
    g.2.2 ⟨m, h⟩

/-- The map of the straightened cobordism. -/
def straightRep : (W.straightened g).Rep :=
  ⟨(FurtherTheorems.GraphHQFT.straighten (W.withMap g)).rep, fun _ => rfl, fun _ => rfl⟩

/-- All arcs pass a coupon in the same direction, upwards only if there is one on each base. -/
def IsStraight : Prop :=
  ∀ c, IsUprightAt W.graph c ∨ IsUpsideDown W.graph c

variable {W} in
theorem IsStraight.isUprightAt (h : W.IsStraight) (c) : IsUprightAt (W.straightened g).graph c :=
  (isUprightAt_turn W.graph c).2 (h c)

theorem withMap_straightRep : (W.straightened g).withMap (W.straightRep g) =
    FurtherTheorems.GraphHQFT.straighten (W.withMap g) :=
  rfl

end GraphCobordism

end FurtherTheorems.GraphHQFT

end
