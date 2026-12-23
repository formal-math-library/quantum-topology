/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Straight

/-!
# The colours of parts of straightened graphs

## Main definitions

* `FurtherTheorems.GraphHQFT.IsStraightened`: the isomorphisms of the colours of a part of a
  straightened graph are those of the part of the graph.

## Main results

* `FurtherTheorems.GraphHQFT.exists_colouringIso_straighten`: the colouring of a part of a graph is
  that of the graph after the coupons of both have been turned, with the same isomorphisms.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P Q : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}

/-- The isomorphisms `w'` of the colours of a part of a straightened graph **are those** of the part
of the graph, `w`, for the same tracks. -/
def IsStraightened {F : GGraph.IsPart P.rep Q.rep j arc coupon}
    (w : F.ColouringIso P.colouring Q.colouring)
    (w' : (isPart_straighten F).ColouringIso (straighten P).colouring (straighten Q).colouring) :
    Prop :=
  ∀ {q : (straighten Q).Point} {r'} (γ' : (straighten Q).Track q (.inl r'))
    {p : (straighten P).Point} {r} (γ : (straighten P).Track p (.inl r)) (hr : r' = arc r)
    (a : G) (ha : GGraph.DiffersBy φ (straighten Q).rep (straighten P).rep γ' γ a),
    ∃ ha' : GGraph.DiffersBy φ Q.rep P.rep (backTrack γ') (backTrack γ) a,
      w'.iso γ' γ hr a ha = w.iso (backTrack γ') (backTrack γ) hr a ha'

/-- **The colouring of a part of a straightened graph**, with the isomorphisms of the colours of the
part of the graph, for the same tracks. -/
theorem exists_colouringIso_straighten (F : GGraph.IsPart P.rep Q.rep j arc coupon)
    (w : F.ColouringIso P.colouring Q.colouring) :
    ∃ w', IsStraightened w w' := by
  have key (T) (hT : T = upsideDown Q.graph ∘ coupon) (h)
      (F' : GGraph.IsPart (turnMapped P.toMappedGraph T fun c hc t => (h c hc t).1).rep
        (straighten Q).rep j arc coupon) :
      ∃ w' : F'.ColouringIso (turnColouring P.colouring h) (straighten Q).colouring,
        ∀ {q : (straighten Q).Point} {r'} (γ' : (straighten Q).Track q (.inl r'))
          {p : (turnMapped P.toMappedGraph T fun c hc t => (h c hc t).1).Point} {r}
          (γ : (turnMapped P.toMappedGraph T fun c hc t => (h c hc t).1).Track p (.inl r))
          (hr : r' = arc r) (a : G) (ha : GGraph.DiffersBy φ (straighten Q).rep
            (turnMapped P.toMappedGraph T fun c hc t => (h c hc t).1).rep γ' γ a),
          ∃ ha' : GGraph.DiffersBy φ Q.rep P.rep (backTrack γ') (backTrack γ) a,
            w'.iso γ' γ hr a ha = w.iso (backTrack γ') (backTrack γ) hr a ha' := by
    subst hT
    exact ⟨colouringIso_turn (T := upsideDown Q.graph) F w h fun _ => isUpsideDown_of_eq Q.graph,
      fun γ' _ _ γ hr a ha => ⟨differsBy_back ha, rfl⟩⟩
  exact key _ (upsideDown_eq F) (fun _ => isUpsideDown_of_eq P.graph) (isPart_straighten F)

end FurtherTheorems.GraphHQFT
