/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Cobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.StraightIso

/-!
# Ends of parts of coloured graphs with turned coupons

A coloured graph is part of a larger one, and an identification of an end with a coloured surface
extends to one of an end there.  Then it does so after the coupons that arcs pass upwards have been
turned in both graphs.

## Main results

* `FurtherTheorems.GraphHQFT.LabelledSurface.EndIso.Extends.straighten`: the
  identifications.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open FurtherTheory.GraphHQFT hiding tensorObj

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P Q : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  {F : GGraph.IsPart P.rep Q.rep j arc coupon} (Φ : F.ColouringIso P.colouring Q.colouring)

/-- The isomorphisms for equal base points are compatible with equalities of tracks. -/
theorem eqToIso_trans_partIso_one {q : Q.Point} {r' : Fin Q.graph.arcs}
    {γ' δ' : Q.Track q (.inl r')} {p : P.Point} {r : Fin P.graph.arcs} {γ δ : P.Track p (.inl r)}
    (h' : γ' = δ') (h : γ = δ) (hr ha ha') {Z : C} (e : P.colouring.colour δ ≅ Z) :
    eqToIso (congrArg Q.colouring.colour h') ≪≫ Φ.iso δ' δ hr 1 ha' ≪≫ S.action.unitIso.app _ ≪≫
        e = Φ.iso γ' γ hr 1 ha ≪≫ S.action.unitIso.app _ ≪≫
          eqToIso (congrArg P.colouring.colour h) ≪≫ e := by
  subst h h'
  rw [eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.refl_trans]

variable {Φ}

/-- **An identification of an end that extends to a larger graph** does so when the coupons are
turned. -/
theorem LabelledSurface.EndIso.Extends.straighten
    {Φ' : (isPart_straighten F).ColouringIso (FurtherTheorems.GraphHQFT.straighten P).colouring
      (FurtherTheorems.GraphHQFT.straighten Q).colouring}
    (hΦ : IsStraightened Φ Φ') {M L : LabelledSurface S φ}
    {B B' : XManifold.{0} PUnit.{1} PUnit.unit 2}
    {i : B.M → P.space.W} {i' : B'.M → Q.space.W} {f : {m // i m ∉ P.graph.support} → X}
    {f' : {m // i' m ∉ Q.graph.support} → X} {o : Bool} {E : M.EndIso P.colouring B i f o}
    {E' : L.EndIso Q.colouring B' i' f' o} {e : M.M → L.M} (h : E.Extends E' e Φ) (g hg g' hg') :
    (E.straighten g hg).Extends (E'.straighten g' hg') e Φ' := by
  refine ⟨h.1, fun {a b} hab hc {p r} γ hγ {p' r'} γ' hγ' hr h₁ => ?_⟩
  obtain ⟨h₂, h₃⟩ := hΦ γ'.track γ.track hr 1 h₁
  have h₄ : GGraph.DiffersBy φ Q.rep P.rep (backTip γ').track (backTip γ).track 1 :=
    (congrArg₂ (GGraph.DiffersBy φ Q.rep P.rep · · 1) (track_backTip γ').symm
      (track_backTip γ).symm).mp h₂
  have key := h.2 hab hc (backTip γ) (carries_backTip hγ) (backTip γ') (carries_backTip hγ') hr h₄
  refine (congrArg (eqToIso _ ≪≫ ·) key).trans ?_
  refine (eqToIso_trans_partIso_one Φ (track_backTip γ').symm (track_backTip γ).symm hr h₂ h₄
    _).trans ?_
  rw [h₃]
  exact congrArg (Φ.iso _ _ hr 1 h₂ ≪≫ S.action.unitIso.app _ ≪≫ ·) (Iso.trans_assoc _ _ _).symm

end FurtherTheorems.GraphHQFT

end
