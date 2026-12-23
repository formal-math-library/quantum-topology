/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Cobordism.Tracks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.CountEnds

/-!
# The coupons that are inserted where coloured cobordisms are glued

An arc of the first cobordism meets one of the second in a marked point of the surface between them,
and a coupon is inserted there.  It carries the isomorphism of the colours of both arcs through the
colour of the marked point.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsSeen`: the isomorphisms of the colours of the arcs on a base of a coupon
  are given by an arc of a part.
* `FurtherTheorems.GraphHQFT.IsJoin`: a coupon joins the arcs of two parts.

## Main results

* `FurtherTheorems.GraphHQFT.GraphCobordism.isJoin`: an inserted coupon joins the arcs that meet there.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Join

variable {P₀ P₁ Q : GGraph X x} {g₀ : P₀.mapClass.Rep} {g₁ : P₁.mapClass.Rep} {h : Q.mapClass.Rep}
  {j₀ : P₀.space.W → Q.space.W} {arc₀ : Fin P₀.graph.arcs → Fin Q.graph.arcs}
  {coupon₀ : Fin P₀.graph.coupons → Fin Q.graph.coupons}
  {j₁ : P₁.space.W → Q.space.W} {arc₁ : Fin P₁.graph.arcs → Fin Q.graph.arcs}
  {coupon₁ : Fin P₁.graph.coupons → Fin Q.graph.coupons} {F₀ : GGraph.IsPart g₀ h j₀ arc₀ coupon₀}
  {F₁ : GGraph.IsPart g₁ h j₁ arc₁ coupon₁} {u₀ : Colouring S φ P₀} {u₁ : Colouring S φ P₁}
  {v : Colouring S φ Q} {q : Q.Point} {c : Fin Q.graph.coupons} {Z : C}

/-- On the base `e` of a coupon with the track `γ'` the isomorphisms `E` of the colours of the arcs
with the object `Z`, moved by `b`, are given by the isomorphism `m` of `Z` with the colour of the
track `γ` of an arc of a part. -/
def IsSeen (w : F₀.ColouringIso u₀ v) (γ' : Q.Track q (.inr c)) {b : G}
    (E : ∀ top i, v.colour (GGraph.leg γ' top i) ≅ (S.action.F b).obj Z) {p : P₀.Point}
    {r : Fin P₀.graph.arcs} {γ : P₀.Track p (.inl r)} (m : u₀.colour γ ≅ Z) (e : Bool) : Prop :=
  ∀ top, top = e → ∀ i, ∃ (hr : ((Q.graph.legs c top).get i).1 = arc₀ r)
    (hb : GGraph.DiffersBy φ h g₀ (GGraph.leg γ' top i) γ b),
      E top i = w.iso (GGraph.leg γ' top i) γ hr b hb ≪≫ (S.action.F b).mapIso m

/-- A coupon with the track `γ'` carries the isomorphism of the colours of its arcs through an
object with which the isomorphisms `E` compare them. -/
def IsThrough (γ' : Q.Track q (.inr c)) (E : ∀ top i, v.colour (GGraph.leg γ' top i) ≅ Z) : Prop :=
  ∃ (hl : (Q.graph.legs c false).length = (Q.graph.legs c true).length)
    (hε : ∀ i, (((Q.graph.legs c false).get i).2 != false) =
      (((Q.graph.legs c true).get (i.cast hl)).2 != true)),
    v.hom γ' = (tensorIso (𝟭 C) hl fun i =>
      signedIso (𝟭 C) (E false i ≪≫ (E true (i.cast hl)).symm) (hε i)).hom

/-- **A coupon joins** an arc of a part, which is attached to its base `e`, to an arc of another
part: it carries the isomorphism of their colours through the object `Z`. -/
def IsJoin (w₀ : F₀.ColouringIso u₀ v) (w₁ : F₁.ColouringIso u₁ v) (γ' : Q.Track q (.inr c))
    {p₀ : P₀.Point} {r₀ : Fin P₀.graph.arcs} {γ₀ : P₀.Track p₀ (.inl r₀)} (m₀ : u₀.colour γ₀ ≅ Z)
    {p₁ : P₁.Point} {r₁ : Fin P₁.graph.arcs} {γ₁ : P₁.Track p₁ (.inl r₁)} (m₁ : u₁.colour γ₁ ≅ Z)
    (e : Bool) : Prop :=
  ∃ (b : G) (E : ∀ top i, v.colour (GGraph.leg γ' top i) ≅ (S.action.F b).obj Z),
    IsSeen w₀ γ' E m₀ e ∧ IsSeen w₁ γ' E m₁ (!e) ∧ IsThrough γ' E

end Join

namespace GraphCobordism

variable {M N L : LabelledSurface S φ} {W₀ : GraphCobordism M N} {W₁ : GraphCobordism N L}
  {W : GraphCobordism M L} {f : W₀.bare.xBase₁.XHomeomorph W₁.bare.xBase₀}
  (F : ExactGraph.Gluing W₀.toExactGraph W₁.toExactGraph W.toExactGraph f)
  (hf : ∀ m, f.toDiffeomorph (W₀.target.toDiffeomorph m) = W₁.source.toDiffeomorph m)

include hf in
/-- The arcs at a marked point of the surface between both cobordisms meet. -/
theorem mark_tip (n : Fin N.marks) : F.mark (W₀.target.tip n) = W₁.source.tip n := by
  have hq : ((1 / 2, 0) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
  refine Subtype.ext (W₁.graph.injective_tip ?_)
  refine (F.framing_eq (W₀.target.tip n) _ 0 (by norm_num)
    (W₀.target.tile_eq n (1 / 2, 0) hq)).symm.trans ?_
  exact (congrArg W₁.space.incl₀ (hf _)).trans (W₁.source.tile_eq n (1 / 2, 0) hq)

include hf in
/-- The chosen track of a marked point gives one path in the surface between both cobordisms. -/
theorem carries_tipTrack {n : Fin N.marks} {p : N.Point} (τ : N.Track p n) :
    GGraph.Carries f (W₀.target.tipTrack W₀.isEnd₁ τ) (W₁.source.tipTrack W₁.isEnd₀ τ) := by
  induction τ using Path.Homotopic.Quotient.ind with | mk τ =>
  exact ⟨_, _, rfl, rfl, fun s => ⟨W₀.target.toDiffeomorph (τ s).1, rfl, congrArg _ (hf _)⟩⟩

theorem differsBy_source_tipTrack {n : Fin N.marks} {p : N.Point} (τ : N.Track p n) {q : W.Point}
    {w : ↥W.graph.supportᶜ} {γ : Path.Homotopic.Quotient q.1 w} {b : G}
    (hb : GGraph.DiffersBy φ F.g.1 F.g₀.1 γ (W₀.target.tipTrack W₀.isEnd₁ τ) b) :
    GGraph.DiffersBy φ F.g.1 F.g₁.1 γ (W₁.source.tipTrack W₁.isEnd₀ τ) b := by
  induction τ using Path.Homotopic.Quotient.ind with | mk τ =>
  exact GGraph.DiffersBy.congr hb fun s =>
    (map_source F.g₁ (τ s)).trans (map_target F.g₀ (τ s)).symm

include hf in
/-- **The coupon that is inserted at a marked point** carries the isomorphism of the colours of the
arcs that meet there through the colour of the point. -/
theorem isJoin
    (hF : ∀ {a b} {p₀ : W₀.Point} (γ₀ : W₀.TipTrack p₀ b.1) (h₀ : Carries _ (N.track a).2 γ₀)
      {p₁ : W₁.Point} (γ₁ : W₁.TipTrack p₁ (F.mark b).1) (h₁ : Carries _ (N.track a).2 γ₁)
      (h : GGraph.Carries f γ₀ γ₁), F.markIso b γ₀ γ₁ h =
        W₀.target.colourIso γ₀ h₀ ≪≫ (W₁.source.colourIso γ₁ h₁).symm)
    (n : Fin N.marks) {q : W.Point} (γ : W.Track q (.inr (F.join (W₀.target.tip n)))) :
    IsJoin F.colouringIso₀ F.colouringIso₁ γ (W₀.markIso (.inr n)) (W₁.markIso (.inl n)) false := by
  have h₀ : GGraph.DiffersBy φ F.g.1 F.g₀.1 γ (W₀.target.tipTrack W₀.isEnd₁ (N.track n).2) _ :=
    ⟨(F.isPart₀.2.2.2 _ _ (F.join_eq (W₀.target.tip n) (z := 1) (by norm_num))).symm, rfl⟩
  have key : ∀ {a'} (_ : F.mark (W₀.target.tip n) = a') {p₁ : W₁.Point}
      (γ₁ : W₁.TipTrack p₁ a'.1) (hc : Carries _ (N.track n).2 γ₁)
      (_ : GGraph.Carries f (W₀.target.tipTrack W₀.isEnd₁ (N.track n).2) γ₁) {b : G}
      (_ : GGraph.DiffersBy φ F.g.1 F.g₀.1 γ (W₀.target.tipTrack W₀.isEnd₁ (N.track n).2) b)
      (_ : GGraph.DiffersBy φ F.g.1 F.g₁.1 γ γ₁ b),
      IsJoin F.colouringIso₀ F.colouringIso₁ γ (W₀.markIso (.inr n)) (W₁.source.colourIso γ₁ hc)
        false := by
    rintro _ rfl p₁ γ₁ hc hX b h₀ h₁
    have ht := W₀.target.tile_eq n (1 / 2, 1) ⟨by norm_num, by norm_num⟩
    have d₀ := F.isPart₀.differsBy_leg_of_mem F.isClosedEmbedding₀ (F.legs_join₀ _) (fun t ht =>
      F.join_mem₀ _ t (by rwa [uIcc_comm, uIcc_of_le (by norm_num [level])] at ht) 1 (by norm_num))
      (F.join_eq _ (by norm_num)) h₀
    have d₁ := F.isPart₁.differsBy_leg_of_mem F.isClosedEmbedding₁ (F.legs_join₁ _) (fun t ht =>
      F.join_mem₁ _ t (by rwa [uIcc_of_le (by norm_num [level])] at ht) 1 (by norm_num))
      ((F.join_eq _ (by norm_num)).trans ((congrArg F.j₀ ht).symm.trans ((F.glue _).trans
        (congrArg F.j₁ (F.framing_eq _ _ 1 (by norm_num) ht))))) h₁
    have hr : ∀ {top} {t : Fin W.graph.arcs × Bool},
        W.graph.legs (F.join (W₀.target.tip n)) top = [t] →
          ∀ i, (W.graph.legs (F.join (W₀.target.tip n)) top).get i = t := fun hl i =>
      List.mem_singleton.1 ((congrArg (_ ∈ ·) hl).mp (List.get_mem _ i))
    let E : ∀ top i, W.colouring.colour (GGraph.leg γ top i) ≅ (S.action.F b).obj (N.colour n) :=
      Bool.rec (fun i => F.colouringIso₀.iso (GGraph.leg γ false i) _
          (congrArg Prod.fst (hr (F.legs_join₀ _) i)) b (d₀ i) ≪≫
            (S.action.F b).mapIso (W₀.markIso (.inr n)))
        fun i => F.colouringIso₁.iso (GGraph.leg γ true i) _
          (congrArg Prod.fst (hr (F.legs_join₁ _) i)) b (d₁ i) ≪≫
            (S.action.F b).mapIso (W₁.source.colourIso γ₁ hc)
    refine ⟨b, E, ?_, ?_, (congrArg List.length (F.legs_join₀ _)).trans
      (congrArg List.length (F.legs_join₁ _)).symm, fun i => ?_, (F.hom_join γ hX d₀ d₁).trans ?_⟩
    · rintro _ rfl i
      exact ⟨_, _, rfl⟩
    · rintro _ rfl i
      exact ⟨_, _, rfl⟩
    · have he : ∀ e, (e != false) = ((!e) != true) := by decide
      exact (congrArg (fun t => t.2 != false) (hr (F.legs_join₀ _) i)).trans ((he _).trans
        ((congrArg (· != true) (F.mark_snd _)).symm.trans
          (congrArg (fun t => t.2 != true) (hr (F.legs_join₁ _) _)).symm))
    · refine congrArg (fun s => (tensorIso (𝟭 C) _ s).hom) (funext fun i => congrArg
        (signedIso (𝟭 C) · _) ?_)
      rw [hF _ (W₀.target.carries_tipTrack W₀.isEnd₁ _) _ hc]
      ext
      simp [E, markIso]
  exact key (mark_tip F hf n) _ (W₁.source.carries_tipTrack W₁.isEnd₀ _)
    (carries_tipTrack hf _) h₀ (differsBy_source_tipTrack F _ h₀)

end GraphCobordism

end FurtherTheorems.GraphHQFT

end
