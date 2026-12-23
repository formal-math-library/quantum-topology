/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Cobordism.Joins
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Refinement
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.StraightIso

/-!
# Turned coupons that join the arcs of two parts

A coupon that is inserted where an arc crosses a surface upwards is turned by half a turn.  It still
joins the arcs of both sides, which have exchanged the bases.

## Main results

* `FurtherTheorems.GraphHQFT.IsJoin.turn`: the turned coupon joins the same arcs.
* `FurtherTheorems.GraphHQFT.GraphCobordism.isJoin_straightened`: the coupons that are inserted where
  coloured cobordisms are glued, after the turns.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Seen

variable {P Q : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  {F : GGraph.IsPart P.rep Q.rep j arc coupon} {w : F.ColouringIso P.colouring Q.colouring}
  {w' : (isPart_straighten F).ColouringIso (straighten P).colouring (straighten Q).colouring}

/-- Classes of paths that differ by an element off the graphs do so off the straightened graphs. -/
theorem differsBy_straighten {q : (straighten Q).Point} {y' : ↥(straighten Q).graph.supportᶜ}
    {γ' : Path.Homotopic.Quotient q.1 y'} {p : (straighten P).Point}
    {y : ↥(straighten P).graph.supportᶜ} {γ : Path.Homotopic.Quotient p.1 y} {a : G}
    (h : GGraph.DiffersBy φ Q.rep P.rep (q := backPoint q) (p := backPoint p) (γ'.map backMap)
      (γ.map backMap) a) :
    GGraph.DiffersBy φ (straighten Q).rep (straighten P).rep γ' γ a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, Eq.trans ?_ he⟩
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  induction γ' using Path.Homotopic.Quotient.ind with | mk γ' =>
  rfl

/-- The isomorphisms at a turned coupon are those of the same part, from the other base. -/
theorem IsSeen.turn (hw : IsStraightened w w') {q : (straighten Q).Point}
    {c : Fin Q.graph.coupons} {γ' : (straighten Q).Track q (.inr c)} {Z : C} {b : G}
    {E : ∀ top i, Q.colouring.colour (GGraph.leg (backCoupon γ') top i) ≅ (S.action.F b).obj Z}
    {p : (straighten P).Point} {r : Fin P.graph.arcs} {γ : (straighten P).Track p (.inl r)}
    {γ₀ : P.Track (backPoint p) (.inl r)} (hγ : backTrack γ = γ₀) {m : P.colouring.colour γ₀ ≅ Z}
    {e : Bool} (H : IsSeen w (backCoupon γ') E m e) :
    IsSeen w' γ' (fun top i => eqToIso (congrArg Q.colouring.colour (backTrack_leg γ' top i)) ≪≫
      E (upsideDown Q.graph c ^^ top) i) (γ := γ) (eqToIso (congrArg P.colouring.colour hγ) ≪≫ m)
        (upsideDown Q.graph c ^^ e) := by
  subst hγ
  intro top ht i
  obtain ⟨hr, hb, hE⟩ := H (upsideDown Q.graph c ^^ top)
    (by rw [ht, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]) i
  have key : ∀ {δ' : Q.Track (backPoint q) (.inl ((Q.graph.legs c _).get i).1)}
      (h : backTrack (GGraph.leg γ' top i) = δ') (hb : GGraph.DiffersBy φ Q.rep P.rep δ' _ b),
      ∃ ha, eqToIso (congrArg Q.colouring.colour h) ≪≫ w.iso δ' (backTrack γ) hr b hb ≪≫
          (S.action.F b).mapIso m =
        w'.iso (GGraph.leg γ' top i) γ hr b ha ≪≫ (S.action.F b).mapIso m := by
    rintro _ rfl hb
    obtain ⟨_, h⟩ := hw (GGraph.leg γ' top i) γ hr b (differsBy_straighten hb)
    exact ⟨_, (Iso.refl_trans _).trans (congrArg (· ≪≫ _) h.symm)⟩
  obtain ⟨ha, h⟩ := key (backTrack_leg γ' top i) hb
  refine ⟨hr, ha, (congrArg (_ ≪≫ ·) hE).trans (h.trans ?_)⟩
  exact congrArg (fun m => _ ≪≫ (S.action.F b).mapIso m) (Iso.refl_trans m).symm

end Seen

/-- The turned coupon carries the isomorphism through the same object. -/
theorem IsThrough.turn {Q : ColouredMappedGraph S φ} {q : (straighten Q).Point}
    {c : Fin Q.graph.coupons} {γ' : (straighten Q).Track q (.inr c)} {Z : C}
    {E : ∀ top i, Q.colouring.colour (GGraph.leg (backCoupon γ') top i) ≅ Z}
    (H : IsThrough (backCoupon γ') E) :
    IsThrough (v := (straighten Q).colouring) γ' fun top i =>
      eqToIso (congrArg Q.colouring.colour (backTrack_leg γ' top i)) ≪≫
        E (upsideDown Q.graph c ^^ top) i := by
  obtain ⟨hl, hε, hu⟩ := H
  have hl' : ∀ b, (Q.graph.legs c (b ^^ false)).length = (Q.graph.legs c (b ^^ true)).length := by
    rintro (_ | _)
    exacts [hl, hl.symm]
  have hε' : ∀ b (i : Fin (Q.graph.legs c (b ^^ false)).length),
      (((Q.graph.legs c (b ^^ false)).get i).2 != false) =
        (((Q.graph.legs c (b ^^ true)).get (i.cast (hl' b))).2 != true) := by
    rintro (_ | _) i
    · exact hε i
    · have key : ∀ e e', (e != false) = (e' != true) → (e' != false) = (e != true) := by decide
      exact key _ _ (hε (i.cast hl.symm))
  refine ⟨hl' _, hε' _, (hom_turnColouring Q.colouring (fun _ => isUpsideDown_of_eq Q.graph) γ' hl
    hε _ hu (hl' _) (hε' _)).trans (congrArg (fun f => (signedTensorIso (𝟭 C) _ _ f).hom)
      (funext fun i => ?_))⟩
  have key : ∀ {A A' B B' : C} (a : A ≅ A') (b : B ≅ B') (x : A' ≅ Z) (y : B' ≅ Z),
      a ≪≫ (x ≪≫ y.symm) ≪≫ b.symm = (a ≪≫ x) ≪≫ (b ≪≫ y).symm := fun a b x y => by
    ext
    simp
  rw [Refinement.turnIso_trans_symm (X := legColour Q.colouring.toPrecolouring (backCoupon γ')) hl]
  exact key _ (eqToIso (congrArg Q.colouring.colour (backTrack_leg γ' true _))) _ _

/-- **A turned coupon joins the same arcs.** -/
theorem IsJoin.turn {P₀ P₁ Q : ColouredMappedGraph S φ} {j₀ : P₀.space.W → Q.space.W}
    {arc₀ : Fin P₀.graph.arcs → Fin Q.graph.arcs}
    {coupon₀ : Fin P₀.graph.coupons → Fin Q.graph.coupons} {j₁ : P₁.space.W → Q.space.W}
    {arc₁ : Fin P₁.graph.arcs → Fin Q.graph.arcs}
    {coupon₁ : Fin P₁.graph.coupons → Fin Q.graph.coupons}
    {F₀ : GGraph.IsPart P₀.rep Q.rep j₀ arc₀ coupon₀}
    {F₁ : GGraph.IsPart P₁.rep Q.rep j₁ arc₁ coupon₁}
    {w₀ : F₀.ColouringIso P₀.colouring Q.colouring} {w₁ : F₁.ColouringIso P₁.colouring Q.colouring}
    {w₀' : (isPart_straighten F₀).ColouringIso (straighten P₀).colouring (straighten Q).colouring}
    {w₁' : (isPart_straighten F₁).ColouringIso (straighten P₁).colouring (straighten Q).colouring}
    (hw₀ : IsStraightened w₀ w₀') (hw₁ : IsStraightened w₁ w₁') {q : (straighten Q).Point}
    {c : Fin Q.graph.coupons} {γ' : (straighten Q).Track q (.inr c)} {Z : C}
    {p₀ : (straighten P₀).Point} {r₀ : Fin P₀.graph.arcs} {γ₀ : (straighten P₀).Track p₀ (.inl r₀)}
    {δ₀ : P₀.Track (backPoint p₀) (.inl r₀)} (h₀ : backTrack γ₀ = δ₀)
    {m₀ : P₀.colouring.colour δ₀ ≅ Z} {p₁ : (straighten P₁).Point} {r₁ : Fin P₁.graph.arcs}
    {γ₁ : (straighten P₁).Track p₁ (.inl r₁)} {δ₁ : P₁.Track (backPoint p₁) (.inl r₁)}
    (h₁ : backTrack γ₁ = δ₁) {m₁ : P₁.colouring.colour δ₁ ≅ Z} {e : Bool}
    (H : IsJoin w₀ w₁ (backCoupon γ') m₀ m₁ e) :
    IsJoin w₀' w₁' γ' (γ₀ := γ₀) (eqToIso (congrArg P₀.colouring.colour h₀) ≪≫ m₀) (γ₁ := γ₁)
      (eqToIso (congrArg P₁.colouring.colour h₁) ≪≫ m₁) (upsideDown Q.graph c ^^ e) := by
  obtain ⟨b, E, H₀, H₁, h⟩ := H
  refine ⟨b, _, H₀.turn hw₀ h₀, ?_, h.turn⟩
  rw [← Bool.xor_not]
  exact H₁.turn hw₁ h₁

/-- The isomorphism of the colours of a marked point for an end of a straightened graph. -/
theorem LabelledSurface.EndIso.exists_colourIso_straighten {M : LabelledSurface S φ}
    {P : ColouredMappedGraph S φ} {B : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2}
    {i : B.M → P.space.W} {f : {m // i m ∉ P.graph.support} → X} {o : Bool}
    (E : M.EndIso P.colouring B i f o)
    (f' : {m // i m ∉ (FurtherTheorems.GraphHQFT.straighten P).graph.support} → X)
    (hf : ∀ m h h', f' ⟨m, h'⟩ = f ⟨m, h⟩) (hi : IsEnd P.toGGraph B i)
    (hi' : IsEnd (FurtherTheorems.GraphHQFT.straighten P).toGGraph B i) (a : Fin M.marks) :
    ∃ h : backTrack ((E.straighten f' hf).tipTrack hi' (M.track a).2).track =
        (E.tipTrack hi (M.track a).2).track,
      (E.straighten f' hf).colourIso _ ((E.straighten f' hf).carries_tipTrack hi' (M.track a).2) =
        eqToIso (congrArg P.colouring.colour h) ≪≫ E.colourIso _ (E.carries_tipTrack hi _) := by
  have h₁ : ∀ {p : M.Point} (τ : M.Track p a),
      backTip ((E.straighten f' hf).tipTrack hi' τ) = E.tipTrack hi τ := fun τ => by
    induction τ using Path.Homotopic.Quotient.ind
    rfl
  have h₂ : ∀ {γ} (_ : backTip ((E.straighten f' hf).tipTrack hi' (M.track a).2) = γ)
      (hγ : Carries (i ∘ E.toDiffeomorph) (M.track a).2 γ), ∃ h : backTrack _ = γ.track,
        (E.straighten f' hf).colourIso _ ((E.straighten f' hf).carries_tipTrack hi' (M.track a).2) =
          eqToIso (congrArg P.colouring.colour h) ≪≫ E.colourIso γ hγ := by
    rintro _ rfl _
    exact ⟨(track_backTip _).symm, rfl⟩
  exact h₂ (h₁ _) _

namespace GraphCobordism

variable {M N L : LabelledSurface S φ} {W₀ : GraphCobordism M N} {W₁ : GraphCobordism N L}
  {W : GraphCobordism M L} {f : W₀.bare.xBase₁.XHomeomorph W₁.bare.xBase₀}
  (F : ExactGraph.Gluing W₀.toExactGraph W₁.toExactGraph W.toExactGraph f)
  (hf : ∀ m, f.toDiffeomorph (W₀.target.toDiffeomorph m) = W₁.source.toDiffeomorph m)

include hf in
/-- **The coupon that is inserted at a marked point** in a straightened composite. -/
theorem isJoin_straightened
    (hF : ∀ {a b} {p₀ : W₀.Point} (γ₀ : W₀.TipTrack p₀ b.1) (h₀ : Carries _ (N.track a).2 γ₀)
      {p₁ : W₁.Point} (γ₁ : W₁.TipTrack p₁ (F.mark b).1) (h₁ : Carries _ (N.track a).2 γ₁)
      (h : GGraph.Carries f γ₀ γ₁), F.markIso b γ₀ γ₁ h =
        W₀.target.colourIso γ₀ h₀ ≪≫ (W₁.source.colourIso γ₁ h₁).symm) {w₀' w₁'}
    (hw₀ : IsStraightened (P := W₀.withMap F.g₀) (Q := W.withMap F.g) (F := F.isPart₀)
      F.colouringIso₀ w₀')
    (hw₁ : IsStraightened (P := W₁.withMap F.g₁) (Q := W.withMap F.g) (F := F.isPart₁)
      F.colouringIso₁ w₁') (n : Fin N.marks) {q : (straighten (W.withMap F.g)).Point}
    (γ' : (straighten (W.withMap F.g)).Track q (.inr (F.join (W₀.target.tip n)))) :
    IsJoin w₀' w₁' γ' ((W₀.straightened F.g₀).markIso (.inr n))
      ((W₁.straightened F.g₁).markIso (.inl n))
        (upsideDown W.graph (F.join (W₀.target.tip n))) := by
  obtain ⟨h₀, e₀⟩ := LabelledSurface.EndIso.exists_colourIso_straighten (P := W₀.withMap F.g₀)
    W₀.target (W₀.straightened F.g₀).charMap₁ (fun m h _ => F.g₀.2.2 ⟨m, h⟩) W₀.isEnd₁
      (W₀.straightened F.g₀).isEnd₁ n
  obtain ⟨h₁, e₁⟩ := LabelledSurface.EndIso.exists_colourIso_straighten (P := W₁.withMap F.g₁)
    W₁.source (W₁.straightened F.g₁).charMap₀ (fun m h _ => F.g₁.2.1 ⟨m, h⟩) W₁.isEnd₀
      (W₁.straightened F.g₁).isEnd₀ n
  have H := (isJoin F hf hF n (backCoupon γ')).turn hw₀ hw₁ h₀ h₁
  rw [Bool.xor_false] at H
  exact (congrArg₂ (IsJoin w₀' w₁' γ' · · _) e₀ e₁).mpr H

end GraphCobordism

end FurtherTheorems.GraphHQFT
