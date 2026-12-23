/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConjugateEnd
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Carries

/-!
# Isomorphisms of conjugated graphs

Isomorphic coloured `G`-graphs have isomorphic conjugates, on corresponding parts, and so have
isomorphic coloured cobordisms.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredXGraph.Iso.conjugateOn`: the isomorphism of the conjugates.
* `FurtherTheory.GraphHQFT.ColouredCobordism.conjugateOn`: the conjugation of a part of a coloured
  cobordism off the boundary.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.eq_conjugateOn`: there is one identification of an
  end that keeps the colours.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.carries_conjugate`: isomorphisms that respect the
  ends do so after conjugation.
-/

open Set CategoryTheory MonoidalCategory TensorCat TopologicalSpace HQFT RibbonGraphB
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

/-- Conjugation of isomorphisms over the elements of an acting group is natural. -/
theorem TensorCat.GroupAction.conjIso_natural {G : Type w} [Group G] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] (T : GroupAction G C) {a b c d : G} {X X' Y Y' : C} (h : d * b = a * c)
    {f : X ≅ (T.F b).obj Y} {f' : X' ≅ (T.F b).obj Y'} {l : X ≅ X'} {m : Y ≅ Y'}
    (H : l ≪≫ f' = f ≪≫ (T.F b).mapIso m) : (T.F d).mapIso l ≪≫ T.conjIso h f' =
      T.conjIso h f ≪≫ (T.F a).mapIso ((T.F c).mapIso m) := by
  have h₁ := (T.γ d b).hom.naturality m.hom
  have h₂ := (T.congrIso h).hom.naturality m.hom
  have h₃ := (T.γ a c).inv.naturality m.hom
  have H' := congrArg Iso.hom H
  ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map] at H' h₁ h₃
  simp only [conjIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc]
  rw [← h₃, ← reassoc_of% h₂, ← reassoc_of% h₁, ← Functor.map_comp_assoc, H',
    Functor.map_comp_assoc]

namespace FurtherTheory.GraphHQFT

/-- Functors carry tensor products of signed isomorphisms to such. -/
theorem tensorIso_signedIso_map {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (F : C ⥤ C) [F.Monoidal] {m n : ℕ} (h : m = n) {e : Fin m → Bool}
    {e' : Fin n → Bool} (he : ∀ i, e i = e' (i.cast h)) {X : Fin m → C} {Y : Fin n → C}
    (f : ∀ i, X i ≅ Y (i.cast h)) :
    (tensorIso (𝟭 C) (X := fun i => signed (e i) (F.obj (X i)))
        (Y := fun i => signed (e' i) (F.obj (Y i))) h fun i =>
          signedIso (𝟭 C) (F.mapIso (f i)) (he i)) ≪≫
      (tensorIso F (Y := fun i => signed (e' i) (Y i)) rfl fun _ => signedIso F (Iso.refl _) rfl) =
    (tensorIso F (Y := fun i => signed (e i) (X i)) rfl fun _ => signedIso F (Iso.refl _) rfl) ≪≫
      F.mapIso (tensorIso (𝟭 C) (Y := fun i => signed (e' i) (Y i)) h fun i =>
        signedIso (𝟭 C) (f i) (he i)) := by
  refine (transIso_rightUnitor _ _).symm.trans
    ((tensorIso_transIso F.rightUnitor h rfl h _ _).symm.trans (Eq.trans ?_
      ((tensorIso_transIso F.leftUnitor rfl h h _ _).trans (transIso_leftUnitor _ _))))
  refine congrArg (tensorIso F h) (funext fun i => ?_)
  refine (signedIso_transIso F.rightUnitor _ _ (he i) rfl (he i)).symm.trans
    (Eq.trans ?_ (signedIso_transIso F.leftUnitor _ _ rfl (he i) (he i)))
  exact congrArg (signedIso F · _) ((transIso_rightUnitor _ _).trans ((Iso.trans_refl _).trans
    ((Iso.refl_trans _).symm.trans (transIso_leftUnitor _ _).symm)))

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace GGraph.Iso

variable {P Q : GGraph X x} (f : P.Iso Q)

/-- An isomorphism of `G`-graphs is one for other classes of maps that it preserves. -/
def withClass {m : BasedMap.HomotopyClass X x ↥P.graph.supportᶜ
      (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))}
    {m' : BasedMap.HomotopyClass X x ↥Q.graph.supportᶜ
      (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points))}
    (h : ∃ (g : m.Rep) (g' : m'.Rep), ∀ (w : ↥P.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ),
      (w' : Q.space.W) = f.toDiffeomorph w → g'.1.1 w' = g.1.1 w) :
    GGraph.Iso { P with mapClass := m } { Q with mapClass := m' } :=
  { f with mapClass_eq := h }

end GGraph.Iso

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

omit [RightRigidCategory C] in
/-- The isomorphism of a detour for a conjugated precolouring. -/
theorem Precolouring.conjugate_iso {P : GGraph X x} (u : Precolouring S φ P) {c : G}
    (h : InnerMap φ c) {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q)
    (γ : P.Track q (.inl r)) (γ' : P.Track p (.inl r)) (hγ : β.trans γ = γ') {a b : G} (ha)
    (hb : GGraph.elem φ β = b) (hc : c * b = a * c) :
    (u.conjugate h).iso (p := p) (q := q) β γ γ' hγ a ha =
      S.action.conjIso hc (u.iso β γ γ' hγ b hb) := by
  subst hb
  rfl

namespace ColouredXGraph.Iso

variable {P Q : ColouredXGraph S φ} (F : P.Iso Q)

/-- An isomorphism of coloured `G`-graphs is one of their conjugates by a self-map of `X`. -/
def conjugateBy {κ : G} (a : InnerMap φ κ) :
    ColouredXGraph.Iso (S := S) (φ := φ) ⟨P.toXGraph.conjugate a, P.colouring.conjugate a⟩
      ⟨Q.toXGraph.conjugate a, Q.colouring.conjugate a⟩ where
  toGraphIso := F.toGraphIso.withClass <| by
    obtain ⟨g, g', h⟩ := F.mapClass_eq
    exact ⟨⟨compMap a.1 g.1, congrArg (compClass a.1) g.2⟩,
      ⟨compMap a.1 g'.1, congrArg (compClass a.1) g'.2⟩, fun w w' hw => congrArg a.1.1 (h w w' hw)⟩
  colourIso hr γ γ' h := (S.action.F κ).mapIso (F.colourIso hr γ γ' h)
  colourIso_detour {p p' q q' r r'} hr β β' hβ γ γ' h ρ ρ' hρ hρ' h' b hb hb' := by
    have e := F.colourIso_detour hr β β' hβ γ γ' h ρ ρ' hρ hρ' h' _ rfl
      (F.elem_eq_of_mapsDetour φ hβ)
    have hc : κ * GGraph.elem φ (P := P.toXGraph) (p := p') (q := p) β = b * κ := by
      have h₁ := hb.symm.trans (GGraph.elem_conjugate (P := P.toXGraph) a β)
      rw [h₁, inv_mul_cancel_right]
    refine (congrArg (_ ≪≫ ·) (Q.colouring.conjugate_iso a β' γ' ρ' hρ' hb' _ hc)).trans
      ((S.action.conjIso_natural hc e).trans ?_)
    exact congrArg (· ≪≫ _) (P.colouring.conjugate_iso a β γ ρ hρ hb rfl hc).symm
  hom_comp {p q c} γ γ' hγ h := by
    have e := F.hom_comp γ γ' hγ h
    extract_lets E at e
    intro E'
    have hE (top : Bool) : E' top ≪≫ P.colouring.conjugateBase a γ top =
        Q.colouring.conjugateBase a γ' top ≪≫ (S.action.F κ).mapIso (E top) :=
      tensorIso_signedIso_map (S.action.F κ) (RibbonGraph.length_of_eq_map (F.legs_eq c top))
        (e := fun i => ((Q.graph.legs (F.coupon c) top).get i).2 != top)
        (e' := fun i => ((P.graph.legs c top).get i).2 != top)
        (fun i => by rw [RibbonGraph.get_of_eq_map (F.legs_eq c top) i]; rfl)
        (X := fun i => Q.colouring.colour (GGraph.leg (P := Q.toXGraph) (p := q) γ' top i))
        (Y := fun i => P.colouring.colour (GGraph.leg (P := P.toXGraph) (p := p) γ top i))
        fun i => (F.colourIso (congrArg Prod.fst (RibbonGraph.get_of_eq_map (F.legs_eq c top) i))
          _ _ (h top i)).symm
    have key : ∀ {A A' B B' A₁ A₁' B₁ B₁' : C} {E₀ : A ≅ B} {E₁ : A' ≅ B'} {b₀ : B ≅ B₁}
        {b₁ : B' ≅ B₁'} {c₀ : A ≅ A₁} {c₁ : A' ≅ A₁'} {e₀ : A₁ ≅ B₁} {e₁ : A₁' ≅ B₁'}
        {f : B₁ ⟶ B₁'} {g : A₁ ⟶ A₁'} (_ : E₀ ≪≫ b₀ = c₀ ≪≫ e₀) (_ : E₁ ≪≫ b₁ = c₁ ≪≫ e₁)
        (_ : e₀.hom ≫ f = g ≫ e₁.hom), E₀.hom ≫ b₀.hom ≫ f ≫ b₁.inv =
          (c₀.hom ≫ g ≫ c₁.inv) ≫ E₁.hom := by
      intro A A' B B' A₁ A₁' B₁ B₁' E₀ E₁ b₀ b₁ c₀ c₁ e₀ e₁ f g h₀ h₁ h
      have h₀ := congrArg Iso.hom h₀
      have h₁ := congrArg Iso.hom h₁
      simp only [Iso.trans_hom] at h₀ h₁
      rw [reassoc_of% h₀, reassoc_of% h, ← cancel_mono b₁.hom]
      simp [h₁]
    refine key (hE false) (hE true) ?_
    have e' := congrArg (S.action.F κ).map e
    rwa [Functor.map_comp, Functor.map_comp] at e'

/-- **Isomorphic coloured `G`-graphs have isomorphic conjugates.** -/
def conjugate (κ : G) : (P.conjugate κ).Iso (Q.conjugate κ) :=
  F.conjugateBy (conjugationMap φ κ).2

end ColouredXGraph.Iso

/-- The isomorphisms of the colours at a coupon. -/
theorem ColouredXGraph.Iso.hom_comp_of_eq {P Q : ColouredXGraph S φ} (F : P.Iso Q)
    {f : P.toXGraph.Iso Q.toXGraph} (hF : F.toGraphIso = f) {p : P.Point} {q : Q.Point}
    {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) (γ' : Q.Track q (.inr (f.coupon c)))
    (hγ : f.MapsTrack γ γ') (h : ∀ top i, f.MapsTrack
      (GGraph.leg γ top (i.cast (RibbonGraph.length_of_eq_map (f.legs_eq c top))))
      (GGraph.leg γ' top i))
    (w : ∀ top (i : Fin (Q.graph.legs (f.coupon c) top).length), P.colouring.colour
      (GGraph.leg γ top (i.cast (RibbonGraph.length_of_eq_map (f.legs_eq c top)))) ≅
        Q.colouring.colour (GGraph.leg γ' top i))
    (hw : ∀ top i hr h, w top i = F.colourIso hr _ _ h) :
    let E (top : Bool) : Q.colouring.base γ' top ≅ P.colouring.base γ top :=
      tensorIso (𝟭 C) (RibbonGraph.length_of_eq_map (f.legs_eq c top)) fun i => signedIso (𝟭 C)
        (w top i).symm (by rw [RibbonGraph.get_of_eq_map (f.legs_eq c top) i]; rfl)
    (E false).hom ≫ P.colouring.hom γ = Q.colouring.hom γ' ≫ (E true).hom := by
  subst hF
  obtain rfl : w = fun top i => F.colourIso (congrArg Prod.fst
      (RibbonGraph.get_of_eq_map (F.legs_eq c top) i)) _ _ (h top i) :=
    funext₂ fun top i => hw top i _ _
  exact F.hom_comp γ γ' hγ h

section Piecewise

variable {P Q : GGraph X x} (f : P.Iso Q) {D : Clopens P.space.W} {D' : Clopens Q.space.W}

theorem GGraph.Iso.side_eq (hD : ∀ w, f.toDiffeomorph w ∈ D' ↔ w ∈ D) {p : P.Point} {q : Q.Point}
    {e : P.graph.Stratum} {e' : Q.graph.Stratum} {γ : P.Track p e} {γ' : Q.Track q e'}
    (h : f.MapsTrack γ γ') : GGraph.side D' q = GGraph.side D p := by
  classical
  refine decide_eq_decide.2 (Iff.trans ?_ (hD p))
  rw [f.eq_of_mapsTrack h]
  rfl

variable {m : Bool → BasedMap.HomotopyClass X x ↥P.graph.supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))}
  {m' : Bool → BasedMap.HomotopyClass X x ↥Q.graph.supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points))}
  {v : ∀ b, Colouring S φ { P with mapClass := m b }}
  {v' : ∀ b, Colouring S φ { Q with mapClass := m' b }}
  (F : ∀ b, ColouredXGraph.Iso (S := S) (φ := φ) ⟨_, v b⟩ ⟨_, v' b⟩)
  (hF : ∀ b, ∃ h, (F b).toGraphIso = f.withClass h)

/-- The isomorphism of the colours of a track on one side. -/
def pieceColourIso {b b' : Bool} (e : b' = b) {p : P.Point} {q : Q.Point} {r : Fin P.graph.arcs}
    {r' : Fin Q.graph.arcs} (hr : r' = f.arc r) (γ : P.Track p (.inl r)) (γ' : Q.Track q (.inl r'))
    (h : f.MapsTrack γ γ') : (v b).colour (p := p) γ ≅ (v' b').colour (p := q) γ' :=
  (F b).colourIso (p := p) (q := q) (by rw [(hF b).choose_spec]; exact hr) γ γ'
    (by rw [(hF b).choose_spec]; exact h) ≪≫ eqToIso (by rw [e])

theorem pieceColourIso_rfl {b : Bool} {p : P.Point} {q : Q.Point} {r : Fin P.graph.arcs}
    {r' : Fin Q.graph.arcs} (hr : r' = f.arc r) (γ : P.Track p (.inl r)) (γ' : Q.Track q (.inl r'))
    (h : f.MapsTrack γ γ') (hr') (h') : pieceColourIso f F hF (rfl : b = b) hr γ γ' h =
      (F b).colourIso (p := p) (q := q) hr' γ γ' h' :=
  Iso.trans_refl _

theorem pieceColourIso_detour {b b₁ c c₁ : Bool} (hc : c = b) (hc₁ : c₁ = b₁) (hb : b₁ = b)
    (hb' : c₁ = c) {p p' : P.Point} {q q' : Q.Point} {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs}
    (hr : r' = f.arc r) (β : P.Detour p' p) (β' : Q.Detour q' q) (hβ : f.MapsDetour β β')
    (γ : P.Track p (.inl r)) (γ' : Q.Track q (.inl r')) (h : f.MapsTrack γ γ')
    (ρ : P.Track p' (.inl r)) (ρ' : Q.Track q' (.inl r')) (hρ : β.trans γ = ρ)
    (hρ' : β'.trans γ' = ρ') (h' : f.MapsTrack ρ ρ') (a : G)
    (ha : GGraph.elem φ (P := { P with mapClass := m b }) (p := p') (q := p) β = a)
    (ha' : GGraph.elem φ (P := { Q with mapClass := m' c }) (p := q') (q := q) β' = a) :
    pieceColourIso f F hF hc hr ρ ρ' h' ≪≫ pieceIso v' hb' β' γ' ρ' hρ' a ha' =
      pieceIso v hb β γ ρ hρ a ha ≪≫
        (S.action.F a).mapIso (pieceColourIso f F hF hc₁ hr γ γ' h) := by
  subst hc hc₁ hb'
  obtain ⟨k, hk⟩ := hF c₁
  have hr' : r' = (F c₁).arc r := by rw [hk]; exact hr
  have h₁ : (F c₁).MapsTrack (p := p) (q := q) γ γ' := by rw [hk]; exact h
  have h₂ : (F c₁).MapsTrack (p := p') (q := q') ρ ρ' := by rw [hk]; exact h'
  have h₃ : (F c₁).MapsDetour (p := p') (p' := p) (q := q') (q' := q) β β' := by rw [hk]; exact hβ
  rw [pieceColourIso_rfl f F hF hr ρ ρ' h' hr' h₂, pieceColourIso_rfl f F hF hr γ γ' h hr' h₁,
    pieceIso_rfl, pieceIso_rfl]
  exact (F c₁).colourIso_detour hr' β β' h₃ γ γ' h₁ ρ ρ' hρ hρ' h₂ a ha ha'

theorem pieceColourIso_hom {b b' : Bool} (e : b' = b) {p : P.Point} {q : Q.Point}
    {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) (γ' : Q.Track q (.inr (f.coupon c)))
    (hγ : f.MapsTrack γ γ') (h : ∀ top i, f.MapsTrack
      (GGraph.leg γ top (i.cast (RibbonGraph.length_of_eq_map (f.legs_eq c top))))
      (GGraph.leg γ' top i)) :
    let E (top : Bool) : (v' b').base (p := q) (c := f.coupon c) γ' top ≅
        (v b).base (p := p) (c := c) γ top :=
      tensorIso (𝟭 C) (RibbonGraph.length_of_eq_map (f.legs_eq c top)) fun i => signedIso (𝟭 C)
        (pieceColourIso f F hF e (congrArg Prod.fst (RibbonGraph.get_of_eq_map (f.legs_eq c top) i))
          _ _ (h top i)).symm (by rw [RibbonGraph.get_of_eq_map (f.legs_eq c top) i]; rfl)
    (E false).hom ≫ (v b).hom (p := p) (c := c) γ =
      (v' b').hom (p := q) (c := f.coupon c) γ' ≫ (E true).hom := by
  subst e
  exact (F b').hom_comp_of_eq (hF b').choose_spec (p := p) (q := q) (c := c) γ γ' hγ h
    (fun top i => pieceColourIso f F hF rfl
      (congrArg Prod.fst (RibbonGraph.get_of_eq_map (f.legs_eq c top) i)) _ _ (h top i))
    fun top i hr h' => pieceColourIso_rfl f F hF _ _ _ _ hr h'

/-- Isomorphisms on two parts of the manifold form an isomorphism. -/
def ColouredXGraph.Iso.piecewise (hD : ∀ w, f.toDiffeomorph w ∈ D' ↔ w ∈ D) :
    ColouredXGraph.Iso (S := S) (φ := φ) ⟨P.piecewise D m, .piecewise D v⟩
      ⟨Q.piecewise D' m', .piecewise D' v'⟩ where
  toGraphIso := f.withClass <| by
    classical
    obtain ⟨⟨g, g', h⟩, -⟩ := hF true
    obtain ⟨⟨g₁, g₁', h₁⟩, -⟩ := hF false
    refine ⟨⟨piecewiseMap (P.offGraph D) g.1 g₁.1, congrArg₂ (piecewiseClass _) g.2 g₁.2⟩,
      ⟨piecewiseMap (Q.offGraph D') g'.1 g₁'.1, congrArg₂ (piecewiseClass _) g'.2 g₁'.2⟩,
      fun w w' hw => ?_⟩
    have hw' : w' ∈ Q.offGraph D' ↔ w ∈ P.offGraph D := by
      refine Iff.trans ?_ (hD w)
      rw [← hw]
      rfl
    exact if_congr hw' (h w w' hw) (h₁ w w' hw)
  colourIso hr γ γ' h := pieceColourIso f F hF (f.side_eq hD h) hr γ γ' h
  colourIso_detour hr β β' hβ γ γ' h ρ ρ' hρ hρ' h' b hb hb' :=
    pieceColourIso_detour f F hF (f.side_eq hD h') (f.side_eq hD h) (GGraph.side_eq D β)
      (GGraph.side_eq D' β') hr β β' hβ γ γ' h ρ ρ' hρ hρ' h' b _ _
  hom_comp γ γ' hγ h := pieceColourIso_hom f F hF (f.side_eq hD hγ) γ γ' hγ h

theorem ColouredXGraph.Iso.piecewise_colourIso (hD : ∀ w, f.toDiffeomorph w ∈ D' ↔ w ∈ D)
    {b : Bool} {p : P.Point} {q : Q.Point} (hp : GGraph.side D p = b) (hq : GGraph.side D' q = b)
    {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs} (γ : P.Track p (.inl r))
    (γ' : Q.Track q (.inl r')) (hr h hr' h') :
    eqToIso (Colouring.piecewise_colour v hp γ) ≪≫
        (piecewise f F hF hD).colourIso (p := p) (q := q) hr γ γ' h =
      (F b).colourIso (p := p) (q := q) hr' γ γ' h' ≪≫
        eqToIso (Colouring.piecewise_colour v' hq γ') := by
  subst hp
  exact Iso.refl_trans _

end Piecewise

namespace ColouredXGraph.Iso

variable {P Q : ColouredXGraph S φ} (F : P.Iso Q) (κ : G)
  {D : Clopens P.space.W} {D' : Clopens Q.space.W}
  (hD : ∀ w, F.toDiffeomorph w ∈ D' ↔ w ∈ D)

/-- **Isomorphic coloured `G`-graphs have isomorphic conjugates** on corresponding parts. -/
def conjugateOn : (P.conjugateOn κ D).Iso (Q.conjugateOn κ D') :=
  piecewise F.toGraphIso (v := ColouredSurface.EndIso.pieces κ P)
    (v' := ColouredSurface.EndIso.pieces κ Q)
    (fun
      | true => F.conjugate κ
      | false => F)
    (fun
      | true => ⟨(F.conjugate κ).mapClass_eq, rfl⟩
      | false => ⟨F.mapClass_eq, rfl⟩) hD

end ColouredXGraph.Iso

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o) (κ : G)
  {D : Clopens P.space.W}
  (hD : Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W))

/-- The identification of an end of a conjugated graph that keeps the colours. -/
theorem eq_conjugateOn {s : M.EndIso (P.conjugateOn κ D) o}
    (h : r.Carries s (.refl M rfl) id fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) :
    s = r.conjugateOn κ hD := by
  have h₁ : s.toDiffeomorph = r.toDiffeomorph :=
    Diffeomorph.ext fun m => injective_endIncl P.space o (h.1 m)
  have h₂ : s.tip = r.tip := funext fun b => P.graph.end_injective
    ((s.toFun_mark b).symm.trans ((h.1 b).trans (r.toFun_mark b)))
  have h := @h.2
  obtain ⟨f, _, _, _, t, _, _, _, _, c, _⟩ := s
  obtain rfl : f = r.toDiffeomorph := h₁
  obtain rfl : t = r.tip := h₂
  congr 1
  funext p q b γ τ hτ
  have key : ∀ (γ' : M.Track p b) (hγ : γ = γ') (h' e),
      eqToIso (congrArg M.colour hγ) ≪≫ c γ' τ h' = r.colourIso γ τ hτ ≪≫ eqToIso e →
        c γ τ hτ = (r.conjugateOn κ hD).colourIso γ τ hτ := by
    rintro _ rfl h' e H
    exact (Iso.refl_trans _).symm.trans H
  have hγ := (MarkedSurface.IsoOnto.track_refl (U := univ) rfl γ).symm
  exact key _ hγ (hγ ▸ hτ) _ (h γ τ hτ τ (hγ ▸ hτ) _ ⟨Colouring.piecewise_colour (pieces κ P)
    (b := false) (side_eq_false hD (r.start_mem_boundary hτ)) τ, rfl⟩)

end ColouredSurface.EndIso

namespace ColouredCobordism

variable {M N : ColouredSurface S φ} (P : ColouredCobordism M N) (κ : G)
  {D : Clopens P.space.W} (hD : Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W))

/-- The conjugation of a part off the boundary of a coloured `G`-cobordism. -/
def conjugateOn : ColouredCobordism M N :=
  ⟨P.toColouredXGraph.conjugateOn κ D, P.source.conjugateOn κ hD, P.target.conjugateOn κ hD⟩

end ColouredCobordism

/-- The identifications of the ends of isomorphic conjugates. -/
theorem ColouredSurface.EndIso.carries_conjugate {M : ColouredSurface S φ}
    {P Q : ColouredXGraph S φ} {o : Bool} {r : M.EndIso P o} {s : M.EndIso Q o} {F : P.Iso Q}
    (H : r.Carries s (.refl M rfl) F.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h)
    (κ : G) {D : Clopens P.space.W} {D' : Clopens Q.space.W}
    (hD : ∀ w, F.toDiffeomorph w ∈ D' ↔ w ∈ D)
    (h : Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W))
    (h' : Disjoint (D' : Set Q.space.W) ((𝓡∂ (2 + 1)).boundary Q.space.W)) :
    (r.conjugateOn κ h).Carries (s.conjugateOn κ h') (.refl M rfl)
      (F.conjugateOn κ hD).toDiffeomorph
        fun _ _ _ _ τ τ' g => ∃ hr h, g = (F.conjugateOn κ hD).colourIso hr τ τ' h := by
  refine ⟨H.1, ?_⟩
  rintro m b γ p q τ hτ τ' hτ' _ ⟨hr, k, rfl⟩
  have e := H.2 γ τ hτ τ' hτ' _ ⟨hr, k, rfl⟩
  have hp := side_eq_false h (r.start_mem_boundary hτ)
  have hq := side_eq_false h' (s.start_mem_boundary hτ')
  calc _ = _ := (Iso.trans_assoc _ _ _).symm
    _ = _ := congrArg (· ≪≫ eqToIso (Colouring.piecewise_colour (pieces κ Q) (b := false) hq τ')) e
    _ = _ := Iso.trans_assoc _ _ _
    _ = _ := congrArg (_ ≪≫ ·) (ColouredXGraph.Iso.piecewise_colourIso F.toGraphIso
      (v := pieces κ P) (v' := pieces κ Q) _ _ hD (b := false) hp hq τ τ' hr k hr k).symm
    _ = _ := (Iso.trans_assoc _ _ _).symm

end FurtherTheory.GraphHQFT

end
