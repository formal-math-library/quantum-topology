/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressPart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Restrict
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Action

/-!
# The dress of the graph on a piece

The colours of the graph on a piece of a coloured cobordism are those of the whole graph.  So the
piece with its colours is a part of the whole dressed graph.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Piece.dressPart`: the dress of the graph on a piece is
  a part of that of the whole graph.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT HQFT.StateSum
open DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredXGraph

variable {P : ColouredXGraph S φ} {g : P.mapClass.Rep} {V : HQFT.Cobordism.{0} 2}
  {u : V.W → P.space.W} {hu : IsInclusion u}

section Arc

variable {r : Fin (P.comap g hu).graph.arcs} {r' : Fin P.graph.arcs}
  (hr : r' = P.graph.partArc (range u) r)

/-- The colour of a track that is the image of another one. -/
theorem colour_eq_of_track {p : (P.comap g hu).Point} {δ : (P.comap g hu).Track p (.inl r)}
    {p' : P.Point} {δ' : P.Track p' (.inl r')}
    (h : (⟨_, track δ hr⟩ : Σ p, P.Track p (.inl r')) = ⟨_, δ'⟩) :
    P.colouring.colour δ' = (P.comap g hu).colouring.colour δ := by
  cases h
  exact (P.inclusion g hu).colour_track _ _ _ _ hr rfl

end Arc

section Coupon

/-- The image of a track of a coupon. -/
abbrev couponTrack {p : (P.comap g hu).Point} {c : Fin (P.comap g hu).graph.coupons}
    (τ : (P.comap g hu).Track p (.inr c)) :
    P.Track (point p) (.inr ((P.inclusion g hu).coupon c)) :=
  (P.inclusion g hu).couponTrack ((P.withMap g).mem_support_comap hu)
    ((P.withMap g).mem_points_comap hu) τ

variable {c : Fin (P.comap g hu).graph.coupons} {p : (P.comap g hu).Point}
  {τ : (P.comap g hu).Track p (.inr c)} {p' : P.Point}
  {τ' : P.Track p' (.inr ((P.inclusion g hu).coupon c))}
  (h : (⟨_, couponTrack τ⟩ : Σ p, P.Track p (.inr ((P.inclusion g hu).coupon c))) = ⟨_, τ'⟩)

include h

/-- The tracks of the arcs of a coupon and of its image. -/
theorem leg_eq_of_couponTrack (top : Bool)
    (i : Fin (P.graph.legs ((P.inclusion g hu).coupon c) top).length) :
    (⟨_, track (GGraph.leg τ top (i.cast ((P.inclusion g hu).length_eq c top)))
      (congrArg Prod.fst ((P.inclusion g hu).get_eq c top i))⟩ : Σ p, P.Track p (.inl _)) =
        ⟨_, GGraph.leg τ' top i⟩ := by
  cases h
  exact Sigma.ext rfl (heq_of_eq ((P.inclusion g hu).leg_couponTrack _ _ τ top i).symm)

/-- The morphisms of a coupon and of its image. -/
theorem hom_comp_of_couponTrack {e₀ e₁} {n₀ m₀ n₁ m₁ : ∀ _, _} :
    (tensorIso (𝟭 γ.GCentre) (Y := fun i => signed ((((P.comap g hu).graph.legs c false).get i).2 !=
      false) ((P.comap g hu).colouring.colour (GGraph.leg τ false i))) e₀ fun i =>
        signedIso (𝟭 γ.GCentre) (X := P.colouring.colour (GGraph.leg τ' false i))
          (Y := (P.comap g hu).colouring.colour _) (eqToIso (n₀ i)) (m₀ i)).hom ≫
      (P.comap g hu).colouring.hom τ =
    P.colouring.hom τ' ≫ (tensorIso (𝟭 γ.GCentre) (Y := fun i => signed
      ((((P.comap g hu).graph.legs c true).get i).2 != true)
        ((P.comap g hu).colouring.colour (GGraph.leg τ true i))) e₁ fun i =>
          signedIso (𝟭 γ.GCentre) (X := P.colouring.colour (GGraph.leg τ' true i))
            (Y := (P.comap g hu).colouring.colour _) (eqToIso (n₁ i)) (m₁ i)).hom := by
  cases h
  exact Iso.hom_inv_id_assoc ((P.inclusion g hu).baseEq ((P.withMap g).mem_support_comap hu)
    ((P.withMap g).mem_points_comap hu) P.colouring.toPrecolouring τ false) _

end Coupon

variable [RightRigidCategory C] [PivotalCategoryB C] (hS : IsGCentreConstruction γ S)

/-- The way of an arc of the graph on some components behind a face. -/
theorem pass_track {p q : (P.comap g hu).Point} {r : Fin (P.comap g hu).graph.arcs}
    (δ : (P.comap g hu).Track p (.inl r)) (ρ : (P.comap g hu).Track q (.inl r)) (e : Bool) (A : C) :
    P.pass hS (track δ rfl) (track ρ rfl) e A = (P.comap g hu).pass hS δ ρ e A := by
  have key : ∀ {p q : P.Point} {r : Fin P.graph.arcs} {δ : P.Track p (.inl r)}
      {ρ : P.Track q (.inl r)} {β : P.Detour p q} (hβ : β.trans ρ = δ) {a : G}
      (ha : GGraph.elem φ β = (a⁻¹)⁻¹), P.pass hS δ ρ e A =
        open scoped Classical in if h : γ.component a⁻¹ A then
          A ◁ (signedIso (S.action.F (a⁻¹)⁻¹) (P.colouring.iso β ρ δ hβ _ ha) rfl).hom.f ≫
            (hS.enhancedBraiding h _).inv else 0 := by
    intro p q r δ ρ β hβ a ha
    obtain rfl := MappedGraph.eq_trans_symm hβ
    obtain rfl := ha.trans (inv_inv a)
    rfl
  have h : (δ.trans ρ.symm).trans ρ = δ := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  exact key (((P.inclusion g hu).detour_trans_track ((P.withMap g).mem_support_comap hu)
    ((P.withMap g).mem_points_comap hu) _ ρ rfl).trans (congrArg (fun δ => track δ rfl) h))
      (((P.inclusion g hu).elem_detour _ _ _).trans (inv_inv _).symm)

/-- The ways of an arc and of its image behind a face. -/
theorem pass_comp_of_track {r : Fin (P.comap g hu).graph.arcs} {r' : Fin P.graph.arcs}
    (hr : r' = P.graph.partArc (range u) r) {p q : (P.comap g hu).Point}
    {δ : (P.comap g hu).Track p (.inl r)} {ρ : (P.comap g hu).Track q (.inl r)} {p' q' : P.Point}
    {δ' : P.Track p' (.inl r')} {ρ' : P.Track q' (.inl r')}
    (hδ : (⟨_, track δ hr⟩ : Σ p, P.Track p (.inl r')) = ⟨_, δ'⟩)
    (hρ : (⟨_, track ρ hr⟩ : Σ p, P.Track p (.inl r')) = ⟨_, ρ'⟩) {e e' : Bool} (he : e' = e)
    (A : C) : P.pass hS δ' ρ' e' A ≫ (signedIso (𝟭 γ.GCentre)
        (Y := (P.comap g hu).colouring.colour ρ) (eqToIso (colour_eq_of_track hr hρ)) he).hom.f ▷
          A =
      A ◁ (signedIso (𝟭 γ.GCentre) (Y := (P.comap g hu).colouring.colour δ)
        (eqToIso (colour_eq_of_track hr hδ)) he).hom.f ≫ (P.comap g hu).pass hS δ ρ e A := by
  subst hr he
  cases hδ
  cases hρ
  have h : ∀ (U : γ.GCentre) (h : U = U), (signedIso (𝟭 γ.GCentre) (Y := U) (eqToIso h)
      (rfl : e' = e')).hom.f = 𝟙 _ := fun U h =>
    congrArg (fun f : signed e' U ≅ signed e' U => f.hom.f) (signedIso_id_refl U rfl)
  refine (congrArg (_ ≫ ·) ((congrArg (· ▷ A) (h _ _)).trans (id_whiskerRight _ _))).trans
    (Eq.trans ?_ (congrArg (· ≫ _) ((congrArg (A ◁ ·) (h _ _)).trans (whiskerLeft_id _ _))).symm)
  exact (Category.comp_id _).trans ((pass_track hS δ ρ e' A).trans (Category.id_comp _).symm)

end ColouredXGraph

omit [RightRigidCategory γ.GCentre] in
/-- The object at a marked point of a part. -/
theorem Frame.IsPart.object_eq {M L : ColouredSurface S φ} {U : Set L.M} {i : M.IsoOnto L U}
    {a : Frame M} {f : Frame L} (ha : a.IsPart i f) (m : M.marks) :
    f.object (i.mark m) = a.object m :=
  (ha.objectIso_eq m).choose_spec.choose

namespace ColouredSurface.EndIso

variable {M L : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (r : L.EndIso P o)

/-- The track of an arc is determined by that of its end. -/
theorem sigma_eq_of_mapsTrack {b : L.marks} {p p' : L.Point} {γ : L.Track p b} {γ' : L.Track p' b}
    (h : (⟨_, γ⟩ : Σ p, L.Track p b) = ⟨_, γ'⟩) {q q' : P.Point} {τ : P.Track q (.inl (r.tip b).1)}
    {τ' : P.Track q' (.inl (r.tip b).1)} (hτ : MarkedSurface.MapsTrack r.toFun γ τ)
    (hτ' : MarkedSurface.MapsTrack r.toFun γ' τ') :
    (⟨_, τ⟩ : Σ q, P.Track q (.inl (r.tip b).1)) = ⟨_, τ'⟩ := by
  cases h
  obtain rfl := r.eq_point hτ
  obtain rfl := r.eq_point hτ'
  obtain rfl := r.mapsTrack_iff.1 hτ
  obtain rfl := r.mapsTrack_iff.1 hτ'
  rfl

/-- The isomorphism of the colours for another name of the tracks. -/
theorem colourIso_eq_of_sigma {b : L.marks} {p p' : L.Point} {γ : L.Track p b} {γ' : L.Track p' b}
    (h : (⟨_, γ⟩ : Σ p, L.Track p b) = ⟨_, γ'⟩) {q q' : P.Point} {τ : P.Track q (.inl (r.tip b).1)}
    {τ' : P.Track q' (.inl (r.tip b).1)} (hτ : MarkedSurface.MapsTrack r.toFun γ τ)
    (hτ' : MarkedSurface.MapsTrack r.toFun γ' τ') (e₁ : L.colour γ' = L.colour γ)
    (e₂ : P.colouring.colour τ = P.colouring.colour τ') :
    r.colourIso γ' τ' hτ' = eqToIso e₁ ≪≫ r.colourIso γ τ hτ ≪≫ eqToIso e₂ := by
  have h' := r.sigma_eq_of_mapsTrack h hτ hτ'
  cases h
  cases h'
  exact ((Iso.refl_trans _).trans (Iso.trans_refl _)).symm

variable {r} {f : Frame L} {g : P.mapClass.Rep} {η : ∀ q, Path (g.1.1 q) x} (c : r.Choice f g η)
  {V : HQFT.Cobordism.{0} 2} {u : V.W → P.space.W} (hu : IsInclusion u)
  (e : EndMap M.toPointedClosedManifold V o) {U : Set L.M} {i : M.IsoOnto L U}
  (h : ∀ m, u (e.toFun m) = r.toFun (i.toFun m)) {a : Frame M} (ha : a.IsPart i f) (m : M.marks)

/-- The tracks at the end of a part. -/
theorem Choice.track_comap : (⟨_, ColouredXGraph.track ((c.comap hu e h ha).track m)
    (tip_eq_partArc g hu i r e h m)⟩ : Σ q, P.Track q (.inl (r.tip (i.mark m)).1)) =
      ⟨_, c.track (i.mark m)⟩ :=
  r.sigma_eq_of_mapsTrack (ha.track_eq m).symm (mapsTrack_comap g hu i r e h _ _
    ((c.comap hu e h ha).mapsTrack m)) (c.mapsTrack (i.mark m))

/-- The isomorphism of the colour of a track at the end of a part and the object. -/
theorem Choice.objectIso_comap (ho : f.object (i.mark m) = a.object m) :
    ((r.colourIso (f.track (i.mark m)) (c.track (i.mark m)) (c.mapsTrack _)).symm ≪≫
        f.objectIso (i.mark m)) ≪≫ eqToIso ho =
      eqToIso (ColouredXGraph.colour_eq_of_track (tip_eq_partArc g hu i r e h m)
          (c.track_comap hu e h ha m)) ≪≫
        ((EndIso.comap g hu i r e h).colourIso (a.track m) ((c.comap hu e h ha).track m)
          ((c.comap hu e h ha).mapsTrack m)).symm ≪≫ a.objectIso m := by
  have key : ∀ {W X X' Y Y' Y'' Z Z' : γ.GCentre} (I : W ≅ X) (K : X ≅ Y) (o : X' ≅ Z)
      (e₁ : X' = X) (e₂ : Y = Y') (e₃ : Y = Y'') (e₄ : Y' = Y'') (e₅ : Z = Z') (e₆ : X = X'),
      ((eqToIso e₁ ≪≫ K ≪≫ eqToIso e₂).symm ≪≫ o) ≪≫ eqToIso e₅ =
        eqToIso e₄ ≪≫ (I ≪≫ K ≪≫ eqToIso e₃).symm ≪≫ I ≪≫ eqToIso e₆ ≪≫ o ≪≫ eqToIso e₅ := by
    intro W X X' Y Y' Y'' Z Z' I K o e₁ e₂ e₃ e₄ e₅ e₆
    subst e₁ e₂ e₄ e₅
    ext1
    simp
  obtain ⟨e₁, e₂, he⟩ := ha.objectIso_eq m
  have e₃ := congrArg (fun s : Σ q, P.Track q (.inl (r.tip (i.mark m)).1) => P.colouring.colour s.2)
    (c.track_comap hu e h ha m)
  rw [he, r.colourIso_eq_of_sigma (ha.track_eq m).symm (mapsTrack_comap g hu i r e h _ _
    ((c.comap hu e h ha).mapsTrack m)) (c.mapsTrack (i.mark m)) e₁.symm e₃]
  exact key _ _ _ _ _ _ _ _ _

/-- The way of an arc behind a face to the end of a part. -/
theorem Choice.pass_comap [RightRigidCategory C] [PivotalCategoryB C]
    (hS : IsGCentreConstruction γ S) {q : P.Point} {δ' : P.Track q (.inl (r.tip (i.mark m)).1)}
    {p : (P.comap g hu).Point} {δ : (P.comap g hu).Track p (.inl (partTip g hu i r e h m).1)}
    (hδ : (⟨_, ColouredXGraph.track δ (tip_eq_partArc g hu i r e h m)⟩ :
      Σ q, P.Track q (.inl (r.tip (i.mark m)).1)) = ⟨_, δ'⟩) {s : Bool} (hs : s = s) (Z : C) :
    (P.pass hS δ' (c.track (i.mark m)) s Z ≫ (signedIso (𝟭 γ.GCentre) (Y := f.object (i.mark m))
        ((r.colourIso (f.track (i.mark m)) (c.track (i.mark m)) (c.mapsTrack _)).symm ≪≫
          f.objectIso (i.mark m)) (rfl : s = s)).hom.f ▷ Z) ≫
        (signedIso (𝟭 γ.GCentre) (Y := a.object m) (eqToIso (ha.object_eq m)) hs).hom.f ▷ Z =
      Z ◁ (signedIso (𝟭 γ.GCentre) (Y := (P.comap g hu).colouring.colour δ) (eqToIso
          (ColouredXGraph.colour_eq_of_track (tip_eq_partArc g hu i r e h m) hδ)) hs).hom.f ≫
        (P.comap g hu).pass hS δ ((c.comap hu e h ha).track m) s Z ≫
          (signedIso (𝟭 γ.GCentre) (Y := a.object m)
            (((EndIso.comap g hu i r e h).colourIso (a.track m) ((c.comap hu e h ha).track m)
              ((c.comap hu e h ha).mapsTrack m)).symm ≪≫ a.objectIso m)
                (rfl : s = s)).hom.f ▷ Z := by
  have key : ∀ {A B B' E F F' : C} {p : A ⟶ B' ⊗ Z} {q : E ⟶ B ⊗ Z} {m : A ⟶ E} {a : B' ⟶ F'}
      {b : F' ⟶ F} {c : B' ⟶ B} {d : B ⟶ F} (_ : p ≫ c ▷ Z = m ≫ q) (_ : a ≫ b = c ≫ d),
        (p ≫ a ▷ Z) ≫ b ▷ Z = m ≫ q ≫ d ▷ Z := by
    intro A B B' E F F' p q m a b c d h h'
    rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight, h',
      MonoidalCategory.comp_whiskerRight, ← Category.assoc, h, Category.assoc]
  have h₁ := signedIso_trans (𝟭 γ.GCentre) (Z := a.object m)
    ((r.colourIso (f.track (i.mark m)) (c.track (i.mark m)) (c.mapsTrack _)).symm ≪≫
      f.objectIso (i.mark m)) (eqToIso (ha.object_eq m)) (rfl : s = s) hs
  have h₂ := signedIso_trans (𝟭 γ.GCentre) (Z := a.object m)
    (eqToIso (ColouredXGraph.colour_eq_of_track (tip_eq_partArc g hu i r e h m)
      (c.track_comap hu e h ha m)))
    (((EndIso.comap g hu i r e h).colourIso (a.track m) ((c.comap hu e h ha).track m)
      ((c.comap hu e h ha).mapsTrack m)).symm ≪≫ a.objectIso m) hs (rfl : s = s)
  have h₃ := h₁.trans ((congrArg (fun f => signedIso (𝟭 γ.GCentre) (Y := a.object m) f hs)
    (c.objectIso_comap hu e h ha m (ha.object_eq m))).trans h₂.symm)
  exact key (ColouredXGraph.pass_comp_of_track hS (tip_eq_partArc g hu i r e h m) hδ
    (c.track_comap hu e h ha m) hs Z) (congrArg
      (fun f : signed s (P.colouring.colour (c.track (i.mark m))) ≅ signed s (a.object m) =>
        f.hom.f) h₃)

end ColouredSurface.EndIso

namespace ColouredCobordism.Piece

variable {M M' L L' : ColouredSurface S φ} {U : Set L.M} {U' : Set L'.M} {i : M.IsoOnto L U}
  {i' : M'.IsoOnto L' U'} {Q : ColouredCobordism L L'} (A : Q.Piece i i')

/-- The inclusion of the graph on a piece. -/
abbrev inclusion (g : Q.mapClass.Rep) :=
  Q.toColouredXGraph.inclusion g A.isInclusion

/-- The incoming ends of the arcs of a piece. -/
theorem source_tip {g : Q.mapClass.Rep} (m : M.marks) : (Q.source.tip (i.mark m)).1 =
    Q.graph.partArc (range A.map) ((A.cob g).source.tip m).1 :=
  ColouredSurface.EndIso.tip_eq_partArc g A.isInclusion i Q.source A.source A.map_source m

/-- The outgoing ends of the arcs of a piece. -/
theorem target_tip {g : Q.mapClass.Rep} (m : M'.marks) : (Q.target.tip (i'.mark m)).1 =
    Q.graph.partArc (range A.map) ((A.cob g).target.tip m).1 :=
  ColouredSurface.EndIso.tip_eq_partArc g A.isInclusion i' Q.target A.target A.map_target m

variable {a : Frame M} {a' : Frame M'} {f : Frame L} {f' : Frame L'} (ha : a.IsPart i f)
  (ha' : a'.IsPart i' f') (d : Q.Choice f f')

/-- The track of an arc of a piece. -/
theorem track_inl {r : Fin (A.cob d.map).graph.arcs} {r' : Fin Q.graph.arcs}
    (hr : r' = Q.graph.partArc (range A.map) r) :
    (⟨_, ColouredXGraph.track ((A.choice ha ha' d).track (.inl r)) hr⟩ :
      Σ q, Q.Track q (.inl r')) = ⟨_, d.track (.inl r')⟩ := by
  subst hr
  exact (A.exists_track d (.inl r)).choose_spec.choose_spec

/-- The track of a coupon of a piece. -/
theorem track_inr (c : Fin (A.cob d.map).graph.coupons) :
    (⟨_, ColouredXGraph.couponTrack ((A.choice ha ha' d).track (.inr c))⟩ :
      Σ q, Q.Track q (.inr ((A.inclusion d.map).coupon c))) =
        ⟨_, d.track (.inr ((A.inclusion d.map).coupon c))⟩ :=
  (A.exists_track d (.inr c)).choose_spec.choose_spec

variable [RightRigidCategory C] [PivotalCategoryB C] [PivotalCategoryB γ.GCentre]
  (hS : IsGCentreConstruction γ S)

/-- **The dress of the graph on a piece** is a part of that of the whole graph. -/
def dressPart : ((A.choice ha ha' d).dress hS).Part (d.dress hS) (A.inclusion d.map).legs_eq
    (.inr ∘ Sum.map i.mark i'.mark) where
  endOf_eq := by
    rintro (l | m | m)
    · exact RibbonGraph.tip_mapLeg _ l
    · exact Prod.ext (A.source_tip (g := d.map) m) rfl
    · exact Prod.ext (A.target_tip (g := d.map) m) rfl
  mid r r' hr := eqToIso (ColouredXGraph.colour_eq_of_track hr (A.track_inl ha ha' d hr))
  near
    | .inl l => eqToIso (ColouredXGraph.colour_eq_of_track _ (ColouredXGraph.leg_eq_of_couponTrack
        (A.track_inr ha ha' d l.1) l.2.1 (RibbonGraph.mapLeg (A.inclusion d.map).legs_eq l).2.2))
    | .inr (.inl m) => eqToIso (ha.object_eq m)
    | .inr (.inr m) => eqToIso (ha'.object_eq m)
  pass_comp := by
    rintro (l | m | m) Z
    · exact ColouredXGraph.pass_comp_of_track hS (congrArg Prod.fst
        (RibbonGraph.tip_mapLeg (A.inclusion d.map).legs_eq l)) (A.track_inl ha ha' d _)
          (ColouredXGraph.leg_eq_of_couponTrack (A.track_inr ha ha' d l.1) l.2.1
            (RibbonGraph.mapLeg (A.inclusion d.map).legs_eq l).2.2) _ Z
    · exact d.source.pass_comap A.isInclusion A.source A.map_source ha m hS
        (A.track_inl ha ha' d (A.source_tip m)) _ Z
    · exact d.target.pass_comap A.isInclusion A.target A.map_target ha' m hS
        (A.track_inl ha ha' d (A.target_tip m)) _ Z
  hom_comp c := ColouredXGraph.hom_comp_of_couponTrack (A.track_inr ha ha' d c)

end ColouredCobordism.Piece

end FurtherTheory.GraphHQFT

end
