/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Carries
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Cobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Coupon

/-!
# Isomorphisms of graphs without coupons that carry no arcs

Isomorphic coloured `G`-graphs are isomorphic without the coupons that carry no arcs, for a target
`K(G, 1)`.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.Iso.tied`, `FurtherTheory.GraphHQFT.ColouredXGraph.Iso.tied`: the
  isomorphisms of the reduced graphs.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.carries_tied`: they carry identifications of ends
  as before.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open GGraph

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace GGraph.Iso

variable {P Q : GGraph X x} (f : P.Iso Q)

/-- The image of a coupon with arcs. -/
def tiedCoupon : Fin P.graph.dropLone.coupons ≃ Fin Q.graph.dropLone.coupons :=
  P.graph.tied.trans <| (f.coupon.subtypeEquiv fun c =>
    not_congr (by simp [RibbonGraph.IsLone, f.legs_eq])).trans Q.graph.tied.symm

/-- The coupons with arcs are carried as before. -/
theorem tied_tiedCoupon (c : Fin P.graph.dropLone.coupons) :
    (Q.graph.tied (f.tiedCoupon c) : Fin Q.graph.coupons) = f.coupon (P.graph.tied c) :=
  congrArg Subtype.val (Q.graph.tied.apply_symm_apply _)

/-- The strata of the reduced graphs correspond to each other. -/
theorem image_face_dropLone (e : P.graph.dropLone.Stratum) :
    f.toDiffeomorph '' ((P.graph.dropLone.rise e · 0) '' P.graph.dropLone.face e) =
      (Q.graph.dropLone.rise (e.map f.arc f.tiedCoupon) · 0) ''
        Q.graph.dropLone.face (e.map f.arc f.tiedCoupon) := by
  rcases e with r | c
  · exact f.image_face (.inl r)
  · refine (f.image_face (.inr (P.graph.tied c))).trans ?_
    rw [Sum.map_inr, ← f.tied_tiedCoupon c]
    rfl

/-- The reduced graphs correspond to each other. -/
theorem image_support_dropLone :
    f.toDiffeomorph '' P.graph.dropLone.support = Q.graph.dropLone.support := by
  have key : ∀ {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W),
      Γ.support = ⋃ e, (Γ.rise e · 0) '' Γ.face e := fun Γ => by
    ext
    simp [Γ.mem_support_iff]
  rw [key, key, image_iUnion]
  exact (iUnion_congr f.image_face_dropLone).trans
    ((Equiv.sumCongr f.arc f.tiedCoupon).surjective.iUnion_comp fun e =>
      (Q.graph.dropLone.rise e · 0) '' Q.graph.dropLone.face e)

/-- The base points of the reduced graphs correspond to each other. -/
theorem image_tiedPoints : f.toDiffeomorph '' P.tiedPoints = Q.tiedPoints := by
  have hi : Function.Injective f.toDiffeomorph := f.toDiffeomorph.injective
  ext w
  obtain ⟨w, rfl⟩ : ∃ v, f.toDiffeomorph v = w := f.toDiffeomorph.surjective w
  have h : f.toDiffeomorph '' connectedComponent w = connectedComponent (f.toDiffeomorph w) := by
    have h := f.toDiffeomorph.toHomeomorph.image_connectedComponentIn (mem_univ w)
    rwa [image_univ, f.toDiffeomorph.toHomeomorph.surjective.range_eq, connectedComponentIn_univ,
      connectedComponentIn_univ] at h
  rw [hi.mem_set_image]
  refine and_congr (f.image_points ▸ hi.mem_set_image.symm) ?_
  rw [← f.image_support_dropLone, ← h, ← image_inter hi, image_nonempty]

variable {G : Type w'} [Group G] (T : PointedEilenbergMacLaneOne G X x)

/-- **Isomorphic `G`-graphs have isomorphic reduced graphs.** -/
def tied : (P.tied T).Iso (Q.tied T) where
  toDiffeomorph := f.toDiffeomorph
  isPreserving := f.isPreserving
  image_boundaryPoints := f.image_boundaryPoints
  image_points := f.image_tiedPoints
  arc := f.arc
  coupon := f.tiedCoupon
  legs_eq c top := by
    refine Eq.trans ?_ (f.legs_eq (P.graph.tied c) top)
    exact congrArg (Q.graph.legs · top) (f.tied_tiedCoupon c)
  image_face := f.image_face_dropLone
  framing_eq e p hp q hq h := by
    rcases e with r | c
    · exact f.framing_eq (.inl r) p hp q hq h
    · have key := f.framing_eq (.inr (P.graph.tied c)) p hp q hq
      rw [Sum.map_inr, ← f.tied_tiedCoupon c] at key
      exact key h
  mapClass_eq := by
    have hi : Function.Injective f.toDiffeomorph := f.toDiffeomorph.injective
    have hA : ∀ w ∈ boundaryPoints P.space ∪ P.tiedPoints,
        f.toDiffeomorph w ∈ boundaryPoints Q.space ∪ Q.tiedPoints := fun w hw => by
      rw [← f.image_boundaryPoints, ← f.image_tiedPoints, ← image_union]
      exact mem_image_of_mem _ hw
    let F : C(↥P.graph.dropLone.supportᶜ, ↥Q.graph.dropLone.supportᶜ) :=
      ⟨fun w => ⟨f.toDiffeomorph w, fun h => w.2 (hi.mem_set_image.1
        (f.image_support_dropLone ▸ h))⟩,
        (f.toDiffeomorph.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hF : MapsTo F (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.tiedPoints))
      (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.tiedPoints)) := fun w => hA w.1
    obtain ⟨g, hg⟩ := Quotient.exists_rep (Q.tiedClass T)
    obtain ⟨h, hh⟩ := Quotient.exists_rep Q.mapClass
    refine ⟨⟨g.comap F hF, (P.bijective_comap_offTied T).1 ?_⟩, ⟨g, hg⟩,
      fun w w' hw => congrArg g.1 (Subtype.ext hw)⟩
    refine Eq.trans ?_ (P.comap_tiedClass T).symm
    have := Q.comap_tiedClass T
    rw [← hg, ← hh] at this
    rw [← f.comap_mapClass, ← hh]
    exact congrArg (HQFT.BasedMap.HomotopyClass.comap f.mapCompl fun w => hA w.1) this

variable {f T} {p p' : (P.tied T).Point} {q q' : (Q.tied T).Point}

/-- The images of detours are the same for both graphs. -/
theorem MapsDetour.lift {β : (P.tied T).Detour p p'} {β' : (Q.tied T).Detour q q'}
    (h : (f.tied T).MapsDetour β β') : f.MapsDetour (liftDetour β) (liftDetour β') := by
  obtain ⟨δ, δ', rfl, rfl, h⟩ := h
  replace h : ∀ s, δ' s = (f.tied T).mapCompl (δ s) := fun s => Subtype.ext (h s)
  have hq : q.1 = (f.tied T).mapCompl p.1 := by simpa using h 0
  have hq' : q'.1 = (f.tied T).mapCompl p'.1 := by simpa using h 1
  refine (f.mapsDetour_iff (p := old p) (p' := old p') (q := old q) (q' := old q')
    (Subtype.ext (congrArg Subtype.val hq :)) (Subtype.ext (congrArg Subtype.val hq' :))).2
      (RibbonGraph.liftTied_eq_iff.2 ?_)
  obtain ⟨δ₀, hδ₀⟩ := Path.Homotopic.Quotient.mk_surjective
    (liftDetour (p := p) (q := p') (T := T) (.mk δ))
  rw [← hδ₀]
  have h₁ : Path.Homotopic.Quotient.mk δ' =
      ((Path.Homotopic.Quotient.mk δ).map (f.tied T).mapCompl).cast hq hq' :=
    congrArg _ (Path.ext (funext h))
  rw [h₁, RibbonGraph.liftTied_eq_iff.1 hδ₀.symm]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- A track of any stratum off the reduced graph gives one off the graph. -/
def liftStratum : ∀ {e : (P.tied T).graph.Stratum}, (P.tied T).Track p e →
    P.Track (old p) (e.map id fun c => (P.graph.tied c).1)
  | .inl _, γ => liftTrack γ
  | .inr _, γ => liftCoupon γ

/-- The images of tracks are the same for both graphs. -/
theorem MapsTrack.lift {e : (P.tied T).graph.Stratum} {γ : (P.tied T).Track p e}
    {γ' : (Q.tied T).Track q (e.map f.arc f.tiedCoupon)} (h : (f.tied T).MapsTrack γ γ') :
    f.MapsTrack (liftStratum γ) (liftStratum γ') := by
  have hq : (old q).1 = f.mapCompl (old p).1 :=
    Subtype.ext (congrArg Subtype.val ((f.tied T).eq_of_mapsTrack h) :)
  have he : (e.map f.arc f.tiedCoupon).map id (fun c => (Q.graph.tied c).1) =
      (e.map id fun c => (P.graph.tied c).1).map f.arc f.coupon := by
    cases e
    exacts [rfl, congrArg _ (f.tied_tiedCoupon _)]
  obtain ⟨δ, hδ⟩ : ∃ δ, f.MapsTrack (q := old q)
      (e' := (e.map f.arc f.tiedCoupon).map id fun c => (Q.graph.tied c).1) (liftStratum γ) δ := by
    rw [he]
    exact f.exists_mapsTrack hq _
  suffices h' : liftStratum γ' = δ from h' ▸ hδ
  rcases e with r | c <;>
  refine RibbonGraph.liftTied_eq_iff.2 ((f.tied T).mapsTrack_unique h ?_) <;>
  obtain ⟨w, w', α, α', ρ, ρ', hγ, rfl, H⟩ := hδ <;>
  exact ⟨P.graph.offTied w, Q.graph.offTied w', α.map P.graph.offTied.continuous,
    α'.map Q.graph.offTied.continuous, ρ.map P.graph.offTied.continuous,
    ρ'.map Q.graph.offTied.continuous,
    (congrArg Path.Homotopic.Quotient.mk (Path.map_trans α ρ _).symm).trans
      (RibbonGraph.liftTied_eq_iff.1 hγ.symm).symm,
    congrArg Path.Homotopic.Quotient.mk (Path.map_trans α' ρ' _).symm, H⟩

/-- The images of tracks of arcs are the same for both graphs. -/
theorem MapsTrack.liftTrack {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs} (hr : r' = f.arc r)
    {γ : (P.tied T).Track p (.inl r)} {γ' : (Q.tied T).Track q (.inl r')}
    (h : (f.tied T).MapsTrack γ γ') : f.MapsTrack (liftTrack γ) (GGraph.liftTrack γ') := by
  subst hr
  exact lift (e := .inl r) h

end GGraph.Iso

variable {G : Type w'} [Group G] {T : PointedEilenbergMacLaneOne G X x} {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C]

namespace ColouredXGraph.Iso

/-- The morphism of a coupon that is known to be the image of another one. -/
theorem hom_comp_of_coupon_eq {φ : FundamentalGroup.Concat X x ≃* G} {S : BraidedGCrossed k G C}
    {P Q : ColouredXGraph S φ} (F : P.Iso Q) {c : Fin P.graph.coupons}
    {c' : Fin Q.graph.coupons} (hc : c' = F.coupon c) {p : P.Point} {q : Q.Point}
    (γ : P.Track p (.inr c)) (γ' : Q.Track q (.inr c')) (hγ : F.MapsTrack γ γ')
    (hl : ∀ top, (Q.graph.legs c' top).length = (P.graph.legs c top).length)
    (hr : ∀ top i, ((Q.graph.legs c' top).get i).1 =
      F.arc ((P.graph.legs c top).get (i.cast (hl top))).1)
    (hs : ∀ top i, (((Q.graph.legs c' top).get i).2 != top) =
      (((P.graph.legs c top).get (i.cast (hl top))).2 != top))
    (h : ∀ top i, F.MapsTrack (leg γ top (i.cast (hl top))) (leg γ' top i)) :
    let E (top : Bool) : Q.colouring.base γ' top ≅ P.colouring.base γ top :=
      tensorIso (𝟭 C) (hl top) fun i =>
        signedIso (𝟭 C) (F.colourIso (hr top i) _ _ (h top i)).symm (hs top i)
    (E false).hom ≫ P.colouring.hom γ = Q.colouring.hom γ' ≫ (E true).hom := by
  subst hc
  exact F.hom_comp γ γ' hγ h

variable {S : BraidedGCrossed k G C} {P Q : ColouredXGraph S T.fundamentalGroupEquiv} (F : P.Iso Q)

/-- The isomorphisms of colours for other names of the tracks. -/
theorem signedIso_congr {p : P.Point} {q : Q.Point} {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs}
    {γ ρ : P.Track p (.inl r)} (h : γ = ρ) {γ' ρ' : Q.Track q (.inl r')} (h' : γ' = ρ') {hr hγ hρ}
    {e e' : Bool} (he : e = e') : signedIso (𝟭 C) (F.colourIso hr γ γ' hγ).symm he ≍
      signedIso (𝟭 C) (F.colourIso hr ρ ρ' hρ).symm he := by
  subst h h'
  rfl

/-- **Isomorphic coloured `G`-graphs have isomorphic reduced graphs.** -/
def tied : P.tied.Iso Q.tied where
  toGraphIso := F.toGraphIso.tied T
  colourIso hr γ γ' h := F.colourIso hr (liftTrack γ) (liftTrack γ')
    (GGraph.Iso.MapsTrack.liftTrack (f := F.toGraphIso) (T := T) hr h)
  colourIso_detour hr β β' hβ γ γ' h ρ ρ' hρ hρ' h' b hb hb' :=
    F.colourIso_detour hr (liftDetour β) (liftDetour β') hβ.lift _ _ _ _ _
      ((liftDetour_trans_track β γ).trans (congrArg _ hρ))
      ((liftDetour_trans_track β' γ').trans (congrArg _ hρ')) _ b ((elem_liftDetour β).trans hb)
      ((elem_liftDetour β').trans hb')
  hom_comp {_ _ c} γ γ' hγ h := by
    have hl top := RibbonGraph.length_of_eq_map ((F.toGraphIso.tied T).legs_eq c top)
    have hr top i := RibbonGraph.get_of_eq_map ((F.toGraphIso.tied T).legs_eq c top) i
    have h' top i := GGraph.Iso.MapsTrack.liftTrack (f := F.toGraphIso) (T := T)
      (congrArg Prod.fst (hr top i)) (h top i)
    have h₁ : ∀ top i, F.MapsTrack (leg (liftCoupon γ) top (i.cast (hl top)))
        (leg (liftCoupon γ') top i) := fun top i =>
      leg_liftCoupon γ' top i ▸ leg_liftCoupon γ top (i.cast (hl top)) ▸ h' top i
    intro E
    exact (Colouring.hom_tied_comp (𝟭 C) P.colouring Q.colouring (h := hl)
      (fun top i => F.signedIso_congr (leg_liftCoupon γ top _) (leg_liftCoupon γ' top i)
        (hr := congrArg Prod.fst (hr top i)) (hγ := h' top i) (hρ := h₁ top i)
        (congrArg (fun a => a.2 != top) (hr top i)))
      (F.hom_comp_of_coupon_eq (F.tied_tiedCoupon c) (liftCoupon γ) (liftCoupon γ')
        (GGraph.Iso.MapsTrack.lift (e := .inr c) hγ) hl (fun top i => congrArg Prod.fst (hr top i))
        (fun top i => congrArg (fun a => a.2 != top) (hr top i)) h₁).symm).symm

end ColouredXGraph.Iso

variable {S : BraidedGCrossed k G C} {M N : ColouredSurface S T.fundamentalGroupEquiv}

/-- Identifications of ends that correspond to each other do so for the reduced graphs. -/
theorem ColouredSurface.EndIso.carries_tied {P Q : ColouredXGraph S T.fundamentalGroupEquiv}
    {o : Bool} {r : M.EndIso P o} {s : M.EndIso Q o} {F : P.Iso Q}
    (H : r.Carries s (.refl M rfl) F.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h) :
    r.tied.Carries s.tied (.refl M rfl) F.tied.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = F.tied.colourIso hr τ τ' h :=
  ⟨H.1, fun γ _ _ τ h τ' h' f ⟨hr, _, e⟩ => H.2 γ (liftTrack τ)
    (h.liftTrack (P := P.toXGraph) r.mem_boundary) (liftTrack τ')
      (h'.liftTrack (P := Q.toXGraph) s.mem_boundary) f ⟨hr, _, e⟩⟩

end FurtherTheory.GraphHQFT
