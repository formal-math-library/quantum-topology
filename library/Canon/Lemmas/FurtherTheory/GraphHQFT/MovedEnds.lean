/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CompositeIso

/-!
# Other identifications of the ends of a composite

The identifications of the ends of coloured cobordisms can be preceded by diffeomorphisms of the
surfaces that keep tracks and colours.  A composite stays one if this is done for both parts and the
composite with the same diffeomorphisms.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.IsMoved`: one identification is another one,
  preceded by a map of the surface, with the same tracks and colours.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.moveEnds`: composites with other
  identifications of the ends.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The image of a track is determined. -/
theorem GGraph.Iso.mapsTrack_heq {P Q : GGraph X x} (f : P.Iso Q) {p : P.Point} {q q' : Q.Point}
    {e : P.graph.Stratum} {e' e'' : Q.graph.Stratum} {γ : P.Track p e} {γ' : Q.Track q e'}
    {γ'' : Q.Track q' e''} (h : f.MapsTrack γ γ') (h' : f.MapsTrack γ γ'') :
    q = q' ∧ e' = e'' ∧ γ' ≍ γ'' := by
  obtain rfl : q = q' := Subtype.ext ((f.eq_of_mapsTrack h).trans (f.eq_of_mapsTrack h').symm)
  obtain rfl := (f.map_eq_of_mapsTrack h).symm.trans (f.map_eq_of_mapsTrack h')
  exact ⟨rfl, rfl, heq_of_eq (f.mapsTrack_unique h h')⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P Q : ColouredXGraph S φ} {o : Bool}

/-- The identification `t` of an end is `r`, preceded by the map `h` of the surface.  Both determine
the same tracks of arcs, with the same isomorphisms of colours. -/
structure IsMoved (r t : M.EndIso P o) (h : M.M → M.M) : Prop where
  toFun_eq : ∀ m, t.toFun m = r.toFun (h m)
  tip_eq : ∀ a, t.tip a = r.tip a
  point_eq : ∀ {p a} (_ : M.Track p a), t.point p = r.point p
  track_heq : ∀ {p a} (γ : M.Track p a), t.track γ ≍ r.track γ
  colourIso_heq : ∀ {p a} (γ : M.Track p a), t.colourIso γ (t.track γ) (t.mapsTrack_iff.2 rfl) ≍
    r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl)

namespace IsMoved

/-- An automorphism of the graph that keeps tracks and colours gives such identifications. -/
theorem of_carries {r t : M.EndIso P o} {h : M.M → M.M} {f : P.Iso P}
    (ht : ∀ m, t.toDiffeomorph m = r.toDiffeomorph (h m))
    (hf : ∀ {p e} (γ : P.Track p e), f.MapsTrack γ γ)
    (hf' : ∀ {p b} (γ : P.Track p (.inl b)) hb H, f.colourIso hb γ γ H = Iso.refl _)
    (H : r.Carries t (.refl M rfl) f.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h) : r.IsMoved t h := by
  have h₁ {p a} (γ : M.Track p a) : r.point p = t.point p ∧
      (.inl (r.tip a).1 : P.graph.Stratum) = .inl (t.tip a).1 ∧ r.track γ ≍ t.track γ :=
    f.mapsTrack_heq (hf (r.track γ)) (r.mapsTrack_track t f.toGraphIso H.1 γ)
  refine ⟨fun m => congrArg (endIncl P.space o) (ht m), fun a => ?_, fun γ => (h₁ γ).1.symm,
    fun γ => (h₁ γ).2.2.symm, fun {p a} γ => ?_⟩
  · obtain ⟨p, ⟨γ⟩⟩ := P.exists_track (.inl (r.tip a).1)
    rw [r.tip_eq_map t f.toGraphIso H.1 a]
    exact Prod.ext (Sum.inl_injective (f.map_eq_of_mapsTrack (hf γ))) rfl
  · have key : ∀ {q b} {τ : P.Track q (.inl b)} (hb) (h : f.MapsTrack (r.track γ) τ),
        q = r.point p → b = (r.tip a).1 → τ ≍ r.track γ →
          r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl) ≪≫ f.colourIso hb (r.track γ) τ h ≍
            r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl) := by
      rintro _ _ τ hb h rfl rfl hτ
      obtain rfl := eq_of_heq hτ
      exact heq_of_eq (by rw [hf']; exact Iso.trans_refl _)
    have h₂ := r.mapsTrack_track t f.toGraphIso H.1 γ
    rw [(carries_iff.1 H).2 γ (tip_fst_eq f H.1 a) h₂]
    exact key (tip_fst_eq f H.1 a) h₂ (h₁ γ).1.symm (Sum.inl_injective (h₁ γ).2.1.symm)
      (h₁ γ).2.2.symm

/-- The relation of the identifications of two ends is kept. -/
theorem carries {r r' : M.EndIso P o} {s s' : M.EndIso Q o} {h : M.M → M.M} (hr : r.IsMoved r' h)
    (hs : s.IsMoved s' h) {j : P.space.W → Q.space.W}
    {w : ∀ (p : P.Point) (q : Q.Point) (b : Fin P.graph.arcs) (b' : Fin Q.graph.arcs)
      (τ : P.Track p (.inl b)) (τ' : Q.Track q (.inl b')),
        (P.colouring.colour τ ≅ Q.colouring.colour τ') → Prop}
    (H : r.Carries s (.refl M rfl) j w) : r'.Carries s' (.refl M rfl) j w := by
  rw [carries_refl_iff] at H ⊢
  refine ⟨fun m => ?_, fun {p a} γ f hw => ?_⟩
  · exact (hs.toFun_eq _).trans ((H.1 _).trans (congrArg j (hr.toFun_eq m)).symm)
  · have key : ∀ {q q' b b'} {τ : P.Track q (.inl b)} {τ' : Q.Track q' (.inl b')}
        {i : M.colour γ ≅ P.colouring.colour τ} {i' : M.colour γ ≅ Q.colouring.colour τ'} {f},
        q = r.point p → b = (r.tip a).1 → τ ≍ r.track γ →
        i ≍ r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl) →
        q' = s.point p → b' = (s.tip a).1 → τ' ≍ s.track γ →
        i' ≍ s.colourIso γ (s.track γ) (s.mapsTrack_iff.2 rfl) → w q q' b b' τ τ' f →
          i' = i ≪≫ f := by
      rintro _ _ _ _ τ τ' i i' f rfl rfl hτ hi rfl rfl hτ' hi' hw
      obtain rfl := eq_of_heq hτ
      obtain rfl := eq_of_heq hτ'
      obtain rfl := eq_of_heq hi
      obtain rfl := eq_of_heq hi'
      exact H.2 γ f hw
    exact key (hr.point_eq γ) (congrArg Prod.fst (hr.tip_eq a)) (hr.track_heq γ)
      (hr.colourIso_heq γ) (hs.point_eq γ) (congrArg Prod.fst (hs.tip_eq a)) (hs.track_heq γ)
      (hs.colourIso_heq γ) hw

/-- The track and the colours are those that the other identification gives. -/
theorem heq {r t : M.EndIso P o} {h : M.M → M.M} (H : r.IsMoved t h) {p : M.Point} {a : M.marks}
    (γ : M.Track p a) {q : P.Point} {τ : P.Track q (.inl (t.tip a).1)}
    (h₁ : MarkedSurface.MapsTrack t.toFun γ τ) : q = r.point p ∧ τ ≍ r.track γ ∧
      t.colourIso γ τ h₁ ≍ r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl) := by
  obtain rfl := t.eq_point h₁
  obtain rfl := t.mapsTrack_iff.1 h₁
  exact ⟨H.point_eq γ, H.track_heq γ, H.colourIso_heq γ⟩

end IsMoved

end ColouredSurface.EndIso

namespace ColouredCobordism

variable {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}

/-- The morphism of an inserted coupon, for isomorphisms of colours that are given otherwise. -/
theorem Junction.hom_eq_of_heq {Q : ColouredXGraph S φ} {h : Q.mapClass.Rep}
    {g : XCobordism.Gluing P.bare R.bare Q.bare _} {F₀ : P.toColouredXGraph.Part Q h g.j₀}
    {F₁ : R.toColouredXGraph.Part Q h g.j₁} {a : M.marks} (J : P.Junction R g F₀ F₁ a)
    {m : M.Point} {γ : M.Track m a} {p : P.Point} {r : R.Point}
    {b₀ : Fin P.graph.arcs} {b₁ : Fin R.graph.arcs} (e₀ : b₀ = (P.target.tip a).1)
    (e₁ : b₁ = (R.source.tip a).1) {γ₀ : P.Track p (.inl b₀)} {γ₁ : R.Track r (.inl b₁)}
    {i₀ : M.colour γ ≅ P.colouring.colour γ₀} {i₁ : M.colour γ ≅ R.colouring.colour γ₁}
    (h₀ : p = P.target.point m ∧ γ₀ ≍ P.target.track γ ∧
      i₀ ≍ P.target.colourIso γ (P.target.track γ) (P.target.mapsTrack_iff.2 rfl))
    (h₁ : r = R.source.point m ∧ γ₁ ≍ R.source.track γ ∧
      i₁ ≍ R.source.colourIso γ (R.source.track γ) (R.source.mapsTrack_iff.2 rfl)) {q : Q.Point}
    (ρ : Q.Track q (.inr J.coupon)) (b : G)
    (hn : (Q.graph.legs J.coupon false).length = (Q.graph.legs J.coupon true).length)
    (hr₀ : ∀ l, ((Q.graph.legs J.coupon false).get l).1 = F₀.arc b₀)
    (hr₁ : ∀ l, ((Q.graph.legs J.coupon true).get l).1 = F₁.arc b₁)
    (hb₀ : ∀ l, GGraph.DiffersBy φ h F₀.map (GGraph.leg ρ false l) γ₀ b)
    (hb₁ : ∀ l, GGraph.DiffersBy φ h F₁.map (GGraph.leg ρ true l) γ₁ b)
    (hs : ∀ l, (((Q.graph.legs J.coupon false).get l).2 != false) =
      (((Q.graph.legs J.coupon true).get (l.cast hn)).2 != true)) :
    Q.colouring.hom ρ = Iso.hom (X := Q.colouring.base ρ false) (Y := Q.colouring.base ρ true)
      (tensorIso (𝟭 C) hn fun l => signedIso (𝟭 C)
        (F₀.colourIso (GGraph.leg ρ false l) γ₀ (hr₀ l) b (hb₀ l) ≪≫
          (S.action.F b).mapIso (i₀.symm ≪≫ i₁) ≪≫
            (F₁.colourIso (GGraph.leg ρ true (l.cast hn)) γ₁ (hr₁ _) b (hb₁ _)).symm) (hs l)) := by
  obtain ⟨rfl, hγ₀, hi₀⟩ := h₀
  obtain ⟨rfl, hγ₁, hi₁⟩ := h₁
  subst e₀ e₁
  obtain rfl := eq_of_heq hγ₀
  obtain rfl := eq_of_heq hγ₁
  obtain rfl := eq_of_heq hi₀
  obtain rfl := eq_of_heq hi₁
  exact J.hom_eq γ _ (P.target.mapsTrack_iff.2 rfl) _ (R.source.mapsTrack_iff.2 rfl) ρ b _ _

variable {Q : ColouredCobordism L N} (D : P.Composite R Q) {s : L.EndIso P.toColouredXGraph false}
  {t : M.EndIso P.toColouredXGraph true} {s₁ : M.EndIso R.toColouredXGraph false}
  {t₁ : N.EndIso R.toColouredXGraph true} {s' : L.EndIso Q.toColouredXGraph false}
  {t' : N.EndIso Q.toColouredXGraph true} {hL : L.M → L.M} {hM : M.M → M.M} {hN : N.M → N.M}
  (hs : P.source.IsMoved s hL) (ht : P.target.IsMoved t hM) (hs₁ : R.source.IsMoved s₁ hM)
  (ht₁ : R.target.IsMoved t₁ hN) (hs' : Q.source.IsMoved s' hL) (ht' : Q.target.IsMoved t' hN)

/-- **Composites with other identifications of the ends.** -/
def Composite.moveEnds : Composite (P := ⟨P.toColouredXGraph, s, t⟩)
    (R := ⟨R.toColouredXGraph, s₁, t₁⟩) ⟨Q.toColouredXGraph, s', t'⟩ where
  toManifoldGluing := { D.toManifoldGluing with
    glue := fun m => by
      obtain ⟨m, rfl⟩ := t.toDiffeomorph.surjective m
      refine (congrArg D.j₀ (ht.toFun_eq m)).trans ((D.glue_apply _).trans
        ((congrArg D.j₁ (hs₁.toFun_eq m)).symm.trans
          (congrArg (fun m => D.j₁ (R.space.incl₀ m)) ?_)))
      exact (congrArg s₁.toDiffeomorph (t.toDiffeomorph.symm_apply_apply m)).symm }
  gluedMap := D.gluedMap
  part₀ := D.part₀
  part₁ := D.part₁
  map_eq := D.map_eq
  junction a :=
    { coupon := (D.junction a).coupon
      coupon_mid := (D.junction a).coupon_mid.trans (congrArg D.j₀ ((P.target.toFun_mark a).trans
        ((congrArg P.graph.tip (ht.tip_eq a).symm).trans (t.toFun_mark a).symm)))
      legs_bottom := ht.tip_eq a ▸ (D.junction a).legs_bottom
      legs_top := hs₁.tip_eq a ▸ (D.junction a).legs_top
      bottom_eq := ht.tip_eq a ▸ (D.junction a).bottom_eq
      top_eq := hs₁.tip_eq a ▸ (D.junction a).top_eq
      hom_eq := fun γ _ γ₀ h₀ _ γ₁ h₁ _ ρ b hb₀ hb₁ => by
        have h₂ := (D.junction a).legs_bottom
        have h₃ := (D.junction a).legs_top
        have e₀ := congrArg Prod.fst (ht.tip_eq a)
        have e₁ := congrArg Prod.fst (hs₁.tip_eq a)
        have h₄ := (P.target.sign_eq a).symm.trans (R.source.sign_eq a)
        exact ((D.junction a).hom_eq_of_heq e₀ e₁ (ht.heq γ h₀) (hs₁.heq γ h₁) ρ b
          (by rw [h₂, h₃]; rfl) (by simp [h₂, e₀]) (by simp [h₃, e₁]) hb₀ hb₁
            (by simpa [h₂, h₃] using h₄)).trans rfl }
  bijective_arc := D.bijective_arc
  bijective_coupon := D.bijective_coupon
  points_eq := by
    obtain ⟨p, hp, h⟩ := D.points_eq
    refine ⟨p, fun w hw => ?_, h⟩
    obtain ⟨m, hm, rfl⟩ := hp hw
    obtain ⟨m', hm', h'⟩ :=
      t.image_basepoints.superset (P.target.image_basepoints.subset ⟨m, hm, rfl⟩)
    exact ⟨m', hm', congrArg (fun m => D.j₀ (P.space.incl₁ m)) h'⟩
  source_eq := hs.carries hs' D.source_eq
  target_eq := ht₁.carries ht' D.target_eq

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
