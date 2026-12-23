/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Isomorphism

/-!
# Restricted colourings

A `G`-graph that is embedded in a coloured `G`-graph has a colouring: the colours of its tracks are
those of their images.

## Main definitions

* `FurtherTheory.GraphHQFT.MappedGraph.Embedding.colouring`: this colouring.
-/

open Set CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.MappedGraph.Embedding

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P Q : MappedGraph X x}
  {j : P.space.W → Q.space.W} (F : P.Embedding Q j)
  (hs : ∀ w, j w ∈ Q.graph.support → w ∈ P.graph.support)
  (hp : ∀ p ∈ boundaryPoints P.space ∪ P.points, j p ∈ boundaryPoints Q.space ∪ Q.points)

/-- The degree of a track is that of its image. -/
theorem degree_track {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) :
    GGraph.degree φ (F.track hs hp γ rfl) = GGraph.degree φ γ := by
  rw [← imageDegree_image, F.image_track hs hp, F.imageDegree_cast rfl, imageDegree_image]

/-- The colours of the arcs. -/
def precolouring (u : Precolouring S φ Q.toGGraph) : Precolouring S φ P.toGGraph where
  colour γ := u.colour (F.track hs hp γ rfl)
  colour_mem γ := F.degree_track (φ := φ) hs hp γ ▸ u.colour_mem _
  iso β γ γ' hγ a ha := u.iso (F.detour hs hp β) (F.track hs hp γ rfl) (F.track hs hp γ' rfl)
    (by rw [F.detour_trans_track, hγ]) a (by rw [F.elem_detour, ha])
  iso_refl γ _ _ := u.iso_refl (F.track hs hp γ rfl) _ _
  iso_trans _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    rw [← S.action.compIso_rfl]
    exact (u.compIso_iso rfl _ _ _ _ _ _).symm

/-- The colour for any name of the arc. -/
theorem colour_track (u : Precolouring S φ Q.toGGraph) {p : P.Point} {r : Fin P.graph.arcs}
    (γ : P.Track p (.inl r)) {r' : Fin Q.graph.arcs} (hr : r' = F.arc r)
    {τ : Q.Track (F.point hs hp p) (.inl r')} (hτ : τ = F.track hs hp γ hr) :
    u.colour τ = (F.precolouring hs hp u).colour γ := by
  subst hr hτ
  rfl

/-- The isomorphisms for detours, for any name of the arc. -/
theorem iso_track (u : Precolouring S φ Q.toGGraph) {p q : P.Point} {r : Fin P.graph.arcs}
    {β : P.Detour p q} {γ : P.Track q (.inl r)} {γ' : P.Track p (.inl r)} (hγ : β.trans γ = γ')
    {a : G} (ha : GGraph.elem φ β = a) {r' : Fin Q.graph.arcs} (hr : r' = F.arc r)
    {τ : Q.Track (F.point hs hp q) (.inl r')} (hτ : τ = F.track hs hp γ hr)
    {τ' : Q.Track (F.point hs hp p) (.inl r')} (hτ' : τ' = F.track hs hp γ' hr) (h ha') :
    eqToIso (F.colour_track hs hp u γ' hr hτ') ≪≫ (F.precolouring hs hp u).iso β γ γ' hγ a ha =
      u.iso (F.detour hs hp β) τ τ' h a ha' ≪≫
        (S.action.F a).mapIso (eqToIso (F.colour_track hs hp u γ hr hτ)) := by
  subst hr hτ hτ'
  exact (Iso.refl_trans _).trans ((congrArg (_ ≪≫ ·) ((S.action.F a).mapIso_refl _)).trans
    (Iso.trans_refl _)).symm

variable [RightRigidCategory C]

/-- The objects of corresponding bases of coupons. -/
def baseEq (u : Precolouring S φ Q.toGGraph) {p : P.Point} {c : Fin P.graph.coupons}
    (γ : P.Track p (.inr c)) (top : Bool) :
    u.base (F.couponTrack hs hp γ) top ≅ (F.precolouring hs hp u).base γ top :=
  tensorIso (𝟭 C) (F.length_eq c top) fun i => signedIso (𝟭 C)
    (eqToIso (F.colour_track hs hp u _ (congrArg Prod.fst (F.get_eq c top i))
      (F.leg_couponTrack hs hp γ top i))) (by rw [F.get_eq]; rfl)

theorem baseEq_baseIso (u : Precolouring S φ Q.toGGraph) {p q : P.Point} {c : Fin P.graph.coupons}
    {β : P.Detour p q} {γ : P.Track q (.inr c)} {γ' : P.Track p (.inr c)} (hγ : β.trans γ = γ')
    {a : G} (ha : GGraph.elem φ β = a) (h ha') (top : Bool) :
    F.baseEq hs hp u γ' top ≪≫ (F.precolouring hs hp u).baseIso β γ γ' hγ a ha top =
      u.baseIso (F.detour hs hp β) (F.couponTrack hs hp γ) (F.couponTrack hs hp γ') h a ha' top ≪≫
        (S.action.F a).mapIso (F.baseEq hs hp u γ top) := by
  rw [← transIso_leftUnitor, ← transIso_rightUnitor]
  have hl := F.length_eq c top
  refine (tensorIso_transIso (S.action.F a).rightUnitor hl rfl hl _ _).symm.trans
    (Eq.trans ?_ (tensorIso_transIso (Functor.leftUnitor (S.action.F a)) rfl hl hl _ _))
  refine congrArg (tensorIso (S.action.F a) hl) (funext fun i => ?_)
  have he : (((Q.graph.legs (F.coupon c) top).get i).2 != top) =
      (((P.graph.legs c top).get (i.cast hl)).2 != top) := by rw [F.get_eq]; rfl
  refine (signedIso_transIso (S.action.F a).rightUnitor _ _ he rfl he).symm.trans
    (Eq.trans ?_ (signedIso_transIso (Functor.leftUnitor (S.action.F a)) _ _ rfl he he))
  refine congrArg (signedIso (S.action.F a) · _) ?_
  exact (transIso_rightUnitor _ _).trans ((F.iso_track hs hp u _ _
    (congrArg Prod.fst (F.get_eq c top i)) (F.leg_couponTrack hs hp γ top i)
      (F.leg_couponTrack hs hp γ' top i) _ _).trans (transIso_leftUnitor _ _).symm)

/-- **The colouring of a part.** -/
def colouring (u : Colouring S φ Q.toGGraph) : Colouring S φ P.toGGraph where
  toPrecolouring := F.precolouring hs hp u.toPrecolouring
  hom γ := (F.baseEq hs hp u.toPrecolouring γ false).inv ≫ u.hom (F.couponTrack hs hp γ) ≫
    (F.baseEq hs hp u.toPrecolouring γ true).hom
  hom_natural {p q c} β γ γ' hγ a ha := by
    have hd : (F.detour hs hp β).trans (F.couponTrack hs hp γ) = F.couponTrack hs hp γ' :=
      hγ ▸ map_trans_cast _ _ _ _
    have ha' : GGraph.elem φ (F.detour hs hp β) = a := by rw [F.elem_detour, ha]
    have hn := u.hom_natural _ _ _ hd a ha'
    have h := fun top => congrArg Iso.hom (F.baseEq_baseIso hs hp u.toPrecolouring hγ ha hd ha' top)
    simp only [Iso.trans_hom, Functor.mapIso_hom] at h
    rw [← cancel_epi (F.baseEq hs hp u.toPrecolouring γ' false).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [h true, reassoc_of% hn, reassoc_of% (h false), ← Functor.map_comp, ← Functor.map_comp,
      Iso.hom_inv_id_assoc]

end FurtherTheory.GraphHQFT.MappedGraph.Embedding

end
