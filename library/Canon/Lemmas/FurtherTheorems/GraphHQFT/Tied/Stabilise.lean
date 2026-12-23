/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Cobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Equal
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Insertion

/-!
# Stabilisation and coupons that carry no arcs

A coupon that is inserted in an arc of a coloured `G`-graph is also inserted in the graph without
the coupons that carry no arcs.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.tied_stabilise`: both coloured graphs are equal.
* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_tied_stabilise`: the same for cobordisms.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open HQFT (BasedMap)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open GGraph RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {T : PointedEilenbergMacLaneOne G X x}

/-- A class of paths to an equal point. -/
theorem heq_quotient_cast {Y : Type*} [TopologicalSpace Y] {a b b' : Y} (e : b' = b)
    (p : Path.Homotopic.Quotient a b) : p ≍ p.cast rfl e := by
  subst e
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

namespace GGraph

variable {P : GGraph X x} {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ)
  (h : Disjoint P.points Γ.support)

/-- The base points of the reduced graph. -/
theorem tiedPoints_stabilise : (P.stabilise J h).tiedPoints = P.tiedPoints := by
  refine Set.ext fun p => and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨w, hw, hΓ⟩
    obtain ⟨v, hv, hvw⟩ := J.dropLone.exists_mem_support hΓ
    exact ⟨v, connectedComponent_eq hw ▸ hvw, hv⟩
  · rintro ⟨w, hw, hΓ⟩
    exact ⟨w, hw, J.dropLone.support_subset hΓ⟩

include h in
/-- The base points of the reduced graph are off the new coupon. -/
theorem disjoint_tiedPoints : Disjoint P.tiedPoints Γ.dropLone.support :=
  h.mono (fun _ h => h.1) Γ.support_dropLone_subset

variable (T) in
/-- The class of maps off the reduced graph. -/
theorem tiedClass_stabilise (h' : Disjoint (P.tied T).points Γ.dropLone.support) :
    ((P.tied T).stabilise J.dropLone h').mapClass.comap (.id _)
      (fun _ hp => hp.imp_right fun hp => (tiedPoints_stabilise J h).le hp) =
        (P.stabilise J h).tiedClass T := by
  refine ((P.stabilise J h).bijective_comap_offTied T).1 ?_
  refine Eq.trans ?_ ((P.stabilise J h).comap_tiedClass T).symm
  have hp : MapsTo J.incl (Subtype.val ⁻¹' (boundaryPoints P.space ∪ (P.stabilise J h).tiedPoints))
      (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.tiedPoints)) := fun _ hp =>
    hp.imp_right fun hp => (tiedPoints_stabilise J h).le hp
  have h₁ := congrArg (BasedMap.HomotopyClass.comap J.incl hp) (P.comap_tiedClass T)
  refine Eq.trans ?_ (h₁.trans ?_)
  · change BasedMap.HomotopyClass.comap _ _ (BasedMap.HomotopyClass.comap _ _
      (BasedMap.HomotopyClass.comap _ _ (P.tiedClass T))) = _
    induction P.tiedClass T using Quotient.ind
    rfl
  · change _ = BasedMap.HomotopyClass.comap _ _ (BasedMap.HomotopyClass.comap _ _ P.mapClass)
    induction P.mapClass using Quotient.ind
    rfl

/-- The tracks of an arc that a track of one of its pieces gives. -/
theorem arcTrack_liftTrack (h' : Disjoint (P.tied T).points Γ.dropLone.support)
    {q : ↥Γ.dropLone.supportᶜ} (hq hq') {r : Fin Γ.arcs}
    (γ : Path.Homotopic.Quotient q (Γ.dropLone.copy (.inl r))) :
    arcTrack J h (liftTrack (P := P.stabilise J h) (T := T) (p := ⟨q, hq⟩) γ) =
      liftTrack (P := P) (T := T) (p := oldPoint (P := P.tied T) J.dropLone h' ⟨q, hq'⟩)
        (arcTrack (P := P.tied T) J.dropLone h' (p := ⟨q, hq'⟩) γ) := by
  obtain ⟨δ, rfl⟩ : ∃ δ : (P.stabilise J h).Track (old (P := P.stabilise J h) (T := T) ⟨q, hq⟩)
      (.inl r), δ.map Γ.offTied = γ := ⟨_, map_liftTied (Γ := Γ)
        (w := (old (P := P.stabilise J h) (T := T) ⟨q, hq⟩).1) (v := Γ.copy (.inl r)) γ⟩
  have e : liftTrack (P := P.stabilise J h) (T := T) (p := ⟨q, hq⟩) (δ.map Γ.offTied) = δ :=
    liftTied_map δ
  rw [e]
  refine (liftTied_eq_iff.2 ?_).symm
  refine Eq.trans ?_ (map_trans_class _ _ _).symm
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  rfl

/-- The detours. -/
theorem map_liftDetour (h' : Disjoint (P.tied T).points Γ.dropLone.support)
    {p q : ↥Γ.dropLone.supportᶜ} (hp hp' hq hq') (β : Path.Homotopic.Quotient p q) :
    (liftDetour (P := P.stabilise J h) (T := T) (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) β).map J.incl =
      liftDetour (P := P) (T := T) (p := oldPoint (P := P.tied T) J.dropLone h' ⟨p, hp'⟩)
        (q := oldPoint (P := P.tied T) J.dropLone h' ⟨q, hq'⟩) (β.map J.dropLone.incl) := by
  obtain ⟨δ, rfl⟩ : ∃ δ : (P.stabilise J h).Detour (old (P := P.stabilise J h) (T := T) ⟨p, hp⟩)
      (old (P := P.stabilise J h) (T := T) ⟨q, hq⟩), δ.map Γ.offTied = β :=
    ⟨_, map_liftTied (Γ := Γ) (w := (old (P := P.stabilise J h) (T := T) ⟨p, hp⟩).1)
      (v := (old (P := P.stabilise J h) (T := T) ⟨q, hq⟩).1) β⟩
  have e : liftDetour (P := P.stabilise J h) (T := T) (p := ⟨p, hp⟩) (q := ⟨q, hq⟩)
    (δ.map Γ.offTied) = δ := liftTied_map δ
  rw [e]
  refine (liftTied_eq_iff.2 ?_).symm
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  rfl

/-- The tracks of the other coupons. -/
theorem map_liftCoupon (h' : Disjoint (P.tied T).points Γ.dropLone.support)
    {q : ↥Γ.dropLone.supportᶜ} (hq hq') {d : Fin P.graph.dropLone.coupons}
    (γ : Path.Homotopic.Quotient q (Γ.dropLone.copy (.inr (J.dropLone.coupon (some d))))) :
    (liftCoupon (P := P.stabilise J h) (T := T) (p := ⟨q, hq⟩) γ).map J.incl ≍
      liftCoupon (P := P) (T := T) (p := oldPoint (P := P.tied T) J.dropLone h' ⟨q, hq'⟩)
        (couponTrack (P := P.tied T) J.dropLone h' (p := ⟨q, hq'⟩) γ) := by
  obtain ⟨δ, rfl⟩ : ∃ δ : (P.stabilise J h).Track (old (P := P.stabilise J h) (T := T) ⟨q, hq⟩)
      (.inr (Γ.tied (J.dropLone.coupon (some d))).1), δ.map Γ.offTied = γ :=
    ⟨_, map_liftTied (Γ := Γ) (w := (old (P := P.stabilise J h) (T := T) ⟨q, hq⟩).1)
      (v := Γ.copy (.inr (Γ.tied (J.dropLone.coupon (some d))))) γ⟩
  have e : liftCoupon (P := P.stabilise J h) (T := T) (p := ⟨q, hq⟩) (δ.map Γ.offTied) = δ :=
    liftTied_map δ
  rw [e]
  have hh : J.incl (Γ.copy (.inr (Γ.tied (J.dropLone.coupon (some d))))) =
    P.graph.copy (.inr (P.graph.tied d)) :=
      Subtype.ext (congrArg Subtype.val (J.dropLone.incl_coupon d) :)
  refine (heq_quotient_cast hh.symm _).trans (heq_of_eq (liftTied_eq_iff.2 ?_).symm)
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  rfl

end GGraph

/-- Composites with identities. -/
theorem eqToHom_comp_comp_heq {C : Type u} [Category.{v} C] {A A' B B' : C} (e : A = A')
    (e' : B' = B) (f : A' ⟶ B') : eqToHom e ≫ f ≫ eqToHom e' ≍ f :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C}

/-- The isomorphisms of equal detours and tracks. -/
theorem Precolouring.iso_heq {φ : FundamentalGroup.Concat X x ≃* G} {P : GGraph X x}
    (u : Precolouring S φ P) {p q : P.Point} {r : Fin P.graph.arcs} {β β' : P.Detour p q}
    {γ ρ : P.Track q (.inl r)} {γ' ρ' : P.Track p (.inl r)} (hβ : β = β') (hγ : γ = ρ)
    (hγ' : γ' = ρ') (a : G) (h₁ h₂ h₁' h₂') :
    u.iso β γ γ' h₁ a h₂ ≍ u.iso β' ρ ρ' h₁' a h₂' := by
  subst hβ hγ hγ'
  rfl

variable [RightRigidCategory C]

section Hom

variable {φ : FundamentalGroup.Concat X x ≃* G} {P : GGraph X x} (v : Colouring S φ P)
  {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support)
  {p : (P.stabilise J h).Point} {c : Fin Γ.coupons} (γ : (P.stabilise J h).Track p (.inr c))

/-- The morphism of the new coupon is an identity. -/
theorem Colouring.exists_stabiliseHom_eq (hc : c = J.coupon none) :
    ∃ e, v.stabiliseHom J h γ = eqToHom e := by
  subst hc
  exact ⟨_, v.stabiliseHom_none J h γ⟩

/-- The morphisms of the other coupons are those of the graph. -/
theorem Colouring.stabiliseHom_heq {d : Fin P.graph.coupons} (hc : c = J.coupon (some d))
    {ρ : P.Track (oldPoint J h p) (.inr d)} (hρ : γ.map J.incl ≍ ρ) :
    v.stabiliseHom J h γ ≍ v.hom ρ := by
  subst hc
  obtain rfl : couponTrack J h γ = ρ := eq_of_heq ((heq_quotient_cast _ _).symm.trans hρ)
  rw [v.stabiliseHom_some J h γ]
  exact eqToHom_comp_comp_heq _ _ _

end Hom

variable (P : ColouredXGraph S T.fundamentalGroupEquiv) {Γ : RibbonGraph P.space}
  (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support)

/-- **Stabilisation of the graph without the coupons that carry no arcs.** -/
theorem ColouredXGraph.tied_stabilise (h' : Disjoint P.tied.points Γ.dropLone.support) :
    (P.stabilise J h).tied = P.tied.stabilise J.dropLone h' := by
  have hc : ∀ {p : ↥Γ.dropLone.supportᶜ} (hp hp') {r : Fin Γ.arcs}
      (γ : Path.Homotopic.Quotient p (Γ.dropLone.copy (.inl r))),
      (P.stabilise J h).tied.colouring.colour (p := ⟨p, hp⟩) γ =
        (P.tied.stabilise J.dropLone h').colouring.colour (p := ⟨p, hp'⟩) γ := fun hp hp' r γ =>
    congrArg P.colouring.colour (arcTrack_liftTrack J h h' hp hp' γ)
  refine ColouredXGraph.mk_eq_mk (tiedPoints_stabilise J h) (tiedClass_stabilise T J h h') hc ?_ ?_
  · intro p q hp hp' hq hq' r β γ γ' hγ hγ' a ha ha'
    exact P.colouring.iso_heq (map_liftDetour J h h' hp hp' hq hq' β)
      (arcTrack_liftTrack J h h' hq hq' γ) (arcTrack_liftTrack J h h' hp hp' γ') a _ _ _ _
  · intro p hp hp' c γ
    obtain ⟨_ | d, rfl⟩ := J.dropLone.coupon.surjective c
    · have hb (top : Bool) : (P.stabilise J h).tied.colouring.base (p := ⟨p, hp⟩) γ top =
          (P.tied.stabilise J.dropLone h').colouring.base (p := ⟨p, hp'⟩) γ top :=
        congrArg tensorObj (funext fun i => congrArg (signed _)
          (hc hp hp' (leg (P := (P.stabilise J h).tied.toXGraph) (p := ⟨p, hp⟩) γ top i)))
      have key : ∀ {A A' B B' D E : C} (e : A = A') (e' : B' = B) {f : A' ⟶ B'} {g : D ⟶ E}
          (_ : ∃ e, f = eqToHom e) (_ : ∃ e, g = eqToHom e) (_ : A = D) (_ : B = E),
          eqToHom e ≫ f ≫ eqToHom e' ≍ g := by
        rintro A _ B _ _ _ rfl rfl _ _ ⟨rfl, rfl⟩ ⟨_, rfl⟩ rfl rfl
        simp
      exact key _ _ (P.colouring.exists_stabiliseHom_eq J h
        (liftCoupon (P := P.toXGraph.stabilise J h) (p := ⟨p, hp⟩) γ) (J.tied_tiedCoupon none))
        (P.tied.colouring.exists_stabiliseHom_eq J.dropLone h' (p := ⟨p, hp'⟩) γ rfl)
        (hb false) (hb true)
    · refine (eqToHom_comp_comp_heq _ _ _).trans ((P.colouring.stabiliseHom_heq J h
        (liftCoupon (P := P.toXGraph.stabilise J h) (p := ⟨p, hp⟩) γ) (J.tied_tiedCoupon (some d))
          (map_liftCoupon J h h' hp hp' γ)).trans ?_)
      exact ((P.tied.colouring.stabiliseHom_heq J.dropLone h' (p := ⟨p, hp'⟩) γ rfl
        (heq_quotient_cast _ _)).trans (eqToHom_comp_comp_heq _ _ _)).symm

variable {M N : ColouredSurface S T.fundamentalGroupEquiv}

/-- A kept identification of an end is kept in the reduced graphs. -/
theorem ColouredSurface.EndIso.Carries.tied_eqToIso {P Q : ColouredXGraph S T.fundamentalGroupEquiv}
    {o : Bool} {r : M.EndIso P o} {s : N.EndIso Q o} {U : Set N.M} {e : M.IsoOnto N U}
    {j : P.space.W → Q.space.W}
    (h : r.Carries s e j fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) :
    r.tied.Carries s.tied e j fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e := by
  refine ⟨h.1, ?_⟩
  rintro m a γ p q τ h₁ τ' h₂ _ ⟨e, rfl⟩
  exact h.2 γ (liftTrack τ) _ (liftTrack τ') _ _ ⟨e, rfl⟩

/-- **Stabilisation of the cobordism without the coupons that carry no arcs.** -/
theorem ColouredCobordism.exists_tied_stabilise (P : ColouredCobordism M N)
    {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support) {s t}
    (H : P.CarriesEnds ⟨P.toColouredXGraph.stabilise J h, s, t⟩ id
      fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) :
    ∃ h' : Disjoint P.tied.points Γ.dropLone.support, ∃ s' t',
      (ColouredCobordism.mk (P.toColouredXGraph.stabilise J h) s t).tied =
        ⟨P.tied.toColouredXGraph.stabilise J.dropLone h', s', t'⟩ ∧
      P.tied.CarriesEnds ⟨P.tied.toColouredXGraph.stabilise J.dropLone h', s', t'⟩ id
        fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e :=
  have h' : Disjoint P.tied.points Γ.dropLone.support := disjoint_tiedPoints h
  ⟨h', exists_mk_eq_mk (P.toColouredXGraph.tied_stabilise J h h')
    (P := P.tied) (j := id) (s := s.tied) (t := t.tied) ⟨H.1.tied_eqToIso, H.2.tied_eqToIso⟩⟩

end FurtherTheory.GraphHQFT

end
