/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Stabilisation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.SignedIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Tracks

/-!
# Colourings pulled back along isomorphisms of `G`-graphs

An isomorphism of `G`-graphs keeps the degrees of tracks.  So it pulls colourings back: a track has
the colour of its image.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.Iso.track`: the image of a track.
* `FurtherTheory.GraphHQFT.ColouredXGraph.pullback`: the coloured graph with the colouring pulled
  back.
* `FurtherTheory.GraphHQFT.ColouredXGraph.pullbackIso`: its isomorphism to the given one.
-/

open Set CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening.Fitting

open FurtherTheory.GraphHQFT (RibbonGraph GGraph)

variable {X : Type*} [TopologicalSpace X] {x : X} {P Q : GGraph X x} {f : P.Iso Q} (F : Fitting f)
  {p : P.Point} {q : Q.Point} {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs}
  (he : (.inl r' : Q.graph.Stratum) = (.inl r : P.graph.Stratum).map f.arc f.coupon)
  (hq : q.1 = F.offGraph 0 p.1)

/-- The image of a track is followed by the meridian of the image. -/
theorem track_meridian (γ : P.Track p (.inl r)) :
    (F.track he hq γ).trans (.mk (Q.graph.meridian r')) =
      F.track he hq (γ.trans (.mk (P.graph.meridian r))) := by
  obtain ⟨τ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  have h : Q.graph.meridian r' = ((P.graph.meridian r).map (F.offGraph 1).continuous).cast
      (F.offGraph_copy he) (F.offGraph_copy he) := Path.ext (funext fun s => Subtype.ext (by
    obtain rfl := Sum.inl_injective he
    exact (F.move_one (.inl r) _ (RibbonGraph.meridian_mem_box s)).symm))
  have h₁ := Path.Homotopic.trans_assoc (F.homotopy.evalAt p.1) (τ.map (F.offGraph 1).continuous)
    ((P.graph.meridian r).map (F.offGraph 1).continuous)
  rw [← Path.map_trans] at h₁
  refine Path.Homotopic.Quotient.eq.2 ?_
  rw [h]
  exact h₁

end FurtherTheorems.GraphHQFT.Thickening.Fitting

namespace FurtherTheory.GraphHQFT

open FurtherTheorems.GraphHQFT.Thickening (exists_fitting)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x}

namespace GGraph.Iso

variable (f : P.Iso Q)

/-- The image of a base point. -/
def point (p : P.Point) : Q.Point :=
  ⟨f.mapCompl p.1, by
    obtain ⟨q, hq⟩ := f.exists_point p
    exact hq ▸ q.2⟩

/-- The image of a track. -/
def track {p : P.Point} {e : P.graph.Stratum} (γ : P.Track p e) :
    Q.Track (f.point p) (e.map f.arc f.coupon) :=
  (f.exists_mapsTrack rfl γ).choose

theorem mapsTrack_iff {p : P.Point} {e : P.graph.Stratum} {γ : P.Track p e}
    {γ' : Q.Track (f.point p) (e.map f.arc f.coupon)} : f.MapsTrack γ γ' ↔ f.track γ = γ' :=
  have h := (f.exists_mapsTrack rfl γ).choose_spec
  ⟨f.mapsTrack_unique h, fun h' => h' ▸ h⟩

theorem mapsTrack_track {p : P.Point} {e : P.graph.Stratum} (γ : P.Track p e) :
    f.MapsTrack γ (f.track γ) :=
  f.mapsTrack_iff.2 rfl

theorem mapsDetour_point_iff {p q : P.Point} {β : P.Detour p q}
    {β' : Q.Detour (f.point p) (f.point q)} : f.MapsDetour β β' ↔ β' = β.map f.mapCompl :=
  (f.mapsDetour_iff rfl rfl).trans
    (iff_of_eq (congrArg (β' = ·) (Path.Homotopic.Quotient.cast_rfl_rfl _)))

theorem map_trans_track {p q : P.Point} {e : P.graph.Stratum} (β : P.Detour p q)
    (γ : P.Track q e) : (β.map f.mapCompl).trans (f.track γ) = f.track (p := p) (β.trans γ) :=
  (f.mapsTrack_iff.1 (f.mapsTrack_of_mapsDetour (f.mapsDetour_point_iff.2 rfl)
    (f.mapsTrack_track γ))).symm

/-- **Isomorphisms keep the degrees** of the tracks of arcs. -/
theorem degree_eq_of_mapsTrack {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
    {p : P.Point} {q : Q.Point} {r : Fin P.graph.arcs} {γ : P.Track p (.inl r)}
    {γ' : Q.Track q (.inl (f.arc r))} (h : f.MapsTrack γ γ') : degree φ γ' = degree φ γ := by
  obtain ⟨F, -⟩ := exists_fitting f isClosed_empty (by simp) (by simp)
  have hq := f.eq_of_mapsTrack h
  have hq' : q.1 = F.offGraph 0 p.1 := hq.trans (Subtype.ext (F.coe_offGraph_zero _).symm)
  let β : P.Detour p p := (γ.trans (.mk (P.graph.meridian r))).trans γ.symm
  let β' : Q.Detour q q := (β.map f.mapCompl).cast hq hq
  have hβ : f.MapsDetour β β' := (f.mapsDetour_iff hq hq).2 rfl
  have e : β.trans γ = γ.trans (.mk (P.graph.meridian r)) := by
    simp [β, Path.Homotopic.Quotient.trans_assoc]
  have h₁ : β'.trans γ' = γ'.trans (.mk (Q.graph.meridian (f.arc r))) :=
    (F.eq_track rfl hq' (f.mapsTrack_of_mapsDetour hβ h)).trans
      ((congrArg (F.track rfl hq') e).trans ((F.track_meridian rfl hq' γ).symm.trans
        (congrArg (Path.Homotopic.Quotient.trans · _) (F.eq_track rfl hq' h).symm)))
  refine Eq.trans (congrArg (elem φ (p := q) (q := q)) ?_) (f.elem_eq_of_mapsDetour φ hβ)
  rw [← h₁, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

theorem track_heq {p : P.Point} {q : Q.Point} {e : P.graph.Stratum} {e' : Q.graph.Stratum}
    {γ : P.Track p e} {γ' : Q.Track q e'} (h : f.MapsTrack γ γ') : f.track γ ≍ γ' := by
  obtain rfl : q = f.point p := Subtype.ext (f.eq_of_mapsTrack h)
  obtain rfl := f.map_eq_of_mapsTrack h
  exact heq_of_eq (f.mapsTrack_iff.1 h)

/-- The tracks of the arcs on a coupon go to each other. -/
theorem track_leg_heq {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) (top : Bool)
    (i : Fin (Q.graph.legs (f.coupon c) top).length) :
    f.track (leg γ top (i.cast (RibbonGraph.length_of_eq_map (f.legs_eq c top)))) ≍
      leg (P := Q) (c := f.coupon c) (f.track γ) top i :=
  f.track_heq (f.mapsTrack_leg (f.mapsTrack_track γ) top i)

end GGraph.Iso

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace Precolouring

variable (u : Precolouring S φ Q) (f : P.Iso Q)

/-- The precolouring pulled back along an isomorphism. -/
def comap : Precolouring S φ P where
  colour {_ r} γ := u.colour (r := f.arc r) (f.track γ)
  colour_mem {_ r} γ :=
    f.degree_eq_of_mapsTrack φ (f.mapsTrack_track γ) ▸ u.colour_mem (r := f.arc r) (f.track γ)
  iso {p q r} β γ γ' hγ a ha := u.iso (p := f.point p) (q := f.point q) (r := f.arc r)
    (β.map f.mapCompl) (f.track γ) (f.track γ')
    ((f.map_trans_track β γ).trans (congrArg f.track hγ)) a
    ((f.elem_eq_of_mapsDetour φ (f.mapsDetour_point_iff.2 rfl)).trans ha)
  iso_refl _ _ _ := u.iso_refl _ _ _
  iso_trans {p q q' r} β δ _ _ _ _ _ _ _ _ _ _ _ := u.iso_trans' (p := f.point p)
    (q := f.point q) (q' := f.point q') (r := f.arc r) (β.map f.mapCompl) (δ.map f.mapCompl) _
      (map_trans_class _ _ _) _ _ _ _ _ _ _ _ _ _ _

variable [RightRigidCategory C]

theorem signed_comap {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) (top : Bool)
    (i : Fin (P.graph.legs c top).length) :
    let j := i.cast (RibbonGraph.length_of_eq_map (f.legs_eq c top)).symm
    signed (((P.graph.legs c top).get i).2 != top) ((u.comap f).colour (GGraph.leg γ top i)) =
      signed (((Q.graph.legs (f.coupon c) top).get j).2 != top)
        (u.colour (GGraph.leg (P := Q) (c := f.coupon c) (f.track γ) top j)) := by
  intro j
  have hj := RibbonGraph.get_of_eq_map (f.legs_eq c top) j
  exact u.signed_colour_congr (congrArg Prod.fst hj).symm (f.track_leg_heq γ top j)
    (congrArg (fun a : Fin Q.graph.arcs × Bool => a.2 != top) hj).symm

/-- The object of a base of a coupon. -/
theorem base_comap {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) (top : Bool) :
    (u.comap f).base γ top = u.base (c := f.coupon c) (f.track γ) top :=
  tensorObj_congr (RibbonGraph.length_of_eq_map (f.legs_eq c top)).symm (u.signed_comap f γ top)

theorem baseIso_comap {p q : P.Point} {c : Fin P.graph.coupons} (β : P.Detour p q)
    (γ : P.Track q (.inr c)) (γ' : P.Track p (.inr c)) (hγ : β.trans γ = γ') (a : G)
    (ha : GGraph.elem φ β = a) (top : Bool) (hγ' ha') :
    ((u.comap f).baseIso β γ γ' hγ a ha top).hom ≫
        (S.action.F a).map (eqToHom (u.base_comap f γ top)) =
      eqToHom (u.base_comap f γ' top) ≫ (u.baseIso (p := f.point p) (q := f.point q)
        (c := f.coupon c) (β.map f.mapCompl) (f.track γ) (f.track γ') hγ' a ha' top).hom :=
  tensorIso_congr _ (RibbonGraph.length_of_eq_map (f.legs_eq c top)).symm (u.signed_comap f γ' top)
    (u.signed_comap f γ top) fun i => by
      have hi := RibbonGraph.get_of_eq_map (f.legs_eq c top)
        (i.cast (RibbonGraph.length_of_eq_map (f.legs_eq c top)).symm)
      exact u.signedIso_congr _ a ha' (congrArg Prod.fst hi).symm
        (f.track_leg_heq γ top _) (f.track_leg_heq γ' top _)
        (congrArg (fun a : Fin Q.graph.arcs × Bool => a.2 != top) hi).symm _ _

end Precolouring

variable [RightRigidCategory C]

/-- The colouring pulled back along an isomorphism. -/
def Colouring.comap (v : Colouring S φ Q) (f : P.Iso Q) : Colouring S φ P where
  toPrecolouring := v.toPrecolouring.comap f
  hom {_ c} γ := eqToHom (v.base_comap f γ false) ≫ v.hom (c := f.coupon c) (f.track γ) ≫
    eqToHom (v.base_comap f γ true).symm
  hom_natural {p q c} β γ γ' hγ a ha :=
    have hγ' := (f.map_trans_track β γ).trans (congrArg f.track hγ)
    have ha' := (f.elem_eq_of_mapsDetour φ (f.mapsDetour_point_iff.2 rfl)).trans ha
    comp_eq_comp_of_eqToHom (v.base_comap f γ false) (v.base_comap f γ true)
      (v.base_comap f γ' false) (v.base_comap f γ' true)
      (v.baseIso_comap f β γ γ' hγ a ha false hγ' ha')
      (v.baseIso_comap f β γ γ' hγ a ha true hγ' ha')
      (v.hom_natural (p := f.point p) (q := f.point q) (c := f.coupon c) (β.map f.mapCompl)
        (f.track γ) (f.track γ') hγ' a ha')

omit [RightRigidCategory C] in
/-- A track and its image have the same colour. -/
theorem Precolouring.colour_track (u : Precolouring S φ Q) {f : P.Iso Q} {p : P.Point} {q : Q.Point}
    {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs} (hr : r' = f.arc r) {γ : P.Track p (.inl r)}
    {γ' : Q.Track q (.inl r')} (h : f.MapsTrack γ γ') :
    u.colour (r := f.arc r) (f.track γ) = u.colour γ' := by
  subst hr
  obtain rfl : q = f.point p := Subtype.ext (f.eq_of_mapsTrack h)
  obtain rfl := f.mapsTrack_iff.1 h
  rfl

namespace ColouredXGraph

variable (Q : ColouredXGraph S φ) {P : GGraph X x} (f : P.Iso Q.toXGraph)

/-- The coloured graph with the colouring pulled back along an isomorphism of `G`-graphs. -/
def pullback : ColouredXGraph S φ :=
  ⟨P, Q.colouring.comap f⟩

/-- **The isomorphism** of the coloured graph with the colouring pulled back. -/
def pullbackIso : (Q.pullback f).Iso Q where
  toGraphIso := f
  colourIso hr γ γ' h := eqToIso (Q.colouring.colour_track hr h)
  colourIso_detour {p p' q q' r r'} hr β β' hβ γ γ' h ρ ρ' hρ hρ' h' b hb hb' := by
    subst hr
    obtain rfl : q = f.point p := Subtype.ext (f.eq_of_mapsTrack h)
    obtain rfl : q' = f.point p' := Subtype.ext (f.eq_of_mapsTrack h')
    obtain rfl := f.mapsTrack_iff.1 h
    obtain rfl := f.mapsTrack_iff.1 h'
    obtain rfl := f.mapsDetour_point_iff.1 hβ
    have e (A B : C) (i : A ≅ (S.action.F b).obj B) (hA : A = A) (hB : B = B) :
        eqToIso hA ≪≫ i = i ≪≫ (S.action.F b).mapIso (eqToIso hB) := by simp
    exact e _ _ _ rfl rfl
  hom_comp {p q c} γ γ' hγ h := by
    obtain rfl : q = f.point p := Subtype.ext (f.eq_of_mapsTrack hγ)
    obtain rfl := f.mapsTrack_iff.1 hγ
    intro E
    have hE (top : Bool) : E top = eqToIso (Q.colouring.base_comap f γ top).symm :=
      (exists_tensorIso_signedIso_eq (RibbonGraph.length_of_eq_map (f.legs_eq c top))
        (ε := fun i => ((Q.graph.legs (f.coupon c) top).get i).2 != top)
        (ε' := fun i => ((P.graph.legs c top).get i).2 != top)
        (A := fun i => Q.colouring.colour (GGraph.leg (c := f.coupon c) (f.track γ) top i))
        (B := fun i => (Q.pullback f).colouring.colour (GGraph.leg γ top i)) _ _
        fun i => ⟨(Q.colouring.colour_track (congrArg Prod.fst
          (RibbonGraph.get_of_eq_map (f.legs_eq c top) i)) (h top i)).symm, rfl⟩).choose_spec
    have key {A B A' B' : C} (g : A ⟶ B) (h : A' = A) (h' : B' = B) :
        eqToHom h.symm ≫ eqToHom h ≫ g ≫ eqToHom h'.symm = g ≫ eqToHom h'.symm := by simp
    refine (congrArg (fun i : _ ≅ _ => i.hom ≫ _) (hE false)).trans (Eq.trans ?_
      (congrArg (fun i : _ ≅ _ => _ ≫ i.hom) (hE true)).symm)
    exact key _ (Q.colouring.base_comap f γ false) (Q.colouring.base_comap f γ true)

end ColouredXGraph

end FurtherTheory.GraphHQFT
