/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ChangeTracks
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Carries
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Sum
import Canon.Lemmas.FurtherTheory.GraphHQFT.PinnedCylinder
import Canon.Lemmas.FurtherTheory.GraphHQFT.StabiliseEnd
import Canon.Lemmas.FurtherTheorems.GraphHQFT.PulledColouring

/-!
# The scalar of a cobordism coloured by lines

Numbers for the tracks of the arcs of a `G`-graph, coloured by lines, give a number to every coupon
and to every end of an arc at a marked point of the boundary.  Their product depends on the coloured
`G`-cobordism alone, and cobordisms that represent the same morphism have the same product.

## Main definitions

* `FurtherTheory.GraphHQFT.TrackScalars`: numbers for the tracks that change by the scalars of the
  isomorphisms between the colours.
* `FurtherTheory.GraphHQFT.TrackScalars.total`: the product.

## Main results

* `FurtherTheory.GraphHQFT.TrackScalars.total_eq_of_sameMorphism`: the product is an invariant.
* `FurtherTheory.GraphHQFT.sameMorphism_strand_iff`: the cylinders with one arc that represent the
  same morphism.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT

section Scalars

variable {A : Type}

/-- The scalar of an isomorphism of lines. -/
def lineScalar {Y Z : PointedSkel ℚ A} (e : Y ≅ Z) : ℚˣ :=
  ⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id, congrArg Subtype.val e.inv_hom_id⟩

theorem lineScalar_trans {Y Z Z' : PointedSkel ℚ A} (e : Y ≅ Z) (f : Z ≅ Z') :
    lineScalar (e ≪≫ f) = lineScalar e * lineScalar f :=
  Units.ext rfl

theorem lineScalar_eqToIso {Y Z : PointedSkel ℚ A} (h : Y = Z) : lineScalar (eqToIso h) = 1 := by
  subst h
  exact Units.ext rfl

/-- The scalar for the sign `true` and its inverse for `false`. -/
def signPower : Bool → ℚˣ →* ℚˣ
  | true => .id _
  | false => invMonoidHom

theorem signPower_not (e : Bool) (u : ℚˣ) : signPower (!e) u = (signPower e u)⁻¹ := by
  cases e
  exacts [(inv_inv u).symm, rfl]

variable [CommGroup A]

/-- A monoidal functor that keeps the scalars and whose coherence maps have the scalar `1`. -/
structure KeepsScalars (T : PointedSkel ℚ A ⥤ PointedSkel ℚ A) [T.Monoidal] : Prop where
  /-- The image of a morphism has the same scalar. -/
  map {Y Z : PointedSkel ℚ A} (f : Y ⟶ Z) : (T.map f).1 = f.1
  /-- The map of the unit has the scalar `1`. -/
  ε : (Functor.LaxMonoidal.ε T).1 = 1
  /-- The maps of the tensor products have the scalar `1`. -/
  μ (Y Z : PointedSkel ℚ A) : (Functor.LaxMonoidal.μ T Y Z).1 = 1

theorem keepsScalars_id : KeepsScalars (𝟭 (PointedSkel ℚ A)) :=
  ⟨fun _ => rfl, rfl, fun _ _ => rfl⟩

theorem keepsScalars_lines {G : Type} [CommGroup G] (d : A →* G) (a : G) :
    KeepsScalars ((lines d).action.F a) :=
  ⟨fun _ => rfl, rfl, fun _ _ => rfl⟩

variable {T : PointedSkel ℚ A ⥤ PointedSkel ℚ A} [T.Monoidal] (hT : KeepsScalars T)

include hT

theorem lineScalar_tensorIso : ∀ {m n : ℕ} {Y : Fin m → PointedSkel ℚ A}
    {Z : Fin n → PointedSkel ℚ A} (h : m = n) (f : ∀ i, Y i ≅ T.obj (Z (i.cast h))),
    lineScalar (tensorIso T h f) = ∏ i, lineScalar (f i)
  | 0, 0, _, _, _, _ => Units.ext hT.ε
  | _ + 1, _ + 1, _, Z, h, f => by
    have e := lineScalar_tensorIso (Z := fun i => Z i.succ) (Nat.succ.inj h) fun i => f i.succ
    refine Eq.trans (Units.ext ?_) ((congrArg (lineScalar (f 0) * ·) e).trans
      (Fin.prod_univ_succ fun i => lineScalar (f i)).symm)
    exact (congrArg (_ * ·) (hT.μ _ _)).trans (mul_one _)

theorem lineScalar_signedIso {Y Z : PointedSkel ℚ A} (f : Y ≅ T.obj Z) :
    ∀ {e e' : Bool} (h : e = e'), lineScalar (signedIso T f h) = signPower e (lineScalar f)
  | true, true, _ => rfl
  | false, false, h => by
    have h₁ : (signedIso T f h).hom.1 * f.hom.1 * ((Functor.LaxMonoidal.μ T (Zᘁ) Z).1 *
        ((T.map (ε_ Z (Zᘁ))).1 * (Functor.OplaxMonoidal.η T).1)) = 1 :=
      congrArg Subtype.val (signedIso_false T f h)
    have h₂ : (Functor.LaxMonoidal.ε T).1 * (Functor.OplaxMonoidal.η T).1 = 1 :=
      congrArg Subtype.val (Functor.Monoidal.ε_η T)
    rw [hT.ε, one_mul] at h₂
    rw [hT.μ, hT.map, h₂, PointedSkel.evaluation_val, mul_one, mul_one, mul_one] at h₁
    exact eq_inv_of_mul_eq_one_left (Units.ext h₁)

theorem lineScalar_base {m n : ℕ} (h : m = n) {e : Fin m → Bool} {e' : Fin n → Bool}
    {Y : Fin m → PointedSkel ℚ A} {Z : Fin n → PointedSkel ℚ A}
    (w : ∀ i, Y i ≅ T.obj (Z (i.cast h))) (he : ∀ i, e i = e' (i.cast h)) :
    lineScalar (tensorIso T h (Y := fun i => signed (e' i) (Z i)) fun i =>
      signedIso T (w i) (he i)) = ∏ i, signPower (e i) (lineScalar (w i)) := by
  rw [lineScalar_tensorIso hT]
  exact Finset.prod_congr rfl fun i _ => lineScalar_signedIso hT _ _

end Scalars

/-- The scalars of the factors on both sides of a coupon. -/
theorem mul_prod_eq {n : Bool → ℕ} {e : ∀ top, Fin (n top) → Bool} {u : ∀ top, Fin (n top) → ℚˣ}
    {a b : ℚ} (h : a * (∏ i, signPower (e true i != true) (u true i) : ℚˣ) =
      (∏ i, signPower (e false i != false) (u false i) : ℚˣ) * b) :
    a * (∏ top, ∏ i, signPower (!e top i) (u top i) : ℚˣ) = b := by
  simp only [Bool.bne_true, Bool.bne_false] at h
  rw [Fintype.prod_bool, Units.val_mul, ← mul_assoc, h]
  simp only [signPower_not, Finset.prod_inv_distrib]
  rw [mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

variable {A G : Type} [CommGroup A] [CommGroup G] {d : A →* G} {X : Type*} [TopologicalSpace X]
  {x : X} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Numbers for the tracks of arcs that change by the scalars of the isomorphisms for detours. -/
structure TrackScalars (P : ColouredXGraph (lines d) φ) where
  /-- The number of a track. -/
  toFun {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) : ℚˣ
  map_detour {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q) (γ : P.Track q (.inl r))
    (γ' : P.Track p (.inl r)) (hγ : β.trans γ = γ') (a : G) (ha : GGraph.elem φ β = a) :
    toFun γ' = lineScalar (P.colouring.iso β γ γ' hγ a ha) * toFun γ

theorem nonempty_trackScalars (P : ColouredXGraph (lines d) φ) : Nonempty (TrackScalars P) := by
  choose q τ using fun r => P.exists_track (.inl r)
  have e : ∀ {p r} (γ : P.Track p (.inl r)),
      Path.Homotopic.Quotient.trans (γ.trans (τ r).some.symm) (τ r).some = γ := fun γ => by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  refine ⟨⟨fun {p r} γ => lineScalar (P.colouring.iso (p := p) (q := q r)
    (γ.trans (τ r).some.symm) (τ r).some γ (e γ) _ rfl), ?_⟩⟩
  rintro p q' r β γ γ' hγ _ rfl
  have hβ : β = γ'.trans γ.symm := MappedGraph.eq_trans_symm hγ
  have hb : GGraph.elem φ (p := p) (q := q r) (γ'.trans (τ r).some.symm) =
      GGraph.elem φ β * GGraph.elem φ (p := q') (q := q r) (γ.trans (τ r).some.symm) := by
    rw [hβ, GGraph.elem_trans_symm_mul]
  have key : ∀ b (hb : GGraph.elem φ (p := p) (q := q r) (γ'.trans (τ r).some.symm) = b),
      lineScalar (P.colouring.iso (p := p) (q := q r) _ (τ r).some γ' (e γ') _ rfl) =
        lineScalar (P.colouring.iso (p := p) (q := q r) _ (τ r).some γ' (e γ') b hb) := by
    rintro _ rfl
    rfl
  rw [key _ hb, P.colouring.iso_trans' β (γ.trans (τ r).some.symm) _
    (by rw [← hγ, Path.Homotopic.Quotient.trans_assoc]) _ γ _ _ _ hγ (e γ) _ rfl rfl]
  exact Units.ext (congrArg (_ * ·) (mul_one _))

namespace TrackScalars

variable {P : ColouredXGraph (lines d) φ} (F : TrackScalars P)

theorem congr {p p' : P.Point} {r r' : Fin P.graph.arcs} {γ : P.Track p (.inl r)}
    {γ' : P.Track p' (.inl r')} (hp : p = p') (hr : r = r') (h : γ ≍ γ') :
    F.toFun γ = F.toFun γ' := by
  subst hp hr
  rw [eq_of_heq h]

/-- The number of a coupon: its scalar, multiplied with the numbers of the tracks of its arcs. -/
def coupon {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) : ℚ :=
  (P.colouring.hom γ).1 * ((∏ top, ∏ i,
    signPower (!((P.graph.legs c top).get i).2) (F.toFun (GGraph.leg γ top i)) : ℚˣ) : ℚ)

theorem coupon_eq {p q : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c))
    (γ' : P.Track q (.inr c)) : F.coupon γ = F.coupon γ' := by
  have hβ : Path.Homotopic.Quotient.trans (γ.trans γ'.symm) γ' = γ := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  let w (top : Bool) (i : Fin (P.graph.legs c top).length) :=
    P.colouring.iso (p := p) (q := q) (γ.trans γ'.symm) (GGraph.leg γ' top i) (GGraph.leg γ top i)
      (by rw [GGraph.trans_leg, hβ]) _ rfl
  have hw (top : Bool) : lineScalar (P.colouring.baseIso (γ.trans γ'.symm) γ' γ hβ _ rfl top) =
      ∏ i, signPower (((P.graph.legs c top).get i).2 != top) (lineScalar (w top i)) :=
    lineScalar_base (keepsScalars_lines d _) (e := fun i => ((P.graph.legs c top).get i).2 != top)
      (e' := fun i => ((P.graph.legs c top).get i).2 != top)
      (Y := fun i => P.colouring.colour (GGraph.leg γ top i))
      (Z := fun i => P.colouring.colour (GGraph.leg γ' top i)) rfl (w top) fun _ => rfl
  have h := mul_prod_eq (n := fun top => (P.graph.legs c top).length)
    (e := fun top i => ((P.graph.legs c top).get i).2) (u := fun top i => lineScalar (w top i))
    (((congrArg (fun u : ℚˣ => (P.colouring.hom γ).1 * (u : ℚ)) (hw true)).symm.trans
      (congrArg Subtype.val
        (P.colouring.hom_natural (p := p) (q := q) (γ.trans γ'.symm) γ' γ hβ _ rfl))).trans
      (congrArg (fun u : ℚˣ => (u : ℚ) * (P.colouring.hom γ').1) (hw false)))
  unfold coupon
  rw [← h]
  have hF (top i) : F.toFun (GGraph.leg γ top i) =
      lineScalar (w top i) * F.toFun (GGraph.leg γ' top i) := F.map_detour _ _ _ _ _ _
  simp only [hF, map_mul, Finset.prod_mul_distrib, Units.val_mul, mul_assoc]

section Iso

variable {Q : ColouredXGraph (lines d) φ} (F : TrackScalars Q) (f : P.Iso Q)

/-- The numbers of the images of tracks, multiplied with the scalars of the isomorphisms of their
colours. -/
def comap : TrackScalars P where
  toFun {p r} γ := lineScalar (f.colourIso rfl γ (f.track γ) (f.mapsTrack_track γ)) *
    F.toFun (r := f.arc r) (f.track γ)
  map_detour {p q r} β γ γ' hγ a ha := by
    have hγ' := (f.map_trans_track β γ).trans (congrArg f.track hγ)
    have ha' := (f.elem_eq_of_mapsDetour φ (f.mapsDetour_point_iff.2 rfl)).trans ha
    have h := congrArg lineScalar (f.colourIso_detour rfl β _ (f.mapsDetour_point_iff.2 rfl) γ _
      (f.mapsTrack_track γ) γ' _ hγ hγ' (f.mapsTrack_track γ') a ha ha')
    rw [lineScalar_trans, lineScalar_trans] at h
    rw [F.map_detour (p := f.point p) (q := f.point q) _ _ _ hγ' a ha', ← mul_assoc, h, mul_assoc]
    rfl

theorem comap_eq {p : P.Point} {q : Q.Point} {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs}
    (hr : r' = f.arc r) {γ : P.Track p (.inl r)} {γ' : Q.Track q (.inl r')} (h : f.MapsTrack γ γ') :
    (F.comap f).toFun γ = lineScalar (f.colourIso hr γ γ' h) * F.toFun γ' := by
  subst hr
  obtain rfl : q = f.point p := Subtype.ext (f.eq_of_mapsTrack h)
  obtain rfl := f.mapsTrack_iff.1 h
  rfl

theorem coupon_comap {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) :
    (F.comap f).coupon γ = F.coupon (c := f.coupon c) (f.track γ) := by
  have hl (top : Bool) : (P.graph.legs c top).length = (Q.graph.legs (f.coupon c) top).length :=
    (RibbonGraph.length_of_eq_map (f.legs_eq c top)).symm
  have hg (top : Bool) (i : Fin (P.graph.legs c top).length) :
      (Q.graph.legs (f.coupon c) top).get (i.cast (hl top)) =
        Prod.map f.arc id ((P.graph.legs c top).get i) :=
    RibbonGraph.get_of_eq_map (f.legs_eq c top) (i.cast (hl top))
  have hm (top : Bool) (i : Fin (P.graph.legs c top).length) :=
    f.mapsTrack_leg (f.mapsTrack_track γ) top (i.cast (hl top))
  let w (top : Bool) (i : Fin (P.graph.legs c top).length) :=
    f.colourIso (congrArg Prod.fst (hg top i)) _ _ (hm top i)
  have H := f.hom_comp' rfl γ (f.track γ) (f.mapsTrack_track γ) hl
    (fun top i => (congrArg Prod.snd (hg top i)).symm) w fun top i => ⟨_, _, rfl⟩
  extract_lets E at H
  have hE (top : Bool) : lineScalar (E top) =
      ∏ i, signPower (((P.graph.legs c top).get i).2 != top) (lineScalar (w top i)) :=
    lineScalar_base keepsScalars_id (hl top)
      (e := fun i => ((P.graph.legs c top).get i).2 != top)
      (e' := fun i => ((Q.graph.legs (f.coupon c) top).get i).2 != top)
      (Y := fun i => P.colouring.colour (GGraph.leg γ top i))
      (Z := fun i => Q.colouring.colour (GGraph.leg (c := f.coupon c) (f.track γ) top i)) (w top) _
  have h := mul_prod_eq (n := fun top => (P.graph.legs c top).length)
    (e := fun top i => ((P.graph.legs c top).get i).2) (u := fun top i => lineScalar (w top i))
    (((congrArg (fun u : ℚˣ => (P.colouring.hom γ).1 * (u : ℚ)) (hE true)).symm.trans
      (congrArg Subtype.val H).symm).trans
        (congrArg (fun u : ℚˣ => (u : ℚ) * (Q.colouring.hom (c := f.coupon c) (f.track γ)).1)
          (hE false)))
  unfold coupon
  rw [← h]
  have hF (top : Bool) (i : Fin (P.graph.legs c top).length) :
      (F.comap f).toFun (GGraph.leg γ top i) = lineScalar (w top i) *
        F.toFun (GGraph.leg (c := f.coupon c) (f.track γ) top (i.cast (hl top))) :=
    F.comap_eq f _ _
  simp only [hF, map_mul, Finset.prod_mul_distrib, Units.val_mul, mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (congrArg Units.val ?_))
  refine Fintype.prod_congr _ _ fun top => Fintype.prod_equiv (finCongr (hl top)) _ _ fun i => ?_
  exact congrArg (fun a : Fin Q.graph.arcs × Bool => signPower (!a.2) _) (hg top i).symm

end Iso

section Stabilise

variable {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support)

/-- The numbers of the tracks in the old graph. -/
def stabilise : TrackScalars (P.stabilise J h) where
  toFun γ := F.toFun (GGraph.arcTrack J h γ)
  map_detour {p q _} β _ _ _ _ _ := F.map_detour (p := GGraph.oldPoint J h p)
    (q := GGraph.oldPoint J h q) (β.map J.incl) _ _ _ _ _

theorem coupon_stabilise_none {p : (P.stabilise J h).Point}
    (γ : (P.stabilise J h).Track p (.inr (J.coupon none))) : (F.stabilise J h).coupon γ = 1 := by
  have hF (top : Bool) (i : Fin (Γ.legs (J.coupon none) top).length) :
      (F.stabilise J h).toFun (GGraph.leg γ top i) = F.toFun (GGraph.newTrack J h γ) :=
    F.congr rfl (GGraph.get_new J top i).1 (GGraph.arcTrack_new J h γ top i)
  have hh : ((P.stabilise J h).colouring.hom γ).1 = 1 :=
    (congrArg Subtype.val (P.colouring.stabiliseHom_none J h γ)).trans (PointedSkel.eqToHom_val _)
  have key (top : Bool) : ∏ i, signPower (((Γ.legs (J.coupon none) top).get i).2 != top)
      ((F.stabilise J h).toFun (GGraph.leg γ top i)) =
        signPower J.below.2 (F.toFun (GGraph.newTrack J h γ)) := by
    simp only [hF, (GGraph.get_new J top _).2, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, GGraph.length_new J top, pow_one]
  refine mul_prod_eq (n := fun top => (Γ.legs (J.coupon none) top).length)
    (e := fun top i => ((Γ.legs (J.coupon none) top).get i).2)
    (u := fun top i => (F.stabilise J h).toFun (GGraph.leg γ top i)) ?_
  rw [key, key, hh, one_mul, mul_one]

theorem coupon_stabilise_some {p : (P.stabilise J h).Point} {c : Fin P.graph.coupons}
    (γ : (P.stabilise J h).Track p (.inr (J.coupon (some c)))) :
    (F.stabilise J h).coupon γ = F.coupon (GGraph.couponTrack J h γ) := by
  have hh : ((P.stabilise J h).colouring.hom γ).1 =
      (P.colouring.hom (GGraph.couponTrack J h γ)).1 := by
    refine (congrArg Subtype.val (P.colouring.stabiliseHom_some J h γ)).trans ?_
    simp
  refine congrArg₂ (· * ·) hh (congrArg Units.val ?_)
  refine Fintype.prod_congr _ _ fun top =>
    Fintype.prod_equiv (finCongr (GGraph.length_legs J c top)) _ _ fun i => ?_
  have hi := GGraph.get_legs J c top i
  refine congrArg₂ (fun e => signPower (!e)) (congrArg Prod.snd hi).symm ?_
  exact F.congr rfl (congrArg Prod.fst hi).symm (GGraph.arcTrack_leg J h γ top i)

end Stabilise

section Conjugate

open ColouredSurface.EndIso (pieces)

variable (κ : G)

theorem lineScalar_mapIso_eqToIso (a : G) {Y Z : PointedSkel ℚ A} (h : Y = Z) :
    lineScalar (((lines d).action.F a).mapIso (eqToIso h)) = 1 :=
  (Units.ext rfl).trans (lineScalar_eqToIso h)

theorem lineScalar_pieces {b : Bool} {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q)
    (γ : P.Track q (.inl r)) (γ' : P.Track p (.inl r)) (hγ : β.trans γ = γ') (a : G) (ha) :
    lineScalar ((pieces κ P b).iso (p := p) (q := q) β γ γ' hγ a ha) =
      lineScalar (P.colouring.iso β γ γ' hγ _ rfl) := by
  cases b
  · obtain rfl : GGraph.elem φ β = a := ha
    rfl
  · have hc : ∀ {b c : G} (h : b = c) (Y : PointedSkel ℚ A),
        lineScalar (((lines d).action.congrIso h).app Y) = 1 := fun h Y =>
      Units.ext ((congrArg Subtype.val ((lines d).action.congrIso_hom_app h Y)).trans
        (PointedSkel.eqToHom_val _))
    have hγ' : ∀ (b c : G) (Y : PointedSkel ℚ A),
        lineScalar (((lines d).action.γ b c).app Y) = 1 := fun _ _ _ => Units.ext rfl
    have key {Y Y₁ Y₂ Y₃ Y₄ : PointedSkel ℚ A} {e₀ : Y ≅ Y₁} {e₁ : Y₁ ≅ Y₂} {e₂ : Y₂ ≅ Y₃}
        {e₃ : Y₄ ≅ Y₃} (h₁ : lineScalar e₁ = 1) (h₂ : lineScalar e₂ = 1) (h₃ : lineScalar e₃ = 1) :
        lineScalar (e₀ ≪≫ e₁ ≪≫ e₂ ≪≫ e₃.symm) = lineScalar e₀ := by
      rw [lineScalar_trans, lineScalar_trans, lineScalar_trans, h₁, h₂, one_mul, one_mul]
      exact (congrArg (_ * ·) (inv_eq_one.2 h₃)).trans (mul_one _)
    exact (key (hγ' _ _ _) (hc _ _) (hγ' _ _ _)).trans (Units.ext rfl)

theorem val_pieces {b : Bool} {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) :
    ((pieces κ P b).hom (p := p) γ).1 = (P.colouring.hom γ).1 := by
  cases b
  · rfl
  · have h (top : Bool) : lineScalar (P.colouring.conjugateBase (conjugationMap φ κ).2 γ top) = 1 :=
      (lineScalar_tensorIso (keepsScalars_lines d _) rfl _).trans (Finset.prod_eq_one fun i _ =>
        (lineScalar_signedIso (keepsScalars_lines d _) (Iso.refl _) _).trans
          ((congrArg _ (Units.ext rfl)).trans (map_one _)))
    have h₀ := congrArg Units.val (h false)
    have h₁ := congrArg Units.inv (h true)
    exact (congrArg₂ (· * ·) h₀ (congrArg (_ * ·) h₁)).trans ((one_mul _).trans (mul_one _))

variable (D : TopologicalSpace.Clopens P.space.W)

/-- The same numbers belong to a conjugated graph. -/
def conjugateOn : TrackScalars (P.conjugateOn κ D) where
  toFun {p r} γ := F.toFun (p := p) (r := r) γ
  map_detour {p q r} β γ γ' hγ a ha := by
    rw [F.map_detour β γ γ' hγ _ rfl]
    refine congrArg (· * _) ?_
    refine Eq.symm ((lineScalar_trans _ _).trans ((congrArg (_ * ·) ?_).trans ((mul_one _).trans
      (lineScalar_pieces (P := P) κ (b := GGraph.side D p) β γ γ' hγ a _))))
    exact lineScalar_mapIso_eqToIso a _

theorem coupon_conjugateOn {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) :
    (F.conjugateOn κ D).coupon (p := p) (c := c) γ = F.coupon γ :=
  congrArg (· * _) (val_pieces κ γ)

end Conjugate

/-- All these numbers differ by constants for the arcs. -/
theorem exists_ratio (F F' : TrackScalars P) : ∃ ε : Fin P.graph.arcs → ℚˣ,
    ∀ {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)),
      F'.toFun γ = ε r * F.toFun γ := by
  choose q τ using fun r => P.exists_track (.inl r)
  refine ⟨fun r => F'.toFun (τ r).some / F.toFun (τ r).some, fun {p r} γ => ?_⟩
  have e : Path.Homotopic.Quotient.trans (γ.trans (τ r).some.symm) (τ r).some = γ := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [F.map_detour (p := p) (q := q r) _ _ _ e _ rfl,
    F'.map_detour (p := p) (q := q r) _ _ _ e _ rfl, mul_left_comm, div_mul_cancel]

end TrackScalars

section Ends

variable {M N : ColouredSurface (lines d) φ} [Fintype M.marks] [Fintype N.marks]

/-- The ends of arcs are at the marked points and on the coupons. -/
theorem prod_ends (P : ColouredCobordism M N) (s : Fin P.graph.arcs × Bool → ℚˣ) :
    ∏ a, s a = ((∏ a, s (P.source.tip a)) * ∏ b, s (P.target.tip b)) *
      ∏ c, ∏ top, ∏ i, s ((P.graph.legs c top).get i) := by
  classical
  obtain ⟨E, hE⟩ := P.exists_equiv_tip
  refine (congrArg Additive.toMul (P.graph.sum_ends fun a => Additive.ofMul (s a))).trans ?_
  rw [toMul_add, toMul_sum, toMul_sum, ← E.prod_comp, Fintype.prod_sum_type]
  simp only [hE, Sum.elim_inl, Sum.elim_inr, toMul_ofMul, toMul_sum]
  refine congrArg (_ * ·) (Fintype.prod_congr _ _ fun c => Fintype.prod_congr _ _ fun top => ?_)
  rw [← Fin.sum_univ_fun_getElem, toMul_sum]
  rfl

namespace TrackScalars

/-- The number of the end of an arc at a marked point, seen from a track of this point. -/
def mark {P : ColouredXGraph (lines d) φ} (F : TrackScalars P) {M : ColouredSurface (lines d) φ}
    {o : Bool} (r : M.EndIso P o) {p : M.Point} {a : M.marks} (γ : M.Track p a) : ℚˣ :=
  signPower (!(r.tip a).2)
    (lineScalar (r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl)) * F.toFun (r.track γ))

variable {P Q : ColouredCobordism M N}

/-- The product of the numbers of the coupons and of the ends of arcs at marked points. -/
def total (F : TrackScalars P.toColouredXGraph) : ℚ :=
  (∏ c, F.coupon (P.exists_track (.inr c)).choose_spec.some) *
    ((∏ a, F.mark P.source (M.exists_track a).choose_spec.some) *
      ∏ b, F.mark P.target (N.exists_track b).choose_spec.some : ℚˣ)

/-- The product does not depend on the choice of the numbers. -/
theorem total_eq (F F' : TrackScalars P.toColouredXGraph) : F'.total = F.total := by
  obtain ⟨ε, hε⟩ := F.exists_ratio F'
  let s (a : Fin P.graph.arcs × Bool) : ℚˣ := signPower (!a.2) (ε a.1)
  have hs : ∏ a, s a = 1 := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [Fintype.prod_bool]
    exact inv_mul_cancel (ε r)
  have hc {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) : F'.coupon γ =
      F.coupon γ * (∏ top, ∏ i, s ((P.graph.legs c top).get i) : ℚˣ) := by
    simp only [coupon, hε, map_mul, Finset.prod_mul_distrib, Units.val_mul, s]
    ring
  have hm {L : ColouredSurface (lines d) φ} {o : Bool} (r : L.EndIso P.toColouredXGraph o)
      {p : L.Point} {a : L.marks} (γ : L.Track p a) :
      F'.mark r γ = s (r.tip a) * F.mark r γ := by
    simp only [mark, hε, map_mul, s]
    exact mul_left_comm _ _ _
  have h := congrArg Units.val ((prod_ends P s).symm.trans hs)
  simp only [total, hc, hm, Finset.prod_mul_distrib, Units.val_mul, Units.coe_prod,
    Units.val_one] at h ⊢
  linear_combination (∏ c, F.coupon (P.exists_track (.inr c)).choose_spec.some) *
    ((∏ a, (F.mark P.source (M.exists_track a).choose_spec.some : ℚ)) *
      ∏ b, (F.mark P.target (N.exists_track b).choose_spec.some : ℚ)) * h

/-- Isomorphic cobordisms have the same product. -/
theorem total_comap (F : TrackScalars Q.toColouredXGraph)
    (f : P.toColouredXGraph.Iso Q.toColouredXGraph) (h : P.CarriesEnds Q f.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h) : (F.comap f).total = F.total := by
  have hm {L : ColouredSurface (lines d) φ} {o : Bool} {r : L.EndIso P.toColouredXGraph o}
      {s : L.EndIso Q.toColouredXGraph o} (h : r.Carries s (.refl L rfl) f.toDiffeomorph
        fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h) {p : L.Point} {a : L.marks}
      (γ : L.Track p a) : (F.comap f).mark r γ = F.mark s γ := by
    obtain ⟨h, H⟩ := ColouredSurface.EndIso.carries_iff.1 h
    have ht := r.tip_eq_map s f.toGraphIso h a
    have hγ := r.mapsTrack_track s f.toGraphIso h γ
    rw [mark, mark, F.comap_eq f (congrArg Prod.fst ht) hγ, H γ (congrArg Prod.fst ht) hγ,
      lineScalar_trans, mul_assoc]
    exact congrArg (fun a : Fin Q.graph.arcs × Bool => signPower (!a.2) _) ht.symm
  refine congrArg₂ (· * ·) ?_ (congrArg Units.val (congrArg₂ (· * ·)
    (Fintype.prod_congr _ _ fun a => hm h.1 _) (Fintype.prod_congr _ _ fun a => hm h.2 _)))
  refine Fintype.prod_equiv f.coupon _ _ fun c => ?_
  exact (F.coupon_comap f _).trans (F.coupon_eq _ _)

/-- The numbers of the tracks that are images of those of marked points. -/
theorem toFun_eq {P : ColouredXGraph (lines d) φ} (F : TrackScalars P)
    {M : ColouredSurface (lines d) φ} {o : Bool} (r : M.EndIso P o) {p : M.Point} {a : M.marks}
    (γ : M.Track p a) {b : Fin P.graph.arcs} (hb : (r.tip a).1 = b) {q : P.Point}
    (τ : P.Track q (.inl b)) (h : MarkedSurface.MapsTrack r.toFun γ τ) :
    F.toFun τ = F.toFun (r.track γ) := by
  subst hb
  obtain rfl := r.eq_point h
  rw [r.mapsTrack_iff.1 h]

omit [Fintype M.marks] in
/-- An inserted coupon does not change the numbers of the ends. -/
theorem mark_stabilise {P : ColouredXGraph (lines d) φ} (F : TrackScalars P)
    {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support) {o : Bool}
    {r : M.EndIso P o} {s : M.EndIso (P.stabilise J h) o}
    (H : r.Carries s (.refl M rfl) id fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) {p : M.Point}
    {a : M.marks} (γ : M.Track p a) : (F.stabilise J h).mark s γ = F.mark r γ := by
  obtain ⟨hf, H⟩ := ColouredSurface.EndIso.carries_refl_iff.1 H
  have hf : s.toFun = r.toFun := funext hf
  have ht : s.tip a = ((r.exists_piece J a).choose, (r.tip a).2) := by
    refine Γ.end_injective ((s.toFun_mark a).symm.trans ((congrFun hf a).trans
      ((r.toFun_mark a).trans ((r.exists_piece J a).choose_spec.2 0 (by norm_num)))))
  have hr : (r.tip a).1 = J.arc (s.tip a).1 :=
    (r.exists_piece J a).choose_spec.1.trans (congrArg (fun a => J.arc a.1) ht).symm
  have e : P.colouring.colour (r.track γ) = (P.stabilise J h).colouring.colour (s.track γ) :=
    congrArg PointedSkel.mk (PointedSkel.as_eq_of_iso
      ((r.colourIso γ _ (r.mapsTrack_iff.2 rfl)).symm ≪≫ s.colourIso γ _ (s.mapsTrack_iff.2 rfl)))
  rw [mark, mark, H γ _ ⟨e, rfl⟩, lineScalar_trans, lineScalar_eqToIso, mul_one]
  exact congrArg₂ (fun e u => signPower (!e) (_ * u)) (congrArg Prod.snd ht)
    (F.toFun_eq r γ hr _ (r.mapsTrack_arcTrack J h hr (hf ▸ s.mapsTrack_iff.2 rfl)))

omit [Fintype M.marks] in
/-- Conjugation does not change the numbers of the ends. -/
theorem mark_conjugateOn {P : ColouredXGraph (lines d) φ} (F : TrackScalars P) (κ : G)
    (D : TopologicalSpace.Clopens P.space.W) {o : Bool} {r : M.EndIso P o}
    {s : M.EndIso (P.conjugateOn κ D) o}
    (H : r.Carries s (.refl M rfl) id fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) {p : M.Point}
    {a : M.marks} (γ : M.Track p a) : (F.conjugateOn κ D).mark s γ = F.mark r γ := by
  obtain ⟨hf, H⟩ := ColouredSurface.EndIso.carries_refl_iff.1 H
  have hf : s.toFun = r.toFun := funext hf
  have ht : s.tip a = r.tip a := P.graph.end_injective
    ((s.toFun_mark a).symm.trans ((congrFun hf a).trans (r.toFun_mark a)))
  have e : P.colouring.colour (r.track γ) = (P.conjugateOn κ D).colouring.colour (s.track γ) :=
    congrArg PointedSkel.mk (PointedSkel.as_eq_of_iso
      ((r.colourIso γ _ (r.mapsTrack_iff.2 rfl)).symm ≪≫ s.colourIso γ _ (s.mapsTrack_iff.2 rfl)))
  rw [mark, mark, H γ _ ⟨e, rfl⟩, lineScalar_trans, lineScalar_eqToIso, mul_one]
  exact congrArg₂ (fun e u => signPower (!e) (_ * u)) (congrArg Prod.snd ht)
    (F.toFun_eq r γ (congrArg Prod.fst ht).symm _ (hf ▸ s.mapsTrack_iff.2 rfl))

/-- An inserted coupon does not change the product. -/
theorem total_stabilise (F : TrackScalars P.toColouredXGraph) {Γ : RibbonGraph P.space}
    (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support) {s t}
    (H : P.CarriesEnds ⟨P.toColouredXGraph.stabilise J h, s, t⟩ id
      fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) :
    total (P := ⟨P.toColouredXGraph.stabilise J h, s, t⟩) (F.stabilise J h) = F.total := by
  refine congrArg₂ (· * ·) ?_ (congrArg Units.val (congrArg₂ (· * ·)
    (Fintype.prod_congr _ _ fun _ => F.mark_stabilise J h H.1 _)
    (Fintype.prod_congr _ _ fun _ => F.mark_stabilise J h H.2 _)))
  refine (J.coupon.prod_comp _).symm.trans ?_
  rw [Fintype.prod_option]
  refine (congrArg₂ (· * ·) (F.coupon_stabilise_none J h _) (Fintype.prod_congr _ _ fun c =>
    (F.coupon_stabilise_some J h _).trans (F.coupon_eq _ _))).trans (one_mul _)

/-- Conjugation does not change the product. -/
theorem total_conjugateOn (F : TrackScalars P.toColouredXGraph) (κ : G)
    (D : TopologicalSpace.Clopens P.space.W) {s t}
    (H : P.CarriesEnds ⟨P.toColouredXGraph.conjugateOn κ D, s, t⟩ id
      fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) :
    total (P := ⟨P.toColouredXGraph.conjugateOn κ D, s, t⟩) (F.conjugateOn κ D) = F.total :=
  congrArg₂ (· * ·) (Fintype.prod_congr _ _ fun _ =>
      (F.coupon_conjugateOn κ D _).trans (F.coupon_eq _ _))
    (congrArg Units.val (congrArg₂ (· * ·)
      (Fintype.prod_congr _ _ fun _ => F.mark_conjugateOn κ D H.1 _)
      (Fintype.prod_congr _ _ fun _ => F.mark_conjugateOn κ D H.2 _)))

/-- Cobordisms that represent the same morphism have the same product. -/
theorem total_eq_of_sameMorphism (h : P.SameMorphism Q) (F : TrackScalars P.toColouredXGraph)
    (F' : TrackScalars Q.toColouredXGraph) : F.total = F'.total := by
  induction h with
  | rel P Q h =>
    obtain ⟨f, h⟩ | ⟨_, J, hJ, s, t, rfl, h⟩ | ⟨κ, D, s, t, -, -, rfl, h⟩ := h
    · exact (total_eq _ _).trans (F'.total_comap f h)
    · exact (F.total_stabilise J hJ h).symm.trans (total_eq _ _)
    · exact (F.total_conjugateOn κ D h).symm.trans (total_eq _ _)
  | refl => exact total_eq _ _
  | symm _ _ _ ih => exact (ih F' F).symm
  | trans _ Q _ _ _ ih ih' =>
    obtain ⟨E⟩ := nonempty_trackScalars Q.toColouredXGraph
    exact (ih F E).trans (ih' E F')

end TrackScalars

end Ends

section Strand

variable {M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2} {i : ℝ × ℝ → M.M}
  {hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i)}
  {h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism}
  {a : A} {f : C(M.M, X)} {hf : ∀ m ∈ M.basepoints, f m = x}

/-- The scalar of the cylinder with one arc. -/
theorem TrackScalars.total_strand [Fintype (pin hi h φ a f hf).marks] (u : ℚˣ)
    (F : TrackScalars (strand hi h φ a f hf u).toColouredXGraph) : F.total = u := by
  let E : TrackScalars (strand hi h φ a f hf u).toColouredXGraph :=
    ⟨fun _ => 1, fun _ _ _ _ _ _ => Units.ext (mul_one 1).symm⟩
  let : Unique (pin hi h φ a f hf).marks := Set.uniqueSingleton _
  refine (total_eq E F).trans ?_
  have hs {p} {b : (pin hi h φ a f hf).marks} (γ : (pin hi h φ a f hf).Track p b) :
      E.mark (strand hi h φ a f hf u).source γ = u := Units.ext (mul_one (u : ℚ))
  have ht {p} {b : (pin hi h φ a f hf).marks} (γ : (pin hi h φ a f hf).Track p b) :
      E.mark (strand hi h φ a f hf u).target γ = 1 := Units.ext (mul_one 1)
  unfold total
  simp only [hs, ht, Fintype.prod_unique, mul_one]
  exact one_mul _

/-- Cylinders with one arc represent the same morphism if and only if the colours of their ends are
identified by the same scalar. -/
theorem sameMorphism_strand_iff {s t : ℚˣ} :
    (strand hi h φ a f hf s).SameMorphism (strand hi h φ a f hf t) ↔ s = t := by
  refine ⟨fun H => ?_, by rintro rfl; exact .refl _⟩
  let : Fintype (pin hi h φ a f hf).marks := Set.fintypeSingleton _
  obtain ⟨F⟩ := nonempty_trackScalars (strand hi h φ a f hf s).toColouredXGraph
  obtain ⟨F'⟩ := nonempty_trackScalars (strand hi h φ a f hf t).toColouredXGraph
  exact Units.ext ((F.total_strand s).symm.trans
    ((F.total_eq_of_sameMorphism H F').trans (F'.total_strand t)))

end Strand

end FurtherTheory.GraphHQFT
