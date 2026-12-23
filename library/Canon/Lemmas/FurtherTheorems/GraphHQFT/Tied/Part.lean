/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MapChange
import Canon.Lemmas.FurtherTheorems.GraphHQFT.FixedPoints
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Coupon

/-!
# Parts of coloured graphs without coupons that carry no arcs

If a coloured graph is a part of another one, then this is so without the coupons that carry no
arcs, too.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.Extends`: a map off the reduced graph extends one off the graph.
* `FurtherTheory.GraphHQFT.ColouredXGraph.Part.tied`: the part of the reduced graph.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- A thickened stratum is connected. -/
theorem thick_mem_connectedComponent_iff (e : Γ.Stratum) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box) {w : W.W} :
    Γ.thick e p ∈ connectedComponent w ↔ Γ.thick e q ∈ connectedComponent w := by
  have h := (convex_box.isPreconnected.image _ (Γ.continuousOn_thick e))
  exact ⟨fun hw => connectedComponent_eq hw ▸ h.subset_connectedComponent
    (mem_image_of_mem _ hp) (mem_image_of_mem _ hq), fun hw => connectedComponent_eq hw ▸
      h.subset_connectedComponent (mem_image_of_mem _ hq) (mem_image_of_mem _ hp)⟩

/-- A component meets the reduced graph if and only if there is an arc in it. -/
theorem nonempty_inter_dropLone_iff {w : W.W} :
    (connectedComponent w ∩ Γ.dropLone.support).Nonempty ↔
      ∃ r, Γ.arc r (1 / 2, 1 / 2, 0) ∈ connectedComponent w := by
  have h₀ : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box := by norm_num [box]
  constructor
  · rintro ⟨v, hv, h | h⟩ <;> obtain ⟨e, p, hp, rfl⟩ := mem_iUnion.1 h
    · obtain ⟨top, ht⟩ := not_forall.1 (Γ.tied e).2
      have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      let i : Fin (Γ.legs (Γ.tied e) top).length := ⟨0, List.length_pos_iff.2 ht⟩
      refine ⟨_, (Γ.thick_mem_connectedComponent_iff (.inl ((Γ.legs (Γ.tied e) top).get i).1)
        (p := (1 / 2, level ((Γ.legs (Γ.tied e) top).get i).2, 0)) ⟨hs, level_mem _, hz⟩ h₀).1 ?_⟩
      exact mem_of_eq_of_mem (Γ.arc_level _ top i hs hz) <|
        (Γ.thick_mem_connectedComponent_iff (.inr _) (square_subset hp)
          (joint_mem i _ top hs hz)).1 hv
    · exact ⟨e, (Γ.thick_mem_connectedComponent_iff (.inl e) (line_subset hp) h₀).1 hv⟩
  · exact fun ⟨r, hr⟩ => ⟨_, hr, .inr (mem_iUnion.2 ⟨r, _, by norm_num, rfl⟩)⟩

end RibbonGraph

namespace GGraph.IsPart

variable {P Q : GGraph X x} {g : P.mapClass.Rep} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  (F : IsPart g h j arc coupon)

include F

/-- The middle of the image of an arc is the image of a point of this arc. -/
theorem exists_arc_eq (r : Fin P.graph.arcs) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      Q.graph.arc (arc r) (1 / 2, 1 / 2, 0) = j (P.graph.arc r (1 / 2, t, 0)) := by
  obtain ⟨t, ht, h, -⟩ := F.2.2.1 r (1 / 2, 1 / 2, 0) (by norm_num [box])
  exact ⟨t, ht, h⟩

/-- Coupons without arcs are carried to such coupons. -/
theorem isLone_iff {c : Fin P.graph.coupons} : Q.graph.IsLone (coupon c) ↔ P.graph.IsLone c := by
  simp [RibbonGraph.IsLone, F.legs_eq]

/-- Base points in components with arcs are carried to such points. -/
theorem mapsTo_tiedPoints (hj : Continuous j) (hp : MapsTo j P.points Q.points) :
    MapsTo j P.tiedPoints Q.tiedPoints := by
  rintro p ⟨h₀, h⟩
  obtain ⟨r, hr⟩ := P.graph.nonempty_inter_dropLone_iff.1 h
  obtain ⟨t, ht, e⟩ := F.exists_arc_eq r
  refine ⟨hp h₀, Q.graph.nonempty_inter_dropLone_iff.2 ⟨arc r, mem_of_eq_of_mem e ?_⟩⟩
  exact hj.image_connectedComponent_subset p (mem_image_of_mem j
    ((P.graph.thick_mem_connectedComponent_iff (.inl r) (by norm_num [box])
      ⟨by norm_num, ht, by norm_num⟩).1 hr))

end GGraph.IsPart

variable {G : Type w'} [Group G] {T : PointedEilenbergMacLaneOne G X x}

namespace GGraph

open RibbonGraph

variable {P Q : GGraph X x} {g : P.mapClass.Rep} {h : Q.mapClass.Rep}
  {g' : (P.tied T).mapClass.Rep} {h' : (Q.tied T).mapClass.Rep}

/-- The map `g'` off the reduced graph extends the map `g` off the graph, up to a homotopy that is
constant at the base points and at the parallel copies of the strata. -/
def Extends (g : P.mapClass.Rep) (g' : (P.tied T).mapClass.Rep) : Prop :=
  g.1.1.HomotopicRel (g'.1.1.comp P.graph.offTied) P.fixed

/-- Tracks of the reduced graphs that differ by an element do so in the graphs. -/
theorem DiffersBy.lift (K : Extends g g') (H : Extends h h') {q : (Q.tied T).Point}
    {e' : Q.graph.Stratum} {γ' : Path.Homotopic.Quotient q.1 (Q.graph.offTied (Q.graph.copy e'))}
    {p : (P.tied T).Point} {e : P.graph.Stratum}
    {γ : Path.Homotopic.Quotient p.1 (P.graph.offTied (P.graph.copy e))} {a : G}
    (ha : DiffersBy T.fundamentalGroupEquiv h' g' γ' γ a) :
    DiffersBy T.fundamentalGroupEquiv h g (q := old q) (p := old p)
      (liftTied (w := (old q).1) γ') (liftTied (w := (old p).1) γ) a := by
  obtain ⟨K⟩ := K
  obtain ⟨H⟩ := H
  have e := ha.choose
  have h₀ : DiffersBy T.fundamentalGroupEquiv (movedRep h H subset_union_left)
      (movedRep g K subset_union_left) (q := old q) (p := old p)
        (liftTied (w := (old q).1) γ') (liftTied (w := (old p).1) γ) a := by
    obtain ⟨δ', rfl⟩ : ∃ δ' : Path.Homotopic.Quotient (old q).1 (Q.graph.copy _),
        δ'.map Q.graph.offTied = γ' := ⟨_, map_liftTied (w := (old q).1) γ'⟩
    obtain ⟨δ, rfl⟩ : ∃ δ : Path.Homotopic.Quotient (old p).1 (P.graph.copy _),
        δ.map P.graph.offTied = γ := ⟨_, map_liftTied (w := (old p).1) γ⟩
    rw [liftTied_map, liftTied_map]
    obtain ⟨δ', rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ'
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
    exact ha
  exact h₀.moved ⟨K.symm.toHomotopy, fun t v hv => K.symm.eq_fst t (.inl hv)⟩
    ⟨H.symm.toHomotopy, fun t v hv => H.symm.eq_fst t (.inl hv)⟩ fun t =>
      (H.symm.eq_fst t (.inr ⟨_, rfl⟩)).trans (e.symm.trans (K.symm.eq_fst t (.inr ⟨_, rfl⟩)).symm)

end GGraph

open GGraph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}
  {P Q : ColouredXGraph S T.fundamentalGroupEquiv} {h : Q.mapClass.Rep}
  {j : P.space.W → Q.space.W}

namespace ColouredXGraph.Part

variable (F : P.Part Q h j)

/-- The image of a coupon with arcs. -/
def tiedCoupon (c : Fin P.tied.graph.coupons) : Fin Q.tied.graph.coupons :=
  Q.graph.tied.symm ⟨F.coupon (P.graph.tied c), mt F.isPart.isLone_iff.1 (P.graph.tied c).2⟩

theorem tied_tiedCoupon (c : Fin P.tied.graph.coupons) :
    (Q.graph.tied (F.tiedCoupon c) : Fin Q.graph.coupons) = F.coupon (P.graph.tied c) := by
  simp [tiedCoupon]

/-- The morphism of a coupon that is known to be the image of another one. -/
theorem hom_eq_of_eq {c : Fin P.graph.coupons} {c' : Fin Q.graph.coupons} (hc : c' = F.coupon c)
    {q : Q.Point} {p : P.Point} (γ' : Q.Track q (.inr c')) (γ : P.Track p (.inr c)) (a : G)
    (ha : DiffersBy T.fundamentalGroupEquiv h F.map γ' γ a)
    (hl : ∀ top, (Q.graph.legs c' top).length = (P.graph.legs c top).length)
    (hr : ∀ top l, ((Q.graph.legs c' top).get l).1 =
      F.arc ((P.graph.legs c top).get (l.cast (hl top))).1)
    (ha' : ∀ top l, DiffersBy T.fundamentalGroupEquiv h F.map (leg γ' top l)
      (leg γ top (l.cast (hl top))) a)
    (hs : ∀ top l, (((Q.graph.legs c' top).get l).2 != top) =
      (((P.graph.legs c top).get (l.cast (hl top))).2 != top)) :
    let E (top : Bool) : Q.colouring.base γ' top ≅ (S.action.F a).obj (P.colouring.base γ top) :=
      tensorIso _ (hl top) fun l => signedIso _ (F.colourIso (leg γ' top l)
        (leg γ top (l.cast (hl top))) (hr top l) a (ha' top l)) (hs top l)
    Q.colouring.hom γ' ≫ (E true).hom = (E false).hom ≫ (S.action.F a).map (P.colouring.hom γ) := by
  subst hc
  exact F.hom_eq γ' γ a ha

theorem signedIso_congr {q : Q.Point} {r' : Fin Q.graph.arcs} {γ' ρ' : Q.Track q (.inl r')}
    (h' : γ' = ρ') {p : P.Point} {r : Fin P.graph.arcs} {γ ρ : P.Track p (.inl r)} (h : γ = ρ)
    {hr a ha ha'} {e e' : Bool} (he : e = e') :
    signedIso (S.action.F a) (F.colourIso γ' γ hr a ha) he ≍
      signedIso (S.action.F a) (F.colourIso ρ' ρ hr a ha') he := by
  subst h h'
  rfl

variable {g' : P.tied.mapClass.Rep} {h' : Q.tied.mapClass.Rep}

theorem isPart_tied (hm : ∀ (w : ↥P.graph.dropLone.supportᶜ) (w' : ↥Q.graph.dropLone.supportᶜ),
    (w' : Q.space.W) = j w → h'.1.1 w' = g'.1.1 w) :
    IsPart g' h' j F.arc F.tiedCoupon := by
  refine ⟨fun c top => ?_, fun c => ?_, F.isPart.2.2.1, hm⟩
  · exact (congrArg (Q.graph.legs · top) (F.tied_tiedCoupon c)).trans (F.isPart.1 _ top)
  · exact fun p hp => (congrArg (Q.graph.coupon · p) (F.tied_tiedCoupon c)).trans
      (F.isPart.2.1 _ hp)

/-- **A part without the coupons that carry no arcs.** -/
def tied (K : Extends F.map g') (H : Extends h h')
    (hm : ∀ (w : ↥P.graph.dropLone.supportᶜ) (w' : ↥Q.graph.dropLone.supportᶜ),
        (w' : Q.space.W) = j w → h'.1.1 w' = g'.1.1 w) : P.tied.Part Q.tied h' j where
  isClosedEmbedding := F.isClosedEmbedding
  contMDiff := F.contMDiff
  isPreserving := F.isPreserving
  keepsBoundary := F.keepsBoundary
  mapsTo_points := F.isPart.mapsTo_tiedPoints F.isClosedEmbedding.continuous F.mapsTo_points
  map := g'
  arc := F.arc
  coupon := F.tiedCoupon
  isPart := F.isPart_tied hm
  colourIso γ' _ _ γ hr a ha := F.colourIso (liftTrack γ') (liftTrack γ) hr a (ha.lift K H)
  colourIso_detour β γ' γ'' hγ _ _ γ hr a b hb ha hba := F.colourIso_detour (liftDetour β)
    (liftTrack γ') (liftTrack γ'') (by rw [← hγ]; exact liftDetour_trans_track β γ')
      (liftTrack γ) hr a b ((elem_liftDetour β).trans hb) _ _
  colourIso_detour' γ' _ _ _ β γ γ'' hγ hr a b hb ha hab := F.colourIso_detour' (liftTrack γ')
    (liftDetour β) (liftTrack γ) (liftTrack γ'') (by rw [← hγ]; exact liftDetour_trans_track β γ)
      hr a b ((elem_liftDetour β).trans hb) _ _
  hom_eq {_ _ c} γ' γ a ha := by
    have hl top := RibbonGraph.length_of_eq_map ((F.isPart_tied hm).legs_eq c top)
    have hr top l := RibbonGraph.get_of_eq_map ((F.isPart_tied hm).legs_eq c top) l
    have hs : ∀ top l, (((Q.tied.graph.legs (F.tiedCoupon c) top).get l).2 != top) =
        (((P.tied.graph.legs c top).get (l.cast (hl top))).2 != top) := fun top l => by
      rw [hr top l]
      rfl
    have ha' top l := ((F.isPart_tied hm).differsBy_leg ha top l).lift K H (e' := .inl _)
      (e := .inl _)
    have ha₁ : ∀ top l, DiffersBy T.fundamentalGroupEquiv h F.map (leg (liftCoupon γ') top l)
        (leg (liftCoupon γ) top (l.cast (hl top))) a := fun top l =>
      leg_liftCoupon γ' top l ▸ leg_liftCoupon γ top (l.cast (hl top)) ▸ ha' top l
    intro E
    exact Colouring.hom_tied_comp (S.action.F a) P.colouring Q.colouring (h := hl)
      (fun top i => F.signedIso_congr (leg_liftCoupon γ' top i) (leg_liftCoupon γ top _)
        (hr := congrArg Prod.fst (hr top i)) (ha := ha' top i) (ha' := ha₁ top i) (hs top i))
      (F.hom_eq_of_eq (F.tied_tiedCoupon c) (liftCoupon γ') (liftCoupon γ) a (ha.lift K H) hl
        (fun top l => congrArg Prod.fst (hr top l)) ha₁ hs)

end ColouredXGraph.Part

end FurtherTheory.GraphHQFT
