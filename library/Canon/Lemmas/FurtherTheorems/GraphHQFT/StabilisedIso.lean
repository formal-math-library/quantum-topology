/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImagePlace
import Canon.Lemmas.FurtherTheory.GraphHQFT.StabiliseEnd
import Canon.Lemmas.FurtherTheorems.GraphHQFT.KeptColours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Boxes
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Stabilise

/-!
# Isomorphisms of stabilised graphs

Coupons are inserted in two isomorphic coloured `G`-graphs.  If an isomorphism of `G`-graphs carries
one coupon to the other, then the stabilised coloured graphs are isomorphic.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.Iso.mapsTrack_arcTrack`: the images of tracks of pieces.
* `FurtherTheory.GraphHQFT.ColouredXGraph.Iso.KeepsColours.exists_stabilise`: the isomorphism.
* `FurtherTheory.GraphHQFT.GGraph.exists_iso_stabilise`: the identity for graphs in other boxes.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open FurtherTheorems.GraphHQFT.Thickening (SameStrata)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- The framed middle line of a piece is on that of the arc. -/
theorem RibbonGraph.Insertion.exists_line {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W}
    (J : Γ.Insertion Γ') (r : Fin Γ'.arcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ t' ∈ Icc (0 : ℝ) 1, (t ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1) ∧
      ∀ z ∈ Icc (-1 : ℝ) 1, Γ'.arc r (1 / 2, t, z) = Γ.arc (J.arc r) (1 / 2, t', z) := by
  obtain ⟨h, hm, H⟩ := J.arc_eq r
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ((1 / 2, t, z) : ℝ × ℝ × ℝ) ∈ box :=
    fun t ht z hz => ⟨by norm_num, ht, hz⟩
  have h₀ : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    (H _ (hb t ht 0 (by norm_num))).1
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨h t, h₀ t ht, fun ht' => ⟨(h₀ 0 h01.1).1.trans_lt (hm h01.1 ht ht'.1),
    (hm ht h01.2 ht'.2).trans_le (h₀ 1 h01.2).2⟩, fun z hz => ?_⟩
  obtain ⟨-, w, -, h⟩ := H _ (hb t ht z hz)
  simpa using h

/-- A path to a point that is an image, and on. -/
theorem mk_map_trans_cast {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (i : C(Y, Z))
    {a b c : Y} {d d' : Z} (δ : Path a b) (ρ : Path b c) (e : i c = d) (κ : Path d d') :
    Path.Homotopic.Quotient.mk ((δ.map i.continuous).trans
      ((ρ.map i.continuous).trans (κ.cast e rfl))) =
        (((Path.Homotopic.Quotient.mk (δ.trans ρ)).map i).cast rfl e.symm).trans (.mk κ) := by
  subst e
  refine (Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩).trans ?_
  rw [← Path.map_trans]
  rfl

theorem mk_map_cast {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (i : C(Y, Z))
    {a b c : Y} {d : Z} (δ : Path a b) (ρ : Path b c) (e : d = i c) :
    Path.Homotopic.Quotient.mk ((δ.map i.continuous).trans ((ρ.map i.continuous).cast rfl e)) =
      ((Path.Homotopic.Quotient.mk (δ.trans ρ)).map i).cast rfl e := by
  subst e
  refine congrArg Path.Homotopic.Quotient.mk ?_
  exact (Path.map_trans δ ρ i.continuous).symm

variable {X : Type v'} [TopologicalSpace X] {x : X}

section Tracks

variable {P Q : GGraph X x} (f : P.Iso Q) {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ)
  (h : Disjoint P.points Γ.support) {Γ' : RibbonGraph Q.space} (J' : Q.graph.Insertion Γ')
  (h' : Disjoint Q.points Γ'.support) (g : (P.stabilise J h).Iso (Q.stabilise J' h'))
  (hg : ∀ w : P.space.W, g.toDiffeomorph w = f.toDiffeomorph w)
  {p : (P.stabilise J h).Point} {q : (Q.stabilise J' h').Point}

include hg in
/-- An isomorphism carries the tracks of arcs that are given by tracks of their pieces. -/
theorem GGraph.Iso.mapsTrack_arcTrack {r : Fin Γ.arcs} {r' : Fin Γ'.arcs}
    {γ : (P.stabilise J h).Track p (.inl r)} {γ' : (Q.stabilise J' h').Track q (.inl r')}
    (H : g.MapsTrack γ γ') : f.MapsTrack (arcTrack J h γ) (arcTrack J' h' γ') := by
  obtain ⟨w, w', δ, δ', ρ, ρ', rfl, rfl, hδ, hρ, ⟨_, t⟩, ⟨rfl, ht⟩, η, hη, hab, hw, Hz⟩ := H
  obtain ⟨t₁, ht₁, -, h₁⟩ := J.exists_line r ht
  obtain ⟨t₂, ht₂, ht₂', h₂⟩ := J'.exists_line r' (t := 1 / 2) (by norm_num)
  have hz : ∀ z ∈ Ioc 0 η, z ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    ⟨by linarith [hz.1], hz.2.trans hη.2⟩
  refine (f.mapsTrackAt_iff (show ((1 / 2, t₂) : ℝ × ℝ) ∈ Q.graph.face (.inl (J'.arc r')) from
    ⟨rfl, ht₂⟩) (by norm_num) (ht₂' (by norm_num))).1
    ⟨J.incl w, J'.incl w', δ.map J.incl.continuous, δ'.map J'.incl.continuous,
      (ρ.map J.incl.continuous).trans
        ((P.graph.copyPath _ (J.place r) RibbonGraph.centre).cast (J.incl_copy r) rfl),
      (ρ'.map J'.incl.continuous).trans
        ((Q.graph.copyPath _ (J'.place r') RibbonGraph.centre).cast (J'.incl_copy r') rfl),
      mk_map_trans_cast _ _ _ _ _, mk_map_trans_cast _ _ _ _ _, fun s => (hδ s).trans (hg _),
      fun s => ⟨?_, ?_⟩, (1 / 2, t₁), ⟨rfl, ht₁⟩, η, hη, ?_, hw.trans (h₁ η (hz η ⟨hη.1, le_rfl⟩)),
      fun z hz' => ?_⟩
  · exact P.graph.trans_mem_above (α := ρ.map J.incl.continuous)
      (fun s => J.above_subset r (hρ s).1) (fun s => P.graph.copyPoint_mem_above _ _) s
  · exact Q.graph.trans_mem_above (α := ρ'.map J'.incl.continuous)
      (fun s => J'.above_subset r' (hρ s).2) (fun s => Q.graph.copyPoint_mem_above _ _) s
  · exact (congrArg f.toDiffeomorph (h₁ 0 (by norm_num))).symm.trans
      ((hg _).symm.trans (hab.trans (h₂ 0 (by norm_num))))
  · exact (congrArg (· ∈ Q.graph.above _) ((hg _).trans
      (congrArg f.toDiffeomorph (h₁ z (hz z hz'))))).mp (J'.above_subset r' (Hz z hz'))

include hg in
/-- An isomorphism carries the tracks of the old coupons. -/
theorem GGraph.Iso.mapsTrack_couponTrack {c : Fin P.graph.coupons} {c' : Fin Q.graph.coupons}
    {γ : (P.stabilise J h).Track p (.inr (J.coupon (some c)))}
    {γ' : (Q.stabilise J' h').Track q (.inr (J'.coupon (some c')))} (H : g.MapsTrack γ γ') :
    f.MapsTrack (couponTrack J h γ) (couponTrack J' h' γ') := by
  obtain ⟨w, w', δ, δ', ρ, ρ', rfl, rfl, hδ, hρ, a, ha, η, hη, hab, hw, Hz⟩ := H
  have h₁ : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      Γ.rise (.inr (J.coupon (some c))) a z = P.graph.rise (.inr c) a z := fun a ha z hz =>
    J.coupon_eq c ⟨ha.1, ha.2, hz⟩
  have h₂ : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      Γ'.rise (.inr (J'.coupon (some c'))) a z = Q.graph.rise (.inr c') a z := fun a ha z hz =>
    J'.coupon_eq c' ⟨ha.1, ha.2, hz⟩
  have hz : ∀ z ∈ Ioc 0 η, z ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    ⟨by linarith [hz.1], hz.2.trans hη.2⟩
  have h₃ : Γ.above (.inr (J.coupon (some c))) ⊆ P.graph.above (.inr c) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, (J.coupon_eq c hp.1).symm⟩
  have h₄ : Γ'.above (.inr (J'.coupon (some c'))) ⊆ Q.graph.above (.inr c') := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, (J'.coupon_eq c' hp.1).symm⟩
  refine ⟨J.incl w, J'.incl w', δ.map J.incl.continuous, δ'.map J'.incl.continuous,
    (ρ.map J.incl.continuous).cast rfl (J.incl_coupon c).symm,
    (ρ'.map J'.incl.continuous).cast rfl (J'.incl_coupon c').symm, ?_, ?_,
    fun s => (hδ s).trans (hg _), fun s => ⟨h₃ (hρ s).1, h₄ (hρ s).2⟩, a, ha, η, hη, ?_,
    hw.trans (h₁ a ha η (hz η ⟨hη.1, le_rfl⟩)), fun z hz' => ?_⟩
  · exact mk_map_cast _ _ _ _
  · exact mk_map_cast _ _ _ _
  · exact (congrArg f.toDiffeomorph (h₁ a ha 0 (by norm_num))).symm.trans
      ((hg _).symm.trans (hab.trans (h₂ _ (by norm_num) 0 (by norm_num))))
  · exact (congrArg (· ∈ Q.graph.above _) ((hg _).trans
      (congrArg f.toDiffeomorph (h₁ a ha z (hz z hz'))))).mp (h₄ (Hz z hz'))

end Tracks

/-- The identity of the manifold is an isomorphism of graphs with inserted coupons, if these are
given other boxes. -/
theorem GGraph.exists_iso_stabilise (P : GGraph X x) {Γ : RibbonGraph P.space}
    (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support) {Γ₁ Γ' : RibbonGraph P.space}
    (h₁ : P.graph.support = Γ₁.support) (H : SameStrata Γ Γ') (J' : Γ₁.Insertion Γ')
    (h' : Disjoint P.points Γ'.support) :
    ∃ g : (P.stabilise J h).Iso ((P.withBoxes h₁).stabilise J' h'),
      (∀ w : P.space.W, g.toDiffeomorph w = w) ∧ g.arc = H.arc ∧ g.coupon = H.coupon := by
  let e := (P.stabilise J h).isoWithBoxes H
  refine ⟨{
    toDiffeomorph := e.toDiffeomorph
    isPreserving := e.isPreserving
    image_boundaryPoints := e.image_boundaryPoints
    image_points := e.image_points
    arc := e.arc
    coupon := e.coupon
    legs_eq := e.legs_eq
    image_face := e.image_face
    framing_eq := e.framing_eq
    mapClass_eq := ?_ }, fun _ => rfl, rfl, rfl⟩
  obtain ⟨g, hg⟩ := Quotient.exists_rep P.mapClass
  let i : C(↥Γ₁.supportᶜ, ↥P.graph.supportᶜ) :=
    ⟨fun w => ⟨w, fun hw => w.2 (h₁.subset hw)⟩, by fun_prop⟩
  exact ⟨⟨g.comap J.incl fun _ hp => hp,
    congrArg (HQFT.BasedMap.HomotopyClass.comap J.incl fun _ hp => hp) hg⟩,
    ⟨(g.comap i fun _ hp => hp).comap J'.incl fun _ hp => hp,
      congrArg (fun c => HQFT.BasedMap.HomotopyClass.comap J'.incl (fun _ hp => hp)
        (HQFT.BasedMap.HomotopyClass.comap i (fun _ hp => hp) c)) hg⟩,
    fun w w' h => congrArg g.1 (Subtype.ext h)⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredXGraph.Iso

variable {P Q : ColouredXGraph S φ} {F : P.Iso Q} (hF : F.KeepsColours)

variable {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support)
  {Γ' : RibbonGraph Q.space} (J' : Q.graph.Insertion Γ') (h' : Disjoint Q.points Γ'.support)
  (g : (P.toXGraph.stabilise J h).Iso (Q.toXGraph.stabilise J' h'))

include hF in
/-- **An isomorphism of graphs with inserted coupons.**  If an isomorphism that keeps the colours is
compatible with the insertion of coupons in both graphs, then there is one that keeps the colours
between the graphs with these coupons. -/
theorem KeepsColours.exists_stabilise (hg : ∀ w : P.space.W, g.toDiffeomorph w = F.toDiffeomorph w)
    (ha : ∀ r, J'.arc (g.arc r) = F.arc (J.arc r))
    (hc : ∀ c, g.coupon (J.coupon c) = J'.coupon (c.map F.coupon)) :
    ∃ G : (P.stabilise J h).Iso (Q.stabilise J' h'), G.toGraphIso = g ∧ G.KeepsColours := by
  let G : (P.stabilise J h).Iso (Q.stabilise J' h') := {
    toGraphIso := g
    colourIso := fun {p q r r'} hr γ γ' H => F.colourIso ((congrArg J'.arc hr).trans (ha r))
      (GGraph.arcTrack J h γ) (GGraph.arcTrack J' h' γ')
      (F.mapsTrack_arcTrack J h J' h' g hg H)
    colourIso_detour := fun {p p' q q' r r'} hr β β' hβ γ γ' H ρ ρ' hρ hρ' H' b hb hb' => by
      have hβ' : F.MapsDetour (p := GGraph.oldPoint J h p') (p' := GGraph.oldPoint J h p)
          (q := GGraph.oldPoint J' h' q') (q' := GGraph.oldPoint J' h' q) (β.map J.incl)
          (β'.map J'.incl) := by
        obtain ⟨δ, δ', rfl, rfl, hδ⟩ := hβ
        exact ⟨δ.map J.incl.continuous, δ'.map J'.incl.continuous, rfl, rfl,
          fun s => (hδ s).trans (hg _)⟩
      exact F.colourIso_detour ((congrArg J'.arc hr).trans (ha r)) _ _ hβ' _ _
        (F.mapsTrack_arcTrack J h J' h' g hg H) _ _ (hρ ▸ GGraph.trans_arcTrack J h β γ)
        (hρ' ▸ GGraph.trans_arcTrack J' h' β' γ') (F.mapsTrack_arcTrack J h J' h' g hg H') b
        ((GGraph.elem_stabilise φ J h β).trans hb) ((GGraph.elem_stabilise φ J' h' β').trans hb')
    hom_comp := fun {p q c} γ γ' hγ H => by
      intro E
      have hE : ∀ top, ∃ e, E top = eqToIso e := fun top => by
        refine exists_tensorIso_signedIso_eq _ _ _ fun i => ?_
        obtain ⟨e, he⟩ := hF ((congrArg J'.arc (congrArg Prod.fst
          (RibbonGraph.get_of_eq_map (g.legs_eq c top) i))).trans (ha _)) _ _
            (F.mapsTrack_arcTrack J h J' h' g hg (H top i))
        exact ⟨e.symm, congrArg CategoryTheory.Iso.symm he⟩
      refine (comp_eq_comp_iff_heq (hE false) (hE true)).2 ?_
      have hb : ∀ top, (Q.stabilise J' h').colouring.base γ' top =
        (P.stabilise J h).colouring.base γ top := fun top => (hE top).choose
      obtain ⟨_ | d, rfl⟩ := J.coupon.surjective c
      · obtain ⟨e₁, h₁⟩ := P.colouring.exists_stabiliseHom_eq J h γ rfl
        obtain ⟨e₂, h₂⟩ := Q.colouring.exists_stabiliseHom_eq J' h' γ' (hc none)
        have key : ∀ {A B A' B' : C} {f : A ⟶ B} {f' : A' ⟶ B'} (_ : A' = A) (_ : B' = B)
            (_ : ∃ e, f = eqToHom e) (_ : ∃ e, f' = eqToHom e), f ≍ f' := by
          rintro _ _ _ _ _ _ rfl rfl ⟨_, rfl⟩ ⟨_, rfl⟩
          rfl
        exact key (hb false) (hb true) ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
      · have key : ∀ c' (_ : c' = J'.coupon (some (F.coupon d)))
            (γ' : (Q.toXGraph.stabilise J' h').Track q (.inr c')) (_ : g.MapsTrack γ γ'),
            P.colouring.stabiliseHom J h γ ≍ Q.colouring.stabiliseHom J' h' γ' := by
          rintro _ rfl γ' hγ
          exact (P.colouring.stabiliseHom_heq J h γ rfl (heq_quotient_cast _ _)).trans
            ((hF.hom_heq (F.mapsTrack_couponTrack J h J' h' g hg hγ)).trans
              (Q.colouring.stabiliseHom_heq J' h' γ' rfl (heq_quotient_cast _ _)).symm)
        exact key _ (hc (some d)) γ' hγ }
  exact ⟨G, rfl, fun p q r r' hr γ γ' H => hF _ _ _ _⟩

end ColouredXGraph.Iso

end FurtherTheory.GraphHQFT

end
