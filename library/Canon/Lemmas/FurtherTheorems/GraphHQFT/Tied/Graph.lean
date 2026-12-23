/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Conjugation
import Canon.Lemmas.FurtherTheory.GraphHQFT.DividedArc
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.LoneCoupons
import Canon.Lemmas.FurtherTheory.GraphHQFT.Stabilisation
import Canon.Lemmas.FurtherProofs.Exterior.PointExtension
import Canon.Topology.EilenbergMacLane.Pointed

/-!
# `G`-graphs without coupons that carry no arcs

A `G`-graph may have coupons without arcs.  Without them it is a `G`-graph with the same detours and
tracks if the target is a space `K(G, 1)`.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.liftTied`: the classes of paths off both graphs.
* `FurtherTheory.GraphHQFT.GGraph.dropLone`: the `G`-graph without the coupons that carry no arcs,
  for a class of maps on its complement.
* `FurtherTheory.GraphHQFT.GGraph.tied`: the `G`-graph for the class that is given by the graph.
* `FurtherTheory.GraphHQFT.GGraph.liftDetour`: the detours off both graphs.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.bijective_comap_offTied`: classes of maps off both graphs.
* `FurtherTheory.GraphHQFT.GGraph.elem_liftDetour`: a detour has the same element for both graphs.
-/

open Set
open HQFT (BasedMap)
open scoped ContDiff Manifold unitInterval

universe w w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- Points off the graph are off the reduced graph. -/
def offTied : C(↥Γ.supportᶜ, ↥Γ.dropLone.supportᶜ) :=
  .inclusion (compl_subset_compl.2 Γ.support_dropLone_subset)

/-- A point off the reduced graph that is on no coupon without arcs is off the graph. -/
theorem mem_compl_support {w : W.W} (hw : w ∈ Γ.dropLone.supportᶜ)
    (h : ∀ c, Γ.IsLone c → w ∉ Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) : w ∈ Γ.supportᶜ := by
  rw [Γ.support_eq_dropLone]
  exact fun h' => h'.elim hw fun h' => (mem_iUnion₂.1 h').elim fun c ⟨hc, h'⟩ => h c hc h'

/-- A coupon does not meet the boundary. -/
theorem disjoint_coupon_boundary (c : Fin Γ.coupons) :
    Disjoint (Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) ((𝓡∂ (2 + 1)).boundary W.W) := by
  obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_coupon c
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ hb
  obtain ⟨e, he, -⟩ := (H q ⟨hU (square_subset hq), by simp [within]⟩).2.1.1 hb
  exact he

/-- On the boundary the graph and the reduced graph have the same points. -/
theorem mem_support_dropLone_iff {w : W.W} (hw : w ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    w ∈ Γ.dropLone.support ↔ w ∈ Γ.support :=
  ⟨fun h => Γ.support_dropLone_subset h, fun h => by_contra fun h' => Γ.mem_compl_support h'
    (fun c _ hc => (Γ.disjoint_coupon_boundary c).notMem_of_mem_left hc hw) h⟩

variable {Γ} {w v u : ↥Γ.supportᶜ}

/-- A class of paths off the reduced graph, as one off the graph. -/
def liftTied (γ : Path.Homotopic.Quotient (Γ.offTied w) (Γ.offTied v)) :
    Path.Homotopic.Quotient w v :=
  (Equiv.ofBijective _ (Γ.bijective_quotient_map_dropLone w v)).symm γ

/-- The lifted class is the one with the given image. -/
theorem liftTied_eq_iff {γ : Path.Homotopic.Quotient (Γ.offTied w) (Γ.offTied v)}
    {δ : Path.Homotopic.Quotient w v} : liftTied γ = δ ↔ γ = δ.map Γ.offTied :=
  (Equiv.ofBijective _ (Γ.bijective_quotient_map_dropLone w v)).symm_apply_eq

/-- The image of the lifted class. -/
theorem map_liftTied (γ : Path.Homotopic.Quotient (Γ.offTied w) (Γ.offTied v)) :
    (liftTied γ).map Γ.offTied = γ :=
  (liftTied_eq_iff.1 rfl).symm

/-- The lift of an image. -/
theorem liftTied_map (γ : Path.Homotopic.Quotient w v) : liftTied (γ.map Γ.offTied) = γ :=
  liftTied_eq_iff.2 rfl

/-- Products of classes of paths. -/
theorem liftTied_trans (γ : Path.Homotopic.Quotient (Γ.offTied w) (Γ.offTied v))
    (δ : Path.Homotopic.Quotient (Γ.offTied v) (Γ.offTied u)) :
    (liftTied γ).trans (liftTied δ) = liftTied (γ.trans δ) :=
  (liftTied_eq_iff.2 (by rw [map_trans_class, map_liftTied, map_liftTied])).symm

/-- Classes of reversed paths. -/
theorem liftTied_symm (γ : Path.Homotopic.Quotient (Γ.offTied w) (Γ.offTied v)) :
    (liftTied γ).symm = liftTied γ.symm :=
  (liftTied_eq_iff.2 (by rw [map_symm_class, map_liftTied])).symm

/-- The class of a path off the reduced graph that is off the graph. -/
theorem liftTied_mk (δ : Path (Γ.offTied w) (Γ.offTied v)) (δ' : Path w v)
    (h : ∀ s, (δ' s : W.W) = δ s) : liftTied (.mk δ) = .mk δ' :=
  liftTied_eq_iff.2 (congrArg _ (Path.ext (funext fun s => Subtype.ext (h s).symm)))

variable (Γ)

/-- The paths from coupons to their arcs are the same. -/
theorem legPath_dropLone (c : Fin Γ.dropLone.coupons) (top : Bool)
    (i : Fin (Γ.legs (Γ.tied c) top).length) (s : I) :
    (Γ.legPath (Γ.tied c) top i s : W.W) = Γ.dropLone.legPath c top i s := by
  unfold legPath
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

/-- **Maps off the reduced graph** have the same homotopy classes as maps off the graph, relative to
a closed set that meets no coupon without arcs. -/
theorem bijective_comap_offTied (T : PointedEilenbergMacLaneOne G X x) {A : Set W.W}
    (hA : IsClosed A)
    (hΓ : ∀ c, Γ.IsLone c → Disjoint (Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) A) :
    Function.Bijective (BasedMap.HomotopyClass.comap (X := X) (x := x) Γ.offTied
      (S := Subtype.val ⁻¹' A) (T := Subtype.val ⁻¹' A) fun _ h => h) := by
  have hT := fun y => (T.isEilenbergMacLaneOne.2 y).2
  refine ⟨?_, ?_⟩
  · rintro ⟨g₀⟩ ⟨g₁⟩ h
    exact Quotient.sound (Γ.homotopicRel_of_dropLone (fun y => hT y 3 (by norm_num)) hA hΓ
      (Quotient.exact h))
  · rintro ⟨f⟩
    obtain ⟨g, hg⟩ := Γ.exists_extension_dropLone (fun y => hT y 2 le_rfl) hA hΓ f.1
    refine ⟨.mk ⟨g, fun w hw => ?_⟩, Quotient.sound hg.symm⟩
    have hw' := Γ.mem_compl_support w.2 fun c hc h => (hΓ c hc).notMem_of_mem_left h hw
    exact (hg.fst_eq_snd (x := ⟨w, hw'⟩) hw).symm.trans (f.2 ⟨w, hw'⟩ hw)

end RibbonGraph

/-- The base points of the boundary are finite. -/
theorem finite_boundaryPoints (W : HQFT.Cobordism.{0} 2) : (boundaryPoints W).Finite :=
  ((HQFTExterior.finite_basepoints _).image _).union ((HQFTExterior.finite_basepoints _).image _)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

namespace GGraph

variable (P : GGraph X x)

/-- The base points in components that meet the reduced graph. -/
def tiedPoints : Set P.space.W :=
  {p ∈ P.points | (connectedComponent p ∩ P.graph.dropLone.support).Nonempty}

/-- The **`G`-graph without the coupons that carry no arcs**, for a class of maps on its
complement. -/
def dropLone (g : BasedMap.HomotopyClass X x ↥P.graph.dropLone.supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.tiedPoints))) : GGraph X x where
  space := P.space
  graph := P.graph.dropLone
  points := P.tiedPoints
  point_mem p hp := ⟨fun h => (P.point_mem p hp.1).1 (P.graph.support_dropLone_subset h),
    (P.point_mem p hp.1).2.1, hp.2⟩
  existsUnique_point w hw h := by
    obtain ⟨p, hp, hu⟩ := P.existsUnique_point w (P.graph.support_dropLone_subset hw) h
    exact ⟨p, ⟨⟨hp.1, w, connectedComponent_eq hp.2 ▸ mem_connectedComponent, hw⟩, hp.2⟩,
      fun q hq => hu q ⟨hq.1.1, hq.2⟩⟩
  mapClass := g

/-- The base points of the reduced graph are off the graph. -/
theorem notMem_of_tiedPoints {p : P.space.W} (hp : p ∈ boundaryPoints P.space ∪ P.tiedPoints) :
    p ∉ P.graph.support :=
  hp.elim P.graph.boundaryPoint_notMem fun h => (P.point_mem p h.1).1

variable (T : PointedEilenbergMacLaneOne G X x)

include T in
/-- Maps off both graphs have the same homotopy classes. -/
theorem bijective_comap_offTied : Function.Bijective (BasedMap.HomotopyClass.comap (X := X) (x := x)
    P.graph.offTied (S := Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.tiedPoints))
      (T := Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.tiedPoints)) fun _ h => h) :=
  P.graph.bijective_comap_offTied T ((finite_boundaryPoints _).union
    (P.finite_points.subset fun _ h => h.1)).isClosed fun c _ => disjoint_left.2 fun _ hw hp =>
      P.notMem_of_tiedPoints hp (.inl (mem_iUnion.2 ⟨c, hw⟩))

/-- The class of the maps off the reduced graph that extend maps in the class of the graph, up to
homotopy. -/
def tiedClass : BasedMap.HomotopyClass X x ↥P.graph.dropLone.supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.tiedPoints)) :=
  (Equiv.ofBijective _ (P.bijective_comap_offTied T)).symm
    (P.mapClass.comap (.id _) fun _ h => h.imp_right And.left)

/-- The maps off the reduced graph restrict to maps in the class of the graph. -/
theorem comap_tiedClass : (P.tiedClass T).comap P.graph.offTied (fun _ h => h) =
    P.mapClass.comap (.id _) fun _ h => h.imp_right And.left :=
  (Equiv.ofBijective _ (P.bijective_comap_offTied T)).apply_symm_apply _

/-- The **`G`-graph without the coupons that carry no arcs.** -/
abbrev tied : GGraph X x :=
  P.dropLone (P.tiedClass T)

/-- Every map in the class of the graph is homotopic to one that extends to a map in the class of
the reduced graph, relative to the boundary and the base points. -/
theorem exists_rep_tied (f : P.mapClass.Rep) : ∃ g : (P.tied T).mapClass.Rep,
    f.1.1.HomotopicRel (g.1.1.comp P.graph.offTied)
      (Subtype.val ⁻¹' ((𝓡∂ (2 + 1)).boundary P.space.W ∪ P.points)) := by
  have hd : ∀ c : Fin P.graph.coupons, Disjoint (P.graph.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}))
      ((𝓡∂ (2 + 1)).boundary P.space.W ∪ P.points) := fun c =>
    disjoint_union_right.2 ⟨P.graph.disjoint_coupon_boundary c, disjoint_left.2 fun w hw hp =>
      (P.point_mem w hp).1 (.inl (mem_iUnion.2 ⟨c, hw⟩))⟩
  obtain ⟨g, hg⟩ := P.graph.exists_extension_dropLone
    (fun y => (T.isEilenbergMacLaneOne.2 y).2 2 le_rfl)
    (((𝓡∂ (2 + 1)).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).union P.finite_points.isClosed)
    (fun c _ => hd c) f.1.1
  have hA : boundaryPoints P.space ∪ P.tiedPoints ⊆ (𝓡∂ (2 + 1)).boundary P.space.W ∪ P.points :=
    union_subset_union (P.space.range_union ▸
      union_subset_union (image_subset_range _ _) (image_subset_range _ _)) fun _ h => h.1
  have hg' : ∀ w ∈ Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.tiedPoints), g w = x := fun w hw =>
    (hg.fst_eq_snd (x := ⟨w, P.notMem_of_tiedPoints hw⟩) (hA hw)).symm.trans
      (f.1.2 ⟨w, P.notMem_of_tiedPoints hw⟩ (hw.imp_right And.left))
  refine ⟨⟨⟨g, hg'⟩, (P.bijective_comap_offTied T).1 ?_⟩, hg⟩
  refine Eq.trans ?_ (P.comap_tiedClass T).symm
  rw [← f.2]
  exact Quotient.sound (hg.symm.map fun F => ⟨F.toHomotopy, fun t w hw => F.prop t w (hA hw)⟩)

variable {P T}

/-- A base point of the reduced graph is one of the graph. -/
def old (p : (P.tied T).Point) : P.Point :=
  ⟨⟨p.1.1, P.notMem_of_tiedPoints p.2⟩, p.2.imp_right And.left⟩

/-- A detour off the reduced graph gives one off the graph. -/
def liftDetour {p q : (P.tied T).Point} (β : (P.tied T).Detour p q) :
    P.Detour (old p) (old q) :=
  RibbonGraph.liftTied (Γ := P.graph) (w := (old p).1) (v := (old q).1) β

/-- A track of an arc off the reduced graph gives one off the graph. -/
def liftTrack {p : (P.tied T).Point} {r : Fin P.graph.arcs} (γ : (P.tied T).Track p (.inl r)) :
    P.Track (old p) (.inl r) :=
  RibbonGraph.liftTied (Γ := P.graph) (w := (old p).1) (v := P.graph.copy (.inl r)) γ

/-- A track of a coupon off the reduced graph gives one off the graph. -/
def liftCoupon {p : (P.tied T).Point} {c : Fin P.graph.dropLone.coupons}
    (γ : (P.tied T).Track p (.inr c)) : P.Track (old p) (.inr (P.graph.tied c)) :=
  RibbonGraph.liftTied (Γ := P.graph) (w := (old p).1) (v := P.graph.copy (.inr (P.graph.tied c))) γ

/-- The constant detour. -/
theorem liftDetour_refl (p : (P.tied T).Point) :
    liftDetour (.refl p.1) = (.refl (old p).1 : P.Detour (old p) (old p)) :=
  P.graph.liftTied_map (.refl (old p).1)

/-- Products of detours. -/
theorem liftDetour_trans {p q q' : (P.tied T).Point} (β : (P.tied T).Detour p q)
    (δ : (P.tied T).Detour q q') :
    (liftDetour β).trans (liftDetour δ) = liftDetour (p := p) (q := q') (β.trans δ) :=
  RibbonGraph.liftTied_trans (w := (old p).1) (v := (old q).1) (u := (old q').1) β δ

/-- Products of detours and tracks of arcs. -/
theorem liftDetour_trans_track {p q : (P.tied T).Point} (β : (P.tied T).Detour p q)
    {r : Fin P.graph.arcs} (γ : (P.tied T).Track q (.inl r)) :
    (liftDetour β).trans (liftTrack γ) = liftTrack (p := p) (β.trans γ) :=
  RibbonGraph.liftTied_trans (w := (old p).1) (v := (old q).1) (u := P.graph.copy (.inl r)) β γ

/-- Products of detours and tracks of coupons. -/
theorem liftDetour_trans_coupon {p q : (P.tied T).Point} (β : (P.tied T).Detour p q)
    {c : Fin (P.tied T).graph.coupons} (γ : (P.tied T).Track q (.inr c)) :
    (liftDetour β).trans (liftCoupon γ) = liftCoupon (p := p) (β.trans γ) :=
  RibbonGraph.liftTied_trans (w := (old p).1) (v := (old q).1)
    (u := P.graph.copy (.inr (P.graph.tied c))) β γ

/-- The tracks of arcs that a track of a coupon determines. -/
theorem leg_liftCoupon {p : (P.tied T).Point} {c : Fin (P.tied T).graph.coupons}
    (γ : (P.tied T).Track p (.inr c)) (top : Bool) (i : Fin ((P.tied T).graph.legs c top).length) :
    liftTrack (leg γ top i) = leg (liftCoupon γ) top i :=
  (RibbonGraph.liftTied_trans (w := (old p).1) (v := P.graph.copy (.inr (P.graph.tied c)))
    (u := P.graph.copy (.inl ((P.graph.legs (P.graph.tied c) top).get i).1)) γ
      (.mk (P.graph.dropLone.legPath c top i))).symm.trans (congrArg _ (RibbonGraph.liftTied_mk _
        (P.graph.legPath (P.graph.tied c) top i) (P.graph.legPath_dropLone c top i)))

/-- Both detours have the same element. -/
theorem elem_liftDetour {p q : (P.tied T).Point} (β : (P.tied T).Detour p q) :
    elem T.fundamentalGroupEquiv (liftDetour β) = elem T.fundamentalGroupEquiv β := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep P.mapClass
  obtain ⟨g, hg⟩ := Quotient.exists_rep (P.tied T).mapClass
  have h := P.comap_tiedClass T
  rw [← hf, ← show _ = P.tiedClass T from hg] at h
  obtain ⟨β, rfl⟩ : ∃ b : P.Detour (old p) (old q), b.map P.graph.offTied = β :=
    ⟨_, RibbonGraph.map_liftTied (w := (old p).1) (v := (old q).1) β⟩
  have key := map_eq_of_homotopicRel (Quotient.exact h) p.2 q.2 β
  have e : liftDetour (p := p) (q := q) (β.map P.graph.offTied) = β := RibbonGraph.liftTied_map β
  rw [e]
  refine (elem_eq hf β).trans (Eq.trans ?_
    (elem_eq (P := P.tied T) hg (p := p) (q := q) (β.map P.graph.offTied)).symm)
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  exact congrArg (fun γ => T.fundamentalGroupEquiv (.op (FundamentalGroup.fromPath γ))) key.symm

/-- Both tracks have the same degree. -/
theorem degree_liftTrack {p : (P.tied T).Point} {r : Fin P.graph.arcs}
    (γ : (P.tied T).Track p (.inl r)) :
    degree T.fundamentalGroupEquiv (liftTrack γ) = degree T.fundamentalGroupEquiv γ := by
  have h₁ := (congrArg _ (RibbonGraph.liftTied_mk _ (P.graph.meridian r) fun s => rfl).symm).trans
    (RibbonGraph.liftTied_trans (w := (old p).1) (v := P.graph.copy (.inl r))
      (u := P.graph.copy (.inl r)) γ (.mk (P.graph.dropLone.meridian r)))
  exact (congrArg (elem _ (p := old p) (q := old p)) ((congrArg₂ _ h₁
    (RibbonGraph.liftTied_symm (w := (old p).1) (v := P.graph.copy (.inl r)) γ)).trans
      (RibbonGraph.liftTied_trans _ _))).trans (elem_liftDetour (p := p) (q := p) _)

end GGraph

end FurtherTheory.GraphHQFT
