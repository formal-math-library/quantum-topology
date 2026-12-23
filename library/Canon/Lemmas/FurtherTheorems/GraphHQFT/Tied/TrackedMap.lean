/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Graph

/-!
# Maps with trivial tracks and coupons without arcs

A presentation of a `G`-graph in a closed manifold has a map in the homotopy class of the graph and
tracks with trivial images.  The map extends over the coupons without arcs, up to homotopy, and the
same tracks belong to the graph without these coupons.

## Main definitions

* `FurtherTheory.GraphHQFT.TrackedMap`: maps with such tracks.
* `FurtherTheory.GraphHQFT.TrackedMap.tied`: the map and the tracks of the reduced graph.

## Main results

* `FurtherTheory.GraphHQFT.TrackedMap.exists_tied`: the map extends over the coupons without arcs.
-/

open Set
open HQFT (BasedMap)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- A closed manifold has no base points on its boundary. -/
theorem boundaryPoints_eq_empty {W : HQFT.Cobordism.{0} 2} (h : (𝓡∂ (2 + 1)).boundary W.W = ∅) :
    boundaryPoints W = ∅ := by
  rw [← W.range_union] at h
  exact subset_empty_iff.1
    (h ▸ union_subset_union (image_subset_range _ _) (image_subset_range _ _))

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A track leads from a base point to a stratum in its component. -/
theorem GGraph.Track.mem_connectedComponent {P : GGraph X x} {p : P.Point} {e : P.graph.Stratum}
    (γ : P.Track p e) :
    P.graph.thick e (1 / 2, 1 / 2, 0) ∈ connectedComponent (p.1 : P.space.W) := by
  obtain ⟨γ, -⟩ := Path.Homotopic.Quotient.mk_surjective γ
  have h₁ : (P.graph.copy e : P.space.W) ∈ connectedComponent (p.1 : P.space.W) :=
    pathComponent_subset_component _ ⟨γ.map continuous_subtype_val⟩
  have h₂ := (RibbonGraph.convex_box.isPreconnected.image _
    (P.graph.continuousOn_thick e)).subset_connectedComponent
      (mem_image_of_mem _ (show ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ box by norm_num [box]))
  rw [connectedComponent_eq h₁]
  exact h₂ (mem_image_of_mem _ (by norm_num [box]))

/-- A map in the homotopy class of a `G`-graph in a closed manifold that sends some more points, the
vertices, to the base point, and tracks with trivial images. -/
structure TrackedMap (P : GGraph X x) where
  boundary_eq : (𝓡∂ (2 + 1)).boundary P.space.W = ∅
  /-- The vertices. -/
  vertices : Set P.space.W
  finite_vertices : vertices.Finite
  vertices_subset : vertices ⊆ P.graph.supportᶜ
  copy_mem : ∀ e, (P.graph.copy e : P.space.W) ∈ vertices
  /-- The map. -/
  map : P.mapClass.Rep
  map_vertex : ∀ w : ↥P.graph.supportᶜ, ↑w ∈ vertices → map.1.1 w = x
  /-- The base points at which the tracks start. -/
  point : P.graph.Stratum → P.Point
  /-- The tracks. -/
  track : ∀ e, P.Track (point e) e
  track_map : ∀ e, ∃ h, ((track e).map map.1.1).cast (map.1.2 _ (point e).2).symm h = .refl x

namespace TrackedMap

variable {P : GGraph X x} (Q : TrackedMap P)

/-- The base points and the vertices. -/
def marked : Set ↥P.graph.supportᶜ :=
  {w | ↑w ∈ P.points ∪ Q.vertices}

/-- The base points of the strata are in closed components. -/
theorem point_mem (e : P.graph.Stratum) : ((Q.point e).1 : P.space.W) ∈ P.points :=
  (Q.point e).2.resolve_left fun h => by simp [boundaryPoints_eq_empty Q.boundary_eq] at h

/-- The map sends marked points to the base point. -/
theorem map_eq_of_mem_marked {w : ↥P.graph.supportᶜ} (hw : w ∈ Q.marked) : Q.map.1.1 w = x :=
  hw.elim (fun hw => Q.map.1.2 w (.inr hw)) (Q.map_vertex w)

variable {Q} {g : C(↥P.graph.dropLone.supportᶜ, X)}
  (h : Q.map.1.1.HomotopicRel (g.comp P.graph.offTied) Q.marked)

include h in
/-- The extended map sends marked points to the base point. -/
theorem apply_offTied {w : ↥P.graph.supportᶜ} (hw : w ∈ Q.marked) : g (P.graph.offTied w) = x :=
  (h.fst_eq_snd hw).symm.trans (Q.map_eq_of_mem_marked hw)

/-- The extended map, with its base points. -/
def tiedMap : BasedMap X x ↥P.graph.dropLone.supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.tiedPoints)) :=
  ⟨g, fun w hw => by
    rw [boundaryPoints_eq_empty Q.boundary_eq, empty_union] at hw
    exact apply_offTied h (w := ⟨w, (P.point_mem w hw.1).1⟩) (.inl hw.1)⟩

/-- The strata of the reduced graph. -/
def tiedStratum : P.graph.dropLone.Stratum → P.graph.Stratum :=
  Sum.map id fun c => P.graph.tied c

/-- The middles of the strata of the reduced graph are in it. -/
theorem thick_tied_mem (e : P.graph.dropLone.Stratum) :
    P.graph.thick (tiedStratum e) (1 / 2, 1 / 2, 0) ∈ P.graph.dropLone.support := by
  rcases e with r | c
  · exact .inr (mem_iUnion.2 ⟨r, mem_image_of_mem _ (by norm_num)⟩)
  · exact .inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ (by norm_num)⟩)

variable {q : BasedMap.HomotopyClass X x ↥P.graph.dropLone.supportᶜ
  (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.tiedPoints))} (hq : .mk (tiedMap h) = q)

variable (Q) in
/-- The base point of a stratum of the reduced graph. -/
def tiedPoint (e : P.graph.dropLone.Stratum) : (P.dropLone q).Point :=
  ⟨P.graph.offTied (Q.point (tiedStratum e)).1, .inr
    ⟨Q.point_mem _, _, (Q.track (tiedStratum e)).mem_connectedComponent, thick_tied_mem e⟩⟩

variable (Q) in
/-- The track of a stratum of the reduced graph. -/
def tiedTrack : ∀ e, (P.dropLone q).Track (tiedPoint Q e) e
  | .inl r => (Q.track (.inl r)).map P.graph.offTied
  | .inr c => (Q.track (.inr (P.graph.tied c))).map P.graph.offTied

include h in
/-- The tracks have trivial images under the extended map. -/
theorem exists_map_track (e : P.graph.Stratum) : ∃ hp hq,
    (((Q.track e).map P.graph.offTied).map g).cast hp hq = .refl x := by
  have hp : (Q.point e).1 ∈ Q.marked := .inl (Q.point_mem e)
  have hq : P.graph.copy e ∈ Q.marked := .inr (Q.copy_mem e)
  obtain ⟨h', e'⟩ := Q.track_map e
  have := map_eq_of_homotopicRel (f := ⟨Q.map.1.1, fun _ => Q.map_eq_of_mem_marked⟩)
    (g := ⟨g.comp P.graph.offTied, fun _ => apply_offTied h⟩) h hp hq (Q.track e)
  refine ⟨(apply_offTied h hp).symm, (apply_offTied h hq).symm, ?_⟩
  rw [← Path.Homotopic.Quotient.map_comp]
  exact this.symm.trans e'

/-- **The extended map and the tracks of the reduced graph.** -/
def tied : TrackedMap (P.dropLone q) where
  boundary_eq := Q.boundary_eq
  vertices := Q.vertices
  finite_vertices := Q.finite_vertices
  vertices_subset _ hv h := Q.vertices_subset hv (P.graph.support_dropLone_subset h)
  copy_mem := by
    rintro (r | c)
    exacts [Q.copy_mem (.inl r), Q.copy_mem (.inr (P.graph.tied c))]
  map := ⟨tiedMap h, hq⟩
  map_vertex w hw := apply_offTied h (w := ⟨w.1, Q.vertices_subset hw⟩) (.inr hw)
  point := tiedPoint Q
  track := tiedTrack Q
  track_map := by
    rintro (r | c)
    exacts [(exists_map_track h (.inl r)).choose_spec,
      (exists_map_track h (.inr (P.graph.tied c))).choose_spec]

include h in
/-- A path between marked points gives the same loop under both maps, up to homotopy. -/
theorem exists_loop {a b : ↥P.graph.supportᶜ} (ha : a ∈ Q.marked) (hb : b ∈ Q.marked)
    (δ : Path a b) {p : Path x x} (hp : ∀ t, p t = Q.map.1.1 (δ t)) :
    ∃ p' : Path x x, (∀ t, p' t = g (P.graph.offTied (δ t))) ∧ p'.Homotopic p := by
  have hm : ∀ t ∈ ({0, 1} : Set I), δ t ∈ Q.marked := by
    rintro t (rfl | rfl)
    exacts [δ.source.symm ▸ ha, δ.target.symm ▸ hb]
  refine ⟨⟨⟨fun t => g (P.graph.offTied (δ t)), by fun_prop⟩, apply_offTied h (hm 0 (by simp)),
    apply_offTied h (hm 1 (by simp))⟩, fun _ => rfl, ?_⟩
  obtain ⟨F⟩ := h.symm
  exact ⟨
    { toFun := fun z => F (z.1, δ z.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => F.apply_zero (δ t)
      map_one_left := fun t => (F.apply_one (δ t)).trans (hp t).symm
      prop' := fun a t ht => F.eq_fst a (hm t ht) }⟩

variable {G : Type w'} [Group G] (T : PointedEilenbergMacLaneOne G X x)

variable (Q) in
/-- **The map extends over the coupons without arcs**, up to a homotopy that is constant at the
marked points, and the extension is in the homotopy class of the reduced graph. -/
theorem exists_tied : ∃ (g : C(↥P.graph.dropLone.supportᶜ, X))
    (h : Q.map.1.1.HomotopicRel (g.comp P.graph.offTied) Q.marked),
      .mk (tiedMap h) = P.tiedClass T := by
  have hd : ∀ w ∈ P.graph.support, w ∉ P.points ∪ Q.vertices := by
    rintro w hw (h | h)
    exacts [(P.point_mem w h).1 hw, Q.vertices_subset h hw]
  obtain ⟨g, h⟩ := P.graph.exists_extension_dropLone
    (fun y => (T.isEilenbergMacLaneOne.2 y).2 2 le_rfl)
    (P.finite_points.union Q.finite_vertices).isClosed
    (fun c _ => disjoint_left.2 fun w hw => hd w (.inl (mem_iUnion.2 ⟨c, hw⟩))) Q.map.1.1
  refine ⟨g, h, (P.bijective_comap_offTied T).1 (Eq.trans ?_ (P.comap_tiedClass T).symm)⟩
  rw [← Q.map.2]
  refine Quotient.sound (h.symm.map fun F => ⟨F.toHomotopy, fun t w hw => F.prop t w (.inl ?_)⟩)
  rw [mem_preimage, boundaryPoints_eq_empty Q.boundary_eq, empty_union] at hw
  exact hw.1

section Tracks

open GGraph

variable {T} (hq : .mk (tiedMap h) = P.tiedClass T)

/-- The tracks of the arcs. -/
theorem liftTrack_tied (r : Fin P.graph.arcs) :
    liftTrack ((tied h hq).track (.inl r)) = Q.track (.inl r) :=
  RibbonGraph.liftTied_map (Q.track (.inl r))

/-- The tracks of the coupons. -/
theorem liftCoupon_tied (c : Fin P.graph.dropLone.coupons) :
    liftCoupon ((tied h hq).track (.inr c)) = Q.track (.inr (P.graph.tied c)) :=
  RibbonGraph.liftTied_map (Q.track (.inr (P.graph.tied c)))

/-- The tracks of the arcs that are determined by those of the coupons. -/
theorem liftTrack_leg_tied (c : Fin P.graph.dropLone.coupons) (top : Bool)
    (i : Fin (P.graph.dropLone.legs c top).length) :
    liftTrack (leg ((tied h hq).track (.inr c)) top i) =
      leg (Q.track (.inr (P.graph.tied c))) top i :=
  (leg_liftCoupon _ _ _).trans (congrArg (fun τ => leg τ top i) (liftCoupon_tied h hq c))

end Tracks

end TrackedMap

end FurtherTheory.GraphHQFT

end
