/-
Marking regions with a wall that has doors.
-/
import Canon.Lemmas.GaugeAnalysis.WebDoors.Patch
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Isomorphism

/-!
# A wall with doors

To a marking region of a three-dimensional bifold we add a room apart from it, less a wall that
cuts the room in two.  On the product with the line the wall may have doors: times at which the
whole room belongs to the region.  Isomorphisms of marked connections extend from the old region to
the two halves of the room, and through one door.

## Main definitions

* `GaugeAnalysis.WebDoors.Wall`: a room with a wall, and `GaugeAnalysis.WebDoors.Wall.region`.
* `GaugeAnalysis.WebDoors.Wall.doorRegion`: the region on the product, with doors.

## Main results

* `GaugeAnalysis.WebDoors.Wall.exists_isMarking`, `GaugeAnalysis.WebDoors.Wall.isCompatible`: markings and
  isomorphisms extend to the halves of the room.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking GaugeAnalysis.WebProductCylinder
open FurtherTheorems.DottedFoams

noncomputable section

namespace GaugeAnalysis.WebDoors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {P Q : BifoldBundle A}

/-- An open interval of times, not empty. -/
def IsDoor (J : Set ℝ) : Prop := IsOpen J ∧ Convex ℝ J ∧ J.Nonempty

/-- A convex room apart from the region `U`, with a wall through a point of it. -/
structure Wall (A : BifoldAtlas 3 I M S) (U : Set M) where
  /-- The room. -/
  patch : Patch A ⊤
  /-- It is convex. -/
  convex : Convex ℝ patch.dom
  /-- It is apart from the region. -/
  disjoint : Disjoint U (A.chart patch.index '' patch.dom)
  /-- The point. -/
  point : Coord 3
  /-- It lies in the room. -/
  point_mem : point ∈ patch.dom

/-- There is a room about each regular point apart from the region. -/
theorem nonempty_wall [IsManifold I ∞ M] {m : M} (hS : m ∉ S) (hU : Uᶜ ∈ 𝓝 m) :
    Nonempty (Wall A U) := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
  have hf : IsFree (A.axes i) x := by_contra fun h => hS ((A.chart_mem_iff i x hx).2 h)
  obtain ⟨a, rfl, hxa, ha⟩ := exists_patch (A := A) (O := ⊤) ⟨hx, hf⟩ trivial
    (((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)) hU)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 a.isOpen_dom x hxa
  refine ⟨⟨⟨a.index, Metric.ball x ε, Metric.isOpen_ball, ⟨x, Metric.mem_ball_self hε⟩,
    fun y hy => a.mem_dom y (hb hy), a.injOn_chart.mono hb⟩, convex_ball x ε, disjoint_left.2 ?_,
    x, Metric.mem_ball_self hε⟩⟩
  rintro _ hy ⟨y, hyb, rfl⟩
  exact ha (hb hyb) hy

namespace Wall

variable (W : Wall A U)

/-- The room. -/
def room : Set M := A.chart W.patch.index '' W.patch.dom

/-- The region with the two halves of the room. -/
def region : Set M := U ∪ A.chart W.patch.index '' {x ∈ W.patch.dom | x 0 ≠ W.point 0}

/-- The room has no singular points. -/
theorem disjoint_room (hw : w ⊆ U) : Disjoint W.room (S ∪ w) := by
  refine disjoint_union_right.2 ⟨disjoint_left.2 ?_, (W.disjoint.mono_left hw).symm⟩
  rintro _ ⟨x, hx, rfl⟩ hS
  obtain ⟨h1, h2⟩ := (W.patch.mem_dom x hx).1
  exact (A.chart_mem_iff _ x h1).1 hS h2

/-- The region off the singular set and `w`. -/
theorem region_diff (hw : w ⊆ U) : W.region \ (S ∪ w) =
    U \ (S ∪ w) ∪ A.chart W.patch.index '' {x ∈ W.patch.dom | x 0 ≠ W.point 0} := by
  rw [region, union_sdiff_distrib,
    ((W.disjoint_room hw).mono_left (image_mono (sep_subset _ _))).sdiff_eq_left]

/-- **Markings extend** to the halves of the room. -/
theorem exists_isMarking (hw : w ⊆ U) {L : SpinLift P (U \ (S ∪ w))} (hL : L.IsMarking U w) :
    ∃ L' : SpinLift P (W.region \ (S ∪ w)), L'.IsMarking W.region w := by
  have ho : IsOpen {x ∈ W.patch.dom | x 0 ≠ W.point 0} := W.patch.isOpen_dom.inter
    (isOpen_ne_fun (PiLp.continuous_apply 2 _ 0) continuous_const)
  let K := signLift W.patch P (V := fun _ => {x ∈ W.patch.dom | x 0 ≠ W.point 0}) (f := fun _ => 1)
    (fun _ => ⟨ho, sep_subset _ _⟩) (fun _ _ => Or.inl rfl) continuousOn_const
    (congrArg _ (union_self _))
  obtain ⟨L', h, -⟩ := exists_gluedMarking hL K (by
    rw [((W.disjoint.mono_left sdiff_subset).mono_right (image_mono (sep_subset _ _))).inter_eq]
    exact isCompatible_empty _ _ _) subset_union_left (W.region_diff hw) fun m hm => hw hm.1
  exact ⟨L', h⟩

/-- **Isomorphisms extend** to the halves of the room. -/
theorem isCompatible [FiniteDimensional ℝ E] [IsManifold I ∞ M] (hw : w ⊆ U)
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ) {L : SpinLift P (W.region \ (S ∪ w))}
    {L' : SpinLift Q (W.region \ (S ∪ w))} (hU : IsOpen (U \ (S ∪ w)))
    (h : L.IsCompatible L' (U \ (S ∪ w)) τ) : L.IsCompatible L' (W.region \ (S ∪ w)) τ := by
  have e := W.region_diff hw
  have := isCompatible_sides W.patch hτ hU W.convex 0 (W.point 0)
    (W.disjoint.mono_left sdiff_subset) e.superset e.superset h
  rwa [← e] at this

/-! ### Doors -/

/-- The product of the room with the line. -/
def tube : Patch (atlas A) (⊤ : Opens (ℝ × M)) where
  index := (none, W.patch.index)
  dom := spaceProj ⁻¹' W.patch.dom
  isOpen_dom := W.patch.isOpen_dom.preimage spaceProj.continuous
  nonempty_dom := ⟨joinTime 0 W.point, by simpa using W.point_mem⟩
  mem_dom z hz := ⟨⟨⟨trivial, (W.patch.mem_dom _ hz).1.1⟩,
    isFree_map.2 (W.patch.mem_dom _ hz).1.2⟩, trivial⟩
  injOn_chart z hz z' hz' e := by
    rw [← joinTime_spaceProj z, ← joinTime_spaceProj z', show z 0 = z' 0 from congrArg Prod.fst e,
      W.patch.injOn_chart hz hz' (congrArg Prod.snd e)]

/-- The region on the product: the wall is open at the times in `J`. -/
def doorRegion (J : Set ℝ) : Set (ℝ × M) := {q | q.2 ∈ W.region ∨ q.1 ∈ J ∧ q.2 ∈ W.room}

/-- The points of the tube off the wall and at the doors. -/
def passage (J : Set ℝ) : Set (Coord 4) := {z ∈ W.tube.dom | z 1 ≠ W.point 0 ∨ z 0 ∈ J}

/-- The passage: the points of the product over them. -/
def hall (J : Set ℝ) : Set (ℝ × M) := (atlas A).chart W.tube.index '' W.passage J

variable {J : Set ℝ}

/-- The tube is convex. -/
theorem convex_tube : Convex ℝ W.tube.dom := W.convex.linear_preimage spaceProj.toLinearMap

/-- The points of the tube at open times. -/
theorem isOpen_passage (hJ : IsOpen J) : IsOpen (W.passage J) :=
  W.tube.isOpen_dom.inter (.union (isOpen_ne_fun (PiLp.continuous_apply 2 _ 1) continuous_const)
    (hJ.preimage (PiLp.continuous_apply 2 _ 0)))

/-- **One door** makes a star-shaped passage. -/
theorem starConvex_passage (hJ : IsDoor J) :
    ∃ z ∈ W.passage J, StarConvex ℝ z (W.passage J) := by
  obtain ⟨-, hJ, t, ht⟩ := hJ
  have hd : joinTime t W.point ∈ W.tube.dom := by simpa [tube] using W.point_mem
  refine ⟨joinTime t W.point, ⟨hd, Or.inr ht⟩, fun z hz b c hb hc hbc =>
    ⟨W.convex_tube hd hz.1 hb hc hbc, ?_⟩⟩
  have h0 : (b • joinTime t W.point + c • z) 0 = b • t + c • z 0 := rfl
  have h1 : (b • joinTime t W.point + c • z) 1 - W.point 0 = c * (z 1 - W.point 0) := by
    rw [show (b • joinTime t W.point + c • z) 1 = b * W.point 0 + c * z 1 from rfl]
    linear_combination W.point 0 * hbc
  rw [h0, ← sub_ne_zero, h1]
  rcases hc.eq_or_lt with rfl | hc'
  · rw [add_zero] at hbc
    simpa [hbc] using ht
  · exact hz.2.imp (fun h => mul_ne_zero hc'.ne' (sub_ne_zero.2 h)) fun h => hJ ht h hb hc hbc

/-- The passage is apart from the old region. -/
theorem disjoint_hall (w : Set M) (J : Set ℝ) : Disjoint (univ ×ˢ (U \ (S ∪ w))) (W.hall J) := by
  refine disjoint_left.2 ?_
  rintro _ h ⟨z, hz, rfl⟩
  exact disjoint_left.1 W.disjoint h.2.1 ⟨_, hz.1, rfl⟩

/-- The region with doors, off the singular set and `w`. -/
theorem doorRegion_diff (hw : w ⊆ U) (J : Set ℝ) : W.doorRegion J \ (univ ×ˢ S ∪ univ ×ˢ w) =
    univ ×ˢ (U \ (S ∪ w)) ∪ W.hall J := by
  have hd := disjoint_left.1 (W.disjoint_room hw)
  rw [← prod_union]
  ext ⟨t, m⟩
  constructor
  · rintro ⟨(h | ⟨x, hx, rfl⟩) | ⟨ht, x, hx, rfl⟩, h'⟩
    · exact Or.inl ⟨trivial, h, fun h'' => h' ⟨trivial, h''⟩⟩
    · exact Or.inr ⟨joinTime t x, ⟨by simpa [tube] using hx.1, Or.inl hx.2⟩,
        Prod.ext rfl (congrArg (A.chart _) (spaceProj_joinTime t x))⟩
    · exact Or.inr ⟨joinTime t x, ⟨by simpa [tube] using hx, Or.inr ht⟩,
        Prod.ext rfl (congrArg (A.chart _) (spaceProj_joinTime t x))⟩
  · rintro (h | ⟨z, hz, e⟩)
    · exact ⟨Or.inl (Or.inl h.2.1), fun h' => h.2.2 h'.2⟩
    · obtain rfl : z 0 = t := congrArg Prod.fst e
      obtain rfl : A.chart W.patch.index (spaceProj z) = m := congrArg Prod.snd e
      exact ⟨hz.2.imp (fun h => Or.inr ⟨_, ⟨hz.1, h⟩, rfl⟩) fun h => ⟨h, _, hz.1, rfl⟩,
        fun h => hd ⟨_, hz.1, rfl⟩ h.2⟩

/-- Without doors the region is the product. -/
theorem doorRegion_empty : W.doorRegion ∅ = univ ×ˢ W.region := by
  ext q
  simp [doorRegion]

/-! ### Two doors -/

variable {J' : Set ℝ}

/-- The passage of one door, and the part of the room at the times of another. -/
def arcs (J J' : Set ℝ) (b : Bool) : Set (Coord 4) :=
  cond b (W.passage J) {z ∈ W.tube.dom | z 0 ∈ J'}

/-- The arcs fill the passage of both doors. -/
theorem union_arcs (J J' : Set ℝ) :
    W.arcs J J' true ∪ W.arcs J J' false = W.passage (J ∪ J') := by
  ext z
  simp only [arcs, passage, cond_true, cond_false, mem_union, mem_ofPred_eq, ← and_or_left,
    or_assoc]

/-- They meet on the two sides of the wall. -/
theorem inter_arcs (h : Disjoint J J') : W.arcs J J' true ∩ W.arcs J J' false =
    {z ∈ W.tube.dom | z 0 ∈ J' ∧ z 1 ≠ W.point 0} := by
  ext z
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3⟩
    exact ⟨h1, h3, h2.resolve_right fun h4 => disjoint_left.1 h h4 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, Or.inl h3⟩, h1, h2⟩

/-- The arcs are open. -/
theorem isOpen_arcs (hJ : IsDoor J) (hJ' : IsDoor J') (b : Bool) : IsOpen (W.arcs J J' b) := by
  cases b
  exacts [W.tube.isOpen_dom.inter (hJ'.1.preimage (PiLp.continuous_apply 2 _ 0)),
    W.isOpen_passage hJ.1]

/-- The points at the times in a convex set on which a coordinate lies in another are convex. -/
theorem convex_box (hJ : Convex ℝ J) (k : Fin 4) (hJ' : Convex ℝ J') :
    Convex ℝ {z ∈ W.tube.dom | z 0 ∈ J ∧ z k ∈ J'} :=
  W.convex_tube.inter <|
    (hJ.linear_preimage (EuclideanSpace.proj 0 : Coord 4 →L[ℝ] ℝ).toLinearMap).inter
      (hJ'.linear_preimage (EuclideanSpace.proj k : Coord 4 →L[ℝ] ℝ).toLinearMap)

/-- The arcs are star-shaped. -/
theorem starConvex_arcs (hJ : IsDoor J) (hJ' : IsDoor J') (b : Bool) :
    ∃ z ∈ W.arcs J J' b, StarConvex ℝ z (W.arcs J J' b) := by
  cases b
  · obtain ⟨t, ht⟩ := hJ'.2.2
    have hz : joinTime t W.point ∈ W.arcs J J' false := ⟨by simpa [tube] using W.point_mem, ht⟩
    have := W.convex_box hJ'.2.1 0 convex_univ
    exact ⟨_, hz, (by simpa [arcs] using this : Convex ℝ (W.arcs J J' false)) hz⟩
  · exact W.starConvex_passage hJ

/-- **Two doors** make an annulus of the passage. -/
def twoDoors (hJ : IsDoor J) (hJ' : IsDoor J') (h : Disjoint J J') :
    SlitCover (W.passage (J ∪ J')) where
  slit := W.arcs J J'
  part b := {z ∈ W.tube.dom | z 0 ∈ J' ∧ z 1 ∈ cond b (Ioi (W.point 0)) (Iio (W.point 0))}
  isOpen_slit := W.isOpen_arcs hJ hJ'
  simplyConnected_slit b := by
    obtain ⟨z, hz, hs⟩ := W.starConvex_arcs hJ hJ' b
    have := hs.contractibleSpace ⟨z, hz⟩
    infer_instance
  locallyPathConnected_slit b := (W.isOpen_arcs hJ hJ' b).locallyPathConnectedSpace
  union_slit := W.union_arcs J J'
  inter_slit := by
    rw [W.inter_arcs h]
    ext z
    simp only [cond_true, cond_false, mem_ofPred_eq, mem_union, ← and_or_left, mem_Ioi, mem_Iio,
      ← lt_or_lt_iff_ne, or_comm]
  isPreconnected_part b := (W.convex_box hJ'.2.1 1 (by
    cases b
    exacts [convex_Iio _, convex_Ioi _])).isPreconnected

end Wall

end GaugeAnalysis.WebDoors

end
