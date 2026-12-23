import Canon.Lemmas.Links2.Proofs.GraphThickening.Star
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Thickening

/-!
# Thickened graphs

The thickened graphs of the proofs are read from a height: the points of height less than one are
covered by the open stars of the nodes, and two stars meet in the tubes of the edges that join the
nodes. The official thickened graphs are given by their handles, which are balls and solid tubes.

Every official thickened graph of dimension three in a Hausdorff space, with numbered vertices and
edges and without loops and multiple edges, is a thickened graph of the proofs. The proofs do not
ask that the stars of the nodes are balls, so not every thickened graph of the proofs arises in this
way.

## Main definitions and statements

* `Published2.Links.GraphThickening.ofSimple`: an official thickened graph as one of the proofs.
* `Published2.Links.GraphThickening.height_ofSimple_eq_zero_iff`: the graph itself is the official
  one.
* `Published2.Links.GraphThickening.midSlice_ofSimple`: the slices halfway along the edges are the
  official cocores without their boundary circles.
* `Published2.Links.GraphThickening.exists_forall_ne_ofSimple`: the proofs have more thickened
  graphs.
-/

noncomputable section

open Metric Set Topology Function

namespace Published2.Links.GraphThickening

section Tube

variable {n : ℕ} {V E X : Type*} [TopologicalSpace X] (T : Published2.GraphThickening n V E X)

/-- The inside of a solid tube. -/
abbrev openTube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) := ball 0 1 ×ˢ Ioo 0 1

theorem isOpen_openTube (n : ℕ) : IsOpen (openTube n) := isOpen_ball.prod isOpen_Ioo

local instance (n : ℕ) : Nonempty (openTube n) :=
  ⟨⟨(0, 1 / 2), by simp, by norm_num⟩⟩

/-- The inside of a solid tube as a part of the closed one. -/
def toClosedTube (z : openTube n) : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval :=
  (⟨z.1.1, ball_subset_closedBall z.2.1⟩, ⟨z.1.2, Ioo_subset_Icc_self z.2.2⟩)

theorem isEmbedding_toClosedTube : IsEmbedding (toClosedTube (n := n)) :=
  .of_comp (by unfold toClosedTube; fun_prop)
    (continuous_subtype_val.prodMap continuous_subtype_val) .subtypeVal

/-- The inside of a tube. -/
theorem range_tube_comp (e : E) : range (T.tube e ∘ toClosedTube) =
    {x | ∃ p, T.tube e p = x ∧ ‖p.1.1‖ < 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨toClosedTube z, rfl, mem_ball_zero_iff.1 z.2.1,
      fun h => z.2.2.1.ne' (congrArg Subtype.val h), fun h => z.2.2.2.ne (congrArg Subtype.val h)⟩
  · rintro ⟨p, rfl, h, h0, h1⟩
    exact ⟨⟨(p.1.1, p.2), mem_ball_zero_iff.2 h, unitInterval.pos_iff_ne_zero.2 h0,
      unitInterval.lt_one_iff_ne_one.2 h1⟩, rfl⟩

/-- The inside of a tube is open. -/
theorem isOpenEmbedding_tube_comp [T2Space X] (e : E) :
    IsOpenEmbedding (T.tube e ∘ toClosedTube) := by
  have := T.finite_edges
  have := T.finite_vertices
  refine ⟨(isEmbedding_tube T e).comp isEmbedding_toClosedTube, ?_⟩
  convert T.isOpen_region.sdiff ((isClosed_iUnion_of_finite (isClosed_range_ball T)).union
    ((toFinite {f | f ≠ e}).isClosed_biUnion fun f _ => isClosed_range_tube T f)) using 1
  rw [range_tube_comp]
  ext x
  constructor
  · rintro ⟨p, rfl, h, h0, h1⟩
    refine ⟨(tube_mem_region T).2 h, ?_⟩
    rintro (hx | hx)
    · obtain ⟨v, y, hy⟩ := mem_iUnion.1 hx
      exact (T.eq_zero_or_eq_one_of_tube_eq_ball e p v y hy.symm).elim h0 h1
    · obtain ⟨f, hf, r, hr⟩ := mem_iUnion₂.1 hx
      exact hf (tube_inj hr).1
  · rintro ⟨hx, hn⟩
    have hb (v y) : T.ball v y ≠ x := fun h => hn (Or.inl (mem_iUnion.2 ⟨v, y, h⟩))
    by_cases h : ∃ f p, T.tube f p = x
    · obtain ⟨f, p, rfl⟩ := h
      obtain rfl : f = e := by_contra fun h => hn (Or.inr (mem_iUnion₂.2 ⟨f, h, p, rfl⟩))
      have hend (c : Bool) : p.2 ≠ if c then 1 else 0 := fun h => by
        obtain ⟨y, -, hy⟩ := T.tube_end_mem f c p.1
        exact hb _ y (hy.trans (by rw [← h]))
      exact ⟨p, rfl, (tube_mem_region T).1 hx, hend false, hend true⟩
    · push Not at h
      obtain ⟨v, y, -, hy⟩ := exists_of_mem_region T hx h
      exact absurd hy (hb v y)

/-- A tube in coordinates of the open disc and of the open interval. -/
def tubeChart [T2Space X] (e : E) : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n) × ℝ) X :=
  ((isOpen_openTube n).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans
    ((isOpenEmbedding_tube_comp T e).toOpenPartialHomeomorph _)

theorem tubeChart_source [T2Space X] (e : E) : (tubeChart T e).source = openTube n := by
  rw [tubeChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ, Subtype.range_coe]

theorem tubeChart_target [T2Space X] (e : E) : (tubeChart T e).target =
    {x | ∃ p, T.tube e p = x ∧ ‖p.1.1‖ < 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} := by
  rw [← range_tube_comp]
  simp [tubeChart]

theorem tubeChart_apply [T2Space X] (e : E) (z : openTube n) :
    tubeChart T e z = T.tube e (toClosedTube z) :=
  congrArg (T.tube e ∘ toClosedTube) (IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _
    (isOpen_openTube n).isOpenEmbedding_subtypeVal)

end Tube

/-! ### The coordinate along an edge -/

section Progress

variable {n : ℕ} {V E X : Type*} [TopologicalSpace X] (T : Published2.GraphThickening n V E X)

open Classical in
/-- The coordinate along an edge: it is zero on the star of the first end and one on the star of the
second end, outside of the tube of the edge. -/
def progress (e : E) : X → ℝ :=
  extend (T.tube e) (fun p => (p.2 : ℝ)) fun x => if x ∈ star T (T.ends e true) then 1 else 0

theorem progress_tube (e : E) (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval) :
    progress T e (T.tube e p) = p.2 :=
  (isEmbedding_tube T e).injective.extend_apply _ _ p

/-- A function is continuous on a set covered by two closed sets if it is continuous on the
intersections. -/
theorem continuousOn_of_subset_union {Y : Type*} [TopologicalSpace Y] {f : X → Y} {U A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hU : U ⊆ A ∪ B) (hfA : ContinuousOn f (U ∩ A))
    (hfB : ContinuousOn f (U ∩ B)) : ContinuousOn f U := by
  have key {C : Set X} (hC : IsClosed C) (hf : ContinuousOn f (U ∩ C)) {x : X} (hx : x ∈ U) :
      ContinuousWithinAt f (U ∩ C) x := by
    by_cases h : x ∈ C
    · exact hf x ⟨hx, h⟩
    · exact continuousWithinAt_of_notMem_closure fun h' =>
        h (hC.closure_subset_iff.2 inter_subset_right h')
  intro x hx
  exact ((key hA hfA hx).union (key hB hfB hx)).mono fun y hy =>
    (hU hy).imp (fun h => ⟨hy, h⟩) fun h => ⟨hy, h⟩

variable {T} {e : E}

/-- On the star of the first end, outside of the other one, the coordinate is zero. -/
theorem progress_eq_zero {x : X} (hx : x ∈ star T (T.ends e false))
    (h : x ∉ star T (T.ends e true)) : progress T e x = 0 := by
  by_cases ht : ∃ p, T.tube e p = x
  · obtain ⟨p, rfl⟩ := ht
    have hp := (tube_mem_region T).1 ((mem_star_iff T).1 hx).1
    have h0 : p.2 = 0 := by_contra fun h0 => h (tube_mem_star T (b := true) hp h0)
    rw [progress_tube, h0]
    rfl
  · exact (extend_apply' _ _ _ ht).trans (if_neg h)

/-- On the star of the second end, outside of the other one, the coordinate is one. -/
theorem progress_eq_one {x : X} (hx : x ∈ star T (T.ends e true))
    (h : x ∉ star T (T.ends e false)) : progress T e x = 1 := by
  by_cases ht : ∃ p, T.tube e p = x
  · obtain ⟨p, rfl⟩ := ht
    have hp := (tube_mem_region T).1 ((mem_star_iff T).1 hx).1
    have h1 : p.2 = 1 := by_contra fun h1 => h (tube_mem_star T (b := false) hp h1)
    rw [progress_tube, h1]
    rfl
  · exact (extend_apply' _ _ _ ht).trans (if_pos hx)

variable (hne : T.ends e false ≠ T.ends e true)
  (hinj : ∀ f, ({T.ends e false, T.ends e true} : Set V) = {T.ends f false, T.ends f true} → e = f)

include hne hinj

/-- If no other edge has the same ends, the stars of the ends of an edge meet in the inside of its
tube. -/
theorem star_inter_star [T2Space X] :
    star T (T.ends e false) ∩ star T (T.ends e true) = (tubeChart T e).target := by
  ext x
  rw [mem_star_inter_iff T hne, tubeChart_target]
  refine ⟨fun ⟨f, hf, h⟩ => ?_, fun h => ⟨e, rfl, h⟩⟩
  obtain rfl := hinj f hf.symm
  exact h

theorem continuousOn_progress [T2Space X] :
    ContinuousOn (progress T e) (star T (T.ends e false) ∪ star T (T.ends e true)) := by
  have h0 := isOpen_star T (T.ends e false)
  have h1 := isOpen_star T (T.ends e true)
  refine continuousOn_of_subset_union (h0.inter h1).isClosed_compl (isClosed_range_tube T e)
    (fun x hx => ?_) (continuousOn_of_subset_union h0.isClosed_compl h1.isClosed_compl
      (fun x hx => ?_) ?_ ?_) ?_
  · refine or_iff_not_imp_left.2 fun h => ?_
    have h := not_not.1 h
    rw [star_inter_star hne hinj, tubeChart_target] at h
    obtain ⟨p, h, -⟩ := h
    exact ⟨p, h⟩
  · exact not_and_or.1 hx.2
  · exact (continuousOn_const (c := (1 : ℝ))).congr fun x hx =>
      progress_eq_one (hx.1.1.resolve_left hx.2) hx.2
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun x hx =>
      progress_eq_zero (hx.1.1.resolve_right hx.2) hx.2
  · exact (continuousOn_range (isEmbedding_tube T e) ((continuous_subtype_val.comp
      continuous_snd).congr fun p => (progress_tube T e p).symm)).mono inter_subset_right

end Progress

section Simple

variable {X : Type*} [TopologicalSpace X] [T2Space X] {p q : ℕ}
  (T : Published2.GraphThickening 2 (Fin p) (Fin q) X)
  (hne : ∀ e, T.ends e false ≠ T.ends e true)
  (hinj : ∀ e f, ({T.ends e false, T.ends e true} : Set (Fin p)) = {T.ends f false, T.ends f true} →
    e = f)

/-- **An official thickened graph as one of the proofs.** The graph has numbered vertices and edges,
no loops and no multiple edges; the space is Hausdorff and the thickening has dimension three. -/
def ofSimple : Canon.GraphThickening X where
  height := ⟨height T, continuous_height T⟩
  height_mem := height_mem_Icc T
  nodeCount := p
  edgeCount := q
  src e := T.ends e false
  tgt e := T.ends e true
  src_ne_tgt := hne
  ends_injective := hinj
  star := star T
  isOpen_star := isOpen_star T
  iUnion_star := (iUnion_star T).trans (Set.ext fun _ => (height_lt_one_iff T).symm)
  isPathConnected_level := isPathConnected_level T
  tube := tubeChart T
  source_tube := tubeChart_source T
  height_tube e z hz := by
    rw [tubeChart_source] at hz
    exact (congrArg (height T) (tubeChart_apply T e ⟨z, hz⟩)).trans (height_tube T e _)
  star_inter v w hvw x := by
    simp only [tubeChart_target]
    exact mem_star_inter_iff T hvw
  disjoint_tube e f hef := by
    refine Set.disjoint_left.2 fun x he hf => ?_
    rw [tubeChart_target] at he hf
    obtain ⟨r, rfl, -⟩ := he
    obtain ⟨r', h, -⟩ := hf
    exact hef (tube_inj h).1.symm
  progress := progress T
  continuousOn_progress e := continuousOn_progress (hne e) (hinj e)
  progress_tube e z hz := by
    rw [tubeChart_source] at hz
    exact (congrArg (progress T e) (tubeChart_apply T e ⟨z, hz⟩)).trans (progress_tube T e _)
  progress_src e x hx := by
    rw [← star_inter_star (hne e) (hinj e)] at hx
    exact progress_eq_zero hx.1 fun h => hx.2 ⟨hx.1, h⟩
  progress_tgt e x hx := by
    rw [← star_inter_star (hne e) (hinj e)] at hx
    exact progress_eq_one hx.1 fun h => hx.2 ⟨h, hx.1⟩

/-- The height of the thickened graph of the proofs is zero exactly on the official graph. -/
theorem height_ofSimple_eq_zero_iff {x : X} :
    (ofSimple T hne hinj).height x = 0 ↔ x ∈ T.core :=
  height_eq_zero_iff T

/-- The slice of a tube halfway along its edge is the official cocore without its boundary
circle. -/
theorem midSlice_ofSimple (e : Fin q) :
    (ofSimple T hne hinj).midSlice e = T.cocore e ∩ region T := by
  ext x
  constructor
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    have h : z.2 = 1 / 2 := h
    have hz' : z ∈ openTube 2 := ⟨hz, by norm_num [h], by norm_num [h]⟩
    rw [show (ofSimple T hne hinj).tube e z = _ from tubeChart_apply T e ⟨z, hz'⟩]
    exact ⟨⟨_, h, rfl⟩, (tube_mem_region T).2 (mem_ball_zero_iff.1 hz)⟩
  · rintro ⟨⟨r, h, rfl⟩, hr⟩
    have h : (r.2 : ℝ) = 1 / 2 := h
    have hr := mem_ball_zero_iff.2 ((tube_mem_region T).1 hr)
    exact ⟨(r.1.1, r.2), ⟨hr, h⟩,
      tubeChart_apply T e ⟨(r.1.1, r.2), hr, by norm_num [h], by norm_num [h]⟩⟩

end Simple

/-- The thickened graphs of the proofs are more general: the whole space can be the star of a single
node, while an official thickened graph lies in a compact set. -/
theorem exists_forall_ne_ofSimple : ∃ S : Canon.GraphThickening (EuclideanSpace ℝ (Fin 3)),
    ∀ (p q : ℕ) (T : Published2.GraphThickening 2 (Fin p) (Fin q) (EuclideanSpace ℝ (Fin 3)))
      hne hinj, S ≠ ofSimple T hne hinj := by
  refine ⟨⟨.const _ (1 / 2), fun _ => by norm_num, 1, 0, Fin.elim0, Fin.elim0, fun i => i.elim0,
    fun i => i.elim0, fun _ => univ, fun _ => isOpen_univ, ?_, fun _ => ?_, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun v w h => absurd (Subsingleton.elim v w) h,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun p q T hne hinj h => ?_⟩
  · rw [iUnion_const]
    exact (eq_univ_of_forall fun x => by norm_num [mem_preimage]).symm
  · convert (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))).isPathConnected univ_nonempty
    exact eq_univ_of_forall fun x => ⟨trivial, rfl⟩
  · have hT (x) : x ∈ region T := by
      rw [← height_lt_one_iff T]
      have h1 : height T x = 1 / 2 := (congrArg (fun S => S.height x) h).symm
      norm_num [h1]
    refine noncompact_univ (EuclideanSpace ℝ (Fin 3)) ?_
    rw [← eq_univ_of_forall fun x => region_subset_body T (hT x)]
    exact (isCompact_iUnion fun v => isCompact_range (isEmbedding_ball T v).continuous).union
      (isCompact_iUnion fun e => isCompact_range (isEmbedding_tube T e).continuous)

end Published2.Links.GraphThickening
