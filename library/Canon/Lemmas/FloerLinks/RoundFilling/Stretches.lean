/-
The stretches of a diagram in a neighbourhood of the disc of a move.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Lemmas.FoamCategories.Lasagna.Insertion
import Mathlib.Analysis.Convex.Topology

/-!
# Stretches of segments near the disc of a move

In a closed set `P` of the plane the segments of a diagram keep clear of each other except in the
disc `U` of a move, and each crosses the frontier of `P` transversally.  The frontiers of a convex
neighbourhood `V` of `U` and of `P` cut them into finitely many stretches, each inside `V` or off
it; the latter are disjoint arcs that run from `V` or the frontier of `P` to the frontier of `P`.

## Main definitions

* `FloerLinks.RoundFilling.IsPlace`: the conditions on `U`, `V` and `P`.
* `FloerLinks.RoundFilling.Stretch`: the stretches.

## Main results

* `FloerLinks.RoundFilling.IsPlace.exists_stretch`: they cover the diagram in `P`.
* `FloerLinks.RoundFilling.IsPlace.exists_next`, `exists_prev`: they follow each other.
* `FloerLinks.RoundFilling.IsPlace.exists_stubs`: two of them leave `V` at least.
-/

open Set GlFoam FoamCat
open AffineMap (lineMap)

noncomputable section

namespace FloerLinks.RoundFilling

variable {D : DrawnDiagram} {U V P : Set (ℝ × ℝ)}

/-- The point of a segment at a parameter. -/
abbrev along (D : DrawnDiagram) (e : Fin D.numEdges) (s : ℝ) : ℝ × ℝ :=
  lineMap (D.tail e) (D.head e) s

/-- In the closed set `P` around the convex neighbourhood `V` of the disc `U` there are only
pieces of segments that meet `U`, with neither crossing nor vertex off `U`, and they cross the
frontier of `P` transversally. -/
structure IsPlace (D : DrawnDiagram) (U V P : Set (ℝ × ℝ)) : Prop where
  strictConvex : StrictConvex ℝ U
  subset : U ⊆ interior V
  convex : Convex ℝ V
  isClosed : IsClosed V
  inside : V ⊆ interior P
  isClosed' : IsClosed P
  side : ∀ e, InDisc D U e ∨ segment ℝ (D.tail e) (D.head e) ∩ interior U = ∅
  vertex : ∀ e, D.tail e ∈ P → D.tail e ∈ U
  crossing : ∀ x p, Placement.IsCrossPoint D x p → p ∈ P → p ∈ U
  meets : ∀ e, ∀ q ∈ segment ℝ (D.tail e) (D.head e), q ∈ P →
    (segment ℝ (D.tail e) (D.head e) ∩ U).Nonempty
  rim : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, along D e s ∈ frontier P → ∃ δ : ℝ, 0 < δ ∧
    ((∀ u ∈ Ioo (s - δ) s, along D e u ∈ interior P) ∧ (∀ u ∈ Ioo s (s + δ), along D e u ∉ P) ∨
      (∀ u ∈ Ioo (s - δ) s, along D e u ∉ P) ∧ ∀ u ∈ Ioo s (s + δ), along D e u ∈ interior P)
  rim_finite : ∀ e, {s ∈ Icc (0 : ℝ) 1 | along D e s ∈ frontier P}.Finite

/-- Where a segment is cut: its ends and its points on the two frontiers. -/
def cuts (D : DrawnDiagram) (V P : Set (ℝ × ℝ)) (e : Fin D.numEdges) : Set ℝ :=
  {s ∈ Icc (0 : ℝ) 1 | s = 0 ∨ s = 1 ∨ along D e s ∈ frontier V ∨ along D e s ∈ frontier P}

/-- A stretch of a segment in `P` between two neighbouring cuts. -/
@[ext] structure Stretch (D : DrawnDiagram) (V P : Set (ℝ × ℝ)) where
  /-- The segment. -/
  edge : Fin D.numEdges
  /-- Where the stretch starts. -/
  lo : ℝ
  /-- Where it ends. -/
  hi : ℝ
  lo_mem : lo ∈ cuts D V P edge
  hi_mem : hi ∈ cuts D V P edge
  lt : lo < hi
  clear : ∀ s ∈ Ioo lo hi, s ∉ cuts D V P edge
  mid_mem : along D edge ((lo + hi) / 2) ∈ P

namespace Stretch

variable (t : Stretch D V P)

/-- The first point of a stretch. -/
abbrev start : ℝ × ℝ := along D t.edge t.lo

/-- The last point of a stretch. -/
abbrev finish : ℝ × ℝ := along D t.edge t.hi

/-- The stretch is off `V` but for its ends. -/
def IsOuter : Prop :=
  ∀ s ∈ Ioo t.lo t.hi, along D t.edge s ∉ V

/-- The parameters of a stretch lie in the unit interval. -/
theorem Icc_subset : Icc t.lo t.hi ⊆ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc t.lo_mem.1.1 t.hi_mem.1.2

/-- The middle of a stretch is inside it. -/
theorem mid_mem_Ioo : (t.lo + t.hi) / 2 ∈ Ioo t.lo t.hi := by
  constructor <;> linarith [t.lt]

end Stretch

/-- The point depends continuously on the parameter. -/
theorem continuous_along (e : Fin D.numEdges) : Continuous (along D e) :=
  AffineMap.lineMap_continuous

/-- A segment does not return. -/
theorem along_injective (e : Fin D.numEdges) : Function.Injective (along D e) :=
  AffineMap.lineMap_injective ℝ (D.tail_ne_head e)

/-- The points of a segment. -/
theorem along_mem_segment (e : Fin D.numEdges) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    along D e s ∈ segment ℝ (D.tail e) (D.head e) :=
  segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸ mem_image_of_mem _ hs

/-- A point between two others on a segment is on the open segment between them. -/
theorem along_mem_openSegment (e : Fin D.numEdges) {a b s : ℝ} (hs : s ∈ Ioo a b) :
    along D e s ∈ openSegment ℝ (along D e a) (along D e b) := by
  rw [← image_openSegment, openSegment_eq_Ioo (hs.1.trans hs.2)]
  exact mem_image_of_mem _ hs

/-- A connected set of parameters whose points avoid a frontier is inside or off. -/
theorem forall_interior_or_notMem (e : Fin D.numEdges) {I : Set ℝ} (hI : IsPreconnected I)
    {S : Set (ℝ × ℝ)} (hS : ∀ s ∈ I, along D e s ∉ frontier S) :
    (∀ s ∈ I, along D e s ∈ interior S) ∨ ∀ s ∈ I, along D e s ∉ S := by
  have h := (hI.image _ (continuous_along e).continuousOn).subset_or_subset isOpen_interior
    isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left (interior_subset.trans subset_closure))
    (forall_mem_image.2 fun s hs => by
      by_cases h : along D e s ∈ interior S
      · exact .inl h
      · exact .inr fun h' => hS s hs ⟨h', h⟩)
  exact h.imp (fun h s hs => h (mem_image_of_mem _ hs))
    fun h s hs hm => h (mem_image_of_mem _ hs) (subset_closure hm)

namespace IsPlace

variable (h : IsPlace D U V P)
include h

/-- The disc is in `P`. -/
theorem subset_interior : U ⊆ interior P :=
  h.subset.trans (interior_subset.trans h.inside)

/-- An end of a segment in `P` is in the disc. -/
theorem head_mem {e : Fin D.numEdges} (he : D.head e ∈ P) : D.head e ∈ U := by
  obtain ⟨q, hq⟩ := (D.existsUnique_next e).exists
  exact hq ▸ h.vertex q (hq.symm ▸ he)

/-- A point inside a segment and on another is in the disc, if in `P`. -/
theorem mem_of_mem_segment {e e' : Fin D.numEdges} (hne : e ≠ e') {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hP : along D e s ∈ P)
    (h' : along D e s ∈ segment ℝ (D.tail e') (D.head e')) : along D e s ∈ U := by
  have hmem := along_mem_segment e (Ioo_subset_Icc_self hs)
  by_cases hc : ∃ x, D.overEdge x = e ∧ D.underEdge x = e' ∨ D.overEdge x = e' ∧ D.underEdge x = e
  · obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hc
    exacts [h.crossing x _ ⟨hmem, h'⟩ hP, h.crossing x _ ⟨h', hmem⟩ hP]
  push Not at hc
  rcases (D.meet e e' hne (fun x => ⟨fun k => (hc x).1 k.1 k.2, fun k => (hc x).2 k.1 k.2⟩)
    ⟨hmem, h'⟩).1 with h'' | h''
  · exact absurd (along_injective e (h''.trans (by simp [along]) : _ = along D e 0)) hs.1.ne'
  · exact absurd (along_injective e (h''.trans (by simp [along]) : _ = along D e 1)) hs.2.ne

/-- Between a point in the interior of `V` and one in it all points are in the interior. -/
theorem mem_interior_between (e : Fin D.numEdges) {a b s : ℝ}
    (ha : along D e a ∈ interior V) (hb : along D e b ∈ V) (hs : s ∈ uIoo a b) :
    along D e s ∈ interior V := by
  refine h.convex.openSegment_interior_self_subset_interior ha hb ?_
  rcases le_total a b with hab | hab
  · exact along_mem_openSegment e (uIoo_of_le hab ▸ hs)
  · rw [openSegment_symm]
    exact along_mem_openSegment e (uIoo_of_ge hab ▸ hs)

/-- A segment meets the frontier of `V` at most twice. -/
theorem cuts_finite (e : Fin D.numEdges) : (cuts D V P e).Finite := by
  refine (((Set.finite_singleton (0 : ℝ)).union (Set.finite_singleton 1)).union
    ((h.rim_finite e).union (?_ : {s ∈ Icc (0 : ℝ) 1 | along D e s ∈ frontier V}.Finite))).subset
    fun s hs => ?_
  · rcases {s ∈ Icc (0 : ℝ) 1 | along D e s ∈ frontier V}.eq_empty_or_nonempty with h0 | ⟨z, hz⟩
    · exact h0 ▸ Set.finite_empty
    obtain ⟨_, hw, hwU⟩ := h.meets e _ (along_mem_segment e hz.1)
      (interior_subset (h.inside (h.isClosed.frontier_subset hz.2)))
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨w, -, rfl⟩ := hw
    have key : ∀ x y, along D e x ∈ frontier V → along D e y ∈ frontier V →
        y ∉ uIoo w x := fun x y hx hy hmem => hy.2
      (h.mem_interior_between e (h.subset hwU) (h.isClosed.frontier_subset hx) hmem)
    refine ((Set.Subsingleton.finite (s := {s ∈ Icc (0 : ℝ) 1 |
        along D e s ∈ frontier V} ∩ Iio w) ?_).union (Set.Subsingleton.finite
      (s := {s ∈ Icc (0 : ℝ) 1 | along D e s ∈ frontier V} ∩ Ici w) ?_)).subset fun s hs =>
        (lt_or_ge s w).imp (fun k => ⟨hs, k⟩) fun k => ⟨hs, k⟩
    · intro x hx y hy
      rcases lt_trichotomy x y with hlt | heq | hlt
      · exact absurd (mem_uIoo_of_gt hlt hy.2) (key x y hx.1.2 hy.1.2)
      · exact heq
      · exact absurd (mem_uIoo_of_gt hlt hx.2) (key y x hy.1.2 hx.1.2)
    · intro x hx y hy
      have hne : ∀ x, along D e x ∈ frontier V → w ≠ x := fun x hx he =>
        hx.2 (he ▸ h.subset hwU)
      rcases lt_trichotomy x y with hlt | heq | hlt
      · exact absurd (mem_uIoo_of_lt ((mem_Ici.1 hx.2).lt_of_ne (hne x hx.1.2)) hlt)
          (key y x hy.1.2 hx.1.2)
      · exact heq
      · exact absurd (mem_uIoo_of_lt ((mem_Ici.1 hy.2).lt_of_ne (hne y hy.1.2)) hlt)
          (key x y hx.1.2 hy.1.2)
  · rcases hs.2 with k | k | k | k
    exacts [.inl (.inl k), .inl (.inr k), .inr (.inr ⟨hs.1, k⟩), .inr (.inl ⟨hs.1, k⟩)]

omit h in
/-- A stretch is in the interior of `P` but for its ends. -/
theorem mem_interior (t : Stretch D V P) {s : ℝ} (hs : s ∈ Ioo t.lo t.hi) :
    along D t.edge s ∈ interior P :=
  ((forall_interior_or_notMem t.edge isPreconnected_Ioo fun u hu hm => t.clear u hu
    ⟨t.Icc_subset (Ioo_subset_Icc_self hu), .inr (.inr (.inr hm))⟩).resolve_right
      fun k => k _ t.mid_mem_Ioo t.mid_mem) s hs

/-- A stretch lies in `P`. -/
theorem mem (t : Stretch D V P) {s : ℝ} (hs : s ∈ Icc t.lo t.hi) : along D t.edge s ∈ P := by
  rw [← closure_Ioo t.lt.ne] at hs
  exact closure_minimal (fun u hu => show along D t.edge u ∈ P from
      interior_subset (mem_interior t hu))
    (h.isClosed'.preimage (continuous_along t.edge)) hs

omit h in
/-- A stretch that is not off `V` is inside it. -/
theorem mem_interior_of_not_isOuter {t : Stretch D V P} (ht : ¬t.IsOuter) {s : ℝ}
    (hs : s ∈ Ioo t.lo t.hi) : along D t.edge s ∈ interior V :=
  ((forall_interior_or_notMem t.edge isPreconnected_Ioo fun u hu hm => t.clear u hu
    ⟨t.Icc_subset (Ioo_subset_Icc_self hu), .inr (.inr (.inl hm))⟩).resolve_right ht) s hs

/-- Such a stretch lies in `V`. -/
theorem mem_of_not_isOuter {t : Stretch D V P} (ht : ¬t.IsOuter) {s : ℝ}
    (hs : s ∈ Icc t.lo t.hi) : along D t.edge s ∈ V := by
  rw [← closure_Ioo t.lt.ne] at hs
  exact closure_minimal (fun u hu => show along D t.edge u ∈ V from
      interior_subset (mem_interior_of_not_isOuter ht hu))
    (h.isClosed.preimage (continuous_along t.edge)) hs

omit h in
/-- Two stretches of one segment with an inner point in common are one. -/
theorem eq_of_mem {t t' : Stretch D V P} (he : t.edge = t'.edge) {s : ℝ}
    (hs : s ∈ Ioo t.lo t.hi) (hs' : s ∈ Ioo t'.lo t'.hi) : t = t' := by
  have h1 := fun k => t.clear t'.lo k (he ▸ t'.lo_mem)
  have h2 := fun k => t.clear t'.hi k (he ▸ t'.hi_mem)
  have h3 := fun k => t'.clear t.lo k (he.symm ▸ t.lo_mem)
  have h4 := fun k => t'.clear t.hi k (he.symm ▸ t.hi_mem)
  refine Stretch.ext he ?_ ?_
  · rcases lt_trichotomy t.lo t'.lo with k | k | k
    exacts [(h1 ⟨k, hs'.1.trans hs.2⟩).elim, k, (h3 ⟨k, hs.1.trans hs'.2⟩).elim]
  · rcases lt_trichotomy t.hi t'.hi with k | k | k
    exacts [(h4 ⟨hs'.1.trans hs.2, k⟩).elim, k, (h2 ⟨hs.1.trans hs'.2, k⟩).elim]

/-- An interval of a segment whose points are in the interior of `P` lies in one stretch on each
side of each of its parameters. -/
theorem exists_stretch_Ioo {e : Fin D.numEdges} {a b : ℝ} (hab : a < b)
    (hI : Icc a b ⊆ Icc 0 1) (hin : ∀ u ∈ Ioo a b, along D e u ∈ interior P) :
    (∃ t : Stretch D V P, t.edge = e ∧ t.lo ≤ a ∧ a < t.hi) ∧
      ∃ t : Stretch D V P, t.edge = e ∧ t.lo < b ∧ b ≤ t.hi := by
  have ha := hI (left_mem_Icc.2 hab.le)
  have hb := hI (right_mem_Icc.2 hab.le)
  have h0 : (0 : ℝ) ∈ cuts D V P e := ⟨⟨le_rfl, zero_le_one⟩, .inl rfl⟩
  have h1 : (1 : ℝ) ∈ cuts D V P e := ⟨⟨zero_le_one, le_rfl⟩, .inr (.inl rfl)⟩
  have build : ∀ lo hi, lo ∈ cuts D V P e → hi ∈ cuts D V P e → lo < hi →
      (∀ s ∈ Ioo lo hi, s ∉ cuts D V P e) → (∃ u ∈ Ioo a b, u ∈ Ioo lo hi) →
      ∃ t : Stretch D V P, t.edge = e ∧ t.lo = lo ∧ t.hi = hi := by
    rintro lo hi hlo hhi hlt hclear ⟨u, hu, hu'⟩
    refine ⟨⟨e, lo, hi, hlo, hhi, hlt, hclear, interior_subset ?_⟩, rfl, rfl, rfl⟩
    exact ((forall_interior_or_notMem e isPreconnected_Ioo fun v hv hm => hclear v hv
      ⟨Icc_subset_Icc hlo.1.1 hhi.1.2 (Ioo_subset_Icc_self hv),
        .inr (.inr (.inr hm))⟩).resolve_right fun k => k u hu' (interior_subset (hin u hu)))
      _ ⟨by linarith, by linarith⟩
  constructor
  · obtain ⟨hi, ⟨hhi, hahi⟩, hmin⟩ := ((h.cuts_finite e).inter_of_left (Ioi a)).exists_minimalFor
      id _ ⟨1, h1, hab.trans_le hb.2⟩
    obtain ⟨lo, ⟨hlo, hloa⟩, hmax⟩ := ((h.cuts_finite e).inter_of_left (Iic a)).exists_maximalFor
      id _ ⟨0, h0, ha.1⟩
    obtain ⟨t, rfl, rfl, rfl⟩ := build lo hi hlo hhi (lt_of_le_of_lt hloa hahi)
      (fun s hs hsc => by
        rcases lt_or_ge a s with k | k
        · exact hs.2.not_ge (hmin ⟨hsc, k⟩ hs.2.le)
        · exact hs.1.not_ge (hmax ⟨hsc, k⟩ hs.1.le)) <| by
      obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hab hahi)
      exact ⟨u, ⟨hu, hu'.trans_le (min_le_left _ _)⟩,
        lt_of_le_of_lt hloa hu, hu'.trans_le (min_le_right _ _)⟩
    exact ⟨t, rfl, hloa, hahi⟩
  · obtain ⟨hi, ⟨hhi, hbhi⟩, hmin⟩ := ((h.cuts_finite e).inter_of_left (Ici b)).exists_minimalFor
      id _ ⟨1, h1, hb.2⟩
    obtain ⟨lo, ⟨hlo, hlob⟩, hmax⟩ := ((h.cuts_finite e).inter_of_left (Iio b)).exists_maximalFor
      id _ ⟨0, h0, ha.1.trans_lt hab⟩
    obtain ⟨t, rfl, rfl, rfl⟩ := build lo hi hlo hhi (lt_of_lt_of_le hlob hbhi)
      (fun s hs hsc => by
        rcases lt_or_ge s b with k | k
        · exact hs.1.not_ge (hmax ⟨hsc, k⟩ hs.1.le)
        · exact hs.2.not_ge (hmin ⟨hsc, k⟩ hs.2.le)) <| by
      obtain ⟨u, hu, hu'⟩ := exists_between (max_lt hab hlob)
      exact ⟨u, ⟨(le_max_left _ _).trans_lt hu, hu'⟩,
        (le_max_right _ _).trans_lt hu, hu'.trans_le hbhi⟩
    exact ⟨t, rfl, hlob, hbhi⟩

omit h in
/-- Next to a parameter of an inner point the points are inner. -/
theorem exists_ball {e : Fin D.numEdges} {s : ℝ} (hs : along D e s ∈ interior P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Ioo (s - δ) (s + δ), along D e u ∈ interior P := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage (continuous_along e)) s hs
  exact ⟨δ, hδ, fun u hu => hsub (Real.ball_eq_Ioo s δ ▸ hu)⟩

/-- The ends of a segment are off the frontier of `P`. -/
theorem ne_zero_one_of_frontier {e : Fin D.numEdges} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hm : along D e s ∈ frontier P) : s ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨hs.1.lt_of_ne fun k => ?_, hs.2.lt_of_ne fun k => ?_⟩ <;> subst k
  · exact hm.2 (by simpa [along] using h.subset_interior (h.vertex e
      (by simpa [along] using h.isClosed'.frontier_subset hm)))
  · exact hm.2 (by simpa [along] using h.subset_interior (h.head_mem
      (by simpa [along] using h.isClosed'.frontier_subset hm)))

/-- **The stretches cover the diagram in `P`.** -/
theorem exists_stretch {e : Fin D.numEdges} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hP : along D e s ∈ P) : ∃ t : Stretch D V P, t.edge = e ∧ s ∈ Icc t.lo t.hi := by
  have key : ∀ δ > 0, (0 < s ∧ ∀ u ∈ Ioo (s - δ) s, along D e u ∈ interior P) ∨
      (s < 1 ∧ ∀ u ∈ Ioo s (s + δ), along D e u ∈ interior P) →
      ∃ t : Stretch D V P, t.edge = e ∧ s ∈ Icc t.lo t.hi := by
    rintro δ hδ (⟨h0, hu⟩ | ⟨h1, hu⟩)
    · obtain ⟨-, t, rfl, ht⟩ := h.exists_stretch_Ioo (e := e) (a := max 0 (s - δ)) (b := s)
        (max_lt h0 (by linarith)) (Icc_subset_Icc (le_max_left _ _) hs.2)
        fun u k => hu u ⟨(le_max_right _ _).trans_lt k.1, k.2⟩
      exact ⟨t, rfl, ht.1.le, ht.2⟩
    · obtain ⟨⟨t, rfl, ht⟩, -⟩ := h.exists_stretch_Ioo (e := e) (a := s) (b := min 1 (s + δ))
        (lt_min h1 (by linarith)) (Icc_subset_Icc hs.1 (min_le_left _ _))
        fun u k => hu u ⟨k.1, k.2.trans_le (min_le_right _ _)⟩
      exact ⟨t, rfl, ht.1, ht.2.le⟩
  by_cases hi : along D e s ∈ interior P
  · obtain ⟨δ, hδ, hu⟩ := exists_ball hi
    refine key δ hδ ?_
    rcases hs.2.eq_or_lt with k | k
    · exact .inl ⟨k ▸ one_pos, fun u hu' => hu u ⟨hu'.1, by linarith [hu'.2]⟩⟩
    · exact .inr ⟨k, fun u hu' => hu u ⟨by linarith [hu'.1], hu'.2⟩⟩
  · have hm : along D e s ∈ frontier P := ⟨subset_closure hP, hi⟩
    have hs' := h.ne_zero_one_of_frontier hs hm
    obtain ⟨δ, hδ, ⟨k, -⟩ | ⟨-, k⟩⟩ := h.rim e s hs' hm
    exacts [key δ hδ (.inl ⟨hs'.1, k⟩), key δ hδ (.inr ⟨hs'.2, k⟩)]

/-- **A stretch that ends in the interior of `P` is followed by one.** -/
theorem exists_next (t : Stretch D V P) (hf : t.finish ∈ interior P) :
    ∃ t' : Stretch D V P, (t'.edge = t.edge ∧ t'.lo = t.hi) ∨
      (t.hi = 1 ∧ t'.lo = 0 ∧ D.tail t'.edge = D.head t.edge) := by
  rcases t.hi_mem.1.2.eq_or_lt with h1 | h1
  · obtain ⟨q, hq⟩ := (D.existsUnique_next t.edge).exists
    obtain ⟨δ, hδ, hu⟩ := exists_ball (e := q) (s := 0) (by
      simpa [Stretch.finish, along, hq, h1] using hf)
    obtain ⟨⟨t', rfl, hlo, -⟩, -⟩ := h.exists_stretch_Ioo (e := q) (a := 0) (b := min 1 δ)
      (lt_min one_pos hδ) (Icc_subset_Icc le_rfl (min_le_left _ _)) fun u k =>
        hu u ⟨by linarith [k.1], by linarith [k.2.trans_le (min_le_right (1 : ℝ) δ)]⟩
    exact ⟨t', .inr ⟨h1, hlo.antisymm t'.lo_mem.1.1, hq⟩⟩
  · obtain ⟨δ, hδ, hu⟩ := exists_ball hf
    obtain ⟨⟨t', he, hlo, hhi⟩, -⟩ := h.exists_stretch_Ioo (e := t.edge) (a := t.hi)
      (b := min 1 (t.hi + δ)) (lt_min h1 (by linarith))
      (Icc_subset_Icc t.hi_mem.1.1 (min_le_left _ _)) fun u k =>
        hu u ⟨by linarith [k.1], k.2.trans_le (min_le_right _ _)⟩
    exact ⟨t', .inl ⟨he, hlo.eq_of_not_lt fun k => t'.clear _ ⟨k, hhi⟩ (he.symm ▸ t.hi_mem)⟩⟩

/-- **A stretch that starts in the interior of `P` follows one.** -/
theorem exists_prev (t : Stretch D V P) (hf : t.start ∈ interior P) :
    ∃ t' : Stretch D V P, (t'.edge = t.edge ∧ t'.hi = t.lo) ∨
      (t.lo = 0 ∧ t'.hi = 1 ∧ D.head t'.edge = D.tail t.edge) := by
  rcases t.lo_mem.1.1.eq_or_lt with h0 | h0
  · obtain ⟨q, hq⟩ := (D.existsUnique_prev t.edge).exists
    obtain ⟨δ, hδ, hu⟩ := exists_ball (e := q) (s := 1) (by
      simpa [Stretch.start, along, hq, ← h0] using hf)
    obtain ⟨-, t', rfl, -, hhi⟩ := h.exists_stretch_Ioo (e := q) (a := max 0 (1 - δ)) (b := 1)
      (max_lt one_pos (by linarith)) (Icc_subset_Icc (le_max_left _ _) le_rfl) fun u k =>
        hu u ⟨(le_max_right _ _).trans_lt k.1, by linarith [k.2]⟩
    exact ⟨t', .inr ⟨h0.symm, t'.hi_mem.1.2.antisymm hhi, hq⟩⟩
  · obtain ⟨δ, hδ, hu⟩ := exists_ball hf
    obtain ⟨-, t', he, hlo, hhi⟩ := h.exists_stretch_Ioo (e := t.edge) (a := max 0 (t.lo - δ))
      (b := t.lo) (max_lt h0 (by linarith))
      (Icc_subset_Icc (le_max_left _ _) t.lo_mem.1.2) fun u k =>
        hu u ⟨(le_max_right _ _).trans_lt k.1, by linarith [k.2]⟩
    exact ⟨t', .inl ⟨he, Eq.symm <| hhi.eq_of_not_lt fun k =>
      t'.clear _ ⟨hlo, k⟩ (he.symm ▸ t.lo_mem)⟩⟩

/-- There are finitely many stretches. -/
theorem finite_stretch : Finite (Stretch D V P) := by
  have : ∀ e, Finite (cuts D V P e) := fun e => (h.cuts_finite e).to_subtype
  exact Finite.of_injective
    (fun t => (⟨t.edge, ⟨t.lo, t.lo_mem⟩, ⟨t.hi, t.hi_mem⟩⟩ :
      Σ e, cuts D V P e × cuts D V P e)) fun t t' e => by
    obtain ⟨e, lo, hi, _, _, _, _, _⟩ := t
    obtain ⟨e', lo', hi', _, _, _, _, _⟩ := t'
    simp only [Sigma.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    simp only [heq_eq_eq, Prod.mk.injEq, Subtype.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl

/-- A segment in the disc is one stretch. -/
theorem lo_hi_of_inDisc {t : Stretch D V P} (he : InDisc D U t.edge) :
    t.lo = 0 ∧ t.hi = 1 := by
  have hsub : ∀ s ∈ Icc (0 : ℝ) 1, along D t.edge s ∈ interior V := fun s hs =>
    h.subset (h.strictConvex.convex.segment_subset he.1 he.2 (along_mem_segment _ hs))
  have hc : ∀ s ∈ cuts D V P t.edge, s = 0 ∨ s = 1 := by
    rintro s ⟨hs, k | k | k | k⟩
    exacts [.inl k, .inr k, absurd (hsub s hs) k.2,
      absurd (h.inside (interior_subset (hsub s hs))) k.2]
  have := t.lt
  rcases hc _ t.lo_mem with h0 | h0 <;> rcases hc _ t.hi_mem with h1 | h1 <;>
    first | exact ⟨h0, h1⟩ | linarith

/-- A segment in the disc has its stretch. -/
theorem exists_of_inDisc {e : Fin D.numEdges} (he : InDisc D U e) :
    ∃! t : Stretch D V P, t.edge = e := by
  obtain ⟨t, rfl, -⟩ := h.exists_stretch (e := e) (s := 0) ⟨le_rfl, zero_le_one⟩
    (interior_subset (h.subset_interior (by simpa [along] using he.1)))
  refine ⟨t, rfl, fun t' ht' => ?_⟩
  obtain ⟨h0, h1⟩ := h.lo_hi_of_inDisc he
  obtain ⟨h0', h1'⟩ := h.lo_hi_of_inDisc (t := t') (ht'.symm ▸ he)
  exact Stretch.ext ht' (h0'.trans h0.symm) (h1'.trans h1.symm)

/-- A stretch outside the disc does not have both ends in it. -/
theorem not_mem_disc {t : Stretch D V P} (he : ¬InDisc D U t.edge) :
    ¬(t.start ∈ U ∧ t.finish ∈ U) := fun hm =>
  eq_empty_iff_forall_notMem.1 ((h.side t.edge).resolve_left he) _
    ⟨along_mem_segment _ (t.Icc_subset (Ioo_subset_Icc_self t.mid_mem_Ioo)),
      h.strictConvex.openSegment_subset hm.1 hm.2 ((along_injective t.edge).ne t.lt.ne)
        (along_mem_openSegment t.edge t.mid_mem_Ioo)⟩

/-- A stretch off `V` ends on the frontiers, strictly inside its segment. -/
theorem isOuter_end {t : Stretch D V P} (ht : t.IsOuter) {s : ℝ}
    (hs : s = t.lo ∨ s = t.hi) :
    s ∈ Ioo (0 : ℝ) 1 ∧ (along D t.edge s ∈ frontier V ∨ along D t.edge s ∈ frontier P) := by
  have hmem : s ∈ Icc t.lo t.hi := by
    rcases hs with rfl | rfl
    exacts [left_mem_Icc.2 t.lt.le, right_mem_Icc.2 t.lt.le]
  have hni : along D t.edge s ∉ interior V := fun k => by
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 (closure_Ioo t.lt.ne ▸ hmem :
      s ∈ closure (Ioo t.lo t.hi)) _ (isOpen_interior.preimage (continuous_along t.edge)) k
    exact ht u hu' (interior_subset hu)
  have hc : s ∈ cuts D V P t.edge := by
    rcases hs with rfl | rfl
    exacts [t.lo_mem, t.hi_mem]
  have hne0 : s ≠ 0 := fun k => hni (h.subset (by
    simpa [along, k] using h.vertex t.edge (by simpa [along, k] using h.mem t hmem)))
  have hne1 : s ≠ 1 := fun k => hni (h.subset (by
    simpa [along, k] using h.head_mem (e := t.edge) (by simpa [along, k] using h.mem t hmem)))
  rcases hc.2 with k | k | k
  exacts [absurd k hne0, absurd k hne1,
    ⟨⟨hc.1.1.lt_of_ne (Ne.symm hne0), hc.1.2.lt_of_ne hne1⟩, k⟩]

/-- A stretch off `V` does not return to it. -/
theorem not_both_frontier {t : Stretch D V P} (ht : t.IsOuter) :
    ¬(t.start ∈ frontier V ∧ t.finish ∈ frontier V) := fun k =>
  ht _ t.mid_mem_Ioo <| h.convex.openSegment_subset (h.isClosed.frontier_subset k.1)
    (h.isClosed.frontier_subset k.2) (along_mem_openSegment t.edge t.mid_mem_Ioo)

/-- **The stretches off `V` are disjoint.** -/
theorem eq_of_isOuter {t t' : Stretch D V P} (ht : t.IsOuter) (ht' : t'.IsOuter) {s s' : ℝ}
    (hs : s ∈ Icc t.lo t.hi) (hs' : s' ∈ Icc t'.lo t'.hi)
    (he : along D t.edge s = along D t'.edge s') : t = t' := by
  have hnU : ∀ {t : Stretch D V P}, t.IsOuter → ∀ {s}, s ∈ Icc t.lo t.hi →
      along D t.edge s ∉ interior V ∧ s ∈ Ioo (0 : ℝ) 1 := by
    intro t ht s hs
    rcases hs.1.eq_or_lt with k | k
    · obtain ⟨k1, k2 | k2⟩ := h.isOuter_end ht (.inl k.symm)
      exacts [⟨k2.2, k1⟩, ⟨fun k3 => k2.2 (h.inside (interior_subset k3)), k1⟩]
    rcases hs.2.eq_or_lt with k' | k'
    · obtain ⟨k1, k2 | k2⟩ := h.isOuter_end ht (.inr k')
      exacts [⟨k2.2, k1⟩, ⟨fun k3 => k2.2 (h.inside (interior_subset k3)), k1⟩]
    exact ⟨fun k3 => ht s ⟨k, k'⟩ (interior_subset k3),
      t.lo_mem.1.1.trans_lt k, k'.trans_le t.hi_mem.1.2⟩
  obtain ⟨hni, hs01⟩ := hnU ht hs
  by_cases hee : t.edge = t'.edge
  swap
  · exact absurd (h.subset (h.mem_of_mem_segment hee hs01 (h.mem t hs)
      (he ▸ along_mem_segment _ (t'.Icc_subset hs')))) hni
  obtain rfl : s = s' := along_injective t.edge (he.trans (by rw [hee]))
  by_contra hne
  -- the two stretches meet at a common end only
  wlog hle : t.hi ≤ t'.lo generalizing t t'
  · refine this (t := t') (t' := t) ht' ht hs' (hnU ht' hs').1 hee.symm hs
      (by rw [hee]) (Ne.symm hne) ?_
    by_contra hle'
    obtain ⟨u, hu, hu'⟩ := exists_between
      (max_lt (lt_min t.lt (not_le.1 hle')) (lt_min (not_le.1 hle) t'.lt))
    exact hne (eq_of_mem hee ⟨(le_max_left _ _).trans_lt hu, hu'.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans_lt hu, hu'.trans_le (min_le_right _ _)⟩)
  obtain rfl : s = t.hi := hs.2.antisymm (hle.trans hs'.1)
  obtain rfl' : t'.lo = t.hi := hs'.1.antisymm hle
  rcases (h.isOuter_end ht (.inr rfl)).2 with k | k
  · obtain ⟨_, hw, hwU⟩ := h.meets t.edge _
      (along_mem_segment _ (t.Icc_subset hs)) (h.mem t hs)
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨w, -, rfl⟩ := hw
    rcases lt_trichotomy w t.hi with hwz | hwz | hwz
    · obtain ⟨u, hu, hu'⟩ := exists_between (max_lt t.lt hwz)
      exact ht u ⟨(le_max_left _ _).trans_lt hu, hu'⟩ (interior_subset (h.mem_interior_between _
        (h.subset hwU) (h.isClosed.frontier_subset k)
        (mem_uIoo_of_lt ((le_max_right _ _).trans_lt hu) hu')))
    · exact k.2 (hwz ▸ h.subset hwU)
    · obtain ⟨u, hu, hu'⟩ := exists_between (lt_min (rfl'.symm ▸ t'.lt) hwz)
      refine ht' u ⟨rfl'.symm ▸ hu, hu'.trans_le (min_le_left _ _)⟩ ?_
      rw [← hee]
      exact interior_subset (h.mem_interior_between _
        (h.subset hwU) (h.isClosed.frontier_subset k)
        (mem_uIoo_of_gt hu (hu'.trans_le (min_le_right _ _))))
  · obtain ⟨δ, hδ, ⟨-, k'⟩ | ⟨k', -⟩⟩ := h.rim _ _ hs01 k
    · obtain ⟨u, hu, hu'⟩ := exists_between
        (lt_min (rfl'.symm ▸ t'.lt) (lt_add_of_pos_right t.hi hδ))
      exact k' u ⟨hu, hu'.trans_le (min_le_right _ _)⟩ (interior_subset (hee ▸
        mem_interior t' ⟨rfl'.symm ▸ hu, hu'.trans_le (min_le_left _ _)⟩))
    · obtain ⟨u, hu, hu'⟩ := exists_between (max_lt t.lt (sub_lt_self t.hi hδ))
      exact k' u ⟨(le_max_right _ _).trans_lt hu, hu'⟩
        (interior_subset (mem_interior t ⟨(le_max_left _ _).trans_lt hu, hu'⟩))

/-- A segment with one end outside `P` that meets the disc has a stretch leaving `V`. -/
theorem exists_stub {e : Fin D.numEdges} {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hwU : along D e w ∈ U) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hbP : along D e b ∉ P) :
    ∃ t : Stretch D V P, t.edge = e ∧ t.IsOuter ∧
      (t.start ∈ frontier V ∨ t.finish ∈ frontier V) := by
  obtain ⟨z, hz, hzV⟩ : ∃ z ∈ uIcc w b, along D e z ∈ frontier V := by
    by_contra hcon
    push Not at hcon
    rcases forall_interior_or_notMem e isPreconnected_uIcc hcon with k | k
    · exact hbP (interior_subset (h.inside (interior_subset (k b right_mem_uIcc))))
    · exact k w left_mem_uIcc (interior_subset (h.subset hwU))
  have hz01 : z ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hw hb hz
  have hzP : along D e z ∈ interior P := h.inside (h.isClosed.frontier_subset hzV)
  have hzw : w ≠ z := fun k => hzV.2 (k ▸ h.subset hwU)
  have hzb : z ≠ b := fun k => hbP (k ▸ interior_subset hzP)
  obtain ⟨δ, hδ, hball⟩ := exists_ball hzP
  rcases lt_or_gt_of_ne hzw with k | k
  · have hzb' : z < b := by
      rcases le_total w b with k' | k'
      · exact ((uIcc_of_le k' ▸ hz).2).lt_of_ne hzb
      · exact absurd (uIcc_of_ge k' ▸ hz).2 k.not_ge
    obtain ⟨⟨t, rfl, hlo, hhi⟩, -⟩ := h.exists_stretch_Ioo (e := e) (a := z)
      (b := min b (z + δ)) (lt_min hzb' (by linarith))
      (Icc_subset_Icc hz01.1 ((min_le_left _ _).trans hb.2))
      fun u hu => hball u ⟨by linarith [hu.1], hu.2.trans_le (min_le_right _ _)⟩
    have hlo' : t.lo = z := hlo.eq_of_not_lt fun k' => t.clear z ⟨k', hhi⟩
      ⟨hz01, .inr (.inr (.inl hzV))⟩
    refine ⟨t, rfl, by_contra fun hin => ?_, .inl (by rwa [Stretch.start, hlo'])⟩
    exact hzV.2 (h.mem_interior_between _ (h.subset hwU)
      (interior_subset (mem_interior_of_not_isOuter hin t.mid_mem_Ioo))
      (mem_uIoo_of_lt k (hlo'.symm.trans_lt t.mid_mem_Ioo.1)))
  · have hzb' : b < z := by
      rcases le_total w b with k' | k'
      · exact absurd (uIcc_of_le k' ▸ hz).1 k.not_ge
      · exact ((uIcc_of_ge k' ▸ hz).1).lt_of_ne hzb.symm
    obtain ⟨-, t, rfl, hlo, hhi⟩ := h.exists_stretch_Ioo (e := e) (a := max b (z - δ)) (b := z)
      (max_lt hzb' (by linarith))
      (Icc_subset_Icc (hb.1.trans (le_max_left _ _)) hz01.2)
      fun u hu => hball u ⟨(le_max_right _ _).trans_lt hu.1, by linarith [hu.2]⟩
    have hhi' : t.hi = z := (hhi.eq_of_not_lt fun k' => t.clear z ⟨hlo, k'⟩
      ⟨hz01, .inr (.inr (.inl hzV))⟩).symm
    refine ⟨t, rfl, by_contra fun hin => ?_, .inr (by rwa [Stretch.finish, hhi'])⟩
    exact hzV.2 (h.mem_interior_between _ (h.subset hwU)
      (interior_subset (mem_interior_of_not_isOuter hin t.mid_mem_Ioo))
      (mem_uIoo_of_gt (t.mid_mem_Ioo.2.trans_eq hhi') k))

/-- **Two stretches leave `V`** when an arc enters the disc. -/
theorem exists_stubs {e : Fin D.numEdges} (he : InDisc D U e)
    (hin : ∀ e', D.head e' = D.tail e → ¬InDisc D U e') :
    ∃ t t' : Stretch D V P, t ≠ t' ∧ (t.IsOuter ∧ (t.start ∈ frontier V ∨ t.finish ∈ frontier V)) ∧
      t'.IsOuter ∧ (t'.start ∈ frontier V ∨ t'.finish ∈ frontier V) := by
  classical
  obtain ⟨p, hp⟩ := (D.existsUnique_prev e).exists
  have hpin := hin p hp
  obtain ⟨t, rfl, ht⟩ := h.exists_stub (e := p) (w := 1) ⟨zero_le_one, le_rfl⟩
    (by simpa [along, hp] using he.1) (b := 0) ⟨le_rfl, zero_le_one⟩
    (fun k => hpin ⟨h.vertex p (by simpa [along] using k), hp ▸ he.1⟩)
  -- the arc leaves the disc somewhere
  obtain ⟨f, q, hf, hq, hqn⟩ : ∃ f q, InDisc D U f ∧ D.tail q = D.head f ∧ ¬InDisc D U q := by
    by_contra hcon
    push Not at hcon
    choose next hnext using fun f => (D.existsUnique_next f).exists
    have hinj : Function.Injective next := fun a b k =>
      D.head_injective ((hnext a).symm.trans (k ▸ hnext b))
    let g : {f // InDisc D U f} → {f // InDisc D U f} := fun f =>
      ⟨next f.1, hcon f.1 (next f.1) f.2 (hnext f.1)⟩
    obtain ⟨f, hf⟩ := (Finite.injective_iff_surjective (f := g)).1
      (fun a b k => Subtype.ext (hinj (congrArg Subtype.val k))) ⟨e, he⟩
    have hfe : next f.1 = e := congrArg Subtype.val hf
    exact hin f.1 ((hnext f.1).symm.trans (by rw [hfe])) f.2
  obtain ⟨t', rfl, ht'⟩ := h.exists_stub (e := q) (w := 0) ⟨le_rfl, zero_le_one⟩
    (by simpa [along, hq] using hf.2) (b := 1) ⟨zero_le_one, le_rfl⟩
    (fun k => hqn ⟨hq ▸ hf.2, h.head_mem (by simpa [along] using k)⟩)
  refine ⟨t, t', fun k => hpin ⟨?_, hp ▸ he.1⟩, ht, ht'⟩
  rw [k]
  exact hq ▸ hf.2

end IsPlace

end FloerLinks.RoundFilling

end
