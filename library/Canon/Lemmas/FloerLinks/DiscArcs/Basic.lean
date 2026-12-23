/-
The segments of a drawing along the arcs in which its link lies over a disc.
-/
import Canon.Lemmas.FloerLinks.MoveStep.ArcPair
import Canon.Lemmas.FloerLinks.MoveStep.MoveMaps
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.DoublePoints

/-!
# Drawn arcs in a disc

A link lies over a disc in finitely many arcs, the ends alone over the rim.  A diagram that fits a
strictly convex disc and is drawn on the link, the chart taking the disc onto that one, has the
segments of the disc along the arcs: each has one place, an arc and the parameter where it starts,
following segments have following places, and the first and last segments are at the ends.

## Main definitions

* `FloerLinks.DiscArcs.IsDiscArcs`: the arcs of a link over a disc.
* `FloerLinks.DiscArcs.StartsAt`: the place of a segment on the arcs.
* `FloerLinks.DiscArcs.IsDrawnArcs`: a drawing that fits the disc, and its arcs.

## Main results

* `FloerLinks.DiscArcs.IsDrawnArcs.inDisc_iff`: the segments in the disc are those with places.
* `FloerLinks.DiscArcs.IsDrawnArcs.precedes_iff`, `sameArc_iff`, `joins_iff`: the arcs of the
  diagram in the disc are those of the link.
* `FloerLinks.DiscArcs.IsDrawnArcs.isCleanRim`: segments outside reach the disc only at ends.
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Manifold ContDiff

open Diagram (SameParam)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem inArc_of_mem)
open FoamCat.DrawingCode (IsTracing)
open FloerLinks.MoveStep (OnArcs InArcs)

namespace FloerLinks.DiscArcs

variable {n a : ℕ}

/-- The link lies over the set in the closed arcs and over its interior in the open ones. -/
structure IsDiscArcs (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (V : Set (ℝ × ℝ)) (I : Fin a → Fin n) (lo hi : Fin a → ℝ) : Prop where
  lt : ∀ q, lo q < hi q
  short : ∀ q, hi q < lo q + 2 * Real.pi
  closed_iff : ∀ j θ, planeProj (L j θ) ∈ V ↔ OnArcs I lo hi j θ
  open_iff : ∀ j θ, planeProj (L j θ) ∈ interior V ↔ InArcs I lo hi j θ
  disjoint : ∀ q q' j θ, OnArc (I q) (lo q) (hi q) j θ → OnArc (I q') (lo q') (hi q') j θ → q = q'

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {V : Set (ℝ × ℝ)} {I : Fin a → Fin n} {lo hi : Fin a → ℝ}

/-- Equal points stay equal along the link. -/
theorem apply_add_eq {i j : Fin n} {s t : ℝ} (h : L i s = L j t) (d : ℝ) :
    L i (s + d) = L j (t + d) := by
  obtain ⟨rfl, k, hk⟩ := L.injective h
  rw [show s + d = t + d + k * (2 * Real.pi) by linarith]
  exact (L.periodic i).int_mul k _

/-- A point of one arc is at one parameter on it only, and on no other arc. -/
theorem IsDiscArcs.eq_of_apply_eq (hA : IsDiscArcs L V I lo hi) {q q' : Fin a} {v w : ℝ}
    (hv : v ∈ Icc (lo q) (hi q)) (hw : w ∈ Icc (lo q') (hi q'))
    (h : L (I q) v = L (I q') w) : q = q' ∧ v = w := by
  obtain ⟨hi', k, hk⟩ := L.injective h
  obtain rfl := hA.disjoint q q' (I q) v (onArc_of_mem hv)
    ⟨hi', -k, by rwa [show v + ((-k : ℤ) : ℝ) * (2 * Real.pi) = w by push_cast; linarith]⟩
  exact ⟨rfl, Diagram.PlaneDiagram.eq_of_sameParam_of_mem_Icc (hA.short q) hv hw
    (L.injective h)⟩

/-- A parameter in an open arc is over the interior. -/
theorem IsDiscArcs.mem_interior_of_mem (hA : IsDiscArcs L V I lo hi) {q : Fin a} {v : ℝ}
    (hv : v ∈ Ioo (lo q) (hi q)) : planeProj (L (I q) v) ∈ interior V :=
  (hA.open_iff _ _).2 ⟨q, inArc_of_mem hv⟩

/-- A parameter on an arc that is over the interior is inside the arc. -/
theorem IsDiscArcs.mem_Ioo_of_mem_interior (hA : IsDiscArcs L V I lo hi) {q : Fin a} {v : ℝ}
    (hv : v ∈ Icc (lo q) (hi q)) (hint : planeProj (L (I q) v) ∈ interior V) :
    v ∈ Ioo (lo q) (hi q) := by
  obtain ⟨q', hI, k, hk⟩ := (hA.open_iff _ _).1 hint
  obtain ⟨rfl, hv'⟩ := hA.eq_of_apply_eq hv (w := v + k * (2 * Real.pi)) (Ioo_subset_Icc_self hk)
    (by rw [← hI]; exact ((L.periodic (I q)).int_mul k v).symm)
  rwa [← hv'] at hk

variable {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {comp : Fin D.numEdges → Fin n}
  {u : Fin D.numEdges → ℝ → ℝ} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- The segment runs along the `q`-th arc from the parameter `x`. -/
def StartsAt (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (comp : Fin D.numEdges → Fin n) (u : Fin D.numEdges → ℝ → ℝ) (I : Fin a → Fin n)
    (lo hi : Fin a → ℝ) (q : Fin a) (x : ℝ) (e : Fin D.numEdges) : Prop :=
  lo q ≤ x ∧ x + (u e 1 - u e 0) ≤ hi q ∧ L (I q) x = L (comp e) (u e 0)

/-- A diagram drawn on the link fits a strictly convex disc that the chart takes onto a set over
which the link lies in the arcs. -/
structure IsDrawnArcs (D : DrawnDiagram)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (comp : Fin D.numEdges → Fin n) (u : Fin D.numEdges → ℝ → ℝ)
    (U : Set (ℝ × ℝ)) (m : ℕ) (I : Fin a → Fin n) (lo hi : Fin a → ℝ) : Prop where
  tracing : IsTracing D L h comp u
  fits : FitsDisc D U m
  convex : StrictConvex ℝ U
  arcs : IsDiscArcs L (h '' U) I lo hi

/-- A place gives the parameters along the segment. -/
theorem StartsAt.apply_eq {q : Fin a} {x : ℝ} {e : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) (r : ℝ) :
    L (comp e) r = L (I q) (x + (r - u e 0)) := by
  rw [apply_add_eq hx.2.2, add_sub_cancel]

/-- The parameters along a segment are on its arc. -/
theorem StartsAt.mem_Icc {q : Fin a} {x : ℝ} {e : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) {r : ℝ} (hr : r ∈ Icc (u e 0) (u e 1)) :
    x + (r - u e 0) ∈ Icc (lo q) (hi q) :=
  ⟨by linarith [hx.1, hr.1], by linarith [hx.2.1, hr.2]⟩

namespace IsDrawnArcs

variable (H : IsDrawnArcs D L h comp u U m I lo hi)
include H

/-- A segment is a stretch of positive length. -/
theorem length_pos (e : Fin D.numEdges) : u e 0 < u e 1 :=
  H.tracing.strictMonoOn e ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos

/-- The parameters of a segment are between those of its ends. -/
theorem param_mem (e : Fin D.numEdges) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    u e s ∈ Icc (u e 0) (u e 1) :=
  ⟨(H.tracing.strictMonoOn e).monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1,
    (H.tracing.strictMonoOn e).monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2⟩

/-- The parameters inside a segment are strictly between those of its ends. -/
theorem param_mem_Ioo (e : Fin D.numEdges) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    u e s ∈ Ioo (u e 0) (u e 1) :=
  ⟨H.tracing.strictMonoOn e ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hs) hs.1,
    H.tracing.strictMonoOn e (Ioo_subset_Icc_self hs) ⟨zero_le_one, le_rfl⟩ hs.2⟩

/-- The start of a segment is under the link. -/
theorem proj_tail (e : Fin D.numEdges) : planeProj (L (comp e) (u e 0)) = h (D.tail e) := by
  rw [H.tracing.proj e 0 ⟨le_rfl, zero_le_one⟩, AffineMap.lineMap_apply_zero]

/-- The end of a segment is under the link. -/
theorem proj_head (e : Fin D.numEdges) : planeProj (L (comp e) (u e 1)) = h (D.head e) := by
  rw [H.tracing.proj e 1 ⟨zero_le_one, le_rfl⟩, AffineMap.lineMap_apply_one]

/-- A segment with a point over the interior is in the disc. -/
theorem inDisc_of_param {e : Fin D.numEdges} {r : ℝ} (hr : r ∈ Icc (u e 0) (u e 1))
    (hint : planeProj (L (comp e) r) ∈ interior (h '' U)) : InDisc D U e := by
  obtain ⟨s, hs, rfl⟩ := H.tracing.exists_param e ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_le_one hr
  rw [H.tracing.proj e s hs, ← h.image_interior, h.injective.mem_set_image] at hint
  refine (H.fits.2.1 e).resolve_right fun hempty => eq_empty_iff_forall_notMem.1 hempty _ ⟨?_, hint⟩
  rw [segment_eq_image_lineMap]
  exact ⟨s, hs, rfl⟩

/-- The inner points of a segment in the disc are over the interior. -/
theorem mem_interior_of_inDisc {e : Fin D.numEdges} (he : InDisc D U e) {r : ℝ}
    (hr : r ∈ Ioo (u e 0) (u e 1)) : planeProj (L (comp e) r) ∈ interior (h '' U) := by
  obtain ⟨s, hs, rfl⟩ := H.tracing.exists_param e ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_le_one (Ioo_subset_Icc_self hr)
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.lt_of_ne fun e0 => hr.1.ne (by rw [← e0]),
    hs.2.lt_of_ne fun e1 => hr.2.ne (by rw [e1])⟩
  rw [H.tracing.proj e s hs, ← h.image_interior, h.injective.mem_set_image]
  refine H.convex.openSegment_subset he.1 he.2 (D.tail_ne_head e) ?_
  rw [openSegment_eq_image_lineMap]
  exact ⟨s, hs', rfl⟩

/-- A segment with a place is in the disc. -/
theorem inDisc_of_startsAt {q : Fin a} {x : ℝ} {e : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) : InDisc D U e := by
  have hl := H.length_pos e
  refine H.inDisc_of_param (r := (u e 0 + u e 1) / 2) ⟨by linarith, by linarith⟩ ?_
  rw [hx.apply_eq]
  exact H.arcs.mem_interior_of_mem ⟨by linarith [hx.1], by linarith [hx.2.1]⟩

/-- A segment in the disc has a place. -/
theorem exists_startsAt {e : Fin D.numEdges} (he : InDisc D U e) :
    ∃ q x, StartsAt L comp u I lo hi q x e := by
  have hl := H.length_pos e
  have harc : ∀ r ∈ Ioo (u e 0) (u e 1), InArcs I lo hi (comp e) r :=
    fun r hr => (H.arcs.open_iff _ _).1 (H.mem_interior_of_inDisc he hr)
  obtain ⟨q, hI, k, hk⟩ := harc ((u e 0 + u e 1) / 2) ⟨by linarith, by linarith⟩
  set c := (k : ℝ) * (2 * Real.pi)
  -- no inner parameter is at an end of the arc
  have hend : ∀ v ∈ Icc (lo q) (hi q), ¬ InArc (I q) (lo q) (hi q) (I q) v →
      v - c ∉ Ioo (u e 0) (u e 1) := fun v hv hnot hr => by
    obtain ⟨q', hq'⟩ := harc _ hr
    obtain rfl := H.arcs.disjoint q' q _ _ hq'.onArc
      ⟨hI, k, by rwa [show v - c + (k : ℝ) * (2 * Real.pi) = v by simp [c]]⟩
    obtain ⟨-, l, hl'⟩ := hq'
    refine hnot ⟨rfl, l - k, ?_⟩
    convert hl' using 1
    simp only [c]
    push_cast
    ring
  have hin : ∀ r ∈ Ioo (u e 0) (u e 1), r + c ∈ Ioo (lo q) (hi q) := fun r hr => by
    have hlt := H.arcs.lt q
    refine ⟨lt_of_not_ge fun hle => hend (lo q) ⟨le_rfl, hlt.le⟩
        (Diagram.PlaneDiagram.not_inArc_left (H.arcs.short q)) ⟨by linarith [hr.1], ?_⟩,
      lt_of_not_ge fun hle => hend (hi q) ⟨hlt.le, le_rfl⟩
        (Diagram.PlaneDiagram.not_inArc_right (H.arcs.short q)) ⟨?_, by linarith [hr.2]⟩⟩
    · linarith [hk.1]
    · linarith [hk.2]
  refine ⟨q, u e 0 + c, ?_, ?_, ?_⟩
  · by_contra hlt
    have := (hin (min ((u e 0 + u e 1) / 2) ((u e 0 + (lo q - c)) / 2))
      ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩).1
    linarith [min_le_right ((u e 0 + u e 1) / 2) ((u e 0 + (lo q - c)) / 2), not_le.1 hlt]
  · by_contra hlt
    have := (hin (max ((u e 0 + u e 1) / 2) ((u e 1 + (hi q - c)) / 2))
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith [not_le.1 hlt])⟩).2
    linarith [le_max_right ((u e 0 + u e 1) / 2) ((u e 1 + (hi q - c)) / 2), not_le.1 hlt]
  · rw [← hI]
    exact (L.periodic (comp e)).int_mul k _

/-- **The segments in the disc are those along the arcs.** -/
theorem inDisc_iff {e : Fin D.numEdges} :
    InDisc D U e ↔ ∃ q x, StartsAt L comp u I lo hi q x e :=
  ⟨H.exists_startsAt, fun ⟨_, _, hx⟩ => H.inDisc_of_startsAt hx⟩

/-- A segment has one place. -/
theorem startsAt_unique {q q' : Fin a} {x x' : ℝ} {e : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) (hx' : StartsAt L comp u I lo hi q' x' e) :
    q = q' ∧ x = x' := by
  have hl := H.length_pos e
  exact H.arcs.eq_of_apply_eq ⟨hx.1, by linarith [hx.2.1]⟩ ⟨hx'.1, by linarith [hx'.2.1]⟩
    (hx.2.2.trans hx'.2.2.symm)

/-- A place has one segment. -/
theorem edge_unique {q : Fin a} {x : ℝ} {e e' : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) (hx' : StartsAt L comp u I lo hi q x e') : e = e' :=
  D.tail_injective (h.injective (by rw [← H.proj_tail, ← H.proj_tail, ← hx.2.2, ← hx'.2.2]))

/-- A segment that starts at the end of a segment with a place, both in the disc, has the following
place. -/
theorem startsAt_of_next {q : Fin a} {x : ℝ} {e f : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) (hf : InDisc D U f) (hef : D.tail f = D.head e) :
    StartsAt L comp u I lo hi q (x + (u e 1 - u e 0)) f := by
  obtain ⟨q', x', hx'⟩ := H.exists_startsAt hf
  have hl := H.length_pos e
  have hl' := H.length_pos f
  obtain ⟨hqq, hxx⟩ := H.arcs.eq_of_apply_eq (q := q') (q' := q) (v := x')
    (w := x + (u e 1 - u e 0)) ⟨hx'.1, by linarith [hx'.2.1]⟩
    (hx.mem_Icc (r := u e 1) ⟨hl.le, le_rfl⟩)
    (by rw [← hx.apply_eq, hx'.2.2, H.tracing.next e f hef])
  rw [← hxx, ← hqq]
  exact hx'

/-- Before the end of an arc the next segment follows along it. -/
theorem startsAt_succ {q : Fin a} {x : ℝ} {e : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) (hlt : x + (u e 1 - u e 0) < hi q) :
    StartsAt L comp u I lo hi q (x + (u e 1 - u e 0)) (D.succEdge e) := by
  refine H.startsAt_of_next hx ?_ (D.tail_succEdge e)
  have hl := H.length_pos e
  have hl' := H.length_pos (D.succEdge e)
  set d := min (u (D.succEdge e) 1 - u (D.succEdge e) 0) (hi q - (x + (u e 1 - u e 0))) / 2
  have hd : 0 < d ∧ d < u (D.succEdge e) 1 - u (D.succEdge e) 0 ∧
      d < hi q - (x + (u e 1 - u e 0)) := by
    have := lt_min (sub_pos.2 hl') (sub_pos.2 hlt)
    have h₁ := min_le_left (u (D.succEdge e) 1 - u (D.succEdge e) 0)
      (hi q - (x + (u e 1 - u e 0)))
    have h₂ := min_le_right (u (D.succEdge e) 1 - u (D.succEdge e) 0)
      (hi q - (x + (u e 1 - u e 0)))
    refine ⟨?_, ?_, ?_⟩ <;> simp only [d] <;> linarith
  refine H.inDisc_of_param (r := u (D.succEdge e) 0 + d) ⟨by linarith, by linarith⟩ ?_
  rw [apply_add_eq (H.tracing.next e _ (D.tail_succEdge e)) d, hx.apply_eq]
  exact H.arcs.mem_interior_of_mem ⟨by linarith [hx.1], by linarith⟩

/-- After the start of an arc a segment follows another along it. -/
theorem startsAt_pred {q : Fin a} {x : ℝ} {e : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) (hlt : lo q < x) :
    ∃ g, D.tail e = D.head g ∧ StartsAt L comp u I lo hi q (x - (u g 1 - u g 0)) g := by
  obtain ⟨g, hg, -⟩ := D.existsUnique_prev e
  refine ⟨g, hg.symm, ?_⟩
  have hl := H.length_pos g
  have hle := H.length_pos e
  set d := min (u g 1 - u g 0) (x - lo q) / 2
  have hd : 0 < d ∧ d < u g 1 - u g 0 ∧ d < x - lo q := by
    have := lt_min (sub_pos.2 hl) (sub_pos.2 hlt)
    have h₁ := min_le_left (u g 1 - u g 0) (x - lo q)
    have h₂ := min_le_right (u g 1 - u g 0) (x - lo q)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [d] <;> linarith
  have hin : InDisc D U g := by
    refine H.inDisc_of_param (r := u g 1 + (-d)) ⟨by linarith, by linarith⟩ ?_
    rw [← apply_add_eq (H.tracing.next g e hg.symm) (-d), hx.apply_eq]
    exact H.arcs.mem_interior_of_mem ⟨by linarith, by linarith [hx.2.1]⟩
  obtain ⟨q', y, hy⟩ := H.exists_startsAt hin
  obtain ⟨rfl, hxy⟩ := H.startsAt_unique hx
    (H.startsAt_of_next hy (H.inDisc_of_startsAt hx) hg.symm)
  rwa [hxy, add_sub_cancel_right]

/-- Every parameter inside an arc is on a segment with a place on it. -/
theorem exists_edge_at {q : Fin a} {v : ℝ} (hv : v ∈ Ioo (lo q) (hi q)) :
    ∃ e x s, StartsAt L comp u I lo hi q x e ∧ s ∈ Icc (0 : ℝ) 1 ∧
      x + (u e s - u e 0) = v := by
  obtain ⟨e, s, hs, he⟩ := H.tracing.cover (I q) v
  obtain ⟨q', x, hx⟩ := H.exists_startsAt (H.inDisc_of_param (H.param_mem e hs)
    (he ▸ H.arcs.mem_interior_of_mem hv))
  obtain ⟨rfl, hxv⟩ := H.arcs.eq_of_apply_eq (Ioo_subset_Icc_self hv)
    (hx.mem_Icc (H.param_mem e hs)) (by rw [he, hx.apply_eq])
  exact ⟨e, x, s, hx, hs, hxv.symm⟩

omit H in
/-- Following segments of the disc are one. -/
theorem rightUnique_next :
    Relator.RightUnique fun x y : Fin D.numEdges =>
      InDisc D U x ∧ InDisc D U y ∧ D.tail y = D.head x :=
  fun _ _ _ hy hz => D.tail_injective (hy.2.2.trans hz.2.2.symm)

/-- What comes after a placed segment in the disc is further along its arc. -/
theorem exists_ge_of_precedes {q : Fin a} {x : ℝ} {e f : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) (hp : MovePlacement.Precedes D U e f) :
    ∃ y, x ≤ y ∧ StartsAt L comp u I lo hi q y f := by
  induction hp with
  | refl => exact ⟨x, le_rfl, hx⟩
  | @tail g g' _ hst ih =>
    obtain ⟨y, hy, hy'⟩ := ih
    exact ⟨y + (u g 1 - u g 0), by linarith [H.length_pos g],
      H.startsAt_of_next hy' hst.2.1 hst.2.2⟩

/-- The first segment of each arc, before all others on it. -/
theorem exists_first_precedes {q : Fin a} {x : ℝ} {e : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) :
    ∃ g, StartsAt L comp u I lo hi q (lo q) g ∧ MovePlacement.Precedes D U g e := by
  classical
  suffices ∀ (k : ℕ) (x : ℝ) (e : Fin D.numEdges), StartsAt L comp u I lo hi q x e →
      (Finset.univ.filter fun f : Fin D.numEdges =>
        ∃ y < x, StartsAt L comp u I lo hi q y f).card = k →
      ∃ g, StartsAt L comp u I lo hi q (lo q) g ∧ MovePlacement.Precedes D U g e from
    this _ x e hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x e hx hk
    rcases hx.1.eq_or_lt with heq | hlt
    · exact ⟨e, heq ▸ hx, Relation.ReflTransGen.refl⟩
    obtain ⟨g, hge, hg⟩ := H.startsAt_pred hx hlt
    have hl := H.length_pos g
    obtain ⟨g₀, hg₀, hp⟩ := ih _ (hk ▸ Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _
        fun f _ ⟨y, hy, hy'⟩ => ⟨y, by linarith, hy'⟩)).2
        ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, _, by linarith, hg⟩, fun hmem => by
          obtain ⟨y, hy, hy'⟩ := (Finset.mem_filter.1 hmem).2
          linarith [(H.startsAt_unique hg hy').2]⟩)) _ g hg rfl
    exact ⟨g₀, hg₀, hp.tail ⟨H.inDisc_of_startsAt hg, H.inDisc_of_startsAt hx, hge⟩⟩

/-- **The order along the arcs.** -/
theorem precedes_iff {q q' : Fin a} {x x' : ℝ} {e f : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) (hx' : StartsAt L comp u I lo hi q' x' f) :
    MovePlacement.Precedes D U e f ↔ q = q' ∧ x ≤ x' := by
  refine ⟨fun hp => ?_, ?_⟩
  · obtain ⟨y, hy, hy'⟩ := H.exists_ge_of_precedes hx hp
    obtain ⟨rfl, rfl⟩ := H.startsAt_unique hy' hx'
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hle⟩
    obtain ⟨g, hg, hge⟩ := H.exists_first_precedes hx
    obtain ⟨g', hg', hgf⟩ := H.exists_first_precedes hx'
    obtain rfl := H.edge_unique hg hg'
    rcases Relation.ReflTransGen.total_of_right_unique rightUnique_next hge hgf with hp | hp
    · exact hp
    · obtain ⟨y, hy, hy'⟩ := H.exists_ge_of_precedes hx' hp
      obtain rfl : x = x' := le_antisymm hle (by linarith [(H.startsAt_unique hy' hx).2])
      rw [H.edge_unique hx hx']
      exact Relation.ReflTransGen.refl

/-- **The arcs of the diagram in the disc are those of the link.** -/
theorem sameArc_iff {q q' : Fin a} {x x' : ℝ} {e f : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) (hx' : StartsAt L comp u I lo hi q' x' f) :
    SameArc D U e f ↔ q = q' := by
  refine ⟨fun hs => ?_, fun hq => ?_⟩
  · suffices ∀ g, SameArc D U e g → ∃ y, StartsAt L comp u I lo hi q y g by
      obtain ⟨y, hy⟩ := this f hs
      exact (H.startsAt_unique hy hx').1
    intro g hg
    induction hg with
    | refl => exact ⟨x, hx⟩
    | @tail g g' _ hst ih =>
      obtain ⟨y, hy⟩ := ih
      rcases hst.2.2 with he | he
      · exact ⟨_, H.startsAt_of_next hy hst.2.1 he⟩
      · obtain ⟨p, z, hz⟩ := H.exists_startsAt hst.2.1
        obtain ⟨rfl, -⟩ := H.startsAt_unique hy (H.startsAt_of_next hz hst.1 he)
        exact ⟨z, hz⟩
  · subst hq
    have hmono : ∀ {g g'}, MovePlacement.Precedes D U g g' → SameArc D U g g' := fun hp =>
      Relation.ReflTransGen.mono (fun _ _ hn => ⟨hn.1, hn.2.1, Or.inl hn.2.2⟩) _ _ hp
    have : Std.Symm (DiscNeighbours D U) := ⟨fun _ _ hn => ⟨hn.2.1, hn.1, hn.2.2.symm⟩⟩
    rcases le_total x x' with hle | hle
    · exact hmono ((H.precedes_iff hx hx').2 ⟨rfl, hle⟩)
    · exact Relation.ReflTransGen.stdSymm.symm _ _ (hmono ((H.precedes_iff hx' hx).2 ⟨rfl, hle⟩))

/-- The entries are at the beginnings of the arcs. -/
theorem isEntry_iff {q : Fin a} {x : ℝ} {e : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) : MovePlacement.IsEntry D U e ↔ x = lo q := by
  refine ⟨fun he => ?_, fun he => ⟨H.inDisc_of_startsAt hx, fun g hg hgin => ?_⟩⟩
  · by_contra hne
    obtain ⟨g, hg, hg'⟩ := H.startsAt_pred hx (lt_of_le_of_ne hx.1 (Ne.symm hne))
    exact he.2 g hg.symm (H.inDisc_of_startsAt hg')
  · obtain ⟨q', y, hy⟩ := H.exists_startsAt hgin
    obtain ⟨rfl, hxy⟩ := H.startsAt_unique hx
      (H.startsAt_of_next hy (H.inDisc_of_startsAt hx) hg.symm)
    linarith [hy.1, H.length_pos g]

/-- The exits are at the ends of the arcs. -/
theorem isExit_iff {q : Fin a} {x : ℝ} {e : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) :
    MovePlacement.IsExit D U e ↔ x + (u e 1 - u e 0) = hi q := by
  refine ⟨fun he => ?_, fun he => ⟨H.inDisc_of_startsAt hx, fun g hg hgin => ?_⟩⟩
  · by_contra hne
    exact he.2 _ (D.tail_succEdge e)
      (H.inDisc_of_startsAt (H.startsAt_succ hx (lt_of_le_of_ne hx.2.1 hne)))
  · linarith [(H.startsAt_of_next hx hgin hg).2.1, H.length_pos g]

/-- Each arc has a first segment. -/
theorem exists_first (q : Fin a) : ∃ g, StartsAt L comp u I lo hi q (lo q) g := by
  have hlt := H.arcs.lt q
  obtain ⟨e, x, s, hx, -⟩ :=
    H.exists_edge_at (q := q) (v := (lo q + hi q) / 2) ⟨by linarith, by linarith⟩
  obtain ⟨g, hg, -⟩ := H.exists_first_precedes hx
  exact ⟨g, hg⟩

/-- Each arc has a last segment. -/
theorem exists_last (q : Fin a) :
    ∃ g x, StartsAt L comp u I lo hi q x g ∧ x + (u g 1 - u g 0) = hi q := by
  classical
  suffices ∀ (k : ℕ) (x : ℝ) (e : Fin D.numEdges), StartsAt L comp u I lo hi q x e →
      (Finset.univ.filter fun f : Fin D.numEdges =>
        ∃ y, x < y ∧ StartsAt L comp u I lo hi q y f).card = k →
      ∃ g y, StartsAt L comp u I lo hi q y g ∧ y + (u g 1 - u g 0) = hi q by
    obtain ⟨g, hg⟩ := H.exists_first q
    exact this _ _ g hg rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x e hx hk
    rcases hx.2.1.eq_or_lt with heq | hlt
    · exact ⟨e, x, hx, heq⟩
    have hnext := H.startsAt_succ hx hlt
    have hl := H.length_pos e
    exact ih _ (hk ▸ Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _
        fun f _ ⟨y, hy, hy'⟩ => ⟨y, by linarith, hy'⟩)).2
        ⟨D.succEdge e, Finset.mem_filter.2 ⟨Finset.mem_univ _, _, by linarith, hnext⟩,
          fun hmem => by
            obtain ⟨y, hy, hy'⟩ := (Finset.mem_filter.1 hmem).2
            linarith [(H.startsAt_unique hnext hy').2]⟩)) _ _ hnext rfl

/-- The arcs of the diagram join the ends of those of the link. -/
theorem joins_iff {p p' : ℝ × ℝ} :
    MovePlacement.Joins D U p p' ↔ ∃ q, h p = planeProj (L (I q) (lo q)) ∧
      h p' = planeProj (L (I q) (hi q)) := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy, rfl, rfl⟩
    obtain ⟨q, v, hv⟩ := H.exists_startsAt hx.1
    obtain ⟨q', w, hw⟩ := H.exists_startsAt hy.1
    obtain ⟨rfl, -⟩ := (H.precedes_iff hv hw).1 hxy
    obtain rfl := (H.isEntry_iff hv).1 hx
    refine ⟨q, ?_, ?_⟩
    · rw [hv.2.2, H.proj_tail]
    · rw [← (H.isExit_iff hw).1 hy, ← hw.apply_eq, H.proj_head]
  · rintro ⟨q, hp, hp'⟩
    obtain ⟨x, hx⟩ := H.exists_first q
    obtain ⟨y, w, hw, hend⟩ := H.exists_last q
    refine ⟨x, y, (H.isEntry_iff hx).2 rfl, (H.isExit_iff hw).2 hend,
      (H.precedes_iff hx hw).2 ⟨rfl, hw.1⟩, h.injective ?_, h.injective ?_⟩
    · rw [hp, hx.2.2, H.proj_tail]
    · rw [hp', ← hend, ← hw.apply_eq, H.proj_head]

/-- There are as many entries as arcs. -/
theorem ncard_entries :
    {e | InDisc D U e ∧ ∀ e', D.head e' = D.tail e → ¬InDisc D U e'}.ncard = a := by
  choose g hg using H.exists_first
  rw [show {e | InDisc D U e ∧ ∀ e', D.head e' = D.tail e → ¬InDisc D U e'} = range g from ?_,
    ncard_range_of_injective fun q q' hq => (H.startsAt_unique (hg q) (hq.symm ▸ hg q')).1,
    Nat.card_fin]
  ext e
  refine ⟨fun he => ?_, fun ⟨q, hq⟩ => hq ▸ (H.isEntry_iff (hg q)).2 rfl⟩
  obtain ⟨q, x, hx⟩ := H.exists_startsAt he.1
  obtain rfl := (H.isEntry_iff hx).1 he
  exact ⟨q, H.edge_unique (hg q) hx⟩

/-- **Segments outside reach the disc only at ends of arcs.** -/
theorem isCleanRim : MovePlacement.IsCleanRim D U := by
  intro e he x hx hxU
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  have hout : ∀ r ∈ Icc (u e 0) (u e 1), planeProj (L (comp e) r) ∉ interior (h '' U) :=
    fun r hr hint => he (H.inDisc_of_param hr hint)
  have hmem : planeProj (L (comp e) (u e s)) ∈ h '' U := by
    rw [H.tracing.proj e s hs]; exact mem_image_of_mem _ hxU
  obtain ⟨q, hI, k, hk⟩ := (H.arcs.closed_iff _ _).1 hmem
  set c := (k : ℝ) * (2 * Real.pi)
  have happ : ∀ r, L (comp e) r = L (I q) (r + c) := fun r => by
    rw [← hI]
    exact ((L.periodic (comp e)).int_mul k r).symm
  have hno : ∀ r ∈ Icc (u e 0) (u e 1), r + c ∉ Ioo (lo q) (hi q) := fun r hr hr' =>
    hout r hr (happ r ▸ H.arcs.mem_interior_of_mem hr')
  have hus := H.param_mem e hs
  have hl := H.length_pos e
  have hlt := H.arcs.lt q
  rcases hk.1.eq_or_lt with hlo | hlo
  · -- the start of an arc: the segment ends there
    obtain rfl : s = 1 := by
      by_contra hne
      have hlt' := H.tracing.strictMonoOn e hs ⟨zero_le_one, le_rfl⟩ (hs.2.lt_of_ne hne)
      refine hno (min (u e 1) ((u e s + (hi q - c)) / 2)) ⟨le_min hl.le (by linarith [hus.1]),
        min_le_left _ _⟩ ⟨?_, ?_⟩
      · have := lt_min hlt' (show u e s < (u e s + (hi q - c)) / 2 by linarith)
        linarith
      · linarith [min_le_right (u e 1) ((u e s + (hi q - c)) / 2)]
    refine Or.inr ⟨AffineMap.lineMap_apply_one _ _, ?_⟩
    obtain ⟨g, hg⟩ := H.exists_first q
    refine ⟨g, H.inDisc_of_startsAt hg, h.injective ?_⟩
    rw [← H.proj_tail, ← hg.2.2, hlo, ← happ, H.tracing.proj e 1 hs]
  rcases hk.2.eq_or_lt with hhi | hhi
  · -- the end of an arc: the segment starts there
    obtain rfl : s = 0 := by
      by_contra hne
      have hlt' := H.tracing.strictMonoOn e ⟨le_rfl, zero_le_one⟩ hs
        (hs.1.lt_of_ne (Ne.symm hne))
      refine hno (max (u e 0) ((u e s + (lo q - c)) / 2)) ⟨le_max_left _ _,
        max_le hl.le (by linarith [hus.2])⟩ ⟨?_, ?_⟩
      · linarith [le_max_right (u e 0) ((u e s + (lo q - c)) / 2)]
      · have := max_lt hlt' (show (u e s + (lo q - c)) / 2 < u e s by linarith)
        linarith
    refine Or.inl ⟨AffineMap.lineMap_apply_zero _ _, ?_⟩
    obtain ⟨g, x, hg, hend⟩ := H.exists_last q
    refine ⟨g, H.inDisc_of_startsAt hg, h.injective ?_⟩
    rw [← H.proj_head, hg.apply_eq, hend, ← hhi, ← happ, H.tracing.proj e 0 hs]
  exact absurd ⟨hlo, hhi⟩ (hno _ hus)

end IsDrawnArcs

end FloerLinks.DiscArcs

end
