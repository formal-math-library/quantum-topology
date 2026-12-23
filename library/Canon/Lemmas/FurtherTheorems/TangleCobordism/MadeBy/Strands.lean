/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.AgreeingLinks
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Arcs

/-!
# Marks on strands over a region of the plane

Over a region of the plane a link may run in finitely many strands.  If the ends of the strands are
marks and no arc between consecutive marks has an end between them, then there is no mark on a
strand without crossings, and one mark on a strand with two crossings, between these.

## Main definitions

* `FurtherTheorems.TangleCobordism.HasStrands`: over a region a link runs in given strands.
* `FurtherTheorems.TangleCobordism.HasFace`: there are two crossings on each of them, and the parts of
  the strands between these bound a face.
-/

open Set Diagram KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X : Σ P : PD, P.Orientation} {F : Knot.Frame X} {ι κ : Type*}

section Runs

variable {n : ℕ} {S : Set (CirclePoint n)} {i : Fin n} {s t : ℝ} {x : CirclePoint n}

/-- If one meets a point of a set after some time, the first one is met by then. -/
theorem Runs.exists_right (h : Runs S (circlePoint i s) x) (hst : s < t)
    (ht : circlePoint i t ∈ S) :
    ∃ u ∈ Ioc s t, circlePoint i u = x ∧ ∀ θ ∈ Ioo s u, circlePoint i θ ∉ S := by
  obtain ⟨δ, hδ, rfl, hr⟩ := h
  have hr' : ∀ θ ∈ Ioo s (s + δ), circlePoint i θ ∉ S := fun θ hθ => by
    have := hr (θ - s) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rwa [vadd_circlePoint, add_sub_cancel] at this
  exact ⟨s + δ, ⟨by linarith, not_lt.1 fun hlt => hr' t ⟨hst, hlt⟩ ht⟩,
    (vadd_circlePoint _ _ _).symm, hr'⟩

/-- If one has met a point of a set some time ago, the last one was met since then. -/
theorem Runs.exists_left (h : Runs S x (circlePoint i t)) (hst : s < t)
    (hs : circlePoint i s ∈ S) :
    ∃ u ∈ Ico s t, circlePoint i u = x ∧ ∀ θ ∈ Ioo u t, circlePoint i θ ∉ S := by
  obtain ⟨δ, hδ, e, hr⟩ := h
  have hx : circlePoint i (t - δ) = x := by
    rw [sub_eq_add_neg, ← vadd_circlePoint, ← e, vadd_vadd, neg_add_cancel, zero_vadd]
  have hr' : ∀ θ ∈ Ioo (t - δ) t, circlePoint i θ ∉ S := fun θ hθ => by
    have := hr (θ - (t - δ)) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rwa [← hx, vadd_circlePoint, add_sub_cancel] at this
  exact ⟨t - δ, ⟨not_lt.1 fun hlt => hr' s ⟨hlt, hst⟩ hs, by linarith⟩, hx, hr'⟩

end Runs

/-- Over the region `V` of the plane the link of the frame `F` runs in the strands of the components
`i m` between the parameters `a m` and `b m`, which do not meet. -/
structure HasStrands (F : Knot.Frame X) (V : Set (EuclideanSpace ℝ (Fin 2))) (i : κ → Fin F.n)
    (a b : κ → ℝ) : Prop where
  /-- A strand runs from its first to its last parameter. -/
  lt : ∀ m, a m < b m
  /-- The points over the region are those between the ends of the strands. -/
  mem_iff : ∀ {x}, planePoint F x ∈ V ↔ ∃ m, ∃ t ∈ Ioo (a m) (b m), circlePoint (i m) t = x
  /-- Different points of the strands are different points of the link. -/
  eq_of_eq : ∀ {m m' s t}, s ∈ Icc (a m) (b m) → t ∈ Icc (a m') (b m') →
    circlePoint (i m) s = circlePoint (i m') t → m = m' ∧ s = t

namespace HasStrands

variable {V : Set (EuclideanSpace ℝ (Fin 2))} {i : κ → Fin F.n} {a b : κ → ℝ}
  (h : HasStrands F V i a b)
include h

/-- The points of a strand between its ends are over the region. -/
theorem mem_of_mem {m : κ} {t : ℝ} (ht : t ∈ Ioo (a m) (b m)) :
    planePoint F (circlePoint (i m) t) ∈ V :=
  h.mem_iff.2 ⟨m, t, ht, rfl⟩

/-- The points of a strand over the region are those between its ends. -/
theorem mem_Ioo_of_mem {m : κ} {t : ℝ} (ht : t ∈ Icc (a m) (b m))
    (hV : planePoint F (circlePoint (i m) t) ∈ V) : t ∈ Ioo (a m) (b m) := by
  obtain ⟨m', u, hu, e⟩ := h.mem_iff.1 hV
  obtain ⟨rfl, rfl⟩ := h.eq_of_eq (Ioo_subset_Icc_self hu) ht e
  exact hu

/-- The ends of a strand are not over the region. -/
theorem planePoint_notMem (m : κ) : planePoint F (circlePoint (i m) (a m)) ∉ V ∧
    planePoint F (circlePoint (i m) (b m)) ∉ V :=
  ⟨fun hV => lt_irrefl _ (h.mem_Ioo_of_mem (left_mem_Icc.2 (h.lt m).le) hV).1,
    fun hV => lt_irrefl _ (h.mem_Ioo_of_mem (right_mem_Icc.2 (h.lt m).le) hV).2⟩

variable [Finite ι] {M : PlacedMarks (framePlacement F) ι}
  (hb : ∀ m, circlePoint (i m) (a m) ∈ range M.mark ∧ circlePoint (i m) (b m) ∈ range M.mark)
  (hn : ∀ y ∈ M.linkMarking.linkArcs, planePoint F (M.mark (M.linkIndex y.1)) ∉ V ∧
    planePoint F (M.mark (M.linkIndex y.2)) ∉ V)
include hb hn

/-- Before a mark between the ends of a strand one meets a crossing. -/
theorem exists_crossing_left {y : M.linkMarking.MarkVar} {m : κ} {t : ℝ}
    (ht : t ∈ Ioo (a m) (b m)) (hy : circlePoint (i m) t = M.mark (M.linkIndex y)) :
    ∃ s ∈ Ioo (a m) t, circlePoint (i m) s ∈ range (dartPoint F) ∧
      ∀ θ ∈ Ioo s t, circlePoint (i m) θ ∉ M.stops := by
  rcases exists_mem_arcs_right M.linkMarking (linkOrientation X.1 X.2) y with
    ⟨z, hz⟩ | ⟨d, hd, hdy⟩ | ⟨p, -⟩
  · exact absurd (hy ▸ h.mem_of_mem ht) (hn _ hz).2
  · have h1 : Runs M.stops (dartPoint F (.inl d)) (circlePoint (i m) t) :=
      hy ▸ (M.linkIndex_markAt_eq_iff_of_out hd).1 (congrArg _ hdy)
    obtain ⟨s, hs, e, h2⟩ := h1.exists_left ht.1 (Or.inr (hb m).1)
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩, ⟨_, e.symm⟩, h2⟩
    rintro rfl
    obtain ⟨j, hj⟩ := (hb m).1
    exact M.ne_dart j (.inl d) (hj.trans e)
  · exact isEmptyElim p

/-- After a mark between the ends of a strand one meets a crossing. -/
theorem exists_crossing_right {y : M.linkMarking.MarkVar} {m : κ} {t : ℝ}
    (ht : t ∈ Ioo (a m) (b m)) (hy : circlePoint (i m) t = M.mark (M.linkIndex y)) :
    ∃ s ∈ Ioo t (b m), circlePoint (i m) s ∈ range (dartPoint F) ∧
      ∀ θ ∈ Ioo t s, circlePoint (i m) θ ∉ M.stops := by
  rcases exists_mem_arcs M.linkMarking (linkOrientation X.1 X.2) y with
    ⟨z, hz⟩ | ⟨d, hd, hdy⟩ | ⟨p, -⟩
  · exact absurd (hy ▸ h.mem_of_mem ht) (hn _ hz).1
  · have h1 : Runs M.stops (circlePoint (i m) t) (dartPoint F (.inl d)) :=
      hy ▸ (M.linkIndex_markAt_eq_iff_of_not_out hd).1 (congrArg _ hdy)
    obtain ⟨s, hs, e, h2⟩ := h1.exists_right ht.2 (Or.inr (hb m).2)
    refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 ?_⟩, ⟨_, e.symm⟩, h2⟩
    rintro rfl
    obtain ⟨j, hj⟩ := (hb m).2
    exact M.ne_dart j (.inl d) (hj.trans e)
  · exact isEmptyElim p

/-- On strands without crossings there are no marks between the ends. -/
theorem mark_notMem (hc : ∀ d, F.dartPoint d ∉ V) (y : M.linkMarking.MarkVar) :
    planePoint F (M.mark (M.linkIndex y)) ∉ V := by
  intro hy
  obtain ⟨m, t, ht, e⟩ := h.mem_iff.1 hy
  obtain ⟨s, hs, ⟨d | p, hd⟩, -⟩ := h.exists_crossing_left hb hn ht e
  · refine hc d ?_
    rw [← planePoint_dartPoint, hd]
    exact h.mem_of_mem ⟨hs.1, hs.2.trans ht.2⟩
  · exact isEmptyElim p

/-- On a strand without crossings one runs from one end to the other. -/
theorem runs (hc : ∀ d, F.dartPoint d ∉ V) (m : κ) :
    Runs M.stops (circlePoint (i m) (a m)) (circlePoint (i m) (b m)) := by
  have key := runs_of_lt (S := M.stops) (x := circlePoint (i m) 0) (h.lt m) fun θ hθ hS => ?_
  · simpa only [vadd_circlePoint, zero_add] using key
  · have hV := h.mem_of_mem hθ
    rw [vadd_circlePoint, zero_add] at hS
    rcases hS with ⟨d | p, hd⟩ | ⟨j, hj⟩
    · rw [← hd] at hV
      exact hc d (planePoint_dartPoint F d ▸ hV)
    · exact isEmptyElim p
    · obtain ⟨y, rfl⟩ := M.linkIndex.surjective j
      exact h.mark_notMem hb hn hc y (hj ▸ hV)

omit [Finite ι] hb hn in
/-- A way over the region from one of its boundary points to another is a strand. -/
theorem exists_eq_of_runs {S : Set (CirclePoint F.n)} {x y : CirclePoint F.n}
    (hxy : Runs (planePoint F ⁻¹' Vᶜ ∪ S) x y) (hx : planePoint F x ∉ V)
    (hy : planePoint F y ∉ V) : ∃ m, circlePoint (i m) (a m) = x ∧ circlePoint (i m) (b m) = y ∧
      ∀ t ∈ Ioo (a m) (b m), circlePoint (i m) t ∉ S := by
  obtain ⟨j, s, rfl⟩ := exists_circlePoint_eq x
  obtain ⟨δ, hδ, rfl, hr⟩ := hxy
  have h1 := hr (δ / 2) ⟨by linarith, by linarith⟩
  rw [mem_union, not_or, mem_preimage, mem_compl_iff, not_not] at h1
  obtain ⟨m, t, ht, e⟩ := h.mem_iff.1 h1.1
  have h2 : ∀ θ : ℝ, θ +ᵥ circlePoint j s = circlePoint (i m) (t - δ / 2 + θ) := fun θ => by
    rw [sub_add_eq_add_sub, add_sub_assoc, ← vadd_circlePoint, e, vadd_vadd, sub_add_cancel]
  have h0 := h2 0
  rw [zero_vadd, add_zero] at h0
  rw [h2] at hy ⊢
  rw [h0] at hx ⊢
  have hr' : ∀ θ ∈ Ioo (t - δ / 2) (t - δ / 2 + δ),
      planePoint F (circlePoint (i m) θ) ∈ V ∧ circlePoint (i m) θ ∉ S := fun θ hθ => by
    have := hr (θ - (t - δ / 2)) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rwa [h2, add_sub_cancel, mem_union, not_or, mem_preimage, mem_compl_iff, not_not] at this
  have ha : a m = t - δ / 2 := by
    rcases lt_trichotomy (a m) (t - δ / 2) with h3 | h3 | h3
    · exact absurd (h.mem_of_mem ⟨h3, by linarith [ht.2]⟩) hx
    · exact h3
    · exact absurd (h.mem_Ioo_of_mem (left_mem_Icc.2 (h.lt m).le)
        (hr' _ ⟨h3, by linarith [ht.1]⟩).1).1 (lt_irrefl _)
  have hb : b m = t - δ / 2 + δ := by
    rcases lt_trichotomy (b m) (t - δ / 2 + δ) with h3 | h3 | h3
    · exact absurd (h.mem_Ioo_of_mem (right_mem_Icc.2 (h.lt m).le)
        (hr' _ ⟨by linarith [ht.2], h3⟩).1).2 (lt_irrefl _)
    · exact h3
    · exact absurd (h.mem_of_mem ⟨by linarith [ht.1], h3⟩) hy
  rw [← hb, ← ha]
  rw [← hb, ← ha] at hr'
  exact ⟨m, rfl, rfl, fun θ hθ => (hr' θ hθ).2⟩

end HasStrands

/-- The dart `d` is on the side between the crossings at the parameters `u m` and `v m`. -/
def IsSide (F : Knot.Frame X) (i : κ → Fin F.n) (u v : κ → ℝ) (d : X.1.Dart) : Prop :=
  ∃ m, dartPoint F (.inl d) = circlePoint (i m) (u m) ∧ X.2.out d = true ∨
    dartPoint F (.inl d) = circlePoint (i m) (v m) ∧ X.2.out d = false

/-- Over the region `V` of the plane the link of the frame `F` runs in the strands of the components
`i m` between the parameters `a m` and `b m`, with two crossings each, at the parameters `u m` and
`v m`, and the sides between these bound a face. -/
structure HasFace (F : Knot.Frame X) (V : Set (EuclideanSpace ℝ (Fin 2))) (i : κ → Fin F.n)
    (a b u v : κ → ℝ) : Prop extends HasStrands F V i a b where
  /-- The first crossing is between the ends. -/
  left_mem : ∀ m, u m ∈ Ioo (a m) (b m)
  /-- The second crossing is between the ends. -/
  right_mem : ∀ m, v m ∈ Ioo (a m) (b m)
  /-- The crossings are met in this order. -/
  left_lt_right : ∀ m, u m < v m
  /-- There are no other crossings. -/
  mem_crossings_iff : ∀ {m t}, t ∈ Ioo (a m) (b m) →
    (F.diagram (i m) t ∈ F.diagram.crossings ↔ t = u m ∨ t = v m)
  /-- The sides between the crossings are those of a face. -/
  exists_face : ∃ d : X.1.Dart, (fun x => X.1.rot (X.1.edge x))^[Nat.card κ] d = d ∧
    (∀ j < Nat.card κ, IsSide F i u v ((fun x => X.1.rot (X.1.edge x))^[j] d)) ∧
      InjOn (fun j => ((fun x => X.1.rot (X.1.edge x))^[j] d).1) (Iio (Nat.card κ))

namespace HasFace

variable {V : Set (EuclideanSpace ℝ (Fin 2))} {i : κ → Fin F.n} {a b u v : κ → ℝ}
  (h : HasFace F V i a b u v)
include h

/-- The mark next to a dart between two crossings is between them. -/
theorem exists_markAt_eq [Finite ι] {M : PlacedMarks (framePlacement F) ι} {d : X.1.Dart} {m : κ}
    (hd : dartPoint F (.inl d) = circlePoint (i m) (u m) ∧ X.2.out d = true ∨
      dartPoint F (.inl d) = circlePoint (i m) (v m) ∧ X.2.out d = false) :
    ∃ t ∈ Ioo (u m) (v m), circlePoint (i m) t = M.mark (M.linkIndex (M.linkMarking.markAt d)) := by
  have hu : circlePoint (i m) (u m) ∈ range (dartPoint F) :=
    (circlePoint_mem_range_iff F).2 ((h.mem_crossings_iff (h.left_mem m)).2 (Or.inl rfl))
  have hv : circlePoint (i m) (v m) ∈ range (dartPoint F) :=
    (circlePoint_mem_range_iff F).2 ((h.mem_crossings_iff (h.right_mem m)).2 (Or.inr rfl))
  rcases hd with ⟨hd, ho⟩ | ⟨hd, ho⟩
  · have h3 := (M.linkIndex_markAt_eq_iff_of_out ho).1 rfl
    rw [hd] at h3
    obtain ⟨t, ht, e, -⟩ := h3.exists_right (h.left_lt_right m) (Or.inl hv)
    refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, e⟩
    rintro rfl
    obtain ⟨d', hd'⟩ := hv
    exact M.ne_dart _ d' (e.symm.trans hd'.symm)
  · have h3 := (M.linkIndex_markAt_eq_iff_of_not_out ho).1 rfl
    rw [hd] at h3
    obtain ⟨t, ht, e, -⟩ := h3.exists_left (h.left_lt_right m) (Or.inl hu)
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, e⟩
    rintro rfl
    obtain ⟨d', hd'⟩ := hu
    exact M.ne_dart _ d' (e.symm.trans hd'.symm)

/-- The darts over the region are at the two crossings of a strand. -/
theorem exists_eq_of_mem {d : X.1.Dart} (hd : F.dartPoint d ∈ V) : ∃ m,
    dartPoint F (.inl d) = circlePoint (i m) (u m) ∨
      dartPoint F (.inl d) = circlePoint (i m) (v m) := by
  rw [← planePoint_dartPoint] at hd
  obtain ⟨m, t, ht, e⟩ := h.mem_iff.1 hd
  refine ⟨m, ((h.mem_crossings_iff ht).1
    ((circlePoint_mem_range_iff F).1 ⟨_, e.symm⟩)).imp ?_ ?_⟩ <;> exact fun h3 => h3 ▸ e.symm

/-- One does not run from one end of a strand to the other without meeting a crossing. -/
theorem not_runs (m : κ) :
    ¬ Runs (range (dartPoint F)) (circlePoint (i m) (a m)) (circlePoint (i m) (b m)) := fun hr => by
  obtain ⟨ha, hb⟩ := h.left_mem m
  obtain ⟨t, ht, e, -⟩ := hr.exists_right ha
    ((circlePoint_mem_range_iff F).2 ((h.mem_crossings_iff ⟨ha, hb⟩).2 (Or.inl rfl)))
  have h3 := (h.eq_of_eq ⟨ht.1.le, ht.2.trans hb.le⟩ (right_mem_Icc.2 (h.lt m).le) e).2
  exact hb.not_ge (h3 ▸ ht.2)

/-- At every crossing over the region there is a dart between two crossings. -/
theorem exists_isSide {c : X.1.Crossing} (hc : F.dartPoint (c, 0) ∈ V) :
    ∃ k, IsSide F i u v (c, k) := by
  have key : ∀ p, ∃ k, dartPoint F (.inl (c, k)) = dartPoint F (.inl (c, 0)) ∧
      X.2.out (c, k) = p := fun p => by
    by_cases hp : X.2.out (c, 0) = p
    · exact ⟨0, rfl, hp⟩
    · refine ⟨2, congrArg₂ circlePoint (F.isMarking.comp_opp (c, 0))
        (F.isMarking.par_opp (c, 0)), ?_⟩
      have h3 : X.2.out (c, 2) = !X.2.out (c, 0) := X.2.out_opp (c, 0)
      rw [h3]
      cases p <;> simpa using hp
  obtain ⟨m, hm | hm⟩ := h.exists_eq_of_mem hc
  · obtain ⟨k, hk, ho⟩ := key true
    exact ⟨k, m, Or.inl ⟨hk.trans hm, ho⟩⟩
  · obtain ⟨k, hk, ho⟩ := key false
    exact ⟨k, m, Or.inr ⟨hk.trans hm, ho⟩⟩

/-- The side of a strand joins the darts at its crossings. -/
theorem edge_eq {d e : X.1.Dart} {m : κ} (hd : dartPoint F (.inl d) = circlePoint (i m) (u m))
    (hdo : X.2.out d = true) (he : dartPoint F (.inl e) = circlePoint (i m) (v m))
    (heo : X.2.out e = false) : X.1.edge d = e :=
  F.isMarking.edge_eq_of_forall_notMem hdo (circlePoint_eq_iff.1 hd) (circlePoint_eq_iff.1 he) heo
    (h.left_lt_right m) fun _ ht hc =>
      ((h.mem_crossings_iff ⟨(h.left_mem m).1.trans ht.1, ht.2.trans (h.right_mem m).2⟩).1 hc).elim
        ht.1.ne' ht.2.ne

/-- There are as many crossings over the region as strands. -/
theorem card_crossings : Nat.card {c : X.1.Crossing // F.dartPoint (c, 0) ∈ V} = Nat.card κ := by
  have hw : ∀ m p, (bif p then u m else v m) ∈ Ioo (a m) (b m) ∧
      F.diagram (i m) (bif p then u m else v m) ∈ F.diagram.crossings := fun m p => by
    cases p
    exacts [⟨h.right_mem m, (h.mem_crossings_iff (h.right_mem m)).2 (Or.inr rfl)⟩,
      ⟨h.left_mem m, (h.mem_crossings_iff (h.left_mem m)).2 (Or.inl rfl)⟩]
  choose f hf hf' using fun x : κ × Bool × Bool =>
    TangleCobordism.exists_dartPoint_eq F (hw x.1 x.2.1).2 x.2.2
  have hV : ∀ x, F.dartPoint ((f x).1, 0) ∈ V := fun x => by
    rw [dartPoint_eq_of_fst_eq F (d := ((f x).1, 0)) (e := f x) rfl, ← planePoint_dartPoint, hf]
    exact h.mem_of_mem (hw _ _).1
  have h3 : Function.Bijective fun x =>
      (⟨f x, hV x⟩ : {d : X.1.Dart // F.dartPoint (d.1, 0) ∈ V}) := by
    refine ⟨fun x y hxy => ?_, fun ⟨d, hd⟩ => ?_⟩
    · have e : f x = f y := congrArg Subtype.val hxy
      have e1 := hf x
      rw [e, hf y] at e1
      obtain ⟨e2, e3⟩ := h.eq_of_eq (Ioo_subset_Icc_self (hw _ _).1)
        (Ioo_subset_Icc_self (hw _ _).1) e1
      have e4 := hf' x
      rw [e, hf' y] at e4
      obtain ⟨m, p, q⟩ := x
      obtain ⟨m', p', q'⟩ := y
      obtain rfl : m' = m := e2
      obtain rfl : q' = q := e4
      have hlt := h.left_lt_right m'
      cases p <;> cases p' <;> simp [hlt.ne, hlt.ne'] at e3 ⊢
    · rw [dartPoint_eq_of_fst_eq F (d := (d.1, 0)) (e := d) rfl] at hd
      obtain ⟨m, hm | hm⟩ := h.exists_eq_of_mem hd
      · exact ⟨(m, true, X.2.out d), Subtype.ext (dart_ext F ((hf _).trans hm.symm) (hf' _))⟩
      · exact ⟨(m, false, X.2.out d), Subtype.ext (dart_ext F ((hf _).trans hm.symm) (hf' _))⟩
  have h4 := Nat.card_congr ((Equiv.ofBijective _ h3).trans
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun c : X.1.Crossing => F.dartPoint (c, 0) ∈ V)))
  have h5 : Nat.card Bool = 2 := by simp
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, h5, Nat.card_zmod] at h4
  omega

variable [Finite ι] {M : PlacedMarks (framePlacement F) ι}
  (hb : ∀ m, circlePoint (i m) (a m) ∈ range M.mark ∧ circlePoint (i m) (b m) ∈ range M.mark)
  (hn : ∀ y ∈ M.linkMarking.linkArcs, planePoint F (M.mark (M.linkIndex y.1)) ∉ V ∧
    planePoint F (M.mark (M.linkIndex y.2)) ∉ V)
include hb hn

/-- A mark between the ends of a strand is the only one between the two crossings. -/
theorem mem_Ioo_of_mark {y : M.linkMarking.MarkVar} {m : κ} {t : ℝ}
    (ht : t ∈ Ioo (a m) (b m)) (hy : circlePoint (i m) t = M.mark (M.linkIndex y)) :
    t ∈ Ioo (u m) (v m) ∧
      ∀ θ ∈ Ioo (u m) (v m), circlePoint (i m) θ ∈ M.stops → θ = t := by
  obtain ⟨s, hs, hs', h3⟩ := h.exists_crossing_left hb hn ht hy
  obtain ⟨s', hs1, hs1', h4⟩ := h.exists_crossing_right hb hn ht hy
  have hlt := h.left_lt_right m
  have e1 := (h.mem_crossings_iff ⟨hs.1, hs.2.trans ht.2⟩).1 ((circlePoint_mem_range_iff F).1 hs')
  have e2 := (h.mem_crossings_iff ⟨ht.1.trans hs1.1, hs1.2⟩).1
    ((circlePoint_mem_range_iff F).1 hs1')
  obtain ⟨rfl, rfl⟩ : s = u m ∧ s' = v m := by
    rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
    · linarith [hs.2, hs1.1]
    · exact ⟨rfl, rfl⟩
    · linarith [hs.2, hs1.1]
    · linarith [hs.2, hs1.1]
  refine ⟨⟨hs.2, hs1.1⟩, fun θ hθ hS => ?_⟩
  rcases lt_trichotomy θ t with h5 | h5 | h5
  · exact absurd hS (h3 θ ⟨hθ.1, h5⟩)
  · exact h5
  · exact absurd hS (h4 θ ⟨h5, hθ.2⟩)

/-- The mark next to the last dart of a strand is its end. -/
theorem markAt_eq_right {d : X.1.Dart} {m : κ}
    (hd : dartPoint F (.inl d) = circlePoint (i m) (v m)) (ho : X.2.out d = true) :
    circlePoint (i m) (b m) = M.mark (M.linkIndex (M.linkMarking.markAt d)) := by
  have h3 := (M.linkIndex_markAt_eq_iff_of_out ho).1 rfl
  rw [hd] at h3
  obtain ⟨t, ht, e, -⟩ := h3.exists_right (h.right_mem m).2 (Or.inr (hb m).2)
  rcases ht.2.lt_or_eq with h4 | rfl
  · have h5 := (h.mem_Ioo_of_mark hb hn ⟨(h.right_mem m).1.trans ht.1, h4⟩ e).1.2
    exact absurd h5 ht.1.not_gt
  · exact e

/-- The mark next to the first dart of a strand is its start. -/
theorem markAt_eq_left {d : X.1.Dart} {m : κ}
    (hd : dartPoint F (.inl d) = circlePoint (i m) (u m)) (ho : X.2.out d = false) :
    circlePoint (i m) (a m) = M.mark (M.linkIndex (M.linkMarking.markAt d)) := by
  have h3 := (M.linkIndex_markAt_eq_iff_of_not_out ho).1 rfl
  rw [hd] at h3
  obtain ⟨t, ht, e, -⟩ := h3.exists_left (h.left_mem m).1 (Or.inr (hb m).1)
  rcases ht.1.lt_or_eq with h4 | rfl
  · have h5 := (h.mem_Ioo_of_mark hb hn ⟨h4, ht.2.trans (h.left_mem m).2⟩ e).1.1
    exact absurd h5 ht.2.not_gt
  · exact e

/-- A dart over the region next to a mark that is not over the region is at the end of a strand. -/
theorem exists_end {d : X.1.Dart} (hd : F.dartPoint d ∈ V)
    (hm : planePoint F (M.mark (M.linkIndex (M.linkMarking.markAt d))) ∉ V) : ∃ m,
      (circlePoint (i m) (a m) = M.mark (M.linkIndex (M.linkMarking.markAt d)) ∧
        dartPoint F (.inl d) = circlePoint (i m) (u m) ∧ X.2.out d = false) ∨
      circlePoint (i m) (b m) = M.mark (M.linkIndex (M.linkMarking.markAt d)) ∧
        dartPoint F (.inl d) = circlePoint (i m) (v m) ∧ X.2.out d = true := by
  have hs : ¬ IsSide F i u v d := fun ⟨m, hs⟩ => by
    obtain ⟨t, ht, e⟩ := h.exists_markAt_eq (M := M) hs
    exact hm (e ▸ h.mem_of_mem ⟨(h.left_mem m).1.trans ht.1, ht.2.trans (h.right_mem m).2⟩)
  obtain ⟨m, h3 | h3⟩ := h.exists_eq_of_mem hd <;> refine ⟨m, ?_⟩ <;> cases ho : X.2.out d
  · exact Or.inl ⟨h.markAt_eq_left hb hn h3 ho, h3, rfl⟩
  · exact absurd ⟨m, Or.inl ⟨h3, ho⟩⟩ hs
  · exact absurd ⟨m, Or.inr ⟨h3, ho⟩⟩ hs
  · exact Or.inr ⟨h.markAt_eq_right hb hn h3 ho, h3, rfl⟩

/-- The dart over the region next to a mark that is not over the region is unique. -/
theorem eq_of_markAt_eq {d d' : X.1.Dart} (hd : F.dartPoint d ∈ V) (hd' : F.dartPoint d' ∈ V)
    (hm : planePoint F (M.mark (M.linkIndex (M.linkMarking.markAt d))) ∉ V)
    (e : M.linkMarking.markAt d = M.linkMarking.markAt d') : d = d' := by
  have hl := fun m => left_mem_Icc.2 (h.lt m).le
  have hr := fun m => right_mem_Icc.2 (h.lt m).le
  obtain ⟨m, ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩⟩ := h.exists_end hb hn hd hm <;>
    obtain ⟨m', ⟨h6, h7, h8⟩ | ⟨h6, h7, h8⟩⟩ := h.exists_end hb hn hd' (e ▸ hm) <;>
    rw [← e, ← h3] at h6
  · obtain ⟨rfl, -⟩ := h.eq_of_eq (hl _) (hl _) h6
    exact dart_ext F (h4.trans h7.symm) (h5.trans h8.symm)
  · obtain ⟨rfl, h9⟩ := h.eq_of_eq (hr _) (hl _) h6
    exact absurd h9 (h.lt m').ne'
  · obtain ⟨rfl, h9⟩ := h.eq_of_eq (hl _) (hr _) h6
    exact absurd h9 (h.lt m').ne
  · obtain ⟨rfl, -⟩ := h.eq_of_eq (hr _) (hr _) h6
    exact dart_ext F (h4.trans h7.symm) (h5.trans h8.symm)

/-- There are as many marks over the region as strands. -/
theorem card_marks :
    Nat.card {y // planePoint F (M.mark (M.linkIndex y)) ∈ V} = Nat.card κ := by
  have key : ∀ m, ∃ y, ∃ t ∈ Ioo (u m) (v m), circlePoint (i m) t = M.mark (M.linkIndex y) :=
    fun m => by
      obtain ⟨d, hd, ho⟩ := exists_dartPoint_eq F
        ((h.mem_crossings_iff (h.left_mem m)).2 (Or.inl rfl)) true
      exact ⟨_, h.exists_markAt_eq (Or.inl ⟨hd, ho⟩)⟩
  choose f t ht hf using key
  have ht' : ∀ m, t m ∈ Ioo (a m) (b m) := fun m =>
    ⟨(h.left_mem m).1.trans (ht m).1, (ht m).2.trans (h.right_mem m).2⟩
  refine (Nat.card_congr (Equiv.ofBijective (fun m => (⟨f m, hf m ▸ h.mem_of_mem (ht' m)⟩ :
    {y // planePoint F (M.mark (M.linkIndex y)) ∈ V})) ⟨fun m m' e => ?_, fun ⟨y, hy⟩ => ?_⟩)).symm
  · have e : f m = f m' := congrArg Subtype.val e
    exact (h.eq_of_eq (Ioo_subset_Icc_self (ht' m)) (Ioo_subset_Icc_self (ht' m'))
      ((hf m).trans (e ▸ (hf m').symm))).1
  · obtain ⟨m, s, hs, e⟩ := h.mem_iff.1 hy
    have h3 := (h.mem_Ioo_of_mark hb hn hs e).2 _ (ht m) (Or.inr ⟨_, (hf m).symm⟩)
    exact ⟨m, Subtype.ext (M.linkIndex.injective (M.injective ((hf m).symm.trans (h3 ▸ e))))⟩

end HasFace

end FurtherTheorems.TangleCobordism
