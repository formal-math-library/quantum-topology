import Canon.Lemmas.Autonomous.Sweep.Bridge
import Canon.Lemmas.Autonomous.Sweep.Comp
import Canon.Published3.Autonomous.SweepWord

/-!
# The word of slices of a diagram

The proofs read a word of slabs off every diagram (`Autonomous.Diagram.sweep`): the sweeping line is
vertical, and passes the points of one vertical line from bottom to top.  The official relation
`IsSweepWord` is only for diagrams in general position, and describes each slice by the wires that
meet a vertical line.  For these diagrams the two words agree.

The proof compares the vertical line through a box or a turning point with the slightly tilted lines
for which the sweep has been studied.

## Main result

* `isSweepWord_iff`
-/

universe u

namespace Published3.Links.SweepWords

open Autonomous Autonomous.WordCat Autonomous.Static Filter Topology

variable {S : Signature.{u}}

/-! ### The word is determined by the diagram -/

/-- The labels of the wires that meet a vertical line are determined by the diagram. -/
theorem isCrossSection_unique {D : Diagram S} {x : ℝ} {T : Set ℝ} {ws ws' : List (S.Obj × ℤ)}
    (h : IsCrossSection D x T ws) (h' : IsCrossSection D x T ws') : ws = ws' := by
  obtain ⟨l, rfl, hl, hm⟩ := h
  obtain ⟨l', rfl, hl', hm'⟩ := h'
  rw [eq_of_pairwise_of_mem_iff (fun _ _ _ _ => lt_asymm) hl hl' fun a => (hm a).trans (hm' a).symm]

/-- The labels of the wires on one side of a point are determined by the edges. -/
theorem isFan_unique {α : Type u} {edges : List (Edge α)} {p : ℝ × ℝ} {s : ℝ}
    {ws ws' : List (α × ℤ)} (h : IsFan edges p s ws) (h' : IsFan edges p s ws') : ws = ws' := by
  obtain ⟨l, rfl, hl, h1, h2⟩ := h
  obtain ⟨l', rfl, hl', h1', h2'⟩ := h'
  refine congrArg _ (eq_of_pairwise_of_mem_iff (fun a _ b _ h3 h4 => ?_) hl hl' fun a =>
    ⟨fun ha => ?_, fun ha => ?_⟩)
  · rw [cross_comm] at h4
    linarith
  · obtain ⟨h3, e, he, h4, h5⟩ := h1 a ha
    simpa only [h5] using h2' e he a.1 h4 h3
  · obtain ⟨h3, e, he, h4, h5⟩ := h1' a ha
    simpa only [h5] using h2 e he a.1 h4 h3

/-- Only one slice is seen at a point. -/
theorem isSliceAt_unique {D : Diagram S} {p : ℝ × ℝ} {s s' : Slab (wireSig S)}
    (h : IsSliceAt D p s) (h' : IsSliceAt D p s') : s = s' := by
  obtain ⟨σ, g, τ⟩ := s
  obtain ⟨σ', g', τ'⟩ := s'
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  obtain rfl := isCrossSection_unique h1 h1'
  obtain rfl := isCrossSection_unique h2 h2'
  have e3 : g.dom = g'.dom := isFan_unique h3 h3'
  have e4 : g.cod = g'.cod := isFan_unique h4 h4'
  have e5 f : g = .box f ↔ g' = .box f := (h5 f).symm.trans (h5' f)
  congr 1
  rcases g with f | x | x
  · exact ((e5 f).1 rfl).symm
  · rcases g' with f | y | y
    · exact (e5 f).2 rfl
    · exact congrArg _ (List.cons.inj e4).1
    · cases e4
  · rcases g' with f | y | y
    · exact (e5 f).2 rfl
    · cases e3
    · exact congrArg _ (List.cons.inj (List.cons.inj e3).2).1

/-! ### The wires on a vertical line -/

/-- The direction of a piece of wire that is not vertical. -/
theorem src_lt_tgt_iff {D : Diagram S} {e : Edge S.Obj} (he : e ∈ D.edges)
    (hv : e.src.1 ≠ e.tgt.1) : e.src.1 < e.tgt.1 ↔ Even e.num := by
  have h := D.edge_runs e he
  simp only [Runs, Forward, Prod.fst_sub, sub_pos, neg_sub, sub_eq_zero, hv,
    hv.symm, false_and, or_false] at h
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact iff_of_true h' h
  · exact iff_of_false h'.not_gt (Int.not_even_iff_odd.2 h)

/-- At a point of a wire that is neither a box nor a turning point, one edge comes from the left and
one edge goes to the right, and they have the same label. -/
theorem exists_left_right {D : Diagram S} {q : ℝ × ℝ} (h1 : D.left < q.1) (h2 : q.1 < D.right)
    (hq : q ∉ D.events) (hv : ∀ e ∈ D.edges, e.EndsAt q → e.src.1 ≠ e.tgt.1)
    (hw : ∃ e ∈ D.edges, e.EndsAt q) :
    ∃ e ∈ D.edges, ∃ f ∈ D.edges, ∃ a b, e.Joins q a ∧ a.1 < q.1 ∧ f.Joins q b ∧ q.1 < b.1 ∧
      e.label = f.label ∧ ∀ g ∈ D.edges, g.EndsAt q → g = e ∨ g = f := by
  rw [D.mem_events, not_or] at hq
  have hin : ¬ D.cfg.IsIn q := fun h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact lt_irrefl _ h1
  have hout : ¬ D.cfg.IsOut q := fun h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact lt_irrefl _ h2
  obtain ⟨e, he, f, hf, hq', rfl, hobj, -, hu, hu'⟩ :=
    exists_joint D.cfg_valid ⟨Or.inl hw, hin, hout⟩ hq.1
  have hnum : e.num = f.num := by_contra fun h => hq.2 ⟨hq.1, e, he, f, hf, hq', rfl, h⟩
  have hlab : e.label = f.label := Prod.ext hobj.symm hnum
  have hve := hv e he (Or.inr hq')
  have hvf := hv f hf (Or.inl rfl)
  have hle := src_lt_tgt_iff he hve
  have hlf := src_lt_tgt_iff hf hvf
  rw [hq'] at hve hle
  rw [hnum, ← hlf] at hle
  rcases lt_or_gt_of_ne hve with h | h
  · exact ⟨e, he, f, hf, e.src, f.tgt, Or.inr ⟨rfl, hq'⟩, h, Or.inl ⟨rfl, rfl⟩, hle.1 h, hlab,
      fun g hg h => h.symm.imp (hu g hg) (hu' g hg)⟩
  · exact ⟨f, hf, e, he, f.tgt, e.src, Or.inl ⟨rfl, rfl⟩,
      lt_of_le_of_ne (not_lt.1 fun h' => h.not_gt (hle.2 h')) hvf.symm, Or.inr ⟨rfl, hq'⟩, h,
      hlab.symm, fun g hg h => h.imp (hu' g hg) (hu g hg)⟩

/-- An edge spans a point when one of its ends is passed before the point and one after it. -/
theorem spans_iff_of_joins {α : Type u} {δ : ℝ} {e : Edge α} {p a b : ℝ × ℝ} (h : e.Joins a b) :
    e.Spans δ p ↔ (Before δ a p ∧ Before δ p b) ∨ (Before δ b p ∧ Before δ p a) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact or_comm

/-- A point of an edge that is not vertical has the height of the edge at its abscissa. -/
theorem hgt_eq_of_mem_segment {α : Type u} {e : Edge α} (hv : e.src.1 ≠ e.tgt.1) {x y : ℝ}
    (h : (x, y) ∈ segment ℝ e.src e.tgt) : hgt 0 x e = y := by
  obtain ⟨t, -, -, rfl, rfl⟩ := mem_segment_iff_exists.1 h
  have h' : e.tgt.1 - e.src.1 ≠ 0 := sub_ne_zero.2 hv.symm
  simp only [hgt, lineHgt, lev_zero, add_sub_cancel_left]
  rw [mul_div_cancel_right₀ _ h']

/-- An edge that meets the vertical line of a point ends there or spans the point. -/
theorem endsAt_or_spans {α : Type u} {e : Edge α} {p : ℝ × ℝ} {y : ℝ} (hv : e.src.1 ≠ e.tgt.1)
    (h : (p.1, y) ∈ segment ℝ e.src e.tgt) : e.EndsAt (p.1, y) ∨ e.Spans 0 p := by
  obtain ⟨t, h0, h1, hx, hy⟩ := mem_segment_iff_exists.1 h
  rcases h0.eq_or_lt with rfl | h0
  · exact Or.inl (Or.inl (Prod.ext (by simpa using hx.symm) (by simpa using hy.symm)))
  rcases h1.eq_or_lt with rfl | h1
  · exact Or.inl (Or.inr (Prod.ext (by simpa using hx.symm) (by simpa using hy.symm)))
  simp only [Edge.Spans, before_zero]
  refine Or.inr ?_
  dsimp only at hx
  rcases lt_or_gt_of_ne hv with h | h
  · exact Or.inl ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
  · exact Or.inr ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩

/-- The strands after the first slab of a word that is given by positions and generators. -/
theorem foldState_src {T : Sig.{u}} (s : Slab T) :
    foldState s.src [(s.left.length, s.gen)] = s.tgt := by
  have h : s.src.drop (s.left.length + s.gen.dom.length) = s.right := by
    rw [Slab.src, ← List.append_assoc, ← List.length_append, List.drop_left]
  rw [foldState, foldState, h, Slab.src, List.take_left]
  rfl

section Tilt

variable {D : Diagram S} {p : ℝ × ℝ} {δ c' c : ℝ}

/-- An event of a diagram is an inner vertex. -/
theorem isInner_of_mem_events (hp : p ∈ D.events) : D.cfg.IsInner p :=
  isInner_of_genAt_isSome D.cfg_valid (Autonomous.mem_events.1 hp)

/-- The edges of a cut next to an event that do not end there are those that span it. -/
theorem crosses_and_hgt_ne_iff (hval : D.cfg.Valid δ Edge.num) (hgen : D.cfg.Generic δ)
    (hS : Strip D.cfg δ p c' c) {e : Edge S.Obj} (he : e ∈ D.edges) :
    Crosses δ c' e ∧ hgt δ (lev δ p) e ≠ p.2 ↔ e.Spans δ p := by
  have hb {q} (hq : D.cfg.IsVertex q) := before_iff_of_isInner hval hgen hS.inner hq
  constructor
  · rintro ⟨h, hne⟩
    obtain ⟨a, b, hj, ha, hb'⟩ := h.exists_joins
    have hbv := isVertex_of_endsAt (C := D.cfg) he (endsAt_of_joins (joins_symm hj))
    refine (spans_iff_of_joins hj).2 (Or.inl ⟨Or.inl (ha.trans hS.lt_left), Or.inl ?_⟩)
    have hbp : b ≠ p := fun h => hne (h ▸ hgt_of_endsAt (endsAt_of_joins (joins_symm hj))
      (lev_src_ne_lev_tgt hval hgen he))
    exact hS.lt_right.trans ((hS.sep b hbv hbp).resolve_left hb'.not_gt)
  · intro h
    obtain ⟨a, b, hj, ha, hb'⟩ : ∃ a b, e.Joins a b ∧ Before δ a p ∧ Before δ p b :=
      h.elim (fun h => ⟨_, _, joins_src_tgt e, h⟩) fun h => ⟨_, _, joins_tgt_src e, h⟩
    have hav := isVertex_of_endsAt (C := D.cfg) he (endsAt_of_joins hj)
    have hbv := isVertex_of_endsAt (C := D.cfg) he (endsAt_of_joins (joins_symm hj))
    rw [(hb hav).1] at ha
    rw [(hb hbv).2] at hb'
    have hac := (hS.sep a hav fun h => ha.ne (h ▸ rfl)).resolve_right
      fun h => (ha.trans hS.lt_right).not_gt h
    refine ⟨crosses_of_joins hj hac (hS.lt_left.trans hb'), fun hh => ?_⟩
    have hm := mem_segment_lineHgt (lev_src_ne_lev_tgt hval hgen he)
      (mem_uIcc_of_joins hj ha.le hb'.le)
    have hm' : p ∈ segment ℝ e.src e.tgt := by
      rw [show lineHgt δ (lev δ p) e.src e.tgt = p.2 from hh] at hm
      simpa [lev] using hm
    rcases eq_or_eq_of_joins hj (endsAt_of_mem_segment hval hS.inner.1 he hm') with h | h
    · exact ha.ne (h ▸ rfl)
    · exact hb'.ne (h ▸ rfl)

/-- An edge that spans an event whose vertical line contains no edge is not vertical. -/
theorem fst_ne_of_spans (hpv : ∀ e ∈ D.edges, e.src.1 = e.tgt.1 → e.src.1 ≠ p.1) {e : Edge S.Obj}
    (he : e ∈ D.edges) (h : e.Spans 0 p) : e.src.1 ≠ e.tgt.1 := fun hv => by
  refine hpv e he hv ?_
  simp only [Edge.Spans, before_zero] at h
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases h with h | h <;> rcases h' with h' | h' <;> linarith

/-- Two vertices on different vertical lines are on the same sides of each other for all small
tilts. -/
theorem exists_lev_sub_eq
    (hbef : ∀ u w, D.cfg.IsVertex u → D.cfg.IsVertex w → (Before δ u w ↔ Before 0 u w))
    {u w : ℝ × ℝ} (hu : D.cfg.IsVertex u) (hw : D.cfg.IsVertex w) (h : u.1 ≠ w.1)
    (hl : lev δ u ≠ lev δ w) : ∃ r > 0, lev δ w - lev δ u = r * (w.1 - u.1) := by
  refine ⟨(lev δ w - lev δ u) / (w.1 - u.1), ?_, (div_mul_cancel₀ _ (sub_ne_zero.2 h.symm)).symm⟩
  rcases lt_or_gt_of_ne h with h | h
  · have h' := (hbef u w hu hw).2 (Or.inl (by simpa only [lev_zero] using h))
    exact div_pos (sub_pos.2 (h'.resolve_right fun h => hl h.1)) (sub_pos.2 h)
  · have h' := (hbef w u hw hu).2 (Or.inl (by simpa only [lev_zero] using h))
    exact div_pos_of_neg_of_neg (sub_neg.2 (h'.resolve_right fun h => hl h.1.symm)) (sub_neg.2 h)

/-- The side of an event on which an edge spans it does not depend on the tilt. -/
theorem exists_sub_hgt_eq (hval : D.cfg.Valid δ Edge.num) (hgen : D.cfg.Generic δ)
    (hbef : ∀ u w, D.cfg.IsVertex u → D.cfg.IsVertex w → (Before δ u w ↔ Before 0 u w))
    (hpv : ∀ e ∈ D.edges, e.src.1 = e.tgt.1 → e.src.1 ≠ p.1) {e : Edge S.Obj} (he : e ∈ D.edges)
    (h : e.Spans 0 p) : ∃ r > 0, p.2 - hgt 0 p.1 e = r * (p.2 - hgt δ (lev δ p) e) := by
  have hv := fst_ne_of_spans hpv he h
  have hl := lev_src_ne_lev_tgt hval hgen he
  obtain ⟨r, hr, h'⟩ := exists_lev_sub_eq hbef (isVertex_of_endsAt (C := D.cfg) he (Or.inl rfl))
    (isVertex_of_endsAt (C := D.cfg) he (Or.inr rfl)) hv hl
  have h1 := cross_eq_mul hl p
  rw [cross_eq_mul (δ := 0) (by simpa only [lev_zero] using hv) p, h'] at h1
  simp only [lev_zero] at h1
  refine ⟨r, hr, mul_left_cancel₀ (sub_ne_zero.2 hv.symm) (h1.trans ?_)⟩
  rw [mul_assoc, mul_left_comm]
  rfl

open Classical in
/-- **The wires above and below an event.**  They are the edges of a cut next to the event for
slightly tilted lines, in the same order. -/
theorem isCrossSection_cut (hp : p ∈ D.events) (hpe : ∀ q ∈ D.events, q.1 = p.1 → q = p)
    (hpv : ∀ e ∈ D.edges, e.src.1 = e.tgt.1 → e.src.1 ≠ p.1) (hval : D.cfg.Valid δ Edge.num)
    (hgen : D.cfg.Generic δ)
    (hbef : ∀ u w, D.cfg.IsVertex u → D.cfg.IsVertex w → (Before δ u w ↔ Before 0 u w))
    (hord : ∀ e ∈ D.edges, ∀ f ∈ D.edges, e.src.1 ≠ e.tgt.1 → f.src.1 ≠ f.tgt.1 →
      hgt 0 p.1 f < hgt 0 p.1 e → hgt δ (lev δ p) f < hgt δ (lev δ p) e)
    (hS : Strip D.cfg δ p c' c) {l : List (Edge S.Obj)} (hl : IsCut D.cfg δ c' l) {T : Set ℝ}
    (hT : T = Set.Ioi p.2 ∨ T = Set.Iio p.2) :
    IsCrossSection D p.1 T ((l.filter fun e => hgt δ (lev δ p) e ∈ T).map (lab Edge.num)) := by
  have hpV := hS.inner.1
  have hp1 := D.left_lt_and_lt_right_of_mem_events hp
  have hpT : p.2 ∉ T := by rcases hT with rfl | rfl <;> simp
  -- the edges of the cut
  have hspan {e : Edge S.Obj} (he : e ∈ D.edges) : e.Spans δ p ↔ e.Spans 0 p := by
    have hsv := isVertex_of_endsAt (C := D.cfg) he (Or.inl rfl)
    have htv := isVertex_of_endsAt (C := D.cfg) he (Or.inr rfl)
    simp only [Edge.Spans, hbef _ _ hsv hpV, hbef _ _ hpV htv, hbef _ _ htv hpV, hbef _ _ hpV hsv]
  have hside {e : Edge S.Obj} (he : e ∈ D.edges) (h : e.Spans 0 p) :
      hgt δ (lev δ p) e ∈ T ↔ hgt 0 p.1 e ∈ T := by
    obtain ⟨r, hr, h⟩ := exists_sub_hgt_eq hval hgen hbef hpv he h
    rcases hT with rfl | rfl
    · rw [Set.mem_Ioi, Set.mem_Ioi, ← sub_neg, ← sub_neg (a := p.2), h]
      exact ⟨fun h => mul_neg_of_pos_of_neg hr h, fun h => neg_of_mul_neg_right h hr.le⟩
    · rw [Set.mem_Iio, Set.mem_Iio, ← sub_pos, ← sub_pos (b := hgt 0 p.1 e), h]
      exact (mul_pos_iff_of_pos_left hr).symm
  have hmem (e : Edge S.Obj) : e ∈ l.filter (fun e => hgt δ (lev δ p) e ∈ T) ↔
      e ∈ D.edges ∧ e.Spans 0 p ∧ hgt 0 p.1 e ∈ T := by
    rw [List.mem_filter, hl.2, decide_eq_true_iff]
    constructor
    · rintro ⟨⟨he, hc⟩, hT'⟩
      have hne : hgt δ (lev δ p) e ≠ p.2 := fun h => hpT (h ▸ hT')
      have h := (hspan he).1 ((crosses_and_hgt_ne_iff hval hgen hS he).1 ⟨hc, hne⟩)
      exact ⟨he, h, (hside he h).1 hT'⟩
    · rintro ⟨he, h, hT'⟩
      exact ⟨⟨he, ((crosses_and_hgt_ne_iff hval hgen hS he).2 ((hspan he).2 h)).1⟩,
        (hside he h).2 hT'⟩
  -- the points of the vertical line where two edges meet
  have hjoint {y : ℝ} (hy : y ∈ T) (hw : ∃ e ∈ D.edges, e.EndsAt (p.1, y)) :
      ∃ e ∈ D.edges, e.Spans 0 p ∧ hgt 0 p.1 e = y ∧ ∀ g ∈ D.edges, g.EndsAt (p.1, y) →
        g.label = e.label ∧ (g.Spans 0 p → g = e) := by
    have hq : (p.1, y) ∉ D.events := fun h => hpT (congrArg Prod.snd (hpe _ h rfl) ▸ hy)
    have hv : ∀ e ∈ D.edges, e.EndsAt (p.1, y) → e.src.1 ≠ e.tgt.1 := fun e he h hv => by
      refine hpv e he hv ?_
      rcases h with h | h
      · rw [h]
      · rw [hv, h]
    obtain ⟨e, he, f, hf, a, b, hea, ha, hfb, hb, hlab, hu⟩ :=
      exists_left_right (q := (p.1, y)) hp1.1 hp1.2 hq hv hw
    have hsa := spans_iff_of_joins (δ := 0) (p := p) hea
    have hsb := spans_iff_of_joins (δ := 0) (p := p) hfb
    have hpa : Before 0 a p := Or.inl (by simpa only [lev_zero] using ha)
    have hpb : Before 0 p b := Or.inl (by simpa only [lev_zero] using hb)
    have hhe := hgt_of_endsAt (δ := 0) (endsAt_of_joins hea)
      (by simpa only [lev_zero] using hv e he (endsAt_of_joins hea))
    have hhf := hgt_of_endsAt (δ := 0) (endsAt_of_joins hfb)
      (by simpa only [lev_zero] using hv f hf (endsAt_of_joins hfb))
    rw [lev_zero] at hhe hhf
    rcases hT with rfl | rfl
    · have hpq : Before 0 p (p.1, y) := before_zero.2 (Or.inr ⟨rfl, hy⟩)
      refine ⟨e, he, hsa.2 (Or.inr ⟨hpa, hpq⟩), hhe, fun g hg h => ?_⟩
      rcases hu g hg h with rfl | rfl
      · exact ⟨rfl, fun _ => rfl⟩
      · refine ⟨hlab.symm, fun h => ?_⟩
        rcases hsb.1 h with h | h
        · exact (hpq.asymm h.1).elim
        · exact (hpb.asymm h.1).elim
    · have hpq : Before 0 (p.1, y) p := before_zero.2 (Or.inr ⟨rfl, hy⟩)
      refine ⟨f, hf, hsb.2 (Or.inl ⟨hpq, hpb⟩), hhf, fun g hg h => ?_⟩
      rcases hu g hg h with rfl | rfl
      · refine ⟨hlab, fun h => ?_⟩
        rcases hsa.1 h with h | h
        · exact (hpa.asymm h.2).elim
        · exact (hpq.asymm h.2).elim
      · exact ⟨rfl, fun _ => rfl⟩
  have hseg {e : Edge S.Obj} (he : e ∈ D.edges) (h : e.Spans 0 p) :
      (p.1, hgt 0 p.1 e) ∈ segment ℝ e.src e.tgt := by
    have hv := fst_ne_of_spans hpv he h
    have h' : p.1 ∈ Set.uIcc (lev 0 e.src) (lev 0 e.tgt) := by
      simp only [Edge.Spans, before_zero] at h
      rw [lev_zero, lev_zero, Set.mem_uIcc]
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl ⟨h.elim le_of_lt fun h => h.1.le, h'.elim le_of_lt fun h => h.1.le⟩
      · exact Or.inr ⟨h.elim le_of_lt fun h => h.1.le, h'.elim le_of_lt fun h => h.1.le⟩
    have := mem_segment_lineHgt (by simpa only [lev_zero] using hv) h'
    rwa [zero_mul, sub_zero] at this
  refine ⟨(l.filter fun e => hgt δ (lev δ p) e ∈ T).map fun e => (hgt 0 p.1 e, lab Edge.num e),
    List.map_map, ?_, fun a => ?_⟩
  · rw [List.pairwise_map]
    refine (hl.1.sublist List.filter_sublist).imp_of_mem fun {e f} he' hf' hef => ?_
    obtain ⟨he, hse, hTe⟩ := (hmem e).1 he'
    obtain ⟨hf, hsf, hTf⟩ := (hmem f).1 hf'
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => ?_
    · refine (hS.hgt_le hval hgen ⟨le_rfl, (hS.lt_left.trans hS.lt_right).le⟩ he hf
        ((hl.2 e).1 (List.mem_filter.1 he').1).2 ((hl.2 f).1 (List.mem_filter.1 hf').1).2
          hef).not_gt ?_
      exact hord f hf e he (fst_ne_of_spans hpv hf hsf) (fst_ne_of_spans hpv he hse) h
    · have hne : e ≠ f := fun h => hef.ne (h ▸ rfl)
      have h' := D.planar e he f hf hne _ (hseg he hse)
        (by simpa only [show hgt 0 p.1 f = hgt 0 p.1 e from h] using hseg hf hsf)
      obtain ⟨g, -, -, -, hg⟩ := hjoint hTe ⟨e, he, h'.1⟩
      exact hne (((hg e he h'.1).2 hse).trans ((hg f hf h'.2).2 hsf).symm)
  · rw [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨he, hse, hTe⟩ := (hmem e).1 he
      exact ⟨hTe, e, he, rfl, hseg he hse⟩
    · rintro ⟨hT', e, he, hlab, hm⟩
      have hv : e.src.1 ≠ e.tgt.1 := fun hv => by
        obtain ⟨t, -, -, hx, -⟩ := mem_segment_iff_exists.1 hm
        rw [hv, sub_self, mul_zero, add_zero] at hx
        exact hpv e he hv (hv.trans hx.symm)
      rcases endsAt_or_spans hv hm with h | h
      · obtain ⟨g, hg, hsg, hy, hu⟩ := hjoint hT' ⟨e, he, h⟩
        exact ⟨g, (hmem g).2 ⟨hg, hsg, hy ▸ hT'⟩, Prod.ext hy ((hu e he h).1.symm.trans hlab)⟩
      · have hy := hgt_eq_of_mem_segment hv hm
        exact ⟨e, (hmem e).2 ⟨he, h, hy ▸ hT'⟩, Prod.ext hy hlab⟩

/-- The wires at an event are the same for slightly tilted lines. -/
theorem isFan_of_isFanAt (hp : D.cfg.IsVertex p)
    (hpv : ∀ e ∈ D.edges, e.src.1 = e.tgt.1 → e.src.1 ≠ p.1) (hval : D.cfg.Valid δ Edge.num)
    (hgen : D.cfg.Generic δ)
    (hbef : ∀ u w, D.cfg.IsVertex u → D.cfg.IsVertex w → (Before δ u w ↔ Before 0 u w)) {r : ℝ}
    {ws : List (S.Obj × ℤ)} (h : IsFanAt δ Edge.num D.edges p r ws) : IsFan D.edges p r ws := by
  have key : ∀ e ∈ D.edges, ∀ q, e.Joins p q →
      (0 < r * lev δ (q - p) ↔ 0 < r * (q.1 - p.1)) := fun e he q hj => by
    have hne : p.1 ≠ q.1 := fun h => by
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpv e he (by rw [h1, h2, h]) (by rw [h1])
      · exact hpv e he (by rw [h1, h2, h]) (by rw [h1, h])
    obtain ⟨t, ht, h⟩ := exists_lev_sub_eq hbef hp
      (isVertex_of_endsAt (C := D.cfg) he (endsAt_of_joins (joins_symm hj))) hne
      (lev_ne_of_joins hval hgen he hj)
    rw [lev_sub, h, mul_left_comm, mul_pos_iff_of_pos_left ht]
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  refine ⟨l, h1, h2, fun x hx => ?_, fun e he q hj hq => h4 e he q hj ((key e he q hj).2 hq)⟩
  obtain ⟨h5, e, he, hj, h6⟩ := h3 x hx
  exact ⟨(key e he x.1 hj).1 h5, e, he, hj, h6⟩

open Classical in
/-- The slab that is seen at an event with the generator `g`, on the cut `l`. -/
noncomputable def slabAt (δ : ℝ) (p : ℝ × ℝ) (l : List (Edge S.Obj)) (g : Gen S.wordSig) :
    Slab S.wordSig where
  left := (l.filter fun e => p.2 < hgt δ (lev δ p) e).map (lab Edge.num)
  gen := g
  right := (l.filter fun e => hgt δ (lev δ p) e < p.2).map (lab Edge.num)

open Classical in
/-- The wires of a cut next to an event are those above it, the inputs of its generator and those
below it. -/
theorem src_slabAt (hval : D.cfg.Valid δ Edge.num) (hgen : D.cfg.Generic δ)
    (hS : Strip D.cfg δ p c' c) {l : List (Edge S.Obj)} (hl : IsCut D.cfg δ c' l)
    {g : Gen S.wordSig} (hg : D.genAt p = some g) :
    l.map (lab Edge.num) = (slabAt δ p l g).src ∧
      (slabAt δ p l g).left.length = Autonomous.above δ D.edges p := by
  have hc : c' ∈ Set.Icc c' c := ⟨le_rfl, (hS.lt_left.trans hS.lt_right).le⟩
  constructor
  · have h := eq_filter_append_of_pairwise (fun e => hgt δ (lev δ p) e) p.2
      (hl.1.imp_of_mem fun {e f} he hf hef => hS.hgt_le hval hgen hc ((hl.2 e).1 he).1
        ((hl.2 f).1 hf).1 ((hl.2 e).1 he).2 ((hl.2 f).1 hf).2 hef)
    obtain ⟨ws, ws', h1, -, h2, -⟩ := exists_fans hval hgen hS.inner
    have h3 := hl.map_lab_of_isFanAt hval hgen hS.inner (Or.inr rfl)
      (by linarith [hS.lt_left]) (fun q hq hql => ?_) h1
    · refine (congrArg (List.map (lab Edge.num)) h).trans ?_
      rw [List.map_append, List.map_append, h3, (h2 g hg).1]
      rfl
    · rcases hS.sep q hq (fun h => by rw [h] at hql; linarith) with h | h
      · linarith
      · linarith [hS.lt_right]
  · refine (List.length_map _).trans ?_
    refine length_eq_countP (hl.nodup.filter _) hval.edges_nodup fun e => ?_
    rw [List.mem_filter, hl.2, decide_eq_true_iff, decide_eq_true_iff, and_assoc]
    exact and_congr_right fun he => (hS.passesAbove_iff hval hgen he).symm

/-- The slab at an event of a diagram in general position is the slice that is seen there. -/
theorem isSliceAt_slabAt (hp : p ∈ D.events) (hpe : ∀ q ∈ D.events, q.1 = p.1 → q = p)
    (hpv : ∀ e ∈ D.edges, e.src.1 = e.tgt.1 → e.src.1 ≠ p.1) (hval : D.cfg.Valid δ Edge.num)
    (hgen : D.cfg.Generic δ)
    (hbef : ∀ u w, D.cfg.IsVertex u → D.cfg.IsVertex w → (Before δ u w ↔ Before 0 u w))
    (hord : ∀ e ∈ D.edges, ∀ f ∈ D.edges, e.src.1 ≠ e.tgt.1 → f.src.1 ≠ f.tgt.1 →
      hgt 0 p.1 f < hgt 0 p.1 e → hgt δ (lev δ p) f < hgt δ (lev δ p) e)
    (hS : Strip D.cfg δ p c' c) {l : List (Edge S.Obj)} (hl : IsCut D.cfg δ c' l)
    {g : Gen S.wordSig} (hg : D.genAt p = some g) : IsSliceAt D p (slabAt δ p l g) := by
  obtain ⟨ws, ws', h1, h2, h3, -⟩ := exists_fans hval hgen hS.inner
  obtain ⟨rfl, rfl⟩ := h3 g hg
  refine ⟨?_, ?_, isFan_of_isFanAt hS.inner.1 hpv hval hgen hbef h1,
    isFan_of_isFanAt hS.inner.1 hpv hval hgen hbef h2, fun f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h := isCrossSection_cut hp hpe hpv hval hgen hbef hord hS hl (Or.inl rfl)
    simp only [Set.mem_Ioi] at h
    exact h
  · have h := isCrossSection_cut hp hpe hpv hval hgen hbef hord hS hl (Or.inr rfl)
    simp only [Set.mem_Iio] at h
    exact h
  · exact Option.some.inj (hg.symm.trans (D.genAt_box h))
  · have h' : g = .box f := h
    rcases (D.mem_events p).1 hp with h | h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      rw [D.genAt_box hb, h'] at hg
      cases hg
      exact hb
    · obtain ⟨x, h | h⟩ := D.genAt_turn h <;>
      · rw [h, h'] at hg
        cases hg

/-- There are sweep lines on both sides of an inner vertex without other vertices in between. -/
theorem exists_strip (hval : D.cfg.Valid δ Edge.num) (hgen : D.cfg.Generic δ)
    (hp : D.cfg.IsInner p) : ∃ c' c, Strip D.cfg δ p c' c ∧ Good D.cfg δ c' := by
  obtain ⟨V, hV⟩ := exists_finset_lev D.cfg δ
  obtain ⟨c', h1, h2⟩ := exists_between_finsets (V.filter (· < lev δ p)) {lev δ p} fun a ha b hb =>
    Finset.mem_singleton.1 hb ▸ (Finset.mem_filter.1 ha).2
  obtain ⟨c, h3, h4⟩ := exists_between_finsets {lev δ p} (V.filter (lev δ p < ·)) fun a ha b hb =>
    Finset.mem_singleton.1 ha ▸ (Finset.mem_filter.1 hb).2
  replace h1 q (hq : D.cfg.IsVertex q) (h : lev δ q < lev δ p) : lev δ q < c' :=
    h1 _ (Finset.mem_filter.2 ⟨hV q hq, h⟩)
  replace h2 := h2 _ (Finset.mem_singleton_self _)
  refine ⟨c', c, ⟨hp, h2, h3 _ (Finset.mem_singleton_self _), fun q hq hqp => ?_⟩,
    fun x hx => ?_, fun x hx => ?_, fun q hq => ?_⟩
  · exact (lt_or_gt_of_ne (lev_ne_of_isInner hval hgen hp hq hqp)).imp (h1 q hq) fun h =>
      h4 _ (Finset.mem_filter.2 ⟨hV q hq, h⟩)
  · obtain ⟨e, he, hex, -⟩ := hval.ins_edge x hx
    exact h1 _ (isVertex_of_endsAt he hex)
      (lev_lt_of_isIn hval (List.mem_map_of_mem hx) hp.1 hp.2.1)
  · exact h2.trans (lev_lt_of_isOut hval (List.mem_map_of_mem hx) hp.1 hp.2.2)
  · rcases lt_or_ge (lev δ q) (lev δ p) with h | h
    · exact (h1 q hq.1 h).ne
    · exact (h2.trans_le h).ne'

/-- Slightly tilted sweep lines meet the events of a diagram in general position in the same
order. -/
theorem events_eq (hpe : D.events.Pairwise fun p q => p.1 < q.1)
    (hbef : ∀ u w, D.cfg.IsVertex u → D.cfg.IsVertex w → (Before δ u w ↔ Before 0 u w)) :
    Autonomous.events δ Edge.num D.edges D.boxes = D.events :=
  events_eq_of (hpe.imp_of_mem fun hq hr h => (hbef _ _ (isInner_of_mem_events hq).1
    (isInner_of_mem_events hr).1).2 (Or.inl (by simpa only [lev_zero] using h)))
      fun _ => Autonomous.mem_events

/-- **The slabs of the sweep.**  For a diagram in general position they are the slices that are seen
at the events. -/
theorem forall₂_isSliceAt (hpe : D.events.Pairwise fun p q => p.1 < q.1)
    (hpv : ∀ e ∈ D.edges, e.src.1 = e.tgt.1 → ∀ p ∈ D.events, e.src.1 ≠ p.1)
    (hval : D.cfg.Valid δ Edge.num) (hgen : D.cfg.Generic δ)
    (hbef : ∀ u w, D.cfg.IsVertex u → D.cfg.IsVertex w → (Before δ u w ↔ Before 0 u w))
    (hord : ∀ p ∈ D.events, ∀ e ∈ D.edges, ∀ f ∈ D.edges, e.src.1 ≠ e.tgt.1 → f.src.1 ≠ f.tgt.1 →
      hgt 0 p.1 f < hgt 0 p.1 e → hgt δ (lev δ p) f < hgt δ (lev δ p) e)
    {X : List S.wordSig.Label} (hX : D.cfg.dom = X) (l₁ l₂ : List (ℝ × ℝ))
    (h : D.events = l₁ ++ l₂) (w : List (Slab S.wordSig))
    (hw : foldWord (foldState X (skelOf δ Edge.num D.edges D.boxes l₁))
      (skelOf δ Edge.num D.edges D.boxes l₂) = w) : List.Forall₂ (IsSliceAt D) l₂ w := by
  have hI {q} (hq : q ∈ D.events) := isInner_of_mem_events hq
  have hlev {q r} (hq : q ∈ D.events) (hr : r ∈ D.events) (h : q.1 < r.1) : lev δ q < lev δ r :=
    (before_iff_of_isInner hval hgen (hI hr) (hI hq).1).1.1
      ((hbef q r (hI hq).1 (hI hr).1).2 (Or.inl (by simpa only [lev_zero] using h)))
  have hev := events_eq hpe hbef
  induction l₂ generalizing l₁ w with
  | nil => exact hw ▸ .nil
  | cons p l₂ ih =>
    have hp : p ∈ D.events := h ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (Autonomous.mem_events.1 hp)
    obtain ⟨c', c, hS, hgood⟩ := exists_strip hval hgen (hI hp)
    obtain ⟨l, hl⟩ := exists_isCut hval hgen c'
    have hpe' : ∀ q ∈ D.events, q.1 = p.1 → q = p := fun q hq h => by_contra fun hne =>
      (pairwise_or hpe hq hp hne).elim (fun h' => h'.ne h) fun h' => h'.ne' h
    have hfil : ((Autonomous.events δ Edge.num D.edges D.boxes).filter fun q => lev δ q < c') =
        l₁ := by
      obtain ⟨-, h2, h3⟩ := List.pairwise_append.1 (h ▸ hpe)
      rw [hev, h, List.filter_append, List.filter_eq_self.2 fun q hq => ?_,
        List.filter_eq_nil_iff.2 fun q hq => ?_, List.append_nil]
      · rw [decide_eq_true_iff]
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hS.lt_left.not_gt
        · exact (hS.lt_left.trans (hlev hp (h ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
            ((List.pairwise_cons.1 h2).1 q hq))).not_gt
      · have hq' : q ∈ D.events := h ▸ List.mem_append_left _ hq
        have h4 := hlev hq' hp (h3 q hq p List.mem_cons_self)
        exact decide_eq_true ((hS.sep q (hI hq').1 fun h => h4.ne (h ▸ rfl)).resolve_right
          (h4.trans hS.lt_right).not_gt)
    obtain ⟨hsrc, hlen⟩ := src_slabAt hval hgen hS hl hg
    have hstate : foldState X (skelOf δ Edge.num D.edges D.boxes l₁) = (slabAt δ p l g).src := by
      rw [← hX, ← hfil]
      exact (isPath_of_good hval hgen c' hgood l hl).foldState_eq.trans hsrc
    have hsk : skelOf δ Edge.num D.edges D.boxes (p :: l₂) =
        ((slabAt δ p l g).left.length, (slabAt δ p l g).gen) ::
          skelOf δ Edge.num D.edges D.boxes l₂ := by
      rw [hlen]
      exact List.filterMap_cons_some (by rw [hg]; rfl)
    rw [hsk, hstate] at hw
    obtain rfl := (foldWord_cons_append _ _ _ _).symm.trans hw
    refine .cons (isSliceAt_slabAt hp hpe' (fun e he hv => hpv e he hv p hp) hval hgen hbef
      (hord p hp) hS hl hg) (ih (l₁ ++ [p]) (by rw [h, List.append_assoc]; rfl) _ ?_)
    rw [skelOf_append_singleton l₁ hg, foldState_append, hstate, ← hlen]
    exact congrArg (foldWord · _) (foldState_src (slabAt δ p l g))

end Tilt

/-- A configuration has finitely many vertices. -/
theorem finite_isVertex (C : Cfg S) : {p | C.IsVertex p}.Finite := by
  refine (List.finite_toSet (C.edges.map Edge.src ++ C.edges.map Edge.tgt ++
    C.boxes.map Prod.fst)).subset ?_
  rintro p (⟨e, he, rfl | rfl⟩ | hp)
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))
  · exact List.mem_append_right _ hp

/-- Slightly tilted sweep lines keep the order of the heights of two edges. -/
theorem eventually_hgt_lt {α : Type u} {e f : Edge α} {p : ℝ × ℝ} (he : e.src.1 ≠ e.tgt.1)
    (hf : f.src.1 ≠ f.tgt.1) (h : hgt 0 p.1 f < hgt 0 p.1 e) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), hgt δ (lev δ p) f < hgt δ (lev δ p) e := by
  have key {e : Edge α} (he : e.src.1 ≠ e.tgt.1) :
      ContinuousAt (fun δ => hgt δ (lev δ p) e) 0 := by
    have h : (e.tgt.1 + 0 * e.tgt.2) - (e.src.1 + 0 * e.src.2) ≠ 0 := by
      simpa [sub_eq_zero] using he.symm
    simp only [hgt, lineHgt, lev]
    fun_prop (disch := exact h)
  exact (key hf).eventually_lt (key he) (by simpa only [lev_zero] using h)

/-- The vertical line of a point contains no edge if finitely many wires meet it above and below the
point. -/
theorem fst_ne_of_isCrossSection {D : Diagram S} {p : ℝ × ℝ} {ws ws' : List (S.Obj × ℤ)}
    (h : IsCrossSection D p.1 (Set.Ioi p.2) ws) (h' : IsCrossSection D p.1 (Set.Iio p.2) ws')
    {e : Edge S.Obj} (he : e ∈ D.edges) (hv : e.src.1 = e.tgt.1) : e.src.1 ≠ p.1 := fun hp => by
  obtain ⟨l, -, -, hl⟩ := h
  obtain ⟨l', -, -, hl'⟩ := h'
  have hne : e.tgt.2 - e.src.2 ≠ 0 := fun h =>
    D.edge_ne e he (Prod.ext hv (sub_eq_zero.1 h).symm)
  refine Set.Icc_infinite (zero_lt_one' ℝ) (Set.Finite.of_injOn
    (f := fun t => e.src.2 + t * (e.tgt.2 - e.src.2)) (fun t ht => ?_)
    (fun t _ t' _ h => mul_right_cancel₀ hne (add_left_cancel h))
    (List.finite_toSet (p.2 :: (l.map Prod.fst ++ l'.map Prod.fst))))
  have hm : (p.1, e.src.2 + t * (e.tgt.2 - e.src.2)) ∈ segment ℝ e.src e.tgt :=
    mem_segment_iff_exists.2 ⟨t, ht.1, ht.2, by simp [← hv, hp], rfl⟩
  rcases lt_trichotomy (e.src.2 + t * (e.tgt.2 - e.src.2)) p.2 with h | h | h
  · exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map_of_mem (f := Prod.fst) ((hl' (_, e.label)).2 ⟨h, e, he, rfl, hm⟩)))
  · exact h ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map_of_mem (f := Prod.fst) ((hl (_, e.label)).2 ⟨h, e, he, rfl, hm⟩)))

/-- **The sweep of a diagram.**  A word is read off a diagram by a sweep exactly when it is the
sweep in the sense of the proofs and the diagram is in general position: the boxes and the turning
points lie on different vertical lines, and no edge lies on one of them. -/
theorem isSweepWord_iff (D : Diagram S) (w : List (Slab (wireSig S))) :
    IsSweepWord D w ↔ w = D.sweep ∧ (D.events.Pairwise fun p q => p.1 < q.1) ∧
      ∀ e ∈ D.edges, e.src.1 = e.tgt.1 → ∀ p ∈ D.events, e.src.1 ≠ p.1 := by
  have main (hpe : D.events.Pairwise fun p q => p.1 < q.1)
      (hpv : ∀ e ∈ D.edges, e.src.1 = e.tgt.1 → ∀ p ∈ D.events, e.src.1 ≠ p.1) :
      IsSweepWord D D.sweep := by
    have hV := finite_isVertex D.cfg
    have hbef : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ∈ {p | D.cfg.IsVertex p}, ∀ w ∈ {p | D.cfg.IsVertex p},
        (Before δ u w ↔ Before 0 u w) := (eventually_all_finite hV).2 fun u _ =>
      (eventually_all_finite hV).2 fun w _ => eventually_gt_before_iff 0 u w
    have hord : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ {p | p ∈ D.events}, ∀ e ∈ {e | e ∈ D.edges},
        ∀ f ∈ {f | f ∈ D.edges}, e.src.1 ≠ e.tgt.1 → f.src.1 ≠ f.tgt.1 →
          hgt 0 p.1 f < hgt 0 p.1 e → hgt δ (lev δ p) f < hgt δ (lev δ p) e := by
      simp only [eventually_all_finite (List.finite_toSet _), eventually_imp_distrib_left]
      exact fun p _ e _ f _ he hf h => nhdsWithin_le_nhds (eventually_hgt_lt he hf h)
    obtain ⟨δ, ⟨hval, hgen, hs, -⟩, hbef, hord⟩ := (D.eventually_tilt.and (hbef.and hord)).exists
    replace hbef u w (hu : D.cfg.IsVertex u) (hw : D.cfg.IsVertex w) := hbef u hu w hw
    refine ⟨D.events, hpe, D.mem_events, forall₂_isSliceAt hpe hpv hval hgen hbef hord
      (show D.cfg.dom = D.dom from List.map_map) [] D.events rfl _ (Eq.trans ?_ hs)⟩
    rw [sweepAt, skel_eq_skelOf, events_eq hpe hbef]
    rfl
  refine ⟨fun h => ?_, fun ⟨hw, hpe, hpv⟩ => hw ▸ main hpe hpv⟩
  have hev {ps : List (ℝ × ℝ)} (h : ps.Pairwise fun p q => p.1 < q.1)
      (h' : ∀ p, p ∈ ps ↔ p ∈ D.boxes.map Prod.fst ∨ D.IsTurn p) : ps = D.events :=
    eq_of_pairwise_before (h.imp fun h => before_zero.2 (Or.inl h)) pairwise_events fun p =>
      (h' p).trans (D.mem_events p).symm
  obtain ⟨ps, hpe, hm, hw⟩ := h
  obtain rfl := hev hpe hm
  have hpv : ∀ e ∈ D.edges, e.src.1 = e.tgt.1 → ∀ p ∈ D.events, e.src.1 ≠ p.1 :=
    fun e he hv p hp => by
      obtain ⟨i, rfl⟩ := List.get_of_mem hp
      have h := hw.get i.2 (hw.length_eq ▸ i.2)
      exact fst_ne_of_isCrossSection h.1 h.2.1 he hv
  refine ⟨?_, hpe, hpv⟩
  obtain ⟨ps, hpe', hm', hw'⟩ := main hpe hpv
  obtain rfl := hev hpe' hm'
  exact List.right_unique_forall₂' (R := IsSliceAt D) (fun _ _ _ => isSliceAt_unique) hw hw'

end Published3.Links.SweepWords
