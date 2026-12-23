/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ReidemeisterDisc.Inside
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ReidemeisterDisc.Triangle

/-!
# Marks outside a triangle that slides

Across a third Reidemeister move the two crossings on each of the three strands change their order.
The mark at an end of a strand is next to one of them before the move and next to the other one
after it.

## Main results

* `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.mark_markAt_of_out`,
  `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.mark_markAt_of_not_out`: the mark next to the
  last crossing in a region is on its boundary.
* `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.markAt_mem_of_slidesTriangle`: the marks next to
  the outer darts of a triangle before and after the move.
-/

open Set Diagram KhovanovRozansky
open scoped Manifold

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y} {ι ι' : Type*}

namespace MarkedLinksAgreeOff

variable [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement F) ι}
  {M' : PlacedMarks (framePlacement G) ι'} {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar}
  {U V : Set (EuclideanSpace ℝ (Fin 2))}

/-- When the link leaves the region after a crossing without meeting another one, the mark next to
the crossing is at the point where it leaves. -/
theorem mark_markAt_of_out (h : MarkedLinksAgreeOff M M' τ U V)
    (ha : ∀ x ∈ M.linkMarking.linkArcs, planePoint F (M.mark (M.linkIndex x.1)) ∉ V ∧
      planePoint F (M.mark (M.linkIndex x.2)) ∉ V) {d : X.1.Dart} (ho : X.2.out d = true)
    {i : Fin F.n} {s b : ℝ} (hd : dartPoint F (.inl d) = circlePoint i s) (hsb : s < b)
    (hV : ∀ t ∈ Ico s b, F.diagram i t ∈ V) (hb : F.diagram i b ∉ V)
    (hc : ∀ t ∈ Ioo s b, F.diagram i t ∉ F.diagram.crossings) :
    M.mark (M.linkIndex (M.linkMarking.markAt d)) = circlePoint i b := by
  obtain ⟨δ, hδ, e, hr⟩ := (M.linkIndex_markAt_eq_iff_of_out ho).1 rfl
  rw [hd, vadd_circlePoint] at e
  rcases lt_trichotomy (s + δ) b with hlt | rfl | hlt
  · exfalso
    have hw : planePoint F (M.mark (M.linkIndex (M.linkMarking.markAt d))) ∈ V := by
      rw [← e, planePoint_circlePoint]
      exact hV _ ⟨by linarith, hlt⟩
    obtain ⟨f, hf, -, h1, -⟩ := h.exists_dart_of_mem ha hw
    obtain ⟨⟨ε, hε, e1, hr1⟩, -, hU⟩ := h.runs_of_mem ((M.linkIndex_markAt_eq_iff_of_not_out
      (show X.2.out (X.1.edge f) = false by rw [X.2.out_edge, hf]; rfl)).1
      (congrArg M.linkIndex h1)) (Or.inl hw)
    rw [← e, vadd_circlePoint] at e1
    have hf' := h.dartPoint_mem hU
    rw [← planePoint_dartPoint, ← e1, planePoint_circlePoint] at hf'
    rcases lt_trichotomy (s + δ + ε) b with h2 | h2 | h2
    · exact hc _ ⟨by linarith, h2⟩ ((circlePoint_mem_range_iff F).1 ⟨_, e1.symm⟩)
    · exact hb (h2 ▸ hf')
    · refine hr1 (b - (s + δ)) ⟨by linarith, by linarith⟩ ?_
      rw [← e, vadd_circlePoint, add_sub_cancel, mem_compl_iff, mem_preimage,
        planePoint_circlePoint]
      exact hb
  · exact e.symm
  · have hU : Icc s b ⊆ F.diagram i ⁻¹' U := by
      rw [← closure_Ico hsb.ne]
      exact closure_minimal (fun t ht => h.subset (hV t ht))
        (h.isClosed.preimage (F.diagram.contDiff i).continuous)
    refine absurd (h.mem_stops_of_mem (circlePoint i b) ?_) ?_
    · rw [planePoint_circlePoint]
      exact ⟨hU (right_mem_Icc.2 hsb.le), hb⟩
    · have := hr (b - s) ⟨by linarith, by linarith⟩
      rwa [hd, vadd_circlePoint, add_sub_cancel] at this

/-- When the link enters the region before a crossing without meeting another one, the mark next to
the crossing is at the point where it enters. -/
theorem mark_markAt_of_not_out (h : MarkedLinksAgreeOff M M' τ U V)
    (ha : ∀ x ∈ M.linkMarking.linkArcs, planePoint F (M.mark (M.linkIndex x.1)) ∉ V ∧
      planePoint F (M.mark (M.linkIndex x.2)) ∉ V) {d : X.1.Dart} (ho : X.2.out d = false)
    {i : Fin F.n} {a s : ℝ} (hd : dartPoint F (.inl d) = circlePoint i s) (has : a < s)
    (hV : ∀ t ∈ Ioc a s, F.diagram i t ∈ V) (hb : F.diagram i a ∉ V)
    (hc : ∀ t ∈ Ioo a s, F.diagram i t ∉ F.diagram.crossings) :
    M.mark (M.linkIndex (M.linkMarking.markAt d)) = circlePoint i a := by
  obtain ⟨δ, hδ, e, hr⟩ := (M.linkIndex_markAt_eq_iff_of_not_out ho).1 rfl
  have e : M.mark (M.linkIndex (M.linkMarking.markAt d)) = circlePoint i (s - δ) := by
    rw [sub_eq_add_neg, ← vadd_circlePoint, ← hd, ← e, vadd_vadd, neg_add_cancel, zero_vadd]
  rcases lt_trichotomy a (s - δ) with hlt | rfl | hlt
  · exfalso
    have hw : planePoint F (M.mark (M.linkIndex (M.linkMarking.markAt d))) ∈ V := by
      rw [e, planePoint_circlePoint]
      exact hV _ ⟨hlt, by linarith⟩
    obtain ⟨f, hf, h1, -⟩ := h.exists_dart_of_mem ha hw
    obtain ⟨⟨ε, hε, e1, hr1⟩, hU, -⟩ := h.runs_of_mem ((M.linkIndex_markAt_eq_iff_of_out hf).1
      (congrArg M.linkIndex h1)) (Or.inr hw)
    replace e1 : dartPoint F (.inl f) = circlePoint i (s - δ - ε) := by
      rw [sub_eq_add_neg, ← vadd_circlePoint, ← e, ← e1, vadd_vadd, neg_add_cancel, zero_vadd]
    have hf' := h.dartPoint_mem hU
    rw [← planePoint_dartPoint, e1, planePoint_circlePoint] at hf'
    rcases lt_trichotomy a (s - δ - ε) with h2 | h2 | h2
    · exact hc _ ⟨h2, by linarith⟩ ((circlePoint_mem_range_iff F).1 ⟨_, e1⟩)
    · exact hb (h2 ▸ hf')
    · refine hr1 (a - (s - δ - ε)) ⟨by linarith, by linarith⟩ ?_
      rw [e1, vadd_circlePoint, add_sub_cancel, mem_compl_iff, mem_preimage,
        planePoint_circlePoint]
      exact hb
  · exact e
  · have hU : Icc a s ⊆ F.diagram i ⁻¹' U := by
      rw [← closure_Ioc has.ne]
      exact closure_minimal (fun t ht => h.subset (hV t ht))
        (h.isClosed.preimage (F.diagram.contDiff i).continuous)
    refine absurd (h.mem_stops_of_mem (circlePoint i a) ?_) ?_
    · rw [planePoint_circlePoint]
      exact ⟨hU (left_mem_Icc.2 has.le), hb⟩
    · have := hr (a - (s - δ)) ⟨by linarith, by linarith⟩
      rwa [e, vadd_circlePoint, add_sub_cancel] at this

/-- Over an open arc of the link in the region there are crossings at `s` and `t` only.  If the link
runs from a crossing at `t` along the dart `f` to a mark in the region, it comes next to the
crossing at `s`, and the mark beyond that one is at the end of the arc. -/
theorem mark_markAt_opp_edge (h : MarkedLinksAgreeOff M M' τ U V)
    (ha : ∀ x ∈ M.linkMarking.linkArcs, planePoint F (M.mark (M.linkIndex x.1)) ∉ V ∧
      planePoint F (M.mark (M.linkIndex x.2)) ∉ V) {i : Fin F.n} {a b s t : ℝ} (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) (hst : s ≠ t) (hV : ∀ u ∈ Ioo a b, F.diagram i u ∈ V)
    (hVa : F.diagram i a ∉ V) (hVb : F.diagram i b ∉ V)
    (hc : ∀ u ∈ Ioo a b, F.diagram i u ∈ F.diagram.crossings → u = s ∨ u = t)
    (hsc : F.diagram i s ∈ F.diagram.crossings) {f : X.1.Dart}
    (hf : dartPoint F (.inl f) = circlePoint i t) (hn : τ (M.linkMarking.markAt f) = none) :
    (X.2.out f = true → t < s ∧
        M.mark (M.linkIndex (M.linkMarking.markAt (X.1.opp (X.1.edge f)))) = circlePoint i b) ∧
      (X.2.out f = false → s < t ∧
        M.mark (M.linkIndex (M.linkMarking.markAt (X.1.opp (X.1.edge f)))) = circlePoint i a) := by
  have hopp : ∀ d, dartPoint F (.inl (X.1.opp d)) = dartPoint F (.inl d) := fun d => by
    show circlePoint _ _ = circlePoint _ _
    rw [(F.isMarking.1 d).1, (F.isMarking.1 d).2]
  have hout : X.2.out (X.1.opp (X.1.edge f)) = X.2.out f := by
    rw [X.2.out_opp, X.2.out_edge, Bool.not_not]
  have hw := h.eq_none_iff.1 hn
  have hcs : circlePoint i s ∈ range (dartPoint F) := (circlePoint_mem_range_iff F).2 hsc
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · have hts : t < s := by
      refine lt_of_le_of_ne (not_lt.1 fun hlt => hVb ?_) hst.symm
      rw [h.mark_markAt_of_out ha ho hf ht.2 (fun u hu => hV u ⟨ht.1.trans_le hu.1, hu.2⟩) hVb
        (fun u hu hu' => ?_), planePoint_circlePoint] at hw
      · exact hw
      · rcases hc u ⟨ht.1.trans hu.1, hu.2⟩ hu' with rfl | rfl
        exacts [hlt.not_gt hu.1, hu.1.false]
    refine ⟨hts, h.mark_markAt_of_out ha (hout.trans ho) ?_ hs.2
      (fun u hu => hV u ⟨hs.1.trans_le hu.1, hu.2⟩) hVb fun u hu hu' => ?_⟩
    · rw [hopp]
      refine Runs.right_unique ((framePlacement F).runs (.inl f) ho) ?_ ⟨.inl (X.1.edge f), rfl⟩ hcs
      refine ⟨s - t, by linarith, ?_, fun θ hθ hd => ?_⟩
      · rw [show (framePlacement F).dart (.inl f) = circlePoint i t from hf, vadd_circlePoint,
          add_sub_cancel]
      · rw [show (framePlacement F).dart (.inl f) = circlePoint i t from hf, vadd_circlePoint] at hd
        rcases hc (t + θ) ⟨by linarith [ht.1, hθ.1], by linarith [hs.2, hθ.2]⟩
          ((circlePoint_mem_range_iff F).1 hd) with e | e <;> linarith [hθ.1, hθ.2]
    · rcases hc u ⟨hs.1.trans hu.1, hu.2⟩ hu' with rfl | rfl
      exacts [hu.1.false, hts.not_gt hu.1]
  · have hts : s < t := by
      refine lt_of_le_of_ne (not_lt.1 fun hlt => hVa ?_) hst
      rw [h.mark_markAt_of_not_out ha ho hf ht.1 (fun u hu => hV u ⟨hu.1, hu.2.trans_lt ht.2⟩) hVa
        (fun u hu hu' => ?_), planePoint_circlePoint] at hw
      · exact hw
      · rcases hc u ⟨hu.1, hu.2.trans ht.2⟩ hu' with rfl | rfl
        exacts [hlt.not_gt hu.2, hu.2.false]
    refine ⟨hts, h.mark_markAt_of_not_out ha (hout.trans ho) ?_ hs.1
      (fun u hu => hV u ⟨hu.1, hu.2.trans_lt hs.2⟩) hVa fun u hu hu' => ?_⟩
    · rw [hopp]
      have hr := (framePlacement F).runs (.inl (X.1.edge f))
        (show X.2.out (X.1.edge f) = true by rw [X.2.out_edge, ho]; rfl)
      refine Runs.left_unique hr ?_ ⟨.inl (X.1.edge f), rfl⟩ hcs
      have e : (framePlacement F).dart (.inl (X.1.edge (X.1.edge f))) = circlePoint i t := by
        rw [X.1.edge_edge]
        exact hf
      refine ⟨t - s, by linarith, ?_, fun θ hθ hd => ?_⟩
      · rw [vadd_circlePoint, add_sub_cancel]
        exact e.symm
      · rw [vadd_circlePoint] at hd
        rcases hc (s + θ) ⟨by linarith [hs.1, hθ.1], by linarith [ht.2, hθ.2]⟩
          ((circlePoint_mem_range_iff F).1 hd) with e | e <;> linarith [hθ.1, hθ.2]
    · rcases hc u ⟨hu.1, hu.2.trans hs.2⟩ hu' with rfl | rfl
      exacts [hu.2.false, hts.not_gt hu.2]

/-- Two links differ in the region by a triangle that slides.  The mark beyond the crossing that
comes after `f` in the triangle is matched with the mark next to the dart that corresponds to
`f`. -/
theorem markAt_mem_of_isLayered (h : MarkedLinksAgreeOff M M' τ U V)
    (ha : ∀ x ∈ M.linkMarking.linkArcs, planePoint F (M.mark (M.linkIndex x.1)) ∉ V ∧
      planePoint F (M.mark (M.linkIndex x.2)) ∉ V)
    (ha' : ∀ x ∈ M'.linkMarking.linkArcs, planePoint G (M'.mark (M'.linkIndex x.1)) ∉ V ∧
      planePoint G (M'.mark (M'.linkIndex x.2)) ∉ V) {I : Fin 3 → Fin F.n} {I' : Fin 3 → Fin G.n}
    {A B : Fin 3 → ℝ} {P P' : Fin 3 → Fin 3 → ℝ} (hF : IsLayered F.diagram V I A B P)
    (hG : IsLayered G.diagram V I' A B P')
    (hA : ∀ m, G.diagram (I' m) (A m) = F.diagram (I m) (A m))
    (hB : ∀ m, G.diagram (I' m) (B m) = F.diagram (I m) (B m))
    (hP : ∀ {m l q}, m ≠ l → m ≠ q → l ≠ q →
      P m l < P m q ∧ P' m q < P' m l ∨ P m q < P m l ∧ P' m l < P' m q) {m l : Fin 3}
    (hml : m ≠ l) {f : X.1.Dart} {f' : Y.1.Dart}
    (hf : dartPoint F (.inl f) = circlePoint (I m) (P m l))
    (hf' : dartPoint G (.inl f') = circlePoint (I' m) (P' m l)) (ho : Y.2.out f' = X.2.out f)
    (hn : τ (M.linkMarking.markAt f) = none) :
    M'.linkMarking.markAt f' ∈ τ (M.linkMarking.markAt (X.1.opp (X.1.edge f))) := by
  have key : ∀ m l : Fin 3, m ≠ l → ∃ q, m ≠ q ∧ l ≠ q ∧ ∀ k, m ≠ k → k = l ∨ k = q := by decide
  obtain ⟨q, hmq, hlq, hq⟩ := key m l hml
  have hV := fun u (hu : u ∈ Ioo (A m) (B m)) =>
    (hF.mem_iff_mem_Ioo (Ioo_subset_Icc_self hu)).2 hu
  have hV' := fun u (hu : u ∈ Ioo (A m) (B m)) =>
    (hG.mem_iff_mem_Ioo (Ioo_subset_Icc_self hu)).2 hu
  have hc : ∀ u ∈ Ioo (A m) (B m), F.diagram (I m) u ∈ F.diagram.crossings →
      u = P m q ∨ u = P m l := fun u hu hu' => by
    obtain ⟨k, hk, rfl⟩ := hF.exists_eq_of_mem_crossings hu hu'
    exact (hq k hk).symm.imp (congrArg _) (congrArg _)
  have hc' : ∀ u ∈ Ioo (A m) (B m), G.diagram (I' m) u ∈ G.diagram.crossings →
      u = P' m q ∨ u = P' m l := fun u hu hu' => by
    obtain ⟨k, hk, rfl⟩ := hG.exists_eq_of_mem_crossings hu hu'
    exact (hq k hk).symm.imp (congrArg _) (congrArg _)
  have hne : P m q ≠ P m l := by
    rcases hP hml hmq hlq with h1 | h1
    exacts [h1.1.ne', h1.1.ne]
  have key := h.mark_markAt_opp_edge ha (hF.mem_Ioo hmq) (hF.mem_Ioo hml) hne hV (hF.notMem m).1
    (hF.notMem m).2 hc (F.diagram.mem_crossings (hF.mem_arcMeet hmq).2.2 (hF.not_sameParam hmq))
    hf hn
  have hl' := hG.mem_Ioo hml
  cases hof : X.2.out f
  · obtain ⟨h1, h2⟩ := key.2 hof
    have h3 := ((hP hml hmq hlq).resolve_left fun h4 => h4.1.not_gt h1).2
    have h4 := h.symm.mark_markAt_of_not_out ha' (ho.trans hof) hf' hl'.1
      (fun u hu => hV' u ⟨hu.1, hu.2.trans_lt hl'.2⟩) (hG.notMem m).1 fun u hu hu' => by
        rcases hc' u ⟨hu.1, hu.2.trans hl'.2⟩ hu' with rfl | rfl
        exacts [h3.not_gt hu.2, hu.2.false]
    refine (h.mem_iff _ _).2 ?_
    rw [h2, h4, planePoint_circlePoint, planePoint_circlePoint]
    exact ⟨(hA m).symm, (hF.notMem m).1⟩
  · obtain ⟨h1, h2⟩ := key.1 hof
    have h3 := ((hP hml hmq hlq).resolve_right fun h4 => h4.1.not_gt h1).2
    have h4 := h.symm.mark_markAt_of_out ha' (ho.trans hof) hf' hl'.2
      (fun u hu => hV' u ⟨hl'.1.trans_le hu.1, hu.2⟩) (hG.notMem m).2 fun u hu hu' => by
        rcases hc' u ⟨hl'.1.trans hu.1, hu.2⟩ hu' with rfl | rfl
        exacts [h3.not_gt hu.1, hu.1.false]
    refine (h.mem_iff _ _).2 ?_
    rw [h2, h4, planePoint_circlePoint, planePoint_circlePoint]
    exact ⟨(hB m).symm, (hF.notMem m).2⟩

/-- A mark that is not matched is next to both ends of an edge. -/
theorem markAt_edge_of_eq_none (h : MarkedLinksAgreeOff M M' τ U V)
    (ha : ∀ x ∈ M.linkMarking.linkArcs, planePoint F (M.mark (M.linkIndex x.1)) ∉ V ∧
      planePoint F (M.mark (M.linkIndex x.2)) ∉ V) {d : X.1.Dart}
    (hd : τ (M.linkMarking.markAt d) = none) :
    M.linkMarking.markAt (X.1.edge d) = M.linkMarking.markAt d := by
  obtain ⟨f, hf, h1, h2, -⟩ := h.exists_dart_of_mem ha (h.eq_none_iff.1 hd)
  cases ho : X.2.out d
  · have hf' : X.2.out (X.1.edge f) = false := by
      rw [X.2.out_edge, hf]
      rfl
    obtain rfl : X.1.edge f = d := dart_ext F (Runs.right_unique
      ((M.linkIndex_markAt_eq_iff_of_not_out hf').1 (congrArg M.linkIndex h2))
      ((M.linkIndex_markAt_eq_iff_of_not_out ho).1 rfl) (Or.inl ⟨.inl (X.1.edge f), rfl⟩)
      (Or.inl ⟨.inl d, rfl⟩))
      (hf'.trans ho.symm)
    rw [X.1.edge_edge, h1, h2]
  · obtain rfl := markAt_injOn_out _ hf ho h1
    exact h2

end MarkedLinksAgreeOff

/-- A dart at a crossing of two numbered arcs is placed on the upper or on the lower one. -/
theorem IsLayered.dartPoint_eq {V : Set (EuclideanSpace ℝ (Fin 2))} {I : Fin 3 → Fin F.n}
    {A B : Fin 3 → ℝ} {P : Fin 3 → Fin 3 → ℝ} (h : IsLayered F.diagram V I A B P) {m l : Fin 3}
    (hml : m < l) {d : X.1.Dart} (hd : F.dartPoint d = F.diagram (I m) (P m l)) :
    (X.1.isOver d = true → dartPoint F (.inl d) = circlePoint (I m) (P m l)) ∧
      (X.1.isOver d = false → dartPoint F (.inl d) = circlePoint (I l) (P l m)) := by
  have h1 := PD.marking_isOver_iff F.isMarking.1 F.isMarking.2.1 F.isMarking.2.2.1 d
  have h2 := h.isOver hml
  have h3 := (F.diagram.isOver_xor (h.mem_arcMeet hml.ne).2.2 (h.not_sameParam hml.ne)).1 h2
  rcases F.diagram.sameParam_or_sameParam (h.mem_arcMeet hml.ne).2.2 hd (h.not_sameParam hml.ne)
    with h4 | h4
  · refine ⟨fun _ => circlePoint_eq_iff.2 h4, fun h5 => ?_⟩
    rw [F.diagram.over_iff_of_sameParam h4, h5] at h1
    exact absurd (h1.2 h2) (by decide)
  · refine ⟨fun h5 => ?_, fun _ => circlePoint_eq_iff.2 h4⟩
    rw [F.diagram.over_iff_of_sameParam h4] at h1
    exact absurd (h1.1 h5) h3

/-- Two frames differ by a triangle that slides.  The dart `d` is at a corner, and on the other side
of its crossing the link runs along a side of the triangle to the next corner.  If `a'` is the dart
of the second frame that corresponds to the end of this side, the marks next to `d` and `a'` are
matched. -/
theorem MarkedLinksAgreeOff.markAt_mem_of_slidesTriangle [Finite ι] [Finite ι']
    {M : PlacedMarks (framePlacement F) ι} {M' : PlacedMarks (framePlacement G) ι'}
    {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar} {U : Set (EuclideanSpace ℝ (Fin 2))}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : MarkedLinksAgreeOff M M' τ U (Metric.ball c r))
    (ha : ∀ x ∈ M.linkMarking.linkArcs,
      planePoint F (M.mark (M.linkIndex x.1)) ∉ Metric.ball c r ∧
        planePoint F (M.mark (M.linkIndex x.2)) ∉ Metric.ball c r)
    (ha' : ∀ x ∈ M'.linkMarking.linkArcs,
      planePoint G (M'.mark (M'.linkIndex x.1)) ∉ Metric.ball c r ∧
        planePoint G (M'.mark (M'.linkIndex x.2)) ∉ Metric.ball c r)
    {Φ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} {D : PlaneDiagram F.n} (hD : D.IsProjectionOf Φ)
    (he : ∀ i t, Φ i t = G.link (e i) t) {i j k : Fin F.n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (hS : F.diagram.SlidesTriangle D c r i j k a b a' b' a'' b'' x y z x' y' z') {d : X.1.Dart}
    {d' : Y.1.Dart} (hn : τ (M.linkMarking.markAt (X.1.opp d)) = none)
    (hd : (F.dartPoint (X.1.edge (X.1.opp d)), G.dartPoint d') ∈
      ({(F.diagram i x.1, D i x'.1), (F.diagram i y.1, D i y'.1), (F.diagram j z.1, D j z'.1)} :
        Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))))
    (ho : Y.2.out d' = X.2.out (X.1.edge (X.1.opp d)))
    (hover : Y.1.isOver d' = X.1.isOver (X.1.edge (X.1.opp d))) :
    M'.linkMarking.markAt d' ∈ τ (M.linkMarking.markAt d) := by
  set f := X.1.edge (X.1.opp d) with hf
  have hd' : X.1.opp (X.1.edge f) = d := by
    rw [hf, X.1.edge_edge, X.1.opp_opp]
  have hG : ∀ i t, G.diagram (e i) t = D i t := fun i t => by
    rw [G.isProjectionOf.1, hD.1, he]
  have hF := isLayered_of_slidesTriangle hS
  have hG' := (isLayered_of_slidesTriangle hS.reverse).renumber e hG fun i j s t hst hne => by
    rw [hD.2 i j s t hst hne, he, he]
    refine G.isProjectionOf.2 _ _ _ _ (by rw [hG, hG, hst]) fun h1 => hne ⟨e.injective h1.1, h1.2⟩
  have hsame : ∀ i u, F.diagram i u ∉ Metric.ball c r → D i u = F.diagram i u := fun i u hu =>
    (hS.changedInDisc.1 i u (mt (hS.2.1.1.2 i u).2 hu)).1
  obtain ⟨m, l, hml, h1, h2⟩ : ∃ m l : Fin 3, m < l ∧
      F.dartPoint f = F.diagram (![i, j, k] m) (crossingParameters x y z m l) ∧
      G.dartPoint d' = G.diagram ((e ∘ ![i, j, k]) m) (crossingParameters x' y' z' m l) := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, ← hG] at hd
    rcases hd with h1 | h1 | h1
    exacts [⟨0, 1, by decide, h1⟩, ⟨0, 2, by decide, h1⟩, ⟨1, 2, by decide, h1⟩]
  have key := fun {m l : Fin 3} (hml : m ≠ l) => h.markAt_mem_of_isLayered ha ha' hF hG'
    (fun m => (hG _ _).trans (hsame _ _ (hF.notMem m).1))
    (fun m => (hG _ _).trans (hsame _ _ (hF.notMem m).2)) (order_of_slidesTriangle hS) hml
    (f := f) (f' := d')
  rw [hd'] at key
  have hn' : τ (M.linkMarking.markAt f) = none := by
    rw [h.markAt_edge_of_eq_none ha hn, hn]
  cases hof : X.1.isOver f
  · exact key hml.ne' ((hF.dartPoint_eq hml h1).2 hof) ((hG'.dartPoint_eq hml h2).2
      (hover.trans hof)) ho hn'
  · exact key hml.ne ((hF.dartPoint_eq hml h1).1 hof) ((hG'.dartPoint_eq hml h2).1
      (hover.trans hof)) ho hn'

end FurtherTheorems.TangleCobordism
