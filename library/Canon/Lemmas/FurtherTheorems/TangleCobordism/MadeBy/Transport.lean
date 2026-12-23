/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosureCode
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Disc
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.AgreeingLinks
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Matching

/-!
# Tensor factors of marked links that agree off a region of the plane

Two marked links that are the same off a region of the plane have the same tensor factors there: the
crossings off the region, with the marks next to them, and the arcs between consecutive marks.

## Main definitions

* `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff`: two marked links are the same off a region.

## Main results

* `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.exists_crossing`: a crossing off the region is
  matched, with the same sign, and its darts are the same.
* `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.runs_of_eq_none`: an arc that is not matched
  lies in the region.
-/

open Set Diagram KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y} {ι ι' : Type*}

/-- Off the closed region `U` the links of two marked frames are the same.  They cross the boundary
of the region in marks, and `τ` matches the marks off its interior `V`. -/
structure MarkedLinksAgreeOff [Finite ι] [Finite ι'] (M : PlacedMarks (framePlacement F) ι)
    (M' : PlacedMarks (framePlacement G) ι') (τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar)
    (U V : Set (EuclideanSpace ℝ (Fin 2))) : Prop extends MarksMatchedOff M M' τ V where
  /-- The links are the same off the region. -/
  links : LinksAgreeOff F G U
  /-- The region is closed. -/
  isClosed : IsClosed U
  /-- Its interior part is open. -/
  isOpen : IsOpen V
  /-- The interior part belongs to the region. -/
  subset : V ⊆ U
  /-- The first diagram crosses the boundary of the region in marks. -/
  exists_mark : ∀ x, planePoint F x ∈ U \ V → x ∈ range M.mark
  /-- The second diagram crosses the boundary of the region in marks. -/
  exists_mark' : ∀ x, planePoint G x ∈ U \ V → x ∈ range M'.mark

/-- Running along a link from one stop to the next, one is off the region or inside it, when one
stops at the boundary of the region. -/
theorem Runs.off_or_inside {U V : Set (EuclideanSpace ℝ (Fin 2))} {S : Set (CirclePoint F.n)}
    {x y : CirclePoint F.n} (h : Runs S x y) (hU : IsClosed U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hS : ∀ x, planePoint F x ∈ U \ V → x ∈ S) :
    (Runs (planePoint F ⁻¹' U ∪ S) x y ∧ planePoint F x ∉ V ∧ planePoint F y ∉ V) ∨
      Runs (planePoint F ⁻¹' Vᶜ ∪ S) x y ∧ planePoint F x ∈ U ∧ planePoint F y ∈ U := by
  obtain ⟨i, s, rfl⟩ := exists_circlePoint_eq x
  obtain ⟨δ, hδ, rfl, hr⟩ := h
  have hc : Continuous fun θ : ℝ => planePoint F (θ +ᵥ circlePoint i s) := by
    simp only [vadd_circlePoint, planePoint_circlePoint]
    exact (F.diagram.contDiff i).continuous.comp (continuous_const.add continuous_id)
  have hcl : ∀ {A : Set (EuclideanSpace ℝ (Fin 2))}, IsClosed A →
      (∀ θ ∈ Ioo 0 δ, planePoint F (θ +ᵥ circlePoint i s) ∈ A) →
      planePoint F (circlePoint i s) ∈ A ∧ planePoint F (δ +ᵥ circlePoint i s) ∈ A := by
    intro A hA h
    have h1 : Icc 0 δ ⊆ (fun θ : ℝ => planePoint F (θ +ᵥ circlePoint i s)) ⁻¹' A := by
      rw [← closure_Ioo hδ.ne]
      exact closure_minimal h (hA.preimage hc)
    have h2 := h1 (left_mem_Icc.2 hδ.le)
    rw [mem_preimage, zero_vadd] at h2
    exact ⟨h2, h1 (right_mem_Icc.2 hδ.le)⟩
  have key := IsPreconnected.subset_or_subset hU.isOpen_compl hV
    (disjoint_compl_left.mono_right hVU)
    (s := (fun θ : ℝ => planePoint F (θ +ᵥ circlePoint i s)) '' Ioo 0 δ) (by
      rintro _ ⟨θ, hθ, rfl⟩
      by_contra h
      rw [mem_union, not_or, mem_compl_iff, not_not] at h
      exact hr θ hθ (hS _ h)) (isPreconnected_Ioo.image _ hc.continuousOn)
  refine key.imp (fun h => ?_) fun h => ?_
  · exact ⟨⟨δ, hδ, rfl, fun θ hθ h' => h'.elim (h ⟨θ, hθ, rfl⟩) (hr θ hθ)⟩,
      hcl hV.isClosed_compl fun θ hθ h' => h ⟨θ, hθ, rfl⟩ (hVU h')⟩
  · exact ⟨⟨δ, hδ, rfl, fun θ hθ h' => h'.elim (fun h' => h' (h ⟨θ, hθ, rfl⟩)) (hr θ hθ)⟩,
      hcl hU fun θ hθ => hVU (h ⟨θ, hθ, rfl⟩)⟩

namespace MarkedLinksAgreeOff

variable [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement F) ι}
  {M' : PlacedMarks (framePlacement G) ι'} {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar}
  {U V : Set (EuclideanSpace ℝ (Fin 2))}

/-- The condition is symmetric. -/
theorem symm (h : MarkedLinksAgreeOff M M' τ U V) : MarkedLinksAgreeOff M' M τ.symm U V where
  mem_iff x' x := by
    rw [τ.mem_iff_mem, h.mem_iff, eq_comm]
    exact and_congr_right fun e => by rw [e]
  exists_mem x' hx' := (h.exists_mem' x' hx').imp fun _ => τ.mem_iff_mem.2
  exists_mem' x hx := (h.exists_mem x hx).imp fun _ => τ.mem_iff_mem.2
  links := h.links.symm
  isClosed := h.isClosed
  isOpen := h.isOpen
  subset := h.subset
  exists_mark := h.exists_mark'
  exists_mark' := h.exists_mark

/-- The point of the second link at the place of a mark off the region is the matched mark. -/
theorem exists_mem_mark (h : MarkedLinksAgreeOff M M' τ U V) {x : M.linkMarking.MarkVar}
    (hx : planePoint F (M.mark (M.linkIndex x)) ∉ V) {x' : CirclePoint G.n}
    (hx' : linkPoint G x' = linkPoint F (M.mark (M.linkIndex x))) :
    ∃ y ∈ τ x, M'.mark (M'.linkIndex y) = x' := by
  obtain ⟨y, hy⟩ := h.exists_mem x hx
  refine ⟨y, hy, eq_of_planePoint_eq G (fun ⟨d, hd⟩ => M'.ne_dart _ d hd.symm) ?_⟩
  rw [← ((h.mem_iff x y).1 hy).1, ← vertProj_linkPoint, ← hx', vertProj_linkPoint]

/-- The places of the crossings and marks of the second link off the region are places of crossings
and marks of the first one. -/
theorem mem_stops (h : MarkedLinksAgreeOff M M' τ U V) {x : CirclePoint F.n} {x' : CirclePoint G.n}
    (hxx' : linkPoint G x' = linkPoint F x) (hx : planePoint F x ∉ U) (hx' : x' ∈ M'.stops) :
    x ∈ M.stops := by
  have h1 : planePoint G x' = planePoint F x := by
    rw [← vertProj_linkPoint, hxx', vertProj_linkPoint]
  rcases hx' with hx' | ⟨k, rfl⟩
  · refine Or.inl ((planePoint_mem_crossings_iff F x).1 (h.links.mem_crossings hx ?_))
    rw [← h1]
    exact (planePoint_mem_crossings_iff G x').2 hx'
  · obtain ⟨y, rfl⟩ := M'.linkIndex.surjective k
    have h2 : planePoint G (M'.mark (M'.linkIndex y)) ∉ V := fun h2 => hx (h1 ▸ h.subset h2)
    obtain ⟨z, -, hz⟩ := h.symm.exists_mem_mark h2 hxx'.symm
    exact Or.inr ⟨_, hz⟩

/-- Running along the first link off the region from one stop to the next, one runs along the second
link from one stop to the next. -/
theorem exists_runs (h : MarkedLinksAgreeOff M M' τ U V) {x y : CirclePoint F.n}
    (hxy : Runs (planePoint F ⁻¹' U ∪ M.stops) x y) : ∃ x' y', linkPoint G x' = linkPoint F x ∧
      linkPoint G y' = linkPoint F y ∧ Runs M'.stops x' y' := by
  obtain ⟨x', y', hx, hy, hr⟩ := h.links.exists_runs (fun _ _ => h.mem_stops) hxy
  exact ⟨x', y', hx, hy, hr.mono subset_union_right⟩

/-- An arc between consecutive marks is matched, or it lies in the region. -/
theorem exists_arc_or (h : MarkedLinksAgreeOff M M' τ U V) {x y : M.linkMarking.MarkVar}
    (hxy : (x, y) ∈ M.linkMarking.linkArcs) :
    (∃ x' ∈ τ x, ∃ y' ∈ τ y, (x', y') ∈ M'.linkMarking.linkArcs) ∨
      Runs (planePoint F ⁻¹' Vᶜ ∪ M.stops) (M.mark (M.linkIndex x)) (M.mark (M.linkIndex y)) ∧
        planePoint F (M.mark (M.linkIndex x)) ∈ U ∧ planePoint F (M.mark (M.linkIndex y)) ∈ U := by
  refine ((M.mem_linkArcs_iff_runs.1 hxy).off_or_inside h.isClosed h.isOpen h.subset
    fun x hx => Or.inr (h.exists_mark x hx)).imp_left ?_
  rintro ⟨hr, hx, hy⟩
  obtain ⟨z, w, hz, hw, hr⟩ := h.exists_runs hr
  obtain ⟨x', hx', rfl⟩ := h.exists_mem_mark hx hz
  obtain ⟨y', hy', rfl⟩ := h.exists_mem_mark hy hw
  exact ⟨x', hx', y', hy', M'.mem_linkArcs_iff_runs.2 hr⟩

/-- No crossing lies on the boundary of the region. -/
theorem dartPoint_notMem (h : MarkedLinksAgreeOff M M' τ U V) {d : X.1.Dart}
    (hd : F.dartPoint d ∉ V) : F.dartPoint d ∉ U := by
  intro hU
  rw [← planePoint_dartPoint] at hd hU
  obtain ⟨i, hi⟩ := h.exists_mark _ ⟨hU, hd⟩
  exact M.ne_dart i (.inl d) hi

/-- The marks next to common darts off the region are matched. -/
theorem markAt_mem (h : MarkedLinksAgreeOff M M' τ U V) {d : X.1.Dart} {d' : Y.1.Dart}
    (hd : F.dartPoint d ∉ V) (hdd' : IsSameDart F G d d') :
    M'.linkMarking.markAt d' ∈ τ (M.linkMarking.markAt d) := by
  have hU := h.dartPoint_notMem hd
  rw [← planePoint_dartPoint] at hU
  have hS : ∀ x, planePoint F x ∈ U \ V → x ∈ M.stops := fun x hx => Or.inr (h.exists_mark x hx)
  cases ho : X.2.out d
  · obtain ⟨hr, hx, -⟩ := (((M.linkIndex_markAt_eq_iff_of_not_out ho).1 rfl).off_or_inside
      h.isClosed h.isOpen h.subset hS).resolve_right fun h' => hU h'.2.2
    obtain ⟨z, w, hz, hw, hr⟩ := h.exists_runs hr
    obtain ⟨x', hx', rfl⟩ := h.exists_mem_mark hx hz
    obtain rfl := linkPoint_injective G (hw.trans hdd'.linkPoint_eq.symm)
    rwa [M'.linkIndex.injective ((M'.linkIndex_markAt_eq_iff_of_not_out
      (hdd'.out_eq.trans ho)).2 hr)]
  · obtain ⟨hr, -, hx⟩ := (((M.linkIndex_markAt_eq_iff_of_out ho).1 rfl).off_or_inside
      h.isClosed h.isOpen h.subset hS).resolve_right fun h' => hU h'.2.1
    obtain ⟨z, w, hz, hw, hr⟩ := h.exists_runs hr
    obtain ⟨x', hx', rfl⟩ := h.exists_mem_mark hx hw
    obtain rfl := linkPoint_injective G (hz.trans hdd'.linkPoint_eq.symm)
    rwa [M'.linkIndex.injective ((M'.linkIndex_markAt_eq_iff_of_out
      (hdd'.out_eq.trans ho)).2 hr)]

/-- A crossing off the region is matched with a crossing of the same sign, and the darts at the two
crossings are the same. -/
theorem exists_crossing (h : MarkedLinksAgreeOff M M' τ U V) {c : X.1.Crossing}
    (hc : F.dartPoint (c, 0) ∉ V) : ∃ c' : Y.1.Crossing,
      Sum.inl c' ∈ matchEnds τ (Sum.inl c) ∧
      M.linkMarking.kind (Sum.inl c) = M'.linkMarking.kind (Sum.inl c') ∧
      ∀ k, IsSameDart F G (c, outIndex (linkOrientation X.1 X.2) c + k)
        (c', outIndex (linkOrientation Y.1 Y.2) c' + k) := by
  have hV : ∀ k, F.dartPoint (c, k) ∉ V := fun k => by
    rwa [dartPoint_eq_of_fst_eq F (d := (c, k)) (e := (c, 0)) rfl]
  set i := outIndex (linkOrientation X.1 X.2) c with hi
  obtain ⟨⟨c', j⟩, hj⟩ := h.links.exists_isSameDart (h.dartPoint_notMem (hV i))
  have h1 : ∀ n : ℕ, IsSameDart F G (c, i + n) (c', j + n) := by
    intro n
    induction n with
    | zero => simpa using hj
    | succ n ih =>
      have := ih.rot h.links (h.dartPoint_notMem (hV _))
      push_cast
      rwa [← add_assoc, ← add_assoc]
  have h2 : ∀ k : ZMod 4, IsSameDart F G (c, i + k) (c', j + k) := fun k => by
    simpa using h1 k.val
  have h3 : ∀ k : ZMod 4, (linkOrientation Y.1 Y.2).out (Sum.inl (c', j + k)) =
      decide (k = 0 ∨ k = 1) := fun k =>
    (h2 k).out_eq.trans (out_outIndex (linkOrientation X.1 X.2) c k)
  obtain rfl : outIndex (linkOrientation Y.1 Y.2) c' = j :=
    outIndex_eq _ c' (by simpa using h3 0) (by simpa using h3 1)
  have h4 : ∀ k, M'.linkMarking.markAt (c', outIndex (linkOrientation Y.1 Y.2) c' + k) ∈
      τ (M.linkMarking.markAt (c, i + k)) := fun k => h.markAt_mem (hV _) (h2 k)
  have h5 := h4 0
  rw [add_zero, add_zero] at h5
  refine ⟨c', mem_matchEnds.2 ⟨.cons (h4 1) (.cons h5 (.cons (h4 3) (.cons (h4 2) .nil))),
    List.cons_ne_nil _ _⟩, congrArg (fun b => Sum.inl !b) ?_, h2⟩
  exact (X.1.isOver_eq _ _).symm.trans
    ((hj.isOver_eq h.links (h.dartPoint_notMem (hV i))).symm.trans (Y.1.isOver_eq _ _))

/-- If there is no crossing in the region, every crossing is matched. -/
theorem matchEnds_inl_ne_none (h : MarkedLinksAgreeOff M M' τ U V)
    (hc : ∀ d, F.dartPoint d ∉ V) (c : X.1.Crossing) : matchEnds τ (Sum.inl c) ≠ none := by
  obtain ⟨c', h1, -⟩ := h.exists_crossing (hc (c, 0))
  rw [Option.mem_def.1 h1]
  exact Option.some_ne_none _

/-- An arc between consecutive marks that is not matched lies in the region. -/
theorem runs_of_eq_none (h : MarkedLinksAgreeOff M M' τ U V)
    {a : Fin M.linkMarking.linkArcs.length} (ha : matchEnds τ (Sum.inr (Sum.inl a)) = none) :
    Runs (planePoint F ⁻¹' Vᶜ ∪ M.stops) (M.mark (M.linkIndex (M.linkMarking.linkArcs.get a).1))
        (M.mark (M.linkIndex (M.linkMarking.linkArcs.get a).2)) ∧
      planePoint F (M.mark (M.linkIndex (M.linkMarking.linkArcs.get a).1)) ∈ U ∧
        planePoint F (M.mark (M.linkIndex (M.linkMarking.linkArcs.get a).2)) ∈ U := by
  refine (h.exists_arc_or (List.get_mem M.linkMarking.linkArcs a)).resolve_left ?_
  rintro ⟨x', hx, y', hy, hxy⟩
  obtain ⟨a', ha'⟩ := List.mem_iff_get.1 hxy
  refine Option.eq_none_iff_forall_not_mem.1 ha (Sum.inr (Sum.inl a'))
    (mem_matchEnds.2 ⟨?_, List.cons_ne_nil _ _⟩)
  show List.Forall₂ _ [_, _] [_, _]
  rw [ha']
  exact .cons hx (.cons hy .nil)

/-- If the crossings in the region are not matched, matched tensor factors are of one kind, and
matched crossings are the same. -/
theorem kind_eq_of_mem (h : MarkedLinksAgreeOff M M' τ U V)
    (hV : ∀ c, F.dartPoint (c, 0) ∈ V → matchEnds τ (Sum.inl c) = none)
    {r : M.linkMarking.Position} {r' : M'.linkMarking.Position} (hr : r' ∈ matchEnds τ r) :
    M.linkMarking.kind r = M'.linkMarking.kind r' ∧
      ∀ c c', r = Sum.inl c → r' = Sum.inl c' → F.dartPoint (c, 0) ∉ V ∧
        IsSameDart F G (c, outIndex (linkOrientation X.1 X.2) c)
          (c', outIndex (linkOrientation Y.1 Y.2) c') := by
  have h1 := (mem_matchEnds.1 hr).1.length_eq
  rcases r with c | a | k
  · have hc : F.dartPoint (c, 0) ∉ V := fun hc => by
      rw [hV c hc] at hr
      exact Option.not_mem_none _ hr
    obtain ⟨c', h2, h3, h4⟩ := h.exists_crossing hc
    obtain rfl := Option.mem_unique hr h2
    refine ⟨h3, ?_⟩
    rintro _ _ ⟨⟩ ⟨⟩
    exact ⟨hc, by simpa using h4 0⟩
  · rcases r' with c' | a' | k'
    · simp [LinkMarking.ends] at h1
    · exact ⟨rfl, fun _ _ h2 => by simp at h2⟩
    · simp [LinkMarking.ends] at h1
  · exact absurd rfl (mem_matchEnds.1 hr).2

end MarkedLinksAgreeOff

end FurtherTheorems.TangleCobordism
