/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.RoundCircle
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Strands
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ReidemeisterDisc.Inside

/-!
# Strands in a region of the plane

Two marked links agree off a region of the plane, in which both run in the same number of strands.
This file counts what is not matched: the strands themselves, if they do not cross, or their
crossings and the marks between these.

## Main results

* `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.hasInside_strands`: only strands that do not
  cross are not matched.
* `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.boundsFace`: only the crossings and sides of a
  face are not matched.
-/

open Set Diagram KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y} {ι ι' κ : Type*}
  [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement F) ι}
  {M' : PlacedMarks (framePlacement G) ι'} {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar}
  {U V : Set (EuclideanSpace ℝ (Fin 2))} {i : κ → Fin F.n} {i' : κ → Fin G.n} {a b u v : κ → ℝ}

section Ends

variable (m : LinkMarking X) (c : X.1.Crossing)

/-- The mark next to a dart is at the end of its crossing. -/
theorem markAt_mem_ends (j : ZMod 4) : m.markAt (c, j) ∈ m.ends (Sum.inl c) := by
  have key : ∀ i j : ZMod 4, j = i + 1 ∨ j = i ∨ j = i + 3 ∨ j = i + 2 := by decide
  show _ ∈ [_, _, _, _]
  rcases key (outIndex (linkOrientation X.1 X.2) c) j with rfl | rfl | rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))

variable {m c}

/-- The marks at the ends of a crossing are those next to its darts, in a fixed order. -/
theorem exists_markAt_eq_of_getElem? {k : ℕ} {x : m.MarkVar}
    (h : (m.ends (Sum.inl c))[k]? = some x) : ∃ j : ZMod 4, k = ![1, 0, 3, 2] j ∧
      m.markAt (c, outIndex (linkOrientation X.1 X.2) c + j) = x := by
  rcases k with _ | _ | _ | _ | k
  · exact ⟨1, rfl, Option.some.inj h⟩
  · exact ⟨0, rfl, (congrArg _ (congrArg _ (add_zero _))).trans (Option.some.inj h)⟩
  · exact ⟨3, rfl, Option.some.inj h⟩
  · exact ⟨2, rfl, Option.some.inj h⟩
  · simp [LinkMarking.ends] at h

end Ends

namespace MarkedLinksAgreeOff

variable (h : MarkedLinksAgreeOff M M' τ U V)
include h

/-- The ends of the strands over the region are marks. -/
theorem mem_range_mark (hF : HasStrands F V i a b) (m : κ) :
    circlePoint (i m) (a m) ∈ range M.mark ∧ circlePoint (i m) (b m) ∈ range M.mark := by
  have key : ∀ t ∈ Icc (a m) (b m), planePoint F (circlePoint (i m) t) ∉ V →
      circlePoint (i m) t ∈ range M.mark := by
    refine fun t ht ht' => h.exists_mark _ ⟨?_, ht'⟩
    rw [← closure_Ioo (hF.lt m).ne] at ht
    rw [planePoint_circlePoint]
    refine closure_minimal h.subset h.isClosed (map_mem_closure (F.diagram.contDiff _).continuous ht
      fun t ht => ?_)
    rw [← planePoint_circlePoint]
    exact hF.mem_of_mem ht
  exact ⟨key _ (left_mem_Icc.2 (hF.lt m).le) (hF.planePoint_notMem m).1,
    key _ (right_mem_Icc.2 (hF.lt m).le) (hF.planePoint_notMem m).2⟩

variable (hn : ∀ y ∈ M.linkMarking.linkArcs, planePoint F (M.mark (M.linkIndex y.1)) ∉ V ∧
    planePoint F (M.mark (M.linkIndex y.2)) ∉ V)
include hn

/-- If the first link runs in strands without crossings over the region, and the second one in
strands with crossings between the same points, then exactly these strands are not matched. -/
theorem hasInside_strands (hF : HasStrands F V i a b) (hc : ∀ d, F.dartPoint d ∉ V)
    (hG : HasFace G V i' a b u v)
    (he : ∀ m, planePoint F (circlePoint (i m) (a m)) = planePoint G (circlePoint (i' m) (a m)) ∧
      planePoint F (circlePoint (i m) (b m)) = planePoint G (circlePoint (i' m) (b m))) :
    (ofMarks τ).HasInside 0 (Nat.card κ) 0 ∧ (ofMarks τ).HasDistinctBoundary := by
  have hb := h.mem_range_mark hF
  have hc' := h.matchEnds_inl_ne_none hc
  have hm : ∀ x, τ x ≠ none := fun x hx => hF.mark_notMem hb hn hc x (h.eq_none_iff.1 hx)
  have key : ∀ m, ∃ a', matchEnds τ (Sum.inr (Sum.inl a')) = none ∧
      M.mark (M.linkIndex (M.linkMarking.linkArcs.get a').1) = circlePoint (i m) (a m) ∧
      M.mark (M.linkIndex (M.linkMarking.linkArcs.get a').2) = circlePoint (i m) (b m) := by
    intro m
    obtain ⟨⟨j, hj⟩, k, hk⟩ := hb m
    obtain ⟨x, rfl⟩ := M.linkIndex.surjective j
    obtain ⟨y, rfl⟩ := M.linkIndex.surjective k
    obtain ⟨a', ha⟩ := List.mem_iff_get.1 (M.mem_linkArcs_iff_runs.2
      (by rw [hj, hk]; exact hF.runs hb hn hc m) : (x, y) ∈ M.linkMarking.linkArcs)
    refine ⟨a', Option.eq_none_iff_forall_not_mem.2 fun r hr => ?_, by rw [ha, hj], by rw [ha, hk]⟩
    have h3 : List.Forall₂ (fun y y' => y' ∈ τ y) [_, _] _ := (mem_matchEnds.1 hr).1
    rw [ha] at h3
    rcases r with c | r | l
    · simpa [LinkMarking.ends] using h3.length_eq
    · obtain ⟨hx, h4⟩ := List.forall₂_cons.1 h3
      have hG' : ∀ {z z' t}, z' ∈ τ z → M.mark (M.linkIndex z) = circlePoint (i m) t →
          planePoint F (circlePoint (i m) t) = planePoint G (circlePoint (i' m) t) →
          M'.mark (M'.linkIndex z') = circlePoint (i' m) t := fun {z z' t} hz h5 h6 =>
        eq_of_planePoint_eq G (fun ⟨d, hd⟩ => M'.ne_dart _ d hd.symm)
          (((h.mem_iff z z').1 hz).1.symm.trans ((congrArg _ h5).trans h6))
      refine hG.not_runs m ?_
      rw [← hG' hx hj (he m).1, ← hG' (List.forall₂_cons.1 h4).1 hk (he m).2]
      exact (M'.mem_linkArcs_iff_runs.1 (List.get_mem _ r)).mono subset_union_left
    · simpa [LinkMarking.ends] using h3.length_eq
  choose f hf h3 h4 using key
  have hl := fun m => left_mem_Icc.2 (hF.lt m).le
  have hr := fun m => right_mem_Icc.2 (hF.lt m).le
  have ha : ∀ a', matchEnds τ (Sum.inr (Sum.inl a')) = none → ∃ m, f m = a' := fun a' ha => by
    have h5 := hn _ (List.get_mem M.linkMarking.linkArcs a')
    obtain ⟨m, h6, h7, -⟩ := hF.exists_eq_of_runs (h.runs_of_eq_none ha).1 h5.1 h5.2
    have hinj := M.injective.comp M.linkIndex.injective
    exact ⟨m, List.nodup_iff_injective_get.1
      (List.Nodup.of_map _ (nodup_map_fst_arcs M.linkMarking (linkOrientation X.1 X.2)))
      (Prod.ext (hinj ((h3 m).trans h6)) (hinj ((h4 m).trans h7)))⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact Nat.card_eq_zero.2 (Or.inl ⟨fun c => hc' c.1 c.2⟩)
  · refine (Nat.card_congr (Equiv.ofBijective
      (fun m => (⟨f m, hf m⟩ : {a' // matchEnds τ (Sum.inr (Sum.inl a')) = none}))
        ⟨fun m m' e => ?_, fun ⟨a', h5⟩ => (ha a' h5).imp fun m h6 => Subtype.ext h6⟩)).symm
    have e : f m = f m' := congrArg Subtype.val e
    exact (hF.eq_of_eq (hl _) (hl _) ((h3 m).symm.trans (e ▸ h3 m'))).1
  · exact Nat.card_eq_zero.2 (Or.inl ⟨fun x => hm x.1 x.2⟩)
  · have key : ∀ r x (k : ℕ), matchEnds τ r = none → (M.linkMarking.ends r)[k]? = some x →
        ∃ m, r = Sum.inr (Sum.inl (f m)) ∧ ∃ t ∈ Icc (a m) (b m),
          M.mark (M.linkIndex x) = circlePoint (i m) t ∧ (k = 0 ∧ t = a m ∨ k = 1 ∧ t = b m) := by
      rintro (c | a' | l) x k hk hx
      · exact absurd hk (hc' c)
      · obtain ⟨m, rfl⟩ := ha a' hk
        refine ⟨m, rfl, ?_⟩
        rcases k with _ | _ | k
        · obtain rfl := Option.some.inj hx
          exact ⟨_, hl m, h3 m, Or.inl ⟨rfl, rfl⟩⟩
        · obtain rfl := Option.some.inj hx
          exact ⟨_, hr m, h4 m, Or.inr ⟨rfl, rfl⟩⟩
        · simp [LinkMarking.ends] at hx
      · simp [LinkMarking.ends] at hx
    intro x _ r r' h5 h6 k k' hk hk'
    obtain ⟨m, rfl, t, ht, h7, h8⟩ := key r x k h5 hk
    obtain ⟨m', rfl, t', ht', h9, h10⟩ := key r' x k' h6 hk'
    obtain ⟨rfl, rfl⟩ := hF.eq_of_eq ht ht' (h7.symm.trans h9)
    have hlt := hF.lt m
    refine ⟨rfl, ?_⟩
    rcases h8 with ⟨rfl, h8⟩ | ⟨rfl, h8⟩ <;> rcases h10 with ⟨rfl, h10⟩ | ⟨rfl, h10⟩
    · rfl
    · exact absurd (h8.symm.trans h10) hlt.ne
    · exact absurd (h10.symm.trans h8) hlt.ne
    · rfl

/-- If the first link runs in strands with two crossings each over the region, and the sides between
the crossings are those of a face, then exactly the crossings and sides of this face are not
matched. -/
theorem boundsFace (hF : HasFace F V i a b u v) :
    (ofMarks τ).BoundsFace (Nat.card κ) ∧ (ofMarks τ).HasDistinctBoundary ∧
      ∀ c, F.dartPoint (c, 0) ∈ V → matchEnds τ (Sum.inl c) = none := by
  have hb := h.mem_range_mark hF.toHasStrands
  obtain ⟨d, hd, hs, hi⟩ := hF.exists_face
  have hm : ∀ {d}, IsSide F i u v d → τ (M.linkMarking.markAt d) = none := fun ⟨m, hd⟩ => by
    obtain ⟨t, ht, e⟩ := hF.exists_markAt_eq (M := M) hd
    rw [h.eq_none_iff, ← e]
    exact hF.mem_of_mem ⟨(hF.left_mem m).1.trans ht.1, ht.2.trans (hF.right_mem m).2⟩
  have hc : ∀ c, F.dartPoint (c, 0) ∈ V → matchEnds τ (Sum.inl c) = none := fun c hc => by
    obtain ⟨k, hk⟩ := hF.exists_isSide hc
    refine Option.eq_none_iff_forall_not_mem.2 fun r hr => ?_
    obtain ⟨h3, h4⟩ := List.forall₂_iff_get.1 (mem_matchEnds.1 hr).1
    obtain ⟨j, hj, h5⟩ := List.getElem_of_mem (markAt_mem_ends M.linkMarking c k)
    have h6 := h4 j hj (h3 ▸ hj)
    rw [List.get_eq_getElem, h5, hm hk] at h6
    exact Option.not_mem_none _ h6
  have ha : ∀ a', matchEnds τ (Sum.inr (Sum.inl a')) ≠ none := fun a' ha => by
    have h5 := hn _ (List.get_mem M.linkMarking.linkArcs a')
    obtain ⟨m, -, -, h6⟩ := hF.exists_eq_of_runs (h.runs_of_eq_none ha).1 h5.1 h5.2
    exact h6 _ (hF.left_mem m) (Or.inl ((circlePoint_mem_range_iff F).2
      ((hF.mem_crossings_iff (hF.left_mem m)).2 (Or.inl rfl))))
  have hc' : ∀ c, matchEnds τ (Sum.inl c) = none ↔ F.dartPoint (c, 0) ∈ V := fun c => by
    refine ⟨fun h3 => ?_, hc c⟩
    by_contra h4
    obtain ⟨c', h5, -⟩ := h.exists_crossing h4
    rw [h3] at h5
    exact Option.not_mem_none _ h5
  have hV : ∀ {d}, IsSide F i u v d → F.dartPoint (d.1, 0) ∈ V := fun {d} ⟨m, hd⟩ => by
    rw [dartPoint_eq_of_fst_eq F (d := (d.1, 0)) (e := d) rfl, ← planePoint_dartPoint]
    rcases hd with ⟨hd, -⟩ | ⟨hd, -⟩ <;> rw [hd]
    exacts [hF.mem_of_mem (hF.left_mem m), hF.mem_of_mem (hF.right_mem m)]
  refine ⟨⟨⟨?_, ?_, ?_⟩, d, hd, fun j hj => ⟨hc _ (hV (hs j hj)), hm (hs j hj)⟩, hi⟩, ?_, hc⟩
  · exact (Nat.card_congr (Equiv.subtypeEquivRight hc')).trans (hF.card_crossings)
  · exact Nat.card_eq_zero.2 (Or.inl ⟨fun a' => ha a'.1 a'.2⟩)
  · exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ => h.eq_none_iff)).trans
      (hF.card_marks hb hn)
  · intro x hx r r' hr hr' k k' hk hk'
    have key : ∀ {r : M.linkMarking.Position}, matchEnds τ r = none →
        ∀ {k : ℕ}, (M.linkMarking.ends r)[k]? = some x → ∃ c, r = Sum.inl c := by
      rintro (c | a' | l) hr k hk
      · exact ⟨c, rfl⟩
      · exact absurd hr (ha a')
      · simp [LinkMarking.ends] at hk
    obtain ⟨c, rfl⟩ := key hr hk
    obtain ⟨c', rfl⟩ := key hr' hk'
    obtain ⟨j, rfl, hj⟩ := exists_markAt_eq_of_getElem? hk
    obtain ⟨j', rfl, hj'⟩ := exists_markAt_eq_of_getElem? hk'
    have h3 : ∀ {c j}, matchEnds τ (Sum.inl c) = none → F.dartPoint (c, j) ∈ V := fun {c j} h3 => by
      rw [dartPoint_eq_of_fst_eq F (d := (c, j)) (e := (c, 0)) rfl]
      exact (hc' c).1 h3
    have h4 := hF.eq_of_markAt_eq hb hn (h3 hr) (h3 hr')
      (fun h4 => hx (hj ▸ h.eq_none_iff.2 h4)) (hj.trans hj'.symm)
    obtain rfl : c = c' := congrArg Prod.fst h4
    rw [add_left_cancel (congrArg Prod.snd h4)]
    exact ⟨rfl, rfl⟩

/-- If a relation of darts exchanges the two crossings of every strand, then the mark at the end of
a strand in the first link is matched with the one next to the dart related to the inner dart. -/
theorem markAt_mem_of_exchange {u' v' : κ → ℝ} (hF : HasFace F V i a b u v)
    (hG : HasFace G V i' a b u' v')
    (hn' : ∀ y ∈ M'.linkMarking.linkArcs, planePoint G (M'.mark (M'.linkIndex y.1)) ∉ V ∧
      planePoint G (M'.mark (M'.linkIndex y.2)) ∉ V)
    (he : ∀ m, planePoint F (circlePoint (i m) (a m)) = planePoint G (circlePoint (i' m) (a m)) ∧
      planePoint F (circlePoint (i m) (b m)) = planePoint G (circlePoint (i' m) (b m)))
    {R : X.1.Dart → Y.1.Dart → Prop} (hR : ∀ d d', R d d' → Y.2.out d' = X.2.out d ∧ ∀ m,
      (dartPoint F (.inl d) = circlePoint (i m) (u m) →
        dartPoint G (.inl d') = circlePoint (i' m) (v' m)) ∧
      (dartPoint F (.inl d) = circlePoint (i m) (v m) →
        dartPoint G (.inl d') = circlePoint (i' m) (u' m)))
    {d : X.1.Dart} (hd : F.dartPoint d ∈ V) (hm : τ (M.linkMarking.markAt d) ≠ none)
    {d' : Y.1.Dart} (hd' : R (X.1.edge (X.1.opp d)) d') :
    M'.linkMarking.markAt d' ∈ τ (M.linkMarking.markAt d) := by
  have hb := h.mem_range_mark hF.toHasStrands
  have hb' := h.symm.mem_range_mark hG.toHasStrands
  rw [Ne, h.eq_none_iff] at hm
  have ho : dartPoint F (.inl (X.1.opp d)) = dartPoint F (.inl d) :=
    congrArg₂ circlePoint (F.isMarking.comp_opp d) (F.isMarking.par_opp d)
  rw [h.mem_iff]
  refine ⟨?_, hm⟩
  obtain ⟨h1, h2⟩ := hR _ _ hd'
  obtain ⟨m, ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩⟩ := hF.exists_end hb hn hd hm
  · obtain ⟨e, he1, he2⟩ := exists_dartPoint_eq F
      ((hF.mem_crossings_iff (hF.right_mem m)).2 (Or.inr rfl)) false
    have h6 : X.1.edge (X.1.opp d) = e := hF.edge_eq (ho.trans h4)
      ((X.2.out_opp d).trans (by rw [h5]; rfl)) he1 he2
    rw [h6] at h1 h2
    rw [← h3, (he m).1, hG.markAt_eq_left hb' hn' ((h2 m).2 he1) (h1.trans he2)]
  · obtain ⟨e, he1, he2⟩ := exists_dartPoint_eq F
      ((hF.mem_crossings_iff (hF.left_mem m)).2 (Or.inl rfl)) true
    have h6 : X.1.edge (X.1.opp d) = e := by
      rw [← hF.edge_eq he1 he2 (ho.trans h4) ((X.2.out_opp d).trans (by rw [h5]; rfl)),
        X.1.edge_edge]
    rw [h6] at h1 h2
    rw [← h3, (he m).2, hG.markAt_eq_right hb' hn' ((h2 m).1 he1) (h1.trans he2)]

end MarkedLinksAgreeOff

end FurtherTheorems.TangleCobordism
