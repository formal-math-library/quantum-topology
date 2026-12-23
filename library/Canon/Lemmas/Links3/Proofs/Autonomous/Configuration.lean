import Canon.Lemmas.Autonomous.Sweep.Bridge

/-!
# Which configurations are diagrams

The proofs on the graphical language of autonomous categories use configurations: lists of edges,
boxes, inputs and outputs without any law.  A configuration is that of a diagram exactly when it
satisfies the laws of a diagram for vertical sweep lines, its inputs lie on a vertical line and so
do its outputs, both listed from top to bottom, and no edge at them is vertical.

## Main result

* `exists_cfg_eq_iff`
-/

namespace Published3.Links.Configuration

open _root_.Autonomous

universe u

variable {S : Signature.{u}}

/-- For vertical sweep lines the directions of the edges are those of a diagram. -/
theorem runsAt_zero (v : ℝ × ℝ) (n : ℤ) : RunsAt 0 v n ↔ Runs v n := by
  simp [RunsAt, Runs, Fwd, lev, Forward]

/-- For vertical sweep lines the edges at a box are those of a diagram. -/
theorem isFanAt_zero {α : Type u} (edges : List (Edge α)) (p : ℝ × ℝ) (s : ℝ)
    (ws : List (α × ℤ)) : IsFanAt 0 Edge.num edges p s ws ↔ IsFan edges p s ws := by
  simp only [IsFanAt, IsFan, lev_zero, Prod.fst_sub, Edge.label]

/-- The vertices of a configuration lie in a square. -/
theorem exists_forall_isVertex (C : Cfg S) :
    ∃ r > 0, ∀ p, C.IsVertex p → |p.1| < r ∧ |p.2| < r := by
  let l := C.edges.map Edge.src ++ C.edges.map Edge.tgt ++ C.boxes.map Prod.fst
  have hl : ∀ p, C.IsVertex p → p ∈ l := by
    rintro p (⟨e, he, rfl | rfl⟩ | hp)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))
    · exact List.mem_append_right _ hp
  obtain ⟨r, hr⟩ := ((l.finite_toSet).image fun p => max |p.1| |p.2|).bddAbove
  refine ⟨|r| + 1, by positivity, fun p hp => ?_⟩
  have h := hr ⟨p, hl p hp, rfl⟩
  have h1 := le_abs_self r
  exact ⟨by linarith [le_max_left |p.1| |p.2|], by linarith [le_max_right |p.1| |p.2|]⟩

/-- **The configurations of diagrams.**  A configuration belongs to a diagram exactly when it obeys
the laws for vertical sweep lines, its inputs and its outputs are listed from top to bottom on two
vertical lines, and no edge that ends there is vertical. -/
theorem exists_cfg_eq_iff (C : Cfg S) :
    (∃ D : Diagram S, D.cfg = C) ↔ C.Valid 0 Edge.num ∧
      (C.ins.Pairwise fun x y => x.1.1 = y.1.1 ∧ y.1.2 < x.1.2) ∧
      (C.outs.Pairwise fun x y => x.1.1 = y.1.1 ∧ y.1.2 < x.1.2) ∧
      ∀ e ∈ C.edges, ∀ p, e.EndsAt p → C.IsIn p ∨ C.IsOut p → e.src.1 ≠ e.tgt.1 := by
  constructor
  · rintro ⟨D, rfl⟩
    refine ⟨D.cfg_valid, List.pairwise_map.2 (D.ins_sorted.imp fun h => ⟨rfl, h⟩),
      List.pairwise_map.2 (D.outs_sorted.imp fun h => ⟨rfl, h⟩), ?_⟩
    rintro e he p hp (h | h)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact (D.edge_ins e he _ hp rfl).2
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact (D.edge_outs e he _ hp rfl).2
  · rintro ⟨hC, hi, ho, hv⟩
    obtain ⟨r, hr, hV⟩ := exists_forall_isVertex C
    have hline : ∀ l : List ((ℝ × ℝ) × S.Obj × ℤ),
        (l.Pairwise fun x y => x.1.1 = y.1.1 ∧ y.1.2 < x.1.2) → ∀ x ∈ l, ∀ y ∈ l, x.1.1 = y.1.1 :=
      fun l hl x hx y hy => List.Pairwise.forall_of_forall_of_flip (R := fun x y => x.1.1 = y.1.1)
        (fun _ _ => rfl) (hl.imp And.left) (hl.imp fun h => h.1.symm) hx hy
    have hI := hline _ hi
    have hO := hline _ ho
    have hIV : ∀ x ∈ C.ins, C.IsVertex x.1 := fun x hx => by
      obtain ⟨e, he, h, -⟩ := hC.ins_edge x hx
      exact Or.inl ⟨e, he, h⟩
    have hOV : ∀ x ∈ C.outs, C.IsVertex x.1 := fun x hx => by
      obtain ⟨e, he, h, -⟩ := hC.outs_edge x hx
      exact Or.inl ⟨e, he, h⟩
    -- no input is an output
    have hIO : ∀ x ∈ C.ins, ¬ C.IsOut x.1 := by
      intro x hx hx'
      obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hx'
      have key : ∀ z, C.IsVertex z → z.1 ≠ x.1.1 → False := fun z hz hne => by
        have h1 := hC.ins_before x hx z hz fun h => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
          exact hne (hI w hw x hx)
        have h2 := hC.outs_after y hy z hz fun h => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
          exact hne ((hO w hw y hy).trans (congrArg Prod.fst hxy))
        rw [hxy] at h2
        exact h1.not_gt h2
      obtain ⟨e, he, h, -⟩ := hC.ins_edge x hx
      have hne := hv e he _ h (Or.inl (List.mem_map_of_mem hx))
      rcases h with h | h
      · exact key e.tgt (Or.inl ⟨e, he, Or.inr rfl⟩) (h ▸ hne.symm)
      · exact key e.src (Or.inl ⟨e, he, Or.inl rfl⟩) (h ▸ hne)
    -- the sides of the rectangle
    obtain ⟨a, ha, ha', ha''⟩ : ∃ a, (∀ x ∈ C.ins, x.1.1 = a) ∧
        (∀ q, C.IsVertex q → ¬ C.IsIn q → a < q.1) ∧ (a = -r ∨ ∃ x ∈ C.ins, x.1.1 = a) := by
      rcases C.ins.eq_nil_or_concat with h | ⟨l, x, h⟩
      · exact ⟨-r, by simp [h], fun q hq _ => (abs_lt.1 (hV q hq).1).1, Or.inl rfl⟩
      · have hx : x ∈ C.ins := by simp [h]
        refine ⟨x.1.1, fun y hy => hI y hy x hx, fun q hq hq' => ?_, Or.inr ⟨x, hx, rfl⟩⟩
        simpa only [lev_zero] using hC.ins_before x hx q hq hq'
    obtain ⟨b, hb, hb', hb''⟩ : ∃ b, (∀ x ∈ C.outs, x.1.1 = b) ∧
        (∀ q, C.IsVertex q → ¬ C.IsOut q → q.1 < b) ∧ (b = r ∨ ∃ x ∈ C.outs, x.1.1 = b) := by
      rcases C.outs.eq_nil_or_concat with h | ⟨l, x, h⟩
      · exact ⟨r, by simp [h], fun q hq _ => (abs_lt.1 (hV q hq).1).2, Or.inl rfl⟩
      · have hx : x ∈ C.outs := by simp [h]
        refine ⟨x.1.1, fun y hy => hO y hy x hx, fun q hq hq' => ?_, Or.inr ⟨x, hx, rfl⟩⟩
        simpa only [lev_zero] using hC.outs_after x hx q hq hq'
    have hab : a < b := by
      rcases ha'' with rfl | ⟨x, hx, rfl⟩ <;> rcases hb'' with rfl | ⟨y, hy, rfl⟩
      · linarith
      · exact (abs_lt.1 (hV _ (hOV y hy)).1).1
      · exact (abs_lt.1 (hV _ (hIV x hx)).1).2
      · exact hb' _ (hIV x hx) (hIO x hx)
    have hle : ∀ q, C.IsVertex q → a ≤ q.1 ∧ q.1 ≤ b ∧ -r < q.2 ∧ q.2 < r := fun q hq => by
      refine ⟨?_, ?_, abs_lt.1 (hV q hq).2⟩
      · by_cases h : C.IsIn q
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
          exact (ha x hx).ge
        · exact (ha' q hq h).le
      · by_cases h : C.IsOut q
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
          exact (hb x hx).le
        · exact (hb' q hq h).le
    have hin : ∀ {q}, C.IsIn q → q.1 = a := fun h => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact ha x hx
    have hout : ∀ {q}, C.IsOut q → q.1 = b := fun h => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact hb x hx
    have hE : ∀ e ∈ C.edges, ∀ p, e.EndsAt p → C.IsVertex p := fun e he p hp => Or.inl ⟨e, he, hp⟩
    have hB : ∀ c ∈ C.boxes, C.IsVertex c.1 := fun c hc => Or.inr (List.mem_map_of_mem hc)
    refine ⟨{ left := a, right := b, bottom := -r, top := r, edges := C.edges, boxes := C.boxes
              ins := C.ins.map fun x => (x.1.2, x.2), outs := C.outs.map fun x => (x.1.2, x.2)
              left_lt_right := hab
              bottom_lt_top := by linarith
              edges_nodup := hC.edges_nodup
              boxes_nodup := hC.boxes_nodup
              edge_ne := fun e he h => by
                have := hC.runs e he
                simp [h, RunsAt, Fwd, lev] at this
              edge_runs := fun e he => (runsAt_zero _ _).1 (hC.runs e he)
              edge_mem := fun e he p hp => hle p (hE e he p hp)
              box_mem := fun c hc => ⟨ha' _ (hB c hc) (hC.box_inner c hc).1,
                hb' _ (hB c hc) (hC.box_inner c hc).2, (hle _ (hB c hc)).2.2⟩
              planar := hC.planar
              box_planar := hC.box_planar
              joint_tgt := fun e he h1 h2 h3 =>
                hC.joint_tgt e he h3 (fun h => h1.ne' (hin h)) fun h => h2.ne (hout h)
              joint_src := fun e he h1 h2 h3 =>
                hC.joint_src e he h3 (fun h => h1.ne' (hin h)) fun h => h2.ne (hout h)
              tgt_inj := hC.tgt_inj
              src_inj := hC.src_inj
              joint_mem := fun e he e' he' h =>
                ⟨ha' _ (hE e he _ (Or.inr rfl)) (hC.joint_inner e he e' he' h).1,
                  hb' _ (hE e he _ (Or.inr rfl)) (hC.joint_inner e he e' he' h).2⟩
              ins_sorted := List.pairwise_map.2 (hi.imp And.right)
              outs_sorted := List.pairwise_map.2 (ho.imp And.right)
              ins_edge := fun x hx => by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
                obtain ⟨e, he, h⟩ := hC.ins_edge y hy
                exact ⟨e, he, ha y hy ▸ h⟩
              outs_edge := fun x hx => by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
                obtain ⟨e, he, h⟩ := hC.outs_edge y hy
                exact ⟨e, he, hb y hy ▸ h⟩
              edge_ins := fun e he p hp h => by
                have h' : C.IsIn p := by_contra fun h' => (ha' p (hE e he p hp) h').ne' h
                exact ⟨List.mem_map_of_mem (hC.edge_ins e he p hp h'), hv e he p hp (Or.inl h')⟩
              edge_outs := fun e he p hp h => by
                have h' : C.IsOut p := by_contra fun h' => (hb' p (hE e he p hp) h').ne h
                exact ⟨List.mem_map_of_mem (hC.edge_outs e he p hp h'), hv e he p hp (Or.inr h')⟩
              box_side := fun c hc e he h h' => hC.box_side c hc e he h (by
                rw [lev_zero, Prod.fst_sub, h', sub_self])
              box_dom := fun b hb => (isFanAt_zero _ _ _ _).1 (hC.box_dom b hb)
              box_cod := fun b hb => (isFanAt_zero _ _ _ _).1 (hC.box_cod b hb) }, ?_⟩
    have h1 : ∀ (l : List ((ℝ × ℝ) × S.Obj × ℤ)) (c : ℝ), (∀ x ∈ l, x.1.1 = c) →
        (l.map fun x => (x.1.2, x.2)).map (fun x => ((c, x.1), x.2)) = l := fun l c h => by
      rw [List.map_map]
      exact (List.map_congr_left fun x hx => by rw [← h x hx]; rfl).trans (List.map_id l)
    exact congrArg₂ (Cfg.mk C.edges C.boxes) (h1 _ a ha) (h1 _ b hb)

end Published3.Links.Configuration
