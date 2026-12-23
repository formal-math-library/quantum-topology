/-
The darts that the strands of a sliced planar code reach.
-/
import Canon.Lemmas.FoamCategories.Sl2.Slicing
import Canon.Lemmas.FoamCategories.Sl2.SlicedShift

/-!
# Labels on a sliced planar code

Every end of the word of a slice gets as label the dart that the strand entering there comes to,
if there is one.  The labels change by the arc map along a strand of a piece without crossing and
across a line, and at the ends of the crossings they are the darts of the crossing.  A marked
entry of the line and the left end of every maximum fall into a crossing.

## Main results

* `FoamCat.Slice.exists_isLabelling`: the labels.
* `FoamCat.IsLabelling.circle`: the labels with a circle on top.
* `FoamCat.Slice.falls`: the strands that fall into crossings.
-/

namespace FoamCat

open Diagram Sliced

variable {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {isOver : Fin n × ZMod 4 → Bool}
  {w : List (List Elementary)}

/-- An end of a row with one piece between vertical strands lies on a strand to the left of the
piece, on the piece, or on a strand to the right of it. -/
theorem sliceRow_end_cases (x y : ℕ) (e : Elementary) (b : Bool) (a : ℕ)
    (ha : a < simpleEnds (sliceRow x e y) b) :
    (∃ (s₁ s₂ : List Elementary), sliceRow x e y = s₁ ++ .id :: s₂ ∧ a = simpleEnds s₁ b + 0 ∧
      simpleEnds s₁ (!b) = a ∧ a < x) ∨
    (∃ loc, loc < e.ends b ∧ a = x + loc) ∨
    (∃ (r : ℕ) (s₁ s₂ : List Elementary), sliceRow x e y = s₁ ++ .id :: s₂ ∧
      a = simpleEnds s₁ b + 0 ∧ simpleEnds s₁ (!b) = x + e.ends (!b) + r ∧
      a = x + e.ends b + r ∧ r < y) := by
  have hid : ∀ (m : ℕ) (c : Bool), simpleEnds (List.replicate m Elementary.id) c = m :=
    fun m c => by simp [simpleEnds, Elementary.ends]
  rw [sliceRow, simpleEnds_append_cons, hid, hid] at ha
  rcases Nat.lt_or_ge a x with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine Or.inl ⟨List.replicate a .id, List.replicate t .id ++ e :: List.replicate y .id, ?_,
      by rw [hid, Nat.add_zero], hid _ _, h⟩
    rw [sliceRow, show a + t + 1 = a + (t + 1) by omega, List.replicate_add, List.replicate_succ,
      List.append_assoc, List.cons_append]
  rcases Nat.lt_or_ge a (x + e.ends b) with h' | h'
  · exact Or.inr (Or.inl ⟨a - x, by omega, by omega⟩)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h'
  have hr : r < y := by omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hr
  refine Or.inr (Or.inr ⟨r, List.replicate x .id ++ e :: List.replicate r .id,
    List.replicate t .id, ?_, ?_, ?_, rfl, hr⟩)
  · rw [sliceRow, show r + t + 1 = r + (t + 1) by omega, List.replicate_add, List.replicate_succ,
      List.append_assoc, List.cons_append]
  · rw [simpleEnds_append_cons, hid, hid, Nat.add_zero]
  · rw [simpleEnds_append_cons, hid, hid]

/-- The labels of the ends of one row, from the darts of the lines above and below it. -/
def rowLabel (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (top bot : List (Option (Fin n × ZMod 4)))
    (x : Bool × ℕ) : Option (Fin n × ZMod 4) :=
  if x.1 then top[x.2]?.join.map edge else bot[x.2]?.join

/-- The four ends of a crossing with the bottom left dart `d`: their darts and its kind. -/
def quad (isOver : Fin n × ZMod 4 → Bool) (d : Fin n × ZMod 4) :
    List (Option (Fin n × ZMod 4) × Bool) :=
  [0, 1, 2, 3].map fun j : ZMod 4 => (some (d.1, d.2 + j), !isOver d)

/-- `val` labels the ends of the word `w`, whose upper line is `line` and whose crossings, in
reading order, have the bottom left darts `ks`. -/
structure IsLabelling (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (isOver : Fin n × ZMod 4 → Bool)
    (w : List (List Elementary)) (line : List (Option (Fin n × ZMod 4)))
    (ks : List (Fin n × ZMod 4)) (val : ℕ × Bool × ℕ → Option (Fin n × ZMod 4)) : Prop where
  top : ∀ a, val (0, true, a) = line[a]?.join.map edge
  exit : ∀ g, IsEnd w g → isCrossEnd w g = false → val (Sliced.exit w g) = (val g).map edge
  line : ∀ j a, j + 1 < w.length → val (j + 1, true, a) = (val (j, false, a)).map edge
  darts : (dartEnds w).map (fun g => (val g, isNegEnd w g)) = ks.flatMap (quad isOver)

variable {line line' : List (Option (Fin n × ZMod 4))} {ks : List (Fin n × ZMod 4)}
  {val : ℕ × Bool × ℕ → Option (Fin n × ZMod 4)}

/-- A row put on top of a labelled word. -/
theorem IsLabelling.cons (h : IsLabelling edge isOver w line ks val) (s : List Elementary)
    {new : List (Fin n × ZMod 4)}
    (hexit : ∀ b a, a < simpleEnds s b → isCrossEnd [s] (0, b, a) = false →
      rowLabel edge line' line (simpleThrough s (b, a)) =
        (rowLabel edge line' line (b, a)).map edge)
    (hdarts : (dartEnds [s]).map (fun g => (rowLabel edge line' line g.2, isNegEnd [s] g)) =
      new.flatMap (quad isOver)) :
    ∃ val', IsLabelling edge isOver (s :: w) line' (new ++ ks) val' := by
  refine ⟨fun g => if g.1 = 0 then rowLabel edge line' line g.2 else val (g.1 - 1, g.2),
    fun a => rfl, ?_, ?_, ?_⟩
  · rintro ⟨_ | j, b, a⟩ hg hc
    · exact hexit b a hg hc
    · have hg' : IsEnd w (j, b, a) := by simpa [IsEnd, layer_cons_succ] using hg
      have hc' : isCrossEnd w (j, b, a) = false :=
        (isCrossEnd_bump (s := s) (g := (j, b, a))).symm.trans hc
      simpa [Sliced.exit, layer_cons_succ] using h.exit _ hg' hc'
  · rintro (_ | j) a hj
    · simpa [rowLabel] using h.top a
    · simpa using h.line j a (by simpa using hj)
  · rw [dartEnds_cons, List.map_append, List.map_map, List.flatMap_append, ← hdarts, ← h.darts]
    congr 1
    refine List.map_congr_left fun g hg => ?_
    obtain ⟨j, b, a⟩ := g
    obtain rfl : j = 0 := by
      simpa using lt_length_of_lt_simpleEnds (mem_dartEnds_iff.1 hg).1
    rfl

/-- A row with one piece between vertical strands put on top of a labelled word. -/
theorem IsLabelling.sliceRow (hee : ∀ d, edge (edge d) = d)
    {A bot top C : List (Option (Fin n × ZMod 4))}
    (h : IsLabelling edge isOver w (A ++ bot ++ C) ks val) (e : Elementary)
    (hbot : bot.length = e.ends false) (htop : top.length = e.ends true)
    (hexit : e.isCross = false → ∀ b loc, loc < e.ends b →
      rowLabel edge top bot (e.through (b, loc)) = (rowLabel edge top bot (b, loc)).map edge)
    {new : List (Fin n × ZMod 4)}
    (hdarts : e.isCross = true → [(false, 0), (false, 1), (true, 1), (true, 0)].map
      (fun x => (rowLabel edge top bot x, decide (e = Elementary.crossNeg))) =
        new.flatMap (quad isOver)) (hnew : e.isCross = false → new = []) :
    ∃ val', IsLabelling edge isOver (FoamCat.sliceRow A.length e C.length :: w) (A ++ top ++ C)
      (new ++ ks) val' := by
  have hid : ∀ (m : ℕ) (c : Bool), simpleEnds (List.replicate m Elementary.id) c = m :=
    fun m c => by simp [simpleEnds, Elementary.ends]
  have hlen : ∀ c, (if c then top else bot).length = e.ends c := fun c => by cases c <;> simpa
  have hmid : ∀ c loc, loc < e.ends c →
      rowLabel edge (A ++ top ++ C) (A ++ bot ++ C) (c, A.length + loc) =
        rowLabel edge top bot (c, loc) := by
    intro c loc hloc
    cases c <;> simp only [rowLabel, if_true, if_false, Bool.false_eq_true, List.append_assoc] <;>
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by omega)]
  have hstrand : Elementary.id.isCross = false := rfl
  have hmap : ∀ o : Option (Fin n × ZMod 4), (o.map edge).map edge = o := fun o => by
    cases o <;> simp [hee]
  refine h.cons _ (fun b a ha hc => ?_) ?_
  · rcases sliceRow_end_cases _ _ e b a ha with ⟨s₁, s₂, hs, ha₁, hs₁, hax⟩ | ⟨loc, hloc, rfl⟩ |
      ⟨r, s₁, s₂, hs, ha₁, hs₁, har, -⟩
    · have hthr : simpleThrough (FoamCat.sliceRow A.length e C.length) (b, a) = (!b, a) := by
        conv_lhs => rw [hs, ha₁, simpleThrough_append_cons _ _ _ _ _ (by simp [Elementary.ends])]
        cases b <;> simp_all [Elementary.through]
      rw [hthr]
      cases b <;> simp [rowLabel, List.append_assoc, List.getElem?_append_left hax, hmap]
    · have hthr := simpleThrough_append_cons (List.replicate A.length .id)
        (List.replicate C.length .id) e b loc hloc
      rw [hid, hid] at hthr
      have he : e.isCross = false := by
        have := isCrossEnd_of_piece (w := [FoamCat.sliceRow A.length e C.length]) (j := 0) rfl b
          hloc
        rw [hid] at this
        rw [← this]
        exact hc
      rw [FoamCat.sliceRow, hthr, hmid _ _ (Elementary.through_snd_lt hloc), hmid _ _ hloc,
        Prod.mk.eta]
      exact hexit he b loc hloc
    · have hthr : simpleThrough (FoamCat.sliceRow A.length e C.length) (b, a) =
          (!b, A.length + e.ends (!b) + r) := by
        conv_lhs => rw [hs, ha₁, simpleThrough_append_cons _ _ _ _ _ (by simp [Elementary.ends])]
        cases b <;> simp_all [Elementary.through]
      have hr : ∀ c, rowLabel edge (A ++ top ++ C) (A ++ bot ++ C) (c, A.length + e.ends c + r) =
          if c then C[r]?.join.map edge else C[r]?.join := fun c => by
        have := hlen c
        cases c <;> simp only [rowLabel, if_true, if_false, Bool.false_eq_true] at this ⊢ <;>
          rw [List.getElem?_append_right (by simp; omega)] <;>
          simp [this]
      rw [hthr, har, hr, hr]
      cases b <;> simp [hmap]
  · cases he : e.isCross with
    | false =>
      have hlen0 : dartEnds [FoamCat.sliceRow A.length e C.length] = [] := by
        rw [← List.length_eq_zero_iff, length_dartEnds]
        simp [FoamCat.sliceRow, List.countP_replicate, he, hstrand]
      rw [hlen0, hnew he]
      rfl
    | true =>
      obtain ⟨L₁, L₂, hd, hL₁, -⟩ := exists_dartEnds_eq [FoamCat.sliceRow A.length e C.length] 0
        (List.replicate A.length .id) (List.replicate C.length .id) e rfl he
      have hlen4 := congrArg List.length hd
      rw [length_dartEnds, List.length_append, List.length_append,
        length_pieceEnds_of_isCross he, hL₁] at hlen4
      simp [FoamCat.sliceRow, crossingsBefore, List.countP_replicate, he, hstrand] at hlen4 hL₁
      subst hL₁
      subst hlen4
      rw [hd, List.nil_append, List.append_nil, ← hdarts he, hid, hid]
      have hneg : ∀ c loc, loc < e.ends c →
          isNegEnd [FoamCat.sliceRow A.length e C.length] (0, c, A.length + loc) =
            decide (e = Elementary.crossNeg) := by
        intro c loc hloc
        have := pieceAt_eq [FoamCat.sliceRow A.length e C.length] 0 _ _ e rfl c loc hloc
        rw [hid] at this
        rw [isNegEnd, this]
        cases e <;> simp_all [Elementary.isCross]
      have h2 : ∀ c, e.ends c = 2 := fun c => by
        cases e <;> cases c <;> simp_all [Elementary.ends, Elementary.isCross]
      simp only [pieceEnds, h2, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
        List.map_nil, List.reverse_cons, List.reverse_nil, List.cons_append,
        List.cons.injEq, and_true, Prod.mk.injEq, Nat.add_zero]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      all_goals first
        | (refine hneg _ _ ?_; rw [h2]; omega)
        | (refine hmid _ _ ?_; rw [h2]; omega)
        | exact hneg _ 0 (by rw [h2]; omega)
        | exact hmid _ 0 (by rw [h2]; omega)

/-- **Labels on a slice.**  The word of a slice is a sliced tangle diagram, and its ends have
labels. -/
theorem Slice.exists_isLabelling (hee : ∀ d, edge (edge d) = d)
    {cs : List (Fin n)}
    {L : List ((Fin n × ZMod 4) × Bool)} (h : Slice edge isOver w cs L) :
    IsSliced w 0 L.length ∧ ∃ ks val, ks.map Prod.fst = cs ∧
      IsLabelling edge isOver w (L.map fun x => some x.1) ks val := by
  induction h with
  | nil =>
    exact ⟨rfl, [], fun _ => none, rfl, fun a => by simp,
      fun g hg => by simp [IsEnd, layer, simpleEnds] at hg, fun j a hj => by simp at hj, rfl⟩
  | @strands w cs L _ ih =>
    obtain ⟨hw, ks, val, hks, hl⟩ := ih
    have hid : ∀ c, simpleEnds (List.replicate L.length Elementary.id) c = L.length :=
      fun c => by simp [simpleEnds, Elementary.ends]
    refine ⟨⟨hid true, by rwa [hid false]⟩, ?_⟩
    have hdarts : dartEnds [List.replicate L.length Elementary.id] = [] := by
      rw [← List.length_eq_zero_iff, length_dartEnds]
      simp [List.countP_replicate, Elementary.isCross]
    obtain ⟨val', hl'⟩ := hl.cons (line' := L.map fun x => some x.1)
      (List.replicate L.length .id) (new := [])
      (fun b a ha _ => by
        rw [hid] at ha
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt ha
        have hthr := simpleThrough_append_cons (List.replicate a .id) (List.replicate t .id) .id b 0
          (by simp [Elementary.ends])
        rw [← List.replicate_succ, ← List.replicate_add, ← Nat.add_assoc, ← ht] at hthr
        have hend : ∀ c, simpleEnds (List.replicate a Elementary.id) c = a :=
          fun c => by simp [simpleEnds, Elementary.ends]
        simp only [hend, Nat.add_zero, Elementary.through] at hthr
        rw [hthr]
        cases b <;> simp [rowLabel, hee, List.getElem?_eq_getElem ha])
      (by rw [hdarts]; rfl)
    exact ⟨ks, val', hks, hl'⟩
  | @birth w cs L₁ L₂ p _ ih =>
    obtain ⟨hw, ks, val, hks, hl⟩ := ih
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [FoamCat.sliceRow, simpleEnds, Elementary.ends]; omega
    · simpa [FoamCat.sliceRow, simpleEnds, Elementary.ends] using hw
    rw [List.map_append] at hl
    obtain ⟨val', hl'⟩ := IsLabelling.sliceRow hee (bot := []) (top := [some p, some (edge p)])
      (new := []) (by simpa using hl) .min rfl rfl
      (fun _ b loc hloc => by
        cases b <;> simp [Elementary.ends] at hloc
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : loc ≤ 1) with rfl | rfl <;>
          simp [rowLabel, Elementary.through, hee])
      (fun h => by simp [Elementary.isCross] at h) fun _ => rfl
    exact ⟨ks, val', hks, by simpa using hl'⟩
  | @death w cs L₁ L₂ p b₀ _ ih =>
    obtain ⟨hw, ks, val, hks, hl⟩ := ih
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [FoamCat.sliceRow, simpleEnds, Elementary.ends]
    · simp only [List.length_append, List.length_cons] at hw
      simp [FoamCat.sliceRow, simpleEnds, Elementary.ends]
      convert hw using 2
      omega
    obtain ⟨val', hl'⟩ := IsLabelling.sliceRow hee (bot := [some p, some (edge p)]) (top := [])
      (A := L₁.map fun x => some x.1) (C := L₂.map fun x => some x.1)
      (new := []) (by simpa using hl) .max rfl rfl
      (fun _ b loc hloc => by
        cases b <;> simp [Elementary.ends] at hloc
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : loc ≤ 1) with rfl | rfl <;>
          simp [rowLabel, Elementary.through, hee])
      (fun h => by simp [Elementary.isCross] at h) fun _ => rfl
    exact ⟨ks, val', hks, by simpa using hl'⟩
  | @crossing w cs L₁ L₂ c i b b' _ ih =>
    obtain ⟨hw, ks, val, hks, hl⟩ := ih
    have hends : ∀ d, (crossPiece (isOver (c, i))).ends d = 2 := fun d => by
      cases d <;> cases isOver (c, i) <;> simp [crossPiece, Elementary.ends]
    have hid : ∀ (m : ℕ) (c : Bool), simpleEnds (List.replicate m Elementary.id) c = m :=
      fun m c => by simp [simpleEnds, Elementary.ends]
    have hcr : (crossPiece (isOver (c, i))).isCross = true := by
      cases isOver (c, i) <;> simp [crossPiece, Elementary.isCross]
    have hneg : decide (crossPiece (isOver (c, i)) = Elementary.crossNeg) = !isOver (c, i) := by
      cases isOver (c, i) <;> simp [crossPiece]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [FoamCat.sliceRow, simpleEnds_append_cons, hends, hid, hid]
      simp only [List.length_append, List.length_cons]
      omega
    · simp only [List.length_append, List.length_cons] at hw
      rw [FoamCat.sliceRow, simpleEnds_append_cons, hends, hid, hid,
        show L₁.length + 2 + L₂.length = L₁.length + (L₂.length + 1 + 1) by omega]
      exact hw
    obtain ⟨val', hl'⟩ := IsLabelling.sliceRow hee (bot := [some (c, i), some (c, i + 1)])
      (top := [some (edge (c, i + 3)), some (edge (c, i + 2))])
      (A := L₁.map fun x => some x.1) (C := L₂.map fun x => some x.1)
      (new := [(c, i)]) (by simpa using hl) (crossPiece (isOver (c, i))) (hends false).symm
      (hends true).symm (fun h => by rw [hcr] at h; simp at h)
      (fun _ => by simp [quad, rowLabel, hee, hneg]) fun h => by rw [hcr] at h; simp at h
    exact ⟨(c, i) :: ks, val', by simp [hks], by simpa using hl'⟩

/-- The labels with a circle on top: its ends have none. -/
theorem IsLabelling.circle (h : IsLabelling edge isOver w [] ks val) :
    ∃ val', IsLabelling edge isOver (circleWord w) [] ks val' := by
  have hrow : ∀ s : List Elementary, s.countP Elementary.isCross = 0 → dartEnds [s] = [] :=
    fun s hs => by
      rw [← List.length_eq_zero_iff, length_dartEnds]
      simp [hs]
  obtain ⟨v₁, h₁⟩ := h.cons (line' := [none, none]) [.min] (new := [])
    (fun b a ha _ => by
      cases b <;> simp [simpleEnds, Elementary.ends] at ha
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : a ≤ 1) with rfl | rfl <;> rfl)
    (by rw [hrow _ rfl]; rfl)
  obtain ⟨v₂, h₂⟩ := h₁.cons (line' := []) [.max] (new := [])
    (fun b a ha _ => by
      cases b <;> simp [simpleEnds, Elementary.ends] at ha
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : a ≤ 1) with rfl | rfl <;> rfl)
    (by rw [hrow _ rfl]; rfl)
  exact ⟨v₂, h₂⟩

/-- The strand that enters at `g` falls, through vertical strands and maxima, into a crossing. -/
inductive Falls (w : List (List Elementary)) : ℕ × Bool × ℕ → Prop
  | here {g : ℕ × Bool × ℕ} (h : isCrossEnd w g = true) : Falls w g
  | step {g : ℕ × Bool × ℕ} (h : (Sliced.exit w g).2.1 = false) (h' : Falls w (next w g)) :
      Falls w g

/-- Falling strands fall also below a new row. -/
theorem Falls.bump {g : ℕ × Bool × ℕ} (h : Falls w g) (s : List Elementary) :
    Falls (s :: w) (FoamCat.bump g) := by
  induction h with
  | here h => exact .here (isCrossEnd_bump.trans h)
  | @step g h _ ih =>
    refine .step (by rw [exit_bump]; exact h) ?_
    rwa [next_bump fun h' => absurd h' (by simp [h])]

/-- A falling strand comes to a crossing. -/
theorem Falls.exists_iterate {g : ℕ × Bool × ℕ} (h : Falls w g) :
    ∃ k, isCrossEnd w ((next w)^[k] g) = true := by
  induction h with
  | here h => exact ⟨0, h⟩
  | step _ _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, hk⟩

/-- An upper end of a row falls when it is that of a crossing, or of a vertical strand whose
lower end falls. -/
theorem falls_row {s s₁ s₂ : List Elementary} {a : ℕ} (hs : s = s₁ ++ .id :: s₂)
    (ha : a = simpleEnds s₁ true) (h : Falls w (0, true, simpleEnds s₁ false)) :
    Falls (s :: w) (0, true, a) := by
  have he := exit_eq (s :: w) 0 s₁ s₂ .id (by simp [hs]) true 0 (by simp [Elementary.ends])
  rw [Nat.add_zero, ← ha] at he
  refine .step (by rw [he]; simp [Elementary.through]) ?_
  rw [next, he]
  simpa [Elementary.through, cross, FoamCat.bump] using h.bump s

/-- **Marked strands and maxima fall into crossings.** -/
theorem Slice.falls {cs : List (Fin n)} {L : List ((Fin n × ZMod 4) × Bool)}
    (h : Slice edge isOver w cs L) :
    (∀ a p, L[a]? = some (p, true) → Falls w (0, true, a)) ∧
      ∀ g, IsEnd w g → isMaxEnd w g = true → Falls w (g.1 + 1, true, g.2.2) := by
  have hid : ∀ (m : ℕ) (c : Bool), simpleEnds (List.replicate m Elementary.id) c = m :=
    fun m c => by simp [simpleEnds, Elementary.ends]
  have old : ∀ {w : List (List Elementary)} (s : List Elementary),
      (∀ g, IsEnd w g → isMaxEnd w g = true → Falls w (g.1 + 1, true, g.2.2)) →
      (∀ b a, a < simpleEnds s b → isMaxEnd (s :: w) (0, b, a) = true →
        Falls (s :: w) (1, true, a)) →
      ∀ g, IsEnd (s :: w) g → isMaxEnd (s :: w) g = true →
        Falls (s :: w) (g.1 + 1, true, g.2.2) := by
    rintro w s hw h₀ ⟨_ | j, b, a⟩ hg hm
    · exact h₀ b a hg hm
    · have hg' : IsEnd w (j, b, a) := by simpa [IsEnd, layer_cons_succ] using hg
      exact (hw _ hg' ((isMaxEnd_bump (s := s) (g := (j, b, a))).symm.trans hm)).bump s
  have isMax : ∀ {w : List (List Elementary)} (x y : ℕ) (e : Elementary) (b : Bool) (a : ℕ),
      a < simpleEnds (sliceRow x e y) b → isMaxEnd (sliceRow x e y :: w) (0, b, a) = true →
        e = .max ∧ b = false ∧ a = x := by
    intro w x y e b a ha hm
    rcases sliceRow_end_cases x y e b a ha with ⟨s₁, s₂, hs, ha₁, -, -⟩ | ⟨loc, hloc, rfl⟩ |
      ⟨r, s₁, s₂, hs, ha₁, -, -, -⟩
    case inr.inl =>
      have := pieceAt_eq (sliceRow x e y :: w) 0 (List.replicate x .id) _ e rfl b loc hloc
      rw [hid] at this
      rw [isMaxEnd, this] at hm
      cases e <;> simp at hm
      cases b <;> simp [Elementary.ends] at hloc
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : loc ≤ 1) with rfl | rfl
      · exact ⟨rfl, rfl, rfl⟩
      · simp at hm
    all_goals
      have := pieceAt_eq (sliceRow x e y :: w) 0 s₁ s₂ .id (by simp [hs]) b 0
        (by simp [Elementary.ends])
      rw [← ha₁] at this
      rw [isMaxEnd, this] at hm
      simp at hm
  have through : ∀ {w : List (List Elementary)}
      {A B B' C : List ((Fin n × ZMod 4) × Bool)} (e : Elementary),
      B.length = e.ends false → B'.length = e.ends true →
      (∀ a p, (A ++ B ++ C)[a]? = some (p, true) → Falls w (0, true, a)) →
      (∀ (loc : ℕ) p, B'[loc]? = some (p, true) → e.isCross = true) →
      ∀ a p, (A ++ B' ++ C)[a]? = some (p, true) →
        Falls (sliceRow A.length e C.length :: w) (0, true, a) := by
    intro w A B B' C e hB hB' hw hflag a p hp
    have ha : a < simpleEnds (sliceRow A.length e C.length) true := by
      obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hp
      rw [sliceRow, simpleEnds_append_cons, hid, hid]
      simp only [List.length_append] at h
      omega
    rcases sliceRow_end_cases _ _ e true a ha with ⟨s₁, s₂, hs, ha₁, hs₁, hax⟩ | ⟨loc, hloc, rfl⟩ |
      ⟨r, s₁, s₂, hs, ha₁, hs₁, har, -⟩
    · refine falls_row hs (by simpa using ha₁) ?_
      rw [show simpleEnds s₁ false = a from hs₁]
      refine hw a p ?_
      rw [List.append_assoc, List.getElem?_append_left hax] at hp ⊢
      exact hp
    · rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by omega)] at hp
      refine .here ?_
      have := isCrossEnd_of_piece (w := sliceRow A.length e C.length :: w) (j := 0) rfl true hloc
      rw [hid] at this
      rw [this]
      exact hflag loc p hp
    · refine falls_row hs (by simpa using ha₁) ?_
      rw [show simpleEnds s₁ false = A.length + e.ends false + r from hs₁]
      refine hw _ p ?_
      rw [har, List.getElem?_append_right (by simp; omega)] at hp
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_append, hB, hB'] at hp ⊢
      rw [show A.length + e.ends true + r - (A.length + e.ends true) = r by omega] at hp
      rw [show A.length + e.ends false + r - (A.length + e.ends false) = r by omega]
      exact hp
  induction h with
  | nil => exact ⟨fun a p h => by simp at h, fun g hg => by simp [IsEnd, layer, simpleEnds] at hg⟩
  | @strands w cs L _ ih =>
    refine ⟨fun a p hp => ?_, old _ ih.2 fun b a ha hm => ?_⟩
    · obtain ⟨ha, -⟩ := List.getElem?_eq_some_iff.1 hp
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt ha
      refine falls_row (s₁ := List.replicate a .id) (s₂ := List.replicate t .id) ?_
        (hid a true).symm (by rw [hid]; exact ih.1 a p hp)
      rw [ht, Nat.add_assoc, List.replicate_add, List.replicate_succ]
    · rw [hid] at ha
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt ha
      have := pieceAt_eq (List.replicate L.length .id :: w) 0 (List.replicate a .id)
        (List.replicate t .id) .id
        (by rw [ht, Nat.add_assoc, List.replicate_add, List.replicate_succ]; rfl) b 0
        (by simp [Elementary.ends])
      rw [hid, Nat.add_zero] at this
      rw [isMaxEnd, this] at hm
      simp at hm
  | @birth w cs L₁ L₂ p _ ih =>
    refine ⟨?_, old _ ih.2 fun b a ha hm => absurd (isMax _ _ _ b a ha hm).1 (by simp)⟩
    simpa using through (A := L₁) (B := []) (B' := [(p, false), (edge p, false)]) (C := L₂) .min
      rfl rfl (by simpa using ih.1) fun loc q h => by
        rcases loc with _ | _ | loc <;> simp at h
  | @death w cs L₁ L₂ p b₀ _ ih =>
    refine ⟨?_, old _ ih.2 fun b a ha hm => ?_⟩
    · simpa using through (A := L₁) (B := [(p, true), (edge p, b₀)]) (B' := []) (C := L₂) .max
        rfl rfl (by simpa using ih.1) fun loc q h => by simp at h
    · obtain ⟨-, -, rfl⟩ := isMax _ _ _ b a ha hm
      exact (ih.1 _ p (by simp)).bump _
  | @crossing w cs L₁ L₂ c i b b' _ ih =>
    have hends : ∀ d, (crossPiece (isOver (c, i))).ends d = 2 := fun d => by
      cases d <;> cases isOver (c, i) <;> simp [crossPiece, Elementary.ends]
    refine ⟨?_, old _ ih.2 fun b a ha hm => absurd (isMax _ _ _ b a ha hm).1
      (by cases isOver (c, i) <;> simp [crossPiece])⟩
    simpa using through (A := L₁) (B := [((c, i), b), ((c, i + 1), b')])
      (B' := [(edge (c, i + 3), true), (edge (c, i + 2), true)]) (C := L₂)
      (crossPiece (isOver (c, i))) (hends false).symm (hends true).symm (by simpa using ih.1)
      fun _ _ _ => by cases isOver (c, i) <;> simp [crossPiece, Elementary.isCross]

end FoamCat
