/-
Runs along a drawn braid closure smoothed at the letters outside a subword.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.SmoothCutMatch

/-!
# Runs between the letters of a subword

Smoothed at the other letters, the drawn closure of a braid word follows each position from a
letter of a subword down to the next one that touches it, or to the corner below all rows.  So the
segments of the kept letters and the corners return to each other as in the closure of the subword.

* `GlFoam.BraidDrawing.IsSubword`: letters of a word that read a second word.
* `GlFoam.BraidDrawing.runEdge`, `GlFoam.BraidDrawing.markEdge`: the segments that end at a
  position and the marked segments.
* `GlFoam.BraidDrawing.turnEdge_runEdge_pass`, `GlFoam.BraidDrawing.turnEdge_runEdge_stop`:
  one step.
* `GlFoam.BraidDrawing.IsNextMark`, `GlFoam.BraidDrawing.IsSubword.exists_return`: the returns.
* `GlFoam.BraidDrawing.exists_iterate_mem_range`: every segment runs to a marked one.
-/

namespace GlFoam

namespace BraidDrawing

open DrawnDiagram Function

variable {m : ℕ} {v w : List (Fin (m - 1) × Bool)}

/-- The indices read the letters of `v` in `w`, in their order. -/
structure IsSubword (v w : List (Fin (m - 1) × Bool)) (ι : Fin v.length → Fin w.length) : Prop where
  /-- The order is kept. -/
  strictMono : StrictMono ι
  /-- The letters agree up to their signs. -/
  letter : ∀ k, (w.get (ι k)).1 = (v.get k).1

/-- A word reads itself. -/
theorem IsSubword.id (v : List (Fin (m - 1) × Bool)) : IsSubword v v (fun k => k) :=
  ⟨strictMono_id, fun _ => rfl⟩

variable {ι : Fin v.length → Fin w.length}

/-- The positions of corresponding letters agree. -/
theorem IsSubword.lo_hi (h : IsSubword v w ι) (k : Fin v.length) :
    lo w (ι k) = lo v k ∧ hi w (ι k) = hi v k :=
  ⟨Fin.ext (congrArg Fin.val (h.letter k) :), Fin.ext (congrArg (·.1 + 1) (h.letter k) :)⟩

variable (w)

/-- The rows move the positions by involutions. -/
theorem shift_shift (j : ℕ) (p : Fin m) : shift w j (shift w j p) = p := by
  unfold shift
  split_ifs
  · exact Equiv.swap_apply_self _ _ _
  · rfl

/-- The segment of an index that ends at a position. -/
def runEdge (j : Fin (turn w)) (q : Fin m) : Fin (diagram w).numEdges := seg w j (shift w j q)

/-- Every segment ends somewhere. -/
theorem seg_eq_runEdge (j : Fin (turn w)) (p : Fin m) :
    seg w j p = runEdge w j (shift w j p) := by
  rw [runEdge, shift_shift]

/-- An index and an end determine the segment. -/
theorem runEdge_inj {j j' : Fin (turn w)} {q q' : Fin m} (h : runEdge w j q = runEdge w j' q') :
    j = j' ∧ q = q' := by
  obtain ⟨rfl, h'⟩ := seg_inj w h
  exact ⟨rfl, (shift w j).injective h'⟩

/-- The segment after a segment starts where that ends. -/
theorem succEdge_runEdge (j : Fin (turn w)) (q : Fin m) :
    (diagram w).succEdge (runEdge w j q) = seg w (next w j) q :=
  (diagram w).follows_iff.1 ((follows_seg_iff w).2 (by rw [shift_shift]))

/-- The segments of a crossing. -/
theorem strand_eq (c : Fin w.length) (l : Bool) :
    (diagram w).strand (c, l) = seg w (row w c) (bif l then hi w c else lo w c) := by
  cases l
  · exact rightStrand_eq w c
  · exact leftStrand_eq w c

/-- The segments of a crossing by their ends. -/
theorem strand_eq_runEdge (c : Fin w.length) (l : Bool) :
    (diagram w).strand (c, l) = runEdge w (row w c) (bif l then lo w c else hi w c) := by
  rw [strand_eq, seg_eq_runEdge]
  cases l <;> simp [shift_lo, shift_hi]

/-- The corner below all rows. -/
def corner : Fin (turn w) := ⟨2 * w.length + 1, by simp only [turn]; omega⟩

/-- The index some steps on. -/
theorem next_iterate_val (j : Fin (turn w)) :
    ∀ s ≤ turn w, (j.1 + s < turn w ∧ ((next w)^[s] j).1 = j.1 + s) ∨
      (turn w ≤ j.1 + s ∧ ((next w)^[s] j).1 + turn w = j.1 + s)
  | 0, _ => .inl ⟨j.isLt, rfl⟩
  | s + 1, hs => by
    have ih := next_iterate_val j s (Nat.le_of_succ_le hs)
    have := j.isLt
    simp only [iterate_succ_apply', next]
    split_ifs <;> omega

variable {w}

/-- **A step that passes.**  If the next row holds no kept letter at the position, the run goes
on at that position. -/
theorem turnEdge_runEdge_pass {j : Fin (turn w)} {q : Fin m}
    (h : ∀ k, next w j = row w (ι k) → q ≠ lo w (ι k) ∧ q ≠ hi w (ι k)) :
    (diagram w).turnEdge (Set.range ι)ᶜ (runEdge w j q) = runEdge w (next w j) q := by
  set S : Set (Fin w.length) := (Set.range ι)ᶜ
  rcases (diagram w).isPlain_or_strand (seg w (next w j) q) with hp | ⟨⟨c, l⟩, hc⟩
  · rw [turnEdge_of_succ_plain _ _ (by rwa [succEdge_runEdge]), succEdge_runEdge, runEdge,
      shift_of_isPlain w hp]
  · change Fin w.length at c
    obtain ⟨hj, hq⟩ := seg_inj w ((strand_eq w c l).symm.trans hc)
    have hcS : c ∈ S := by
      rintro ⟨k, rfl⟩
      have := h k hj.symm
      cases l <;> simp [← hq] at this
    rw [turnEdge_of_succ_strand _ _ ((succEdge_runEdge w j q).trans hc.symm),
      turnSide_of_mem (D := diagram w) (S := (Set.range ι)ᶜ) (x := (c, l)) hcS, strand_eq_runEdge,
      ← hj, ← hq]
    cases l <;> rfl

/-- **A step that stops.**  At a kept letter the run enters its segment. -/
theorem turnEdge_runEdge_stop {j : Fin (turn w)} {q : Fin m} {k : Fin v.length} {l : Bool}
    (hj : next w j = row w (ι k)) (hq : q = bif l then hi w (ι k) else lo w (ι k)) :
    (diagram w).turnEdge (Set.range ι)ᶜ (runEdge w j q) = (diagram w).strand (ι k, l) := by
  have hs : (diagram w).succEdge (runEdge w j q) = (diagram w).strand (ι k, l) := by
    rw [succEdge_runEdge, strand_eq, hj, hq]
  rw [turnEdge_of_succ_strand _ _ hs]
  exact congrArg _ (turnSide_of_notMem (D := diagram w) (S := (Set.range ι)ᶜ) (x := (ι k, l))
    fun hk => hk ⟨k, rfl⟩)

/-- Steps that pass keep the position. -/
theorem iterate_turnEdge_runEdge {j : Fin (turn w)} {q : Fin m} : ∀ t,
    (∀ s, 1 ≤ s → s ≤ t → ∀ k, (next w)^[s] j = row w (ι k) →
      q ≠ lo w (ι k) ∧ q ≠ hi w (ι k)) →
    ((diagram w).turnEdge (Set.range ι)ᶜ)^[t] (runEdge w j q) = runEdge w ((next w)^[t] j) q
  | 0, _ => rfl
  | t + 1, h => by
    rw [iterate_succ_apply', iterate_turnEdge_runEdge t fun s h₁ h₂ => h s h₁
        (Nat.le_succ_of_le h₂),
      turnEdge_runEdge_pass (fun k hk => h (t + 1) (Nat.le_add_left _ _) le_rfl k
        (by rw [iterate_succ_apply', hk])), iterate_succ_apply']

/-- The marked segments: those of the kept letters and, for every position, the corner. -/
noncomputable def markEdge (ι : Fin v.length → Fin w.length) :
    (Fin v.length × Bool) ⊕ Fin m → Fin (diagram w).numEdges :=
  Sum.elim (fun x => (diagram w).strand (ι x.1, x.2)) (runEdge w (corner w))

/-- A run is at a marked segment only at a kept letter at its position, or at the corner. -/
theorem runEdge_not_mem_range {j : Fin (turn w)} {q : Fin m} (hj : j ≠ corner w)
    (h : ∀ k, j = row w (ι k) → q ≠ lo w (ι k) ∧ q ≠ hi w (ι k)) :
    runEdge w j q ∉ Set.range (markEdge ι) := by
  rintro ⟨⟨k, l⟩ | q', he⟩
  · simp only [markEdge, Sum.elim_inl, strand_eq_runEdge] at he
    obtain ⟨rfl, rfl⟩ := runEdge_inj w he
    have := h k rfl
    cases l <;> simp at this
  · exact hj (runEdge_inj w he).1.symm

variable (v) in
/-- Where the run after a mark starts: the first letter that may stop it and its position. -/
def markStart : (Fin v.length × Bool) ⊕ Fin m → ℕ × Fin m :=
  Sum.elim (fun x => (x.1.1 + 1, bif x.2 then lo v x.1 else hi v x.1)) fun q => (0, q)

variable (v) in
/-- The mark that ends a run at a position from the letters `l` on: the first letter that
touches the position, or the corner. -/
def IsNextMark (l : ℕ) (q : Fin m) : (Fin v.length × Bool) ⊕ Fin m → Prop
  | .inl (k, b) => l ≤ k ∧ (q = bif b then hi v k else lo v k) ∧
      ∀ k', l ≤ k'.1 → k' < k → q ≠ lo v k' ∧ q ≠ hi v k'
  | .inr q' => q' = q ∧ ∀ k', l ≤ k'.1 → q ≠ lo v k' ∧ q ≠ hi v k'

variable (v) in
/-- Every run has a mark at its end. -/
theorem exists_isNextMark (l : ℕ) (q : Fin m) : ∃ y, IsNextMark v l q y := by
  classical
  by_cases h : ∃ n, ∃ hn : n < v.length, l ≤ n ∧ (q = lo v ⟨n, hn⟩ ∨ q = hi v ⟨n, hn⟩)
  · obtain ⟨hn, hl, hq⟩ := Nat.find_spec h
    have hmin : ∀ k' : Fin v.length, l ≤ k'.1 → k'.1 < Nat.find h → q ≠ lo v k' ∧ q ≠ hi v k' :=
      fun k' h₁ h₂ => not_or.1 fun hc => Nat.find_min h h₂ ⟨k'.2, h₁, hc⟩
    rcases hq with hq | hq
    exacts [⟨.inl (⟨_, hn⟩, false), hl, hq, hmin⟩, ⟨.inl (⟨_, hn⟩, true), hl, hq, hmin⟩]
  · exact ⟨.inr q, rfl, fun k' h₁ => not_or.1 fun hc => h ⟨k', k'.2, h₁, hc⟩⟩

namespace IsSubword

variable (h : IsSubword v w ι)

include h

/-- The marked segments differ. -/
theorem markEdge_injective : Injective (markEdge ι) := by
  rintro (⟨k, l⟩ | q) (⟨k', l'⟩ | q') he
  · have he' := (diagram w).strand_injective (show (diagram w).strand (ι k, l) =
      (diagram w).strand (ι k', l') from he)
    rw [h.strictMono.injective (congrArg Prod.fst he' :), show l = l' from congrArg Prod.snd he']
  · simp only [markEdge, Sum.elim_inl, Sum.elim_inr, strand_eq_runEdge] at he
    have := congrArg Fin.val (runEdge_inj w he).1
    simp only [row, corner] at this
    omega
  · simp only [markEdge, Sum.elim_inl, Sum.elim_inr, strand_eq_runEdge] at he
    have := congrArg Fin.val (runEdge_inj w he).1
    simp only [row, corner] at this
    omega
  · rw [(runEdge_inj w he).2]

/-- **Returns.**  A mark returns first at the mark that ends its run. -/
theorem exists_return {x y : (Fin v.length × Bool) ⊕ Fin m}
    (hy : IsNextMark v (markStart v x).1 (markStart v x).2 y) :
    ∃ n, ((diagram w).turnEdge (Set.range ι)ᶜ)^[n + 1] (markEdge ι x) = markEdge ι y ∧
      ∀ s < n, ((diagram w).turnEdge (Set.range ι)ᶜ)^[s + 1] (markEdge ι x) ∉
        Set.range (markEdge ι) := by
  obtain ⟨j, q, hx, hq, hj⟩ : ∃ j q, markEdge ι x = runEdge w j q ∧ (markStart v x).2 = q ∧
      ((∃ k : Fin v.length, j = row w (ι k) ∧ (markStart v x).1 = k.1 + 1) ∨
        j = corner w ∧ (markStart v x).1 = 0) := by
    rcases x with ⟨k, l⟩ | q
    · refine ⟨_, _, strand_eq_runEdge w (ι k) l, ?_, .inl ⟨k, rfl, rfl⟩⟩
      cases l <;> simp [markStart, (h.lo_hi k).1, (h.lo_hi k).2]
    · exact ⟨_, _, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  rw [hq] at hy
  simp only [hx]
  -- the kept letters that a run passes
  have free : ∀ t, (∀ k' s, 1 ≤ s → s ≤ t → (next w)^[s] j = row w (ι k') →
        q ≠ lo v k' ∧ q ≠ hi v k') →
      ((diagram w).turnEdge (Set.range ι)ᶜ)^[t] (runEdge w j q) = runEdge w ((next w)^[t] j) q :=
    fun t hfree => iterate_turnEdge_runEdge t fun s h₁ h₂ k' hk' => by
      have := hfree k' s h₁ h₂ hk'
      rwa [(h.lo_hi k').1, (h.lo_hi k').2]
  have hjb := j.isLt
  rcases y with ⟨k, b⟩ | q'
  · obtain ⟨hl, hqb, hbetween⟩ := hy
    obtain ⟨t, ht, hend, hrow⟩ : ∃ t, t + 1 ≤ turn w ∧ (next w)^[t + 1] j = row w (ι k) ∧
        ∀ s, 1 ≤ s → s ≤ t → (next w)^[s] j ≠ corner w ∧
          ∀ k', (next w)^[s] j = row w (ι k') → (markStart v x).1 ≤ k'.1 ∧ k' < k := by
      rcases hj with ⟨k₀, rfl, hk₀⟩ | ⟨rfl, hk₀⟩
      · have hlt : ι k₀ < ι k := h.strictMono (Fin.lt_def.2 (by omega))
        rw [Fin.lt_def] at hlt
        have := (ι k).isLt
        refine ⟨2 * (ι k).1 - 2 * (ι k₀).1 - 1, by simp only [turn]; omega, Fin.ext ?_,
          fun s h₁ h₂ => ?_⟩
        · have hv := next_iterate_val w (row w (ι k₀)) (2 * (ι k).1 - 2 * (ι k₀).1 - 1 + 1)
            (by simp only [turn]; omega)
          simp only [row, turn] at hv ⊢
          omega
        · have hv := next_iterate_val w (row w (ι k₀)) s (by simp only [turn]; omega)
          refine ⟨fun e => ?_, fun k' e => ?_⟩ <;> rw [e] at hv <;>
            simp only [row, corner, turn] at hv
          all_goals first
            | omega
            | exact ⟨by
                have : ι k₀ < ι k' := Fin.lt_def.2 (by omega)
                have := Fin.lt_def.1 (h.strictMono.lt_iff_lt.1 this)
                omega, h.strictMono.lt_iff_lt.1 (Fin.lt_def.2 (by omega))⟩
      · have := (ι k).isLt
        refine ⟨2 * (ι k).1 + 3, by simp only [turn]; omega, Fin.ext ?_, fun s h₁ h₂ => ?_⟩
        · have hv := next_iterate_val w (corner w) (2 * (ι k).1 + 3 + 1)
            (by simp only [turn]; omega)
          simp only [row, corner, turn] at hv ⊢
          omega
        · have hv := next_iterate_val w (corner w) s (by simp only [turn]; omega)
          refine ⟨fun e => ?_, fun k' e => ?_⟩ <;> rw [e] at hv <;>
            simp only [row, corner, turn] at hv
          all_goals first
            | omega
            | exact ⟨by omega, h.strictMono.lt_iff_lt.1 (Fin.lt_def.2 (by omega))⟩
    have pass : ∀ s ≤ t, ((diagram w).turnEdge (Set.range ι)ᶜ)^[s] (runEdge w j q) =
        runEdge w ((next w)^[s] j) q := fun s hs => free s fun k' r h₁ h₂ e => by
      obtain ⟨h₃, h₄⟩ := (hrow r h₁ (by omega)).2 k' e
      exact hbetween k' h₃ h₄
    refine ⟨t, ?_, fun s hs => ?_⟩
    · rw [iterate_succ_apply', pass t le_rfl]
      exact turnEdge_runEdge_stop (k := k) (l := b)
        ((iterate_succ_apply' (next w) t j).symm.trans hend)
        (by rw [hqb, (h.lo_hi k).1, (h.lo_hi k).2])
    · rw [pass (s + 1) hs]
      refine runEdge_not_mem_range (hrow _ (by omega) hs).1 fun k' e => ?_
      obtain ⟨h₃, h₄⟩ := (hrow _ (by omega) hs).2 k' e
      rw [(h.lo_hi k').1, (h.lo_hi k').2]
      exact hbetween k' h₃ h₄
  · obtain ⟨rfl, hnone⟩ := hy
    obtain ⟨t, ht, hend, hrow⟩ : ∃ t, t + 1 ≤ turn w ∧ (next w)^[t + 1] j = corner w ∧
        ∀ s, 1 ≤ s → s ≤ t + 1 → (s ≤ t → (next w)^[s] j ≠ corner w) ∧
          ∀ k', (next w)^[s] j = row w (ι k') → (markStart v x).1 ≤ k'.1 := by
      rcases hj with ⟨k₀, rfl, hk₀⟩ | ⟨rfl, hk₀⟩
      · have := (ι k₀).isLt
        refine ⟨2 * w.length - 2 * (ι k₀).1, by simp only [turn]; omega, Fin.ext ?_,
          fun s h₁ h₂ => ?_⟩
        · have hv := next_iterate_val w (row w (ι k₀)) (2 * w.length - 2 * (ι k₀).1 + 1)
            (by simp only [turn]; omega)
          simp only [row, corner, turn] at hv ⊢
          omega
        · have hv := next_iterate_val w (row w (ι k₀)) s (by simp only [turn]; omega)
          refine ⟨fun h₃ e => ?_, fun k' e => ?_⟩ <;> rw [e] at hv <;>
            simp only [row, corner, turn] at hv
          · omega
          · have : ι k₀ < ι k' := Fin.lt_def.2 (by omega)
            have := Fin.lt_def.1 (h.strictMono.lt_iff_lt.1 this)
            omega
      · refine ⟨2 * w.length + 4, le_rfl, Fin.ext ?_, fun s h₁ h₂ => ?_⟩
        · have hv := next_iterate_val w (corner w) (2 * w.length + 4 + 1) le_rfl
          simp only [corner, turn] at hv ⊢
          omega
        · refine ⟨fun h₃ e => ?_, fun k' _ => by omega⟩
          have hv := next_iterate_val w (corner w) s (by simp only [turn]; omega)
          rw [e] at hv
          simp only [corner, turn] at hv
          omega
    have pass : ∀ s ≤ t + 1, ((diagram w).turnEdge (Set.range ι)ᶜ)^[s] (runEdge w j q') =
        runEdge w ((next w)^[s] j) q' := fun s hs => free s fun k' r h₁ h₂ e =>
      hnone k' ((hrow r h₁ (by omega)).2 k' e)
    refine ⟨t, ?_, fun s hs => ?_⟩
    · rw [pass _ le_rfl, hend]
      rfl
    · rw [pass (s + 1) (by omega)]
      refine runEdge_not_mem_range ((hrow _ (by omega) (by omega)).1 hs) fun k' e => ?_
      rw [(h.lo_hi k').1, (h.lo_hi k').2]
      exact hnone k' ((hrow _ (by omega) (by omega)).2 k' e)

end IsSubword

/-- Every segment runs to a marked one. -/
theorem exists_iterate_mem_range (e : Fin (diagram w).numEdges) :
    ∃ n, ((diagram w).turnEdge (Set.range ι)ᶜ)^[n] e ∈ Set.range (markEdge ι) := by
  obtain ⟨j, p, rfl⟩ := exists_seg w e
  rw [seg_eq_runEdge]
  generalize shift w j p = q
  by_contra hcon
  simp only [not_exists] at hcon
  have pass : ∀ t, ((diagram w).turnEdge (Set.range ι)ᶜ)^[t] (runEdge w j q) =
      runEdge w ((next w)^[t] j) q := fun t => by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [iterate_succ_apply', ih, turnEdge_runEdge_pass (fun k hk => ?_), iterate_succ_apply']
      by_contra hc
      have hstop : ∀ l : Bool, q ≠ bif l then hi w (ι k) else lo w (ι k) := fun l hq =>
        hcon (t + 1) (by
          rw [iterate_succ_apply', ih, turnEdge_runEdge_stop hk hq]
          exact ⟨.inl (k, l), rfl⟩)
      exact hc ⟨hstop false, hstop true⟩
  have hj := j.isLt
  obtain ⟨t, ht⟩ : ∃ t, (next w)^[t] j = corner w := by
    refine ⟨if j.1 ≤ 2 * w.length + 1 then 2 * w.length + 1 - j.1
      else 2 * w.length + 1 + turn w - j.1, Fin.ext ?_⟩
    have hv := next_iterate_val w j (if j.1 ≤ 2 * w.length + 1 then 2 * w.length + 1 - j.1
      else 2 * w.length + 1 + turn w - j.1) (by simp only [turn] at *; split_ifs <;> omega)
    simp only [corner, turn] at *
    split_ifs at hv ⊢ <;> omega
  exact hcon t (by rw [pass, ht]; exact ⟨.inr q, rfl⟩)

end BraidDrawing

end GlFoam
