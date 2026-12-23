/-
The points of a visit in the order in which its end passes them.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitEnds

/-!
# The points of a visit in their order

A visit enters at its first point; from each point the end runs along the chord, and from the other
end of a chord across the corner to the next point.  After `k` chords the points passed are the
first `k + 1` entered points and the other ends of the first `k` chords.  The word of a visit round
its vertex is ordered as the hexagon.

## Main definitions

* `LatticeConjectures.Modular.passedPoint`: whether a point is passed after some chords.

## Main results

* `LatticeConjectures.Modular.visitOf_eq_iff`, `LatticeConjectures.Modular.passedPoint_succ`,
  `LatticeConjectures.Modular.passedPoint_chord`,
  `LatticeConjectures.Modular.passedPoint_joinPoint`.
* `LatticeConjectures.Modular.filter_visitWords_entry`: the entry in the bundle of a visit.
* `LatticeConjectures.Modular.visitVertex_word`: the word of a visit round its vertex.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- Whether a point is passed when the end of the visit from `x` has done `k` chords and stands at
the other end of the next one. -/
def passedPoint (x : Γ.SidePoint L.mid L.corner) (k : ℕ) (w : Γ.SidePoint L.mid L.corner) : Bool :=
  decide (w ∈ List.iterate L.next x (k + 1) ∨ L.chord w ∈ List.iterate L.next x k)

variable {L} {p : P} {i : ℕ}

/-- The first points of a run, and one more. -/
theorem mem_iterate_succ {α : Type*} {f : α → α} {a y : α} {n : ℕ} :
    y ∈ List.iterate f a (n + 1) ↔ y ∈ List.iterate f a n ∨ y = f^[n] a := by
  simp only [List.mem_iterate]
  constructor
  · rintro ⟨m, hm, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h' | rfl
    exacts [Or.inl ⟨m, h', h⟩, Or.inr h]
  · rintro (⟨m, hm, h⟩ | h)
    exacts [⟨m, hm.trans n.lt_succ_self, h⟩, ⟨n, n.lt_succ_self, h⟩]

/-- A point of a run of a curve is entered. -/
theorem pointLabel_iterate_next {S : Type*} (σ : P → S) (k : ℕ) :
    pointLabel L σ (L.next^[k] (L.entryPoint p i)) = (σ p, false) := by
  have h : EntersAt L.chord joinPoint L.start p (L.next^[k] (L.entryPoint p i)) :=
    L.entersAt_iff_mem_loop.2 (L.iterate_next_mem_loop (L.entryPoint_mem_loop p i) k)
  have hp : pointCurve L (L.next^[k] (L.entryPoint p i)) = p := eq_pointCurve (Or.inl h)
  refine Prod.ext (congrArg σ hp) ?_
  simp only [pointLabel, isExit, hp, decide_eq_false_iff_not]
  exact L.isCurveFamily.not_entersAt_chord h

/-- The other end of the chord of a point of a run leaves. -/
theorem pointLabel_chord_iterate {S : Type*} (σ : P → S) (k : ℕ) :
    pointLabel L σ (L.chord (L.next^[k] (L.entryPoint p i))) = (σ p, true) := by
  rw [pointLabel_chord, pointLabel_iterate_next]
  rfl

variable (hi : i < L.visitCount p)
include hi

/-- The points of a visit are those entered during it and their partners along chords. -/
theorem visitOf_eq_iff {w : Γ.SidePoint L.mid L.corner} :
    visitOf L p w = i ↔
      w ∈ L.visitPoints (L.entryPoint p i) ∨ L.chord w ∈ L.visitPoints (L.entryPoint p i) := by
  refine ⟨fun h => ?_, visitOf_of_mem hi⟩
  rw [visitOf, List.findIdx_eq (by simpa using hi)] at h
  simpa using h.1

/-- The entered points of a visit are distinct. -/
theorem iterate_next_inj {a c : ℕ} (ha : a < L.visitLength (L.entryPoint p i))
    (hc : c < L.visitLength (L.entryPoint p i))
    (h : L.next^[a] (L.entryPoint p i) = L.next^[c] (L.entryPoint p i)) : a = c := by
  have hnd : (L.visitPoints (L.entryPoint p i)).Nodup := by
    have h := L.loop_eq_flatMap p ▸ L.nodup_loop p
    exact (List.nodup_flatMap.1 h).1 _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  have := hnd.getElem_inj_iff (i := a) (j := c) (hi := by simpa [PlaquetteCurves.visitPoints])
    (hj := by simpa [PlaquetteCurves.visitPoints])
  simp only [PlaquetteCurves.visitPoints, List.getElem_iterate] at this
  exact this.1 h

omit hi in
/-- No entered point is the other end of the chord of one. -/
theorem chord_iterate_ne (a c : ℕ) :
    L.chord (L.next^[a] (L.entryPoint p i)) ≠ L.next^[c] (L.entryPoint p i) := fun h =>
  L.isCurveFamily.not_entersAt_chord (p := p) (q := p)
    (L.entersAt_iff_mem_loop.2 (L.iterate_next_mem_loop (L.entryPoint_mem_loop p i) a))
    (h ▸ L.entersAt_iff_mem_loop.2 (L.iterate_next_mem_loop (L.entryPoint_mem_loop p i) c))

/-- An entered point is passed once its chord is the next one. -/
theorem passedPoint_iterate {k j : ℕ} (hk : k < L.visitLength (L.entryPoint p i))
    (hj : j < L.visitLength (L.entryPoint p i)) :
    passedPoint L (L.entryPoint p i) k (L.next^[j] (L.entryPoint p i)) = decide (j ≤ k) := by
  refine decide_eq_decide.2 ⟨?_, fun h => Or.inl (List.mem_iterate.2 ⟨j, by omega, rfl⟩)⟩
  rintro (h | h) <;> obtain ⟨c, hc, he⟩ := List.mem_iterate.1 h
  · obtain rfl := iterate_next_inj hi hj (by omega) he
    omega
  · exact absurd he (chord_iterate_ne j c)

/-- The other end of a chord is passed once the end has gone beyond it. -/
theorem passedPoint_chord_iterate {k j : ℕ} (hk : k < L.visitLength (L.entryPoint p i))
    (hj : j < L.visitLength (L.entryPoint p i)) :
    passedPoint L (L.entryPoint p i) k (L.chord (L.next^[j] (L.entryPoint p i))) =
      decide (j < k) := by
  refine decide_eq_decide.2 ⟨?_, fun h => Or.inr (List.mem_iterate.2 ⟨j, h, by rw [L.chord_chord]⟩)⟩
  rintro (h | h) <;> obtain ⟨c, hc, he⟩ := List.mem_iterate.1 h
  · exact absurd he (chord_iterate_ne j c)
  · rw [L.chord_chord] at he
    obtain rfl := iterate_next_inj hi hj (by omega) he
    exact hc

omit hi in
/-- Apart from the end and the point before it, both ends of a chord are passed together. -/
theorem passedPoint_chord {k : ℕ} {x w : Γ.SidePoint L.mid L.corner}
    (h₁ : w ≠ L.chord (L.next^[k] x)) (h₂ : w ≠ L.next^[k] x) :
    passedPoint L x k (L.chord w) = passedPoint L x k w := by
  refine decide_eq_decide.2 ?_
  rw [L.chord_chord, mem_iterate_succ, mem_iterate_succ]
  have h₁' : L.chord w ≠ L.next^[k] x := fun e => h₁ (by rw [← e, L.chord_chord])
  tauto

omit hi in
/-- One chord more adds the end and the point across its corner. -/
theorem passedPoint_succ (x w : Γ.SidePoint L.mid L.corner) (k : ℕ) :
    passedPoint L x (k + 1) w = (passedPoint L x k w || decide (w = L.chord (L.next^[k] x)) ||
      decide (w = joinPoint (L.chord (L.next^[k] x)))) := by
  rw [passedPoint, passedPoint, ← Bool.decide_or, ← Bool.decide_or]
  refine decide_eq_decide.2 ?_
  rw [mem_iterate_succ (n := k + 1), mem_iterate_succ (n := k) (y := L.chord w),
    Function.iterate_succ_apply', PlaquetteCurves.next]
  have e : L.chord w = L.next^[k] x ↔ w = L.chord (L.next^[k] x) :=
    ⟨fun e => by rw [← e, L.chord_chord], fun e => by rw [e, L.chord_chord]⟩
  rw [e]
  tauto

omit hi in
/-- At the start only the entry is passed. -/
theorem passedPoint_zero (x w : Γ.SidePoint L.mid L.corner) :
    passedPoint L x 0 w = decide (w = x) :=
  decide_eq_decide.2 (by simp)

/-- At the end all points of the visit but the exit are passed. -/
theorem passedPoint_last {w : Γ.SidePoint L.mid L.corner} :
    passedPoint L (L.entryPoint p i) (L.visitLength (L.entryPoint p i) - 1) w =
      (decide (visitOf L p w = i) && decide (w ≠ L.exitPoint (L.entryPoint p i))) := by
  have h0 := (L.visitLength_spec (L.entryPoint_side p i)).1
  obtain ⟨n, hn⟩ : ∃ n, L.visitLength (L.entryPoint p i) = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  by_cases hv : visitOf L p w = i
  · rw [decide_eq_true hv, Bool.true_and]
    rcases (visitOf_eq_iff hi).1 hv with h | h <;> obtain ⟨j, hj, he⟩ := List.mem_iterate.1 h
    · rw [he, passedPoint_iterate hi (by omega) hj]
      have : L.next^[j] (L.entryPoint p i) ≠ L.exitPoint (L.entryPoint p i) :=
        fun e => chord_iterate_ne _ _ e.symm
      simp [this]
      omega
    · obtain rfl : w = L.chord (L.next^[j] (L.entryPoint p i)) := by rw [← he, L.chord_chord]
      rw [passedPoint_chord_iterate hi (by omega) hj, PlaquetteCurves.exitPoint, hn,
        Nat.add_sub_cancel]
      refine decide_eq_decide.2 ⟨fun h e => ?_, fun h => ?_⟩
      · refine h.ne (iterate_next_inj hi hj (by omega) ?_)
        simpa [L.chord_chord] using congrArg L.chord e
      · rcases Nat.lt_or_ge j n with h' | h'
        · exact h'
        · exact absurd (by rw [show j = n by omega]) h
  · rw [decide_eq_false hv, Bool.false_and, passedPoint, decide_eq_false_iff_not]
    intro h
    refine hv ((visitOf_eq_iff hi).2 (h.imp ?_ ?_)) <;> intro h' <;>
      obtain ⟨j, hj, he⟩ := List.mem_iterate.1 h' <;>
      exact List.mem_iterate.2 ⟨j, by omega, he⟩

/-- On middles only the entry is passed. -/
theorem passedPoint_of_mid {k : ℕ} (hk : k < L.visitLength (L.entryPoint p i))
    {w : Γ.SidePoint L.mid L.corner} (hw : w.2.1 = false) (hv : visitOf L p w = i) :
    passedPoint L (L.entryPoint p i) k w = decide (w = L.entryPoint p i) := by
  have h0 := (L.visitLength_spec (L.entryPoint_side p i)).1
  rcases eq_entryPoint_or_exitPoint hi hw hv with rfl | rfl
  · simpa using passedPoint_iterate hi hk h0 (j := 0)
  · have hne : L.exitPoint (L.entryPoint p i) ≠ L.entryPoint p i :=
      fun h => chord_iterate_ne (L.visitLength (L.entryPoint p i) - 1) 0 h
    rw [PlaquetteCurves.exitPoint] at hne ⊢
    rw [passedPoint_chord_iterate hi hk (by omega), decide_eq_false hne, decide_eq_false (by omega)]

/-- The two sides of a corner of the visit are passed together. -/
theorem passedPoint_joinPoint {k : ℕ} (hk : k < L.visitLength (L.entryPoint p i))
    {w : Γ.SidePoint L.mid L.corner} (hw : w.2.1 = true) (hv : visitOf L p w = i) :
    passedPoint L (L.entryPoint p i) k (joinPoint w) = passedPoint L (L.entryPoint p i) k w := by
  have hx := L.entryPoint_side p i
  have key : ∀ j, j + 1 < L.visitLength (L.entryPoint p i) →
      passedPoint L (L.entryPoint p i) k (joinPoint (L.chord (L.next^[j] (L.entryPoint p i)))) =
        passedPoint L (L.entryPoint p i) k (L.chord (L.next^[j] (L.entryPoint p i))) := by
    intro j hj
    rw [show joinPoint (L.chord (L.next^[j] (L.entryPoint p i))) =
      L.next^[j + 1] (L.entryPoint p i) from
        (Function.iterate_succ_apply' L.next j (L.entryPoint p i)).symm,
      passedPoint_iterate hi hk hj, passedPoint_chord_iterate hi hk (by omega)]
    exact decide_eq_decide.2 (by omega)
  rcases (visitOf_eq_iff hi).1 hv with h | h <;> obtain ⟨j, hj, he⟩ := List.mem_iterate.1 h
  · obtain rfl | ⟨m, rfl⟩ : j = 0 ∨ ∃ m, j = m + 1 := by
      cases j <;> simp
    · rw [he, Function.iterate_zero_apply, hx] at hw
      exact Bool.noConfusion hw
    · obtain rfl : w = joinPoint (L.chord (L.next^[m] (L.entryPoint p i))) :=
        he.trans (Function.iterate_succ_apply' _ _ _)
      rw [L.isCurveFamily.involutive_join _]
      exact (key m hj).symm
  · obtain rfl : w = L.chord (L.next^[j] (L.entryPoint p i)) := by rw [← he, L.chord_chord]
    refine key j (Nat.lt_of_le_of_ne hj fun hjl => ?_)
    have hz := L.exitPoint_side hx
    rw [PlaquetteCurves.exitPoint, show L.visitLength (L.entryPoint p i) - 1 = j by omega, hw] at hz
    exact Bool.noConfusion hz

variable {dir : E → D} (hdir : Γ.IsBranching dir) {d : D}
include hdir

open Classical in
/-- Of the bundle of a visit at a dart the entry is the part that is at the entry point. -/
theorem filter_visitWords_entry (top : Bool) :
    (visitWords L p dir d i top).filter (fun w => decide (dartPoint L dir d w = L.entryPoint p i)) =
      entrySheets L dir p d i top := by
  have key : ∀ {l₁ l₂ : List (Γ.SidePoint L.mid L.corner)}, l₂.length ≤ 1 → l₁.Perm l₂ →
      l₁ = l₂ := by
    rintro l₁ (_ | ⟨a, _ | _⟩) hl h
    · exact List.perm_nil.1 h
    · exact List.perm_singleton.1 h
    · simp at hl
  have hnd := nodup_visitWords (d := d) hdir hi
  have hw : (visitWords L p dir d i top).Nodup := by
    cases top
    exacts [(List.nodup_append.1 hnd).1, (List.nodup_append.1 hnd).2.1]
  refine key ((List.length_filter_le _ _).trans (length_entryWord_le L d i))
    ((List.perm_ext_iff_of_nodup (hw.filter _) ?_).2 fun x => ?_)
  · refine List.Nodup.filter _ ?_
    unfold entryWord
    split_ifs <;> simp
  simp only [List.mem_filter, decide_eq_true_eq, mem_visitWords_iff hdir hi, List.mem_append,
    entrySheets, sheetsOf, beq_iff_eq]
  have hd : ∀ y : Γ.SidePoint L.mid L.corner, y.1 = d →
      dartPoint L dir d (edgePoint L dir y) = y := fun y hy => by
    unfold edgePoint dartPoint
    rw [hy]
    split_ifs with h
    · rfl
    · exact joinPoint_joinPoint y
  have hne : L.exitPoint (L.entryPoint p i) ≠ L.entryPoint p i :=
    fun h => chord_iterate_ne (L.visitLength (L.entryPoint p i) - 1) 0 h
  constructor
  · rintro ⟨⟨h | h, ht⟩, he⟩
    · unfold exitWord at h
      split_ifs at h with hh
      · rw [List.mem_singleton.1 h, hd _ hh] at he
        exact absurd he hne
      · simp at h
    · exact ⟨h, ht⟩
  · rintro ⟨h, ht⟩
    refine ⟨⟨Or.inr h, ht⟩, ?_⟩
    unfold entryWord at h
    split_ifs at h with hh
    · rw [List.mem_singleton.1 h, hd _ hh]
    · simp at h

omit hi in
/-- **The word of a visit round a splitting vertex** is the part of the word of the hexagon. -/
theorem visitVertex_word {r : D} (hr : Γ.IsRoot dir r) (hin : dir (Γ.edge r) ≠ r)
    (hi : i < L.visitCount p) (top : Bool) :
    (visitVertex L p dir r false i).word joinPoint top =
      (hexagonWord L r false top).filter fun w => decide (visitOf L p w = i) := by
  classical
  have hout : dir (Γ.edge r) = r ↔ false = true := ⟨fun h => absurd h hin, fun h => nomatch h⟩
  have hd := fun x => dartPoint_eq_of_isRoot (L := L) hr hout x
  have h := vertexWord_eq (L := L) (act := fun q => decide (q = p)) hdir hr hout top
  rw [cond_false, List.map_id] at h
  have hsel := (VertexWords.mk (bundleWord L (fun q => decide (q = p)) dir (Γ.edge r))
      (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.firstLeg dir r)))
      (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.secondLeg dir r)))
      (cornerWord L (fun q => decide (q = p)) r false)).word_select joinPoint
    (q := fun w => decide (visitOf L p w = i))
    (qr := fun x => decide (visitOf L p (dartPoint L dir r x) = i))
    (q₁ := fun x => decide (visitOf L p (dartPoint L dir (Γ.firstLeg dir r) x) = i))
    (q₂ := fun x => decide (visitOf L p (dartPoint L dir (Γ.secondLeg dir r) x) = i))
    (qc := fun x => decide (visitOf L p x = i))
    (fun _ x _ => by rw [(hd x).1]; rfl) (fun _ x _ => by rw [(hd x).2.1]; rfl)
    (fun _ x _ => by rw [(hd x).2.2]; rfl)
    (fun j x hx => ⟨rfl, decide_eq_decide.2 (by
      rw [visitOf_joinPoint p (mem_sideWord.1 (List.mem_filter.1 hx).1).2.1])⟩) top
  refine hsel.trans ((congrArg (List.filter _) h).trans ?_)
  rw [selectPoints, List.filter_filter]
  refine List.filter_congr fun w _ => ?_
  by_cases hv : visitOf L p w = i
  · simp [hv, visitOf_lt_iff.1 (hv.symm ▸ hi)]
  · simp [hv]

omit hdir hi in
/-- In a part of the word of a hexagon at an incoming root the earlier point has the higher
rank. -/
theorem idxOf_filter_hexagonWord_lt {r : D} {top : Bool} {q : Γ.SidePoint L.mid L.corner → Bool}
    {a c : Γ.SidePoint L.mid L.corner} (ha : a ∈ (hexagonWord L r false top).filter q)
    (hc : c ∈ (hexagonWord L r false top).filter q) :
    ((hexagonWord L r false top).filter q).idxOf a <
        ((hexagonWord L r false top).filter q).idxOf c ↔
      wordKey L r false c < wordKey L r false a := by
  have hp := (pairwise_hexagonWord (L := L) r false top).filter q
  generalize (hexagonWord L r false top).filter q = l at ha hc hp
  have h := List.pairwise_iff_getElem.1 hp
  have ha' := List.idxOf_lt_length_of_mem ha
  have hc' := List.idxOf_lt_length_of_mem hc
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · have := h _ _ ha' hc' hlt
    simpa [List.getElem_idxOf] using this
  · rcases lt_trichotomy (l.idxOf a) (l.idxOf c) with h' | h' | h'
    · exact h'
    · exact absurd hlt (by rw [(List.idxOf_inj ha).1 h']; exact lt_irrefl _)
    · have := h _ _ hc' ha' h'
      simp [List.getElem_idxOf] at this
      exact absurd hlt this.not_gt

end LatticeConjectures.Modular
