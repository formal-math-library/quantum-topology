/-
The walks from base points pass every strand of every crossing exactly once.
-/
import Canon.Lemmas.Hennings.Reversal

/-!
# Every strand of every crossing is passed once

In a sliced link diagram with one base point on each component, the walks from the base points
enter every piece strand exactly once, at one of its two ends: a walk never runs through a
strand in both directions, two walks do not share a strand, and the walks fill the diagram.
Hence every crossing is passed exactly once over and exactly once under.

## Main results

* `Diagram.Sliced.IsEnd.cross_notMem_orbit`: a component is not walked in both directions.
* `Hennings.closureBracket.IsBasePoints.countP_orbit`: the walks from base points enter every
  piece strand exactly once.
* `Diagram.Sliced.exists_isEnd_countP_passagesAux`: the passages over, or under, a crossing are
  the entrances of a walk at the two ends of a strand of that crossing.
* `Hennings.closureBracket.IsBasePoints.countP_passages`: the walks from base points pass every
  crossing exactly once over and exactly once under.
-/

namespace Diagram

namespace Sliced

/-- Seeing an end from the neighbouring row changes its side, so it gives another end. -/
theorem cross_ne_self (x : ℕ × Bool × ℕ) : Sliced.cross x ≠ x := by
  obtain ⟨j, b, a⟩ := x
  cases b <;> simp [Sliced.cross]

/-- If the walk from `g` reaches `cross g` after `a` steps, then after `a - i` steps it reaches
the entrance after `i` steps seen from the neighbouring row. -/
theorem cross_iterate_next {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) {a : ℕ}
    (ha : Sliced.cross g = (Sliced.next w)^[a] g) (i : ℕ) (hi : i ≤ a) :
    Sliced.cross ((Sliced.next w)^[i] g) = (Sliced.next w)^[a - i] g := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    have hx := hg.iterate_next hw i
    have h1 := hx.next_cross_next hw
    rw [ih (by omega)] at h1
    have h2 : (Sliced.next w)^[a - i] g =
        Sliced.next w ((Sliced.next w)^[a - (i + 1)] g) := by
      rw [show a - i = a - (i + 1) + 1 by omega, Function.iterate_succ_apply']
    rw [h2] at h1
    rw [Function.iterate_succ_apply']
    exact ((hx.next hw).cross hw).next_inj hw (hg.iterate_next hw _) h1

/-- The strand of a piece joins two different ends. -/
theorem IsEnd.exit_ne {w : List (List Elementary)} {z : ℕ × Bool × ℕ} (hz : IsEnd w z) :
    Sliced.exit w z ≠ z := by
  obtain ⟨s₁, s₂, e, loc, hrow, hzeq, hloc⟩ := hz.exists_row
  obtain ⟨i, side, a⟩ := z
  simp only at hrow hzeq hloc
  subst hzeq
  rw [exit_eq w i s₁ s₂ e hrow side loc hloc]
  intro h
  have h1 := congrArg (fun p : ℕ × Bool × ℕ => p.2.1) h
  have h2 := congrArg (fun p : ℕ × Bool × ℕ => p.2.2) h
  simp only at h1 h2
  cases e <;> cases side <;> simp [Elementary.through, Elementary.ends] at h1 h2 hloc <;> omega

/-- A component of a sliced link diagram is not walked in both directions: the walk from an end
`g` does not enter a piece at the end `cross g`, where the walk in the other direction starts. -/
theorem IsEnd.cross_notMem_orbit {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) : Sliced.cross g ∉ orbit w g := by
  intro hmem
  obtain ⟨a, ha⟩ := exists_iterate_of_mem_orbit hmem
  rcases Nat.even_or_odd' a with ⟨b, rfl | rfl⟩
  · have h := cross_iterate_next hw hg ha b (by omega)
    rw [show 2 * b - b = b by omega] at h
    exact cross_ne_self _ h
  · have hx := hg.iterate_next hw b
    have h := cross_iterate_next hw hg ha b (by omega)
    rw [show 2 * b + 1 - b = b + 1 by omega, Function.iterate_succ_apply'] at h
    have h3 : Sliced.exit w ((Sliced.next w)^[b] g) = (Sliced.next w)^[b] g :=
      calc Sliced.exit w ((Sliced.next w)^[b] g)
          = Sliced.cross (Sliced.cross (Sliced.exit w ((Sliced.next w)^[b] g))) :=
            (hx.exit.cross_cross hw).symm
        _ = Sliced.cross (Sliced.cross ((Sliced.next w)^[b] g)) :=
            congrArg Sliced.cross h.symm
        _ = (Sliced.next w)^[b] g := hx.cross_cross hw
    exact hx.exit_ne h3

/-- A crossing of a row is found from the number of crossings on its left. -/
theorem exists_append_cons_of_lt_countP (s : List Elementary) :
    ∀ c, c < s.countP Elementary.isCross →
      ∃ s₁ e s₂, s = s₁ ++ e :: s₂ ∧ e.isCross = true ∧ s₁.countP Elementary.isCross = c := by
  induction s with
  | nil =>
    intro c hc
    simp at hc
  | cons a s ih =>
    intro c hc
    by_cases ha : a.isCross = true
    · rw [List.countP_cons_of_pos ha] at hc
      rcases Nat.eq_zero_or_pos c with rfl | hpos
      · exact ⟨[], a, s, rfl, ha, rfl⟩
      · obtain ⟨s₁, e, s₂, hs, he, hcount⟩ := ih (c - 1) (by omega)
        refine ⟨a :: s₁, e, s₂, by rw [hs, List.cons_append], he, ?_⟩
        rw [List.countP_cons_of_pos ha, hcount]
        omega
    · rw [List.countP_cons_of_neg ha] at hc
      obtain ⟨s₁, e, s₂, hs, he, hcount⟩ := ih c hc
      refine ⟨a :: s₁, e, s₂, by rw [hs, List.cons_append], he, ?_⟩
      rw [List.countP_cons_of_neg ha, hcount]

/-- A number below the number of crossings of a word falls into one of its rows. -/
theorem exists_getElem?_of_lt_sum_countP (w : List (List Elementary)) :
    ∀ c, c < (w.map fun s => s.countP Elementary.isCross).sum →
      ∃ i s, w[i]? = some s ∧ ((w.take i).map fun s => s.countP Elementary.isCross).sum ≤ c ∧
        c < ((w.take i).map fun s => s.countP Elementary.isCross).sum +
          s.countP Elementary.isCross := by
  induction w with
  | nil =>
    intro c hc
    simp at hc
  | cons a w ih =>
    intro c hc
    rw [List.map_cons, List.sum_cons] at hc
    by_cases hlt : c < a.countP Elementary.isCross
    · exact ⟨0, a, rfl, by simp, by simpa using hlt⟩
    · obtain ⟨i, s, hi, h1, h2⟩ := ih (c - a.countP Elementary.isCross) (by omega)
      refine ⟨i + 1, s, by simpa using hi, ?_, ?_⟩
      · rw [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega
      · rw [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

/-- The crossings before a row, and those of the row, come before every later row. -/
theorem sum_countP_take_add_le (w : List (List Elementary)) :
    ∀ (i i' : ℕ) (s : List Elementary), i < i' → w[i]? = some s →
      ((w.take i).map fun s => s.countP Elementary.isCross).sum + s.countP Elementary.isCross ≤
        ((w.take i').map fun s => s.countP Elementary.isCross).sum := by
  induction w with
  | nil =>
    intro i i' s _ h
    simp at h
  | cons a w ih =>
    intro i i' s hlt h
    obtain ⟨j, rfl⟩ : ∃ j, i' = j + 1 := ⟨i' - 1, by omega⟩
    rw [List.take_succ_cons, List.map_cons, List.sum_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp
    | succ k =>
      rw [List.take_succ_cons, List.map_cons, List.sum_cons]
      have h1 := ih k j s (by omega) (by simpa using h)
      omega

/-- In a row, a crossing is determined by the number of crossings on its left. -/
theorem append_cons_inj_of_countP_eq (s₁ : List Elementary) :
    ∀ (s₁' s₂ s₂' : List Elementary) (e e' : Elementary),
      s₁ ++ e :: s₂ = s₁' ++ e' :: s₂' → e.isCross = true → e'.isCross = true →
      s₁.countP Elementary.isCross = s₁'.countP Elementary.isCross →
      s₁ = s₁' ∧ e = e' ∧ s₂ = s₂' := by
  induction s₁ with
  | nil =>
    intro s₁' s₂ s₂' e e' h he he' hc
    cases s₁' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
    | cons b t =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [← h.1, List.countP_cons_of_pos he] at hc
      simp at hc
  | cons a t ih =>
    intro s₁' s₂ s₂' e e' h he he' hc
    cases s₁' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [h.1, List.countP_cons_of_pos he'] at hc
      simp at hc
    | cons b t' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, ht⟩ := h
      subst hab
      have hc' : t.countP Elementary.isCross = t'.countP Elementary.isCross := by
        by_cases ha : a.isCross = true
        · rw [List.countP_cons_of_pos ha, List.countP_cons_of_pos ha] at hc
          omega
        · rw [List.countP_cons_of_neg ha, List.countP_cons_of_neg ha] at hc
          exact hc
      obtain ⟨h1, h2, h3⟩ := ih t' s₂ s₂' e e' ht he he' hc'
      exact ⟨by rw [h1], h2, h3⟩

/-- A row with a crossing has more crossings than the part on the left of that crossing. -/
theorem countP_lt_countP_append_cons (t₁ t₂ : List Elementary) {a : Elementary}
    (ha : a.isCross = true) :
    t₁.countP Elementary.isCross + 1 ≤ (t₁ ++ a :: t₂).countP Elementary.isCross := by
  rw [List.countP_append, List.countP_cons_of_pos ha]
  omega

/-- The crossing number `c` exists: it is a piece of a row, with `c` crossings before it in
reading order. -/
theorem exists_crossingsBefore_eq {w : List (List Elementary)} {c : ℕ}
    (hc : c < (dartEnds w).length / 4) :
    ∃ (i : ℕ) (s₁ s₂ : List Elementary) (e : Elementary),
      w[i]? = some (s₁ ++ e :: s₂) ∧ e.isCross = true ∧ crossingsBefore w i s₁ = c := by
  rw [length_dartEnds, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)] at hc
  obtain ⟨i, s, hi, h1, h2⟩ := exists_getElem?_of_lt_sum_countP w c hc
  obtain ⟨s₁, e, s₂, hs, he, hcount⟩ := exists_append_cons_of_lt_countP s
    (c - ((w.take i).map fun s => s.countP Elementary.isCross).sum) (by omega)
  refine ⟨i, s₁, s₂, e, by rw [hi, hs], he, ?_⟩
  rw [crossingsBefore, hcount]
  omega

/-- Two crossings with the same number of crossings before them in reading order are the same
piece of the same row. -/
theorem eq_of_crossingsBefore_eq {w : List (List Elementary)} {i i' : ℕ}
    {s₁ s₂ s₁' s₂' : List Elementary} {e e' : Elementary}
    (hrow : w[i]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true)
    (hrow' : w[i']? = some (s₁' ++ e' :: s₂')) (he' : e'.isCross = true)
    (h : crossingsBefore w i s₁ = crossingsBefore w i' s₁') :
    i = i' ∧ s₁ = s₁' ∧ e = e' ∧ s₂ = s₂' := by
  unfold crossingsBefore at h
  rcases Nat.lt_trichotomy i i' with hlt | rfl | hgt
  · have h1 := sum_countP_take_add_le w i i' _ hlt hrow
    have h2 := countP_lt_countP_append_cons s₁ s₂ he
    omega
  · rw [hrow] at hrow'
    have hs : s₁ ++ e :: s₂ = s₁' ++ e' :: s₂' := Option.some.inj hrow'
    exact ⟨rfl, append_cons_inj_of_countP_eq s₁ s₁' s₂ s₂' e e' hs he he' (by omega)⟩
  · have h1 := sum_countP_take_add_le w i' i _ hgt hrow'
    have h2 := countP_lt_countP_append_cons s₁' s₂' he'
    omega

/-- A crossing has two ends on each of its sides. -/
theorem ends_of_isCross {e : Elementary} (he : e.isCross = true) (side : Bool) :
    e.ends side = 2 := by
  cases e <;> simp_all [Elementary.ends, Elementary.isCross]

/-- An end of a piece of a row of a word is an end of the word. -/
theorem isEnd_of_row {w : List (List Elementary)} {i : ℕ} {s₁ s₂ : List Elementary}
    {e : Elementary} (hrow : w[i]? = some (s₁ ++ e :: s₂)) (side : Bool) {loc : ℕ}
    (hloc : loc < e.ends side) : IsEnd w (i, side, simpleEnds s₁ side + loc) := by
  unfold IsEnd
  rw [layer_eq_of_getElem? hrow]
  simp only [simpleEnds, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

/-- The strand of a crossing from its bottom end number `a` arrives at its top end `1 - a`. -/
theorem exit_bottom_of_isCross {w : List (List Elementary)} {i : ℕ} {s₁ s₂ : List Elementary}
    {e : Elementary} (hrow : w[i]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true) {a : ℕ}
    (ha : a < 2) :
    Sliced.exit w (i, false, simpleEnds s₁ false + a) =
      (i, true, simpleEnds s₁ true + (1 - a)) := by
  rw [exit_eq w i s₁ s₂ e hrow false a ((ends_of_isCross he false).symm ▸ ha)]
  cases e <;> simp_all [Elementary.through, Elementary.isCross]

/-- One step of the count: a passage of `e` is counted at the two ends of its strand at `a₀`. -/
theorem countP_passagesAux_cons {w : List (List Elementary)} {i : ℕ} {s₁ s₂ : List Elementary}
    {e : Elementary} (hrow : w[i]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true) {o : Bool}
    {a₀ : ℕ} (ha : a₀ < 2)
    (hov : ((false == decide (a₀ = 1)) == decide (e = Elementary.crossPos)) = o)
    {x : ℕ × Bool × ℕ} (hx : IsEnd w x) (l : List (ℕ × Bool × ℕ)) (r : ℤ) :
    ∃ r' : ℤ, (passagesAux w (x :: l) r).countP
        (fun p => decide (p.1 = crossingsBefore w i s₁ ∧ p.2.1 = o)) =
      (passagesAux w l r').countP (fun p => decide (p.1 = crossingsBefore w i s₁ ∧ p.2.1 = o)) +
        if x = (i, false, simpleEnds s₁ false + a₀) ∨
          x = Sliced.exit w (i, false, simpleEnds s₁ false + a₀) then 1 else 0 := by
  have hy2 : ∀ side, a₀ < e.ends side ∧ 1 - a₀ < e.ends side := fun side => by
    rw [ends_of_isCross he]
    omega
  have hpy := pieceAt_eq w i s₁ s₂ e hrow false a₀ (hy2 false).1
  have hpy' := pieceAt_eq w i s₁ s₂ e hrow true (1 - a₀) (hy2 true).2
  have hiy := idxOf_dartEnds_div_four w i s₁ s₂ e hrow he false a₀ ha
  have hiy' := idxOf_dartEnds_div_four w i s₁ s₂ e hrow he true (1 - a₀) (by omega)
  rw [exit_bottom_of_isCross hrow he ha]
  obtain ⟨s₁', s₂', e', loc', hrow', hxeq, hloc'⟩ := hx.exists_row
  obtain ⟨j, side, a⟩ := x
  simp only at hrow' hxeq hloc'
  subst hxeq
  have hp := pieceAt_eq w j s₁' s₂' e' hrow' side loc' hloc'
  cases hk : e'.isCross with
  | false =>
    refine ⟨r + bend w (j, side, simpleEnds s₁' side + loc'), ?_⟩
    rw [passagesAux_cons_of_not_isCross hp hk, if_neg, add_zero]
    rintro (h | h)
    · rw [h, hpy] at hp
      rw [← (Prod.mk.inj (Prod.mk.inj (Option.some.inj hp)).2).1, he] at hk
      exact Bool.noConfusion hk
    · rw [h, hpy'] at hp
      rw [← (Prod.mk.inj (Prod.mk.inj (Option.some.inj hp)).2).1, he] at hk
      exact Bool.noConfusion hk
  | true =>
    refine ⟨r, ?_⟩
    have hloc2 : loc' < 2 := by rwa [ends_of_isCross hk] at hloc'
    have hix := idxOf_dartEnds_div_four w j s₁' s₂' e' hrow' hk side loc' hloc2
    rw [passagesAux_cons_of_isCross hp hk, List.countP_cons, hix]
    congr 1
    by_cases hcc : crossingsBefore w j s₁' = crossingsBefore w i s₁
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := eq_of_crossingsBefore_eq hrow' hk hrow he hcc
      subst hov
      obtain rfl | rfl : loc' = 0 ∨ loc' = 1 := by omega
      all_goals obtain rfl | rfl : a₀ = 0 ∨ a₀ = 1 := by omega
      all_goals cases side <;> cases e' <;> simp_all [Elementary.isCross]
    · rw [if_neg (by simp [hcc]), if_neg]
      rintro (h | h)
      · rw [h, hiy] at hix
        exact hcc hix.symm
      · rw [h, hiy'] at hix
        exact hcc hix.symm

/-- The passages over (`o = true`) or under (`o = false`) the crossing number `c` are the
entrances of a walk at the two ends of one strand of that crossing: there is an end `y` such that
along every list of ends the passages `(c, o, _)` are counted by the entries `y` and
`exit w y`. -/
theorem exists_isEnd_countP_passagesAux {w : List (List Elementary)} {c : ℕ}
    (hc : c < (dartEnds w).length / 4) (o : Bool) :
    ∃ y, IsEnd w y ∧ ∀ l : List (ℕ × Bool × ℕ), (∀ x ∈ l, IsEnd w x) → ∀ r : ℤ,
      (passagesAux w l r).countP (fun p => decide (p.1 = c ∧ p.2.1 = o)) =
        l.countP (fun x => decide (x = y ∨ x = Sliced.exit w y)) := by
  obtain ⟨i, s₁, s₂, e, hrow, he, rfl⟩ := exists_crossingsBefore_eq hc
  obtain ⟨a₀, ha, hov⟩ : ∃ a₀ : ℕ, a₀ < 2 ∧
      ((false == decide (a₀ = 1)) == decide (e = Elementary.crossPos)) = o := by
    by_cases h : decide (e = Elementary.crossPos) = o
    · exact ⟨0, by omega, by simpa using h⟩
    · refine ⟨1, by omega, ?_⟩
      revert h
      cases decide (e = Elementary.crossPos) <;> cases o <;> simp
  refine ⟨(i, false, simpleEnds s₁ false + a₀), isEnd_of_row hrow false
    ((ends_of_isCross he false).symm ▸ ha), fun l hl => ?_⟩
  induction l with
  | nil =>
    intro r
    simp [passagesAux]
  | cons x l ih =>
    intro r
    obtain ⟨r', hr'⟩ := countP_passagesAux_cons hrow he ha hov (hl x List.mem_cons_self) l r
    rw [hr', List.countP_cons, ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) r']
    simp

end Sliced

end Diagram

namespace Hennings

open Diagram Diagram.Sliced

/-- A base point of a sliced link diagram is an end of a piece. -/
theorem closureBracket.IsBasePoints.isEnd {w : List (List Elementary)} {gs : List (ℕ × Bool × ℕ)}
    (h : closureBracket.IsBasePoints w gs) {g : ℕ × Bool × ℕ} (hg : g ∈ gs) : IsEnd w g := by
  have h1 := h.2.2.1 g hg
  unfold IsEnd
  rw [h1.1]
  exact h1.2

/-- Every entrance of the walks from the base points is an end of a piece. -/
theorem closureBracket.IsBasePoints.isEnd_of_mem_flatMap {w : List (List Elementary)}
    {gs : List (ℕ × Bool × ℕ)}
    (h : closureBracket.IsBasePoints w gs) {x : ℕ × Bool × ℕ}
    (hx : x ∈ gs.flatMap (orbit w)) : IsEnd w x := by
  obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.1 hx
  exact ((h.isEnd hg).orbit_closed h.1).2.1 x hxg

/-- If the walks from two ends of pieces share an entrance, the second end is on the first walk. -/
theorem mem_orbit_of_common {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g g' x : ℕ × Bool × ℕ} (hg : IsEnd w g) (hg' : IsEnd w g') (hx : x ∈ orbit w g)
    (hx' : x ∈ orbit w g') : g' ∈ orbit w g :=
  (hg.orbit_perm hw hx).mem_iff.1
    ((hg'.orbit_perm hw hx').mem_iff.2 (hg'.orbit_closed hw).2.2.2.2)

/-- The walks from the base points enter no piece twice at the same end. -/
theorem closureBracket.IsBasePoints.nodup_flatMap_orbit {w : List (List Elementary)}
    {gs : List (ℕ × Bool × ℕ)}
    (h : closureBracket.IsBasePoints w gs) : (gs.flatMap (orbit w)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun g hg => ((h.isEnd hg).orbit_closed h.1).1, ?_⟩
  refine List.Pairwise.imp_of_mem (fun {g g'} hg hg' hne => ?_) h.2.1
  intro x hx hx'
  exact (h.2.2.2.1 g hg g' hg' hne).1
    (mem_orbit_of_common h.1 (h.isEnd hg) (h.isEnd hg') hx hx')

/-- No walk from a base point enters a piece strand at the end where such a walk leaves it. -/
theorem closureBracket.IsBasePoints.disjoint_map_exit {w : List (List Elementary)}
    {gs : List (ℕ × Bool × ℕ)}
    (h : closureBracket.IsBasePoints w gs) :
    List.Disjoint (gs.flatMap (orbit w)) ((gs.flatMap (orbit w)).map (Sliced.exit w)) := by
  intro x hx hx'
  obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.1 hx
  obtain ⟨x', hx'A, rfl⟩ := List.mem_map.1 hx'
  obtain ⟨g', hg', hxg'⟩ := List.mem_flatMap.1 hx'A
  have hgE := h.isEnd hg
  have hgE' := h.isEnd hg'
  have hmem : Sliced.exit w x' ∈ orbit w (Sliced.cross g') := by
    rw [hgE'.orbit_cross h.1, List.mem_reverse]
    exact List.mem_map_of_mem hxg'
  have hc : Sliced.cross g' ∈ orbit w g :=
    mem_orbit_of_common h.1 hgE (hgE'.cross h.1) hxg hmem
  by_cases hne : g = g'
  · subst hne
    exact hgE.cross_notMem_orbit h.1 hc
  · exact (h.2.2.2.1 g hg g' hg' hne).2 hc

/-- Every end of a piece is an entrance of a walk from a base point or the exit of one. -/
theorem closureBracket.IsBasePoints.mem_or_mem_map_exit {w : List (List Elementary)}
    {gs : List (ℕ × Bool × ℕ)}
    (h : closureBracket.IsBasePoints w gs) {y : ℕ × Bool × ℕ} (hy : IsEnd w y) :
    y ∈ gs.flatMap (orbit w) ∨ y ∈ (gs.flatMap (orbit w)).map (Sliced.exit w) := by
  obtain ⟨L, hL, hmemL⟩ := exists_list_isEnd w
  have hinj : ∀ a ∈ gs.flatMap (orbit w), ∀ b ∈ gs.flatMap (orbit w),
      Sliced.exit w a = Sliced.exit w b → a = b := fun a ha b hb hab => by
    rw [← (h.isEnd_of_mem_flatMap ha).exit_exit, ← (h.isEnd_of_mem_flatMap hb).exit_exit, hab]
  have hnd : (gs.flatMap (orbit w) ++ (gs.flatMap (orbit w)).map (Sliced.exit w)).Nodup :=
    (h.nodup_flatMap_orbit).append ((h.nodup_flatMap_orbit).map_on hinj) (h.disjoint_map_exit)
  have hsub : gs.flatMap (orbit w) ++ (gs.flatMap (orbit w)).map (Sliced.exit w) ⊆ L := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hmemL z (h.isEnd_of_mem_flatMap hz)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      exact hmemL _ (h.isEnd_of_mem_flatMap ha).exit
  have hlen : L.length ≤
      (gs.flatMap (orbit w) ++ (gs.flatMap (orbit w)).map (Sliced.exit w)).length := by
    rw [List.length_append, List.length_map, List.length_flatMap, hL, ← h.2.2.2.2]
    omega
  exact List.mem_append.1 (((hnd.subperm hsub).perm_of_length_le hlen).mem_iff.2 (hmemL y hy))

/-- In a list without repetition that contains `a` and not `b`, one entry is `a` or `b`. -/
theorem countP_eq_or_eq_of_mem_of_notMem {α : Type*} [DecidableEq α] {a b : α} {l : List α}
    (hnd : l.Nodup)
    (ha : a ∈ l) (hb : b ∉ l) : l.countP (fun x => decide (x = a ∨ x = b)) = 1 := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.countP_cons]
    have hbx : x ≠ b := fun hxb => hb (hxb ▸ List.mem_cons_self)
    have hbl : b ∉ l := fun hbl => hb (List.mem_cons_of_mem _ hbl)
    rcases List.mem_cons.1 ha with rfl | hal
    · have h0 : l.countP (fun x => decide (x = a ∨ x = b)) = 0 := by
        rw [List.countP_eq_zero]
        intro z hz
        simp only [decide_eq_true_eq, not_or]
        exact ⟨fun hza => hnd.1 (hza ▸ hz), fun hzb => hbl (hzb ▸ hz)⟩
      rw [h0]
      simp
    · have hxa : x ≠ a := fun hxa => hnd.1 (hxa ▸ hal)
      rw [ih hnd.2 hal hbl]
      simp [hxa, hbx]

/-- Counting the entries equal to one of two values does not depend on their order. -/
theorem countP_eq_or_eq_comm {α : Type*} [DecidableEq α] (a b : α) (l : List α) :
    l.countP (fun x => decide (x = a ∨ x = b)) = l.countP (fun x => decide (x = b ∨ x = a)) :=
  List.countP_congr fun x _ => by
    simp only [decide_eq_true_eq]
    exact or_comm

/-- The walks from base points enter every piece strand exactly once: for an end `y` of a piece,
exactly one entry of the walks is `y` or the other end `exit w y` of its strand. -/
theorem closureBracket.IsBasePoints.countP_orbit {w : List (List Elementary)}
    {gs : List (ℕ × Bool × ℕ)} (h : closureBracket.IsBasePoints w gs) {y : ℕ × Bool × ℕ}
    (hy : IsEnd w y) :
    (gs.flatMap (orbit w)).countP (fun x => decide (x = y ∨ x = Sliced.exit w y)) = 1 := by
  have hnd := h.nodup_flatMap_orbit
  have hdis := h.disjoint_map_exit
  rcases h.mem_or_mem_map_exit hy with hmem | hmem
  · exact countP_eq_or_eq_of_mem_of_notMem hnd hmem fun hex =>
      hdis hmem (List.mem_map.2 ⟨_, hex, hy.exit_exit⟩)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hmem
    rw [countP_eq_or_eq_comm, (h.isEnd_of_mem_flatMap ha).exit_exit]
    exact countP_eq_or_eq_of_mem_of_notMem hnd ha fun hex => hdis hex hmem

/-- The walks from base points pass every crossing exactly once over and exactly once under. -/
theorem closureBracket.IsBasePoints.countP_passages {w : List (List Elementary)}
    {gs : List (ℕ × Bool × ℕ)} (h : closureBracket.IsBasePoints w gs) {c : ℕ}
    (hc : c < (dartEnds w).length / 4) (o : Bool) :
    (gs.flatMap (passages w)).countP (fun p => decide (p.1 = c ∧ p.2.1 = o)) = 1 := by
  obtain ⟨y, hy, hcount⟩ := exists_isEnd_countP_passagesAux hc o
  rw [← h.countP_orbit hy, List.countP_flatMap, List.countP_flatMap]
  congr 1
  refine List.map_congr_left fun g hg => ?_
  exact hcount _ ((h.isEnd hg).orbit_closed h.1).2.1 0

end Hennings
