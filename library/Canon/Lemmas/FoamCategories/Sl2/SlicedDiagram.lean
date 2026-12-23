/-
Every link diagram is drawn by moves on uprights labelled 0, 1 and 2.
-/
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.SlicedPlanar
import Canon.Lemmas.FoamCategories.Sl2.SliceLabels
import Canon.Lemmas.FoamCategories.Sl2.SliceLadder

/-!
# Every link diagram as a word drawn on uprights

The code read off the word of a slice of a planar code is that code, up to relabelling, and
circles on top add the components without crossings.  So every code is, up to relabelling, read
off a word that is drawn by rungs and crossings on `2, …, 2, 0, …, 0`.

## Main results

* `FoamCat.IsLabelling.iso_toPD`: the code of a labelled word.
* `FoamCat.exists_ladder_diagram`: every link diagram arises.
-/

namespace FoamCat

open Diagram Sliced

variable {w : List (List Elementary)}

/-- The entries of the list of the ends of all crossings. -/
theorem getElem?_flatMap_quad {n : ℕ} (isOver : Fin n × ZMod 4 → Bool) :
    ∀ (ks : List (Fin n × ZMod 4)) (c i : ℕ), i < 4 →
      (ks.flatMap (quad isOver))[4 * c + i]? =
        ks[c]?.map fun d => (some (d.1, d.2 + (i : ZMod 4)), !isOver d)
  | [], c, i, _ => by simp
  | d :: ks, 0, i, hi => by
    rw [List.flatMap_cons, List.getElem?_append_left (by simp [quad]; omega)]
    interval_cases i <;> simp [quad]
  | d :: ks, c + 1, i, hi => by
    rw [List.flatMap_cons, List.getElem?_append_right (by simp [quad]; omega),
      show 4 * (c + 1) + i - (quad isOver d).length = 4 * c + i by simp [quad]; omega,
      getElem?_flatMap_quad isOver ks c i hi]
    simp

/-- Across a line of a closed labelled word the labels change by the arc map. -/
theorem IsLabelling.val_cross {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
    {isOver : Fin n × ZMod 4 → Bool} {ks : List (Fin n × ZMod 4)}
    {val : ℕ × Bool × ℕ → Option (Fin n × ZMod 4)} (hee : ∀ d, edge (edge d) = d)
    (hw : IsSliced w 0 0) (h : IsLabelling edge isOver w [] ks val) {g : ℕ × Bool × ℕ}
    (hg : IsEnd w g) : val (Sliced.cross g) = (val g).map edge := by
  have hout := hg.isOuter hw
  have hlen := lt_length_of_lt_simpleEnds hg
  obtain ⟨j, b, a⟩ := g
  cases b
  · simp only [isOuter, Bool.false_eq_true, if_false, decide_eq_false_iff_not] at hout
    exact h.line j a (by simp only at hlen; omega)
  · simp only [isOuter, if_true, decide_eq_false_iff_not] at hout
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hout
    show val (j, false, a) = (val (j + 1, true, a)).map edge
    rw [h.line j a hlen]
    cases val (j, false, a) <;> simp [hee]

/-- **The code of a labelled word, with the relabelling.**  A closed word whose ends have labels
in a planar code, each crossing once, and which has as many components without crossings as the
code has, gives that code after the relabelling that takes the crossing number `c` of the word to
the crossing of the dart `ks[c]` and its bottom left end to that dart. -/
theorem IsLabelling.exists_isIsoVia_toPD {D : PD} {ks : List (D.Crossing × ZMod 4)}
    {val : ℕ × Bool × ℕ → Option D.Dart} (h : IsLabelling D.edge D.isOver w [] ks val)
    (hw : IsSliced w 0 0) (hnd : (ks.map Prod.fst).Nodup) (hall : ∀ c, c ∈ ks.map Prod.fst)
    (hfree : (freeLeaders w).length = D.loops) :
    ∃ e r, (toPD w).IsIsoVia D e r ∧ ∀ c, ks[c.val]? = some (e c, r c) := by
  have hlen : (dartEnds w).length / 4 = ks.length := by
    have := congrArg List.length h.darts
    rw [List.length_map, List.length_flatMap] at this
    simp [quad] at this
    omega
  let φ : Fin ((dartEnds w).length / 4) × ZMod 4 → D.Dart := fun d =>
    ((ks[d.1.1]'(hlen ▸ d.1.2)).1, d.2 + (ks[d.1.1]'(hlen ▸ d.1.2)).2)
  have hval : ∀ d, val (dartEnd w d) = some (φ d) ∧
      isNegEnd w (dartEnd w d) = !D.isOver (ks[d.1.1]'(hlen ▸ d.1.2)) := by
    intro d
    have h1 := getElem?_flatMap_quad D.isOver ks d.1.1 d.2.val (ZMod.val_lt d.2)
    rw [← h.darts, List.getElem?_map, List.getElem?_eq_getElem (dartIndex_lt d),
      List.getElem?_eq_getElem (hlen ▸ d.1.2), ← dartEnd_eq_getElem, Option.map_some,
      Option.map_some, ZMod.natCast_zmod_val] at h1
    injection h1 with h1
    rw [Prod.mk.injEq] at h1
    exact ⟨h1.1.trans (by rw [add_comm]), h1.2⟩
  have hinj : Function.Injective φ := by
    intro d d' hd
    rw [Prod.mk.injEq] at hd
    have hc : d.1 = d'.1 := Fin.ext ((hnd.getElem_inj_iff (i := d.1.1) (j := d'.1.1)
      (hi := by simpa using hlen ▸ d.1.2) (hj := by simpa using hlen ▸ d'.1.2)).1
        (by simpa using hd.1))
    refine Prod.ext hc ?_
    have := hd.2
    simp only [hc] at this
    exact add_right_cancel this
  have hedge : ∀ d, φ (edgeFun w d) = D.edge (φ d) := by
    intro d
    obtain ⟨hd, hdc⟩ := mem_dartEnds_iff.1 (dartEnd_mem d)
    obtain ⟨k, hk, -, hkD⟩ := firstCross_walk hw hd hdc
    have hit : ∀ i ≤ k, val ((next w)^[i] (Sliced.cross (dartEnd w d))) =
        (val (dartEnd w d)).map D.edge := by
      intro i hi
      induction i with
      | zero => exact h.val_cross D.edge_edge hw hd
      | succ i ih =>
        have he := (hd.cross hw).iterate_next hw i
        rw [Function.iterate_succ_apply', Sliced.next, h.val_cross D.edge_edge hw he.exit,
          h.exit _ he (hk i (by omega)), ← ih (by omega)]
        cases val ((next w)^[i] (Sliced.cross (dartEnd w d))) <;> simp [D.edge_edge]
    have := hit k le_rfl
    rw [hkD, ← dartEnd_edgeFun hw, (hval _).1, (hval _).1] at this
    exact Option.some.inj this
  have hee : ∀ d, edgeFun w (edgeFun w d) = d :=
    fun d => hinj (by rw [hedge, hedge, D.edge_edge])
  have hne : ∀ d, edgeFun w d ≠ d := fun d hd => D.edge_ne (φ d) (by rw [← hedge, hd])
  have hover : ∀ (d : D.Dart) (j : ZMod 4),
      D.isOver (d.1, j + d.2) = PD.overOfOdd (fun _ => !D.isOver d) (d.1, j) := by
    intro d j
    have step : ∀ i, D.isOver (d.1, i + 1 + d.2) = !D.isOver (d.1, i + d.2) := fun i => by
      rw [add_right_comm, D.isOver_rot]
    have hdec : ∀ (b : Bool) (j : ZMod 4),
        (j = 0 ∨ j = 2 → (decide (j = 1 ∨ j = 3) == !b) = b) ∧
          (j = 1 ∨ j = 3 → (decide (j = 1 ∨ j = 3) == !b) = !b) := by decide
    rcases Diagram.Realization.zmod4_eq j with rfl | rfl | rfl | rfl
    · rw [zero_add]
      exact ((hdec _ 0).1 (Or.inl rfl)).symm
    · rw [← zero_add (1 : ZMod 4), step, zero_add]
      exact ((hdec _ 1).2 (Or.inl rfl)).symm
    · rw [show (2 : ZMod 4) = 0 + 1 + 1 from rfl, step, step, zero_add, Bool.not_not]
      exact ((hdec _ 2).1 (Or.inr rfl)).symm
    · rw [show (3 : ZMod 4) = 0 + 1 + 1 + 1 from rfl, step, step, step, zero_add, Bool.not_not]
      exact ((hdec _ 3).2 (Or.inr rfl)).symm
  generalize hP : toPD w = P
  rw [toPD_eq] at hP
  simp only [dif_pos (⟨hw, hee, hne⟩ :
    IsSliced w 0 0 ∧ (∀ d, edgeFun w (edgeFun w d) = d) ∧ ∀ d, edgeFun w d ≠ d)] at hP
  subst hP
  let e : Fin ((dartEnds w).length / 4) → D.Crossing := fun c => (ks[c.1]'(hlen ▸ c.2)).1
  have hbij : Function.Bijective e := by
    refine ⟨fun c c' hcc => ?_, fun c => ?_⟩
    · exact Fin.ext ((hnd.getElem_inj_iff (i := c.1) (j := c'.1) (hi := by simpa using hlen ▸ c.2)
        (hj := by simpa using hlen ▸ c'.2)).1 (by simpa using hcc))
    · obtain ⟨i, hi, hic⟩ := List.mem_iff_getElem.1 (hall c)
      exact ⟨⟨i, by simp at hi; omega⟩, by simpa [e] using hic⟩
  refine ⟨Equiv.ofBijective e hbij, fun c => (ks[c.1]'(hlen ▸ c.2)).2,
    ⟨hfree, fun c i => (hedge (c, i)).symm, fun c i => ?_⟩,
    fun c => List.getElem?_eq_getElem (hlen ▸ c.2)⟩
  have hn : isNegEnd w ((dartEnds w).getD (4 * c.val) (0, false, 0)) =
      !D.isOver (ks[c.1]'(hlen ▸ c.2)) := (hval (c, 0)).2
  have h1 := hover (ks[c.1]'(hlen ▸ c.2)) i
  simp only [PD.overOfOdd] at h1 ⊢
  rw [show (Equiv.ofBijective e hbij) c = (ks[c.1]'(hlen ▸ c.2)).1 from rfl, h1, hn]

/-- **The code of a labelled word.**  A closed word whose ends have labels in a planar code, each
crossing once, and which has as many components without crossings as the code has, gives that
code up to relabelling. -/
theorem IsLabelling.iso_toPD {D : PD} {ks : List (D.Crossing × ZMod 4)}
    {val : ℕ × Bool × ℕ → Option D.Dart} (h : IsLabelling D.edge D.isOver w [] ks val)
    (hw : IsSliced w 0 0) (hnd : (ks.map Prod.fst).Nodup) (hall : ∀ c, c ∈ ks.map Prod.fst)
    (hfree : (freeLeaders w).length = D.loops) : (toPD w).Iso D := by
  obtain ⟨e, r, hvia, -⟩ := h.exists_isIsoVia_toPD hw hnd hall hfree
  exact (PD.iso_iff _ _).2 ⟨e, r, hvia⟩

/-- The leaders of the components are left ends of maxima. -/
theorem mem_leadersAux : ∀ (gs acc : List (ℕ × Bool × ℕ)) (g : ℕ × Bool × ℕ),
    g ∈ leadersAux w gs acc → g ∈ gs ∨ g ∈ acc
  | [], _, _, hg => Or.inr hg
  | x :: gs, acc, g, hg => by
    rw [leadersAux] at hg
    split at hg
    · exact (mem_leadersAux gs acc g hg).imp_left (List.mem_cons_of_mem x)
    · rcases mem_leadersAux gs _ g hg with h | h
      · exact Or.inl (List.mem_cons_of_mem x h)
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact Or.inr h
        · exact Or.inl (by simp)

/-- A word in which the strand below the left end of every maximum falls into a crossing has no
component without crossings. -/
theorem freeLeaders_eq_nil_of_falls (hw : IsSliced w 0 0)
    (hfalls : ∀ g, IsEnd w g → isMaxEnd w g = true → Falls w (g.1 + 1, true, g.2.2)) :
    freeLeaders w = [] := by
  rw [freeLeaders, List.filter_eq_nil_iff]
  intro g hg hfree
  rcases mem_leadersAux _ _ g hg with hg | hg
  swap
  · simp at hg
  obtain ⟨hend, hmax⟩ := List.mem_filter.1 hg
  have hend := mem_allEnds_iff_isEnd.1 hend
  have hfalls := hfalls g hend hmax
  obtain ⟨j, b, a⟩ := g
  obtain rfl : b = false := by
    cases b
    · rfl
    · obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hend.exists_piece
      simp only at hrow hloc ha
      rw [ha, isMaxEnd, pieceAt_eq w j s₁ s₂ e hrow true loc hloc] at hmax
      cases e <;> simp [Elementary.ends] at hloc hmax
  obtain ⟨k, hk⟩ := hfalls.exists_iterate
  have hcross : Sliced.cross (j, false, a) = (j + 1, true, a) := rfl
  rw [← hcross] at hk
  set D := (next w)^[k] (Sliced.cross (j, false, a))
  have hD : IsEnd w D := (hend.cross hw).iterate_next hw k
  have hback : (next w)^[k + 1] (exit w D) = (j, false, a) := by
    rw [Function.iterate_succ_apply, show next w (exit w D) = Sliced.cross D from
      congrArg Sliced.cross hD.exit_exit, (hend.cross hw).iterate_next_cross_iterate_next hw k k
        le_rfl, Nat.sub_self, Function.iterate_zero, id, hend.cross_cross hw]
  have hmem := mem_orbit_of_iterate hw hD.exit hback
  have := List.all_eq_true.1 hfree _ hmem
  rw [hD.isCrossEnd_exit, hk] at this
  simp at this

/-- The word of a slice has no component without crossings. -/
theorem Slice.freeLeaders_eq_nil {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
    {isOver : Fin n × ZMod 4 → Bool} {cs : List (Fin n)}
    (h : Slice edge isOver w cs []) (hw : IsSliced w 0 0) : freeLeaders w = [] :=
  freeLeaders_eq_nil_of_falls hw h.falls.2

/-- **Every link diagram arises.**  For every large `B` it is read off, up to relabelling, a word
that the moves draw from and to `B` labels `2` and `B` labels `0`. -/
theorem exists_ladder_diagram (D : PD) {P : ℕ → List (List Elementary) → List (Fin 3) → Prop}
    (hP : LadderMoves P) :
    ∃ B₀, ∀ B, B₀ ≤ B → ∃ w, IsSliced w 0 0 ∧
      P B w (List.replicate B 2 ++ List.replicate B 0) ∧ (toPD w).Iso D := by
  obtain ⟨B₀, h⟩ := exists_ladder_slice D D.loops hP
  refine ⟨B₀, fun B hB => ?_⟩
  obtain ⟨w, cs, hnd, hall, hs, hP⟩ := h B hB
  obtain ⟨hw, ks, val, rfl, hl⟩ := hs.exists_isLabelling D.edge_edge
  have key : ∀ k, IsSliced (circleWord^[k] w) 0 0 ∧
      (∃ val, IsLabelling D.edge D.isOver (circleWord^[k] w) [] ks val) ∧
      (freeLeaders (circleWord^[k] w)).length = k := by
    intro k
    induction k with
    | zero =>
      exact ⟨hw, ⟨val, hl⟩, by rw [Function.iterate_zero, id, hs.freeLeaders_eq_nil hw]; rfl⟩
    | succ k ih =>
      obtain ⟨hw', ⟨val', hl'⟩, hk⟩ := ih
      rw [Function.iterate_succ_apply']
      exact ⟨isSliced_circle hw', hl'.circle, by rw [length_freeLeaders_circle hw', hk]⟩
  obtain ⟨hw', ⟨val', hl'⟩, hk⟩ := key D.loops
  exact ⟨_, hw', hP, hl'.iso_toPD hw' hnd hall hk⟩

end FoamCat
