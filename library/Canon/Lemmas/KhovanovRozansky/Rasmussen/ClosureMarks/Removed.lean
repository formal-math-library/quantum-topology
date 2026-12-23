/-
The contracted marks of a closed braid: the level wiring is the arcs ending at them together
with the kept factors, and they are the marks that do not remain.
-/
import Canon.Lemmas.KhovanovRozansky.Rasmussen.ClosureMarks
import Canon.Lemmas.KhovanovRozansky.Moves.MultiContract

/-!
# The contracted marks of a closed braid

The marks of the closed braid of a word `w` that are contracted are the marks just below a
letter at the positions at which it does not cross, and the marks at level `0` at the positions
at which some letter crosses.  Each of them is the end of one arc of the level wiring, which
starts at the mark one level up (`levelCodes_perm`); they are listed without repetition
(`nodup_removedMarks`); and they are the marks that are not the mark of an arc of the closure
diagram or of a position at which no letter crosses (`mem_removedMarks_iff`), these marks being
different for different arcs and positions (`rootMark_injective`).
-/

open MatrixFactorization

namespace KhovanovRozansky

namespace Rasmussen

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The mark below a letter determines the position. -/
theorem below_injective (j : Fin w.length) : Function.Injective (below w j) := fun _ _ h =>
  (Prod.mk.inj (toLex.injective h)).2

/-! ### The level wiring -/

/-- The level wiring consists of the arcs from the mark one level up to every contracted
mark and of the kept factors. -/
theorem levelCodes_perm :
    (levelCodes w).Perm
      ((removedMarks w).map (parentArc (markParent w) fun _ => true) ++ keptCodes w) := by
  have hsplit : (((List.finRange m).map fun s =>
        PieceCode.arc (toLex (Fin.last w.length, s)) (toLex ((0 : Fin (w.length + 1)), s))) :
        List (PieceCode (Mark w))).Perm
      ((((List.finRange m).filter fun s => ∃ j : Fin w.length, Braid.Touches w s.val j).map
            fun s => (toLex ((0 : Fin (w.length + 1)), s) : Mark w)).map
          (parentArc (markParent w) fun _ => true) ++
        ((List.finRange m).filter fun s => ∀ j : Fin w.length, ¬ Braid.Touches w s.val j).map
          fun s => PieceCode.arc (toLex (Fin.last w.length, s)) (toLex (0, s))) := by
    have hfun : ((parentArc (markParent w) fun _ => true) ∘
        fun s : Fin m => (toLex ((0 : Fin (w.length + 1)), s) : Mark w)) =
        fun s => PieceCode.arc (toLex (Fin.last w.length, s)) (toLex (0, s)) := by
      funext s
      rw [Function.comp_apply, parentArc, if_pos rfl, markParent_zero]
    have hf : (List.finRange m).filter
        (fun s => !decide (∃ j : Fin w.length, Braid.Touches w s.val j)) =
        (List.finRange m).filter fun s => ∀ j : Fin w.length, ¬ Braid.Touches w s.val j := by
      refine List.filter_congr fun s _ => ?_
      rw [← decide_not, decide_eq_decide, not_exists]
    have h := List.filter_append_perm
      (fun s : Fin m => decide (∃ j : Fin w.length, Braid.Touches w s.val j)) (List.finRange m)
    rw [hf] at h
    rw [List.map_map, hfun, ← List.map_append]
    exact (h.map _).symm
  have harcs : ((List.finRange w.length).flatMap fun j =>
        ((List.finRange m).filter fun s =>
          s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1).map (below w j)).map
        (parentArc (markParent w) fun _ => true) =
      (List.finRange w.length).flatMap fun j =>
        ((List.finRange m).filter fun s =>
          s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1).map fun s =>
            PieceCode.arc (above w j s) (below w j s) := by
    rw [List.map_flatMap]
    refine congrArg (fun f => List.flatMap f (List.finRange w.length)) (funext fun j => ?_)
    rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    rw [Function.comp_apply, parentArc, if_pos rfl, markParent_below]
  rw [levelCodes, removedMarks, keptCodes, List.map_append, harcs]
  refine (List.Perm.append_left _ hsplit).trans ?_
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  abel

/-! ### The list of the contracted marks -/

/-- A mark at level `0` is contracted exactly when some letter crosses at its position. -/
theorem zero_mem_removedMarks_iff (s : Fin m) :
    (toLex ((0 : Fin (w.length + 1)), s) : Mark w) ∈ removedMarks w ↔
      ∃ j : Fin w.length, Braid.Touches w s.val j := by
  rw [removedMarks, List.mem_append]
  constructor
  · rintro (h | h)
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
      obtain ⟨s', -, hs'⟩ := List.mem_map.1 hj
      exact absurd (congrArg (fun r : Mark w => (ofLex r).1) hs') (Fin.succ_ne_zero j)
    · obtain ⟨s', hs', h'⟩ := List.mem_map.1 h
      obtain rfl : s' = s := (Prod.mk.inj (toLex.injective h')).2
      exact of_decide_eq_true (List.mem_filter.1 hs').2
  · exact fun h => Or.inr (List.mem_map.2
      ⟨s, List.mem_filter.2 ⟨List.mem_finRange s, decide_eq_true h⟩, rfl⟩)

/-- A mark just below a letter is contracted exactly when the letter does not cross at its
position. -/
theorem below_mem_removedMarks_iff (j : Fin w.length) (s : Fin m) :
    below w j s ∈ removedMarks w ↔ s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1 := by
  rw [removedMarks, List.mem_append]
  constructor
  · rintro (h | h)
    · obtain ⟨j', -, hj'⟩ := List.mem_flatMap.1 h
      obtain ⟨s', hs', h'⟩ := List.mem_map.1 hj'
      obtain ⟨h1, h2⟩ := Prod.mk.inj (toLex.injective h')
      obtain rfl : j' = j := Fin.succ_injective _ h1
      obtain rfl : s' = s := h2
      exact of_decide_eq_true (List.mem_filter.1 hs').2
    · obtain ⟨s', -, h'⟩ := List.mem_map.1 h
      exact absurd (congrArg (fun r : Mark w => (ofLex r).1) h').symm (Fin.succ_ne_zero j)
  · exact fun h => Or.inl (List.mem_flatMap.2 ⟨j, List.mem_finRange j, List.mem_map.2
      ⟨s, List.mem_filter.2 ⟨List.mem_finRange s, decide_eq_true h⟩, rfl⟩⟩)

/-- The list of the contracted marks has no repetition. -/
theorem nodup_removedMarks : (removedMarks w).Nodup := by
  rw [removedMarks, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => ((List.nodup_finRange m).filter _).map (below_injective w j),
      (List.nodup_finRange w.length).imp ?_⟩
    intro j j' hjj'
    refine List.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨s', -, h'⟩ := List.mem_map.1 hx'
    exact hjj' (Fin.succ_injective _ (Prod.mk.inj (toLex.injective h')).1).symm
  · exact ((List.nodup_finRange m).filter _).map fun s s' h =>
      (Prod.mk.inj (toLex.injective h)).2
  · intro x hx y hy hxy
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hx
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hj
    obtain ⟨s', -, rfl⟩ := List.mem_map.1 hy
    exact absurd (congrArg (fun r : Mark w => (ofLex r).1) hxy) (Fin.succ_ne_zero j)

/-! ### The marks that remain -/

/-- The root darts of the closure diagram are the two darts below every crossing. -/
theorem isRootDart_closureTangle_inl (x : Fin w.length × ZMod 4) :
    IsRootDart (closureTangle w) (closureTangleOrientation w) (Sum.inl x) ↔
      x.2 = 0 ∨ x.2 = 3 := by
  constructor
  · rintro (h | ⟨h, -⟩)
    · cases h
    · exact of_decide_eq_true h
  · exact fun h => Or.inr ⟨decide_eq_true h, rfl⟩

/-- A mark at level `0` remains exactly when no letter crosses at its position. -/
theorem zero_mem_range_rootMark_iff (s : Fin m) :
    (toLex ((0 : Fin (w.length + 1)), s) : Mark w) ∈ Set.range (rootMark w) ↔
      ∀ j : Fin w.length, ¬ Braid.Touches w s.val j := by
  constructor
  · rintro ⟨(⟨x | p, hx⟩ | t), h⟩
    · exact absurd (congrArg (fun r : Mark w => (ofLex r).1) h) (Fin.succ_ne_zero x.1)
    · exact p.elim (fun i => i.elim0) fun i => i.elim0
    · obtain rfl : t.1 = s := (Prod.mk.inj (toLex.injective h)).2
      exact t.2
  · exact fun h => ⟨Sum.inr ⟨s, h⟩, rfl⟩

/-- A mark just below a letter remains exactly when the letter crosses at its position. -/
theorem below_mem_range_rootMark_iff (j : Fin w.length) (s : Fin m) :
    below w j s ∈ Set.range (rootMark w) ↔
      s = leftPos (w.get j).1 ∨ s = rightPos (w.get j).1 := by
  constructor
  · rintro ⟨(⟨x | p, hx⟩ | t), h⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (toLex.injective h)
      obtain ⟨j', a⟩ := x
      obtain rfl : j' = j := Fin.succ_injective _ h1
      rw [← h2]
      by_cases ha : a = 0
      · exact Or.inr (if_pos ha)
      · exact Or.inl (if_neg ha)
    · exact p.elim (fun i => i.elim0) fun i => i.elim0
    · exact absurd (congrArg (fun r : Mark w => (ofLex r).1) h).symm (Fin.succ_ne_zero j)
  · rintro (rfl | rfl)
    · exact ⟨Sum.inl ⟨Sum.inl (j, 3),
        (isRootDart_closureTangle_inl w (j, 3)).2 (Or.inr rfl)⟩, rfl⟩
    · exact ⟨Sum.inl ⟨Sum.inl (j, 0),
        (isRootDart_closureTangle_inl w (j, 0)).2 (Or.inl rfl)⟩, rfl⟩

/-- The contracted marks are the marks that do not remain. -/
theorem mem_removedMarks_iff (x : Mark w) :
    x ∈ removedMarks w ↔ x ∉ Set.range (rootMark w) := by
  obtain ⟨⟨l, s⟩, rfl⟩ := toLex.surjective x
  refine Fin.cases ?_ (fun j => ?_) l
  · rw [zero_mem_removedMarks_iff, zero_mem_range_rootMark_iff, not_forall_not]
  · change below w j s ∈ removedMarks w ↔ below w j s ∉ Set.range (rootMark w)
    rw [below_mem_removedMarks_iff, below_mem_range_rootMark_iff, not_or]

/-- Different arcs of the closure diagram and different free positions have different
marks. -/
theorem rootMark_injective : Function.Injective (rootMark w) := by
  rintro (⟨x | p, hx⟩ | s) (⟨y | q, hy⟩ | t) h
  · obtain ⟨j, a⟩ := x
    obtain ⟨j', b⟩ := y
    obtain ⟨h1, h2⟩ := Prod.mk.inj (toLex.injective h)
    obtain rfl : j = j' := Fin.succ_injective _ h1
    have ha := (isRootDart_closureTangle_inl w (j, a)).1 hx
    have hb := (isRootDart_closureTangle_inl w (j, b)).1 hy
    have h30 : (3 : ZMod 4) ≠ 0 := by decide
    have hab : a = b := by
      change (if a = 0 then rightPos (w.get j).1 else leftPos (w.get j).1) =
        if b = 0 then rightPos (w.get j).1 else leftPos (w.get j).1 at h2
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · rw [if_pos rfl, if_neg h30] at h2
        exact absurd h2.symm (leftPos_ne_rightPos _)
      · rw [if_neg h30, if_pos rfl] at h2
        exact absurd h2 (leftPos_ne_rightPos _)
      · rfl
    subst hab
    rfl
  · exact q.elim (fun i => i.elim0) fun i => i.elim0
  · exact absurd (congrArg (fun r : Mark w => (ofLex r).1) h) (Fin.succ_ne_zero x.1)
  · exact p.elim (fun i => i.elim0) fun i => i.elim0
  · exact p.elim (fun i => i.elim0) fun i => i.elim0
  · exact p.elim (fun i => i.elim0) fun i => i.elim0
  · exact absurd (congrArg (fun r : Mark w => (ofLex r).1) h).symm (Fin.succ_ne_zero y.1)
  · exact q.elim (fun i => i.elim0) fun i => i.elim0
  · exact congrArg Sum.inr (Subtype.ext (Prod.mk.inj (toLex.injective h)).2)

end Rasmussen

end KhovanovRozansky
