/-
A diagram with a ring put round one of its strands.
-/
import Canon.Lemmas.Diagram.OrbitChain
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Steps
import Canon.Lemmas.Kontsevich.Combinatorial.OfShapes

/-!
# A diagram with a ring inserted

The levels, directions and walks with a ring put in are those of a decomposed parenthesised
diagram with one component more.

* `Kontsevich.ParenthesizedDiagram.IsRingSite.exists_insertion`: the diagram exists.
-/

open Kontsevich.Level.Shape (passPlace midPlace ringPath)

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ} {D : ParenthesizedDiagram k} {j p : ℕ} {t : FreeMagma Unit}

/-- The points that replace a point of a walk, as a set. -/
theorem mem_insertPoint {x z : ℕ × ℕ} :
    z ∈ D.insertPoint j p x ↔
      (x.1 ≠ j ∧ z = shiftCut j x) ∨
        (x.1 = j ∧ ∃ a < 7, z = (j + a, passPlace p a x.2)) := by
  unfold insertPoint ringColumn
  split_ifs with hx hu <;> simp [hx, eq_comm]

/-- Every point is replaced by some point. -/
theorem insertPoint_ne_nil (x : ℕ × ℕ) : D.insertPoint j p x ≠ [] := by
  unfold insertPoint ringColumn
  split_ifs <;> simp

/-- The points that replace a point are listed once. -/
theorem nodup_insertPoint (x : ℕ × ℕ) : (D.insertPoint j p x).Nodup := by
  have hcol : (ringColumn j p x.2).Nodup :=
    List.nodup_range.map fun a b hab => Nat.add_left_cancel (Prod.mk.inj hab).1
  unfold insertPoint
  split_ifs
  · exact List.nodup_reverse.2 hcol
  · exact hcol
  · exact List.nodup_singleton _

/-- The points of the ring. -/
theorem mem_map_ringPath {z : ℕ × ℕ} :
    z ∈ (ringPath p).map (fun w => (j + 1 + w.1, w.2)) ↔
      (j < z.1 ∧ z.1 ≤ j + 5 ∧ z.2 = p + 2) ∨
        (z.1 = j + 3 ∧ z.2 = p) ∨
          (j < z.1 ∧ z.1 ≤ j + 5 ∧ z.1 ≠ j + 3 ∧ z.2 = p + 1) := by
  obtain ⟨r, q⟩ := z
  simp only [ringPath, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  omega

/-- The directions along a cut of the ring. -/
theorem getD_ringDirs {l : List Bool} {p : ℕ} (hp : p < l.length) (q : ℕ) :
    (Level.Shape.ringDirs l p).getD q false =
      if q < p then l.getD q false
      else if q < p + 2 then false else if q = p + 2 then true else l.getD (q - 2) false := by
  have hm : min p l.length = p := by omega
  simp only [Level.Shape.ringDirs, List.getD_eq_getElem?_getD, List.getElem?_append,
    List.length_append, List.length_take, List.length_cons, List.length_nil, hm]
  rcases (show q < p ∨ q = p ∨ q = p + 1 ∨ q = p + 2 ∨ p + 2 < q by omega) with
    h1 | rfl | rfl | rfl | h1
  · rw [if_pos (by omega), if_pos h1, if_pos h1, List.getElem?_take, if_pos h1]
  · simp
  · simp
  · simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      List.getElem?_drop]
    congr 2
    omega

namespace IsRingSite

variable (h : D.IsRingSite j t p)
include h

/-- The points of the new cuts. -/
theorem mem_cutPoints_insert {z : ℕ × ℕ} :
    z ∈ Level.cutPoints (D.insertDirs j p) (D.insertLevels j t p h.lt_leaves).length ↔
      (z.1 ≤ j ∧ z ∈ Level.cutPoints D.dirs D.levels.length) ∨
        (j < z.1 ∧ z.1 ≤ j + 5 ∧ z.2 < t.length + 2) ∨
          (j + 5 < z.1 ∧ (z.1 - 6, z.2) ∈ Level.cutPoints D.dirs D.levels.length) := by
  obtain ⟨r, q⟩ := z
  have hlt := h.lt_length
  have hlen := h.length_dirs_cut
  have hp := h.lt_leaves
  have hr : (Level.Shape.ringDirs (D.dirs.getD j []) p).length = t.length + 2 := by
    simp only [Level.Shape.ringDirs, List.length_append, List.length_take, List.length_cons,
      List.length_nil, List.length_drop, hlen]
    omega
  have key : ∀ (d : List (List Bool)) (n : ℕ) (r q : ℕ),
      (r, q) ∈ Level.cutPoints d n ↔ r < n ∧ q < (d.getD r []).length := by
    intro d n r q
    simp [Level.cutPoints]
  rw [key, key, key, h.length_insertLevels, h.getD_insertDirs]
  split_ifs <;> simp only [hr] <;> omega

/-- The points of the old cuts are replaced by different points. -/
theorem eq_of_mem_insertPoint {x y z : ℕ × ℕ}
    (hx : z ∈ D.insertPoint j p x) (hy : z ∈ D.insertPoint j p y) : x = y := by
  rw [mem_insertPoint] at hx hy
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  simp only at hx hy
  simp only [Prod.mk.injEq]
  rcases hx with ⟨h1, rfl⟩ | ⟨rfl, a, ha, rfl⟩ <;> rcases hy with ⟨h2, e⟩ | ⟨rfl, b, hb, e⟩
  · unfold shiftCut at e
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> simp only at * <;> omega
  · unfold shiftCut at e
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> simp only at * <;> omega
  · unfold shiftCut at e
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> simp only at * <;> omega
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    obtain rfl : a = b := by omega
    refine ⟨rfl, ?_⟩
    match a with
    | 0 | 6 => exact e2
    | 1 | 2 | 3 | 4 | 5 =>
      simp only [passPlace, midPlace, Nat.reduceEqDiff, if_false, if_true] at e2
      split_ifs at e2 <;> omega

/-- The new walks pass once through every new point. -/
theorem perm_flatten_insertWalk :
    (List.ofFn (D.insertWalk j p)).flatten.Perm
      (Level.cutPoints (D.insertDirs j p) (D.insertLevels j t p h.lt_leaves).length) := by
  set ring := (ringPath p).map (fun w => (j + 1 + w.1, w.2)) with hring
  have hflat : ∀ ls : List (List (ℕ × ℕ)),
      (ls.map fun l => l.flatMap (D.insertPoint j p)).flatten =
        ls.flatten.flatMap (D.insertPoint j p) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih => simp [List.flatMap_append, ih]
  have hsplit : (List.ofFn (D.insertWalk j p)).flatten =
      (List.ofFn D.walk).flatten.flatMap (D.insertPoint j p) ++ ring := by
    rw [← hflat, List.map_ofFn, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
      List.flatten_singleton]
    simp only [insertWalk, Fin.snoc_castSucc, Fin.snoc_last, hring]
    rfl
  rw [hsplit]
  refine ((List.Perm.flatMap_right _ D.covers).append_right ring).trans ?_
  have hnew : (Level.cutPoints (D.insertDirs j p)
      (D.insertLevels j t p h.lt_leaves).length).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun _ _ => List.nodup_range.map fun a b e => (Prod.mk.inj e).2,
      List.nodup_range.imp ?_⟩
    intro a b hab x hxa hxb
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hxa
    obtain ⟨v, -, e⟩ := List.mem_map.mp hxb
    exact hab (Prod.mk.inj e).1.symm
  have hcut : ∀ x, x ∈ Level.cutPoints D.dirs D.levels.length → x.1 = j → x.2 < t.length := by
    intro x hx e
    have := (D.mem_cutPoints_iff.1 hx).2
    rwa [e, ← D.length_dirs h.lt_length, h.length_dirs_cut] at this
  have hcut' : ∀ b, b < t.length → (j, b) ∈ Level.cutPoints D.dirs D.levels.length := by
    intro b hb
    refine D.mem_cutPoints_iff.2 ⟨h.lt_length, ?_⟩
    rwa [← D.length_dirs h.lt_length, h.length_dirs_cut]
  refine (List.perm_ext_iff_of_nodup ?_ hnew).2 fun z => ?_
  · refine List.nodup_append.2 ⟨List.nodup_flatMap.2 ⟨fun x _ => nodup_insertPoint x,
      D.nodup_cutPoints.imp fun {a b} hab z hza hzb => hab (h.eq_of_mem_insertPoint hza hzb)⟩,
      ?_, ?_⟩
    · rw [hring]
      simp [ringPath]
    · intro z hz w hw
      rintro rfl
      obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.1 hz
      rw [hring, mem_map_ringPath] at hw
      rcases mem_insertPoint.1 hzx with ⟨h1, rfl⟩ | ⟨hxj, a, ha, rfl⟩
      · unfold shiftCut at hw
        split_ifs at hw <;> omega
      · simp only at hw
        have := hcut x hx hxj
        match a with
        | 0 | 6 => omega
        | 1 | 2 | 3 | 4 | 5 =>
          simp only [passPlace, midPlace, Nat.reduceEqDiff, if_false, if_true] at hw
          split_ifs at hw <;> omega
  · rw [h.mem_cutPoints_insert, List.mem_append, hring, mem_map_ringPath, List.mem_flatMap]
    constructor
    · rintro (⟨x, hx, hzx⟩ | hz)
      · rcases mem_insertPoint.1 hzx with ⟨h1, rfl⟩ | ⟨hxj, a, ha, rfl⟩
        · unfold shiftCut
          split_ifs with hlt
          · exact Or.inl ⟨hlt.le, hx⟩
          · refine Or.inr (Or.inr ⟨by simp only; omega, ?_⟩)
            simpa using hx
        · have hb := hcut x hx hxj
          match a with
          | 0 => exact Or.inl ⟨le_rfl, hcut' _ hb⟩
          | 6 => exact Or.inr (Or.inr ⟨by simp, by simpa [passPlace] using hcut' _ hb⟩)
          | 1 | 2 | 3 | 4 | 5 =>
            refine Or.inr (Or.inl ⟨by simp, by simp, ?_⟩)
            simp only [passPlace, midPlace, Nat.reduceEqDiff, if_false, if_true]
            split_ifs <;> omega
      · have := h.lt_leaves
        exact Or.inr (Or.inl (by omega))
    · obtain ⟨r, q⟩ := z
      simp only
      rintro (⟨hr, hx⟩ | ⟨hr, hr', hq⟩ | ⟨hr, hx⟩)
      · refine Or.inl ⟨(r, q), hx, mem_insertPoint.2 ?_⟩
        rcases hr.lt_or_eq with hlt | rfl
        · exact Or.inl ⟨by simp only; omega, by simp [shiftCut, hlt]⟩
        · exact Or.inr ⟨rfl, 0, by omega, rfl⟩
      · by_cases hsp : (q = p + 2 ∨ (r = j + 3 ∧ q = p) ∨ (r ≠ j + 3 ∧ q = p + 1))
        · exact Or.inr (by omega)
        · refine Or.inl ⟨(j, if q < p then q else if q ≤ p + 1 then p else q - 2),
            hcut' _ (by have := h.lt_leaves; split_ifs <;> omega),
            mem_insertPoint.2 (Or.inr ⟨rfl, r - j, by omega, ?_⟩)⟩
          obtain ⟨a, rfl⟩ : ∃ a, r = j + a := ⟨r - j, by omega⟩
          rw [Nat.add_sub_cancel_left, Prod.mk.injEq]
          refine ⟨rfl, ?_⟩
          match a with
          | 0 => omega
          | 1 | 2 | 3 | 4 | 5 =>
            simp only [passPlace, midPlace, Nat.reduceEqDiff, if_false, if_true]
            split_ifs <;> omega
          | n + 6 => omega
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 6 := ⟨r - 6, by omega⟩
        rw [Nat.add_sub_cancel] at hx
        refine Or.inl ⟨(r', q), hx, mem_insertPoint.2 ?_⟩
        rcases (show j ≤ r' by omega).lt_or_eq with hlt | rfl
        · exact Or.inl ⟨by simp only; omega, by simp [shiftCut, show ¬ r' < j by omega]⟩
        · exact Or.inr ⟨rfl, 6, by omega, rfl⟩

/-- A point of the new cuts has the cut of its entrance. -/
theorem cutPoint_entrance_insert {z : ℕ × ℕ}
    (hz : z ∈ Level.cutPoints (D.insertDirs j p) (D.insertLevels j t p h.lt_leaves).length) :
    Level.cutPoint (Level.entrance (D.insertDirs j p) z) = z := by
  have h1 : 1 ≤ z.1 := by
    rcases h.mem_cutPoints_insert.1 hz with ⟨-, hx⟩ | hx | hx
    · exact D.one_le_of_mem_cutPoints hx
    · omega
    · omega
  unfold Level.entrance Level.cutPoint
  split_ifs <;> simp_all

/-- The new walks are closed chains. -/
theorem exists_isChain_insertWalk (c : Fin (k + 1)) :
    ∃ (x : ℕ × ℕ) (l : List (ℕ × ℕ)), D.insertWalk j p c = x :: l ∧
      List.IsChain (Steps ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row)
        (D.insertDirs j p)) (x :: l ++ [x]) := by
  refine Fin.lastCases ?_ (fun c => ?_) c
  · exact ⟨_, _, by simp only [insertWalk, Fin.snoc_last, ringPath, List.map_cons],
      h.isChain_ring⟩
  obtain ⟨x, l, hw, hchain⟩ := D.exists_isChain_walk c
  obtain ⟨y, m, hy⟩ := List.exists_cons_of_ne_nil (insertPoint_ne_nil (D := D) (j := j) (p := p) x)
  refine ⟨y, m ++ l.flatMap (D.insertPoint j p), ?_, ?_⟩
  · simp [insertWalk, hw, hy]
  have hall : List.IsChain (Steps ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row)
      (D.insertDirs j p)) ((x :: l ++ [x]).flatMap (D.insertPoint j p)) := by
    refine isChain_flatMap insertPoint_ne_nil
      (fun a b hab u hu v hv => h.steps_outer hab.1 hab.2.1 hab.2.2 hu hv) _ ?_ hchain
    intro a ha
    have hmem : a ∈ Level.cutPoints D.dirs D.levels.length := by
      refine D.mem_cutPoints_of_mem_walk (c := c) ?_
      rw [hw]
      simpa [or_comm] using ha
    unfold insertPoint
    split_ifs with haj hup
    · have hb : a.2 < t.length := by
        have := (D.mem_cutPoints_iff.1 hmem).2
        rwa [haj, ← D.length_dirs h.lt_length, h.length_dirs_cut] at this
      unfold ringColumn
      rw [List.isChain_reverse, List.isChain_map, List.isChain_iff_getElem]
      intro i hi
      rw [List.length_range] at hi
      simp only [List.getElem_range]
      have := h.steps_column (a := i) (by omega) hb
      rwa [if_pos (by rw [← haj]; exact hup)] at this
    · have hb : a.2 < t.length := by
        have := (D.mem_cutPoints_iff.1 hmem).2
        rwa [haj, ← D.length_dirs h.lt_length, h.length_dirs_cut] at this
      unfold ringColumn
      rw [List.isChain_map, List.isChain_iff_getElem]
      intro i hi
      rw [List.length_range] at hi
      simp only [List.getElem_range]
      have := h.steps_column (a := i) (by omega) hb
      rwa [if_neg (by rw [← haj]; exact hup)] at this
    · exact List.IsChain.singleton _
  refine hall.prefix ⟨m, ?_⟩
  simp [hy, List.flatMap_append]

/-- The first replacement of a point: its place in the new diagram, the upper copy of the cut
`j` taken. -/
theorem headD_insertPoint {x : ℕ × ℕ} (hx : D.isUp x = false) (y : ℕ × ℕ) :
    (D.insertPoint j p x).headD y = if x.1 ≤ j then x else (x.1 + 6, x.2) := by
  obtain ⟨r, b⟩ := x
  by_cases hr : r = j
  · subst hr
    simp [insertPoint, ringColumn, hx, passPlace, List.range_succ_eq_map]
  · simp only [insertPoint, hr, if_false, List.headD_cons, shiftCut]
    split_ifs <;> first | rfl | omega

/-- The new directions at the places of the old points, and a new point in place of one directed
upwards is directed upwards. -/
theorem down_of_mem_insertPoint {x z : ℕ × ℕ}
    (hx : x ∈ Level.cutPoints D.dirs D.levels.length) (hz : z ∈ D.insertPoint j p x)
    (hd : ((D.insertDirs j p).getD z.1 []).getD z.2 false = false) :
    D.isUp x = false ∧ (if x.1 ≤ j then x.1 else x.1 + 6) ≤ z.1 ∧
      (z.1 = (if x.1 ≤ j then x.1 else x.1 + 6) → z.2 = x.2) := by
  obtain ⟨r, b⟩ := x
  rw [mem_insertPoint] at hz
  rcases hz with ⟨hr, rfl⟩ | ⟨rfl, a, ha, rfl⟩
  · rw [h.getD_insertDirs] at hd
    rcases Nat.lt_or_gt_of_ne hr with hlt | hgt
    · have e : shiftCut j (r, b) = (r, b) := if_pos hlt
      simp only [e, hlt.le, if_true] at hd ⊢
      exact ⟨hd, le_rfl, fun _ => trivial⟩
    · have e : shiftCut j (r, b) = (r + 6, b) := if_neg (show ¬ r < j by omega)
      simp only [e, show ¬ r ≤ j by omega, show ¬ r + 6 ≤ j by omega,
        show ¬ r + 6 ≤ j + 5 by omega, if_false, Nat.add_sub_cancel] at hd ⊢
      exact ⟨hd, le_rfl, fun _ => trivial⟩
  · simp only [le_refl, if_true]
    refine ⟨?_, Nat.le_add_right _ _, fun e => ?_⟩
    · rw [h.getD_insertDirs] at hd
      have hb : b < t.length := by
        have := (D.mem_cutPoints_iff.1 hx).2
        rwa [← D.length_dirs h.lt_length, h.length_dirs_cut] at this
      by_cases hbp : b = p
      · exact hbp ▸ h.down
      show (D.dirs.getD r []).getD b false = false
      have key : ∀ q, q = (if b < p then b else b + 2) →
          (Level.Shape.ringDirs (D.dirs.getD r []) p).getD q false =
            (D.dirs.getD r []).getD b false := by
        intro q hq
        have hl : (D.dirs.getD r []).length = t.length := h.length_dirs_cut
        have hp := h.lt_leaves
        subst hq
        have hlp : p < (D.dirs.getD r []).length := by omega
        rw [getD_ringDirs hlp]
        split_ifs <;> first | rfl | omega | (congr 1; omega)
      match a, ha with
      | 0, _ => simpa [passPlace] using hd
      | 6, _ => simpa [passPlace] using hd
      | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
        simp only [show ¬ r + 1 ≤ r by omega, show r + 1 ≤ r + 5 by omega, show ¬ r + 2 ≤ r by omega,
          show r + 2 ≤ r + 5 by omega, show ¬ r + 3 ≤ r by omega, show r + 3 ≤ r + 5 by omega,
          show ¬ r + 4 ≤ r by omega, show r + 4 ≤ r + 5 by omega, show ¬ r + 5 ≤ r by omega,
          le_refl, if_false, if_true] at hd
        rw [key _ ?_] at hd
        · exact hd
        · simp only [passPlace, midPlace, Nat.reduceEqDiff, if_false, if_true]
          split_ifs <;> omega
    · obtain rfl : a = 0 := by omega
      simp [passPlace]

/-- The new walks begin at their first downward points. -/
theorem startsFirst_insertWalk (c : Fin (k + 1)) :
    Level.StartsFirst (D.insertDirs j p) (D.insertWalk j p c) := by
  have hlt := h.lt_length
  refine Fin.lastCases ?_ (fun c => ?_) c
  · intro y hy hd
    have hl := h.length_dirs_cut
    have hp := h.lt_leaves
    simp only [insertWalk, Fin.snoc_last, ringPath, List.map_cons, List.map_nil, List.headD_cons,
      List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    have hlp : p < (D.dirs.getD j []).length := by omega
    refine ⟨?_, ?_⟩
    · rw [h.getD_insertDirs, if_neg (by omega), if_pos (by omega), getD_ringDirs hlp]
      split_ifs <;> first | rfl | omega
    · rw [h.getD_insertDirs] at hd
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;>
        first
        | omega
        | exact Or.inr ⟨trivial, le_rfl⟩
        | (simp only [Nat.add_zero, show ¬ j + 1 ≤ j by omega, show j + 1 ≤ j + 5 by omega,
            if_false, if_true] at hd
           rw [getD_ringDirs hlp, if_neg (by omega), if_neg (by omega), if_pos rfl] at hd
           exact absurd hd (by decide))
  · simp only [insertWalk, Fin.snoc_castSucc]
    intro z hz hd
    obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.1 hz
    obtain ⟨hyd, hle, heq⟩ := h.down_of_mem_insertPoint (D.mem_cutPoints_of_mem_walk hy) hzy hd
    obtain ⟨x, l, hw⟩ := List.exists_cons_of_ne_nil (D.walk_ne_nil c)
    obtain ⟨hxd, hxy⟩ := D.walk_start c y hy hyd
    change (D.dirs.getD _ []).getD _ false = false at hxd
    rw [hw, List.headD_cons] at hxd hxy
    have hhead : ((D.walk c).flatMap (D.insertPoint j p)).headD z =
        if x.1 ≤ j then x else (x.1 + 6, x.2) := by
      obtain ⟨u, m, hu⟩ := List.exists_cons_of_ne_nil (insertPoint_ne_nil (D := D) (j := j) (p := p) x)
      rw [← h.headD_insertPoint (x := x) hxd z, hw, List.flatMap_cons, hu]
      rfl
    rw [hhead]
    refine ⟨?_, ?_⟩
    · rw [h.getD_insertDirs]
      by_cases hx : x.1 ≤ j
      · simpa [hx] using hxd
      · simp [hx, show ¬ x.1 + 6 ≤ j by omega, show ¬ x.1 + 6 ≤ j + 5 by omega]
        simpa [isUp, List.getD_eq_getElem?_getD] using hxd
    · split_ifs at hle heq ⊢ <;> omega

/-- **A ring put in gives a diagram.**  The levels, directions and walks with a ring put in are
those of a decomposed parenthesised diagram with one component more. -/
theorem exists_insertion :
    ∃ D' : ParenthesizedDiagram (k + 1), D'.levels = D.insertLevels j t p h.lt_leaves ∧
      D'.dirs = D.insertDirs j p ∧ D'.walk = D.insertWalk j p := by
  have hperm := h.perm_flatten_insertWalk
  refine exists_of_shapes _ _ _ h.brackets h.isOrientation h.getD_insertDirs_last ?_ hperm ?_
    h.startsFirst_insertWalk
  · intro c
    obtain ⟨x, l, hw, hchain⟩ := h.exists_isChain_insertWalk c
    have hnd : (D.insertWalk j p c).Nodup :=
      (List.nodup_flatten.1 (hperm.nodup_iff.2 (by
        refine List.nodup_flatMap.mpr ⟨fun _ _ => List.nodup_range.map fun a b e =>
          (Prod.mk.inj e).2, List.nodup_range.imp ?_⟩
        intro a b hab z hza hzb
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hza
        obtain ⟨v, -, e⟩ := List.mem_map.mp hzb
        exact hab (Prod.mk.inj e).1.symm))).1 _ ((List.mem_ofFn' _ _).2 ⟨c, rfl⟩)
    have hmem : ∀ z ∈ x :: l, z ∈ Level.cutPoints (D.insertDirs j p)
        (D.insertLevels j t p h.lt_leaves).length := fun z hz =>
      hperm.mem_iff.1 (List.mem_flatten.2 ⟨_, (List.mem_ofFn' _ _).2 ⟨c, rfl⟩, hw ▸ hz⟩)
    have hback : ((x :: l).map (Level.entrance (D.insertDirs j p))).map Level.cutPoint = x :: l := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (x :: l)]
      exact List.map_congr_left fun z hz => h.cutPoint_entrance_insert (hmem z hz)
    have hend : Diagram.Sliced.IsEnd ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row)
        (Level.entrance (D.insertDirs j p) x) := by
      have hx := hmem x List.mem_cons_self
      obtain ⟨r, hr, q, hq, rfl⟩ : ∃ r < (D.insertLevels j t p h.lt_leaves).length,
          ∃ q < ((D.insertDirs j p).getD r []).length, x = (r, q) := by
        simpa [Level.cutPoints, eq_comm] using hx
      have hori : ∀ i (hi : i < (D.insertLevels j t p h.lt_leaves).length),
          Diagram.Sliced.orientedRow (D.insertLevels j t p h.lt_leaves)[i].row
            ((D.insertDirs j p).getD i []) ((D.insertDirs j p).getD (i + 1) []) = true := by
        intro i hi
        have := Kontsevich.orientedRow_of_isOrientation h.isOrientation (j := i) (by simpa using hi)
        rwa [List.getElem_map] at this
      unfold Level.entrance Diagram.Sliced.IsEnd Diagram.Sliced.layer
      split_ifs with hup
      · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := by
          refine ⟨r - 1, ?_⟩
          have := congrArg Prod.fst (h.cutPoint_entrance_insert hx)
          simp only [Level.entrance, hup, if_true, Level.cutPoint, Bool.false_eq_true,
            if_false] at this
          omega
        obtain ⟨-, hb, -⟩ := Level.Shape.dirs_of_orientedRow (hori r (by omega))
        simp [List.getD_eq_getElem?_getD, show r < (D.insertLevels j t p h.lt_leaves).length by omega,
          Level.Shape.simpleEnds_row.2] at hb hq ⊢
        omega
      · obtain ⟨ht, -⟩ := Level.Shape.dirs_of_orientedRow (hori r hr)
        simp [List.getD_eq_getElem?_getD, hr, Level.Shape.simpleEnds_row.1] at ht hq ⊢
        omega
    refine ⟨Level.entrance (D.insertDirs j p) x, ?_, ?_⟩
    · unfold Diagram.Sliced.along Level.entrance
      have h1 : 1 ≤ x.1 ∨ ((D.insertDirs j p).getD x.1 []).getD x.2 false = false := by
        have := congrArg Prod.fst (h.cutPoint_entrance_insert (hmem x List.mem_cons_self))
        simp only [Level.entrance, Level.cutPoint] at this
        by_cases hup : ((D.insertDirs j p).getD x.1 []).getD x.2 false = true
        · simp only [hup, if_true, Bool.false_eq_true, if_false] at this
          omega
        · exact Or.inr (by simpa using hup)
      split_ifs <;> simp_all
    · rw [Diagram.Sliced.orbit_eq_of_isClosedChain h.isSliced hend
        (l := l.map (Level.entrance (D.insertDirs j p))), hw]
      · exact hback
      · have := List.isChain_map_of_isChain (S := fun a b => Diagram.Sliced.next
            ((D.insertLevels j t p h.lt_leaves).map Level.Shape.row) a = b)
          (Level.entrance (D.insertDirs j p))
          (fun a b hab => hab) hchain
        simpa using this
      · have hn : ((x :: l).map (Level.entrance (D.insertDirs j p))).Nodup :=
          List.Nodup.of_map Level.cutPoint (hback.symm ▸ hw ▸ hnd)
        exact hn
  · intro c
    obtain ⟨x, l, hw, -⟩ := h.exists_isChain_insertWalk c
    simp [hw]

end IsRingSite

end Kontsevich.ParenthesizedDiagram
