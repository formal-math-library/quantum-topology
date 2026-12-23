/-
The edges of a parenthesised diagram between its extrema.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DrawsMarks
import Canon.Lemmas.Kontsevich.Combinatorial.LevelPrefix
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.Diagram.SlicedEnds

/-!
# The edges of a diagram

Between its maxima and minima the strands of a decomposed parenthesised diagram with `n` maxima
form `2 n` edges, the strands of a plat.  Every point of a cut lies on one edge, named by its
place on top; it is directed upwards exactly when that place is even.  The successor of a point
along its component lies on the same edge, one cut higher or lower, or, at an extremum, on the
partner edge.

* `Kontsevich.ParenthesizedDiagram.maxima`, `platPerm`, `edge`.
* `Kontsevich.ParenthesizedDiagram.isUp_eq_isUp_edge`, `platPerm_mod_two`.
* `Kontsevich.ParenthesizedDiagram.Follows`, `follows_next`: following a strand on the edges.
-/

open StrandChord (Plat.isUp Plat.partner)
open Diagram (Elementary simpleEnds simpleThrough)

namespace Kontsevich

namespace Level.Shape

/-- Chained levels draw a sliced diagram. -/
theorem Chained.isSliced {ls : List Level.Shape} {w : NonAssocWord Unit} (hc : Chained ls w) :
    Diagram.IsSliced (ls.map Level.Shape.row) 0 w.length := by
  induction ls generalizing w with
  | nil =>
    obtain rfl : w = 1 := hc
    exact NonAssocWord.length_one.symm
  | cons l ls ih =>
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨h1, h2⟩ := simpleEnds_row
    exact ⟨h1, h2 ▸ ih hc⟩

/-- Levels whose brackets fit form a chain. -/
theorem chained_of_brackets {ls : List Level.Shape} {w : NonAssocWord Unit}
    (hb : ls.map Level.Shape.above ++ [1] = w :: ls.map Level.Shape.below) :
    Chained ls w := by
  induction ls generalizing w with
  | nil => simpa [Chained, eq_comm] using hb
  | cons l ls ih =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hb
    exact ⟨hb.1, ih hb.2⟩

end Level.Shape

namespace ParenthesizedDiagram

attribute [-simp] List.getD_eq_getElem?_getD

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The levels of a diagram form a closed chain. -/
theorem chained : Level.Shape.Chained D.levels 1 :=
  Level.Shape.chained_of_brackets D.brackets

/-- The number of maxima of a diagram. -/
def maxima : ℕ := Level.Shape.numCaps D.levels

/-- The number of pairs of edges that have ended above the cut `j`. -/
def dead (j : ℕ) : ℕ := Level.Shape.deadAt D.levels 0 j

/-- The permutation that carries the places of the edges at the cut `j` to their places on
top. -/
noncomputable def toTop (j : ℕ) : Equiv.Perm (Fin (2 * D.maxima)) :=
  Level.Shape.prefixPerm (2 * D.maxima) D.levels D.dirs 0 j

/-- The permutation of the plat of a diagram: from the bottom places of the edges to their top
places. -/
noncomputable def platPerm : Equiv.Perm (Fin (2 * D.maxima)) :=
  D.toTop D.levels.length

/-- The directions at a level fit its row. -/
theorem oriented {j : ℕ} (hj : j < D.levels.length) :
    Diagram.Sliced.orientedRow D.levels[j].row (D.dirs.getD j []) (D.dirs.getD (j + 1) []) =
      true := by
  have h := Kontsevich.orientedRow_of_isOrientation D.isOrientation (j := j) (by simpa using hj)
  simpa using h

/-- The directions along a cut are as many as its points. -/
theorem length_dirs {j : ℕ} (hj : j < D.levels.length) :
    (D.dirs.getD j []).length = Level.Shape.cutWidth D.levels j := by
  rw [Level.Shape.cutWidth_eq hj]
  exact (Level.Shape.dirs_of_orientedRow (D.oriented hj)).1

/-- The points of the cuts. -/
theorem mem_cutPoints_iff {x : ℕ × ℕ} :
    x ∈ Level.cutPoints D.dirs D.levels.length ↔
      x.1 < D.levels.length ∧ x.2 < Level.Shape.cutWidth D.levels x.1 := by
  obtain ⟨j, p⟩ := x
  simp only [Level.cutPoints, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', p', hp', rfl, rfl⟩
    exact ⟨hj', D.length_dirs hj' ▸ hp'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨j, h1, p, (D.length_dirs h1).symm ▸ h2, rfl, rfl⟩

/-- The edge of a point of a cut fits. -/
theorem edge_lt (s : D.Strand) : 2 * D.dead s.1.1 + s.1.2 < 2 * D.maxima := by
  obtain ⟨h1, h2⟩ := D.mem_cutPoints_iff.1 s.2
  have := D.chained.fits (j := s.1.1) h1.le
  unfold dead maxima
  omega

/-- The place at its cut of the edge through a point. -/
def edgePlace (s : D.Strand) : Fin (2 * D.maxima) := ⟨2 * D.dead s.1.1 + s.1.2, D.edge_lt s⟩

/-- The edge through a point of a cut, named by its place on top. -/
noncomputable def edge (s : D.Strand) : Fin (2 * D.maxima) := D.toTop s.1.1 (D.edgePlace s)

/-- Points of one cut lie on different edges. -/
theorem edge_injective_level {s s' : D.Strand} (h : s.1.1 = s'.1.1) (he : D.edge s = D.edge s') :
    s = s' := by
  unfold edge at he
  rw [← h] at he
  have := congrArg Fin.val ((D.toTop s.1.1).injective he)
  simp only [edgePlace, h] at this
  exact Subtype.ext (Prod.ext h (by omega))

/-- The edges that are alive at a cut have their directions given by their places on top, the
ended edges by their places at the cut, and the unborn ones have not moved. -/
theorem toTop_spec {j : ℕ} (hj : j ≤ D.levels.length) (x : Fin (2 * D.maxima)) :
    (x.val < 2 * D.dead j → Plat.isUp (D.toTop j x) = Plat.isUp x) ∧
      (∀ p < Level.Shape.cutWidth D.levels j, x.val = 2 * D.dead j + p →
        Plat.isUp (D.toTop j x) = D.isUp (j, p)) ∧
      (2 * D.dead j + Level.Shape.cutWidth D.levels j ≤ x.val → D.toTop j x = x) := by
  induction j generalizing x with
  | zero =>
    unfold toTop dead
    rw [Level.Shape.prefixPerm_zero, Level.Shape.deadAt_zero, D.chained.cutWidth_zero,
      NonAssocWord.length_one]
    exact ⟨fun _ => rfl, fun p hp => absurd hp (Nat.not_lt_zero p), fun _ => rfl⟩
  | succ j ih =>
    have hj' : j < D.levels.length := by omega
    obtain ⟨-, -, hthru, hcap, hcup⟩ := Level.Shape.dirs_of_orientedRow (D.oriented hj')
    have hw := Level.Shape.cutWidth_eq hj'
    have hb : D.levels[j].below.length = Level.Shape.cutWidth D.levels (j + 1) := D.chained.below_eq hj'
    have hd : D.dead (j + 1) = D.levels[j].deadBelow (D.dead j) :=
      Level.Shape.deadAt_succ D.levels 0 j hj'
    have hf := D.chained.fits (j := j) hj'.le
    have hf' := D.chained.fits (j := j + 1) hj
    have hmono : D.dead j ≤ D.dead (j + 1) :=
      Level.Shape.deadAt_mono D.levels 0 (Nat.le_succ j) hj
    change 2 * D.dead j + _ ≤ 2 * D.maxima at hf
    change 2 * D.dead (j + 1) + _ ≤ 2 * D.maxima at hf'
    have hstep : D.toTop (j + 1) x = D.toTop j
        (D.levels[j].stepPerm _ (D.dirs.getD j []) (D.dirs.getD (j + 1) []) (D.dead j) x) :=
      congrArg (fun π : Equiv.Perm _ => π x)
        (Level.Shape.prefixPerm_succ _ D.levels D.dirs 0 j hj')
    have hev : ∀ y : Fin (2 * D.maxima), y.val = 2 * D.dead j + Level.Shape.cutWidth D.levels j →
        Plat.isUp (D.toTop j y) = true := by
      intro y hy
      rw [(ih hj'.le y).2.2 hy.ge]
      have := (D.chained.count 0 hj'.le).1
      simp only [StrandChord.Plat.isUp, decide_eq_true_eq]
      omega
    have hod : ∀ y : Fin (2 * D.maxima), y.val = 2 * D.dead j + Level.Shape.cutWidth D.levels j + 1 →
        Plat.isUp (D.toTop j y) = false := by
      intro y hy
      rw [(ih hj'.le y).2.2 (by omega)]
      have := (D.chained.count 0 hj'.le).1
      simp only [StrandChord.Plat.isUp, decide_eq_false_iff_not]
      omega
    refine ⟨fun hx => ?_, fun p hpw hx => ?_, fun hx => ?_⟩
    · rw [hstep]
      rcases Nat.lt_or_ge x.val (2 * D.dead j) with hlt | hge
      · rw [Level.Shape.stepPerm_fix _ _ (Or.inl hlt)]
        exact (ih hj'.le x).1 hlt
      · -- the pair that has just ended
        generalize hl : D.levels[j] = l at hthru hcap hcup hw hb hd ⊢
        cases l with
        | @cup t i hp =>
          obtain ⟨e1, e2⟩ := Level.Shape.width_cup t i hp
          have hi : i < t.length := hp
          have hfl := hcup t i _ rfl
          have e := Level.Shape.stepPerm_cup (N := 2 * D.maxima) t hi (D.dirs.getD j [])
            (D.dirs.getD (j + 1) []) (d := D.dead j) (by omega) (x := x)
          simp only [Level.Shape.deadBelow] at hd
          set y := (Level.Shape.cup t i).stepPerm _ (D.dirs.getD j []) (D.dirs.getD (j + 1) [])
            (D.dead j) x
          rcases (show x.val = 2 * D.dead j ∨ x.val = 2 * D.dead j + 1 by omega) with h0 | h1
          · have hxu : Plat.isUp x = true := by
              simp only [StrandChord.Plat.isUp, decide_eq_true_eq]; omega
            rw [hxu]
            have hy := e.1 h0
            by_cases hu : (D.dirs.getD j []).getD i false = true
            · rw [if_pos hu] at hy
              rw [(ih hj'.le y).2.1 i (by omega) hy]
              exact hu
            · rw [if_neg hu] at hy
              rw [(ih hj'.le y).2.1 (i + 1) (by omega) (by omega)]
              show (D.dirs.getD j []).getD (i + 1) false = true
              simpa [hfl] using hu
          · have hxu : Plat.isUp x = false := by
              simp only [StrandChord.Plat.isUp, decide_eq_false_iff_not]; omega
            rw [hxu]
            have hy := e.2 h1
            by_cases hu : (D.dirs.getD j []).getD i false = true
            · rw [if_pos hu] at hy
              rw [(ih hj'.le y).2.1 (i + 1) (by omega) (by omega)]
              show (D.dirs.getD j []).getD (i + 1) false = false
              simp [hfl, hu]
            · rw [if_neg hu] at hy
              rw [(ih hj'.le y).2.1 i (by omega) hy]
              simpa [isUp] using hu
        | crossing => simp only [Level.Shape.deadBelow] at hd; omega
        | cap => simp only [Level.Shape.deadBelow] at hd; omega
        | move => simp only [Level.Shape.deadBelow] at hd; omega
    · rw [hstep]
      rw [hd] at hx hf'
      by_cases hend : D.levels[j].IsCapEnd p
      · -- a newborn edge
        generalize hl : D.levels[j] = l at hthru hcap hcup hw hb hd hx hend hf' ⊢
        cases l with
        | @cap t i hp =>
          obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hp
          have hi : i < t.length := hp
          have hfl := hcap t i _ rfl
          simp only [Level.Shape.deadBelow] at hx hf'
          have e := Level.Shape.stepPerm_cap (N := 2 * D.maxima) t hi (D.dirs.getD j [])
            (D.dirs.getD (j + 1) []) (d := D.dead j) (by omega) (x := x)
          have hM : 2 * D.dead j + (t.length - 1) = 2 * D.dead j + Level.Shape.cutWidth D.levels j := by
            omega
          rw [hM] at e
          set y := (Level.Shape.cap t i).stepPerm _ (D.dirs.getD j []) (D.dirs.getD (j + 1) [])
            (D.dead j) x
          show Plat.isUp (D.toTop j y) = (D.dirs.getD (j + 1) []).getD p false
          simp only [Level.Shape.IsCapEnd] at hend
          rcases hend with rfl | rfl
          · have hy := e.1 hx
            by_cases hu : (D.dirs.getD (j + 1) []).getD p false = true
            · rw [if_pos hu] at hy
              rw [hev y hy, hu]
            · rw [if_neg hu] at hy
              rw [hod y hy]
              exact (Bool.eq_false_iff.2 hu).symm
          · have hy := e.2 (by omega)
            rw [hfl]
            by_cases hu : (D.dirs.getD (j + 1) []).getD i false = true
            · rw [if_pos hu] at hy
              rw [hod y hy, hu]
              rfl
            · rw [if_neg hu] at hy
              rw [hev y hy, Bool.eq_false_iff.2 hu]
              rfl
        | crossing => exact hend.elim
        | cup => exact hend.elim
        | move => exact hend.elim
      · obtain ⟨q, hq, hq', rfl⟩ := Level.Shape.exists_thru_eq (hb ▸ hpw) hend
        have hy := Level.Shape.stepPerm_thru (D.dirs.getD j []) (D.dirs.getD (j + 1) [])
          (d := D.dead j) (by omega) (by omega) hq hq' hx
        rw [(ih hj'.le _).2.1 q (hw ▸ hq) hy]
        exact (hthru q hq hq').symm
    · rw [hstep, Level.Shape.stepPerm_fix _ _ (Or.inr (by rw [← hd, hb]; exact hx))]
      refine (ih hj'.le x).2.2 ?_
      generalize D.levels[j] = l at hw hb hd
      cases l with
      | @crossing pos t i hp =>
        obtain ⟨e1, e2⟩ := Level.Shape.width_crossing pos t i hp
        simp only [Level.Shape.deadBelow] at hd; omega
      | @cap t i hp =>
        obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hp
        simp only [Level.Shape.deadBelow] at hd; omega
      | @cup t i hp =>
        obtain ⟨e1, e2⟩ := Level.Shape.width_cup t i hp
        simp only [Level.Shape.deadBelow] at hd; omega
      | @move rev t i A B C hp =>
        obtain ⟨e1, e2⟩ := Level.Shape.width_move rev t i A B C hp
        simp only [Level.Shape.deadBelow] at hd; omega

/-- An edge is directed upwards exactly when its place on top is even. -/
theorem isUp_eq_isUp_edge (s : D.Strand) : D.isUp s.1 = Plat.isUp (D.edge s) := by
  obtain ⟨h1, h2⟩ := D.mem_cutPoints_iff.1 s.2
  exact ((D.toTop_spec h1.le (D.edgePlace s)).2.1 s.1.2 h2 rfl).symm

/-- All pairs have ended below the diagram. -/
theorem dead_length : D.dead D.levels.length = D.maxima := D.chained.deadAt_length

/-- The plat of a diagram keeps the parity of the places. -/
theorem platPerm_mod_two (x : Fin (2 * D.maxima)) : (D.platPerm x).val % 2 = x.val % 2 := by
  have h := (D.toTop_spec le_rfl x).1 (by rw [D.dead_length]; exact x.isLt)
  simp only [StrandChord.Plat.isUp, decide_eq_decide] at h
  rw [platPerm]
  omega

/-- An edge that has ended keeps its place. -/
theorem toTop_eq_of_dead {i j : ℕ} (hij : i ≤ j) (hj : j ≤ D.levels.length)
    {x : Fin (2 * D.maxima)} (hx : x.val < 2 * D.dead i) : D.toTop j x = D.toTop i x :=
  Level.Shape.prefixPerm_eq_of_dead _ D.dirs 0 hij hj hx

/-- How a point follows another along a component: on the same edge one cut lower on an edge
directed downwards, one cut higher on one directed upwards, or on the partner edge over a maximum
or under a minimum, the points of both edges then lying lower, respectively higher. -/
def Follows (s s' : D.Strand) : Prop :=
  (D.edge s' = D.edge s ∧ D.isUp s'.1 = D.isUp s.1 ∧
      if D.isUp s.1 then s.1.1 = s'.1.1 + 1 else s'.1.1 = s.1.1 + 1) ∨
    (D.isUp s.1 = true ∧ D.isUp s'.1 = false ∧ s'.1.1 = s.1.1 ∧
      D.edge s' = Plat.partner (D.edge s) ∧
      ∀ z : D.Strand, D.edge z = D.edge s ∨ D.edge z = D.edge s' → s.1.1 ≤ z.1.1) ∨
    (D.isUp s.1 = false ∧ D.isUp s'.1 = true ∧ s'.1.1 = s.1.1 ∧
      D.edge s' = D.platPerm (Plat.partner (D.platPerm.symm (D.edge s))) ∧
      ∀ z : D.Strand, D.edge z = D.edge s ∨ D.edge z = D.edge s' → z.1.1 ≤ s.1.1)

/-- The diagram is sliced. -/
theorem isSliced : Diagram.IsSliced D.rows 0 0 := by
  have := D.chained.isSliced
  rwa [NonAssocWord.length_one] at this

/-- The points of a cut that are ends of pieces of the level below it. -/
theorem isEnd_top_iff {j p : ℕ} :
    Diagram.Sliced.IsEnd D.rows (j, true, p) ↔
      (j, p) ∈ Level.cutPoints D.dirs D.levels.length := by
  rw [D.mem_cutPoints_iff]
  unfold Diagram.Sliced.IsEnd Diagram.Sliced.layer rows
  dsimp only
  by_cases hj : j < D.levels.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      Level.Shape.cutWidth_eq hj]
    simp only [Option.map_some, Option.getD_some,
      Level.Shape.simpleEnds_row.1]
    exact ⟨fun h => ⟨hj, h⟩, fun h => h.2⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by omega)]
    simp [simpleEnds, hj]

/-- The points of a cut that are ends of pieces of the level above it. -/
theorem isEnd_bottom_iff {j q : ℕ} :
    Diagram.Sliced.IsEnd D.rows (j, false, q) ↔
      (j + 1, q) ∈ Level.cutPoints D.dirs D.levels.length := by
  rw [D.mem_cutPoints_iff]
  unfold Diagram.Sliced.IsEnd Diagram.Sliced.layer rows
  dsimp only
  by_cases hj : j < D.levels.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      ← D.chained.below_eq hj]
    simp only [Option.map_some, Option.getD_some,
      Level.Shape.simpleEnds_row.2]
    constructor
    · intro h
      refine ⟨?_, h⟩
      by_contra hn
      rw [D.chained.below_eq hj, Level.Shape.cutWidth_of_le (by omega)] at h
      exact absurd h (Nat.not_lt_zero q)
    · exact fun h => h.2
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by omega)]
    simp [simpleEnds]
    omega

/-- An entrance is an end of a piece exactly when it lies at a point of a cut. -/
theorem isEnd_iff {g : ℕ × Bool × ℕ} :
    Diagram.Sliced.IsEnd D.rows g ↔
      Level.cutPoint g ∈ Level.cutPoints D.dirs D.levels.length := by
  obtain ⟨j, b, p⟩ := g
  cases b
  · exact D.isEnd_bottom_iff
  · exact D.isEnd_top_iff

/-- The row of a level in the picture. -/
theorem next_eq {j : ℕ} (hj : j < D.levels.length) (x : Bool × ℕ) :
    Diagram.Sliced.next D.rows (j, x) =
      Diagram.Sliced.cross (j, simpleThrough D.levels[j].row x) := by
  unfold Diagram.Sliced.next Diagram.Sliced.exit
  rw [Diagram.Sliced.layer_eq_of_getElem? (s := D.levels[j].row)
    (by simp [rows, List.getElem?_eq_getElem hj])]

/-- The step of the permutations at a level. -/
theorem toTop_succ {j : ℕ} (hj : j < D.levels.length) (x : Fin (2 * D.maxima)) :
    D.toTop (j + 1) x = D.toTop j
      (D.levels[j].stepPerm _ (D.dirs.getD j []) (D.dirs.getD (j + 1) []) (D.dead j) x) :=
  congrArg (fun π : Equiv.Perm _ => π x) (Level.Shape.prefixPerm_succ _ D.levels D.dirs 0 j hj)

/-- A strand through a level keeps its edge. -/
theorem edge_thru {s s' : D.Strand} (hj : s.1.1 < D.levels.length)
    (hne : ¬ D.levels[s.1.1].IsCupEnd s.1.2) (h1 : s'.1.1 = s.1.1 + 1)
    (h2 : s'.1.2 = D.levels[s.1.1].thru s.1.2) : D.edge s' = D.edge s := by
  have hw := Level.Shape.cutWidth_eq hj
  obtain ⟨-, hs⟩ := D.mem_cutPoints_iff.1 s.2
  have hd : D.dead (s.1.1 + 1) = D.levels[s.1.1].deadBelow (D.dead s.1.1) :=
    Level.Shape.deadAt_succ D.levels 0 _ hj
  have hf := D.chained.fits (j := s.1.1) hj.le
  have hf' := D.chained.fits (j := s.1.1 + 1) hj
  rw [← D.chained.below_eq hj] at hf'
  change 2 * D.dead s.1.1 + _ ≤ 2 * D.maxima at hf
  change 2 * D.dead (s.1.1 + 1) + _ ≤ 2 * D.maxima at hf'
  rw [hd] at hf'
  have hx : (D.edgePlace s').val = 2 * D.levels[s.1.1].deadBelow (D.dead s.1.1) +
      D.levels[s.1.1].thru s.1.2 := by
    simp [edgePlace, h1, h2, hd]
  have hy := Level.Shape.stepPerm_thru (D.dirs.getD s.1.1 []) (D.dirs.getD (s.1.1 + 1) [])
    (by omega) hf' (hw ▸ hs) hne hx
  unfold edge
  rw [h1, D.toTop_succ hj]
  exact congrArg _ (Fin.ext hy)

/-- The edges that end at a minimum are the new pair of ended edges, the one directed upwards at
the even place, and they have no points lower down. -/
theorem edge_cupEnd {s : D.Strand} (hj : s.1.1 < D.levels.length)
    (hend : D.levels[s.1.1].IsCupEnd s.1.2) :
    (∃ x : Fin (2 * D.maxima), x.val = 2 * D.dead s.1.1 + (if D.isUp s.1 then 0 else 1) ∧
        D.edge s = D.platPerm x) ∧
      ∀ z : D.Strand, D.edge z = D.edge s → z.1.1 ≤ s.1.1 := by
  have hw := Level.Shape.cutWidth_eq hj
  obtain ⟨-, -, -, -, hcup⟩ := Level.Shape.dirs_of_orientedRow (D.oriented hj)
  have hd : D.dead (s.1.1 + 1) = D.levels[s.1.1].deadBelow (D.dead s.1.1) :=
    Level.Shape.deadAt_succ D.levels 0 _ hj
  have hf := D.chained.fits (j := s.1.1) hj.le
  change 2 * D.dead s.1.1 + _ ≤ 2 * D.maxima at hf
  have hstep := D.toTop_succ hj
  generalize hl : D.levels[s.1.1] = l at hend hw hcup hd hstep
  cases l with
  | @cup t i hp =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cup t i hp
    have hi : i < t.length := hp
    have hfl := hcup t i _ rfl
    simp only [Level.Shape.deadBelow] at hd
    obtain ⟨x, hx⟩ : ∃ x : Fin (2 * D.maxima),
        x.val = 2 * D.dead s.1.1 + (if D.isUp s.1 then 0 else 1) :=
      ⟨⟨_, by split_ifs <;> omega⟩, rfl⟩
    have hlt : x.val < 2 * D.dead (s.1.1 + 1) := by rw [hx, hd]; split_ifs <;> omega
    have e := Level.Shape.stepPerm_cup (N := 2 * D.maxima) t hi (D.dirs.getD s.1.1 [])
      (D.dirs.getD (s.1.1 + 1) []) (d := D.dead s.1.1) (by omega) (x := x)
    have he : D.edge s = D.toTop (s.1.1 + 1) x := by
      rw [hstep x]
      refine congrArg (D.toTop s.1.1) (Fin.ext ?_)
      show 2 * D.dead s.1.1 + s.1.2 = _
      simp only [Level.Shape.IsCupEnd] at hend
      rcases hend with hp' | hp'
      · by_cases hu : (D.dirs.getD s.1.1 []).getD i false = true
        · have : D.isUp s.1 = true := by simp [isUp, hp', hu]
          rw [this, if_pos rfl] at hx
          rw [e.1 (by omega), if_pos hu, hp']
        · have : D.isUp s.1 = false := by simp [isUp, hp']; simpa using hu
          rw [this, if_neg Bool.false_ne_true] at hx
          rw [e.2 hx, if_neg hu, hp']
      · by_cases hu : (D.dirs.getD s.1.1 []).getD i false = true
        · have : D.isUp s.1 = false := by simp [isUp, hp', hfl, hu]
          rw [this, if_neg Bool.false_ne_true] at hx
          rw [e.2 hx, if_pos hu, hp']
          omega
        · have : D.isUp s.1 = true := by simp [isUp, hp', hfl]; simpa using hu
          rw [this, if_pos rfl] at hx
          rw [e.1 (by omega), if_neg hu, hp']
          omega
    have hdead : ∀ j, s.1.1 + 1 ≤ j → j ≤ D.levels.length → D.toTop j x = D.edge s := by
      intro j h1 h2
      rw [he, D.toTop_eq_of_dead h1 h2 hlt]
    refine ⟨⟨x, hx, (hdead _ hj le_rfl).symm⟩, fun z hz => ?_⟩
    by_contra hlt'
    obtain ⟨hz1, -⟩ := D.mem_cutPoints_iff.1 z.2
    have h1 := hdead z.1.1 (by omega) hz1.le
    rw [← hz] at h1
    have h2 := congrArg Fin.val ((D.toTop z.1.1).injective h1)
    have hmono : D.dead (s.1.1 + 1) ≤ D.dead z.1.1 :=
      Level.Shape.deadAt_mono D.levels 0 (by omega) hz1.le
    simp only [edgePlace] at h2
    omega
  | crossing => exact hend.elim
  | cap => exact hend.elim
  | move => exact hend.elim

/-- The edges born at a maximum are the first unborn pair, the one directed upwards at the even
place. -/
theorem edge_capEnd {j : ℕ} {s : D.Strand} (hs : s.1.1 = j + 1) (hj : j < D.levels.length)
    (hend : D.levels[j].IsCapEnd s.1.2) :
    (D.edge s).val = 2 * D.dead j + Level.Shape.cutWidth D.levels j + if D.isUp s.1 then 0 else 1 := by
  have hw := Level.Shape.cutWidth_eq hj
  obtain ⟨-, -, -, hcap, -⟩ := Level.Shape.dirs_of_orientedRow (D.oriented hj)
  have hd : D.dead (j + 1) = D.levels[j].deadBelow (D.dead j) := Level.Shape.deadAt_succ D.levels 0 j hj
  have hf := D.chained.fits (j := j + 1) hj
  rw [← D.chained.below_eq hj] at hf
  change 2 * D.dead (j + 1) + _ ≤ 2 * D.maxima at hf
  have hstep := D.toTop_succ hj
  generalize hl : D.levels[j] = l at hend hw hcap hd hstep hf
  cases l with
  | @cap t i hp =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hp
    have hi : i < t.length := hp
    have hfl := hcap t i _ rfl
    simp only [Level.Shape.deadBelow] at hd
    have hx : (D.edgePlace s).val = 2 * D.dead j + s.1.2 := by simp [edgePlace, hs, hd]
    have e := Level.Shape.stepPerm_cap (N := 2 * D.maxima) t hi (D.dirs.getD j [])
      (D.dirs.getD (j + 1) []) (d := D.dead j) (by omega) (x := D.edgePlace s)
    have hus : D.isUp s.1 = (D.dirs.getD (j + 1) []).getD s.1.2 false := by
      simp [isUp, hs]
    unfold edge
    rw [hs, hstep]
    generalize hy : (Level.Shape.cap t i).stepPerm _ (D.dirs.getD j []) (D.dirs.getD (j + 1) [])
      (D.dead j) (D.edgePlace s) = y at e
    have hyv : y.val = 2 * D.dead j + Level.Shape.cutWidth D.levels j +
        if D.isUp s.1 then 0 else 1 := by
      simp only [Level.Shape.IsCapEnd] at hend
      rcases hend with hp' | hp'
      · rw [e.1 (by omega), hus, hp']
        split_ifs <;> omega
      · rw [e.2 (by omega), hus, hp', hfl]
        cases (D.dirs.getD (j + 1) []).getD i false <;>
          simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] <;>
          omega
    rw [(D.toTop_spec hj.le y).2.2 (by omega)]
    exact hyv
  | crossing => exact hend.elim
  | cup => exact hend.elim
  | move => exact hend.elim

/-- An edge that is unborn at the cut `j` has all its points lower down. -/
theorem lt_level_of_unborn {j : ℕ} (hj : j ≤ D.levels.length) (z : D.Strand)
    (h : 2 * D.dead j + Level.Shape.cutWidth D.levels j ≤ (D.edge z).val) : j < z.1.1 := by
  by_contra hle
  obtain ⟨hz1, hz2⟩ := D.mem_cutPoints_iff.1 z.2
  have hm : 2 * D.dead z.1.1 + Level.Shape.cutWidth D.levels z.1.1 ≤
      2 * D.dead j + Level.Shape.cutWidth D.levels j := D.chained.born_mono 0 (by omega) hj
  have hfix := (D.toTop_spec hz1.le (D.edge z)).2.2 (by omega)
  have he : D.toTop z.1.1 (D.edgePlace z) = D.toTop z.1.1 (D.edge z) := hfix.symm
  have hv := congrArg Fin.val ((D.toTop z.1.1).injective he)
  simp only [edgePlace] at hv
  omega

/-- **Following a strand on the edges.** -/
theorem follows_next {g : ℕ × Bool × ℕ} (hg : Diagram.Sliced.IsEnd D.rows g)
    (ha : Diagram.Sliced.along D.dirs g = true) :
    Diagram.Sliced.along D.dirs (Diagram.Sliced.next D.rows g) = true ∧
      ∀ s s' : D.Strand, s.1 = Level.cutPoint g →
        s'.1 = Level.cutPoint (Diagram.Sliced.next D.rows g) → D.Follows s s' := by
  have hnext := hg.next D.isSliced
  have hout := hg.exit.isOuter D.isSliced
  obtain ⟨j, b, p⟩ := g
  cases b
  · -- a strand that enters from below, upwards
    have hpt := D.mem_cutPoints_iff.1 (D.isEnd_bottom_iff.1 hg)
    have hj : j < D.levels.length := by simp only at hpt; omega
    obtain ⟨-, -, hthru, hcap, -⟩ := Level.Shape.dirs_of_orientedRow (D.oriented hj)
    have hpb : p < D.levels[j].below.length := D.chained.below_eq hj ▸ hpt.2
    have hup : (D.dirs.getD (j + 1) []).getD p false = true := by
      simpa [Diagram.Sliced.along] using ha
    by_cases hend : D.levels[j].IsCapEnd p
    · obtain ⟨p', hne, hsim, hend', hdir⟩ : ∃ p', p' ≠ p ∧
          simpleThrough D.levels[j].row (false, p) = (false, p') ∧ D.levels[j].IsCapEnd p' ∧
          (D.dirs.getD (j + 1) []).getD p' false = !(D.dirs.getD (j + 1) []).getD p false := by
        generalize hl : D.levels[j] = l at hend hcap ⊢
        cases l with
        | @cap t i hp =>
          obtain ⟨s1, s2⟩ := Level.Shape.simpleThrough_row_cap t i (hi := hp)
          have := hcap t i _ rfl
          simp only [Level.Shape.IsCapEnd] at hend ⊢
          rcases hend with rfl | rfl
          · exact ⟨p + 1, by omega, s1, Or.inr rfl, this⟩
          · exact ⟨i, by omega, s2, Or.inl rfl, by rw [this, Bool.not_not]⟩
        | crossing => exact hend.elim
        | cup => exact hend.elim
        | move => exact hend.elim
      rw [D.next_eq hj, hsim] at hnext ⊢
      simp only [Diagram.Sliced.cross, Bool.false_eq_true, if_false] at hnext ⊢
      refine ⟨by simp [Diagram.Sliced.along, hdir, hup],
        fun s s' hs hs' => Or.inr (Or.inl ?_)⟩
      have hu : D.isUp s.1 = true := by simp [hs, isUp, Level.cutPoint, hup]
      have hd : D.isUp s'.1 = false := by simp [hs', isUp, Level.cutPoint, hdir, hup]
      have e := D.edge_capEnd (s := s) (by simp [hs, Level.cutPoint]) hj
        (by simpa [hs, Level.cutPoint] using hend)
      have e' := D.edge_capEnd (s := s') (by simp [hs', Level.cutPoint]) hj
        (by simpa [hs', Level.cutPoint] using hend')
      rw [hu, if_pos rfl] at e
      rw [hd, if_neg Bool.false_ne_true] at e'
      have hjs : s.1.1 = j + 1 := by simp [hs, Level.cutPoint]
      refine ⟨hu, hd, by simp [hs, hs', Level.cutPoint], Fin.ext ?_,
        fun z hz => hjs ▸ D.lt_level_of_unborn hj.le z (by rcases hz with hz | hz <;> rw [hz] <;>
            omega)⟩
      have := (D.chained.count 0 hj.le).1
      rw [e']
      unfold StrandChord.Plat.partner
      rw [if_pos (by omega), StrandChord.Plat.val_odd, StrandChord.Plat.val_slot]
      omega
    · obtain ⟨q, hq, hq', hqp⟩ := Level.Shape.exists_thru_eq hpb hend
      have hback : simpleThrough D.levels[j].row (false, p) = (true, q) := by
        obtain ⟨h1, -, -⟩ := Level.Shape.simpleThrough_row hq hq'
        rw [← hqp, ← h1]
        exact Diagram.simpleThrough_simpleThrough_of_lt
          (by rw [(Level.Shape.simpleEnds_row).1]; exact hq)
      have hj0 : j ≠ 0 := by
        rintro rfl
        have h0 := D.chained.cutWidth_zero
        rw [Level.Shape.cutWidth_eq hj, NonAssocWord.length_one] at h0
        omega
      rw [D.next_eq hj, hback] at hnext ⊢
      simp only [Diagram.Sliced.cross, if_true] at hnext ⊢
      have hdir : (D.dirs.getD j []).getD q false = true := by
        rw [← hthru q hq hq', hqp, hup]
      refine ⟨by simp [Diagram.Sliced.along, show j - 1 + 1 = j by omega, hdir],
        fun s s' hs hs' => Or.inl ?_⟩
      have hs'1 : s'.1 = (j, q) := by
        rw [hs', Level.cutPoint, if_neg Bool.false_ne_true]
        simp only [Prod.mk.injEq, and_true]
        omega
      have hu : D.isUp s.1 = true := by simp [hs, isUp, Level.cutPoint, hup]
      have hu' : D.isUp s'.1 = true := by simp [hs'1, isUp, hdir]
      refine ⟨(D.edge_thru (s := s') (s' := s) (by simp [hs'1, hj]) (by simpa [hs'1] using hq')
        (by simp [hs, hs'1, Level.cutPoint]) (by simp [hs, hs'1, Level.cutPoint, hqp])).symm,
        by rw [hu, hu'], ?_⟩
      rw [hu, if_pos rfl, hs'1, hs]
      rfl
  · -- a strand that enters from above, downwards
    have hpt := D.mem_cutPoints_iff.1 (D.isEnd_top_iff.1 hg)
    obtain ⟨hj, hp2⟩ : j < D.levels.length ∧ p < Level.Shape.cutWidth D.levels j := hpt
    obtain ⟨-, -, hthru, -, hcup⟩ := Level.Shape.dirs_of_orientedRow (D.oriented hj)
    have hpw : p < D.levels[j].above.length := Level.Shape.cutWidth_eq hj ▸ hp2
    have hdn : (D.dirs.getD j []).getD p false = false := by
      simpa [Diagram.Sliced.along] using ha
    by_cases hend : D.levels[j].IsCupEnd p
    · obtain ⟨p', hne, hsim, hend', hdir⟩ : ∃ p', p' ≠ p ∧
          simpleThrough D.levels[j].row (true, p) = (true, p') ∧ D.levels[j].IsCupEnd p' ∧
          (D.dirs.getD j []).getD p' false = !(D.dirs.getD j []).getD p false := by
        generalize hl : D.levels[j] = l at hend hcup ⊢
        cases l with
        | @cup t i hp =>
          obtain ⟨s1, s2⟩ := Level.Shape.simpleThrough_row_cup t i (hi := hp)
          have := hcup t i _ rfl
          simp only [Level.Shape.IsCupEnd] at hend ⊢
          rcases hend with rfl | rfl
          · exact ⟨p + 1, by omega, s1, Or.inr rfl, this⟩
          · exact ⟨i, by omega, s2, Or.inl rfl, by rw [this, Bool.not_not]⟩
        | crossing => exact hend.elim
        | cap => exact hend.elim
        | move => exact hend.elim
      have hj0 : j ≠ 0 := by
        rintro rfl
        have h0 := D.chained.cutWidth_zero
        rw [Level.Shape.cutWidth_eq hj, NonAssocWord.length_one] at h0
        omega
      rw [D.next_eq hj, hsim] at hnext ⊢
      simp only [Diagram.Sliced.cross, if_true] at hnext ⊢
      refine ⟨by simp [Diagram.Sliced.along, show j - 1 + 1 = j by omega, hdir, hdn],
        fun s s' hs hs' => Or.inr (Or.inr ?_)⟩
      have hs'1 : s'.1 = (j, p') := by
        rw [hs', Level.cutPoint, if_neg Bool.false_ne_true]
        simp only [Prod.mk.injEq, and_true]
        omega
      have hs1 : s.1 = (j, p) := by simp [hs, Level.cutPoint]
      have hd : D.isUp s.1 = false := by simp [hs1, isUp, hdn]
      have hu : D.isUp s'.1 = true := by simp [hs'1, isUp, hdir, hdn]
      obtain ⟨⟨x, hx, hxe⟩, hlow⟩ := D.edge_cupEnd (s := s) (by simp [hs1, hj])
        (by simpa [hs1] using hend)
      obtain ⟨⟨x', hx', hxe'⟩, hlow'⟩ := D.edge_cupEnd (s := s') (by simp [hs'1, hj])
        (by simpa [hs'1] using hend')
      rw [hd, if_neg Bool.false_ne_true, hs1] at hx
      rw [hu, if_pos rfl, hs'1] at hx'
      simp only [Nat.add_zero] at hx hx'
      refine ⟨hd, hu, by simp [hs1, hs'1], ?_, fun z hz => ?_⟩
      · rw [hxe', hxe, Equiv.symm_apply_apply]
        refine congrArg _ (Fin.ext ?_)
        unfold StrandChord.Plat.partner
        rw [if_neg (by omega), StrandChord.Plat.val_even, StrandChord.Plat.val_slot]
        omega
      · rcases hz with hz | hz
        · exact hlow z hz
        · have := hlow' z hz
          simp only [hs'1] at this
          simp only [hs1]
          exact this
    · obtain ⟨hsim, hq, hqn⟩ := Level.Shape.simpleThrough_row hpw hend
      rw [D.next_eq hj, hsim] at hnext ⊢
      simp only [Diagram.Sliced.cross, Bool.false_eq_true, if_false] at hnext ⊢
      have hdir : (D.dirs.getD (j + 1) []).getD (D.levels[j].thru p) false = false := by
        rw [hthru p hpw hend, hdn]
      refine ⟨by simp [Diagram.Sliced.along, hdir], fun s s' hs hs' => Or.inl ?_⟩
      have hs1 : s.1 = (j, p) := by simp [hs, Level.cutPoint]
      have hs'1 : s'.1 = (j + 1, D.levels[j].thru p) := by simp [hs', Level.cutPoint]
      have hd : D.isUp s.1 = false := by simp [hs1, isUp, hdn]
      have hd' : D.isUp s'.1 = false := by simp [hs'1, isUp, hdir]
      refine ⟨D.edge_thru (s := s) (s' := s') (by simp [hs1, hj]) (by simpa [hs1] using hend)
        (by simp [hs1, hs'1]) (by simp [hs1, hs'1]), by rw [hd, hd'], ?_⟩
      rw [hd, if_neg Bool.false_ne_true, hs'1, hs1]

end ParenthesizedDiagram

end Kontsevich
