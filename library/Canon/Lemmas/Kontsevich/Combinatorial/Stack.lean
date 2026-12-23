/-
The product of two diagrams of links.
-/
import Canon.Lemmas.Diagram.SlicedStackOrbit
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramEdges
import Canon.Lemmas.FurtherNotions.SelfSign
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# The product of two diagrams of links

Two q-tangle diagrams are multiplied by putting the first above the second when their words on the
common line agree.  For links both words are empty, so every two decomposed parenthesised diagrams
have a product: the levels follow one another, the components of the first come first, and the
walks and self-writhes are those of the factors.

* `Kontsevich.ParenthesizedDiagram.exists_product`: the product.
-/

open Diagram (IsSliced)
open Diagram.Sliced (IsEnd shiftEnd along orbit)

namespace Kontsevich

namespace Level

attribute [-simp] List.getD_eq_getElem?_getD

/-- The directions of consecutive runs of levels. -/
theorem dirsOf_append (A B : List Level) :
    dirsOf (A ++ B) = A.map (fun l => signList l.top) ++ dirsOf B := by
  simp [dirsOf]

end Level

namespace ParenthesizedDiagram

attribute [-simp] List.getD_eq_getElem?_getD

variable {k k' : ℕ} (D : ParenthesizedDiagram k) (D' : ParenthesizedDiagram k')

/-- Nothing lies above the first level. -/
theorem getD_dirs_zero : D.dirs.getD 0 [] = [] := by
  have h := D.joins
  cases hs : D.slices with
  | nil => simp [dirs, hs, Level.dirsOf, List.getD_cons_zero]
  | cons l r =>
    rw [hs] at h
    have h' : l.top = 1 := (List.cons.inj h).1
    simp only [dirs, hs, Level.dirsOf, List.map_cons, h', List.cons_append, List.getD_cons_zero]
    rfl

/-- The rows are as many as the levels. -/
theorem length_rows : D.rows.length = D.slices.length := by
  simp [rows, levels, Level.shapes]

/-- The directions along the cuts of the upper factor. -/
theorem getD_dirsOf_append_left {j : ℕ} (hj : j ≤ D.slices.length) :
    (Level.dirsOf (D.slices ++ D'.slices)).getD j [] = D.dirs.getD j [] := by
  rw [Level.dirsOf_append]
  rcases hj.lt_or_eq with hj | rfl
  · simp [dirs, Level.dirsOf, List.getD_eq_getElem?_getD, List.getElem?_append_left, hj]
  · have := D'.getD_dirs_zero
    simp [dirs, Level.dirsOf, List.getD_eq_getElem?_getD] at this ⊢
    exact this

/-- The directions along the cuts of the lower factor. -/
theorem getD_dirsOf_append_right (j : ℕ) :
    (Level.dirsOf (D.slices ++ D'.slices)).getD (j + D.slices.length) [] = D'.dirs.getD j [] := by
  rw [Level.dirsOf_append]
  simp [dirs, List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- The cut of a point of a walk. -/
theorem lt_length_of_mem_walk {c : Fin k} {x : ℕ × ℕ} (hx : x ∈ D.walk c) :
    x.1 < D.slices.length := by
  have h := (D.mem_cutPoints_iff.1 (D.mem_cutPoints_of_mem_walk hx)).1
  simpa [levels, Level.shapes] using h

/-- The walk of a component begins at an end of a piece, entered in its direction. -/
theorem exists_start (c : Fin k) : ∃ g, IsEnd D.rows g ∧ along D.dirs g = true ∧
    (orbit D.rows g).map Level.cutPoint = D.walk c := by
  obtain ⟨g, hga, hgw⟩ := D.walk_eq c
  change (orbit D.rows g).map Level.cutPoint = D.walk c at hgw
  obtain ⟨m, -, hpos, he, -⟩ := Diagram.Sliced.exists_orbitAux_eq_iterate D.rows g
    (Diagram.Sliced.numEnds D.rows) g
  refine ⟨g, D.isEnd_iff.2 (D.mem_cutPoints_of_mem_walk (c := c) ?_), hga, hgw⟩
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (D.walk_ne_nil c)
  rw [← hgw] at hy ⊢
  refine List.mem_map.2 ⟨g, ?_, rfl⟩
  obtain ⟨z, hz, -⟩ := List.mem_map.1 hy
  change z ∈ Diagram.Sliced.orbitAux _ _ _ _ at hz
  change g ∈ Diagram.Sliced.orbitAux _ _ _ _
  rw [he] at hz ⊢
  obtain ⟨i, hi, -⟩ := List.mem_iterate.1 hz
  exact List.mem_iterate.2 ⟨0, by omega, rfl⟩

/-- **The product of two diagrams of links.** -/
theorem exists_product : ∃ E : ParenthesizedDiagram (k + k'),
    E.slices = D.slices ++ D'.slices ∧
      (∀ c, E.walk (Fin.castAdd k' c) = D.walk c) ∧
      ∀ c, E.walk (Fin.natAdd k c) =
        (D'.walk c).map fun x => (x.1 + D.slices.length, x.2) := by
  set n := D.slices.length with hn
  let sh : ℕ × ℕ → ℕ × ℕ := fun x => (x.1 + n, x.2)
  let walk : Fin (k + k') → List (ℕ × ℕ) := Fin.append D.walk fun c => (D'.walk c).map sh
  have hl := fun c => Fin.append_left D.walk (fun c => (D'.walk c).map sh) c
  have hr := fun c => Fin.append_right D.walk (fun c => (D'.walk c).map sh) c
  have hrows : (Level.shapes (D.slices ++ D'.slices)).map Level.Shape.row = D.rows ++ D'.rows := by
    simp [rows, levels, Level.shapes]
  have hjoins : (D.slices ++ D'.slices).map Level.top ++ [1] =
      1 :: (D.slices ++ D'.slices).map Level.bottom := by
    rw [List.map_append, List.map_append, List.append_assoc, D'.joins, List.append_cons, D.joins,
      List.cons_append]
  refine ⟨{ slices := D.slices ++ D'.slices, walk := walk, joins := hjoins
            walk_follows := ?_, exhausts := ?_, walk_ne_nil := ?_, walk_start := ?_ },
    rfl, hl, hr⟩
  · refine Fin.addCases (fun c => ?_) (fun c => ?_)
    · obtain ⟨g, hg, hga, hgw⟩ := D.exists_start c
      have hlt : g.1 < n := by
        rw [hn, ← length_rows]
        exact Diagram.Sliced.lt_length_of_lt_simpleEnds hg
      refine ⟨g, ?_, ?_⟩
      · unfold along at hga ⊢
        split_ifs at hga ⊢
        · rwa [getD_dirsOf_append_left D D' hlt.le]
        · rwa [getD_dirsOf_append_left D D' hlt]
      · rw [hrows, Diagram.Sliced.orbit_append_left D.isSliced D'.isSliced hg, hgw]
        exact (hl c).symm
    · obtain ⟨g, hg, hga, hgw⟩ := D'.exists_start c
      refine ⟨shiftEnd D.rows.length g, ?_, ?_⟩
      · unfold along at hga ⊢
        simp only [shiftEnd, length_rows]
        split_ifs at hga ⊢
        · rwa [getD_dirsOf_append_right]
        · rwa [show g.1 + D.slices.length + 1 = g.1 + 1 + D.slices.length by omega,
            getD_dirsOf_append_right]
      · rw [hrows, Diagram.Sliced.orbit_append_right D.isSliced D'.isSliced hg, List.map_map]
        refine Eq.trans ?_ (hr c).symm
        rw [← hgw, List.map_map]
        refine List.map_congr_left fun z _ => ?_
        obtain ⟨z₁, z₂, z₃⟩ := z
        cases z₂ <;> simp [Level.cutPoint, shiftEnd, sh, length_rows] <;> omega
  · have hflat : (List.ofFn walk).flatten =
        (List.ofFn D.walk).flatten ++ ((List.ofFn D'.walk).flatten).map sh := by
      simp only [walk]
      rw [List.ofFn_fin_append, List.flatten_append, List.map_flatten, List.map_ofFn]
      rfl
    have hcuts : Level.cutPoints (Level.dirsOf (D.slices ++ D'.slices))
          (Level.shapes (D.slices ++ D'.slices)).length =
        Level.cutPoints D.dirs D.levels.length ++
          (Level.cutPoints D'.dirs D'.levels.length).map sh := by
      simp only [Level.shapes, List.length_map, List.length_append, levels, Level.cutPoints,
        List.range_add, List.flatMap_append, List.flatMap_map, List.map_flatMap, List.map_map]
      congr 1
      · refine List.flatMap_congr fun j hj => ?_
        rw [getD_dirsOf_append_left D D' (List.mem_range.1 hj).le]
      · refine List.flatMap_congr fun j _ => ?_
        rw [show D.slices.length + j = j + D.slices.length from Nat.add_comm _ _,
          getD_dirsOf_append_right]
        exact List.map_congr_left fun i _ => rfl
    rw [hflat, hcuts]
    exact D.covers.append (D'.covers.map sh)
  · refine Fin.addCases (fun c => ?_) (fun c => ?_)
    · rw [show walk (Fin.castAdd k' c) = _ from hl c]
      exact D.walk_ne_nil c
    · rw [show walk (Fin.natAdd k c) = _ from hr c]
      simpa using D'.walk_ne_nil c
  · refine Fin.addCases (fun c => ?_) (fun c => ?_)
    · rw [show walk (Fin.castAdd k' c) = _ from hl c]
      intro y hy hd
      rw [getD_dirsOf_append_left D D' (D.lt_length_of_mem_walk hy).le] at hd
      obtain ⟨h₁, h₂⟩ := D.walk_start c y hy hd
      refine ⟨?_, h₂⟩
      rwa [getD_dirsOf_append_left D D']
      exact (h₂.elim Nat.le_of_lt fun h => h.1.le).trans (D.lt_length_of_mem_walk hy).le
    · rw [show walk (Fin.natAdd k c) = _ from hr c]
      intro y hy hd
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      rw [getD_dirsOf_append_right] at hd
      obtain ⟨h₁, h₂⟩ := D'.walk_start c z hz hd
      obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil (D'.walk_ne_nil c)
      simp only [hx, List.map_cons, List.headD_cons] at h₁ h₂ ⊢
      refine ⟨by rw [getD_dirsOf_append_right]; exact h₁, ?_⟩
      simp only [sh]
      omega

/-- The self-writhe as a sum over the levels. -/
theorem selfWrithe_eq_sum (c : Fin k) :
    D.selfWrithe c = ∑ j : Fin D.levels.length, D.selfSign c j D.levels[j] :=
  List.sum_ofFn

/-- Each component of a product keeps its self-writhe. -/
theorem selfWrithe_product {E : ParenthesizedDiagram (k + k')}
    (hs : E.slices = D.slices ++ D'.slices)
    (hl : ∀ c, E.walk (Fin.castAdd k' c) = D.walk c)
    (hr : ∀ c, E.walk (Fin.natAdd k c) =
      (D'.walk c).map fun x => (x.1 + D.slices.length, x.2)) :
    (∀ c, E.selfWrithe (Fin.castAdd k' c) = D.selfWrithe c) ∧
      ∀ c, E.selfWrithe (Fin.natAdd k c) = D'.selfWrithe c := by
  have hlev : E.levels = D.levels ++ D'.levels := by simp [levels, hs, Level.shapes]
  have hlen : D.levels.length = D.slices.length := by simp [levels, Level.shapes]
  have hup : ∀ {j i : ℕ}, j ≤ D.slices.length → E.isUp (j, i) = D.isUp (j, i) :=
    fun {j i} hj => by simp only [isUp, dirs, hs]; rw [getD_dirsOf_append_left D D' hj]; rfl
  have hup' : ∀ (j i : ℕ), E.isUp (j + D.slices.length, i) = D'.isUp (j, i) := fun j i => by
    simp only [isUp, dirs, hs]; rw [getD_dirsOf_append_right]; rfl
  have hsum : ∀ c, E.selfWrithe c =
      ∑ j : Fin D.levels.length, E.selfSign c j D.levels[j] +
        ∑ j : Fin D'.levels.length, E.selfSign c (D.levels.length + j) D'.levels[j] := fun c => by
    rw [selfWrithe_eq_sum, ← (finCongr (show D.levels.length + D'.levels.length = E.levels.length by
      simp [hlev])).sum_comp, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
    · simp [hlev, List.getElem_append_left]
    · simp [hlev, List.getElem_append_right]
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [hsum, selfWrithe_eq_sum,
        Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin D'.levels.length)))
      (fun j _ => ?_), add_zero]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (j : ℕ) ≤ D.slices.length := by omega
      cases D.levels[j] using Level.Shape.kind_cases <;> simp [selfSign, hl, hup hj]
    · cases D'.levels[j] using Level.Shape.kind_cases <;> simp only [selfSign, hl]
      rw [if_neg]
      rintro ⟨h, -⟩
      have := D.lt_length_of_mem_walk h
      omega
  · rw [hsum, selfWrithe_eq_sum,
        Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin D.levels.length)))
      (fun j _ => ?_), zero_add]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show D.levels.length + (j : ℕ) = j + D.slices.length by omega]
      cases D'.levels[j] using Level.Shape.kind_cases <;> simp [selfSign, hr, hup']
    · cases D.levels[j] using Level.Shape.kind_cases <;> simp only [selfSign, hr]
      rw [if_neg]
      rintro ⟨h, -⟩
      obtain ⟨z, -, hz⟩ := List.mem_map.1 h
      have : z.1 + D.slices.length = j := (Prod.mk.inj hz).1
      omega

end ParenthesizedDiagram

end Kontsevich
