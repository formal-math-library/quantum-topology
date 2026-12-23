import Canon.Lemmas.Complexity.NumberField.Lagrange
import Canon.Lemmas.Graph.Classed.RawMove
import Canon.Lemmas.Graph.Classed.Read
import Canon.Lemmas.Graph.EdgeListWrite
import Canon.Lemmas.JonesCounting.Decode

/-!
# The questions of the interpolation along a hyperbola, in polynomial time

The interpolation of the Tutte polynomial along a hyperbola asks an oracle about the graphs
`(G.thicken fun c => j c + 1).move L` (or `G.stretch` in place of `G.thicken`) for all `j` in a
grid. This file shows that the list of these questions, each the edge-list code of the moved
graph in the bit letters of the machine alphabet, is written in polynomial time from the word
of the multigraph with classes `G`
(`Graph.Classed.exists_polyTime_questions_thicken`,
`Graph.Classed.exists_polyTime_questions_stretch`).

The program reads the word back into the numbers of the graph (`Graph.Classed.read`,
`Graph.Classed.read_code`), forms the numbers of the moved graphs in the closed form of
`Canon.Lemmas.Graph.Classed.RawMove` (`Graph.Classed.polyTime_rawThicken`,
`Graph.Classed.polyTime_rawStretch`, `Graph.Classed.polyTime_rawMove`) and writes the question
(`Graph.Classed.rawQuestion`, `Graph.Classed.rawQuestion_raw`). In the grid every `j c` is at
most the number of the edges of `G`, so the numbers of copies are available in unary.
-/

namespace Graph

namespace Classed

open Complexity Computability

attribute [local instance] Complexity.instPCodeMachineLetter

variable {r : ℕ}

/-! ### The moved graphs in polynomial time -/

section PolyTime

variable {γ : Type} [PCode γ]

/-- The sum of the values of a function on a list is the length of the list of as many units
for every member. -/
private theorem sum_map_eq_length_flatMap {α : Type*} (φ : α → ℕ) (l : List α) :
    (l.map φ).sum = (l.flatMap fun e => List.replicate (φ e) ()).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
      List.length_replicate, ih]

/-- The member of a list at a place, as a list with at most one member. -/
private theorem toList_getElem?_eq {α : Type*} (l : List α) (i : ℕ) :
    (l[i]?).toList = (l.drop i).take 1 := by
  rw [← List.head?_drop]
  cases l.drop i <;> rfl

/-- The first members of a list up to a place cut at the length of the list. -/
private theorem take_min_length {α : Type*} (l : List α) (i : ℕ) :
    l.take (min i l.length) = l.take i := by
  rcases le_total i l.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.take_length, List.take_of_length_le h]

/-- The members of a list from a place cut at the length of the list. -/
private theorem drop_min_length {α : Type*} (l : List α) (i : ℕ) :
    l.drop (min i l.length) = l.drop i := by
  rcases le_total i l.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.drop_length, List.drop_of_length_le h]

/-- The numbers of the graph with more copies of the edges are computed in polynomial time,
when the number of the copies of an edge is computed in unary. -/
theorem polyTime_rawThicken {φ : γ → ℕ × ℕ × ℕ → ℕ} {H : γ → ℕ × List (ℕ × ℕ × ℕ)}
    (hφ : PolyTime fun p : γ × (ℕ × ℕ × ℕ) => List.replicate (φ p.1 p.2) ()) (hH : PolyTime H) :
    PolyTime fun c => rawThicken (φ c) (H c) := by
  have h : PolyTime fun c => (H c).2.flatMap fun e => List.replicate (φ c e) e :=
    PolyTime.flatMap (g := fun c e => List.replicate (φ c e) e)
      (PolyTime.replicate hφ PolyTime.snd') hH.snd
  exact hH.fst.prodMk (hH.snd.append h)

/-- The numbers of the graph with paths in place of the edges are computed in polynomial
time, when the number of the new vertices of the path of an edge is computed in unary. -/
theorem polyTime_rawStretch {φ : γ → ℕ × ℕ × ℕ → ℕ} {H : γ → ℕ × List (ℕ × ℕ × ℕ)}
    (hφ : PolyTime fun p : γ × (ℕ × ℕ × ℕ) => List.replicate (φ p.1 p.2) ()) (hH : PolyTime H) :
    PolyTime fun c => rawStretch (φ c) (H c) := by
  have hl : PolyTime fun c => (H c).2 := hH.snd
  have hcount : PolyTime fun p : γ × (ℕ × ℕ × ℕ) => φ p.1 p.2 := PolyTime.of_unary hφ
  have htot : PolyTime fun c => ((H c).2.map (φ c)).sum :=
    (PolyTime.flatMap (g := fun c e => List.replicate (φ c e) ()) hφ hl).natLength.congr
      fun c => (sum_map_eq_length_flatMap _ _).symm
  have hi : PolyTime fun p : γ × ℕ => List.replicate (min p.2 (H p.1).2.length) () :=
    PolyTime.unaryMin PolyTime.snd' (hl.length.comp PolyTime.fst')
  have hoff : PolyTime fun p : γ × ℕ =>
      (H p.1).1 + (((H p.1).2.take p.2).map (φ p.1)).sum := by
    have htake : PolyTime fun p : γ × ℕ => (H p.1).2.take (min p.2 (H p.1).2.length) :=
      PolyTime.take hi (hl.comp PolyTime.fst')
    have hfl : PolyTime fun p : γ × ℕ =>
        ((H p.1).2.take (min p.2 (H p.1).2.length)).flatMap
          fun e => List.replicate (φ p.1 e) () :=
      PolyTime.flatMap (g := fun (p : γ × ℕ) e => List.replicate (φ p.1 e) ())
        (hφ.comp ((PolyTime.fst'.comp PolyTime.fst').prodMk PolyTime.snd')) htake
    refine ((hH.fst.comp PolyTime.fst').add hfl.natLength).congr fun p => ?_
    rw [sum_map_eq_length_flatMap, take_min_length]
  have hone : PolyTime fun p : γ × ℕ => ((H p.1).2[p.2]?).toList := by
    have hdrop : PolyTime fun p : γ × ℕ => (H p.1).2.drop (min p.2 (H p.1).2.length) :=
      PolyTime.drop hi (hl.comp PolyTime.fst')
    have htake : PolyTime fun p : γ × ℕ =>
        ((H p.1).2.drop (min p.2 (H p.1).2.length)).take 1 :=
      PolyTime.take (n := fun _ => 1) (polyTime_const _) hdrop
    refine htake.congr fun p => ?_
    rw [toList_getElem?_eq, drop_min_length]
  have hc : PolyTime fun q : (γ × ℕ) × (ℕ × ℕ × ℕ) => φ q.1.1 q.2 :=
    hcount.comp ((PolyTime.fst'.comp PolyTime.fst').prodMk PolyTime.snd')
  have hM : PolyTime fun q : (γ × ℕ) × (ℕ × ℕ × ℕ) =>
      (H q.1.1).1 + (((H q.1.1).2.take q.1.2).map (φ q.1.1)).sum := hoff.comp PolyTime.fst'
  have hhead : PolyTime fun q : (γ × ℕ) × (ℕ × ℕ × ℕ) => stretchHead (φ q.1.1)
      ((H q.1.1).1 + (((H q.1.1).2.take q.1.2).map (φ q.1.1)).sum) q.2 := by
    unfold stretchHead
    fun_prop
  have htail : PolyTime fun q : (γ × ℕ) × (ℕ × ℕ × ℕ) => stretchTail (φ q.1.1)
      ((H q.1.1).1 + (((H q.1.1).2.take q.1.2).map (φ q.1.1)).sum) q.2 := by
    unfold stretchTail
    have hu : PolyTime fun q : (γ × ℕ) × (ℕ × ℕ × ℕ) => List.replicate (φ q.1.1 q.2 - 1) () :=
      ((hφ.comp ((PolyTime.fst'.comp PolyTime.fst').prodMk PolyTime.snd')).tail).congr
        fun q => by rw [List.tail_replicate]
    have hpath : PolyTime fun q : (γ × ℕ) × (ℕ × ℕ × ℕ) =>
        (List.range (φ q.1.1 q.2 - 1)).map fun j =>
          ((H q.1.1).1 + (((H q.1.1).2.take q.1.2).map (φ q.1.1)).sum + j,
            (H q.1.1).1 + (((H q.1.1).2.take q.1.2).map (φ q.1.1)).sum + j + 1, q.2.2.2) :=
      PolyTime.map (g := fun (q : (γ × ℕ) × (ℕ × ℕ × ℕ)) j =>
          ((H q.1.1).1 + (((H q.1.1).2.take q.1.2).map (φ q.1.1)).sum + j,
            (H q.1.1).1 + (((H q.1.1).2.take q.1.2).map (φ q.1.1)).sum + j + 1, q.2.2.2))
        (by
          have hM' := hM.comp (PolyTime.fst' (α := (γ × ℕ) × (ℕ × ℕ × ℕ)) (β := ℕ))
          fun_prop)
        (PolyTime.listRange hu)
    fun_prop
  have hheads : PolyTime fun c => (List.range (H c).2.length).flatMap fun i =>
      ((H c).2[i]?).toList.map
        (stretchHead (φ c) ((H c).1 + (((H c).2.take i).map (φ c)).sum)) :=
    PolyTime.flatMap (g := fun c i => ((H c).2[i]?).toList.map
        (stretchHead (φ c) ((H c).1 + (((H c).2.take i).map (φ c)).sum)))
      (PolyTime.map (g := fun (p : γ × ℕ) e => stretchHead (φ p.1)
        ((H p.1).1 + (((H p.1).2.take p.2).map (φ p.1)).sum) e) hhead hone)
      (PolyTime.listRange hl.length)
  have htails : PolyTime fun c => (List.range (H c).2.length).flatMap fun i =>
      ((H c).2[i]?).toList.flatMap
        (stretchTail (φ c) ((H c).1 + (((H c).2.take i).map (φ c)).sum)) :=
    PolyTime.flatMap (g := fun c i => ((H c).2[i]?).toList.flatMap
        (stretchTail (φ c) ((H c).1 + (((H c).2.take i).map (φ c)).sum)))
      (PolyTime.flatMap (g := fun (p : γ × ℕ) e => stretchTail (φ p.1)
        ((H p.1).1 + (((H p.1).2.take p.2).map (φ p.1)).sum) e) htail hone)
      (PolyTime.listRange hl.length)
  exact (hH.fst.add htot).prodMk (hheads.append htails)

/-- The numbers of the graph after a fixed list of uniform moves are computed in polynomial
time. -/
theorem polyTime_rawMove (L : List (Bool × ℕ)) {H : γ → ℕ × List (ℕ × ℕ × ℕ)}
    (hH : PolyTime H) : PolyTime fun c => rawMove L (H c) := by
  induction L generalizing H with
  | nil => exact hH
  | cons op L ih =>
    have hstep : PolyTime fun c => if op.1 then rawStretch (fun _ => op.2 - 1) (H c)
        else rawThicken (fun _ => op.2 - 1) (H c) := by
      by_cases h : op.1 = true
      · simp only [if_pos h]
        exact polyTime_rawStretch (φ := fun _ _ => op.2 - 1) (polyTime_const _) hH
      · simp only [if_neg h]
        exact polyTime_rawThicken (φ := fun _ _ => op.2 - 1) (polyTime_const _) hH
    exact (ih hstep).congr fun c => rfl

end PolyTime

/-! ### The questions -/

/-- The question about a multigraph given by its numbers: the edge-list code of the graph
without the classes, in the bit letters of the machine alphabet. -/
def rawQuestion (H : ℕ × List (ℕ × ℕ × ℕ)) : List Γ' :=
  (edgeListWord H.1 (H.2.map fun e => (e.1, e.2.1))).map Γ'.bit

/-- The question about a multigraph with classes is the edge-list code of the instance. -/
theorem rawQuestion_raw (G : Classed r) :
    rawQuestion G.raw = (edgeListCode G.toSym).map Γ'.bit := by
  have h : G.toSym = ⟨G.1, G.edges.map fun p => s(p.1, p.2)⟩ := by
    unfold toSym edges
    rw [List.map_map]
    rfl
  rw [h, edgeListCode_mk_map]
  unfold rawQuestion raw edges
  rw [List.map_map, List.map_map]
  rfl

/-- The question is computed in polynomial time from the numbers. -/
theorem polyTime_rawQuestion : PolyTime rawQuestion :=
  polyTime_edgeListWord.comp (PolyTime.fst'.prodMk
    (PolyTime.map (g := fun (_ : ℕ × List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ) => (e.1, e.2.1))
      ((PolyTime.fst'.comp PolyTime.snd').prodMk
        (PolyTime.fst'.comp (PolyTime.snd'.comp PolyTime.snd'))) PolyTime.snd'))

/-- The value of a function of the classes at the class with a given number, and `0` at the
numbers that are not numbers of classes. -/
def classCount (j : Fin r → ℕ) (c : ℕ) : ℕ :=
  if h : c < r then j ⟨c, h⟩ else 0

/-- The value at the number of a class. -/
theorem classCount_val (j : Fin r → ℕ) (c : Fin r) : classCount j c = j c := by
  unfold classCount
  rw [dif_pos c.isLt]

/-- The value of a function of the classes at a class with a number computed in polynomial
time is computed in polynomial time. -/
theorem polyTime_classCount {γ : Type} [PCode γ] {j : γ → Fin r → ℕ} {t : γ → ℕ}
    (hj : PolyTime j) (ht : PolyTime t) : PolyTime fun c => classCount (j c) (t c) := by
  have h := PolyTime.natLookup ht (F := fun i c => classCount (j c) i) r fun i _ => by
    unfold classCount
    by_cases hi : i < r
    · simp only [dif_pos hi]
      exact hj.apply ⟨i, hi⟩
    · simp only [dif_neg hi]
      exact polyTime_const 0
  refine h.congr fun c => ?_
  unfold classCount
  rcases lt_or_ge (t c) r with h' | h'
  · rw [min_eq_left h'.le]
  · rw [min_eq_right h', dif_neg (lt_irrefl r), dif_neg (not_lt.2 h')]

/-- **The questions of the interpolation in the numbers of parallel edges**, written in
polynomial time from the word of a multigraph with classes: along the grid of the `j` with
`j c` at most the number of edges, the edge-list code, in bit letters, of the graph with every
edge of class `c` replaced by `j c + 1` parallel edges and then moved by the list `L`. -/
theorem exists_polyTime_questions_thicken (r : ℕ) (L : List (Bool × ℕ)) :
    ∃ S : List Γ' → List (List Γ'), PolyTime S ∧ ∀ G : Classed r,
      S G.code = (gridPoints fun _ : Fin r => G.2.length).map fun j =>
        (edgeListCode ((G.thicken fun c => j c + 1).move L).toSym).map Γ'.bit := by
  have hR : PolyTime fun p : List Γ' × (Fin r → ℕ) => read p.1 :=
    polyTime_read.comp PolyTime.fst'
  have hφ : PolyTime fun q : (List Γ' × (Fin r → ℕ)) × (ℕ × ℕ × ℕ) =>
      List.replicate (min (classCount q.1.2 q.2.2.2) (read q.1.1).2.length) () :=
    PolyTime.unaryMin
      (polyTime_classCount (PolyTime.snd'.comp PolyTime.fst')
        (PolyTime.snd'.comp (PolyTime.snd'.comp PolyTime.snd')))
      (hR.snd.length.comp PolyTime.fst')
  have hg : PolyTime fun p : List Γ' × (Fin r → ℕ) => rawQuestion (rawMove L
      (rawThicken (fun e => min (classCount p.2 e.2.2) (read p.1).2.length) (read p.1))) :=
    polyTime_rawQuestion.comp (polyTime_rawMove L
      (polyTime_rawThicken
        (φ := fun (p : List Γ' × (Fin r → ℕ)) e =>
          min (classCount p.2 e.2.2) (read p.1).2.length) hφ hR))
  have hgrid : PolyTime fun w : List Γ' => gridPoints fun _ : Fin r => (read w).2.length :=
    PolyTime.gridPoints (D := fun _ w => (read w).2.length)
      fun _ => polyTime_read.snd.length
  refine ⟨fun w => (gridPoints fun _ : Fin r => (read w).2.length).map fun j =>
      rawQuestion (rawMove L
        (rawThicken (fun e => min (classCount j e.2.2) (read w).2.length) (read w))),
    PolyTime.map (g := fun w j => rawQuestion (rawMove L
        (rawThicken (fun e => min (classCount j e.2.2) (read w).2.length) (read w))))
      hg hgrid, fun G => ?_⟩
  have hread : read G.code = G.raw := read_code G
  have hlen : G.raw.2.length = G.2.length := by
    unfold raw
    rw [List.length_map]
  dsimp only
  rw [hread, hlen]
  refine List.map_congr_left fun j hj => ?_
  have hk : ∀ c : Fin r, min (classCount j c) G.2.length + 1 = j c + 1 := fun c => by
    rw [classCount_val, min_eq_left (mem_gridPoints.1 hj c)]
  rw [← rawQuestion_raw, raw_move,
    raw_thicken (fun c => j c + 1) (fun c => min (classCount j c) G.2.length + 1) hk]
  rfl

/-- **The questions of the interpolation in the lengths of paths**, written in polynomial time
from the word of a multigraph with classes: along the grid of the `j` with `j c` at most the
number of edges, the edge-list code, in bit letters, of the graph with every edge of class `c`
replaced by a path of `j c + 1` edges and then moved by the list `L`. -/
theorem exists_polyTime_questions_stretch (r : ℕ) (L : List (Bool × ℕ)) :
    ∃ S : List Γ' → List (List Γ'), PolyTime S ∧ ∀ G : Classed r,
      S G.code = (gridPoints fun _ : Fin r => G.2.length).map fun j =>
        (edgeListCode ((G.stretch fun c => j c + 1).move L).toSym).map Γ'.bit := by
  have hR : PolyTime fun p : List Γ' × (Fin r → ℕ) => read p.1 :=
    polyTime_read.comp PolyTime.fst'
  have hφ : PolyTime fun q : (List Γ' × (Fin r → ℕ)) × (ℕ × ℕ × ℕ) =>
      List.replicate (min (classCount q.1.2 q.2.2.2) (read q.1.1).2.length) () :=
    PolyTime.unaryMin
      (polyTime_classCount (PolyTime.snd'.comp PolyTime.fst')
        (PolyTime.snd'.comp (PolyTime.snd'.comp PolyTime.snd')))
      (hR.snd.length.comp PolyTime.fst')
  have hg : PolyTime fun p : List Γ' × (Fin r → ℕ) => rawQuestion (rawMove L
      (rawStretch (fun e => min (classCount p.2 e.2.2) (read p.1).2.length) (read p.1))) :=
    polyTime_rawQuestion.comp (polyTime_rawMove L
      (polyTime_rawStretch
        (φ := fun (p : List Γ' × (Fin r → ℕ)) e =>
          min (classCount p.2 e.2.2) (read p.1).2.length) hφ hR))
  have hgrid : PolyTime fun w : List Γ' => gridPoints fun _ : Fin r => (read w).2.length :=
    PolyTime.gridPoints (D := fun _ w => (read w).2.length)
      fun _ => polyTime_read.snd.length
  refine ⟨fun w => (gridPoints fun _ : Fin r => (read w).2.length).map fun j =>
      rawQuestion (rawMove L
        (rawStretch (fun e => min (classCount j e.2.2) (read w).2.length) (read w))),
    PolyTime.map (g := fun w j => rawQuestion (rawMove L
        (rawStretch (fun e => min (classCount j e.2.2) (read w).2.length) (read w))))
      hg hgrid, fun G => ?_⟩
  have hread : read G.code = G.raw := read_code G
  have hlen : G.raw.2.length = G.2.length := by
    unfold raw
    rw [List.length_map]
  dsimp only
  rw [hread, hlen]
  refine List.map_congr_left fun j hj => ?_
  have hk : ∀ c : Fin r, min (classCount j c) G.2.length + 1 = j c + 1 := fun c => by
    rw [classCount_val, min_eq_left (mem_gridPoints.1 hj c)]
  rw [← rawQuestion_raw, raw_move,
    raw_stretch (fun c => j c + 1) (fun c => min (classCount j c) G.2.length + 1) hk]
  rfl

end Classed

end Graph
