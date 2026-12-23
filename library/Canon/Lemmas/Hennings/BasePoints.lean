/-
The base points of the closure of a bottom tangle.
-/
import Canon.Hennings.Sliced
import Canon.Lemmas.Diagram.BottomTangleScan

/-!
# Base points of the closure of a bottom tangle

The closure of a sliced diagram `T` of a bottom tangle with `m` components is a sliced link
diagram with `m` components, and the lower ends `2 j + 1` of the last row of `T`, where the
components leave the closing minima upwards, are base points of it, one on each component.

## Main results

* `Diagram.Sliced.numEnds_eq_two_mul_numStrands`: a word has twice as many ends of pieces as
  pieces of strands.
* `Hennings.closureBracket.isBasePoints_closure`: the base points of the closure of a bottom tangle.
-/

namespace Diagram.Sliced

/-- A word has twice as many ends of pieces as pieces of strands. -/
theorem numEnds_eq_two_mul_numStrands (w : List (List Elementary)) :
    numEnds w = 2 * numStrands w := by
  have hrow : ∀ s : List Elementary,
      simpleEnds s true + simpleEnds s false =
        2 * (s.map fun e => if e.isCross then 2 else 1).sum := by
    intro s
    induction s with
    | nil => simp [simpleEnds]
    | cons e s ih =>
      rw [List.map_cons, List.sum_cons, simpleEnds_cons, simpleEnds_cons]
      have : e.ends true + e.ends false = 2 * (if e.isCross = true then 2 else 1) := by
        cases e <;> simp [Elementary.isCross, Elementary.ends]
      omega
  unfold numStrands numEnds
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, hrow]
    ring

/-- In a chain, every member but the first one is related to a member before it. -/
theorem exists_rel_of_mem_tail {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.IsChain R) {a : α} (ha : a ∈ l.tail) : ∃ b ∈ l, R b a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    cases l with
    | nil => simp at ha
    | cons y l' =>
      obtain ⟨hxy, hc⟩ := List.isChain_cons_cons.1 h
      rw [List.tail_cons] at ha
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact ⟨x, by simp, hxy⟩
      · obtain ⟨b, hb, hab⟩ := ih hc (by simpa using ha')
        exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- The entrance of an event of a word is an end of its row. -/
theorem EventAt.lt_simpleEnds {w : List (List Elementary)} {ev : Event} (h : EventAt w ev) :
    ev.1.2.2 < simpleEnds (layer w ev.1.1) ev.1.2.1 := by
  obtain ⟨s₁, s₂, hrow, hpos, hloc, -⟩ := h
  have hl : layer w ev.1.1 = s₁ ++ ev.2.1 :: s₂ := by
    unfold layer
    rw [List.getD_eq_getElem?_getD, hrow]
    rfl
  rw [hl, hpos]
  simp only [simpleEnds, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

end Diagram.Sliced

namespace Hennings

open Diagram Diagram.Sliced

/-- **The base points of the closure of a bottom tangle.**  In the closure of a sliced diagram
`T` of a bottom tangle with `m` components, the lower ends `2 j + 1` of the last row of `T`,
for `j < m`, are base points, one on each component. -/
theorem closureBracket.isBasePoints_closure {T : List (List Elementary)} {m : ℕ}
    (hT : IsBottomTangle T m) :
    closureBracket.IsBasePoints (closure T m)
      ((List.range m).map fun j => (T.length - 1, false, 2 * j + 1)) := by
  have hscan := chainInv_scan T (2 * m) hT.1
  obtain ⟨path, -, -, -, -, -, -, hpath, hcount⟩ := hT.exists_pathOK_of_scan hscan.1 hscan.2
  have horb : ∀ j : Fin m, orbit (closure T m) (T.length - 1, false, 2 * j.val + 1) =
      (path j).map Prod.fst ++ [(T.length, true, 2 * j.val)] := fun j =>
    ((hpath j).1.orbit_closure_eq hT.1 j.isLt (hpath j).2).1
  refine ⟨isSliced_closure_of_isSliced hT.1, ?_, ?_, ?_, ?_⟩
  · -- the base points are distinct
    refine (List.nodup_range (n := m)).map fun a b hab => ?_
    simp only [Prod.mk.injEq, true_and] at hab
    omega
  · -- the base points are lower ends of the last row of the word
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have hj' : j < m := List.mem_range.1 hj
    refine ⟨rfl, ?_⟩
    obtain ⟨⟨ev₀, hhead, hev₀⟩, -, -, hat⟩ := (hpath ⟨j, hj'⟩).1
    rw [upEnt_zero] at hev₀
    have hmem : ev₀ ∈ path ⟨j, hj'⟩ := List.mem_of_mem_head? hhead
    have h1 := (hat ev₀ hmem).lt_simpleEnds
    have h2 := (hat ev₀ hmem).row_lt
    rw [hev₀] at h1 h2
    have hl : layer (closure T m) (T.length - 1) = layer T (T.length - 1) := by
      unfold layer
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, closure_getElem?_of_lt T m h2]
    simp only at h1 ⊢
    rw [hl]
    exact h1
  · -- no base point is passed by the walk around the component of another one
    intro g hg g' hg' hne
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hg'
    have ha' : a < m := List.mem_range.1 ha
    have hab : a ≠ b := fun h => hne (by rw [h])
    obtain ⟨⟨ev₀, hhead, hev₀⟩, -, hchain, hat⟩ := (hpath ⟨a, ha'⟩).1
    rw [upEnt_zero] at hev₀
    have hlen : 0 < T.length := by
      have := (hat ev₀ (List.mem_of_mem_head? hhead)).row_lt
      omega
    rw [horb ⟨a, ha'⟩]
    constructor
    · intro hmemb
      rcases List.mem_append.1 hmemb with hmem | hmem
      · obtain ⟨ev, hev, hev1⟩ := List.mem_map.1 hmem
        obtain ⟨rest, hrest⟩ : ∃ rest, path ⟨a, ha'⟩ = ev₀ :: rest := by
          cases hp : path ⟨a, ha'⟩ with
          | nil => rw [hp] at hhead; simp at hhead
          | cons x rest =>
            rw [hp] at hhead
            obtain rfl : x = ev₀ := by simpa using hhead
            exact ⟨rest, rfl⟩
        rw [hrest] at hev
        rcases List.mem_cons.1 hev with rfl | hev'
        · rw [hev₀] at hev1
          simp only [Prod.mk.injEq, true_and] at hev1
          omega
        · have htail : ev ∈ (path ⟨a, ha'⟩).tail := by rw [hrest]; exact hev'
          obtain ⟨ev', hev'mem, hnext⟩ := exists_rel_of_mem_tail hchain htail
          have hrow := (hat ev' hev'mem).row_lt
          have hmid := (hat ev' hev'mem).mid hT.1 (by rw [hnext, hev1]; simp only; omega)
          exact hmid.2 (T.length - 1) (2 * b + 1) (by omega) (hnext.trans hev1)
      · simp at hmem
    · intro hmemb
      have hcross : cross (T.length - 1, false, 2 * b + 1) = (T.length, true, 2 * b + 1) := by
        simp only [cross, Bool.false_eq_true, if_false, Prod.mk.injEq, and_true]
        omega
      rw [hcross] at hmemb
      rcases List.mem_append.1 hmemb with hmem | hmem
      · obtain ⟨ev, hev, hev1⟩ := List.mem_map.1 hmem
        have hrow := (hat ev hev).row_lt
        rw [hev1] at hrow
        simp only at hrow
        omega
      · simp only [List.mem_singleton, Prod.mk.injEq, true_and] at hmem
        omega
  · -- the components of the base points run through all pieces
    rw [numEnds_closure, numEnds_eq_two_mul_numStrands, ← hcount, List.map_map,
      ← List.map_coe_finRange_eq_range, List.map_map]
    have h : ((List.finRange m).map
        (((fun g => (orbit (closure T m) g).length) ∘
          fun j : ℕ => (T.length - 1, false, 2 * j + 1)) ∘ fun x : Fin m => (x : ℕ))) =
        (List.finRange m).map fun j => (path j).length + 1 := by
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply]
      rw [horb j]
      simp
    rw [h]
    have hsum : ∀ l : List (Fin m), (l.map fun j => (path j).length + 1).sum =
        (l.map fun j => (path j).length).sum + l.length := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rw [hsum, List.length_finRange]
    ring

end Hennings
