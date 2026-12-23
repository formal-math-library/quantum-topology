/-
A row on top of a sliced word moves its ends one row down.
-/
import Canon.Lemmas.Diagram.SlicedEnds
import Canon.Lemmas.Diagram.OrbitChain
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Rows on top of a sliced word

When a row is put on top of a word, every end of the old word moves one row down; the strands
through the old word, and the list of the ends of its crossings, move along.

## Main results

* `FoamCat.dartEnds_cons`: the ends of the crossings of a word with a new row on top.
* `FoamCat.exists_orbit_eq_iterate`: the walk around a component, as iterates.
* `FoamCat.mem_orbit_of_iterate`: what comes to an end along a strand is on its component.
* `FoamCat.length_freeLeaders_circle`: a circle on top is one more component without crossings.
-/

namespace FoamCat

open Diagram Sliced Function

variable {w : List (List Elementary)} {s : List Elementary} {g z : ℕ × Bool × ℕ}

/-- An end, one row further down. -/
def bump (g : ℕ × Bool × ℕ) : ℕ × Bool × ℕ := (g.1 + 1, g.2)

/-- Moving ends one row down is injective. -/
theorem bump_injective : Injective bump := fun _ _ h => by
  simpa [bump, Prod.ext_iff] using h

/-- The rows of the old word, one row further down. -/
theorem layer_cons_succ (s : List Elementary) (w : List (List Elementary)) (j : ℕ) :
    layer (s :: w) (j + 1) = layer w j :=
  List.getD_cons_succ

/-- The piece at an end of the old word. -/
theorem pieceAt_bump : pieceAt (s :: w) (bump g) = pieceAt w g := by
  simp [pieceAt, bump, layer_cons_succ]

/-- Ends of crossings stay ends of crossings. -/
theorem isCrossEnd_bump : isCrossEnd (s :: w) (bump g) = isCrossEnd w g := by
  rw [isCrossEnd, pieceAt_bump, isCrossEnd]

/-- Left ends of maxima stay left ends of maxima. -/
theorem isMaxEnd_bump : isMaxEnd (s :: w) (bump g) = isMaxEnd w g := by
  rw [isMaxEnd, pieceAt_bump, isMaxEnd]

/-- The strand of a piece of the old word. -/
theorem exit_bump : exit (s :: w) (bump g) = bump (exit w g) := by
  simp [exit, bump, layer_cons_succ]

/-- A strand that does not leave the old word upwards is followed as before. -/
theorem next_bump (h : (exit w g).2.1 = true → 0 < (exit w g).1) :
    next (s :: w) (bump g) = bump (next w g) := by
  rw [next, exit_bump, next]
  rcases hx : exit w g with ⟨j, b, a⟩
  rw [hx] at h
  cases b
  · rfl
  · have hj : 0 < j := h rfl
    simp only [bump, cross, if_true, Prod.mk.injEq, and_true]
    omega

/-- The ends of all pieces of a word with a new row on top. -/
theorem allEnds_cons (s : List Elementary) (w : List (List Elementary)) :
    allEnds (s :: w) = allEnds [s] ++ (allEnds w).map bump := by
  simp [allEnds, List.range_succ_eq_map, List.flatMap_map, List.map_flatMap, layer_cons_succ,
    pieceEnds, bump, Function.comp_def]
  rfl

/-- The ends of the crossings of a word with a new row on top. -/
theorem dartEnds_cons (s : List Elementary) (w : List (List Elementary)) :
    dartEnds (s :: w) = dartEnds [s] ++ (dartEnds w).map bump := by
  rw [dartEnds, allEnds_cons, List.filter_append, List.filter_map, dartEnds, dartEnds]
  have h : ∀ g ∈ allEnds [s], isCrossEnd (s :: w) g = isCrossEnd [s] g := fun g hg => by
    have hj := lt_length_of_lt_simpleEnds (mem_allEnds_iff_isEnd.1 hg)
    obtain ⟨j, b, a⟩ := g
    obtain rfl : j = 0 := by simpa using hj
    rfl
  rw [List.filter_congr h]
  congr 2

/-- Following a strand backwards from a later end gives back an earlier one. -/
theorem eq_of_iterate_next_eq (hw : IsSliced w 0 0) (hg : IsEnd w g) (hz : IsEnd w z) :
    ∀ m, (next w)^[m] g = (next w)^[m] z → g = z
  | 0, h => h
  | m + 1, h => by
    rw [iterate_succ_apply', iterate_succ_apply'] at h
    exact eq_of_iterate_next_eq hw hg hz m
      ((hg.iterate_next hw m).next_inj hw (hz.iterate_next hw m) h)

/-- The walk around a component lists the iterates of its first end up to the first return. -/
theorem exists_orbit_eq_iterate (hw : IsSliced w 0 0) (hg : IsEnd w g) :
    ∃ m, orbit w g = List.iterate (next w) g (m + 1) ∧ IsPeriodicPt (next w) (m + 1) g := by
  obtain ⟨-, -, -, hlast, -⟩ := hg.orbit_closed hw
  obtain ⟨m, -, -, heq, -, -⟩ := exists_orbitAux_eq_iterate w g (numEnds w) g
  have horb : orbit w g = List.iterate (next w) g m := heq
  rw [horb] at hlast
  cases m with
  | zero => simp at hlast
  | succ m =>
    refine ⟨m, horb, ?_⟩
    rw [← List.range_map_iterate, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.getLast?_concat, Option.map_some, Option.some_inj] at hlast
    show (next w)^[m + 1] g = g
    rw [iterate_succ_apply']
    exact hlast

/-- An end from which the strand comes to `g` lies on the walk around the component of `g`. -/
theorem mem_orbit_of_iterate (hw : IsSliced w 0 0) (hz : IsEnd w z) {k : ℕ}
    (h : (next w)^[k] z = g) : z ∈ orbit w g := by
  have hg : IsEnd w g := h ▸ hz.iterate_next hw k
  obtain ⟨m, horb, hm⟩ := exists_orbit_eq_iterate hw hg
  obtain ⟨i, hi⟩ : ∃ i, (next w)^[i] g = z := by
    refine ⟨m * k, eq_of_iterate_next_eq hw (hg.iterate_next hw _) hz k ?_⟩
    rw [h, ← iterate_add_apply, show k + m * k = (m + 1) * k by ring]
    exact hm.mul_const k
  rw [horb, List.mem_iterate]
  exact ⟨i % (m + 1), Nat.mod_lt _ (Nat.succ_pos m), by rw [hm.iterate_mod_apply, hi]⟩

/-- The components without crossings of a word. -/
def freeLeaders (w : List (List Elementary)) : List (ℕ × Bool × ℕ) :=
  (leaders w).filter fun g => (orbit w g).all fun x => !isCrossEnd w x

/-- The iterates of a function form a chain for it. -/
theorem isChain_iterate {α : Type*} (f : α → α) :
    ∀ (x : α) (m : ℕ), List.IsChain (fun a b => f a = b) (List.iterate f x m)
  | _, 0 => List.IsChain.nil
  | x, m + 1 => by
    cases m with
    | zero => exact List.IsChain.singleton x
    | succ m => exact List.isChain_cons_cons.2 ⟨rfl, isChain_iterate f (f x) (m + 1)⟩

/-- A circle in front of a word, as two rows. -/
abbrev circleWord (w : List (List Elementary)) : List (List Elementary) := [.max] :: [.min] :: w

/-- A circle on top of a link diagram gives a link diagram. -/
theorem isSliced_circle (hw : IsSliced w 0 0) : IsSliced (circleWord w) 0 0 :=
  ⟨rfl, rfl, hw⟩

/-- Below a circle the strands are followed as before. -/
theorem next_circle (hw : IsSliced w 0 0) (hg : IsEnd w g) :
    next (circleWord w) (bump (bump g)) = bump (bump (next w g)) := by
  rw [next_bump, next_bump]
  · intro h
    have := hg.exit.isOuter hw
    simp only [isOuter, h, if_true, decide_eq_false_iff_not] at this
    omega
  · intro _
    rw [exit_bump]
    exact Nat.succ_pos _

/-- Below a circle the strands are followed as before, through any number of pieces. -/
theorem iterate_next_circle (hw : IsSliced w 0 0) (hg : IsEnd w g) :
    ∀ i, (next (circleWord w))^[i] (bump (bump g)) = bump (bump ((next w)^[i] g))
  | 0 => rfl
  | i + 1 => by
    rw [iterate_succ_apply', iterate_succ_apply', iterate_next_circle hw hg i,
      next_circle hw (hg.iterate_next hw i)]

/-- Below a circle the walks around the components are as before. -/
theorem orbit_circle (hw : IsSliced w 0 0) (hg : IsEnd w g) :
    orbit (circleWord w) (bump (bump g)) = (orbit w g).map fun x => bump (bump x) := by
  obtain ⟨m, horb, hm⟩ := exists_orbit_eq_iterate hw hg
  have hend : IsEnd (circleWord w) (bump (bump g)) := by
    simpa [IsEnd, bump, layer_cons_succ] using hg
  have hnd := (hg.orbit_closed hw).1
  rw [horb] at hnd ⊢
  have e : (List.iterate (next w) g (m + 1)).map (fun x => bump (bump x)) =
      List.iterate (next (circleWord w)) (bump (bump g)) (m + 1) := by
    rw [← List.range_map_iterate, ← List.range_map_iterate, List.map_map]
    exact List.map_congr_left fun i _ => (iterate_next_circle hw hg i).symm
  rw [e]
  refine orbit_eq_of_isClosedChain (isSliced_circle hw) hend ?_ ?_
  · have h := isChain_iterate (next (circleWord w)) (bump (bump g)) (m + 2)
    rw [← List.range_map_iterate, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      iterate_next_circle hw hg, show (next w)^[m + 1] g = g from hm, List.range_map_iterate] at h
    exact h
  · have h := hnd.map (f := fun x => bump (bump x)) (bump_injective.comp bump_injective)
    rwa [e] at h

/-- **A circle on top** is one more component without crossings. -/
theorem length_freeLeaders_circle (hw : IsSliced w 0 0) :
    (freeLeaders (circleWord w)).length = (freeLeaders w).length + 1 := by
  set B : ℕ × Bool × ℕ → ℕ × Bool × ℕ := fun x => bump (bump x) with hB
  have hBi : Injective B := bump_injective.comp bump_injective
  have hl₀ : IsEnd (circleWord w) (0, false, 0) := Nat.succ_pos 1
  have horb : orbit (circleWord w) (0, false, 0) = [(0, false, 0), (1, true, 1)] := by
    refine orbit_eq_of_isClosedChain (isSliced_circle hw) hl₀ ?_ (by simp)
    simp [List.isChain_cons_cons, next, cross, exit, layer, simpleThrough, Elementary.through,
      Elementary.ends]
  have hon : ∀ g' g, IsEnd w g' → onOrbit (circleWord w) (B g') (B g) = onOrbit w g' g := by
    intro g' g hg'
    simp only [onOrbit, hB, orbit_circle hw hg']
    congr 1 <;> refine decide_eq_decide.2 ?_
    · exact List.mem_map_of_injective hBi
    · exact List.mem_map_of_injective hBi (a := (g.1, false, g.2.2 + 1))
  have hon₀ : ∀ g, onOrbit (circleWord w) (0, false, 0) (B g) = false := fun g => by
    simp [onOrbit, horb, hB, bump, Prod.ext_iff]
  have hcross : ∀ x, isCrossEnd (circleWord w) (B x) = isCrossEnd w x := fun x => by
    simp [hB, isCrossEnd_bump]
  have key : ∀ gs acc : List (ℕ × Bool × ℕ), (∀ g ∈ gs ++ acc, IsEnd w g) →
      leadersAux (circleWord w) (gs.map B) ((0, false, 0) :: acc.map B) =
        (0, false, 0) :: (leadersAux w gs acc).map B ∧ ∀ g ∈ leadersAux w gs acc, IsEnd w g := by
    intro gs
    induction gs with
    | nil => exact fun acc h => ⟨rfl, by simpa [leadersAux] using h⟩
    | cons g gs ih =>
      intro acc h
      have hany : ((0, false, 0) :: acc.map B).any (fun g' => onOrbit (circleWord w) g' (B g)) =
          acc.any fun g' => onOrbit w g' g := by
        rw [List.any_cons, hon₀, Bool.false_or, List.any_map]
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        exact exists_congr fun g' => and_congr_right fun hg' => by
          rw [Function.comp_apply, hon g' g (h g' (by simp [hg']))]
      rw [List.map_cons, leadersAux, hany, leadersAux]
      by_cases hc : (acc.any fun g' => onOrbit w g' g) = true
      · rw [if_pos hc, if_pos hc]
        exact ih acc fun x hx => h x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
      · rw [if_neg hc, if_neg hc]
        have := ih (acc ++ [g]) fun x hx => h x (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
        simpa using this
  have hmax : (allEnds (circleWord w)).filter (isMaxEnd (circleWord w)) =
      (0, false, 0) :: ((allEnds w).filter (isMaxEnd w)).map B := by
    rw [circleWord, allEnds_cons [.max] ([.min] :: w), allEnds_cons [.min] w, List.map_append,
      List.map_map, List.filter_append, List.filter_append]
    have h1 : (allEnds [[Elementary.max]]).filter (isMaxEnd (circleWord w)) = [(0, false, 0)] := by
      simp [allEnds, pieceEnds, Elementary.ends, layer, List.range_succ, isMaxEnd, pieceAt,
        simpleEnds, simplePiece]
    have h2 : ((allEnds [[Elementary.min]]).map bump).filter (isMaxEnd (circleWord w)) = [] := by
      simp [allEnds, pieceEnds, Elementary.ends, layer, List.range_succ, isMaxEnd, pieceAt,
        simpleEnds, simplePiece, bump]
    rw [h1, h2, List.nil_append, List.singleton_append, List.filter_map]
    congr 2
  obtain ⟨hlead, hends⟩ : leaders (circleWord w) = (0, false, 0) :: (leaders w).map B ∧
      ∀ g ∈ leaders w, IsEnd w g := by
    have h := key ((allEnds w).filter (isMaxEnd w)) [] fun g hg =>
      mem_allEnds_iff_isEnd.1 (List.mem_of_mem_filter (by simpa using hg))
    rw [leaders, hmax, leadersAux]
    exact h
  have hfree : (orbit (circleWord w) (0, false, 0)).all (fun x => !isCrossEnd (circleWord w) x)
      = true := by
    simp [horb, isCrossEnd, pieceAt, layer, simplePiece, Elementary.ends, Elementary.isCross]
  rw [freeLeaders, hlead, List.filter_cons_of_pos (by simpa using hfree), List.length_cons,
    List.filter_map, List.length_map, freeLeaders, List.filter_congr fun g hg => ?_]
  simp only [Function.comp_apply, hB, orbit_circle hw (hends g hg), List.all_map]
  congr 1

end FoamCat
