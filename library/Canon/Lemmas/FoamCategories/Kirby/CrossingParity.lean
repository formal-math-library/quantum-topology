/-
The parity of the crossings along a closed component of a framed tangle.
-/
import Canon.FoamCategories.Kirby.TangleWord
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Crossings along a closed component

A closed component of a framed tangle meets the other strands in an even number of crossings,
whatever even or odd weights these strands carry, since the weighted inversions at the levels
start and end at nothing and change by the weight of each crossing.  It passes each crossing with
itself twice.  So the weights of the strands crossed along a circuit add up to an even number.

## Main results

* `FoamCat.even_sum_layerWeight`: the crossings of a component, level by level.
* `FoamCat.even_sum_crossedWeight`: the strands crossed along a circuit.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ}

/-- The weighted inversions of a level: the weights of the labels after each place labelled
`some i`. -/
def levelInversions (i : Fin r) (b : Option (Fin r) → ZMod 2) :
    List (TangleStrand r) → ZMod 2
  | [] => 0
  | a :: w => (if a.1 = some i then (w.map fun x => b x.1).sum else 0) + levelInversions i b w

/-- The number of places labelled `some i`, modulo two. -/
def componentPlaces (i : Fin r) (w : List (TangleStrand r)) : ZMod 2 :=
  (w.map fun x => if x.1 = some i then 1 else 0).sum

/-- The inversions of two words side by side. -/
theorem levelInversions_append (i : Fin r) (b : Option (Fin r) → ZMod 2)
    (v : List (TangleStrand r)) : ∀ w : List (TangleStrand r),
    levelInversions i b (w ++ v) = levelInversions i b w + levelInversions i b v +
      componentPlaces i w * (v.map fun x => b x.1).sum
  | [] => by simp [levelInversions, componentPlaces]
  | a :: w => by
    simp only [List.cons_append, levelInversions, componentPlaces, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, levelInversions_append i b v w]
    split_ifs <;> ring

/-- The weight that a layer gives to the component `i`: at a crossing the weight of each strand
crossed by a strand of the component. -/
def layerWeight {R : Type} [AddZeroClass R] (i : Fin r) (b : Option (Fin r) → R)
    (l : TangleLayer r) : R :=
  match l.2.1 with
  | .inr (.inr (.inr (x, y, _))) =>
    (if x.1 = some i then b y.1 else 0) + if y.1 = some i then b x.1 else 0
  | _ => 0

/-- Across a layer the inversions change by its weight. -/
theorem levelInversions_cod (i : Fin r) (b : Option (Fin r) → ZMod 2) (hb : b (some i) = 0)
    (l : TangleLayer r) :
    levelInversions i b (l.cod TangleStrand.reverse PEmpty.elim) =
      levelInversions i b (l.dom TangleStrand.reverse PEmpty.elim) + layerWeight i b l := by
  obtain ⟨p, g, q⟩ := l
  simp only [Layer.cod, Layer.dom, levelInversions_append, componentPlaces, List.map_append,
    List.sum_append]
  have two : ∀ x : ZMod 2, x + x = 0 := by decide
  have self : ∀ x : TangleStrand r, (if x.1 = some i then b x.1 else 0) = 0 := fun x => by
    split_ifs with h
    · rw [h, hb]
    · rfl
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · simp [Piece.dom, Piece.cod, layerWeight, levelInversions, TangleStrand.reverse, self, two]
  · simp [Piece.dom, Piece.cod, layerWeight, levelInversions, TangleStrand.reverse, self, two]
  · simp only [Piece.dom, Piece.cod, layerWeight, levelInversions, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ite_self, add_zero]
    generalize (if x.1 = some i then b y.1 else 0) = s
    generalize (if y.1 = some i then b x.1 else 0) = t
    linear_combination two s * (-1)

/-- Along a path the inversions change by the weights of the layers. -/
theorem levelInversions_of_isPath (i : Fin r) (b : Option (Fin r) → ZMod 2) (hb : b (some i) = 0) :
    ∀ {u v : List (TangleStrand r)} (ls : List (TangleLayer r)),
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim u ls v →
    levelInversions i b v = levelInversions i b u + (ls.map (layerWeight i b)).sum
  | u, v, [], h => by rw [show u = v from h]; simp
  | u, v, l :: ls, ⟨hu, h⟩ => by
    rw [levelInversions_of_isPath i b hb ls h, levelInversions_cod i b hb, hu, List.map_cons,
      List.sum_cons, add_assoc]

/-- A word without names has no inversions. -/
theorem levelInversions_unnamed (i : Fin r) (b : Option (Fin r) → ZMod 2) :
    ∀ u : List Bool, levelInversions i b (u.map fun e => ((none, e) : TangleStrand r)) = 0
  | [] => rfl
  | e :: u => by simp [levelInversions, levelInversions_unnamed i b u]

/-- **A closed component meets the strands of every weight evenly often.** -/
theorem even_sum_layerWeight {u v : List Bool} (T : FramedTangle r u v) (i : Fin r)
    (b : Option (Fin r) → ℕ) : Even (T.layers.map (layerWeight i b)).sum := by
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, Nat.cast_list_sum, List.map_map]
  let b' : Option (Fin r) → ZMod 2 := fun c => if c = some i then 0 else (b c : ZMod 2)
  have h := levelInversions_of_isPath i b' (if_pos rfl) T.layers T.isPath
  rw [levelInversions_unnamed, levelInversions_unnamed, zero_add] at h
  refine Eq.trans (congrArg List.sum (List.map_congr_left fun l _ => ?_)) h.symm
  have two : ∀ x : ZMod 2, x + x = 0 := by decide
  simp only [Function.comp_apply, layerWeight]
  obtain ⟨p, g, q⟩ := l
  rcases g with f | x | x | ⟨x, y, o⟩ <;> simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_ite]
  simp only [b']
  split_ifs <;> simp_all

/-- The weight of the strand crossed by a segment, nothing for a segment that crosses none. -/
def crossedWeight (ls : List (TangleLayer r)) (b : Option (Fin r) → ℕ) (s : ℕ × ℕ) : ℕ :=
  (ls[s.1]?).elim 0 fun l => match l.2.1 with
    | .inr (.inr (.inr (x, y, _))) =>
      if s.2 = l.1.length then b y.1 else if s.2 = l.1.length + 1 then b x.1 else 0
    | _ => 0

/-- A piece of a segment keeps the strand. -/
theorem strand_ofUpward (x : TangleStrand r) (a c : ℕ × ℕ) :
    (Segment.ofUpward x a c).strand = x := by
  unfold Segment.ofUpward
  split_ifs <;> rfl

/-- The two segments of a crossing. -/
theorem segmentAt_cross {ls : List (TangleLayer r)} {j : ℕ} {p q : List (TangleStrand r)}
    {x y : TangleStrand r} {o : Bool} (hl : ls[j]? = some (p, .cross x y o, q)) :
    (∃ σ, segmentAt ls (j, p.length) = some σ ∧ σ.strand = x) ∧
      ∃ σ, segmentAt ls (j, p.length + 1) = some σ ∧ σ.strand = y := by
  refine ⟨⟨Segment.ofUpward x (j, p.length) (j + 1, p.length + 1), ?_, strand_ofUpward _ _ _⟩,
    ⟨Segment.ofUpward y (j, p.length + 1) (j + 1, p.length), ?_, strand_ofUpward _ _ _⟩⟩ <;>
    simp only [segmentAt, hl, Option.bind_some, layerSegments, Piece.cross] <;>
    rw [List.append_assoc, List.getElem?_append_right (by simp)] <;> simp

/-- **The strands crossed along a circuit** have an even sum of weights. -/
theorem even_sum_crossedWeight {u v : List Bool} (T : FramedTangle r u v) {i : Fin r}
    {path : List (ℕ × ℕ)} (hc : IsCircuit T.layers i path) (b : Option (Fin r) → ℕ) :
    Even (path.map (crossedWeight T.layers b)).sum := by
  suffices h : (path.map (crossedWeight T.layers b)).sum =
      (T.layers.map (layerWeight i b)).sum by
    rw [h]
    exact even_sum_layerWeight T i b
  obtain ⟨⟨-, hnd, hmem, -⟩, hall⟩ := hc
  have hlayers : ∀ (ls : List (TangleLayer r)), (ls.map (layerWeight i b)).sum =
      ∑ j ∈ Finset.range ls.length, (ls[j]?).elim 0 (layerWeight i b) := fun ls => by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih, add_comm]
      rfl
  have hlt : ∀ s ∈ path.toFinset, s.1 ∈ Finset.range T.layers.length := fun s hs => by
    obtain ⟨σ, hσ, -⟩ := hmem s (List.mem_toFinset.1 hs)
    refine Finset.mem_range.2 (Nat.lt_of_not_le fun hle => ?_)
    rw [segmentAt, List.getElem?_eq_none hle] at hσ
    simp at hσ
  rw [← List.sum_toFinset _ hnd, hlayers, ← Finset.sum_fiberwise_of_maps_to hlt]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨l, hl⟩ : ∃ l, T.layers[j]? = some l :=
    ⟨_, List.getElem?_eq_getElem (Finset.mem_range.1 hj)⟩
  rw [hl, Option.elim_some]
  obtain ⟨p, g, q⟩ := l
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · exact Finset.sum_eq_zero fun s hs => by simp [crossedWeight, (Finset.mem_filter.1 hs).2, hl]
  · exact Finset.sum_eq_zero fun s hs => by simp [crossedWeight, (Finset.mem_filter.1 hs).2, hl]
  obtain ⟨⟨σ, hσ, hσx⟩, τ, hτ, hτy⟩ := segmentAt_cross hl
  have hp : ∀ {s : ℕ × ℕ} {ρ : Segment r} {z : TangleStrand r}, segmentAt T.layers s = some ρ →
      ρ.strand = z → (s ∈ path ↔ z.1 = some i) := fun {s ρ z} hρ hz => by
    refine ⟨fun hs => ?_, fun hz' => hall _ ρ hρ (by rw [hz, hz'])⟩
    obtain ⟨ρ', hρ', hc⟩ := hmem _ hs
    rw [← hz, show ρ = ρ' from Option.some_injective _ (hρ.symm.trans hρ'), hc]
  rw [← Finset.sum_subset (s₁ := ({(j, p.length), (j, p.length + 1)} : Finset (ℕ × ℕ)).filter
    (· ∈ path)) ?_ ?_, Finset.sum_filter, Finset.sum_pair (by simp)]
  · simp only [hp hσ hσx, hp hτ hτy, crossedWeight, hl, Option.elim_some, layerWeight]
    simp
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hs
    refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 hs.2, ?_⟩
    rcases hs.1 with rfl | rfl <;> rfl
  · intro s hs hs'
    obtain ⟨hsP, rfl⟩ := Finset.mem_filter.1 hs
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset.1 hsP,
      and_true, not_or] at hs'
    have h₁ : s.2 ≠ p.length := fun e => hs'.1 (Prod.ext rfl e)
    have h₂ : s.2 ≠ p.length + 1 := fun e => hs'.2 (Prod.ext rfl e)
    simp [crossedWeight, hl, h₁, h₂]

end FoamCat
