/-
The chord diagram of a configuration of chords whose feet depend measurably on a point.
-/
import Canon.Lemmas.ChordDiagram.EndpointsOrder
import Canon.Lemmas.ChordDiagram.TwoChords
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Chord diagrams of measurable feet

The chord diagram of finitely many chords on a circle depends only on the order of their feet.  If
the feet are measurable functions on a measurable space, the set of the points at which the chords
have a given diagram is therefore measurable.

## Main results

* `Kontsevich.PushOff.measurableSet_ofEndpoints_eq`: this set is measurable.
* `Kontsevich.PushOff.ofEndpoints_two_eq_cross_iff'`: when two chords cross.
-/

open ChordDiagram

namespace Kontsevich.PushOff

/-- The points at which chords with measurable feet have a given chord diagram form a measurable
set: the diagram depends only on the order of the feet, and there are finitely many orders. -/
theorem measurableSet_ofEndpoints_eq {α : Type*} [MeasurableSpace α] {m : ℕ}
    {e : α → Fin m → Bool → ℝ} (he : ∀ j b, Measurable fun a => e a j b) (D : OnCircles 1) :
    MeasurableSet {a | ofEndpoints (fun j b => ((0 : Fin 1), e a j b)) = D} := by
  classical
  set p : α → Set ((Fin m × Bool) × (Fin m × Bool)) := fun a =>
    {x | e a x.1.1 x.1.2 ≤ e a x.2.1 x.2.2} with hp
  have hfib : ∀ S : Set ((Fin m × Bool) × (Fin m × Bool)), MeasurableSet {a | p a = S} := by
    intro S
    have h : {a | p a = S} = ⋂ x : (Fin m × Bool) × (Fin m × Bool),
        {a | e a x.1.1 x.1.2 ≤ e a x.2.1 x.2.2 ↔ x ∈ S} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.ext_iff, hp]
    rw [h]
    refine MeasurableSet.iInter fun x => ?_
    by_cases hx : x ∈ S
    · simp only [hx, iff_true]
      exact measurableSet_le (he _ _) (he _ _)
    · simp only [hx, iff_false, not_le]
      exact measurableSet_lt (he _ _) (he _ _)
  have h : {a | ofEndpoints (fun j b => ((0 : Fin 1), e a j b)) = D} =
      ⋃ S ∈ {S | ∃ a, p a = S ∧ ofEndpoints (fun j b => ((0 : Fin 1), e a j b)) = D},
        {a | p a = S} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun ha => ⟨p a, ⟨a, rfl, ha⟩, rfl⟩, ?_⟩
    rintro ⟨S, ⟨a', hS, ha'⟩, ha⟩
    rw [← ha']
    refine ofEndpoints_congr (fun _ _ => rfl) fun j s j' s' _ => ?_
    have h1 := Set.ext_iff.1 (ha.trans hS.symm) ((j, s), (j', s'))
    simpa only [hp, Set.mem_ofPred_eq] using h1
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun S _ => hfib S

/-- Two chords with four different feet on a circle cross exactly when their feet alternate. -/
theorem ofEndpoints_two_eq_cross_iff' {e : Fin 2 → Bool → ℝ}
    (hinj : ∀ j s j' s', e j s = e j' s' → j = j' ∧ s = s')
    (h : IsCode (k := 1) ![[0, 1, 0, 1]]) :
    ofEndpoints (fun j b => ((0 : Fin 1), e j b)) = OnCircles.mk ![[0, 1, 0, 1]] h ↔
      (min (e 0 false) (e 0 true) < min (e 1 false) (e 1 true) ∧
        min (e 1 false) (e 1 true) < max (e 0 false) (e 0 true) ∧
          max (e 0 false) (e 0 true) < max (e 1 false) (e 1 true)) ∨
      (min (e 1 false) (e 1 true) < min (e 0 false) (e 0 true) ∧
        min (e 0 false) (e 0 true) < max (e 1 false) (e 1 true) ∧
          max (e 1 false) (e 1 true) < max (e 0 false) (e 0 true)) := by
  have hne : ∀ j, e j false ≠ e j true := fun j h => by
    have := (hinj j false j true h).2
    exact absurd this (by decide)
  have hinj' : ∀ (j : Fin 2) (s : Bool) (j' : Fin 2) (s' : Bool),
      ((0 : Fin 1), e j s) = ((0 : Fin 1), e j' s') → j = j' ∧ s = s' := fun j s j' s' h =>
    hinj j s j' s' (Prod.mk.inj h).2
  set f : Fin 2 → Bool := fun j => decide (e j true < e j false) with hf
  rw [← ofEndpoints_relabel (fun j b => ((0 : Fin 1), e j b)) hinj' 1 f]
  have hmin : ∀ j, e j (xor (f j) false) = min (e j false) (e j true) := by
    intro j
    rcases lt_or_gt_of_ne (hne j) with h1 | h1
    · have : f j = false := decide_eq_false h1.le.not_gt
      rw [this, min_eq_left h1.le]
      rfl
    · have : f j = true := decide_eq_true h1
      rw [this, min_eq_right h1.le]
      rfl
  have hmax : ∀ j, e j (xor (f j) true) = max (e j false) (e j true) := by
    intro j
    rcases lt_or_gt_of_ne (hne j) with h1 | h1
    · have : f j = false := decide_eq_false h1.le.not_gt
      rw [this, max_eq_right h1.le]
      rfl
    · have : f j = true := decide_eq_true h1
      rw [this, max_eq_left h1.le]
      rfl
  have hlt : ∀ j, e j (xor (f j) false) < e j (xor (f j) true) := fun j => by
    rw [hmin, hmax]
    exact min_lt_max.2 (hne j)
  rw [ofEndpoints_two_eq_cross_iff _ h (hlt 0) (hlt 1)
    (fun b b' h => absurd (hinj _ _ _ _ h).1 (by decide))]
  simp only [Equiv.Perm.one_apply, hmin, hmax]

end Kontsevich.PushOff
