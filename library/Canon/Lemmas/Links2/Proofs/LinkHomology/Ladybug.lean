import Canon.Bridge.Proofs.LinkHomology.Generators
import Canon.Khovanov.Ladybug
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Steps
import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovFunctor

/-!
# Ladybug configurations

The proofs about the Khovanov homotopy type read a ladybug configuration on the slots of a code,
`Canon.LinkHomology.SquareModel.IsSlotLadybug`, for two different crossings that both have the
`0`-smoothing.  For such crossings, and only for them, this is the official ladybug configuration
`KhovanovB.IsLadybug`.

## Main results

* `Published2.Links.Ladybug.isLadybug_iff_isSlotLadybug`, `isSlotLadybug_iff`: the configurations
  read on slots.
* `Published2.Links.Ladybug.isLadybug_iff`: the configurations in the Khovanov functor of the
  proofs, `Canon.LinkHomology.IsLadybug`.
-/

namespace Published2.Links.Ladybug

open _root_.Diagram PD
open Canon (UnorientedDiagram)
open Canon.LinkHomology.SquareModel (IsSlotLadybug)

variable {E : UnorientedDiagram} (hE : E.IsPlanar)

/-- In a state of a planar code, two crossings form an official ladybug configuration exactly when
they are different, both have the `0`-smoothing, and their arcs form a ladybug in the sense of the
proofs. -/
theorem isLadybug_iff_isSlotLadybug (s : Fin E.numCrossings → Bool) (a b : Fin E.numCrossings) :
    KhovanovB.IsLadybug (ofUnoriented E hE) s a b ↔
      a ≠ b ∧ s a = false ∧ s b = false ∧ IsSlotLadybug E (trueSet s) a b := by
  have key : ∀ (t : Fin E.numCrossings → Bool) (x y : Fin E.numCrossings × Fin 4),
      (ofUnoriented E hE).dartCircle t x = (ofUnoriented E hE).dartCircle t y ↔
        E.stateSetoid (trueSet t) x y := fun t x y =>
    (dartCircle_ofUnoriented_eq_iff E hE t x y).trans (E.circleThrough_eq_iff _)
  refine and_congr_right fun _ => and_congr_right fun ha => and_congr_right fun hb => ?_
  -- every end at a crossing with the `0`-smoothing lies on the strand through its slot `0` or `2`
  have hsm : ∀ c, s c = false → ∀ i : Fin 4,
      E.stateSetoid (trueSet s) (c, i) (c, 0) ∨ E.stateSetoid (trueSet s) (c, i) (c, 2) := by
    intro c hc i
    have hmem : c ∉ trueSet s := by simp [trueSet, hc]
    have h1 : ∀ j : Fin 4, E.stateSetoid (trueSet s) (c, j) (c, ![1, 0, 3, 2] j) := fun j =>
      .rel _ _ (Or.inr (Prod.ext rfl (if_neg hmem)))
    fin_cases i
    · exact Or.inl (Setoid.refl' _ _)
    · exact Or.inl (h1 1)
    · exact Or.inr (Setoid.refl' _ _)
    · exact Or.inr (h1 3)
  have hn := key (Function.update s a true) (b, 0) (b, 2)
  rw [trueSet_update] at hn
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨(key s _ _).1 ((h 2 0).trans (h 0 0).symm), (key s _ _).1 (h 0 0).symm,
      (key s _ _).1 (h 0 2).symm, fun e => h' (hn.2 e)⟩
  · rintro ⟨h2, h0', h2', h'⟩
    have hone : ∀ c, s c = false → E.stateSetoid (trueSet s) (c, 0) (a, 0) →
        E.stateSetoid (trueSet s) (c, 2) (a, 0) → ∀ i : Fin 4,
          E.stateSetoid (trueSet s) (c, i) (a, 0) := fun c hc e0 e2 i =>
      (hsm c hc i).elim (Setoid.trans' _ · e0) (Setoid.trans' _ · e2)
    exact ⟨fun i j => (key s _ _).2 (Setoid.trans' _ (hone a ha (Setoid.refl' _ _) h2 i)
      (Setoid.symm' _ (hone b hb h0' h2' j))), fun e => h' (hn.1 e)⟩

/-- For two different crossings of a planar code that both have the `0`-smoothing in the state with
the `1`-smoothing on `B`, the ladybugs of the proofs are the official ladybug configurations. -/
theorem isSlotLadybug_iff {B : Finset (Fin E.numCrossings)} {a b : Fin E.numCrossings}
    (hab : a ≠ b) (ha : a ∉ B) (hb : b ∉ B) :
    IsSlotLadybug E B a b ↔ KhovanovB.IsLadybug (ofUnoriented E hE)
      (fun c : Fin E.numCrossings => decide (c ∈ B)) a b := by
  rw [isLadybug_iff_isSlotLadybug, trueSet_decide_mem]
  simp [hab, ha, hb]

/-- The ladybug configurations `Canon.LinkHomology.IsLadybug`, which the Khovanov functor of the
proofs uses, are the official ones, in every state of a planar code. -/
theorem isLadybug_iff (s : Fin E.numCrossings → Bool) (a b : Fin E.numCrossings) :
    Canon.LinkHomology.IsLadybug E (trueSet s) a b ↔
      KhovanovB.IsLadybug (ofUnoriented E hE) s a b := by
  rw [isLadybug_iff_isSlotLadybug]
  simp only [Canon.LinkHomology.IsLadybug, IsSlotLadybug, E.circleThrough_eq_iff, ne_eq]
  simp [trueSet]

end Published2.Links.Ladybug
