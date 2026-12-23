import Canon.Bridge.Proofs.LinkHomology.Generators

/-!
# Enhanced states of the two codes of link diagrams

The generators of the Khovanov bracket of a code `Canon.UnorientedDiagram` carry the set of the
crossings with the `1`-smoothing and a label `1` or `x` on every circle, and a circle through a
crossing is the set of its slots.  The official enhanced states `KhovanovB.EnhancedState` carry a
function on the crossings and Boolean labels, and a circle is named by one of its darts.  On planar
codes, which up to relabelling are all official ones, the two notions agree.

## Main results

* `Published3.Links.EnhancedState.mem_circleSlots_iff`, `circleThrough_eq_iff`: the circles.
* `Published3.Links.EnhancedState.exists_equiv_khovanovGenerator`: the generators, with their
  states, labels, heights and degrees.
-/

namespace Published3.Links.EnhancedState

open Diagram Diagram.PD Canon.LinkHomology

/-- The crossings with the `1`-smoothing in a state. -/
theorem mem_trueSet {n : ℕ} (s : Fin n → Bool) (c : Fin n) : c ∈ trueSet s ↔ s c = true := by
  simp [trueSet]

variable (D : Canon.UnorientedDiagram) (h : D.IsPlanar)

/-- **The circles agree**: the slots on the circle through the slot `x`, in the smoothing of a
state, are the darts whose official circle is that of `x`. -/
theorem mem_circleSlots_iff (s : (ofUnoriented D h).State) (x y : Fin D.numCrossings × Fin 4) :
    y ∈ D.circleSlots (trueSet s) x ↔
      (ofUnoriented D h).dartCircle s y = (ofUnoriented D h).dartCircle s x :=
  (mem_closureUnder_smoothPartner_iff D h s x y).trans <|
    ((ofUnoriented D h).dartCircle_eq_iff_circleSetoid s x y).symm.trans eq_comm

/-- Two slots have one circle exactly when they have one official circle. -/
theorem circleSlots_eq_iff (s : (ofUnoriented D h).State) (x y : Fin D.numCrossings × Fin 4) :
    D.circleSlots (trueSet s) x = D.circleSlots (trueSet s) y ↔
      (ofUnoriented D h).dartCircle s x = (ofUnoriented D h).dartCircle s y := by
  refine ⟨fun hxy => ?_, fun hxy => Finset.ext fun z => ?_⟩
  · rw [← mem_circleSlots_iff D h, ← hxy, mem_circleSlots_iff D h]
  · rw [mem_circleSlots_iff D h, mem_circleSlots_iff D h, hxy]

/-- **The generators agree**: the official enhanced states of a planar code are the generators of
its bracket.  Corresponding generators have the `1`-smoothing at the same crossings, the label `x`
on the same circles, the same height and the same degree. -/
theorem exists_equiv_khovanovGenerator :
    ∃ Φ : KhovanovB.EnhancedState (ofUnoriented D h) ≃ KhovanovGenerator D, ∀ S,
      (∀ c, c ∈ (Φ S).state ↔ S.state c = true) ∧
      (∀ d, (Φ S).label (D.circleThrough (Φ S).state d) = .x ↔
        S.label ((ofUnoriented D h).dartCircle S.state d) = true) ∧
      (∀ i, (Φ S).label (.inr i) = .x ↔
        S.label ((ofUnoriented D h).loopCircle S.state i) = true) ∧
      (Φ S).bracketHeight = S.height ∧ (Φ S).bracketDegree = S.qDegree := by
  have key : ∀ b, KhovanovB.labelEquiv b = .x ↔ b = true := fun b => by
    cases b <;> simp [KhovanovB.labelEquiv]
  refine ⟨KhovanovB.generatorEquiv D h, fun S => ⟨fun c => ?_, fun d => ?_, fun i => ?_, rfl,
    KhovanovB.bracketDegree_generatorEquiv D h S⟩⟩
  · exact mem_trueSet S.state c
  · rw [KhovanovB.label_generatorEquiv, key]
  · rw [KhovanovB.label_generatorEquiv_inr, key]

end Published3.Links.EnhancedState
